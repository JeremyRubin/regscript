# frozen_string_literal: true

require 'cgi'
require 'fileutils'
require 'json'
require 'open3'
require 'pathname'
require 'set'
require 'kramdown'
require 'kramdown-parser-gfm'

# Claim inline TeX before Markdown can interpret subscripts or [e](-P).
# GFM already handles double-dollar math and protects code spans and blocks.
class Kramdown::Parser::Guide < Kramdown::Parser::GFM
  def initialize(source, options)
    super
    @span_parsers << :dollar_math
  end

  define_parser(:dollar_math, /\$(?!\s)((?:\\.|[^$\n\\])+?)(?<!\s)\$(?!\d)/,
                '\$', :parse_inline_math)
end

# Build directly from the reviewed Markdown. Local links enqueue the exact
# reference material used by the drafts, including vectors and source code.
class DraftGuide
  def initialize(site)
    @source = Pathname(__dir__).join('../..').realpath
    @site = site.expand_path
    @text = @site.join('guide/text')
    @published = Set.new
    @examples = JSON.parse(@site.join('wasm/examples.json').read).group_by { |example| example.fetch('doc') }
  end

  def build
    catalog = File.read(File.join(__dir__, 'index.html'))
    files = catalog.scan(%r{href="text/([\w-]+)\.html"}).flatten.map { |name| "#{name}.md" }
    files += ['web/editor/reference.md', 'web/editor/lightning.md',
              'web/editor/introspection.md', 'LICENSE', 'posts/index.md']
    files.each { |path| publish(@source.join(path)) }
  end

  private

  def output_path(path)
    relative = path.relative_path_from(@source)
    root = relative.to_s.start_with?('posts/') ? @site : @text
    root.join(relative)
  end

  def publish(path)
    relative = path.relative_path_from(@source)
    destination = output_path(path)
    return unless @published.add?(relative)
    if path.directory?
      FileUtils.mkdir_p(destination)
      # Directory links in the suite point to collections of published test
      # vectors. Local caches and unrelated files do not belong in the site.
      children = path.children.reject { |child| child.basename.to_s.start_with?('.') || child.symlink? }
      children.select! { |child| child.directory? || %w[.md .json .bin .txt].include?(child.extname) }
      entries = children.sort.map do |child|
        publish(child)
        name = CGI.escapeHTML(child.basename.to_s)
        href = child.directory? ? "#{name}/" : name.sub(/\.md\z/, '.html')
        %(<li><a href="#{href}">#{name}</a></li>)
      end
      write_page(destination.join('index.html'), relative.to_s, "<ul>#{entries.join}</ul>")
    elsif path.extname == '.html'
      # The standalone study also runs from disk without the site assets.
      FileUtils.mkdir_p(destination.dirname)
      base = @site.relative_path_from(destination.dirname).to_s + '/'
      html = path.read.sub('<!-- site-head -->', site_head(base))
      html.sub!('<!-- site-header -->', %(<rs-header base="#{base}" active="drafts"></rs-header>))
      html.sub!('<!-- site-footer -->', %(<rs-footer base="#{base}"></rs-footer>))
      destination.write(html)
    else
      FileUtils.mkdir_p(destination.dirname)
      FileUtils.cp(path, destination)
      render_document(path, destination) if path.extname == '.md'
    end
  end

  def link_url(href, source)
    return href if href.empty? || href.start_with?('#', '//') || href.match?(%r{\A[a-z][a-z0-9+.-]*:}i)
    filename, fragment = href.split('#', 2)
    filename, query = filename.split('?', 2)
    suffix = ('?' + query if query).to_s + ('#' + fragment if fragment).to_s
    target = source.dirname.join(filename).cleanpath
    relative = target.relative_path_from(@source).to_s
    if relative.start_with?('../')
      # In the original checkout, BIP references are siblings of this suite.
      # The standalone repository ships the proposal and uses upstream BIPs.
      raise "Unknown reference outside suite: #{href} in #{source}" unless relative.match?(%r{\A\.\./bip-\d+\.(?:md|mediawiki)\z})
      return "https://github.com/bitcoin/bips/blob/master/#{target.basename}#{suffix}"
    end
    base = output_path(source).dirname
    # Link to installed site assets directly and publish other linked sources with the guide.
    if relative.start_with?('web/') && ['.html', '.mjs', '.css'].include?(target.extname)
      page = @site.join(relative.delete_prefix('web/'))
      return page.relative_path_from(base).to_s + suffix if page.file?
    end
    return nil unless target.exist?
    publish(target)
    local = output_path(target).relative_path_from(base).to_s
    local = local.sub(/\.md\z/, '.html')
    local += '/' if target.directory?
    local + suffix
  end

  def prepare_nodes(node, source, formulas)
    # Kramdown stores each footnote's content in its value, outside the child list.
    prepare_nodes(node.value, source, formulas) if node.type == :footnote
    formulas << node if node.type == :math
    attribute = { a: 'href', img: 'src' }[node.type]
    if attribute
      href = node.attr.fetch(attribute)
      resolved = link_url(href, source)
      raise "Missing link #{href.inspect} in #{source}" unless resolved
      node.attr[attribute] = resolved
    end
    node.children.each { |child| prepare_nodes(child, source, formulas) }
  end

  def render_math(formulas, path)
    input = formulas.map { |node| [node.value, node.options[:category] == :block] }
    output, status = Open3.capture2('node', File.join(__dir__, 'math.mjs'), stdin_data: JSON.generate(input))
    raise "Failed to render math in #{path}" unless status.success?
    markup = JSON.parse(output)
    formulas.each_with_index do |node, index|
      node.type = :raw
      node.value = markup.fetch(index)
    end
  end

  # Each linked listing uses the definitions cited in its own walkthrough.
  def link_assembly(doc)
    definitions = doc.root.children.flat_map { |node| definition_links(node) }.to_h
    doc.root.children.each do |node|
      next unless node.type == :codeblock && node.attr['class'] == 'language-regscript'
      listing = CGI.escapeHTML(node.value).gsub(/^( +)([A-Z_]+\b!?)/) do
        indent, mnemonic = Regexp.last_match.captures
        link = definitions.fetch(mnemonic)
        href = CGI.escapeHTML(link.fetch('href'))
        preview = CGI.escapeHTML(link.fetch('title'))
        %(#{indent}<a href="#{href}" data-definition="#{preview}">#{mnemonic}</a>)
      end
      node.type = :raw
      node.value = %(<pre><code class="language-regscript">#{listing}</code></pre>)
    end
  end

  def definition_links(node)
    if node.type == :a && node.attr['href'].include?('#op-') && node.children.first&.type == :codespan
      return [[node.children.first.value, node.attr]]
    end
    node.children.flat_map { |child| definition_links(child) }
  end

  def document_header(doc)
    first = doc.root.children.first
    if first&.type == :codeblock && first.value.lstrip.start_with?('BIP: ')
      fields = first.value.lines.to_h { |line| line.strip.split(': ', 2) }
      title = fields.delete('Title')
      doc.root.children.shift
      details = fields.filter_map do |key, value|
        next if value == '?'
        %(<div><dt>#{CGI.escapeHTML(key)}</dt><dd>#{CGI.escapeHTML(value)}</dd></div>)
      end
      return [title, %(<dl class="bip-fields">#{details.join}</dl>)]
    end

    # The page supplies its own top-level heading; keep source heading
    # anchors valid for links into supporting documents.
    heading = doc.root.children.find { |node| node.type == :header && node.options[:level] == 1 }
    return unless heading

    heading.type = :html_element
    heading.value = 'span'
    heading.children = []
    [heading.options.fetch(:raw_text), nil]
  end

  def contents(doc)
    # Give implementers direct links into the specification, which can
    # span dozens of screens even in a single draft.
    specification = false
    items = doc.root.children.filter_map do |node|
      next unless node.type == :header
      level = node.options[:level]
      specification = node.attr['id'] == 'specification' if level == 2
      next unless level == 2 || (level == 3 && specification)
      id = CGI.escapeHTML(node.attr.fetch('id'))
      label = CGI.escapeHTML(node.options.fetch(:raw_text))
      %(<li><a#{' class="subsection"' if level == 3} href="##{id}">#{label}</a></li>)
    end
    return if items.empty?
    %(<details class="guide-contents" open><summary>On this page</summary><ul>#{items.join}</ul></details>)
  end

  def render_document(path, destination)
    doc = Kramdown::Document.new(path.read, input: 'Guide', hard_wrap: false,
                                 syntax_highlighter: nil, math_engine: nil)
    formulas = []
    prepare_nodes(doc.root, path, formulas)
    render_math(formulas, path) unless formulas.empty?
    link_assembly(doc) if doc.root.children.any? { |node| node.attr['class'] == 'language-regscript' }
    title, metadata = document_header(doc)
    relative = path.relative_path_from(@source)
    edit_path = relative.each_filename.map { |part| CGI.escape(part).gsub('+', '%20') }.join('/')
    source_links = %(<a href="#{CGI.escapeHTML(destination.basename.to_s)}" download title="Download Markdown">Markdown ↓</a>
                    <a href="https://github.com/JeremyRubin/regscript/edit/main/#{edit_path}">Edit on GitHub ↗</a>)
    doc_id = relative.sub_ext('').to_s
    examples = @examples[doc_id]
    example_links = if examples
      playground = @site.join('playground.html').relative_path_from(destination.dirname)
      links = examples.map do |example|
        url = "#{playground}?example=#{CGI.escape(example.fetch('id'))}"
        %(<li><a href="#{url}">#{CGI.escapeHTML(example.fetch('label'))}</a></li>)
      end
      %(<details class="draft-examples"><summary>Runnable examples (#{links.size})</summary><ul>#{links.join}</ul></details>)
    end
    active = if doc_id.start_with?('posts/', 'web/editor/')
      'learn'
    else
      'drafts'
    end
    write_page(destination.sub_ext('.html'), title || path.basename.to_s, doc.to_html,
               active: active, sidebar: "#{contents(doc)}#{example_links}", source_links: source_links, metadata: metadata)
  end

  def site_head(base)
    <<~HTML
      <link rel="icon" href="#{base}icon.svg" type="image/svg+xml">
      <script src="#{base}theme.js"></script>
      <link rel="stylesheet" href="#{base}style.css">
      <script type="module" src="#{base}site-shell.mjs"></script>
    HTML
  end

  def write_page(destination, title, content, active: 'drafts', sidebar: '', source_links: '', metadata: '')
    base = @site.relative_path_from(destination.dirname).to_s + '/'
    title = CGI.escapeHTML(title)
    learn_index = destination == @site.join('posts/index.html')
    back_path, back_label =
      if learn_index
        ['index.html', 'Overview']
      elsif active == 'learn'
        ['posts/index.html', 'Learn RegScript']
      else
        ['guide/index.html', 'All draft BIPs']
      end
    destination.write(<<~HTML)
      <!doctype html>
      <html lang="en">
      <head>
        <meta charset="utf-8">
        <meta name="viewport" content="width=device-width, initial-scale=1">
        <title>#{title} · Register Script</title>
        #{site_head(base)}
        <link rel="stylesheet" href="#{base}guide/guide.css">
      </head>
      <body>
        <rs-header base="#{base}" active="#{active}"></rs-header>
        <main class="shell guide-layout#{' learn-index' if learn_index}" id="main" aria-labelledby="doc-title">
          <header class="draft-intro">
            <nav class="doc-links" aria-label="Document links"><a href="#{base}#{back_path}">← #{back_label}</a>#{source_links}</nav>
            <h1 id="doc-title">#{title}</h1>
            #{metadata}
          </header>
          <nav class="guide-sidebar" aria-label="Document navigation">#{sidebar}</nav>
          <div class="draft-body">#{content}</div>
        </main>
        <rs-footer base="#{base}"></rs-footer>
      </body>
      </html>
    HTML
  end
end

if $PROGRAM_NAME == __FILE__
  abort 'Usage: ruby web/guide/build.rb <site-output-directory>' unless ARGV.size == 1
  DraftGuide.new(Pathname(ARGV.first)).build
end
