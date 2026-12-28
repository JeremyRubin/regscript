# frozen_string_literal: true

require 'tmpdir'
require_relative 'build'

Dir.mktmpdir do |directory|
  site = Pathname(directory)
  site.join('wasm').mkdir
  site.join('wasm/examples.json').write('[]')
  guide = DraftGuide.new(site)
  source = site.join('example.md')
  source.write(<<~'MD')
    # Example

    Inline $x_i^2$ and $[e](-P)$, plus `$code$` and prices $5 and $10.

    $$
    a + b
    $$

    ```
    $literal$
    ```
  MD
  guide.send(:render_document, source, source)
  html = site.join('example.html').read
  raise 'Expected three formulas' unless html.scan('<math ').size == 3
  raise 'Missing display math' unless html.include?('display="block"')
  raise 'TeX interpreted as a link' unless html.include?('[e](-P)</annotation>')
  raise 'Changed literal dollars' unless html.include?('<code>$code$</code> and prices $5 and $10.') && html.include?('$literal$')
end
