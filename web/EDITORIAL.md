# Writing for RegScript readers

Assume readers of guides and articles know how a Bitcoin transaction works.
Teach RegScript as they encounter it. In a specification, use the exact
terms an implementer needs to reproduce the behavior.

## Give the page one job

- A draft BIP entry helps readers choose a specification. Group entries
  by topic and show the draft's Layer beside its title. Name the actor
  and the task. A wallet may prepare a spend whose validation requires
  a consensus change. Take the layer from the draft itself.
- A BIP abstract names the proposed change and the reason to use it.
  Show the payoff and what it costs. The motivation explains the problem
  and why the draft chose this design. Put wire layouts and algorithms
  in the specification.
- A specification defines what an implementation must do. Keep operand
  limits, failure conditions and activation scope beside the rule.
- A guide takes the reader through one task. Follow the same input from
  start to finish. Change one thing and explain the observable result.
- An article or study leads with what it found or what it argues. Explain
  the setup once the reader knows why the result matters. Put the revision
  beside a proof claim and state what the theorem covers. For measurements,
  name the fixture and what the number includes.

## Write the first example before the overview

“The verifier reads seven witness bytes into `r0`” gives the reader an
actor, an input, and a destination. Show that step before explaining the
general witness format. Define a register as soon as the reader needs a
place to store those bytes. Use the same name for it throughout.

Use `CONST` with an explicit hex literal when a byte could look like a
memory region name. Pair a short assembly example with runnable Python when it
helps explain how values move or what makes a check fail. Use the same
inputs and checks in both.

Keep each paragraph on one idea. Give the result first and explain how
you checked it in the next paragraph. For a claim about work, name the
starting budget and the cost of the instruction. “This instruction costs
five ticks. With four left, the verifier rejects the spend” explains
the boundary in terms the reader can check.

Use a table for choices, limits, and measurements. Describe the result in
one sentence before asking the reader to compare the numbers. Keep units
and any version or fixture information close to the figures. Long proof
names and wire layouts can follow the explanation that motivates them.

Link the first meaningful use of an opcode in each independently readable
section to its specification row. Use descriptive links for tasks, such
as “Run the hashlock” or “Read the HASH consensus rule.” In a historical
article, link to the revision discussed or identify the link as current.

## Review the page

Read the opening aloud. Can a reader name the decision, the result, or
the task? If the opening could introduce another proposal just as well,
give it a specific observation or example. State open questions plainly,
including any proof or measurement still needed to know the answer.

When adding a BIP, check both the repository README and the site’s draft
index against its Layer field. Give a wallet author and a node implementer
a clear starting point when a topic contains both kinds of draft.

Check one example against its source, follow its definition links, and
make sure a reader can tell which claims apply to today's draft.
