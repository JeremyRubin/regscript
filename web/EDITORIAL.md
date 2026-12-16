# Writing for RegScript readers

Assume readers of guides and articles know how a Bitcoin transaction works.
Teach RegScript as they encounter it. In a specification, use the exact
terms an implementer needs to reproduce the behavior.

## Give the page one job

- A draft BIP entry helps readers choose a specification. Group entries
  by topic and show the draft's Layer beside its title. Name the actor
  and the task. A wallet may prepare a spend whose validation requires
  a consensus change. Take the layer from the draft itself.
- A specification defines what an implementation must do. Keep operand
  limits, failure conditions and activation scope beside the rule.
- A guide takes the reader through one task. Follow the same input from
  start to finish. Change one thing and explain the observable result.
- An article opens with the question it answers. Put the revision beside
  a proof claim and state what the theorem covers. For measurements, name
  the fixture and what the number includes.

## Write the first example before the overview

“The verifier reads three bytes from the witness into register r0” gives
the reader an actor, an input and a destination. Show that step before
explaining the general witness format. Introduce a term when the reader
first needs it, then use the same name throughout.

Link the first meaningful use of an opcode in each independently readable
section to its specification row. Use descriptive links for tasks, such
as “Run the hashlock” or “Read the HASH consensus rule.” In a historical
article, link to the revision discussed or identify the link as current.

## Review the page

Read the opening aloud. Can a reader say what they will learn or decide?
When adding a BIP, check both the repository README and the site’s draft
index against its Layer field. Give a wallet author and a node implementer
a clear starting point when a topic contains both kinds of draft.

Check one example against its source, follow its definition links, and
make sure a reader can tell which claims apply to today's draft.
