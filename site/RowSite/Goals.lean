import VersoBlog
open Verso Genre Blog

#doc (Page) "Goals" =>

# Aim

Make rows first-class at the level of ML signatures, in the way types are at the level of
values. Signatures can be:

- _computed with:_ an algebra of extension, removal, difference, override and join;
- _quantified over universally:_ row-polymorphic functors, which pass through components they do
  not know about;
- _abstracted existentially:_ abstract rows, which hide which components exist while the
  implementation still uses them.

All of this lives alongside ML's abstract types, elaborates into plain Fω as F-ing does, and
comes with machine-checked metatheory.

# Thesis

On F-ing's semantic signatures, rows behave like types: an algebra, `∀` and `∃`. All three
elaborate into plain Fω, with soundness inherited. The enabling fact: F-ing hoists abstract
types, so row operations never need avoidance.

The thesis doubles as a completeness check: every mechanism F-ing has for types should have a
row counterpart that is included, deferred, or excluded for a stated reason.

# Research targets

1. *Row operations on signatures with abstract types.* Semantics of extension, removal,
   difference, override, join and dependent extension, and the distinction between override and
   `where type`. _Done (Layer 1)._

2. *Join as sharing.* The join as the semantic counterpart of SML `sharing`, and as the greatest
   lower bound of its operands. _Done for a monomorphic core at kind Ω; with hidden rows, the
   join is principal rather than the greatest lower bound._

3. *Unrooted abstract types.* Hiding a type's name while keeping it abstract, with matching that
   stays sound and complete. _Done at kind Ω (complete given exact row witnesses); unrooted rows
   are excluded by design._

4. *Row-polymorphic functors.* Row variables in functor domains, matching with a tail variable,
   lacks constraints, and elaboration into plain Fω. _Done: matching by exact remainder is sound,
   and complete for the usual functor domains; row witnesses in functor subtyping are solved
   from their bounds, tested but not proved._

5. *Abstract rows.* The row counterpart of abstract types: a signature hides which components
   exist, while the implementation still sees them. With row-polymorphic functors, Layer 2 has
   both quantifiers over rows, as F-ing has both over types. _Done: row components, `where row`,
   sealing, generativity and row sharing in the join (principal among sharing lower bounds,
   not the greatest lower bound)._

6. *The representation invariant.* Coercive subtyping keeps a module's run-time fields exactly
   equal to its static ones; this is what makes rows sound next to width subtyping.
   _Done for Layer 2, for values of the elaborated type (the target is not yet proved
   type-safe)._

7. *Limits of the design* (later). How far it extends to a polymorphic core, higher kinds and applicative
   functors, and where principality or the greatest-lower-bound property fail.

# Deliverables

- *A Lean 4 formalization* of Layers 1 and 2: executable operations, matcher and elaborator, with
  soundness theorems and no `sorry`. _Done, with completeness on stated fragments; Layer 1 is
  generalized into Layer 2 ([Results](results/))._
- *A precise specification* of each layer. _Done._
- *A self-contained account of the design:* motivation, semantics, worked examples, the theorems
  with their Lean names, and comparison with prior work. _In progress: this site and the design
  notes._
