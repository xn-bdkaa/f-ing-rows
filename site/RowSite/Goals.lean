import VersoBlog
open Verso Genre Blog

#doc (Page) "Goals" =>

# Aim

Give ML module signatures an _algebra of rows_: name and compute with interfaces through
extension, removal, difference, override and join. Let functors be _row-polymorphic_, so they
pass through components they do not know about. All of this must work in the presence of
_abstract types_, and come with machine-checked metatheory.

The central claim: on F-ing's semantic signatures, abstract types are hoisted, so row operations
never need avoidance. Row modules are then a _mode of use of plain Fω_: they elaborate into
F-ing's own target, and soundness is inherited.

# Research targets

1. *Row operations on signatures with abstract types.* Semantics of extension, removal,
   difference, override, join and dependent extension, and the distinction between override and
   `where type`. _Done (Layer 1)._

2. *Join as sharing.* The join as the semantic counterpart of SML `sharing`, and as the greatest
   lower bound of its operands. _Done for a monomorphic core at kind Ω._

3. *Unrooted abstract types.* Hiding a type's name while keeping it abstract, with matching that
   stays sound and complete. _Done at kind Ω._

4. *Row-polymorphic functors.* Row variables in functor domains, matching with a tail variable,
   lacks constraints, and elaboration into plain Fω. _Layer 2, not started._

5. *Abstract rows.* The row counterpart of abstract types: a signature hides which components
   exist, while the implementation still sees them. With row-polymorphic functors, Layer 2 has
   both quantifiers over rows, as F-ing has both over types. _Layer 2, after row-polymorphic
   functors._

6. *The representation invariant.* Coercive subtyping keeps a module's run-time fields exactly
   equal to its static ones; this is what makes rows sound next to width subtyping.
   _Proved for Layer 1; to be carried through Layer 2._

7. *Limits of the design.* How far it extends to a polymorphic core, higher kinds and applicative
   functors, and where principality or the greatest-lower-bound property fail.

# Deliverables

- *A Lean 4 formalization* of Layers 1 and 2: executable operations, matcher and elaborator, with
  soundness theorems and no `sorry`.
- *A precise specification* of each layer.
- *A self-contained account of the design:* motivation, semantics, worked examples, the theorems
  with their Lean names, and comparison with prior work.
