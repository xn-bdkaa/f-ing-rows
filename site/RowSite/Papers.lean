import VersoBlog
import RowSite.Blocks
open Verso Genre Blog

#doc (Page) "Papers" =>

Two drafts. They are work in progress: neither has been peer reviewed, and the text may still change. The
theorems are proved in Lean, with the exceptions that each paper names.

# F-ing Rows

[Read the draft](papers/rows/)

Rows in ML signatures, next to abstract types. A functor can be polymorphic in the components it does not
name, and a signature can hide which components there are. The paper gives the rules and the
translation to System F, and proves that subtyping is undecidable if rows may stand for anything. With one restriction on
rows, the checker always terminates. The paper then says when it finds all the rows it should, and
what clients cannot observe.

[Notes](https://github.com/xn-bdkaa/f-ing-rows/blob/main/docs/paper-notes.md): where each claim is
in the Lean development, and what is not checked.

# Principal types for modules as records

[Read the draft](papers/inference/)

Type inference for a language in the style of 1ML, where modules are records and functors are functions. Rows alone do
not give every program a best type. With six rules on where fields are dropped, added
and included, they do. The proof overlays all types of a program. An algorithm finds the best type and always
stops.

[Notes](https://github.com/xn-bdkaa/f-ing-rows/blob/main/docs/inference-paper-notes.md): what has been
checked, and how.
