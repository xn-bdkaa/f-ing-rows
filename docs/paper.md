# F-ing Rows: a draft

*First full draft, 2026-12-24. Work in progress.*

## Abstract

A functor that extends its argument returns only what its signature names; what else the argument had is lost. Programmers repair this by
including the argument again, but not when functors are built on functors, and not when a signature should say that there is more without
saying what. Row variables solve such problems for records. We add them to ML signatures, next to abstract types: a functor can be polymorphic in the
components it does not name, and a signature can hide which components there are.

The language elaborates into System F. If rows may stand for anything, subtyping is undecidable. We therefore require that rows contain no
components that bind rows themselves, and give a checker and an elaborator that always terminate. They are sound, and coincide with a fragment of F-ing modules on programs without
rows. When functor signatures are compared, rows have to be found; we show that our search is complete for signatures that bind nothing inside, up to a
size limit in one case. Hidden components cannot be observed by clients, and neither can the checker's choice of rows, under similar conditions. All of this is mechanized in Lean 4, and the
checker that we verify is the one that runs our examples.

## Contents

| | |
|---|---|
| 1. Introduction | [paper-intro.md](paper-intro.md) |
| 2. Rows by example | [paper-examples.md](paper-examples.md) |
| 3. The system | [paper-system.md](paper-system.md) |
| 4. If rows may contain anything, subtyping is undecidable | [paper-undecidability.md](paper-undecidability.md) |
| 5. Plain rows; Appendix A: Levels | [paper-levels.md](paper-levels.md) |
| 6. Finding rows | [paper-checking.md](paper-checking.md) |
| 7. What programs can rely on | [paper-guarantees.md](paper-guarantees.md) |
| 8. Mechanization; 9. Related work; 10. Limits | [paper-rest.md](paper-rest.md) |
| Appendix B: The full language | [paper-appendix.md](paper-appendix.md) |

Each file ends with notes that say where its claims are in the Lean development, and what is still to be checked.
