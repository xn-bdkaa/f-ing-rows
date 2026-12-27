# F-ing Rows

Row variables for ML modules, with proofs in Lean 4.

**Website: <https://xn-bdkaa.github.io/f-ing-rows/>**

This is research, not a language to write programs in. It has two parts:

* **Rows in ML signatures.** A functor can pass through components that it does not name, and a signature can hide which components exist.
  Lean: `RowModules/`. Paper draft: [`docs/paper.md`](docs/paper.md).
* **Type inference for modules as records**, after Rossberg's 1ML. With rows and five rules on dropping and adding fields, every typable program has a best type, and an algorithm finds it.
  Lean: `OneML/`. Paper draft: [`docs/inference-paper.md`](docs/inference-paper.md).

What is proved, what is only tested, and what is open: [Results](https://xn-bdkaa.github.io/f-ing-rows/results/) and [Type Inference](https://xn-bdkaa.github.io/f-ing-rows/inference/).

## Building

The proofs need Lean 4 (built with 4.38.0-pre) and no other library:

    lake build            # rows in ML signatures
    lake build OneML      # type inference

## Other directories

* `1ml/`: a modified copy of [Rossberg's 1ML prototype](https://github.com/rossberg/1ml), with rows; see [`1ml/rows/NOTES.md`](1ml/rows/NOTES.md)
* `inference/`: random tests of the inference rules
* `docs/`: drafts, design notes, and a survey of [related work](docs/prior-art.md)
* `site/`: the website's sources

## Licence

[Apache 2.0](LICENSE). `1ml/` is © Andreas Rossberg, under the same licence, with our changes.
