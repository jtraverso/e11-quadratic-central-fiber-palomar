# A Quadratic Model with Strict Normal Crossings for an Explicit Toric Pencil

Juan Pablo Traverso Gianini · Research note · December 3, 2026

[English research note](01_manuscript/note-en.pdf) · [Markdown](01_manuscript/note-en.md) · [LaTeX](01_manuscript/note-en.tex)

[Source manifest](source-map.json) records the theorem's transitive project sources extracted from E11 revision R261. The manuscript describes the precise statement and the relationship between the formal development and the mathematical result.

## Reproduction

This port uses Lean 4.35.0. The Mathlib revision
`56a005855ea17e0b0958f73ec801ae140b0a1679` is pinned in the Lake configuration
and manifest. From the repository root, run:

```text
lake exe cache get
lake build Replay Challenge PalomarSolution
```

`Replay.lean` imports the pointed germ and the global quadratic model. Its
axiom checks cover the model, the literal central fiber, and the quartic
and original parameter under the pointed-germ comparison. The source
manifest records provenance from the original Lean 4.28.0 snapshot. The
Lean 4.35.0 replay, challenge, and solution build successfully.

The Palomar submission compares
`E11Palomar.quadratic_model_and_pointed_germ` in `Challenge.lean` and
`PalomarSolution.lean`. The statement includes the global quadratic model,
coverage over the exceptional locus where $B=0$, the scheme-theoretic
strict normal crossings fiber, and the pointed completion on the original
base. The local axiom audit of the joint result reports `propext`,
`Classical.choice`, and `Quot.sound`. Independent Comparator verification
is pending.

The release contains the research note and the local Lean modules imported by the replay, challenge, and solution. To verify an individual source digest, hash its committed Git blob (for example, `git show HEAD:E11Paper1/OriginalFinalT1.lean | sha256sum` in a byte-preserving shell). The manuscript manifest uses the same convention.
