# Paper 1: Higher-Order Additive Matching in Two Attention Layers

Self-contained **pdfLaTeX** manuscript prepared for submission to [Hexagon](https://hexagonmath.org), packaging the Lean-verified counterexample to the public-position reading of Sanford–Hsu–Telgarsky Conjecture 19 at linear moduli together with the full general finite-abelian $k$-Match two-layer construction, matching single-layer lower bounds, uniform depth separations, and spectral transfer / kernel rank results.

## Files in this package

| File | Purpose |
| --- | --- |
| [main.tex](main.tex) | Self-contained AMS pdfLaTeX source (inline TikZ figures and bibliography; zero external file dependencies; compiles cleanly with zero warnings under TeX Live `pdflatex`). |
| [main.pdf](main.pdf) | Compiled 20-page PDF built from `main.tex`. |
| [HEXAGON_AI_DISCLOSURE.md](HEXAGON_AI_DISCLOSURE.md) | Supplementary AI assistance and formal-verification provenance statement for Hexagon upload. |
| [HEXAGON_SUBMISSION.md](HEXAGON_SUBMISSION.md) | Submission checklist and ready-to-paste metadata for the Hexagon upload form. |

## Rebuilding the PDF

From this directory with any standard TeX Live distribution containing `pdflatex`, `amscls`, `lmodern`, `mathtools`, `booktabs`, `enumitem`, `microtype`, `pgf` (TikZ), `xcolor`, `geometry`, and `hyperref`:

```sh
pdflatex -interaction=nonstopmode main.tex
pdflatex -interaction=nonstopmode main.tex
pdflatex -interaction=nonstopmode main.tex
```

## Formal verification and source lineage

Every mathematical theorem in [main.tex](main.tex) is machine-checked in Lean 4.24.0 + Mathlib v4.24.0 within this repository:

- **Modular Lean core:** [work/](../../work/README.md) (349 modules) and [LinearModuli.lean](../../sprint/LinearModuli.lean).
- **Standalone single-file editions:** [AdditiveMatching.lean](../../work/standalone/AdditiveMatching.lean) (972 checked declarations; logs in [modular.log](../../foundations/additive-matching-i-v/verification/modular.log) and [single.log](../../foundations/additive-matching-i-v/verification/single.log)) and [LinearModuli.lean](../../work/standalone/LinearModuli.lean) (audit log in [LinearModuli.txt](../../work/standalone/LinearModuli.txt)).
- **Independent numerical checks:** [shared_results.txt](../../work/shared_results.txt) (`check_shared.py`, Arb ball arithmetic) and [distinct_results.txt](../../work/distinct_results.txt) (`check_distinct.py`, 7,523 multisets).
- **Prior drafts preserved in this repo:** [Original two-layer positional proof](../../foundations/two-layer-positional/PROOF.md) and [Volume I Typst source](../../foundations/additive-matching-i-v/papers/Two-Layer-Additive-Matching.typ).
