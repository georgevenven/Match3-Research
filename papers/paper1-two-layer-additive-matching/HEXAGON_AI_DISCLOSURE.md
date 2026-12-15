# AI Assistance and Verification Provenance Disclosure

**Manuscript:** *Higher-Order Additive Matching in Two Attention Layers: A Formal Counterexample to the Public-Position Reading of Conjecture 19 and a Sharp Depth Separation*  
**Companion Repository:** `https://github.com/georgevenven/Match3-Research`

## 1. Role of AI Systems

Large language models (LLMs) were used extensively across the research lifecycle of this manuscript, including:

- exploring proof strategies (character charts for arbitrary finite abelian groups, shared real-exponential phase bases, balanced half-split softmax denominator recovery, single-index Newton exclusion, and self-contained integer-constant comparison-rectangle lower bounds);
- writing and iterating on the Lean 4.24.0 / Mathlib v4.24.0 formalization;
- generating independent Python / Arb numerical cross-checks (`check_shared.py` and `check_distinct.py`); and
- converting, synthesizing, and typesetting the manuscript in AMS pdfLaTeX.

## 2. Independent Machine Verification

Every formal mathematical theorem in Sections 3–8 of `main.tex` is checked independently by the Lean 4.24.0 kernel against the explicit definitions in the companion repository:

- **Toolchain:** Lean 4.24.0 and Mathlib v4.24.0 (pinned in `work/lean-toolchain` and `work/lake-manifest.json`).
- **Proof hygiene:** Zero occurrences of `sorry`, `admit`, `axiom`, `unsafe`, or `native_decide`.
- **Axiom audit (`foundations/additive-matching-i-v/verification/modular.log` and `single.log`):** 972 explicitly audited declarations across the modular and single-file builds (969 depending solely on `[propext, Classical.choice, Quot.sound]` and 3 axiom-free).
- **Linear-modulus Conjecture 19 corollary (`work/standalone/LinearModuli.txt`):** Standalone SHA-256 `7e007047ba73eee9c4bfd0375beda9268ce48d1e08fb8e3c323997c6c65bad4f`; all 3 audited declarations (`FiniteGroups.cyclic`, `LinearModuli.linear_range`, `LinearModuli.subpower`) depend strictly on `[propext, Classical.choice, Quot.sound]`.

## 3. Separation of Machine-Checked Claims from Paper-Level Exposition

To prevent ambiguity during review, the manuscript explicitly distinguishes:

1. **Machine-checked results (Lean 4.24.0):** All main theorems and corollaries (Theorem 6.3, Corollary 6.4, Theorems 7.3–7.5, Corollaries 7.6–7.7, Theorem 8.1, and Proposition 8.2), exact matrix dimensions, output alphabet bounds (`|A| <= 2^(384L+2)`), fixed-grid integer tick bounds (`<= 2^(384L)`), and the resource expression `W = mpHD`.
2. **Paper-level accounting (not formalized inside Lean):** Section 6.4 (Table 4) gives a conservative signed-integer register audit verifying that all intermediate values inside the shared row-local maps fit within `768L` signed bits.
3. **Scope and interpretation boundaries:** Section 1.4 explicitly notes that Lean verifies our theorems relative to the formalized attention models; interpreting whether Sanford–Hsu–Telgarsky Conjecture 19 permits public row positions (versus strict scalar-only position-free inputs) is a mathematical judgment outside the kernel. The position-free case and the quartic regime `M = N^4` are explicitly marked open in this paper.
