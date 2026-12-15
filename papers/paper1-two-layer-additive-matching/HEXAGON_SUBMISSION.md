# Hexagon Submission Guide — Paper 1

Ready-to-use metadata and verification checklist for uploading Paper 1 to [hexagonmath.org](https://hexagonmath.org).

## 1. Upload Package

Hexagon accepts **pdfLaTeX source files only** (no Typst or LuaLaTeX).

- **Primary source file:** [main.tex](main.tex) — completely self-contained (starts with `\pdfoutput=1`, uses only standard TeX Live packages: `fontenc`, `lmodern`, `geometry`, `amsmath`, `amssymb`, `amsthm`, `mathtools`, `booktabs`, `array`, `enumitem`, `microtype`, `xcolor`, `tikz`, `hyperref`; inline TikZ figures and inline `thebibliography`).
- **Optional supplementary AI disclosure:** [HEXAGON_AI_DISCLOSURE.md](HEXAGON_AI_DISCLOSURE.md).
- You may upload `main.tex` directly or upload a `.tar.gz` containing `main.tex` (and `HEXAGON_AI_DISCLOSURE.md` in the supplementary AI metadata field).

## 2. Form Metadata (Copy–Paste)

- **Title:**  
  `Higher-Order Additive Matching in Two Attention Layers: A Formal Counterexample to the Public-Position Reading of Conjecture 19 and a Sharp Depth Separation`

- **Suggested Subject Categories:**
  - Primary: `cs.CC` (Computational Complexity)
  - Secondary: `cs.LG` (Machine Learning), `math.CO` (Combinatorics)

- **Abstract:**
  > Given a sequence $x_0,\dots,x_{N-1}$ in a finite abelian group $G$ of order $M$ and an order $k = d + 1 \ge 1$, the additive matching problem asks each position $i$ whether---and how many---witness tuples $(j_1,\dots,j_d)$ satisfy $x_i + x_{j_1} + \dots + x_{j_d} = 0$ in $G$. For $k=3$ and $G=\mathbb{Z}/M\mathbb{Z}$, this is the Match3 task of Sanford, Hsu, and Telgarsky (NeurIPS 2023), who proved a linear single-layer lower bound (Theorem 7) and proposed Conjecture 19 asserting a universal polynomial lower bound $mpHD = \Omega(N^c)$ for multilayer transformers across all $M \ge N+1$.
  >
  > We construct an explicit two-layer bidirectional softmax attention network with public row positions and no added tokens that recovers every exact count---and hence every Boolean decision---simultaneously across all rows, for every finite abelian group $G$, every order $k \ge 1$, and under both witness conventions: ordered $d$-tuples with index reuse and unordered $d$-subsets of indices excluding the target $i$ (retaining duplicate symbols at other positions). Setting $C = \lceil M/N \rceil$ and $L = k \max(2,\lceil \log_2 \max(M,N+3)\rceil)$, the network achieves width $m \le 300CL$, head count $H = 2C(48L+1)+1$, word budget $p = 768L$, depth $D = 2$, and resource product $W = mpHD \le 5 \times 10^7 C^2 L^3 = O(C^2 k^3 \log^3(M+N))$, valid simultaneously under both boundary output rounding and internal fixed-grid rounding. In particular, for every fixed $C \ge 2$ and $\delta > 0$, all sufficiently large $N$ satisfy $W = O(C^2\log^3 N) < N^\delta$ uniformly over all linear moduli $N < M \le CN$. This refutes the public-position reading of Conjecture 19 in the linear-modulus regime, while leaving open both the strictly position-free scalar reading and the quartic regime $M = N^4$.
  >
  > We pair this upper bound with self-contained single-layer lower bounds over cyclic groups $M > N$: for exact real softmax with monotone coordinatewise output quantization to at most $2^p$ values (allowing target-dependent layers and arbitrary positional scores), any single-layer solver satisfies $N \le 4096(k-1)Hmp$ for all $k \ge 3$ and $N \ge 8(k-1)k$ under either witness convention, and $N \le 1024Hmp$ for reuse Match3 ($N \ge 8$). Across $N < M \le 2N$ and $3 \le k \le \lceil\log_2(2N)\rceil$, this yields a uniform exponential depth separation between two layers ($O(\log^6 N)$, or $O(\log^3 N)$ at fixed $k$) and one layer ($\Omega(N/\log N)$, or $\Omega(N)$ at fixed $k$). A companion fixed-grid lower bound yields an explicit separation at $M=2N$ for all $N \ge 2^{48}$. Finally, we isolate the reusable dense Fourier attention layer, prove a two-pass spectral transfer theorem, and record a sharp rank-$M$ barrier for vocabulary-wide separable approximations. Every theorem in this paper is machine-checked in Lean 4.24.0 with Mathlib v4.24.0 using only standard foundations (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` or custom axioms.

- **Comments / Verification Summary (optional field):**  
  `20 pages, 2 TikZ figures, 5 tables. All main theorems machine-checked in Lean 4.24.0 + Mathlib v4.24.0 (0 sorry, standard axioms only); formal proofs and numerical checks at https://github.com/georgevenven/Match3-Research`

## 3. Pre-Submit Human Checklist

- [ ] Sign in to [hexagonmath.org](https://hexagonmath.org) with your ORCID iD.
- [ ] Optional: add affiliation / email / ORCID inside `main.tex` (`\address`, `\email`) if desired.
- [ ] Select the AI-generation and human-comprehension disclosure answers matching your personal review of the text and proofs, and attach [HEXAGON_AI_DISCLOSURE.md](HEXAGON_AI_DISCLOSURE.md) as supplementary provenance if desired.
- [ ] Choose your preferred paper license (e.g., CC BY 4.0) and Hexagon distribution / AI-training option (`nonexclusive-distrib` or `nonexclusive-distrib-no-ai-training`).
- [ ] Verify the PDF preview compiled by Hexagon's pdfLaTeX server matches [main.pdf](main.pdf) (20 pages, 2 figures, 5 tables).
