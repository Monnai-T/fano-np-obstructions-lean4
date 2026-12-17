# Lean 4 Formalization: Multiplicity Dilution, Parseval Concentration, and Differential-Integral Obstructions for NP via Fano Product Spaces

This repository provides the complete Lean 4 formal verification suite (7 self-contained modules covering 17 core theorems and lemmas, zero `sorry` placeholders) accompanying the preprint archived on Zenodo:

> **Multiplicity Dilution, Parseval Concentration, and Differential-Integral Obstructions for $\mathrm{NP}$ via Fano Product Spaces**  
> Preprint (Zenodo): [https://doi.org/10.5281/zenodo.25302506](https://doi.org/10.5281/zenodo.25302506)

---

## Overview

In the companion preprint, we establish a unified framework of multiplicity-dilution, spectral, and differential-integral obstructions for high-multiplicity witness clusters embedded in $M$-fold Fano product spaces $\mathcal{I} = (\mathbb{F}_2^3 \setminus \{0\})^M$ of odd cardinality $7^M$, proving that $\mathrm{NP} \not\subseteq \mathrm{P/poly}$ and $\mathrm{P} \neq \mathrm{NP}$ via the $\mathrm{NP}$-complete problem $\mathrm{FANO\text{-}EXT\text{-}SAT}$.

### Main Results in the Paper
- **Theorems 1–3 (Multiplicity Dilution):** Local reversible circuits ($2T + 1  0$, and advantage-to-success-probability bound $2A \le N + \delta$. |
| **`FanoExtSatNP.lean`** | **Definition 4.1** ($\mathrm{NP}$-Completeness of $\mathrm{FANO\text{-}EXT\text{-}SAT}$) | Polynomial-time verifier equivalence ($\mathrm{FANO\text{-}EXT\text{-}SAT} \in \mathrm{NP}$), 3-SAT clause to Fano gadget equivalence, and soundness/completeness of the 3-SAT reduction. |

---

## Citation

If you refer to this repository or the companion preprint, please cite the Zenodo archive:

```bibtex
@misc{fano_np_obstructions_2026,
  title        = {Multiplicity Dilution, Parseval Concentration, and Differential-Integral Obstructions for NP via Fano Product Spaces},
  year         = {2026},
  howpublished = {Zenodo},
  doi          = {DOI 10.5281/zenodo.25302506},
  url          = {https://doi.org/10.5281/zenodo.25302506}
}
```
### Main Results Verified in This Suite

- **Fano Product Character Sums & Multiplicity Dilution (Lemma 2.1):** Exact evaluation of local and global character sums $\sum_{x \in F^M} (-1)^{\langle \delta, x \rangle} = 7^{M - \mathrm{wt}_g(\delta)}(-1)^{\mathrm{wt}_g(\delta)}$, yielding exponential decay $(-1/7)^{\mathrm{wt}_g(\delta)}$ under uniform Fano sampling (`FanoObstructions.lean`, `FanoProductCharacter.lean`).
- **Affine Decision-Tree Locking & Gadget Survival (Theorem 1):** Exact binary decision-tree leaf count $2^{2T}$ for $T$ Toffoli gates, maximum affine constraint rank $2T + 1$, and survival of at least $D - (2T + 1) \ge 1$ unconstrained active gadgets whenever $2T + 1 < D$ (`FanoAffineLocking.lean`).
- **Origin-Exclusion & Universal Gate Expansion (Theorem 2 & Remark 3.1):** Verification of the origin-exclusion polynomial $P_{\mathrm{Fano}}(x) = (1+x_1)(1+x_2)(1+x_3)$ on $F$, exact multilinear expansion $c_0 + c_1 A + c_2 B + c_3(A \land B)$ for all 16 two-input Boolean connectives with $|c_3| \le 2$, and exact valid shift count $|F \cap (F \oplus x)| = 6$ (`FanoObstructionsExt1.lean`).
- **Gadget Weight Reverse Triangle Inequality (Lemma 3.1 & Corollary 1 Core):** Protection distance lower bound $\mathrm{wt}_g(\delta \oplus \omega) \ge D - \mathrm{wt}_g(\omega)$ preserving high-weight global parity masks against low-weight frequency shifts (`FanoGadgetWeight.lean`).
- **Selector, Cycle Support & Discrete Derivative Exposure (Theorems 3 & 4):** Bounded amplitude ($\le 4/7$) on 1-bit linear leaf selectors, bounded simultaneous support ($\le 2$) on distinct 2-bit cycle vertices, and exact elimination of constant bias via discrete derivatives $D_v L(x) = \langle \delta, v \rangle$ (`FanoObstructions.lean`).
- **Quadratic Integral Lemma (Lemma 4.2):** Proof over $\mathbb{F}_2^n$ that if the first discrete derivative $D_v f(x)$ is affine-linear in $x$ for every direction $v$, then all third discrete derivatives vanish identically and all multilinear ANF coefficients of degree $\ge 3$ vanish ($\deg(f) \le 2$) (`FanoDifferentialIntegral.lean`).
- **Parseval Concentration & Final Contradiction (Theorem 5 & Corollary 1):** Single-mode Parseval energy bounds, pigeonhole Fourier concentration lower bounds, and the strict triangle-inequality error gap $G - \varepsilon > 0$ against quadratic approximations (`FanoFinalContradiction.lean`).

---

## Acknowledgments

Google's Gemini was used to generate the Lean 4 formalization scripts (mechanically verified by the Lean 4 kernel without `sorry`). Main mathematical formulations were conceived and verified by the author.
