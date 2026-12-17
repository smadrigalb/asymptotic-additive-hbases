# Asymptotic Optimality for Finite Additive $h$-Bases, the Postage Stamp Problem, and Directed Circulant Graphs

**Author:** Sergio Madrigal  

Formal Lean 4 certification and independent Python 3 verification suite accompanying the manuscript:

> *Asymptotic Optimality for Finite Additive $h$-Bases, the Postage Stamp Problem, and Directed Circulant Graphs*

## Summary of Results

We determine the exact leading asymptotic constants as $h \to \infty$ for three classical extremal problems:
1. **Global postage stamp problem** (strictly non-negative additive $h$-bases of $[0, n]$):
   $$\lim_{h \to \infty} \frac{1}{h} \liminf_{n \to \infty} \frac{F_h(n)}{n^{1/h}} = \lim_{h \to \infty} \frac{1}{h} \limsup_{n \to \infty} \frac{F_h(n)}{n^{1/h}} = \frac{1}{e}.$$
2. **Minimum additive $h$-bases of finite cyclic groups $\mathbb{Z}/N\mathbb{Z}$** and **directed circulant graphs**:
   $$\lim_{h \to \infty} \frac{1}{h} \liminf_{N \to \infty} \frac{F_h(\mathbb{Z}/N\mathbb{Z})}{N^{1/h}} = \lim_{h \to \infty} \frac{1}{h} \limsup_{N \to \infty} \frac{F_h(\mathbb{Z}/N\mathbb{Z})}{N^{1/h}} = \frac{1}{e}, \qquad \lim_{h \to \infty} R_D^-(h) = e.$$
3. **Explicit small-order records:** Four finite strict-index $h$-sum covers ($W_2$ in $\mathbb{Z}/56\mathbb{Z}$, $W_3$ in $\mathbb{Z}/63\mathbb{Z}$, $W_4$ in $\mathbb{Z}/97\mathbb{Z}$, $W_5$ in $\mathbb{Z}/310\mathbb{Z}$) strictly improve the best published asymptotic bounds for cyclic $h$-bases / directed circulant graphs at $h \in \{2,3,4,5\}$ (including Ben Green's Problem 33 at $h=2$: $L_D^-(2) \ge 7/18$, $L_S^-(2) \le \sqrt{18/7} \approx 1.603567$) and for the classical non-negative postage stamp problem at $h \in \{3,4,5,6\}$.

## Repository Contents

| File | Description |
| --- | --- |
| `AsymptoticAdditiveHBases.lean` | Standalone Lean 4 formalization (zero external dependencies, zero `sorry`, zero warnings, zero custom axioms). |
| `verify_asymptotic_hbases.py` | Independent deterministic Python 3 verification script (standard library only, 7 verification suites). |
| `asymptotic_additive_hbases.tex` | LaTeX source of the manuscript (optional if included). |
| `asymptotic_additive_hbases.pdf` | Compiled PDF of the manuscript (optional if included). |

## Reproducing the Verification

### 1. Formal Lean 4 Certification

Tested with **Lean 4.37.0** (no Mathlib or external packages required):

```bash
lean AsymptoticAdditiveHBases.lean
```

This terminates with exit code `0` and zero warnings, and prints `#print axioms` for all 30 certified theorems:
- **18 structural and soundness theorems** (`cyclotomic_unit_diff`, `CRing.vandermonde_invertible`, `cyclotomic_vandermonde_unimodular`, `base_t_carry_reduction`, `crt_amplification`, `nonneg_base_b_transfer`, `trivial_base_r_basis`, `fin_cauchy_schwarz`, `stage1_second_moment_exists`, `stage1_moment_algebra`, `greedy_covering_exists`, `asymptotic_w_lower`, `asymptotic_w_upper`, `isStrictSumCover_sound`, `record_seed_h2_cover..h5_cover`) depend solely on the standard Lean 4 foundations `[propext, Classical.choice, Quot.sound]`.
- **12 finite seed and record certificates** (`record_seed_h2..h5`, `beats_BEL_h2..h5`, `beats_postage_h3..h6`) are kernel-verified via `decide` with **no axioms at all**.

See Section 8 of the manuscript for the exact boundary between mechanized proofs and paper proofs.

### 2. Independent Python 3 Verification

Requires Python 3 (standard library only; runs in under 1 second):

```bash
python3 verify_asymptotic_hbases.py
```

## License

- Code (`AsymptoticAdditiveHBases.lean`, `verify_asymptotic_hbases.py`): **MIT License** (see `LICENSE`).
- Manuscript (`asymptotic_additive_hbases.tex`, `asymptotic_additive_hbases.pdf`): **CC BY 4.0**.
