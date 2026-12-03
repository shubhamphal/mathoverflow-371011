# Total Variation Asymptotics and Phase Transition for the Kubilius Model in Higher Sieve Dimension (MathOverflow 371011)

**Authors:** Shubham Milind Phal and Gemini (Google DeepMind)
**License:** Apache-2.0
**Lean Toolchain:** `leanprover/lean4:v4.35.0-rc2` (Mathlib `v4.35.0-rc2`)

## Overview

This repository contains a complete, self-contained, elementary Lean 4 formalization and companion AMS LaTeX paper resolving [MathOverflow Question 371011](https://mathoverflow.net/questions/371011) (*"Kubilius model in higher sieve dimension?"*, posed by H. A. Helfgott on September 6, 2020) and determining the sharp dimension-uniform total variation behavior of the higher-dimensional Kubilius model across all sieve dimensions $\kappa \ge 1$.

For $\kappa \ge 1$, $a = (a_1, \dots, a_\kappa) \in \mathbb{Z}^\kappa$, and $2 \le y \le x$, let $P_{x,y,a}$ denote the empirical joint distribution of the prime congruence indicators $(\mathbf{1}_{n \equiv a_i \pmod p})_{p \le y,\, 1 \le i \le \kappa}$ for a uniformly random integer $n \in \{1, \dots, \lfloor x \rfloor\}$, and let $Q_{y,a}$ denote the corresponding higher-dimensional Kubilius product distribution across all primes $p \le y$ (retaining small and full primes $p \le 2\kappa$ as well as duplicate shifts). Writing $u = (\log x) / (\log y)$ and $u_\kappa = (\log x) / (\kappa \log y) = u / \kappa$, the formalization establishes:

1. **Dimension-uniform Tenenbaum-sharp upper bound** (`Mathoverflow371011.LocalSieveModel.sieveTV_le_tenenbaum_uniform`, `Mathoverflow371011.kubiliusTV_le_tenenbaum_uniform`): for every $\varepsilon \in (0, 1)$, there exists $A = A(\varepsilon) \ge 1$ independent of $\kappa, a, x, y$ such that $d_{\mathrm{TV}}(P_{x,y,a}, Q_{y,a}) \le (u_\kappa / A)^{-(1 - \varepsilon) u} + x^{-1 + \varepsilon}$ whenever $u_\kappa \ge A$ (proved generally for any $\kappa$-dimensional local residue-partition model `Mathoverflow371011.LocalSieveModel`), together with the explicit bound $5 (u_\kappa / 11000)^{-u / 10} + x^{-1 / 4}$ for $u_\kappa \ge 12000$ (`Mathoverflow371011.kubiliusTV_le_explicit`).
2. **Unconditional resolution of Helfgott's questions and elimination of $(\log y)^\kappa$** (`Mathoverflow371011.mathoverflow_371011`, `Mathoverflow371011.kubiliusTV_le_exp_uKappa`, `Mathoverflow371011.kubiliusTV_le_superexp_uKappa`, `Mathoverflow371011.kubiliusTV_le_exp_kappa_mul_exp_u`, `Mathoverflow371011.kubiliusTV_le_fixed_kappa_tenenbaum`): establishes $d_{\mathrm{TV}} \le e^{3300} e^{-u_\kappa / 10}$, $d_{\mathrm{TV}} \le C_0 (u_\kappa^{-u_\kappa / 20} + x^{-1 / 20})$, $d_{\mathrm{TV}} \le e^{3300 \kappa} (e^{-u / 10} + x^{-1 / 10})$, and $d_{\mathrm{TV}} = O_{\kappa, \varepsilon}(u^{-(1 - \varepsilon) u} + x^{-1 + \varepsilon})$ uniformly across all $a \in \mathbb{Z}^\kappa$ and $2 \le y \le x$.
3. **Sharp phase transition at $u_\kappa = 1$ and matching supercritical and parity lower bounds** (`Mathoverflow371011.kubiliusTV_ge_one_sub_subcritical`, `Mathoverflow371011.exp_kappa_prefactor_sharp`, `Mathoverflow371011.not_uniform_exp_u`, `Mathoverflow371011.kubiliusTV_ge_tenenbaum_lower`, `Mathoverflow371011.kubiliusTV_odd_ge_inv`): for $a_{\mathrm{std}} = (0, \dots, \kappa - 1)$, proves $d_{\mathrm{TV}} \ge 1 - 15 / (\eta^2 \kappa) - y^{-\eta \kappa / 4}$ when $u_\kappa \le 1 - \eta$ and $y \ge \max(e^{48 / \eta}, (2\kappa)^{4 / \eta})$, forces $\Phi(\kappa) \ge \frac{1}{8} e^{c\kappa / 2}$ ($\kappa \ge 120$) and refutes $\kappa$-uniform $O(e^{-c u} + x^{-c})$, proves $d_{\mathrm{TV}} \ge (B u_\kappa)^{-(1 + \varepsilon) u}$ when $u_\kappa \ge 4 / \varepsilon$ and $y \ge (B \kappa u_\kappa)^{8 / \varepsilon}$, and proves $d_{\mathrm{TV}}(P_{2m+1, y, a}, Q_{y, a}) \ge 1 / (2(2m + 1))$.

## Repository Structure

- `Mathoverflow371011.lean` (7,029 lines): complete, self-contained Lean 4 proof over 7 selective elementary Mathlib modules (zero `sorry`, zero custom axioms, zero `decide` or `native_decide`, zero heartbeat overrides; strictly standard axioms `propext`, `Classical.choice`, `Quot.sound`).
- `Challenge.lean` (230 lines) and `Solution.lean` (3 lines): pure-Mathlib comparator harness and `comparator.json` covering all 16 exported theorems.
- `paper/mathoverflow_371011.tex` and `paper/mathoverflow_371011.pdf`: self-contained AMS `amsart` manuscript with full proofs, exact numerical table, and declaration-level Lean 4 alignment.
- `formalization.yaml`: schema-v0.4 Palomar metadata record.

## Building and Verification

```bash
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
python3 scripts/check-lean-sources.py
```
