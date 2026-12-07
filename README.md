# Linear Subcritical Law, Exact Cauchy–Binet–Sion Spectral Tail Confinement, Tight Fractional Kolmogorov Widths, Two-Sided Real-vs.-Complex Factor-2 Duality, and Universal Ky Fan Tail Decay for Quantum $k$-Antidistinguishability

Standalone manuscript, zero-import Lean 4.36.0 formalization (30 substantive constructive theorems, `0 sorry`, `0 Classical.choice`), AST-pure zero-float exact-$\mathbb{Q}$ verification suite (`C01–C16`), adversarial `pytest` battery, and deterministic 300-DPI figures.

## Main Results
1. **Theorem 1 (Universal Cauchy–Binet–Sion Spectral Tail Law & Non-Pivot $\Theta(\sqrt{k})$ Confinement):**
   For any weighted $k$-secant family $\{(\alpha_i, v_i)\}_{i=1}^n \subset \mathbb{C}\times\mathbb{C}^m$, combining the Matrix Determinant Lemma ($\det(G_S + \alpha_S\alpha_S^*) \ge 2\det(G_S)$), Cauchy–Binet ($e_k(\tilde{\Sigma}) \ge 2 e_k(\Sigma)$), Fischer's inequality ($e_k(\tilde{\Sigma}) \le e_k(\Sigma) + A e_{k-1}(\Sigma)$), and the universal symmetric polynomial identity $k e_k(\lambda) \ge (\sum_{j=k}^m \lambda_j) e_{k-1}(\lambda)$ proves $\operatorname{Tail}_k(\Sigma(p)) \le k \sum_{i=1}^n p_i |\alpha_i|^2$ for all $p \in \Delta_n$ — attaining **exact equality** on every regular $m$-simplex ($m \ge k$). By Sion's Minimax Theorem, the fractional Kolmogorov $(k-1)$-width obeys $d_{k-1}^{\mathrm{frac}}(X) \le \sqrt{k}\, M$ (exact!), and spectral threshold rounding at $\tau = 1/2$ yields a non-pivot subspace of dimension $\le 2k - 2$ and radius $\le \sqrt{2k}\, M$, shattering Cycle #10's pivot barrier $R_{\mathrm{pivot}}(k) \ge k$ down to $O(\sqrt{k})$ and matching the exact regular $k$-simplex non-pivot width $d_{k-1}(\Delta_k) = \sqrt{k + \mathbf{1}_{2\mid k}}$ within $\sqrt{2}$.
2. **Theorem 2 (Rank-Free $\lambda_a$-Averaging & Linear Subcritical Law $\limsup (\ln n)(1 - c_{\mathrm{opt}}^{\mathbb{C}}(n, k)) \le \kappa_* k$):**
   Applying Theorem 1 across all $r = \rank(Z_+)$ positive eigendirections and averaging with weights $\lambda_a$ ($\sum_{a=1}^r \lambda_a = 1$) cancels $\lambda_a$ and $r$ identically, yielding $\operatorname{Tail}_k(\Sigma_{\tilde{v}}(p)) \le k\sum p_i \|u_i\|_2^2 \le k$. Spectral $\tau$-threshold rounding ($\tau \downarrow 0^+$) collapses the subcritical upper bound from $\kappa_* 4^k k^3$ (Cycle #9) and $\kappa_* O(k^5)$ (Cycle #10) all the way to the linear law $\kappa_* k$ ($< 10.58$ at $k=2$, $< 15.87$ at $k=3$, $< 52.89$ at $k=10$ — $1.05\times 10^8\times$ tighter than Cycle #9 and $1{,}749\times$ tighter than Cycle #10).
3. **Theorem 3 (Real Ellipsoid Half-Exponent Law & Complete Two-Sided Factor-$2$ Real-vs.-Complex Duality):**
   Over $\mathbb{R}^{m_0}$, the truncated ellipsoid volume ratio carries exact exponent $1/2$ per coordinate relative to $\mathbb{C}^{m_0} \cong \mathbb{R}^{2m_0}$, halving the real upper constant unconditionally to $\limsup (\ln n)(1 - c_{\mathrm{opt}}^{\mathbb{R}}(n, k)) \le \frac{\kappa_*}{2} k < 2.64412\, k$ for all $k \ge 1$ (halving even the classical $k = 1$ real ceiling from $5.28823$ to $2.64412$), establishing exact $2\times$ complex-over-real duality on **both** upper and lower bounds.
4. **Theorem 4 (Explicit Finite-$n$ Linear Law & Universal Ky Fan Spectral Tail Decay):**
   Gives an explicit finite-$n$ linear ceiling with optimal threshold balancing $\tau_* \asymp \sqrt{k\ln\ln n / \ln n}$, and proves the dimension-free Ky Fan tail decay law $\sum_{j=L}^d \lambda_j(\rho(p)) < \frac{k}{L - 2k + 1}\sum_{a=1}^k \lambda_a(\rho(p)) \le \frac{k}{L - 2k + 1}$ ($\forall L \ge 2k$) for every non-$k$-antidistinguishable ensemble in any dimension $d$, yielding a new sufficient $k$-antidistinguishability criterion certifying ensembles even at $\lambda_{\max}(\rho) = 0.90 \gg \frac{1}{k+1}$.

## Reproduction
```bash
lean -DwarningAsError=true lean/QuantumKLinearSubcriticalLaw.lean
python3 -W error verify_k_linear_subcritical_law.py
pytest -q tests/test_adversarial.py
python3 scripts/generate_figures.py
```
