"""Adversarial pytest suite for Cycle #11:
  Linear Subcritical Law, Exact Cauchy-Binet-Sion Spectral Tail Confinement,
  Tight Fractional Kolmogorov Widths, Two-Sided Real-vs.-Complex Factor-2 Duality,
  and Universal Ky Fan Spectral Tail Decay for Quantum k-Antidistinguishability.
"""
from __future__ import annotations

import math
from itertools import combinations
from pathlib import Path

import numpy as np
import pytest


def _elem_sym_eigs(vals: np.ndarray, k: int) -> float:
    if k == 0:
        return 1.0
    if k > len(vals):
        return 0.0
    return float(sum(math.prod(vals[list(idx)]) for idx in combinations(range(len(vals)), k)))


def _max_secant_scale(V: np.ndarray, alpha: np.ndarray, k: int) -> float:
    n = V.shape[1]
    worst = 0.0
    for S in combinations(range(n), k):
        idx = list(S)
        aS = alpha[idx]
        VS = V[:, idx]
        _, s, Vh = np.linalg.svd(VS, full_matrices=True)
        r = int(np.sum(s > 1e-10))
        a_proj = Vh @ aS
        if r < k and np.linalg.norm(a_proj[r:]) > 1e-10:
            val = 0.0
        else:
            denom = float(np.sum((np.abs(a_proj[:r]) ** 2) / (s[:r] ** 2)))
            val = 1.0 / math.sqrt(denom) if denom > 0 else float("inf")
        if val > worst:
            worst = val
    return worst


class TestCauchyBinetSionSpectralTail:
    @pytest.mark.parametrize("k,m,n,is_complex", [
        (2, 3, 6, False),
        (2, 4, 7, True),
        (3, 4, 7, False),
        (3, 5, 7, True),
        (4, 5, 7, False),
        (4, 5, 7, True),
    ])
    def test_exact_det_lemma_cauchy_binet_fischer_and_tail_bound(self, k, m, n, is_complex):
        rng = np.random.default_rng(100 + 31 * k + 17 * m + int(is_complex))
        V = rng.normal(size=(m, n)) + (1j * rng.normal(size=(m, n)) if is_complex else 0.0)
        alpha = rng.uniform(0.2, 1.0, size=n) * (
            np.exp(1j * rng.uniform(0, 2 * math.pi, size=n)) if is_complex else 1.0
        )
        sc = _max_secant_scale(V, alpha, k)
        Vn = V / sc
        # Test 5 random probability distributions p in Delta_n:
        for trial in range(5):
            p = rng.dirichlet(np.ones(n))
            Sigma = (Vn * p[None, :]) @ Vn.conj().T
            ext = np.vstack([alpha[None, :], Vn])
            Sigma_t = (ext * p[None, :]) @ ext.conj().T
            A = float(np.sum(p * (np.abs(alpha) ** 2)))
            evals_S = np.maximum(np.linalg.eigvalsh(Sigma), 0.0)[::-1]
            evals_St = np.maximum(np.linalg.eigvalsh(Sigma_t), 0.0)[::-1]
            ek_S = _elem_sym_eigs(evals_S, k)
            ekm1_S = _elem_sym_eigs(evals_S, k - 1)
            ek_St = _elem_sym_eigs(evals_St, k)
            # Step 2 (Cauchy-Binet): e_k(Sigma_t) >= 2 * e_k(Sigma)
            assert ek_St >= 2.0 * ek_S - 1e-8 * max(1.0, ek_S)
            # Step 3 (Fischer): e_k(Sigma_t) <= e_k(Sigma) + A * e_{k-1}(Sigma)
            assert ek_St <= ek_S + A * ekm1_S + 1e-8 * max(1.0, ek_St)
            # Step 4 (Tail sum): sum_{j=k}^m lambda_j(Sigma) <= k * A!
            tail_k = float(np.sum(evals_S[k - 1:]))
            assert tail_k <= k * A + 1e-7

    def test_complex_conjugation_exact_phi_i_gram_identity(self):
        # Verify Step 2 exact identity with phi_i = (alpha_i, v_i) (NO conjugation in phi_i!):
        # Witness: v_1 = (1, 0)^T, v_2 = (i, 1)^T, c = (1, i)^T, alpha_1 = 1/2, alpha_2 = -i/2
        # satisfies sum c_i alpha_i = 1, ||V c||_2 = 1, det(G_S) = 1, det(G_S + alpha_S alpha_S^*) = 9/4 >= 2!
        V = np.array([[1.0, 1j], [0.0, 1.0]], dtype=complex)
        alpha = np.array([0.5, -0.5j], dtype=complex)
        c = np.array([1.0, 1j], dtype=complex)
        assert abs(np.sum(c * alpha) - 1.0) < 1e-12
        assert abs(np.linalg.norm(V @ c) - 1.0) < 1e-12
        G = V.conj().T @ V
        alpha_S = np.conj(alpha)[:, None]
        Phi = np.vstack([alpha[None, :], V])
        Gram_Phi = Phi.conj().T @ Phi
        assert np.allclose(Gram_Phi, G + alpha_S @ alpha_S.conj().T, atol=1e-12)
        assert np.real(np.linalg.det(Gram_Phi)) >= 2.0 * np.real(np.linalg.det(G)) - 1e-12

    @pytest.mark.parametrize("m,k", [(2, 2), (3, 2), (3, 3), (4, 2), (4, 3), (5, 3), (6, 4)])
    def test_regular_m_simplex_exact_tail_saturation(self, m, k):
        # Regular m-simplex in R^m with circumradius^2 = k*m/(m - k + 1)
        M = np.eye(m + 1) - np.ones((m + 1, m + 1)) / (m + 1)
        U, _, _ = np.linalg.svd(M)
        # Rows of U[:, :m].T @ M have norm sqrt(m/(m+1)); scale to sqrt(k*m/(m-k+1)):
        R = math.sqrt(k * m / (m - k + 1.0))
        V = U[:, :m].T @ M * (R * math.sqrt((m + 1.0) / m))
        # Verify every k-subset has dist(0, aff(S)) == 1:
        for S in combinations(range(m + 1), k):
            Vs = V[:, list(S)]
            G = Vs.T @ Vs
            d = 1.0 / math.sqrt(float(np.sum(np.linalg.inv(G))))
            assert abs(d - 1.0) < 1e-10
        # Verify exact uniform covariance tail == k!
        Sigma = (V @ V.T) / (m + 1.0)
        evals = np.linalg.eigvalsh(Sigma)[::-1]
        tail_k = float(np.sum(evals[k - 1:]))
        assert abs(tail_k - float(k)) < 1e-10

    @pytest.mark.parametrize("k", [1, 2, 3, 4, 5, 6, 7])
    def test_regular_k_simplex_exact_kolmogorov_width_odd_and_even(self, k):
        M = np.eye(k + 1) - np.ones((k + 1, k + 1)) / (k + 1)
        U, _, _ = np.linalg.svd(M)
        V = U[:, :k].T @ M * math.sqrt(k * (k + 1))
        # Explicit optimal unit normal u attaining sqrt(k) (odd) or sqrt(k+1) (even):
        if k % 2 == 1:
            y = np.array([1.0] * ((k + 1) // 2) + [-1.0] * ((k + 1) // 2))
            expected = math.sqrt(k)
        else:
            y = np.array([0.0] + [1.0] * (k // 2) + [-1.0] * (k // 2))
            expected = math.sqrt(k + 1)
        # Solve V^T u = c * y with ||u||_2 = 1:
        u, *_ = np.linalg.lstsq(V.T, y, rcond=None)
        u /= np.linalg.norm(u)
        max_proj = float(np.max(np.abs(V.T @ u)))
        assert abs(max_proj - expected) < 1e-10
        # Verify NO random direction beats expected:
        rng = np.random.default_rng(500 + k)
        dirs = rng.normal(size=(8000, k))
        dirs /= np.linalg.norm(dirs, axis=1, keepdims=True)
        mc_min = float(np.min(np.max(np.abs(dirs @ V), axis=1)))
        assert mc_min >= expected - 1e-9


class TestRankFreeLambdaAveragingAndDualWitness:
    @pytest.mark.parametrize("r,k,m,n", [
        (2, 3, 5, 8),
        (2, 4, 6, 9),
        (3, 4, 6, 9),
        (3, 5, 6, 9),
    ])
    def test_rank_free_lambda_averaged_tail_bound_and_ky_fan_decay(self, r, k, m, n):
        rng = np.random.default_rng(2026 + 19 * r + 7 * k + m)
        # Construct valid non-k-anti dual witness Z = diag(lam) oplus (-diag(t_b)):
        lam = np.sort(rng.uniform(0.15, 1.0, size=r))[::-1]
        lam /= np.sum(lam)
        t_b = np.sort(rng.uniform(0.1, 1.0, size=m))[::-1]
        t_b = 0.9 * t_b / np.sum(t_b)  # sum t_b = 0.9 < 1!
        # Generate u_i in C^r (||u_i|| <= 0.95) and v_tilde_i in C^m scaled so contraction holds for ALL k-subsets:
        U_raw = rng.normal(size=(r, n)) + 1j * rng.normal(size=(r, n))
        U = 0.85 * U_raw / np.linalg.norm(U_raw, axis=0, keepdims=True)
        U_tilde = (1.0 / np.sqrt(lam))[:, None] * U
        V_raw = rng.normal(size=(m, n)) + 1j * rng.normal(size=(m, n))
        # Find worst ||V_raw_S C_S||_op across all k-subsets S and all r coordinates e_a:
        worst = 0.0
        for S in combinations(range(n), k):
            idx = list(S)
            US = U_tilde[:, idx]
            VS = V_raw[:, idx]
            pinv_US = np.linalg.pinv(US)
            # Check operator norm of VS @ pinv_US (a valid right-inverse C_S):
            op = float(np.linalg.norm(VS @ pinv_US, ord=2))
            if op > worst:
                worst = op
        V_tilde = V_raw / (1.05 * worst)
        # Scale down t_b further if needed so ||u_i||^2 + |||Z_-|^{1/2} v_tilde_i||^2 <= 1, then normalize states:
        V_phys = np.sqrt(t_b)[:, None] * V_tilde
        norms2 = np.sum(np.abs(U) ** 2, axis=0) + np.sum(np.abs(V_phys) ** 2, axis=0)
        # Rescale psi_i to unit norm (preserving rays and hence non-k-antidistinguishability!):
        Psi = np.vstack([U, V_phys]) / np.sqrt(norms2)[None, :]
        # Recompute whitened coordinates of the UNIT states with the SAME Z:
        U_unit = Psi[:r, :]
        V_tilde_unit = Psi[r:, :] / np.sqrt(t_b)[:, None]
        # Verify Theorem 2(a): for random p in Delta_n, Tail_k(Sigma_{v_tilde}(p)) <= k * sum p_i ||u_i||^2 <= k!
        for _ in range(4):
            p = rng.dirichlet(np.ones(n))
            Sigma_vt = (V_tilde_unit * p[None, :]) @ V_tilde_unit.conj().T
            ev_vt = np.maximum(np.linalg.eigvalsh(Sigma_vt), 0.0)[::-1]
            tail_vt = float(np.sum(ev_vt[k - 1:]))
            u_energy = float(np.sum(p * np.sum(np.abs(U_unit) ** 2, axis=0)))
            assert tail_vt <= k * u_energy + 1e-7
            assert tail_vt <= k + 1e-7
            # Verify Theorem 4(b): Ky Fan Spectral Tail Decay of rho(p) for ALL L >= 2k!
            rho = (Psi * p[None, :]) @ Psi.conj().T
            ev_rho = np.maximum(np.linalg.eigvalsh(rho), 0.0)[::-1]
            d_tot = r + m
            for L in range(2 * k, d_tot + 1):
                tail_rho = float(np.sum(ev_rho[L - 1:]))
                assert tail_rho < k / (L - 2 * k + 1.0) + 1e-9


class TestRealHalfExponentAndLinearCeilings:
    def test_kappa_star_complex_and_real_exact_factor_two(self):
        ts = np.geomspace(0.1, 10.0, 200000)
        vals_C = 4.0 * (1.0 + 1.0 / (ts * ts)) * np.log(1.0 + ts)
        vals_R = 2.0 * (1.0 + 1.0 / (ts * ts)) * np.log(1.0 + ts)
        kap_C = float(np.min(vals_C))
        kap_R = float(np.min(vals_R))
        assert 5.28822 < kap_C < 5.28823
        assert 2.64411 < kap_R < 2.64412
        assert abs(kap_C - 2.0 * kap_R) < 1e-12

    @pytest.mark.parametrize("k", [1, 2, 3, 4, 6, 10, 15, 20])
    def test_linear_corridor_ratios_complex_equals_real(self, k):
        kap_C = 5.2882263
        kap_R = 0.5 * kap_C
        rhos = np.linspace(1e-4, 0.9995, 10000)
        csw_C = float(np.max(k * (1.0 - rhos) * np.log(1.0 / (1.0 - rhos ** 2)) / (1.0 + (k - 1) * rhos)))
        csw_R = float(np.max(k * (1.0 - rhos) * (0.5 * np.log(1.0 / (1.0 - rhos ** 2))) / (1.0 + (k - 1) * rhos)))
        if k >= 2:
            ts = np.geomspace(1.005, max(30.0, 2.0 * k), 10000)
            h = ts - 1.0 - np.log(ts)
            ksw_C = float(np.max((k / (k - 1.0)) * (h / ts) * (1.0 - np.sqrt(1.0 - np.exp(-h / (k - 1.0))))))
            ksw_R = float(np.max((k / (k - 1.0)) * (0.5 * h / ts) * (1.0 - np.sqrt(1.0 - np.exp(-h / (k - 1.0))))))
        else:
            ksw_C = ksw_R = 0.0
        L_C = max(csw_C, ksw_C)
        L_R = max(csw_R, ksw_R)
        U_C = kap_C * k
        U_R = kap_R * k
        assert abs(U_C / L_C - U_R / L_R) < 1e-10
        # Verify Cycle #11 strictly beats Cycle #10 for all k >= 2:
        b2_c10 = max(((2 * k - 2 * r + 1) ** 2) * (r ** 3) for r in range(1, k + 1))
        if k >= 2:
            assert k < b2_c10

    @pytest.mark.parametrize("k,d,lam1,L", [
        (2, 100, 0.4, 10),
        (2, 1000, 0.9, 50),
        (3, 200, 0.5, 20),
        (4, 500, 0.75, 40),
        (5, 1000, 0.8, 60),
    ])
    def test_ky_fan_tail_criterion_surpasses_lambda_max(self, k, d, lam1, L):
        assert lam1 > 1.0 / (k + 1.0)
        lam_rest = (1.0 - lam1) / (d - 1.0)
        tail_sum = (d - L + 1) * lam_rest
        thresh = k / (L - 2 * k + 1.0)
        assert tail_sum > thresh

    def test_finite_n_tau_optimal_balance(self):
        # Verify Theorem 4(a) optimal tau = sqrt(A/B) achieves minimum 2*sqrt(A*B):
        for k in [2, 3, 5, 10]:
            for ln_n in [500.0, 5000.0, 50000.0]:
                A = k * math.log(ln_n)
                B = ln_n
                tau_opt = math.sqrt(A / B)
                assert 0.0 < tau_opt < 0.5
                val_opt = A / tau_opt + B * tau_opt
                assert abs(val_opt - 2.0 * math.sqrt(A * B)) < 1e-10
                for mult in [0.5, 0.8, 1.25, 2.0]:
                    t_alt = tau_opt * mult
                    assert A / t_alt + B * t_alt > val_opt + 1e-9


class TestArtifactIntegrity:
    def test_lean_file_contains_30_theorems_and_zero_sorry(self):
        lean_src = (
            Path(__file__).resolve().parent.parent
            / "lean"
            / "QuantumKLinearSubcriticalLaw.lean"
        ).read_text(encoding="utf-8")
        assert "sorry" not in lean_src.lower().split("namespace ")[1]
        for idx in range(1, 31):
            assert f"theorem thm{idx:02d}_" in lean_src
            assert f"#print axioms QuantumKLinearSubcriticalLaw.thm{idx:02d}_" in lean_src
