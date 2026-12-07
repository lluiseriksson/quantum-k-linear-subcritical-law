#!/srv/venv/science/bin/python3
"""Generate 3 publication-grade 300-DPI figures for Cycle #11:
  fig1_three_generation_corridor_collapse.png
  fig2_non_pivot_kolmogorov_width_and_real_complex_duality.png
  fig3_ky_fan_spectral_tail_decay_and_certification_zone.png
"""
from __future__ import annotations

import math
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

OUT_DIR = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "figures")
os.makedirs(OUT_DIR, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.2,
    "axes.labelsize": 9.5,
    "legend.fontsize": 7.6,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "figure.dpi": 300,
    "savefig.dpi": 300,
    "axes.grid": True,
    "grid.alpha": 0.25,
})


def make_fig1():
    """Fig 1: Three-generation collapse 4^k k^3 -> O(k^5) -> Linear k, & total corridor ratio U(k)/L(k)."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.6, 4.4))

    ks = np.arange(1, 16)
    c9_b2 = (4.0 ** ks) * (ks ** 3)
    c10_b2 = np.array([
        float(max(((2 * k - 2 * r + 1) ** 2) * (r ** 3) for r in range(1, k + 1)))
        for k in ks
    ])
    c11_b2 = ks.astype(float)

    ax1.semilogy(ks, c9_b2, "s--", color="#c53030", lw=1.8, ms=4.8,
                 label=r"Gen 1 (Cycle #9 QR): $4^k k^3$ (exponential)")
    ax1.semilogy(ks, c10_b2, "^-.", color="#b7791f", lw=2.0, ms=5.0,
                 label=r"Gen 2 (Cycle #10 Vol.): $B_{\mathrm{poly}}(k)^2 = O(k^5)$")
    ax1.semilogy(ks, c11_b2, "o-", color="#1a365d", lw=2.5, ms=5.5,
                 label=r"Gen 3 (This work, Sion-CB): Linear $B^2 = k$")
    ax1.fill_between(ks, c11_b2, c10_b2, color="#bee3f8", alpha=0.45)
    ax1.fill_between(ks, c10_b2, c9_b2, color="#fed7d7", alpha=0.28)
    ax1.annotate(r"$k=10$: $1.05\times 10^8\times$ vs Gen 1" + "\n" + r"($1{,}749\times$ vs Gen 2!)",
                 xy=(10, 10), xytext=(7.2, 1.2e2),
                 arrowprops=dict(arrowstyle="->", color="#1a365d", lw=1.0),
                 fontsize=7.7, color="#1a365d", fontweight="bold",
                 bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="#90cdf4", alpha=0.95))
    ax1.set_xlim(0.7, 15.3)
    ax1.set_ylim(0.6, 1e13)
    ax1.set_xlabel(r"Exclusion parameter $k$")
    ax1.set_ylabel(r"Squared confinement radius $B(k)^2$ (log scale)")
    ax1.set_title(r"(a) Exponential $4^k k^3 \to O(k^5) \to$ Linear $k$ Collapse")
    ax1.legend(loc="upper left", frameon=True, framealpha=0.94, fontsize=7.2)

    # Panel (b): Total subcritical corridor ratio U(k)/L(k) across all 3 generations
    kappa = 5.2882263
    rhos = np.linspace(1e-4, 0.9995, 4000)
    r_c9, r_c10, r_c11 = [], [], []
    for k in ks:
        csw = float(np.max(k * (1.0 - rhos) * np.log(1.0 / (1.0 - rhos ** 2)) / (1.0 + (k - 1) * rhos)))
        if k == 1:
            ksw = 0.0
        else:
            ts = np.geomspace(1.005, max(30.0, 2.0 * k), 5000)
            h = ts - 1.0 - np.log(ts)
            ksw = float(np.max((k / (k - 1.0)) * (h / ts) * (1.0 - np.sqrt(1.0 - np.exp(-h / (k - 1.0))))))
        L_best = max(csw, ksw)
        r_c9.append((kappa * (4.0 ** k) * (k ** 3)) / csw)
        r_c10.append((kappa * c10_b2[k - 1]) / L_best)
        r_c11.append((kappa * k) / L_best)

    ax2.semilogy(ks, r_c9, "s--", color="#c53030", lw=1.8, ms=4.8, label=r"Gen 1 corridor: $\kappa_* 4^k k^3 / C_{\mathrm{CSW}}$")
    ax2.semilogy(ks, r_c10, "^-.", color="#b7791f", lw=2.0, ms=5.0, label=r"Gen 2 corridor: $\kappa_* B_{\mathrm{poly}}^2 / L_{\mathrm{new}}$")
    ax2.semilogy(ks, r_c11, "o-", color="#1a365d", lw=2.5, ms=5.5, label=r"Gen 3 corridor (C & R): $\kappa_* k / L_{\mathrm{new}}$")
    ax2.fill_between(ks, r_c11, r_c10, color="#bee3f8", alpha=0.45)
    ax2.annotate(r"$k=2$: corridor $< 44.5$" + "\n" + r"$k=15$: corridor $< 254$!",
                 xy=(15, r_c11[-1]), xytext=(8.2, 4.0e3),
                 arrowprops=dict(arrowstyle="->", color="#1a365d", lw=1.0),
                 fontsize=7.8, color="#1a365d", fontweight="bold",
                 bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="#90cdf4", alpha=0.93))
    ax2.set_xlim(0.7, 15.3)
    ax2.set_ylim(10.0, 1e14)
    ax2.set_xlabel(r"Exclusion parameter $k$")
    ax2.set_ylabel(r"Corridor ratio $U^{\mathbb{F}}(k) / L^{\mathbb{F}}(k)$ (log scale)")
    ax2.set_title(r"(b) Total Subcritical Corridor Collapse ($\mathbb{C}$ & $\mathbb{R}$ identical)")
    ax2.legend(loc="upper left", frameon=True, framealpha=0.94, fontsize=7.2)

    fig.tight_layout()
    out = os.path.join(OUT_DIR, "fig1_three_generation_corridor_collapse.png")
    fig.savefig(out)
    plt.close(fig)
    print(f"Saved {out}")


def make_fig2():
    """Fig 2: Non-pivot O(sqrt(k)) vs Pivot O(k) k-secant geometry & Two-Sided Real-vs-Complex Factor-2 Duality."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.6, 4.4))

    ks = np.arange(1, 16)
    piv_up = 2.0 * ks - 1.0
    piv_lo = ks.astype(float)
    nonpiv_up = np.sqrt(2.0 * ks)
    nonpiv_lo = np.array([math.sqrt(k) if k % 2 == 1 else math.sqrt(k + 1) for k in ks])
    frac_w = np.sqrt(ks)

    ax1.plot(ks, piv_up, "s--", color="#c53030", lw=1.7, ms=4.3, label=r"Pivot upper $2k - 1$ (Cycle #10)")
    ax1.plot(ks, piv_lo, "^--", color="#e53e3e", lw=1.7, ms=4.3, label=r"Pivot lower $k$ (Cycle #10)")
    ax1.fill_between(ks, piv_lo, piv_up, color="#fed7d7", alpha=0.32)
    ax1.plot(ks, nonpiv_up, "o-", color="#1a365d", lw=2.3, ms=5.0, label=r"Non-pivot $(2k-2)$-width $\leq \sqrt{2k}$")
    ax1.plot(ks, nonpiv_lo, "D-", color="#2f855a", lw=2.0, ms=4.5, label=r"Exact $d_{k-1}(\Delta_k) = \sqrt{k + \mathbf{1}_{2\mid k}}$")
    ax1.plot(ks, frac_w, ":", color="#2b6cb0", lw=1.8, label=r"Exact fractional width $d_{k-1}^{\mathrm{frac}} \leq \sqrt{k}$")
    ax1.fill_between(ks, nonpiv_lo, nonpiv_up, color="#c6f6d5", alpha=0.48)
    ax1.set_xlim(0.7, 15.3)
    ax1.set_ylim(0.0, 31.0)
    ax1.set_xlabel(r"Secant order $k$")
    ax1.set_ylabel(r"Confinement radius ($r = 1$, $M = 1$)")
    ax1.set_title(r"(a) Shattering Pivot $\Theta(k) \to$ Non-Pivot $\Theta(\sqrt{k})$")
    ax1.legend(loc="upper left", frameon=True, framealpha=0.94, fontsize=7.0)

    # Panel (b): Complete Two-Sided Factor-2 Real-vs.-Complex Corridor (k = 1..10)
    ks2 = np.arange(1, 11)
    kapC = 5.2882263
    kapR = 0.5 * kapC
    rhos = np.linspace(1e-4, 0.9995, 4000)
    L_C, L_R = [], []
    for k in ks2:
        csw_C = float(np.max(k * (1.0 - rhos) * np.log(1.0 / (1.0 - rhos ** 2)) / (1.0 + (k - 1) * rhos)))
        L_C.append(csw_C)
        L_R.append(0.5 * csw_C)
    U_C = kapC * ks2
    U_R = kapR * ks2

    ax2.semilogy(ks2, U_C, "o-", color="#1a365d", lw=2.3, ms=5.0, label=r"Complex upper $U^{\mathbb{C}}(k) = \kappa_* k$")
    ax2.semilogy(ks2, U_R, "s--", color="#2f855a", lw=2.3, ms=4.8, label=r"Real upper $U^{\mathbb{R}}(k) = \frac{1}{2}\kappa_* k$ (new!)")
    ax2.semilogy(ks2, L_C, "o:", color="#2b6cb0", lw=1.8, ms=4.2, label=r"Complex lower $L^{\mathbb{C}}(k)$")
    ax2.semilogy(ks2, L_R, "s:", color="#38a169", lw=1.8, ms=4.2, label=r"Real lower $L^{\mathbb{R}}(k) = \frac{1}{2} L^{\mathbb{C}}(k)$")
    ax2.fill_between(ks2, L_C, U_C, color="#ebf8ff", alpha=0.35)
    ax2.fill_between(ks2, L_R, U_R, color="#c6f6d5", alpha=0.30)
    ax2.annotate(r"Real $k=1$: $2.644$" + "\n" + r"(halves Cycle #6!)",
                 xy=(1, kapR), xytext=(1.6, 0.85),
                 arrowprops=dict(arrowstyle="->", color="#2f855a", lw=1.0),
                 fontsize=7.7, color="#22543d", fontweight="bold",
                 bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="#9ae6b4", alpha=0.95))
    ax2.set_xlim(0.7, 10.3)
    ax2.set_ylim(0.08, 95.0)
    ax2.set_xlabel(r"Exclusion parameter $k$")
    ax2.set_ylabel(r"Asymptotic constant in $(\ln n)(1 - c_{\mathrm{opt}}^{\mathbb{F}})$")
    ax2.set_title(r"(b) Universal Two-Sided Factor-$2$ Real-vs.-Complex Duality")
    ax2.legend(loc="center right", bbox_to_anchor=(0.99, 0.43), frameon=True, framealpha=0.95, fontsize=6.9)

    fig.tight_layout()
    out = os.path.join(OUT_DIR, "fig2_non_pivot_kolmogorov_width_and_real_complex_duality.png")
    fig.savefig(out)
    plt.close(fig)
    print(f"Saved {out}")


def make_fig3():
    """Fig 3: Universal Ky Fan Spectral Tail Decay & New k-Antidistinguishability Certification Region."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.6, 4.4))

    # Panel (a): Tail sum sum_{j=L}^d lambda_j(rho) vs Ky Fan boundary k/(L - 2k + 1) at k = 2, d = 100
    k = 2
    d = 100
    Ls = np.arange(2 * k, 45)
    kf_bound = k / (Ls - 2 * k + 1.0)
    # Certified 2-anti witness: lam1 = 0.4 > 1/3, rest uniform (0.6/99)
    tail_wit40 = (d - Ls + 1) * (0.6 / (d - 1.0))
    # Certified 2-anti witness: lam1 = 0.7 > 1/3, rest uniform (0.3/99)
    tail_wit70 = (d - Ls + 1) * (0.3 / (d - 1.0))
    # Non-2-anti Woodbury lift (D = 99, b^2 = 2/101):
    tail_wb = (d - Ls + 1) * ((2.0 / 101.0) / 99.0)

    ax1.semilogy(Ls, kf_bound, "k-", lw=2.4, label=r"Universal non-$k$-anti ceiling $\frac{k}{L - 2k + 1}$ ($k=2$)")
    ax1.semilogy(Ls, tail_wit40, "o-", color="#2f855a", lw=2.0, ms=3.5, markevery=3,
                 label=r"Certified $2$-anti ($\lambda_1=0.40 > 1/3$, $d=100$)")
    ax1.semilogy(Ls, tail_wit70, "^--", color="#2b6cb0", lw=1.9, ms=3.8, markevery=3,
                 label=r"Certified $2$-anti ($\lambda_1=0.70 > 1/3$, $d=100$)")
    ax1.semilogy(Ls, tail_wb, "s:", color="#c53030", lw=2.0, ms=3.8, markevery=3,
                 label=r"Non-$2$-anti Woodbury lift ($D=99$, $b^2=2/101$)")
    ax1.fill_between(Ls, kf_bound, 1.0, color="#c6f6d5", alpha=0.35, label=r"New Ky Fan $2$-anti certification zone")
    ax1.set_xlim(4, 44)
    ax1.set_ylim(0.0012, 1.25)
    ax1.set_xlabel(r"Spectral tail index $L \geq 2k$")
    ax1.set_ylabel(r"Tail sum $\sum_{j=L}^{d} \lambda_j(\rho)$ (log scale)")
    ax1.set_title(r"(a) Universal Ky Fan Tail Decay ($k = 2$, $d = 100$)")
    ax1.legend(loc="lower left", frameon=True, framealpha=0.95, fontsize=6.7)

    # Panel (b): Maximum certifiable lambda_1(rho) vs Hilbert dimension d (for uniform tail) at k = 2, 3, 4!
    ds = np.unique(np.round(np.geomspace(10, 2000, 120)).astype(int))
    colors = {2: "#1a365d", 3: "#2b6cb0", 4: "#6b46c1"}
    for kk in (2, 3, 4):
        max_l1 = []
        for dd in ds:
            if dd < 2 * kk:
                max_l1.append(1.0 / (kk + 1.0))
            else:
                # Best L in [2k, d] maximizes 1 - (d - 1)*k / ((d - L + 1)*(L - 2k + 1)):
                # Product (d - L + 1)*(L - 2k + 1) maximized at midpoint L* = floor((d + 2k)/2)!
                L_star = (dd + 2 * kk) // 2
                prod_max = (dd - L_star + 1) * (L_star - 2 * kk + 1)
                l1_kf = 1.0 - (dd - 1.0) * kk / prod_max
                max_l1.append(max(1.0 / (kk + 1.0), l1_kf))
        ax2.semilogx(ds, max_l1, "-", color=colors[kk], lw=2.2,
                     label=rf"$k={kk}$: Ky Fan certifies up to $\lambda_1 \to 1 - O(k/d)$")
        ax2.axhline(1.0 / (kk + 1.0), color=colors[kk], ls=":", lw=1.0, alpha=0.6)

    ax2.annotate(r"Cycle #8 ceiling" + "\n" + r"$\lambda_1 \leq \frac{1}{k+1}$",
                 xy=(13, 1.0 / 3.0), xytext=(11.5, 0.72),
                 arrowprops=dict(arrowstyle="->", color="#4a5568", lw=0.9),
                 fontsize=7.5, color="#2d3748", fontweight="bold",
                 bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="#cbd5e0", alpha=0.94))
    ax2.annotate(r"At $d=1000, k=2$: certifies" + "\n" + r"even $\lambda_1 = 0.99 > 1/3$!",
                 xy=(1000, 0.991), xytext=(95, 0.56),
                 arrowprops=dict(arrowstyle="->", color="#1a365d", lw=0.9),
                 fontsize=7.5, color="#1a365d", fontweight="bold",
                 bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="#90cdf4", alpha=0.95))
    ax2.set_xlim(10, 2000)
    ax2.set_ylim(0.05, 1.04)
    ax2.set_xlabel(r"Hilbert-space dimension $d$ (log scale)")
    ax2.set_ylabel(r"Max certifiable $\lambda_1(\rho)$ (uniform tail)")
    ax2.set_title(r"(b) Surpassing $\lambda_{\max} \leq \frac{1}{k+1}$ via Ky Fan Tail")
    ax2.legend(loc="lower right", frameon=True, framealpha=0.94, fontsize=6.9)

    fig.tight_layout()
    out = os.path.join(OUT_DIR, "fig3_ky_fan_spectral_tail_decay_and_certification_zone.png")
    fig.savefig(out)
    plt.close(fig)
    print(f"Saved {out}")


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
