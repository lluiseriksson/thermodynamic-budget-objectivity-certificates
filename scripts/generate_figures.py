"""Generate 3 publication-quality figures for Paper 84 (THERMO-OBJECTIVITY-CERT-1.0)."""

from __future__ import annotations

import math
from pathlib import Path

import matplotlib.pyplot as plt
import numpy as np

FIG_DIR = Path(__file__).resolve().parent.parent / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update(
    {
        "font.family": "serif",
        "font.size": 9.5,
        "axes.titlesize": 10.5,
        "axes.labelsize": 9.5,
        "legend.fontsize": 8.0,
        "xtick.labelsize": 8.5,
        "ytick.labelsize": 8.5,
        "figure.dpi": 300,
    }
)


def H2(p: np.ndarray | float) -> np.ndarray | float:
    p_arr = np.asarray(p, dtype=float)
    out = np.zeros_like(p_arr, dtype=float)
    mask = (p_arr > 0) & (p_arr < 1)
    pm = p_arr[mask]
    out[mask] = -(pm * np.log2(pm) + (1.0 - pm) * np.log2(1.0 - pm))
    return float(out) if np.ndim(p) == 0 else out


def fig1_misalignment_phase_diagram() -> None:
    fig, ax = plt.subplots(figsize=(5.4, 3.6))
    e_vals = [0.05, 0.10, 0.125, 0.20]
    colors = ["#1b4f72", "#2874a6", "#c0392b", "#1e8449"]
    labels = [
        r"$e^* = 0.05\ (\delta = 0.286)$",
        r"$e^* = 0.10\ (\delta = 0.469,\ \mathrm{C01/C02})$",
        r"$e^* = 0.125\ (\delta = 0.544,\ \mathrm{C03})$",
        r"$e^* = 0.20\ (\delta = 0.722)$",
    ]
    for e_s, col, lab in zip(e_vals, colors, labels):
        theta_c_deg = 2.0 * math.degrees(math.asin(math.sqrt(e_s)))
        thetas = np.linspace(0.0, theta_c_deg, 300)
        q = np.sin(np.radians(thetas) / 2.0) ** 2
        e1 = np.clip((e_s - q) / (1.0 - 2.0 * q), 0.0, 0.5)
        w_norm = 1.0 - H2(e1)
        ax.plot(thetas, w_norm, color=col, lw=2.0, label=lab)
        ax.scatter([theta_c_deg], [1.0], color=col, s=36, zorder=5)
        ax.vlines(theta_c_deg, 0.0, 1.0, color=col, ls=":", lw=0.9, alpha=0.55)

    # Mark C02 (e*=0.10, q=0.05 -> theta=25.84 deg) and C04 unreachable (e*=0.10, q=1/6 -> theta=48.19 deg)
    th_c02 = 2.0 * math.degrees(math.asin(math.sqrt(0.05)))
    w_c02 = 1.0 - H2(1.0 / 18.0)
    ax.scatter([th_c02], [w_c02], marker="D", color="#2874a6", edgecolor="black", s=45, zorder=6)
    ax.annotate("C02\n($e_1^*=1/18$)", xy=(th_c02, w_c02), xytext=(th_c02 - 20.5, w_c02 - 0.13),
                arrowprops=dict(arrowstyle="->", lw=0.8), fontsize=7.8)

    th_c04 = 2.0 * math.degrees(math.asin(math.sqrt(1.0 / 6.0)))
    ax.scatter([th_c04], [0.55], marker="X", color="#7b241c", s=60, zorder=6)
    ax.annotate("C04 (unreachable:\n$q=1/6 > e^*=1/10$)", xy=(th_c04, 0.55), xytext=(th_c04 - 2.5, 0.30),
                arrowprops=dict(arrowstyle="->", lw=0.8, color="#7b241c"), fontsize=7.6, color="#7b241c")

    ax.axhline(1.0, color="black", ls="--", lw=1.0, label=r"Landauer ceiling $W/(Rk_BT\ln 2)=1$")
    ax.axvspan(2.0 * math.degrees(math.asin(math.sqrt(0.20))), 60.0, color="#f2d7d5", alpha=0.35)
    ax.set_xlim(0, 60)
    ax.set_ylim(0.20, 1.08)
    ax.set_xlabel(r"Misalignment angle $\theta$ from pointer basis (deg)")
    ax.set_ylabel(r"Optimal work per record $W / (R k_B T \ln 2)$")
    ax.set_title(r"Off-Pointer Creation Work & Critical Angle $\theta_c(\delta)$")
    ax.grid(True, alpha=0.28)
    ax.legend(loc="lower left", frameon=True, framealpha=0.92, fontsize=7.3)
    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig1_misalignment_phase_diagram.png", dpi=300)
    plt.close(fig)


def fig2_speed_limit_and_parallel_advantage() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(6.8, 3.3))

    # Left panel: Speed-limit boundary Sigma * A >= R^2 (1-2e*)^2 / 2 for R=10, e*=0.1
    A = np.linspace(1.5, 25.0, 300)
    R = 10.0
    contrast = 0.8
    Sigma_bound = (R * contrast) ** 2 / (2.0 * A)
    ax1.fill_between(A, 0, Sigma_bound, color="#fadbd8", alpha=0.65, label=r"Forbidden ($\Sigma A < \frac{1}{2}R^2(1-2e^*)^2$)")
    ax1.plot(A, Sigma_bound, color="#922b21", lw=2.0, label=r"Speed-limit boundary ($f \to 0$)")
    # Constant-affinity f=2 curve: (f/2) coth(f/2) = coth(1) = 1.3130
    coth1 = 1.0 / math.tanh(1.0)
    ax1.plot(A, coth1 * Sigma_bound, color="#1f618d", ls="--", lw=1.6, label=r"Const. affinity $f=2$ ($\times 1.313$)")
    # Mark C09 (A=8, Sigma=4) and C10 (A=10, Sigma=3, forbidden)
    ax1.scatter([8.0], [4.0], color="#145a32", edgecolor="black", s=55, zorder=6)
    ax1.annotate("C09 (saturated:\n$2\\Sigma A=64$)", xy=(8.0, 4.0), xytext=(11.5, 8.2),
                 arrowprops=dict(arrowstyle="->", lw=0.8), fontsize=7.6)
    ax1.scatter([10.0], [3.0], marker="X", color="#922b21", s=60, zorder=6)
    ax1.annotate("C10 (forbidden:\n$2\\Sigma A=60<64$)", xy=(10.0, 3.0), xytext=(2.2, 0.7),
                 arrowprops=dict(arrowstyle="->", lw=0.8, color="#922b21"), fontsize=7.5, color="#922b21")
    ax1.set_xlim(1.5, 25.0)
    ax1.set_ylim(0, 18.0)
    ax1.set_xlabel(r"Total bath activity $A$")
    ax1.set_ylabel(r"Entropy production $\Sigma$ (nats)")
    ax1.set_title(r"Emergence Speed Limit ($R=10, e^*=0.1$)")
    ax1.grid(True, alpha=0.28)
    ax1.legend(loc="upper right", fontsize=7.0, framealpha=0.92)

    # Right panel: Parallel vs Sequential minimal dissipation vs R (at a_cap*tau = 10, e*=0.1)
    R_arr = np.arange(1, 21)
    sig_par = R_arr * (0.8**2) / 20.0
    sig_seq = (R_arr**2) * (0.8**2) / 20.0
    ax2.plot(R_arr, sig_seq, color="#b03a2e", lw=2.0, marker="o", ms=3.2, label=r"Sequential ($\propto R^2$)")
    ax2.plot(R_arr, sig_par, color="#1b4f72", lw=2.0, marker="s", ms=3.2, label=r"Parallel broadcast ($\propto R$)")
    ax2.fill_between(R_arr, sig_par, sig_seq, color="#d6eaf8", alpha=0.55)
    ax2.annotate(r"Factor-$R$ advantage" + "\n" + r"($10\times$ at C09)", xy=(10, 3.2), xytext=(4.0, 7.2),
                 arrowprops=dict(arrowstyle="->", lw=0.8), fontsize=7.8)
    ax2.set_xlabel(r"Redundancy $R$")
    ax2.set_ylabel(r"Minimum dissipation $\Sigma_{\min}$ (nats)")
    ax2.set_title(r"Parallel vs. Sequential ($a_{\mathrm{cap}}\tau=10$)")
    ax2.grid(True, alpha=0.28)
    ax2.legend(loc="upper left", fontsize=7.5, framealpha=0.92)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig2_speed_limit_and_parallel_advantage.png", dpi=300)
    plt.close(fig)


def fig3_maintenance_and_resource_boundary() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(7.2, 3.4))

    # Left panel: g(delta) divergence as e* -> 0
    e_arr = np.linspace(0.005, 0.499, 400)
    g_arr = 0.5 * (1.0 - 2.0 * e_arr) * np.log2((1.0 - e_arr) / e_arr)
    ax1.plot(e_arr, g_arr, color="#1b4f72", lw=2.0, label=r"$g(\delta)=\frac{1}{2}(1-2e^*)\log_2\frac{1-e^*}{e^*}$")
    for cid, es, col in [("C11", 0.01, "#922b21"), ("C09", 0.10, "#1e8449"), ("C12", 0.25, "#7d3c98")]:
        gv = 0.5 * (1.0 - 2.0 * es) * math.log2((1.0 - es) / es)
        ax1.scatter([es], [gv], color=col, edgecolor="black", s=45, zorder=6)
        dx = 0.05 if es < 0.05 else 0.03
        dy = -0.35 if es < 0.05 else 0.25
        ax1.annotate(f"{cid}\n({es:g}, {gv:.2f})", xy=(es, gv), xytext=(es + dx, gv + dy),
                     arrowprops=dict(arrowstyle="->", lw=0.75), fontsize=7.5)
    ax1.set_xlabel(r"Record flip error $e^* = H_2^{-1}(\delta)$")
    ax1.set_ylabel(r"Maintenance coefficient $g(\delta)$")
    ax1.set_title(r"Maintenance Coefficient $g(\delta)$")
    ax1.grid(True, alpha=0.28)
    ax1.legend(loc="upper right", fontsize=7.3)

    # Right panel: Biological Resource-Boundary Horizon (T = 310 K, 5e5 ATP/s mitochondrion cap)
    gamma_arr = np.logspace(2, 7, 300)
    kBT_meV = 310.0 * 138064900.0 / 1602176634.0
    kBTln2_meV = kBT_meV * math.log(2.0)
    atp_meV = 500.0
    budget = 5e5
    for R_val, es_val, col, ls, lbl in [
        (100, 0.10, "#1e8449", "-", r"$R=100,\ e^*=0.10$"),
        (1000, 0.10, "#2874a6", "--", r"$R=1000,\ e^*=0.10$"),
        (1000, 0.01, "#b03a2e", "-.", r"$R=1000,\ e^*=0.01$"),
    ]:
        gv = 0.5 * (1.0 - 2.0 * es_val) * math.log2((1.0 - es_val) / es_val)
        atp_s = R_val * kBTln2_meV * gamma_arr * gv / atp_meV
        ax2.loglog(gamma_arr, atp_s, color=col, ls=ls, lw=1.9, label=lbl)

    ax2.axhline(budget, color="black", ls=":", lw=1.3, label=r"Mitochondrion cap ($5\times 10^5$ ATP/s)")
    ax2.axhspan(budget, 1e9, color="#fadbd8", alpha=0.35)
    # Mark C15 (gamma=1e4, R=100, e*=0.10) and C16 (gamma=1e6, R=1000, e*=0.01)
    g15 = 0.5 * 0.8 * math.log2(9.0)
    y15 = 100 * kBTln2_meV * 1e4 * g15 / atp_meV
    g16 = 0.5 * 0.98 * math.log2(99.0)
    y16 = 1000 * kBTln2_meV * 1e6 * g16 / atp_meV
    ax2.scatter([1e4], [y15], color="#1e8449", edgecolor="black", s=50, zorder=6)
    ax2.annotate("C15\n(Regime II)", xy=(1e4, y15), xytext=(1.4e2, 2.6e2),
                 arrowprops=dict(arrowstyle="->", lw=0.8), fontsize=7.5)
    ax2.scatter([1e6], [y16], marker="X", color="#922b21", s=60, zorder=6)
    ax2.annotate("C16\n(Horizon breach)", xy=(1e6, y16), xytext=(1.5e3, 1.5e8),
                 arrowprops=dict(arrowstyle="->", lw=0.8, color="#922b21"), fontsize=7.5, color="#922b21")

    ax2.set_xlim(1e2, 1e7)
    ax2.set_ylim(1e2, 1e9)
    ax2.set_xlabel(r"Thermal relaxation rate $\gamma$ ($\mathrm{s}^{-1}$)")
    ax2.set_ylabel(r"Maintenance power (ATP/s at $310\,\mathrm{K}$)")
    ax2.set_title("Objectivity vs. Resource Horizon")
    ax2.grid(True, which="both", alpha=0.22)
    ax2.legend(loc="lower right", fontsize=6.7, framealpha=0.94)

    fig.tight_layout(w_pad=1.8)
    fig.savefig(FIG_DIR / "fig3_maintenance_and_resource_boundary.png", dpi=300)
    plt.close(fig)


def main() -> None:
    fig1_misalignment_phase_diagram()
    fig2_speed_limit_and_parallel_advantage()
    fig3_maintenance_and_resource_boundary()
    print(f"Generated 3 figures in {FIG_DIR}")


if __name__ == "__main__":
    main()
