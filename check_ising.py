"""Two-spin checks for Thermodynamics.md. Only --plot needs Matplotlib and a CJK font."""
import argparse
import math
from itertools import product
from pathlib import Path

LOG2 = math.log(2)
STATES = list(product((-1, 1), repeat=2))


def entropy(p):
    return -sum(x * math.log(x) for x in p if x > 0)


def s(t):
    root = math.sqrt(t)
    return entropy([(1+root)/2, (1-root)/2])


def values(rho, alpha=0.5):
    """Return S_G/k_B, C_W in nats, S_geo/k_B."""
    gibbs = LOG2 + s(rho*rho)
    wyner = gibbs - 2*s(abs(rho))
    return gibbs, wyner, gibbs + alpha*wyner


def close(x, y, tol=2e-12):
    if not math.isclose(x, y, abs_tol=tol, rel_tol=tol):
        raise ArithmeticError((x, y))


def check():
    # Independently generate each distribution from a uniform common sign.
    # Work in k_B T = 1 units. The Hamiltonian is fixed across both branches.
    for j in range(-99, 100):
        rho = j/100
        coupling = math.atanh(rho)
        energy = [-coupling*b*c for b, c in STATES]
        partition = sum(math.exp(-e) for e in energy)
        p = [math.exp(-e)/partition for e in energy]
        m = math.sqrt(abs(rho))
        n = math.copysign(m, rho)
        parts = [[(1+b*u*m)*(1+c*u*n)/4 for b, c in STATES] for u in (-1, 1)]
        for q in parts:
            close(sum(q), 1)
        for x, y, z in zip(p, *parts):
            close(x, (y+z)/2)

        def free(q):
            return sum(a*e for a, e in zip(q, energy)) - entropy(q)

        gibbs, wyner, geo = values(rho)
        close(gibbs, entropy(p))
        close(free(p), -math.log(partition))
        close(wyner, sum(map(free, parts))/2 - free(p))
        close(geo, values(-rho)[2])
    for r in (-1, 1):
        close(values(r)[2], 1.5*LOG2)
    for r in (1e-2, 1e-3, 1e-4):
        g, w, _ = values(r)
        close(g, 2*LOG2-r*r/2, r**4 + 1e-14)
        close(w, r-r*r/3, r**3/10 + 1e-14)
    g0, _, a0 = values(0.1)
    g1, _, a1 = values(0.01)
    if not (g1 > g0 and a1 < a0):
        raise ArithmeticError("relaxation check failed")
    print("PASS  199 signed correlations, both endpoints, series and relaxation")
    print("rho     S_G/k_B     C_W (nat)   S_geo/k_B    lambda*d=0.5")
    for r in (0, 0.01, 0.1, 0.5, 1):
        print(f"{r:4.2f}    " + "    ".join(f"{x:.7f}" for x in values(r)))


def plot():
    import matplotlib
    matplotlib.use("Agg")
    from matplotlib import font_manager, pyplot as plt
    from matplotlib.ticker import FormatStrFormatter

    fonts = {font.name for font in font_manager.fontManager.ttflist}
    font = next((f for f in ("Microsoft YaHei", "Noto Sans CJK SC", "Noto Sans SC",
                             "PingFang SC", "SimHei", "DengXian") if f in fonts), None)
    if not font:
        raise SystemExit("Install a Simplified Chinese font to render --plot.")
    plt.rcParams.update({"font.family": font, "mathtext.fontset": "stixsans",
                         "axes.unicode_minus": False, "font.size": 12})
    ink, grey, teal, red = "#182F44", "#53687B", "#00746C", "#C04E28"
    fig, axes = plt.subplots(1, 2, figsize=(12, 5), dpi=160, width_ratios=[1.24, 1])
    fig.subplots_adjust(top=.76, bottom=.19, left=.082, right=.97, wspace=.26)
    fig.text(.043, .90, "双自旋的熵与关联", weight="bold", fontsize=19, color=ink)
    fig.text(.044, .824, r"空间费率与距离的乘积 $\lambda d = 1/2$", color=grey, fontsize=12)
    for idx, ax in enumerate(axes):
        zoom = idx == 1
        radius = 0.12 if zoom else 1
        xs = [radius*j/800 for j in range(-800, 801)]
        offset = 2*LOG2 if zoom else 0
        ys = [values(x) for x in xs]
        ax.axhline(2*LOG2-offset, color="#A4B4BF", lw=1, ls="--")
        ax.axvline(0, color="#D7E1E6", lw=1)
        ax.plot(xs, [v[0]-offset for v in ys], lw=2.65, color=teal, label="吉布斯熵")
        ax.plot(xs, [v[2]-offset for v in ys], lw=2.65, color=red, label="几何熵")
        ax.set_xlim(-radius, radius)
        ax.set_ylim((-.012, .061) if zoom else (.64, 1.56))
        ax.set_xticks([radius*j/2 for j in range(-2, 3)])
        ax.set_yticks([-.01, 0, .02, .04, .06] if zoom else [.7, .9, 1.1, 1.3, 1.5])
        ax.yaxis.set_major_formatter(FormatStrFormatter("%.2f" if zoom else "%.1f"))
        ax.set_xlabel(r"自旋关联 $\rho$", color=ink, labelpad=6)
        ax.set_ylabel(r"相对独立状态的变化  $\Delta S/k_B$" if zoom else r"熵  $S/k_B$",
                      color=ink, labelpad=5)
        ax.grid(axis="y", color="#E6EDF1", linewidth=.7)
        ax.set_axisbelow(True)
        ax.tick_params(axis="both", length=0, labelsize=10, pad=6, colors=grey)
        for spine in ax.spines.values():
            spine.set_visible(False)
    axes[0].axvspan(-.12, .12, color="#DBE7F0", alpha=.5, zorder=-1)
    axes[0].text(0, .75, "弱关联区", color=grey, size=10, ha="center")
    axes[1].text(0, .049, "弱关联区", color=grey, size=11, ha="center")
    fig.legend(*axes[0].get_legend_handles_labels(), frameon=False, loc="upper right",
               bbox_to_anchor=(.974, .963), ncol=2, labelcolor=ink, fontsize=13)
    fig.savefig(Path(__file__).with_name("ising-entropy.png"), facecolor="white")
    plt.close(fig)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--plot", action="store_true", help="Rebuild the figure")
    args = parser.parse_args()
    check()
    if args.plot:
        plot()
