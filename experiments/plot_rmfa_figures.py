# -*- coding: utf-8 -*-
import json
import pathlib
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

BASE = pathlib.Path(__file__).resolve().parent
DATA = json.loads((BASE / "benchmark_results.json").read_text(encoding="utf-8"))
FIG_DIR = BASE.parent / "paper" / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.0,
    "axes.titlesize": 10.0,
    "axes.labelsize": 9.2,
    "legend.fontsize": 8.0,
    "xtick.labelsize": 8.0,
    "ytick.labelsize": 8.2,
})

fig, axes = plt.subplots(1, 3, figsize=(13.6, 3.85), dpi=300)
c_red = "#C03221"
c_blue = "#0B5FA5"
c_teal = "#117A65"
c_purp = "#6C3483"

# Panel (a): Attack / Failure Rates (%)
ax = axes[0]
labels_a = [
    "ATK-1a/b\nVerbatim\nFail",
    "ATK-2a/b\nDesync &\nReplay",
    "ATK-3\nPublic\nTracking",
    "ATK-4a/b\nIdxFlip &\nAirReplay",
    "ATK-5a/b\nRobot Key\n& BioLeak",
]
atks = DATA["attacks"]
orig_vals = [
    100.0 * (1000 - atks["atk1a_verbatim_reg_ok"]["orig"]) / 1000.0,
    100.0 * atks["atk2a_drop_desync"]["orig"] / 1000.0,
    100.0 * atks["atk3_public_tracking"]["orig_wins"] / 1000.0,
    100.0 * atks["atk4a_mau3_index_tamper"]["orig"] / 1000.0,
    100.0 * atks["atk5b_robot_biometric_link"]["orig"] / 1000.0,
]
sf_vals = [
    100.0 * (1000 - atks["atk1a_verbatim_reg_ok"]["sf_rmfa"]) / 1000.0,
    100.0 * atks["atk2a_drop_desync"]["sf_rmfa"] / 1000.0,
    100.0 * atks["atk3_public_tracking"]["sf_adv"],
    100.0 * atks["atk4a_mau3_index_tamper"]["sf_rmfa"] / 1000.0,
    100.0 * atks["atk5b_robot_biometric_link"]["sf_rmfa"] / 1000.0,
]

x = np.arange(len(labels_a))
w = 0.36
b1 = ax.bar(x - w / 2, orig_vals, width=w, color=c_red, edgecolor="#222222", linewidth=0.7, label="RMFA / RMFA*")
b2 = ax.bar(x + w / 2, sf_vals, width=w, color=c_blue, edgecolor="#222222", linewidth=0.7, label="SF-RMFA (Ours)")
ax.set_xticks(x)
ax.set_xticklabels(labels_a)
ax.set_ylim(0, 128)
ax.set_ylabel("Failure / Exploit Advantage (%)")
ax.set_title("(a) Falsification vs. SF-RMFA Repair")
ax.grid(axis="y", linestyle="--", alpha=0.45)
ax.legend(loc="upper center", ncol=2, frameon=True)

for bar in b1:
    h = bar.get_height()
    ax.text(bar.get_x() + bar.get_width() / 2, h + 2.5, f"{h:.0f}%", ha="center", va="bottom",
            fontsize=7.6, fontweight="bold", color=c_red)
for bar in b2:
    h = bar.get_height()
    lbl = f"{h:.1f}%" if h > 0.05 else "0%"
    dx = 0.04 if h > 0.05 else 0.0
    ax.text(bar.get_x() + bar.get_width() / 2 + dx, h + 2.5, lbl, ha="center", va="bottom",
            fontsize=7.6, fontweight="bold", color=c_blue)

# Panel (b): Server Authentication Latency vs Registered Clients N
ax = axes[1]
Ns = [row["N"] for row in DATA["scaling"]]
orig_srv = [row["orig_server_ms"] for row in DATA["scaling"]]
sf_srv = [row["sf_server_ms"] for row in DATA["scaling"]]
sf_cli = [row["sf_client_ms"] for row in DATA["scaling"]]
sf_rob = [row["sf_robot_ms"] for row in DATA["scaling"]]

ax.plot(Ns, orig_srv, marker="o", linewidth=1.9, color=c_red, label="RMFA* Server O(N) Lookup")
ax.plot(Ns, sf_cli, marker="^", linewidth=1.7, color=c_purp, label="SF-RMFA Client (0.29 ms)")
ax.plot(Ns, sf_rob, marker="s", linestyle="--", linewidth=1.6, color=c_teal, label="SF-RMFA Robot BioHash (0.22 ms)")
ax.plot(Ns, sf_srv, marker="D", linewidth=1.8, color=c_blue, label="SF-RMFA Server O(1) (0.18 ms)")
ax.set_xticks(Ns)
ax.set_xlabel("Registered Delivery Clients (N)")
ax.set_ylabel("C11 Execution Latency (ms)")
ax.set_title("(b) Server Scaling (Up to 323x Faster)")
ax.grid(True, linestyle="--", alpha=0.45)
ax.legend(loc="upper left", frameon=True)

# Panel (c): Exposed Robot Secret & Template Footprint (Bytes)
ax = axes[2]
cats = [
    "Robot Bio\nTemplate",
    "Robot Total\nSecret State",
    "Auth Wire\nPayload",
]
orig_b = [512, 548, 274]
sf_b = [32, 64, 362]
x3 = np.arange(len(cats))
b3_1 = ax.bar(x3 - w / 2, orig_b, width=w, color=c_red, edgecolor="#222222", linewidth=0.7, label="Original RMFA")
b3_2 = ax.bar(x3 + w / 2, sf_b, width=w, color=c_teal, edgecolor="#222222", linewidth=0.7, label="SF-RMFA (Ours)")
ax.set_yscale("log")
ax.set_ylim(10, 1800)
ax.set_xticks(x3)
ax.set_xticklabels(cats)
ax.set_ylabel("Footprint (Bytes, log scale)")
ax.set_title("(c) Outdoor Robot Exposure Reduction")
ax.grid(axis="y", linestyle="--", alpha=0.45)
ax.legend(loc="upper right", frameon=True)

for bar in b3_1:
    h = bar.get_height()
    ax.text(bar.get_x() + bar.get_width() / 2, h * 1.12, f"{int(h)}", ha="center", va="bottom",
            fontsize=7.8, fontweight="bold", color=c_red)
for bar in b3_2:
    h = bar.get_height()
    ax.text(bar.get_x() + bar.get_width() / 2, h * 1.12, f"{int(h)}", ha="center", va="bottom",
            fontsize=7.8, fontweight="bold", color=c_teal)

fig.tight_layout(pad=1.15)
pdf_path = FIG_DIR / "fig_rmfa_evaluation.pdf"
png_path = FIG_DIR / "fig_rmfa_evaluation.png"
fig.savefig(pdf_path, bbox_inches="tight")
fig.savefig(png_path, bbox_inches="tight", dpi=240)
print("SAVED_RMFA_FIGURES_OK:", pdf_path, png_path)
