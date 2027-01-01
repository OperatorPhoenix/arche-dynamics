# arche-dynamics

**ARCHĒ** updates node $i$ by dividing its net input by its total load, then shrinking the result toward zero.

$$
z_i^{+} =
\mathrm{shrink}_{\tau}\!\left(
\frac{u_i + g \sum_{e \to i} s_e m_e p_e}
     {g_L + |u_i| + g \sum_{e \to i} m_e |p_e|}
\right)
$$

Each incoming relationship $e$ contributes a product $p_e = \prod_{j \in e} z_j$ of current node values, counted $m_e$ times. Its sign $s_e \in \{-1,0,1\}$ affects only the numerator. Opposing inputs can cancel while both still add to the load.

Here $u_i$ is the external input, $g$ is the coupling gain, and $g_L$ is the leak. Shrinkage moves the ratio toward zero by $\tau$, stopping at zero. The result $z_i^{+}$ is the next value for a full update.

[Lean definition](Arche/Core.lean#L77-L95) · [Exact Python step](src/arche_dynamics/readout.py#L122-L174) · [Defaults, fractional updates and extra load](REFERENCE.md#2-governing-equations--structural-invariants)

Divisive feedback keeps network activations bounded, but standard smooth-limit heuristics break down near phase boundaries. `arche-dynamics` (**ARCHĒ**, ASCII: **ARCHE**) pairs a standalone Lean 4 proof library with an exact-rational Python reference engine for **Saturating Hypergraph Dynamics**. Use it to calculate memory collapse loads before writing a simulator, verify when a coarse-grained macro-model preserves a micro-network, size bounded-fan-in consensus trees, and check `float32` rollouts against exact `Fraction` arithmetic.

> See [REFERENCE.md](REFERENCE.md) for API signatures, boundary IDs, Lean 4 theorem tables, and extended scripts.

---

## Where Smooth Approximations and Cluster Averages Break

Standard network analyses assume tiny noise deadzones barely shift thresholds, fractional smoothing only slows decay, and cluster averages preserve mixed-order interactions. On saturating multilinear hypergraphs, all four assumptions fail:

| Common Assumption | What Actually Happens | Exact Boundary Proved & Computable Here |
| :--- | :--- | :--- |
| Smooth threshold ($c^* = m_s / 4$) holds for small deadzones | Any deadzone $\tau > 0$ pushes the saddle-node below $m_s / 4$ | $z_{\text{sn}}(\tau) = \frac{1 - 4\tau + \sqrt{1 + 8\tau}}{4} < \frac{1}{2}$ gives $c^*(m_s, \tau) < m_s / 4$ |
| Subcritical states die to zero at any update rate | Fractional updates ($0 < r < 1$) never hit exact zero in finite ticks | $r = 1$ reaches `0` in finite steps; $0 < r < 1$ decays as $(1 - r)^d z(t_0) > 0$ |
| Averaging $M$ nodes per cluster preserves mixed-order dynamics | Expanding an arity-$k_e$ edge creates $M^{k_e}$ micro-terms and skews weights | Nonnegative micro-gain $g / M^{d_{\max}}$ restores the macro-law natively iff $M^{d_{\max} - k_e} m_e \le 8$ |
| Asynchronous relays enforce the same quorum as balanced trees | Un-gated relays stitch rotating honest pulses into a forged commit | Synchronous trees take $T = 2\lceil\log_3 K\rceil - 1$ ticks; async safety needs fixed-epoch support |

Four concrete checks make these walls visible by hand. For a subcritical $m_s = 6$ latch under sleep shunt $d^0 = 1/4$ ($g = 11/32, g_L = 1/2, \tau = 2^{-20}, z(0) = 1/2$), single-rate $r = 1$ hits **exact zero at tick 12**, while fractional $r = 1/2$ stays positive at tick 30 ($z(30) \approx 1.29 \times 10^{-5}$). Grouping $M = 2$ micro-nodes per macro-node at max arity $d_{\max} = 3$ rescales a quadratic edge ($k_e = 2, m_e = 4$) to $2^{3-2}\cdot 4 = 8 \le 8$, which fits natively. Under that same grouping, a unary edge ($k_e = 1, m_e = 3$) jumps to $12 > 8$ and requires multi-stage decomposition.

In voting networks, a 9-leaf tree (6 honest, 3 Byzantine) with at most 2 honest leaves active per tick outputs `0` under synchronous merging. An un-gated asynchronous relay stitches earlier sub-quorum pulses together and hits a forged root output above `3/5` by tick 5. Finally, identical symmetric clones stay locked in phase until symmetry breaks, and a uniform sleep shunt $d_{\text{sleep}} = 1/4$ prunes $m = 6$ traces while preserving $m = 8$ cores; equal-multiplicity ($m = 7$) revisable cores require two orthogonal sleep phases.

---

## Quickstart

Install **`arche-dynamics`** from PyPI (**not** bare `arche`, an unrelated dataset package) and import it as `arche`:

```bash
pip install arche-dynamics
```

```python
from fractions import Fraction
import numpy as np
import arche_dynamics as arche

# 1. Exact deadzone shift: any positive tau lowers the m_s = 8 collapse load below 2.0
c_smooth = float(arche.critical_load_c_star(8.0, 0.0))
c_deadzone = float(arche.critical_load_c_star(8.0, 0.01))
print(f"Critical load c*(m_s=8): tau=0 -> {c_smooth:.6f}, tau=0.01 -> {c_deadzone:.6f}")

# 2. Exact Fraction vs. float32 step parity on a 2-node mutual-excitation latch
circuit = arche.build_csr_from_incoming(2, [[(+1, 8, (1,))], [(+1, 8, (0,))]], sens_idx=(0,))
exact = arche.recon_step_exact(arche.csr_to_exact_incoming(circuit), [Fraction(3, 4), Fraction(3, 4)], [Fraction(1, 2), Fraction(0)])
f32 = arche.recon_step_f32(circuit, np.array([0.75, 0.75], dtype=np.float32), np.array([0.5], dtype=np.float32))
print("Force-balance residual:", exact["max_abs_balance_residual"])
print("exact vs f32 z_next:", [round(float(v), 6) for v in exact["z_recon"]], "vs", [round(float(v), 6) for v in f32["z_recon"]])
```

```bash
python -m arche_dynamics.verify
```

---

## What the Proofs Cover and Where They Stop

Every theorem here is machine-checked in Lean 4 with zero `sorry` and standard axioms only, paired with exact `Fraction` checks in Python. Each guarantee stops at a clear mathematical boundary.

Divisive normalization keeps the single-step target inside $(-1, 1)$ for any real input, yet multi-tick trajectory confinement ($|z_i(t)| \le 1$) requires convex update rates $r_i \in (0, 1]$ and initial states inside $[-1, 1]$. Smooth $\tau = 0$ formulas overestimate stability whenever $\tau > 0$. In chiral rings with $\tau > 0$, the Jacobian at the origin vanishes inside the deadzone, so oscillations form an excitable bistable basin, not a linear supercritical Hopf bifurcation.

Exact arity-compensated macro-reductions hold from arbitrary off-diagonal microstates only on the nonnegative cone ($s_e \neq -1, u \ge 0, z \ge 0$) at rescaled micro-gain $g / M^{d_{\max}}$. Multi-stage factorizations when $M^{d_{\max} - k_e} m_e > 8$ remain open. Positive-cone arity-2 hypergraphs compile any $P$-instruction, $D$-capacity 2-counter Minsky machine on $N = P + 2(D + 1)$ nodes at $r = 1$. That Turing universality belongs to the extensible family as $D$ grows, never to a fixed-$N$ graph. Arbitrary-graph $\tau > 0$ depth lower bounds, multi-epoch rotating-support asynchronous consensus, and an empirical 17-node complete-graph bulk-stiffening freeze remain open problems.

See [REFERENCE.md](REFERENCE.md) for governing equations, formal boundary IDs, the Lean 4 module table, and extended verification scripts.

---

## Across the Rest of the Collection

Finite fan-in limits, deadzone phase shifts, and nonlinear coarse-graining recur across clockless hardware circuits, competitive-inhibition enzyme pools, organizational bottleneck models, and discrete developmental dynamics. `arche-dynamics` supplies the standalone mathematical root for that hypergraph family, while sibling packages cover independent areas such as pure mathematics, static neural forensics, and exact IEEE-754 arithmetic.

- Companion paper `P01` (*Phase Diagrams, Quorum Latency, Prescribed-Macro Quotients, and Composed Byzantine Consensus in Saturating Multilinear Hypergraphs*) in [OperatorPhoenix/open-library](https://github.com/OperatorPhoenix/open-library).
- Downstream hypergraph packages: [OperatorPhoenix/theia](https://github.com/OperatorPhoenix/theia), [OperatorPhoenix/theia-silicon](https://github.com/OperatorPhoenix/theia-silicon), and [OperatorPhoenix/theia-biophysics](https://github.com/OperatorPhoenix/theia-biophysics).
- Adjacent repositories: [OperatorPhoenix/theia-algorithms](https://github.com/OperatorPhoenix/theia-algorithms), [OperatorPhoenix/physis](https://github.com/OperatorPhoenix/physis), and [OperatorPhoenix/genesis](https://github.com/OperatorPhoenix/genesis).
- Full specification in [REFERENCE.md](REFERENCE.md) · `MITNC-1.1` (`LicenseRef-MITNC-1.1`; see `LICENSE`) · Citation metadata in `CITATION.cff`.
