# arche-dynamics (`ARCHĒ`): Technical Reference

This reference contains the package coordinates, governing equations, Python and CLI API surface, formal boundaries (`ARCHE-B01..B05`), compiled Lean 4 module and theorem anchors (`Arche.*`), terminology crosswalk, and runnable verification recipes for `arche-dynamics`. For a short overview, see [README.md](README.md).

---

## 1. Package & Build Coordinates

| Field | Value |
| :--- | :--- |
| PyPI Distribution | `arche-dynamics` (`pip install arche-dynamics`; optional CUDA extra: `pip install "arche-dynamics[cuda]"`) |
| PyPI Collision Warning | Install `arche-dynamics`, **not** bare `arche` (an unrelated dataset utility on PyPI) |
| Python Import Idiom | `import arche_dynamics as arche` (`arche.__dist__ == "arche-dynamics"`) |
| Release Version | `0.1.6` |
| GitHub Repository | `https://github.com/OperatorPhoenix/arche-dynamics` |
| Runtime Dependencies | Python `>= 3.10`, `numpy >= 1.24` (`0` `torch`, `0` `scipy`, optional `cupy` under `[cuda]`) |
| Isolated Runtime Flags | Safe under `python -I -B -O` (Python 3.10) and `python -I -P -B -O` (Python 3.11+); zero bare `assert`s (`ArcheRefusal` / `arche_check` enforce invariants under `-O`) |
| Lean 4 Root & Toolchain | `lake build Arche` · `leanprover/lean4:v4.32.1` + `mathlib@v4.32.1` (`external_cone_size = 0`, `0 sorry`, axioms `[Classical.choice, Quot.sound, propext]`) |
| Compiled Theorem Census | `21` modules (`18` core + `3` lifted pure-Mathlib helpers), `423` primary theorems (`419` universal `law` + `4` concrete `point`), `203` structural declarations (`public_theorem_index.json`) |
| License & Citation | `MITNC-1.1` (`LicenseRef-MITNC-1.1`; see `LICENSE`); dual `ARCHĒ`/`ARCHE` metadata in `CITATION.cff` (`CFF v1.2.0`) |

---

## 2. Governing Equations & Structural Invariants

Take a finite coordinate set $V = \{0, \dots, N-1\}$ with state $z(t) \in (-1, 1)^N$ (or positive cone $[0, 1)^N$) and external drive $u(t)$. Each node $i$ has a finite list of incoming integer hyperedges $e \in E(i)$ with sign $s_e \in \{-1, 0, +1\}$ (where $0$ is a pure denominator shunt), positive integer multiplicity $m_e \in \mathbb{N}^+$, and distinct factor tuples per incoming row (`OL2` `Nodup`). Native 16-bit hardware encodings bound $1 \le k_e = |e| \le 3$ and $m_e \le 8$.

$$
y_i(t) = \frac{u_i(t) + g \sum_{e \in E(i)} s_e\, m_e \prod_{j \in e} z_j(t)}{g_L + |u_i(t)| + g\, d_i^0 + g \sum_{e \in E(i)} m_e \left|\prod_{j \in e} z_j(t)\right|},
\qquad
z_i(t+1) = (1 - r_i)\, z_i(t) + r_i \mathrm{shrink}_\tau\!\big(y_i(t)\big)
$$

Here $\mathrm{shrink}_\tau(y)$ equals $\max(y - \tau, 0)$ for $y > \tau$, $\min(y + \tau, 0)$ for $y < -\tau$, and $0$ for $|y| \le \tau$. Relaxation rates satisfy $r_i \in (0, 1]$, and canonical rational defaults are:

$$
g = \frac{11}{32}, \qquad g_L = \frac{1}{2}, \qquad \frac{g_L}{g} = \frac{16}{11}, \qquad \tau = 2^{-20} = \frac{1}{1{,}048{,}576}.
$$

Lowercase $d_i^0 \ge 0$ denotes a dimensionless $g$-normalized tonic shunt (dimensionless load $c_i = g_L / g + d_i^0$). Uppercase $D_i^0 = g\, d_i^0$ denotes physical shunt conductance, so $d_{\text{sleep}} = 1/4$ adds conductance $D_{\text{sleep}} = 11/128$ and raises load to $c_{\text{sleep}} = 75/44$.

Confinement separates single-step targets from trajectories: `Arche.Core.ol1Step_abs_lt_one` proves $|F_i(u, z)| < 1$ for every $z \in \mathbb{R}^N$. Multi-tick invariance $|z_i(t)| \le 1$ for all $t \ge 0$ also requires $r_i \in (0, 1]$ and $|z_i(0)| \le 1$.

---

## 3. Public CLI & Python API Reference

### 3.1 CLI & Test Entry Points

```bash
# Standalone verification CLI and bundled example script (add -P on Python 3.11+):
python -I -B -O -m arche_dynamics.verify
python -I -B -O examples/verify_arche.py

# Full unittest suite (exact parity, CTS_01..14 witnesses & counterexamples, import closure):
python -I -B -O -m unittest discover -s tests -v

# Lean 4 package build:
lake build Arche
```

### 3.2 Core Python Modules (`src/arche_dynamics/`)

| Module | Key Exports & Responsibilities |
| :--- | :--- |
| `schema.py` | `G_EXACT` (`11/32`), `GL_EXACT` (`1/2`), `TAU_EXACT` (`2^-20`), `CircuitTerm`, `HyperedgeTerm`, `OneLawCSR`, `ArcheHypergraph`, `ArcheRefusal`, `arche_check`, `build_csr_from_incoming`, `csr_to_exact_incoming`, `verify_ol2_nodup`, `format_exact_fraction`, `state_sha256_fingerprint`, `load_csr_npz`, `save_csr_npz` |
| `readout.py` | `recon_step_exact`, `recon_step_f32`, `shrink_tau_exact`, `fixed_point_z_star`, `critical_load_c_star`, `audit_three_channel_unmasking`, `bitwise_ulp_stats`, `dual_fraction_f32_dict` |
| `physics.py` | `Physics` (`rollout_exact`, `rollout_f32` with per-node convex relaxation rates), `FastReconStepperF32` |
| `lifters.py` | `NonNegativeAssembler`, `NonNegativeChartAssembler`, `quorum_tree`, `quorum_tree_latency`, `phase_ring`, `delay_ladder`, `dual_rail_signed_pair`, `capability_diode`, `impedance_adapter_diode`, `weber_ratiometric_gauge`, `simplex_reservoir`, `build_curvature_revision_network`, `build_energy_arousal_gate` |
| `quotient.py` | `QuotientReport`, `quotient_dispatch`, `certify_circuit_macro_emergence`, `audit_clone_collapse_and_equitability`, `audit_kadanoff_rg_block_lumpability`, `audit_origin_order1_jacobian_and_strong_loops`, `audit_reciprocal_koopman_eigenfunction`, `cegar_split_macro_partition` |
| `phase_and_semiconjugacy.py` | Executable companions for `CTS_01..14`: `audit_one_hop_quorum_margin_exact`, `audit_subcritical_rate_extinction_exact`, `build_excitable_ring`, `build_tdma_contention_ring`, `build_single_graph_bft_quorum`, `build_two_copy_distinct_tuple_bft_quorum`, `build_gain_restored_ternary_quorum_tree`, `build_arity_compensated_tensor_fiber_lift`, `build_composed_native_bft_relay_commit_machine`, `compile_minsky_hypergraph`, `encode_minsky_exact`, `decode_minsky_state`, `cegar_refine_step` |
| `enclosures.py` / `cuda_stepper.py` / `verify.py` | Certified interval enclosures, optional CuPy/CUDA stepper, and standalone verification entry point |

---

## 4. Formal Mathematical Boundaries (`ARCHE-B01..B05`) & Open Frontiers

Every boundary below mirrors `release_manifest.json` (`known_mathematical_boundaries`) and `P01`:

| ID | Severity | Boundary Statement & Anchors |
| :--- | :--- | :--- |
| `ARCHE-B01` | `regime_condition` | **Zero vs. Positive Deadzone ($\tau = 0$ vs. $\tau > 0$) and Subcritical Extinction:** Canonical smooth dimensionless shunt $d_{\text{crit}}^0 = 6/11$ (load $c_{\text{crit}} = g_L / g + d_{\text{crit}}^0 = 2$ at $m_s = 8$) holds only at $\tau = 0$. For every $\tau > 0$, $z_{\text{sn}}(\tau) = \frac{1 - 4\tau + \sqrt{1 + 8\tau}}{4} < \frac{1}{2}$ (via $\Delta(\tau) = 1 + 8\tau$) lowers $c^*(m_s, \tau) < m_s / 4$ ($c^*(8, 2^{-20}) \approx 1.99999237$). Above $c^*$, finite-time exact zero extinction holds at $r = 1$ (tick `12` from $z(0) = 1/2$ at $m_s = 6, d^0 = 1/4, \tau = 2^{-20}$; tick `1` from $z(0) = 1/16$ at $\tau = 1/16$ since $T(1/16) = 11/811 < 1/16$), while $0 < r < 1$ decays geometrically as $z(t_0 + d) = (1 - r)^d z(t_0) > 0$. (`cts01a_*`, `cts01b_*`, `cts06_*`) |
| `ARCHE-B02` | `sharp_wall` | **Four-Level Quotient Hierarchy & Arity-Compensation Budget:** Equitable partitions preserve dynamics only on the synchronized diagonal (`cts08b`). Shared incoming wiring contracts intra-fiber differences yet fails behavioral quotient on asymmetric leader latches at every rate $r \in (0, 1]$ (`cts11a`). Fixed canonical gain admits no all-state fiber quotient for uniform fiber size $M \ge 2$ (`cts13a`). On the nonnegative cone ($s_e \neq -1, u_0 \ge 0, z \ge 0$), micro-gain $g_{\text{micro}} = g / M^{d_{\max}}$ (fixed $g_L$) with edge scaling $M^{d_{\max} - k_e}$ preserves the unaltered macro-system and fits native $m \le 8$ iff $M^{d_{\max} - k_e} m_e \le 8$ (`cts13b`). |
| `ARCHE-B03` | `regime_condition` | **Fixed-$N$ vs. Uniform Extensible Family Minsky Universality:** `cts09` compiles any $P$-instruction, $D$-capacity 2-counter Minsky machine into a positive-cone arity-2 hypergraph on $N = P + 2(D + 1)$ nodes with exact noiseless synchronous ($r = 1$) step equality. Unbounded counter growth requires the uniform extensible family $\{G(P, D)\}_{D \in \mathbb{N}}$, never a fixed-$N$ graph. |
| `ARCHE-B04` | `sharp_wall` | **Synchronous Quorum vs. Asynchronous Relay Temporal-Skew Forgery:** In un-gated asynchronous relays over `9` leaves (`6` honest + `3` Byzantine, `<= 2` honest active/tick), temporal skew stitches rotating honest pulses into a forged root output `> 3/5` by tick `5` while the synchronous balanced tree outputs `0` (`cts14a`). Native $k \le 3, m \le 8$ arbitrary-$f$ BFT commit (`cts14b`, $2f + 1 \le N$, $2f + 1 \le 3^L$ with $L = L_0 + 1 = \lceil \log_3 K \rceil$, $0 \le \tau \le 1/64$, latency $T = 2L - 1$) requires fixed single-epoch support and synchronous stage scheduling. At $N = 3f + 1$, traitor abstention plus silent honest voters collapses an un-latched single-graph quorum in one step (`cts07`). |
| `ARCHE-B05` | `open_problem` | **Empirical $K_{17}$ Coupled Bulk-Stiffening Freeze:** Simulations on 17-node complete graphs ($K_{17}$) show a coupled bulk-stiffening phase freeze not yet closed as a Lean theorem. |

Three further mathematical frontiers remain open: tight analog margin lower bounds for arbitrary un-restored multi-hop $\tau > 0$ directed acyclic graphs (DAGs) beyond `cts03a/b` and `cts12`; multi-epoch rotating-support asynchronous BFT view-change resets beyond `cts14b` and optimal $3f + 1$ King-phase abstention recovery beyond `cts07`; and multi-stage native $m \le 8$ factorizations outside `cts13b`'s direct $M^{d_{\max} - k_e} m_e \le 8$ band, alongside global high-dimensional non-equitable $\tau > 0$ bifurcation manifolds.

Pre-genetic heredity theorems (`GeneticOriginsLaws`) mixing unnormalized monomials, hard-clipped recurrences, and divisive dynamics are excluded from `arche-dynamics` and reconciled separately in `theia-biophysics` (`TheiaBiophysics.GeneticOriginsReconciled`).




### Citation and External Literature

Cite this repository via [`CITATION.cff`](CITATION.cff) (or GitHub's *Cite this repository* sidebar) as `Phoenix (2027), arche-dynamics, https://github.com/OperatorPhoenix/arche-dynamics`. Primary external literature engaged across this package and companion manuscript P01 includes Carandini and Heeger (2012, DOI `10.1038/nrn3136`), Kemeny and Snell (1960/1976, ISBN `978-0-387-90192-3`), Golubitsky and Stewart (2005, DOI `10.1142/9789812702067_0002`), Hoel, Albantakis, and Tononi (2013, DOI `10.1073/pnas.1314922110`), Hoel (2025, `arXiv:2503.13395`), Minsky (1961, DOI `10.2307/1970290`), Cook (2004, DOI `10.25088/ComplexSystems.15.1.1`), Lamport, Shostak, and Pease (1982, DOI `10.1145/357172.357176`), and Castro and Liskov (1999, 2002). Full bibliographic records and BibTeX templates live in [`open-library/REFERENCES.md`](https://github.com/OperatorPhoenix/open-library/blob/main/REFERENCES.md).

---

## 5. Compiled Lean 4 Module Table & Key Theorem Anchors

Every declaration below is validated against `public_theorem_index.json` (`leanprover/lean4:v4.32.1`, `mathlib@v4.32.1`, `0 sorry`, standard axioms only). Alongside the `18` core modules below, `3` pure-Mathlib helper leaves (`Arche.Core.Async`, `Arche.Core.CEGAR`, `Arche.Phase.MinskyISA`) are bundled verbatim for kernel-level elaborated AST preservation.

| # | Public Lean Module | File Path | Default Role |
| :-: | :--- | :--- | :--- |
| 1 | `Arche.Core` | `Arche/Core.lean` | `public_flagship` |
| 2 | `Arche.Foundations.BalancedInhibition` | `Arche/Foundations/BalancedInhibition.lean` | `supporting_mechanism` |
| 3 | `Arche.Foundations.ChargeCalculus` | `Arche/Foundations/ChargeCalculus.lean` | `supporting_mechanism` |
| 4 | `Arche.Foundations.CurvatureRevision` | `Arche/Foundations/CurvatureRevision.lean` | `supporting_mechanism` |
| 5 | `Arche.Foundations.DivisiveLatch` | `Arche/Foundations/DivisiveLatch.lean` | `public_flagship` |
| 6 | `Arche.Foundations.MemoryRigidity` | `Arche/Foundations/MemoryRigidity.lean` | `supporting_mechanism` |
| 7 | `Arche.Foundations.SimplicialTopology` | `Arche/Foundations/SimplicialTopology.lean` | `public_flagship` |
| 8 | `Arche.Calculus.CausalEmergenceAndReadout` | `Arche/Calculus/CausalEmergenceAndReadout.lean` | `public_flagship` |
| 9 | `Arche.Calculus.PositiveConeAndPreimage` | `Arche/Calculus/PositiveConeAndPreimage.lean` | `supporting_mechanism` |
| 10 | `Arche.Calculus.SteeringFoundations1` | `Arche/Calculus/SteeringFoundations1.lean` | `supporting_mechanism` |
| 11 | `Arche.Calculus.SteeringFoundations2` | `Arche/Calculus/SteeringFoundations2.lean` | `supporting_mechanism` |
| 12 | `Arche.Calculus.SteeringFoundations3` | `Arche/Calculus/SteeringFoundations3.lean` | `supporting_mechanism` |
| 13 | `Arche.Calculus.StructuralMorphology` | `Arche/Calculus/StructuralMorphology.lean` | `supporting_mechanism` |
| 14 | `Arche.Seeds.MasterSeedLaws` | `Arche/Seeds/MasterSeedLaws.lean` | `public_flagship` |
| 15 | `Arche.Phase.CTS01_05_PhaseAndQuorum` | `Arche/Phase/CTS01_05_PhaseAndQuorum.lean` | `public_flagship` |
| 16 | `Arche.Phase.CTS06_09_DeadzoneAndMinsky` | `Arche/Phase/CTS06_09_DeadzoneAndMinsky.lean` | `public_flagship` |
| 17 | `Arche.Phase.CTS10_12_CubicQuotientLatency` | `Arche/Phase/CTS10_12_CubicQuotientLatency.lean` | `public_flagship` |
| 18 | `Arche.Phase.CTS13_14_ArityAndAsyncBFT` | `Arche/Phase/CTS13_14_ArityAndAsyncBFT.lean` | `public_flagship` |

### Selected Primary Theorem Anchors (Verified in `public_theorem_index.json`)

| Topic | Verified Lean 4 Theorem FQNs |
| :--- | :--- |
| Core Invariants (`OL1`–`OL3`) | `Arche.Core.ol1Step_abs_lt_one`, `Arche.Core.ol2_unrestrictedFanOut_zeroSenderBackloading`, `Arche.Core.ol3_graphAutomorphism_stepEquivariance` |
| Master Seed Laws (`MSL`) | `Arche.Seeds.MasterSeedLaws.msl2_canonical_six_elevenths_rim`, `Arche.Seeds.MasterSeedLaws.msl7_convex_relaxation_fixed_point_and_separatrix_invariance` |
| Sleep Consolidation | `Arche.Calculus.CausalEmergenceAndReadout.theia_canonicalConstants_cooperativeConsolidation_and_sleepPruning`, `Arche.Calculus.CausalEmergenceAndReadout.theia_singlePhaseSleep_consolidationPruning_impossibility` |
| Phase Diagrams & Oscillators (`CTS_01`–`06`) | `Arche.Phase.CTS01_05_PhaseAndQuorum.cts01a_positive_tau_multirate_saddle_node_phase_diagram`, `Arche.Phase.CTS01_05_PhaseAndQuorum.cts01b_positive_tau_subcritical_finite_time_zero_extinction`, `Arche.Phase.CTS01_05_PhaseAndQuorum.cts02_positive_tau_excitable_ring_bistability`, `Arche.Phase.CTS01_05_PhaseAndQuorum.cts04a_tdma_symmetry_obstruction_vs_broken_symmetry_convergence`, `Arche.Phase.CTS06_09_DeadzoneAndMinsky.cts06_fractional_rate_positive_floor_and_finite_time_geometric_tail` |
| Minsky & Quotients (`CTS_08`–`13`) | `Arche.Phase.CTS06_09_DeadzoneAndMinsky.cts08b_equitable_quotient_off_diagonal_permanent_split_and_mean_noncommutation`, `Arche.Phase.CTS06_09_DeadzoneAndMinsky.cts09_end_to_end_physical_positive_cone_arity2_minsky_hypergraph_compiler`, `Arche.Phase.CTS10_12_CubicQuotientLatency.cts11a_shared_wiring_leader_latch_breaks_behavioral_quotient_at_all_rates`, `Arche.Phase.CTS13_14_ArityAndAsyncBFT.cts13a_canonical_fixed_gain_all_state_fiber_quotient_impossibility_vs_noncanonical_escape`, `Arche.Phase.CTS13_14_ArityAndAsyncBFT.cts13b_arity_compensated_tensor_lift_preserves_unscaled_macro_and_native_budget_iff` |
| Quorum Latency & BFT (`CTS_07`, `12`, `14`) | `Arche.Phase.CTS06_09_DeadzoneAndMinsky.cts07_single_graph_bft_quorum_convergence_forgery_wall_and_3f1_abstention_dichotomy`, `Arche.Phase.CTS10_12_CubicQuotientLatency.cts12_unrestored_cubic_decay_vs_all_depth_2L_minus_1_gain_restored_quorum_tree_margin`, `Arche.Phase.CTS13_14_ArityAndAsyncBFT.cts14a_synchronous_balanced_tree_simultaneous_quorum_vs_async_relay_temporal_skew_forgery`, `Arche.Phase.CTS13_14_ArityAndAsyncBFT.cts14b_composed_arbitrary_f_native_arity3_mult8_async_bft_relay_commit_machine` |

### Historical Terminology Crosswalk (`One Law` -> `ARCHĒ` / `SHD`)

| Historical Alias | Public `ARCHĒ` (`ARCHE`) Name | Notes |
| :--- | :--- | :--- |
| `One Law / Positive-Cone One-Law` | ARCHĒ (ASCII: ARCHE): Saturating Hypergraph Dynamics (SHD) | Public field name and dynamical law |
| `One Law update rule` | The saturating hypergraph law | Divisive hypergraph update with `shrink_tau` and convex rate $r_i \in (0, 1]$ |
| `One Law analytical suite / Reflux CTS` | Saturating Hypergraph Calculus | Exact `Fraction`/`float32` readout, 3-channel force split, lifters, 4-level quotients, `CTS_01..14` |
| `TheiaRefusal / theia_check` | `ArcheRefusal` / `arche_check` | Fail-closed `-B -O`-safe runtime invariant guard |

### Manuscript Crosswalk & Provenance

Primary manuscript: `P01` (*Phase Diagrams, Quorum Latency, Prescribed-Macro Quotients, and Composed Byzantine Consensus in Saturating Multilinear Hypergraphs*). Deterministic export revision: `40a63cb725d8f235d45966736c7f70573f9c5f62` (see `release_manifest.json`, `symbol_redirects.json`, and `public_theorem_index.json`).

Research architecture, theorem selection, and adversarial falsification standards were directed by Phoenix. Lean 4 formalizations and executable Python verifiers were co-developed with AI research agents and checked independently by the Lean 4 kernel (`0 sorry`, standard axioms only) and isolated unittest suites.

---

## 6. Extended Verification Recipes (`python -I -B -O`)

### 6.1 Exact `Fraction` vs. `float32` Parity & Force-Balance Accounting

```python
from fractions import Fraction
import numpy as np
import arche_dynamics as arche

arche.arche_check(arche.__dist__ == "arche-dynamics", "DIST", f"unexpected dist {arche.__dist__!r}")
arche.arche_check(arche.__version__ == "0.1.6", "VER", f"unexpected version {arche.__version__!r}")

circuit = arche.build_csr_from_incoming(
    n_coords=2,
    incoming=[
        [(+1, 8, (1,))],
        [(+1, 8, (0,))],
    ],
    sens_idx=(0,),
    name="two_node_latch",
)
incoming = arche.csr_to_exact_incoming(circuit)

exact_out = arche.recon_step_exact(
    incoming,
    [Fraction(3, 4), Fraction(3, 4)],
    [Fraction(1, 2), Fraction(0, 1)],
)
f32_out = arche.recon_step_f32(
    circuit,
    np.array([0.75, 0.75], dtype=np.float32),
    np.array([0.5], dtype=np.float32),
)

arche.arche_check(
    exact_out["max_abs_balance_residual"] == 0,
    "FORCE-BALANCE",
    "exact force balance residual must vanish identically",
)
print("exact z_next:", [arche.format_exact_fraction(v) for v in exact_out["z_recon"]])
print("f32   z_next:", [round(float(v), 6) for v in f32_out["z_recon"]])
```

### 6.2 `CTS_01a` Positive-Deadzone Saddle-Node Shift & Fail-Closed `OL2` `Nodup` Guard

```python
import arche_dynamics as arche

z_zero = float(arche.fixed_point_z_star(0.0))
c_zero = float(arche.critical_load_c_star(8.0, 0.0))
z_pos = float(arche.fixed_point_z_star(0.01))
c_pos = float(arche.critical_load_c_star(8.0, 0.01))

arche.arche_check(abs(z_zero - 0.5) < 1e-12, "CTS01-Z0", f"expected z*(0)=0.5, got {z_zero}")
arche.arche_check(abs(c_zero - 2.0) < 1e-12, "CTS01-C0", f"expected c*(8,0)=2.0, got {c_zero}")
arche.arche_check(c_pos < c_zero, "CTS01-SHIFT", "positive tau strictly lowers critical load c*")
print(f"tau=0.00: z*={z_zero:.6f}, c*(m_s=8)={c_zero:.6f}")
print(f"tau=0.01: z*={z_pos:.6f}, c*(m_s=8)={c_pos:.6f}")

rejected = False
try:
    arche.build_csr_from_incoming(n_coords=1, incoming=[[(+1, 8, (0, 0)), (+1, 8, (0, 0))]])
except arche.ArcheRefusal:
    rejected = True
arche.arche_check(rejected, "OL2-NODUP", "duplicate incoming factor tuples must raise ArcheRefusal")
print("OL2 Nodup guard: verified")
```

### 6.3 Multi-Rate Leaky Integration (`MSL_7` Fixed-Point Invariance)

```python
from fractions import Fraction
import numpy as np
import arche_dynamics as arche

circuit = arche.build_csr_from_incoming(
    n_coords=2,
    incoming=[[(+1, 8, (1,))], [(+1, 8, (0,))]],
    name="multirate_latch",
)
phys = arche.Physics(circuit, rates=[Fraction(1, 4), Fraction(1, 2)])
traj_exact = phys.rollout_exact([Fraction(3, 4), Fraction(3, 4)], ticks=3)
traj_f32 = phys.rollout_f32(np.array([0.75, 0.75], dtype=np.float32), ticks=3)

arche.arche_check(len(traj_exact) == 4 and traj_f32.shape == (4, 2), "ROLLOUT-LEN", "unexpected trajectory length")
max_diff = max(abs(float(q) - float(f)) for q, f in zip(traj_exact[-1], traj_f32[-1]))
arche.arche_check(max_diff < 1e-5, "ROLLOUT-PARITY", f"exact vs float32 drift {max_diff}")
print("3-tick exact vs float32 max diff:", f"{max_diff:.2e}")
```
