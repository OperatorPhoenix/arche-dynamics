import Mathlib
import Arche.Calculus.SteeringFoundations2

/-!
# One-Law Steering Foundations — Part 3 (`Rungs 12–17`: Compositional Gluing, Inverse Graph ID, Async Handshaking, Hidden-Layer Black-Box ID & Local Append-Only Plasticity)

Machine-checked, `0 sorry`, `0` warning formalization (`[propext, Classical.choice, Quot.sound]`)
continuing `OneLawSteeringFoundations` (`Rungs 0–4`, 42 theorems) and
`OneLawSteeringFoundationsPart2` (`Rungs 5–11`, 33 theorems) into:
- **Rung 12 (`N = 16..128`):** Whole-module encapsulation invariance, multi-bridge gated gluing
  zero-crosstalk, additive conserved fan-out & shared-pool spillover composition laws, and global
  positive-cone `[0, 1)^N` invariance for compiled `s ∈ {0, +1}` One-Law hypergraphs.
- **Rung 14:** Exact inverse graph identification from full-state trajectories (`u`-probe denominator
  recovery, linear/monomial uniqueness, saturation-masking degeneracy).
- **Rung 15:** Timing-insensitive positive-cone interfaces (Muller C-element, dual-rail completion,
  delay-insensitive quadratic-ACK/REQ 3-phase ring, async cone & fixed-point invariance).
- **Rung 16:** Hidden-layer external black-box identifiability & Möbius gauge classification
  (2-hop excitatory chains, wide hidden pole/residue uniqueness, hidden shunt gauge degeneracy,
  depth-3 linear Möbius closure vs. quadratic breaking, recurrent self-loop gauge breaking).
- **Rung 17:** Local append-only positive-cone plasticity under delayed consequences (delayed-brake
  futility, impulsive addiction wall `iff`, parameter-free Goldilocks completion-gate shunt window
  `iff`, over-quenching paralysis wall, error-driven minimal stopping, strict shunt monotonicity).

All theorems rest solely on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace Arche.Calculus.SteeringFoundations3

open Arche.Core
open Arche.Calculus.PositiveConeAndPreimage
open Arche.Calculus.SteeringFoundations1
open Arche.Calculus.SteeringFoundations2

/-! ## §1. Rung 12 (`N = 16..128`): Compositional Gluing Soundness & Positive-Cone Machine Invariance -/

/-- **Whole-Module Encapsulation Invariance (`R12_01`, lifting `R5_07`):**
If every incoming edge of every coordinate inside module `A` references only coordinates inside `A`,
then modifying arbitrary coordinates outside `A` leaves `ol1Step` identically invariant across all
of `A`. -/
theorem r12_disjoint_module_encapsulation_invariance
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau : ℝ) (u z1 z2 : Fin N → ℝ) (A : Fin N → Prop)
    (hclosed : ∀ i, A i → ∀ e ∈ G.incoming i, ∀ j ∈ e.factors, A j)
    (hagreeA : ∀ j, A j → z1 j = z2 j) :
    ∀ i, A i → ol1Step g gL tau G u z1 i = ol1Step g gL tau G u z2 i :=
  fun i hi =>
    r5_downstream_collateral_cone_invariance G g gL tau u z1 z2 i
      (fun e he j hj => hagreeA j (hclosed i hi e he j hj))

/-- **Multi-Bridge Gated Gluing Zero-Crosstalk Theorem (`R12_02`):**
Gluing an arbitrary bank of inter-module hyperedge bridges `bridges : Fin N → List (OneLawTerm N)`
onto `G` leaves the entire `N`-coordinate step `ol1Step` identically invariant on every state `z`
where each bridge edge carries at least one inactive gate (`z gate = 0`). -/
theorem r12_multi_bridge_gated_gluing_zero_crosstalk
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau : ℝ) (u z : Fin N → ℝ)
    (bridges : Fin N → List (OneLawTerm N))
    (hinactive : ∀ i, ∀ e ∈ bridges i, ∃ gate ∈ e.factors, z gate = 0) :
    let G_glued : OneLawHypergraph N := ⟨fun i => bridges i ++ G.incoming i⟩
    ∀ i : Fin N, ol1Step g gL tau G_glued u z i = ol1Step g gL tau G u z i := by
  intro G_glued i
  unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
  dsimp only [G_glued]
  rw [List.map_append, List.sum_append, List.map_append, List.sum_append]
  have hs0 : ((bridges i).map fun e => e.sign.toReal * (e.mult : ℝ) * e.evalProd z).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    rcases List.mem_map.1 hx with ⟨e, he, rfl⟩
    rcases hinactive i e he with ⟨gate, hmem, hzero⟩
    rw [OneLawTerm.evalProd_eq_zero_of_mem e z hmem hzero]
    ring
  have hd0 : ((bridges i).map fun e => (e.mult : ℝ) * |e.evalProd z|).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    rcases List.mem_map.1 hx with ⟨e, he, rfl⟩
    rcases hinactive i e he with ⟨gate, hmem, hzero⟩
    rw [OneLawTerm.evalProd_eq_zero_of_mem e z hmem hzero, abs_zero, mul_zero]
  rw [hs0, hd0, zero_add, zero_add]

/-- **Additive Conserved Fan-Out Gluing Budget (`R12_03`, composing `R3_05`):**
Gluing two consumer modules with back-loads `B1, B2 ≥ 0` onto a producer memory latch (`ms`)
preserves `[1/2, 1)` when `B1 + B2 < ms / 4 - gL / g`, and collapses the producer for ALL `z > 0`
when `B1 + B2 > ms / 4 - gL / g` — even if each individual module satisfied `B_k < ms / 4 - gL / g`. -/
theorem r12_compositional_fanout_budget_additivity
    (g gL ms B1 B2 : ℝ) (hg : 0 < g) (hgL : 0 < gL) (hms : 0 < ms)
    (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2) :
    (B1 + B2 < ms / 4 - gL / g →
      1 / 2 < (g * ms * (1 / 2) ^ 2) / (gL + g * (ms * (1 / 2) ^ 2 + (B1 + B2)))) ∧
    (ms / 4 - gL / g < B1 + B2 →
      ∀ z : ℝ, 0 < z → (g * ms * z ^ 2) / (gL + g * (ms * z ^ 2 + (B1 + B2))) < z) :=
  r3_conserved_fanout_gluing_basin_preservation g gL ms (B1 + B2) hg hgL hms (add_nonneg hB1 hB2)

/-- **Additive Shared-Pool Spillover Composition Bound (`R12_04`, composing `R4_02`):**
Two consumer modules adding denominator loads `dD1, dD2 ≥ 0` onto a shared pool preserve Decision
`B`'s threshold `theta > 0` if and only if `g * (dD1 + dD2) ≤ denB * (numB / denB - theta) / theta`. -/
theorem r12_compositional_spillover_budget_additivity
    (numB denB g dD1 dD2 theta : ℝ) (hden : 0 < denB) (hg : 0 < g)
    (hd1 : 0 ≤ dD1) (hd2 : 0 ≤ dD2) (htheta : 0 < theta) :
    theta ≤ numB / (denB + g * (dD1 + dD2)) ↔
      g * (dD1 + dD2) ≤ denB * (numB / denB - theta) / theta :=
  r4_shared_shunt_spillover_exact_bound numB denB g (dD1 + dD2) theta hden hg
    (add_nonneg hd1 hd2) htheta

/-- **Compiled Positive-Cone `[0, 1)^N` Invariance Theorem (`R12_05`):**
Every compiled One-Law hypergraph `G` whose edges satisfy `e.sign ≠ TermSign.neg` (`s ∈ {0, +1}`)
maps every non-negative state `z ≥ 0` and non-negative input `u ≥ 0` strictly into `[0, 1)^N`. -/
theorem r12_compiled_positive_cone_nonneg_invariance
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau : ℝ) (u z : Fin N → ℝ)
    (hg : 0 ≤ g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (hu : ∀ i, 0 ≤ u i) (hz : ∀ i, 0 ≤ z i)
    (hposG : ∀ i, ∀ e ∈ G.incoming i, e.sign ≠ TermSign.neg) :
    ∀ i, 0 ≤ ol1Step g gL tau G u z i ∧ ol1Step g gL tau G u z i < 1 := by
  intro i
  have heval_nn : ∀ e : OneLawTerm N, 0 ≤ e.evalProd z := by
    intro e
    unfold OneLawTerm.evalProd
    apply List.prod_nonneg
    intro x hx
    rcases List.mem_map.1 hx with ⟨j, _, rfl⟩
    exact hz j
  have hs_nn : 0 ≤ G.signedSum z i := by
    unfold OneLawHypergraph.signedSum
    apply List.sum_nonneg
    intro x hx
    rcases List.mem_map.1 hx with ⟨e, he, rfl⟩
    have hsign_nn : 0 ≤ e.sign.toReal := by
      cases hs : e.sign
      · exact absurd hs (hposG i e he)
      · simp [TermSign.toReal]
      · simp [TermSign.toReal]
    exact mul_nonneg (mul_nonneg hsign_nn (Nat.cast_nonneg e.mult)) (heval_nn e)
  have hd_nn : 0 ≤ G.denomSum z i := by
    unfold OneLawHypergraph.denomSum
    apply List.sum_nonneg
    intro x hx
    rcases List.mem_map.1 hx with ⟨e, _, rfl⟩
    exact mul_nonneg (Nat.cast_nonneg e.mult) (abs_nonneg _)
  have hs_le_d : G.signedSum z i ≤ G.denomSum z i :=
    (le_abs_self _).trans (signedSum_abs_le_denomSum G z i)
  have hden_pos : 0 < gL + |u i| + g * G.denomSum z i := by nlinarith [abs_nonneg (u i)]
  have hnum_nn : 0 ≤ u i + g * G.signedSum z i := by nlinarith [hu i]
  have hy_nn : 0 ≤ ol1Target g gL G u z i := div_nonneg hnum_nn hden_pos.le
  have hy_lt1 : ol1Target g gL G u z i < 1 := by
    unfold ol1Target
    rw [div_lt_one hden_pos]
    have hui_abs : u i ≤ |u i| := le_abs_self (u i)
    nlinarith
  constructor
  · exact shrinkTau_nonneg_of_nonneg htau hy_nn
  · unfold ol1Step shrinkTau
    split_ifs with h1 h2
    · linarith
    · linarith
    · norm_num

/-! ## §2. Rung 14: Exact Residual-0 Inverse Graph Identification & Signed Cancellation Degeneracy

Note on pre-work collision (`rung14/COLLISION.md`): `R14_03` (positive-cone unique multiplicity
bijection `(mp, mp + m0)`) was closed by the existing owned lemma
`AtlasTheory.SelfReference.RelationalCalculusModern.two_encounter_decorrelation_recovers_bystander`,
which is credited without duplication. The 4 genuinely open Rung-14 laws are proved below. -/

/-- **Two-Probe Exact Rational `(S, D)` Recovery (`R14_01`):**
Probing any coordinate at fixed state `z` with two distinct non-negative inputs `0 ≤ u1 < u2`
yields `y1 < y2` strictly and recovers BOTH exact local sums `gL + g * D` and `g * S` in closed
form with zero residual, without knowing the hypergraph topology. -/
theorem r14_two_probe_exact_SD_recovery
    (g gL S D u1 u2 : ℝ) (hg : 0 < g) (hgL : 0 < gL) (hSD : |S| ≤ D)
    (hu1 : 0 ≤ u1) (hu12 : u1 < u2) :
    let y1 := (u1 + g * S) / (gL + u1 + g * D)
    let y2 := (u2 + g * S) / (gL + u2 + g * D)
    y1 < y2 ∧
    (u2 * (1 - y2) - u1 * (1 - y1)) / (y2 - y1) = gL + g * D ∧
    y1 * ((u2 * (1 - y2) - u1 * (1 - y1)) / (y2 - y1)) - u1 * (1 - y1) = g * S := by
  intro y1 y2
  have hD : 0 ≤ D := (abs_nonneg S).trans hSD
  have hu2 : 0 ≤ u2 := le_trans hu1 hu12.le
  have hd1 : 0 < gL + u1 + g * D := by nlinarith
  have hd2 : 0 < gL + u2 + g * D := by nlinarith
  have hlt : y1 < y2 := by
    have hm := r0_universal_input_strict_monotonicity g gL S D u1 u2 hg.le hgL hSD hu12
    rw [abs_of_nonneg hu1, abs_of_nonneg hu2] at hm
    exact hm
  have hdiff_ne : y2 - y1 ≠ 0 := (sub_pos.2 hlt).ne'
  have h1 : y1 * (gL + g * D) - u1 * (1 - y1) = g * S := by
    dsimp only [y1]
    field_simp [hd1.ne']
    ring
  have h2 : y2 * (gL + g * D) - u2 * (1 - y2) = g * S := by
    dsimp only [y2]
    field_simp [hd2.ne']
    ring
  have hrecD : (u2 * (1 - y2) - u1 * (1 - y1)) / (y2 - y1) = gL + g * D := by
    rw [div_eq_iff hdiff_ne]
    linarith
  refine ⟨hlt, hrecD, ?_⟩
  rw [hrecD]
  exact h1

/-- **Vandermonde Monomial-Order Uniqueness (`R14_02`):**
If a degree-3 zero-constant polynomial `c1 * a + c2 * a^2 + c3 * a^3` vanishes at 3 distinct
nonzero probe amplitudes `a1, a2, a3`, then `c1 = c2 = c3 = 0` — guaranteeing exact algebraic
separation of Order-1, Order-2, and Order-3 incoming edges. -/
theorem r14_vandermonde_monomial_order_uniqueness
    (c1 c2 c3 a1 a2 a3 : ℝ) (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0) (ha3 : a3 ≠ 0)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h23 : a2 ≠ a3)
    (e1 : c1 * a1 + c2 * a1 ^ 2 + c3 * a1 ^ 3 = 0)
    (e2 : c1 * a2 + c2 * a2 ^ 2 + c3 * a2 ^ 3 = 0)
    (e3 : c1 * a3 + c2 * a3 ^ 2 + c3 * a3 ^ 3 = 0) :
    c1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
  have q1 : c1 + c2 * a1 + c3 * a1 ^ 2 = 0 := by
    have hf : a1 * (c1 + c2 * a1 + c3 * a1 ^ 2) = 0 := by linarith
    exact (mul_eq_zero.1 hf).resolve_left ha1
  have q2 : c1 + c2 * a2 + c3 * a2 ^ 2 = 0 := by
    have hf : a2 * (c1 + c2 * a2 + c3 * a2 ^ 2) = 0 := by linarith
    exact (mul_eq_zero.1 hf).resolve_left ha2
  have q3 : c1 + c2 * a3 + c3 * a3 ^ 2 = 0 := by
    have hf : a3 * (c1 + c2 * a3 + c3 * a3 ^ 2) = 0 := by linarith
    exact (mul_eq_zero.1 hf).resolve_left ha3
  have d12 : c2 + c3 * (a1 + a2) = 0 := by
    have hf : (a2 - a1) * (c2 + c3 * (a1 + a2)) = 0 := by linarith
    exact (mul_eq_zero.1 hf).resolve_left (sub_ne_zero.2 h12.symm)
  have d13 : c2 + c3 * (a1 + a3) = 0 := by
    have hf : (a3 - a1) * (c2 + c3 * (a1 + a3)) = 0 := by linarith
    exact (mul_eq_zero.1 hf).resolve_left (sub_ne_zero.2 h13.symm)
  have hc3 : c3 = 0 := by
    have hf : c3 * (a3 - a2) = 0 := by linarith
    exact (mul_eq_zero.1 hf).resolve_right (sub_ne_zero.2 h23.symm)
  have hc2 : c2 = 0 := by rw [hc3, zero_mul, add_zero] at d12; exact d12
  have hc1 : c1 = 0 := by rw [hc2, hc3] at q1; linarith
  exact ⟨hc1, hc2, hc3⟩

/-- **Signed Cancellation Observational Degeneracy (`R14_04`):**
On signed One-Law hypergraphs (`s ∈ {-1, 0, +1}`), replacing a parallel opposite-sign pair
`(+1, m, facs) + (-1, m, facs)` with a single pure shunt `(0, 2*m, facs)` yields the **exact same**
`ol1Step` for ALL inputs `u : Fin N → ℝ` and ALL states `z : Fin N → ℝ` — proving exact
non-identifiability of signed cancellation pairs (in contrast to unique positive-cone identifiability). -/
theorem r14_signed_cancellation_observational_degeneracy
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau : ℝ) (tgt : Fin N) (m : ℕ) (facs : List (Fin N)) :
    let ePos : OneLawTerm N := ⟨TermSign.pos, m, facs⟩
    let eNeg : OneLawTerm N := ⟨TermSign.neg, m, facs⟩
    let eShunt : OneLawTerm N := ⟨TermSign.zero, 2 * m, facs⟩
    let G1 : OneLawHypergraph N := ⟨fun i => if i = tgt then ePos :: eNeg :: G.incoming i else G.incoming i⟩
    let G2 : OneLawHypergraph N := ⟨fun i => if i = tgt then eShunt :: G.incoming i else G.incoming i⟩
    ∀ (u z : Fin N → ℝ) (i : Fin N), ol1Step g gL tau G1 u z i = ol1Step g gL tau G2 u z i := by
  intro ePos eNeg eShunt G1 G2 u z i
  unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
  by_cases hi : i = tgt
  · subst hi
    simp only [G1, G2, ↓reduceIte, List.map_cons, List.sum_cons]
    have hp1 : ePos.evalProd z = eShunt.evalProd z := rfl
    have hp2 : eNeg.evalProd z = eShunt.evalProd z := rfl
    rw [hp1, hp2]
    have hs_eq :
        ePos.sign.toReal * (ePos.mult : ℝ) * eShunt.evalProd z +
          (eNeg.sign.toReal * (eNeg.mult : ℝ) * eShunt.evalProd z +
            ((G.incoming i).map fun e => e.sign.toReal * (e.mult : ℝ) * e.evalProd z).sum) =
        eShunt.sign.toReal * (eShunt.mult : ℝ) * eShunt.evalProd z +
          ((G.incoming i).map fun e => e.sign.toReal * (e.mult : ℝ) * e.evalProd z).sum := by
      simp only [ePos, eNeg, eShunt, TermSign.toReal, Nat.cast_mul, Nat.cast_ofNat]
      ring
    have hd_eq :
        (ePos.mult : ℝ) * |eShunt.evalProd z| +
          ((eNeg.mult : ℝ) * |eShunt.evalProd z| +
            ((G.incoming i).map fun e => (e.mult : ℝ) * |e.evalProd z|).sum) =
        (eShunt.mult : ℝ) * |eShunt.evalProd z| +
          ((G.incoming i).map fun e => (e.mult : ℝ) * |e.evalProd z|).sum := by
      simp only [ePos, eNeg, eShunt, Nat.cast_mul, Nat.cast_ofNat]
      ring
    rw [hs_eq, hd_eq]
  · simp [G1, G2, hi]

/-- **Asymmetric 2-Hot Order-3 Separation (`R14_05`):**
Probing a coordinate pair `(j, l)` at `(a, b)` and `(b, a)` with `0 < a, 0 < b, a ≠ b` uniquely
separates `(j, j, l)` from `(j, l, l)` cubic cross-terms (`c1 = c2 = 0`). -/
theorem r14_asymmetric_two_hot_order3_separation
    (c1 c2 a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (e1 : c1 * a ^ 2 * b + c2 * a * b ^ 2 = 0)
    (e2 : c1 * b ^ 2 * a + c2 * b * a ^ 2 = 0) :
    c1 = 0 ∧ c2 = 0 := by
  have hab_pos : 0 < a * b := mul_pos ha hb
  have q1 : c1 * a + c2 * b = 0 := by
    have hf : (a * b) * (c1 * a + c2 * b) = 0 := by linarith
    exact (mul_eq_zero.1 hf).resolve_left hab_pos.ne'
  have q2 : c1 * b + c2 * a = 0 := by
    have hf : (a * b) * (c1 * b + c2 * a) = 0 := by linarith
    exact (mul_eq_zero.1 hf).resolve_left hab_pos.ne'
  have hsum : c1 + c2 = 0 := by
    have hf : (a + b) * (c1 + c2) = 0 := by linarith
    exact (mul_eq_zero.1 hf).resolve_left (by linarith)
  have hdiff : c1 - c2 = 0 := by
    have hf : (a - b) * (c1 - c2) = 0 := by linarith
    exact (mul_eq_zero.1 hf).resolve_left (sub_ne_zero.2 hab)
  exact ⟨by linarith, by linarith⟩

/-! ## §3. Rung 15: Timing-Insensitive & Multi-Timescale One-Law Interfaces (`[0, 1)^N`)

Pre-work collision (`rung15_async_handshaking/COLLISION.md`): `7 / 7` statements elaborated cleanly
(`0` closed, `7` genuinely OPEN). `R15_06` directly composes `r12_compiled_positive_cone_nonneg_invariance`
from `§1` above. -/

/-- **1-Hop Race Premature Misfire Wall (`R15_01`):**
When a 1-hop Go pathway `(+1, mGo, (Cue,))` races a 2-hop brake starting from rest (`z_brake(0) = 0`),
if `g * mGo * zCue > (theta + tau) * (gL + g * mGo * zCue)` then `Act` crosses `theta` on tick 1
BEFORE the 2-hop brake can arrive, regardless of how strong the downstream brake multiplicity is. -/
theorem r15_hop_race_premature_misfire_wall
    (g gL tau mGo zCue theta : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (_htau : 0 ≤ tau) (htheta : 0 ≤ theta)
    (hm : 0 < mGo) (hz : 0 < zCue)
    (hfire : (theta + tau) * (gL + g * (mGo * zCue)) < g * (mGo * zCue)) :
    theta < shrinkTau tau ((0 + g * (mGo * zCue)) / (gL + |0| + g * (mGo * zCue + 0))) := by
  simp only [zero_add, abs_zero, add_zero]
  have hden : 0 < gL + g * (mGo * zCue) := by nlinarith [mul_pos hm hz]
  have hy : theta + tau < g * (mGo * zCue) / (gL + g * (mGo * zCue)) :=
    (lt_div_iff₀ hden).2 hfire
  unfold shrinkTau
  split_ifs <;> linarith

/-- **Multi-Timescale Leaky Brake Skew Excess (`R15_02`):**
Even on equal-hop pathways, if the brake integrates at leaky rate `rBr < 1` while the Go pathway
steps at `rGo = 1`, the tick-1 Go target strictly exceeds the synchronous steady state — quantifying
the exact rate-skew leakage floor `rBr_crit`. -/
theorem r15_leaky_brake_skew_leakage_strict_excess
    (g gL mGo dBr zCue zBr rBr : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (hm : 0 < mGo) (hd : 0 < dBr)
    (hz : 0 < zCue) (hb : 0 < zBr) (hr0 : 0 ≤ rBr) (hr1 : rBr < 1) :
    (g * (mGo * zCue)) / (gL + g * (mGo * zCue + dBr * zBr)) <
      (g * (mGo * zCue)) / (gL + g * (mGo * zCue + dBr * (rBr * zBr))) := by
  have hnum : 0 < g * (mGo * zCue) := mul_pos hg (mul_pos hm hz)
  have hdb : 0 < dBr * zBr := mul_pos hd hb
  have hden_lo : 0 < gL + g * (mGo * zCue + dBr * (rBr * zBr)) := by
    nlinarith [mul_nonneg hr0 hdb.le]
  have hden_lt : gL + g * (mGo * zCue + dBr * (rBr * zBr)) < gL + g * (mGo * zCue + dBr * zBr) := by
    have hgd : 0 < g * dBr := mul_pos hg hd
    have hmul : rBr * zBr < zBr := by nlinarith
    have hprod : g * dBr * (rBr * zBr) < g * dBr * zBr := by nlinarith
    linarith
  exact div_lt_div_of_pos_left hnum hden_lo hden_lt

/-- **Positive-Cone Muller C-Element: Zero Premature Fire Under Arbitrary Skew (`R15_03`):**
From rest (`C = 0`), a positive-cone Muller C-element driven by Order-2 conjunction `(+1, 6, (A, B))`
remains at exact `0` whenever `A = 0 ∨ B = 0`, regardless of how long the earlier input waits for
the slower input to arrive. -/
theorem r15_positive_cone_muller_c_zero_premature_fire
    (g gL tau a b : ℝ) (_hg : 0 < g) (_hgL : 0 < gL) (htau : 0 ≤ tau)
    (hzero : a = 0 ∨ b = 0) :
    shrinkTau tau ((0 + g * (8 * (0 * 0) + 6 * (a * b))) /
      (gL + |0| + g * (8 * |0 * 0| + 6 * |a * b|))) = 0 := by
  have hab : a * b = 0 := by rcases hzero with rfl | rfl <;> ring
  rw [hab]
  simp only [mul_zero, add_zero, abs_zero, zero_div]
  unfold shrinkTau
  split_ifs <;> linarith

/-- **Positive-Cone Muller C-Element: Hysteresis Hold on Single Drop & Reset on Both Zero (`R15_04`):**
With a quadratic clear shunt `(0, dClr, (CLR, CLR))` on the `m = 8` C-element latch:
1. Whenever `dClr * zClrReset^2 > 8/4 - gL/g` (both inputs `0`, so `CLR` rises unshunted), every
   state `z ∈ (0, 1)` strictly contracts (`F(z) < z`), resetting `C` cleanly to `0`.
2. Whenever `dClr * zClrHold^2 < 8/4 - gL/g` (at least one input still high, shunting `CLR`),
   `F(1/2) > 1/2`, preserving the latched basin `[1/2, 1)` indefinitely while waiting for the second
   input to clear. -/
theorem r15_positive_cone_muller_c_hold_on_single_drop_and_reset_on_both_zero
    (g gL dClr zClrHold zClrReset : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (hd : 0 ≤ dClr)
    (hHold : dClr * zClrHold ^ 2 < 8 / 4 - gL / g)
    (hReset : 8 / 4 - gL / g < dClr * zClrReset ^ 2) :
    (∀ z : ℝ, 0 < z → z < 1 →
      g * (8 * z ^ 2) / (gL + g * (8 * z ^ 2 + dClr * zClrReset ^ 2)) < z) ∧
    (g * (8 * (1 / 2 : ℝ) ^ 2) / (gL + g * (8 * (1 / 2 : ℝ) ^ 2 + dClr * zClrHold ^ 2)) > 1 / 2) := by
  have hg_ne : g ≠ 0 := hg.ne'
  have hReset' : 2 * g < gL + g * (dClr * zClrReset ^ 2) := by
    have hm := mul_lt_mul_of_pos_left hReset hg
    have hsimp : g * (8 / 4 - gL / g) = 2 * g - gL := by field_simp [hg_ne]; ring
    linarith
  have hHold' : gL + g * (dClr * zClrHold ^ 2) < 2 * g := by
    have hm := mul_lt_mul_of_pos_left hHold hg
    have hsimp : g * (8 / 4 - gL / g) = 2 * g - gL := by field_simp [hg_ne]; ring
    linarith
  constructor
  · intro z hz0 hz1
    have hden : 0 < gL + g * (8 * z ^ 2 + dClr * zClrReset ^ 2) := by positivity
    rw [div_lt_iff₀ hden]
    have hsq : 0 ≤ (2 * z - 1) ^ 2 := sq_nonneg _
    have hquad : 8 * z * (1 - z) ≤ 2 := by nlinarith
    have hmul : g * (8 * z * (1 - z)) ≤ 2 * g := by nlinarith
    have hlt : g * (8 * z * (1 - z)) < gL + g * (dClr * zClrReset ^ 2) := lt_of_le_of_lt hmul hReset'
    nlinarith
  · have hden : 0 < gL + g * (8 * (1 / 2 : ℝ) ^ 2 + dClr * zClrHold ^ 2) := by positivity
    rw [gt_iff_lt, lt_div_iff₀ hden]
    nlinarith

/-- **Dual-Rail Completion-Gated Zero Leak Under Arbitrary Delay (`R15_05`):**
When overt action `Act` is gated by `(+1, mProp, (Prop, Safe))` against a dual-rail `(Safe, Veto)`
assessment output, while assessment is in flight (`Safe = 0, Veto = 0`) OR resolved to veto
(`Safe = 0, Veto > 0`), `Act` evaluates to exact `0` regardless of `Prop` amplitude or delay. -/
theorem r15_dual_rail_completion_zero_leak_under_arbitrary_delay
    (g gL tau mProp zProp zSafe zVeto dVeto : ℝ)
    (_hg : 0 < g) (_hgL : 0 < gL) (htau : 0 ≤ tau)
    (_hm : 0 ≤ mProp) (_hd : 0 ≤ dVeto) (_hp : 0 ≤ zProp) (_hv : 0 ≤ zVeto)
    (hNotSafe : zSafe = 0) :
    shrinkTau tau ((0 + g * (mProp * (zProp * zSafe))) /
      (gL + |0| + g * (mProp * |zProp * zSafe| + dVeto * |zVeto|))) = 0 := by
  subst hNotSafe
  simp only [mul_zero, zero_add, abs_zero, zero_div]
  unfold shrinkTau
  split_ifs <;> linarith

/-- **Arbitrary Asynchronous Subset & Heterogeneous-Rate Positive-Cone Invariance (`R15_06`):**
For ANY pure positive-cone hypergraph (`s ∈ {0, +1}`), ANY subset of coordinates `S : Fin N → Prop`
firing on a given update, and ANY per-coordinate leaky rate vector `r i ∈ (0, 1]`, the asynchronous
heterogeneous-rate update strictly preserves `[0, 1)^N` without any global clock. -/
theorem r15_arbitrary_async_subset_leaky_step_preserves_positive_cone
    (N : ℕ) (G : OneLawHypergraph N) (g gL tau : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (hposG : ∀ i : Fin N, ∀ t ∈ G.incoming i, t.sign ≠ TermSign.neg)
    (S : Fin N → Prop) [DecidablePred S] (r : Fin N → ℝ)
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i ≤ 1)
    (u z : Fin N → ℝ) (hu : ∀ i, 0 ≤ u i) (hz0 : ∀ i, 0 ≤ z i) (hz1 : ∀ i, z i < 1) :
    ∀ i : Fin N,
      0 ≤ (if S i then (1 - r i) * z i + r i * ol1Step g gL tau G u z i else z i) ∧
      (if S i then (1 - r i) * z i + r i * ol1Step g gL tau G u z i else z i) < 1 := by
  intro i
  by_cases hS : S i
  · simp only [hS, ↓reduceIte]
    have hstep := r12_compiled_positive_cone_nonneg_invariance G g gL tau u z hg.le hgL htau hu hz0 hposG i
    have hri0 : 0 < r i := hr0 i
    have hri1 : 0 ≤ 1 - r i := sub_nonneg.2 (hr1 i)
    constructor
    · nlinarith [hz0 i, hstep.1]
    · nlinarith [hz1 i, hstep.2]
  · simp only [hS, ↓reduceIte]
    exact ⟨hz0 i, hz1 i⟩

/-- **Arbitrary Asynchronous Subset & Heterogeneous-Rate Fixed-Point Invariance (`R15_07`):**
Every synchronous fixed point `z*` of `ol1Step` is identically a fixed point of EVERY arbitrary
asynchronous coordinate-subset schedule `S` and EVERY heterogeneous rate vector `r : Fin N → ℝ`. -/
theorem r15_arbitrary_async_subset_leaky_fixed_point_invariance
    (N : ℕ) (G : OneLawHypergraph N) (g gL tau : ℝ)
    (S : Fin N → Prop) [DecidablePred S] (r : Fin N → ℝ)
    (u z : Fin N → ℝ) (hfix : ∀ i : Fin N, ol1Step g gL tau G u z i = z i) :
    ∀ i : Fin N,
      (if S i then (1 - r i) * z i + r i * ol1Step g gL tau G u z i else z i) = z i := by
  intro i
  by_cases hS : S i
  · simp only [hS, ↓reduceIte, hfix i]
    ring
  · simp only [hS, ↓reduceIte]

/-! ## §4. Rung 16 (`Hidden-Layer External Black-Box Identifiability` — Pole-Residue, Möbius Closure & Recurrent Gauge-Breaking) -/

private lemma r16_div_self_inj {a S S' : ℝ} (ha : 0 < a) (hS : 0 < S) (hS' : 0 < S')
    (h : S / (a + S) = S' / (a + S')) : S = S' := by
  have hd1 : a + S ≠ 0 := by linarith
  have hd2 : a + S' ≠ 0 := by linarith
  rw [div_eq_div_iff hd1 hd2] at h
  nlinarith

private lemma r16_quad_zero_of_three_pts {p q r t1 t2 t3 : ℝ}
    (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h23 : t2 ≠ t3)
    (e1 : p * t1 ^ 2 + q * t1 + r = 0)
    (e2 : p * t2 ^ 2 + q * t2 + r = 0)
    (e3 : p * t3 ^ 2 + q * t3 + r = 0) :
    p = 0 ∧ q = 0 ∧ r = 0 := by
  have h12' : p * (t1 + t2) + q = 0 := by
    have hmul : (t1 - t2) * (p * (t1 + t2) + q) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr h12)
  have h13' : p * (t1 + t3) + q = 0 := by
    have hmul : (t1 - t3) * (p * (t1 + t3) + q) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr h13)
  have hp : p = 0 := by
    have hmul : (t2 - t3) * p = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr h23)
  have hq : q = 0 := by rw [hp] at h12'; linarith
  have hr : r = 0 := by rw [hp, hq] at e1; linarith
  exact ⟨hp, hq, hr⟩

private lemma r16_deg3_zero_of_four_pts {c3 c2 c1 c0 : ℝ}
    (h1 : c3 * 1 ^ 3 + c2 * 1 ^ 2 + c1 * 1 + c0 = 0)
    (h2 : c3 * 2 ^ 3 + c2 * 2 ^ 2 + c1 * 2 + c0 = 0)
    (h3 : c3 * 3 ^ 3 + c2 * 3 ^ 2 + c1 * 3 + c0 = 0)
    (h4 : c3 * 4 ^ 3 + c2 * 4 ^ 2 + c1 * 4 + c0 = 0) :
    c3 = 0 ∧ c2 = 0 ∧ c1 = 0 ∧ c0 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- **Depth-2 Pure-Excitatory External Black-Box Identifiability (`R16_01`):**
Unlike signed linear/ReLU MLPs (which suffer continuous `(λ w1, w2 / λ)` scale ambiguity), a 2-hop
pure-excitatory divisive chain `0 → 1 → 2` breaks scale invariance via hidden-node saturation:
agreement of external I/O on just TWO distinct positive external pulses `x1 ≠ x2` uniquely recovers
BOTH hidden weights `(m1, m2)` with zero access to the hidden node. -/
theorem r16_depth2_excitatory_chain_blackbox_identifiability
    (a m1 m2 m1' m2' x1 x2 : ℝ)
    (ha : 0 < a) (hm1 : 0 < m1) (hm2 : 0 < m2) (hm1' : 0 < m1') (hm2' : 0 < m2')
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hneq : x1 ≠ x2)
    (hy1 : let h := (m1 * x1) / (a + m1 * x1); let h' := (m1' * x1) / (a + m1' * x1);
      (m2 * h) / (a + m2 * h) = (m2' * h') / (a + m2' * h'))
    (hy2 : let h := (m1 * x2) / (a + m1 * x2); let h' := (m1' * x2) / (a + m1' * x2);
      (m2 * h) / (a + m2 * h) = (m2' * h') / (a + m2' * h')) :
    m1 = m1' ∧ m2 = m2' := by
  dsimp only at hy1 hy2
  have h1 := r16_div_self_inj ha (by positivity) (by positivity) hy1
  have h2 := r16_div_self_inj ha (by positivity) (by positivity) hy2
  have hinv : ∀ {x : ℝ}, 0 < x →
      m2 * (m1 * x / (a + m1 * x)) = m2' * (m1' * x / (a + m1' * x)) →
      (a / (m1 * m2) - a / (m1' * m2')) * (1 / x) + (1 / m2 - 1 / m2') = 0 := by
    intro x hx heq
    have hd1 : a + m1 * x ≠ 0 := by positivity
    have hd2 : a + m1' * x ≠ 0 := by positivity
    have hm1ne : m1 ≠ 0 := ne_of_gt hm1
    have hm2ne : m2 ≠ 0 := ne_of_gt hm2
    have hm1'ne : m1' ≠ 0 := ne_of_gt hm1'
    have hm2'ne : m2' ≠ 0 := ne_of_gt hm2'
    have hxne : x ≠ 0 := ne_of_gt hx
    field_simp [hd1, hd2, hm1ne, hm2ne, hm1'ne, hm2'ne, hxne] at heq ⊢
    nlinarith
  have e1 := hinv hx1 h1
  have e2 := hinv hx2 h2
  have htx : (1 / x1 - 1 / x2) ≠ 0 := by
    intro h0
    have : 1 / x1 = 1 / x2 := sub_eq_zero.mp h0
    have : x1 = x2 := by
      have hx1ne : x1 ≠ 0 := ne_of_gt hx1
      have hx2ne : x2 ≠ 0 := ne_of_gt hx2
      field_simp [hx1ne, hx2ne] at this
      exact this.symm
    exact hneq this
  have hslope : a / (m1 * m2) - a / (m1' * m2') = 0 := by
    have hmul : (a / (m1 * m2) - a / (m1' * m2')) * (1 / x1 - 1 / x2) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_right htx
  have hint : 1 / m2 - 1 / m2' = 0 := by rw [hslope, zero_mul, zero_add] at e1; exact e1
  have hm2eq : m2 = m2' := by
    have : 1 / m2 = 1 / m2' := sub_eq_zero.mp hint
    have hm2ne : m2 ≠ 0 := ne_of_gt hm2
    have hm2'ne : m2' ≠ 0 := ne_of_gt hm2'
    field_simp [hm2ne, hm2'ne] at this
    exact this.symm
  have hm1eq : m1 = m1' := by
    have : a / (m1 * m2) = a / (m1' * m2') := sub_eq_zero.mp hslope
    rw [hm2eq] at this
    have hm1ne : m1 ≠ 0 := ne_of_gt hm1
    have hm1'ne : m1' ≠ 0 := ne_of_gt hm1'
    have hm2'ne : m2' ≠ 0 := ne_of_gt hm2'
    have hane : a ≠ 0 := ne_of_gt ha
    field_simp [hm1ne, hm1'ne, hm2'ne] at this
    nlinarith
  exact ⟨hm1eq, hm2eq⟩

/-- **Wide 2-Hidden-Node Parallel MLP Pole-Residue Uniqueness (`R16_02`):**
On a parallel 2-hidden-unit pure-excitatory positive-cone MLP `0 → {1, 2} → out` with distinct
hidden input weights (`0 < m11 < m12`, `0 < m11' < m12'`), agreement of the external input-output
function `x ↦ y(x)` for all `x > 0` uniquely determines ALL FOUR hidden parameters up to hidden-node
permutation via rational pole-residue uniqueness — with ZERO access to internal hidden nodes. -/
theorem r16_wide_two_hidden_mlp_pole_residue_uniqueness
    (a m11 m12 m21 m22 m11' m12' m21' m22' : ℝ)
    (ha : 0 < a) (hm11 : 0 < m11) (hm12 : m11 < m12) (hm21 : 0 < m21) (hm22 : 0 < m22)
    (hm11' : 0 < m11') (hm12' : m11' < m12') (hm21' : 0 < m21') (hm22' : 0 < m22')
    (hio : ∀ x : ℝ, 0 < x →
      (m21 * ((m11 * x) / (a + m11 * x)) + m22 * ((m12 * x) / (a + m12 * x))) /
        (a + (m21 * ((m11 * x) / (a + m11 * x)) + m22 * ((m12 * x) / (a + m12 * x)))) =
      (m21' * ((m11' * x) / (a + m11' * x)) + m22' * ((m12' * x) / (a + m12' * x))) /
        (a + (m21' * ((m11' * x) / (a + m11' * x)) + m22' * ((m12' * x) / (a + m12' * x))))) :
    m11 = m11' ∧ m12 = m12' ∧ m21 = m21' ∧ m22 = m22' := by
  have hm12pos : 0 < m12 := lt_trans hm11 hm12
  have hm12'pos : 0 < m12' := lt_trans hm11' hm12'
  -- Clear denominators & factor out x > 0 into a degree-3 real polynomial F(x) vanishing for all x > 0
  let F : ℝ → ℝ := fun x =>
    (m21 * m11 * (a + m12 * x) + m22 * m12 * (a + m11 * x)) * (a + m11' * x) * (a + m12' * x) -
    (m21' * m11' * (a + m12' * x) + m22' * m12' * (a + m11' * x)) * (a + m11 * x) * (a + m12 * x)
  have hFpos : ∀ x : ℝ, 0 < x → F x = 0 := by
    intro x hx
    have hS : m21 * ((m11 * x) / (a + m11 * x)) + m22 * ((m12 * x) / (a + m12 * x)) =
        m21' * ((m11' * x) / (a + m11' * x)) + m22' * ((m12' * x) / (a + m12' * x)) :=
      r16_div_self_inj ha (by positivity) (by positivity) (hio x hx)
    have d1 : a + m11 * x ≠ 0 := by positivity
    have d2 : a + m12 * x ≠ 0 := by positivity
    have d3 : a + m11' * x ≠ 0 := by positivity
    have d4 : a + m12' * x ≠ 0 := by positivity
    dsimp only [F]
    field_simp [d1, d2, d3, d4] at hS
    linear_combination hS
  let c3 : ℝ := (m21 + m22) * m11 * m12 * m11' * m12' - (m21' + m22') * m11' * m12' * m11 * m12
  let c2 : ℝ :=
    ((m21 * m11 * a + m22 * m12 * a) * (m11' * m12') +
     (m21 + m22) * m11 * m12 * (a * (m11' + m12'))) -
    ((m21' * m11' * a + m22' * m12' * a) * (m11 * m12) +
     (m21' + m22') * m11' * m12' * (a * (m11 + m12)))
  let c1 : ℝ :=
    ((m21 * m11 * a + m22 * m12 * a) * (a * (m11' + m12')) +
     (m21 + m22) * m11 * m12 * a ^ 2) -
    ((m21' * m11' * a + m22' * m12' * a) * (a * (m11 + m12)) +
     (m21' + m22') * m11' * m12' * a ^ 2)
  let c0 : ℝ := (m21 * m11 * a + m22 * m12 * a) * a ^ 2 - (m21' * m11' * a + m22' * m12' * a) * a ^ 2
  have hFexpand : ∀ x : ℝ, F x = c3 * x ^ 3 + c2 * x ^ 2 + c1 * x + c0 := by
    intro x; dsimp only [F, c3, c2, c1, c0]; ring
  have hcoeff := r16_deg3_zero_of_four_pts
    (by rw [← hFexpand 1]; exact hFpos 1 (by norm_num))
    (by rw [← hFexpand 2]; exact hFpos 2 (by norm_num))
    (by rw [← hFexpand 3]; exact hFpos 3 (by norm_num))
    (by rw [← hFexpand 4]; exact hFpos 4 (by norm_num))
  have hFall : ∀ x : ℝ, F x = 0 := by
    intro x
    rw [hFexpand x, hcoeff.1, hcoeff.2.1, hcoeff.2.2.1, hcoeff.2.2.2]
    ring
  have hpole1 : m11' = m11 ∨ m12' = m11 := by
    have h0 := hFall (-a / m11)
    dsimp only [F] at h0
    have hfac : a + m11 * (-a / m11) = 0 := by field_simp [ne_of_gt hm11]; ring
    rw [hfac] at h0
    simp only [mul_zero, zero_mul, add_zero, sub_zero] at h0
    have hnz1 : m21 * m11 ≠ 0 := ne_of_gt (mul_pos hm21 hm11)
    have hnz2 : a + m12 * (-a / m11) ≠ 0 := by
      intro h; field_simp [ne_of_gt hm11] at h; nlinarith
    rcases mul_eq_zero.mp h0 with hL | h4
    · rcases mul_eq_zero.mp hL with hLL | h3
      · exfalso; exact mul_ne_zero hnz1 hnz2 hLL
      · left; field_simp [ne_of_gt hm11] at h3; nlinarith
    · right; field_simp [ne_of_gt hm11] at h4; nlinarith
  have hpole2 : m11' = m12 ∨ m12' = m12 := by
    have h0 := hFall (-a / m12)
    dsimp only [F] at h0
    have hfac : a + m12 * (-a / m12) = 0 := by field_simp [ne_of_gt hm12pos]; ring
    rw [hfac] at h0
    simp only [mul_zero, zero_add, sub_zero] at h0
    have hnz1 : m22 * m12 ≠ 0 := ne_of_gt (mul_pos hm22 hm12pos)
    have hnz2 : a + m11 * (-a / m12) ≠ 0 := by
      intro h; field_simp [ne_of_gt hm12pos] at h; nlinarith
    rcases mul_eq_zero.mp h0 with hL | h4
    · rcases mul_eq_zero.mp hL with hLL | h3
      · exfalso; exact mul_ne_zero hnz1 hnz2 hLL
      · left; field_simp [ne_of_gt hm12pos] at h3; nlinarith
    · right; field_simp [ne_of_gt hm12pos] at h4; nlinarith
  have hm11eq : m11 = m11' := by
    rcases hpole1 with h1 | h1 <;> rcases hpole2 with h2 | h2 <;> linarith
  have hm12eq : m12 = m12' := by
    rcases hpole1 with h1 | h1 <;> rcases hpole2 with h2 | h2 <;> linarith
  have hc3 : c3 = 0 := hcoeff.1
  have hc0 : c0 = 0 := hcoeff.2.2.2
  dsimp only [c3] at hc3
  dsimp only [c0] at hc0
  rw [← hm11eq, ← hm12eq] at hc3 hc0
  have hsum : m21 + m22 = m21' + m22' := by
    have hpos : m11 * m12 * m11 * m12 ≠ 0 := by positivity
    have hmul : (m21 + m22 - (m21' + m22')) * (m11 * m12 * m11 * m12) = 0 := by linear_combination hc3
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hpos)
  have hwsum : m21 * m11 + m22 * m12 = m21' * m11 + m22' * m12 := by
    have ha3 : a ^ 3 ≠ 0 := by positivity
    have hmul : (m21 * m11 + m22 * m12 - (m21' * m11 + m22' * m12)) * a ^ 3 = 0 := by linear_combination hc0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right ha3)
  have hm22eq : m22 = m22' := by
    have hmul : (m12 - m11) * (m22 - m22') = 0 := by linear_combination hwsum - m11 * hsum
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (ne_of_gt hm12)))
  have hm21eq : m21 = m21' := by linarith
  exact ⟨hm11eq, hm12eq, hm21eq, hm22eq⟩

/-- **Hidden-Shunt Scaling Gauge Impossibility Wall (`R16_03`):**
On a positive-cone feedforward chain with homogeneous readout order `k2`, adding a hidden denominator
shunt `(0, d1, (0,))` opens an exact scaling gauge: `(m1, d1) → (m2, k2)` is observationally
IDENTICAL to pure-excitatory `(m1 + d1, 0) → (m2 * (m1 / (m1 + d1))^k2, k2)` for EVERY `x ≥ 0`
and EVERY `(g, gL)`. Concrete integer witness at `k2 = 1`: `(1, 1) → 2 ≡ (2, 0) → 1`. -/
theorem r16_hidden_shunt_scaling_gauge_degeneracy
    (a m1 d1 m2 : ℝ) (k2 : ℕ)
    (_ha : 0 < a) (hm1 : 0 < m1) (hd1 : 0 ≤ d1) (_hm2 : 0 < m2) :
    ∀ x : ℝ, 0 ≤ x →
      let M := m1 + d1
      let hA := (m1 * x) / (a + M * x)
      let hB := (M * x) / (a + M * x)
      let m2B := m2 * (m1 / M) ^ k2
      (m2 * hA ^ k2) / (a + m2 * hA ^ k2) = (m2B * hB ^ k2) / (a + m2B * hB ^ k2) := by
  intro x _hx
  dsimp only
  have hM : m1 + d1 ≠ 0 := by linarith
  have hEq : m2 * ((m1 * x) / (a + (m1 + d1) * x)) ^ k2 =
      m2 * (m1 / (m1 + d1)) ^ k2 * (((m1 + d1) * x) / (a + (m1 + d1) * x)) ^ k2 := by
    rw [mul_assoc, ← mul_pow]
    congr 2
    field_simp [hM]
  rw [hEq]

/-- **Depth-3 Linear Möbius Closure Wall (`R16_04`):**
Composing 3 linear (`k = 1`) divisive layers stays inside the 2-parameter Möbius subgroup: for any
positive triple `(m1, m2, m3)` and any `m3' > m3`, there exist positive `(m1', m2')` whose 3-hop
external I/O map `y(x)` is IDENTICAL to `(m1, m2, m3)` for EVERY `x > 0`. -/
theorem r16_depth3_linear_mobius_closure_degeneracy
    (a m1 m2 m3 m3' : ℝ)
    (ha : 0 < a) (hm1 : 0 < m1) (hm2 : 0 < m2) (hm3 : 0 < m3) (hm3' : m3 < m3') :
    ∃ m1' m2' : ℝ, 0 < m1' ∧ 0 < m2' ∧
      ∀ x : ℝ, 0 < x →
        let h1 := (m1 * x) / (a + m1 * x)
        let h2 := (m2 * h1) / (a + m2 * h1)
        let h1' := (m1' * x) / (a + m1' * x)
        let h2' := (m2' * h1') / (a + m2' * h1')
        (m3 * h2) / (a + m3 * h2) = (m3' * h2') / (a + m3' * h2') := by
  have hm3'pos : 0 < m3' := lt_trans hm3 hm3'
  have hgap : 0 < a / m3 + a ^ 2 / (m2 * m3) - a / m3' := by
    have hlt : a / m3' < a / m3 := div_lt_div_of_pos_left ha hm3 hm3'
    have hpos : 0 < a ^ 2 / (m2 * m3) := by positivity
    linarith
  let D : ℝ := m3' * (a / m3 + a ^ 2 / (m2 * m3) - a / m3')
  have hD : 0 < D := mul_pos hm3'pos hgap
  let m2' : ℝ := a ^ 2 / D
  have hm2' : 0 < m2' := by positivity
  let m1' : ℝ := (m1 * m2 * m3) / (m2' * m3')
  have hm1' : 0 < m1' := by positivity
  refine ⟨m1', m2', hm1', hm2', ?_⟩
  intro x hx
  dsimp only
  have hprod : m1' * m2' * m3' = m1 * m2 * m3 := by
    dsimp only [m1']; field_simp [ne_of_gt hm2', ne_of_gt hm3']
  have hsum : a / m3' + a ^ 2 / (m2' * m3') = a / m3 + a ^ 2 / (m2 * m3) := by
    dsimp only [m2', D]
    field_simp [ne_of_gt ha, ne_of_gt hm2, ne_of_gt hm3, ne_of_gt hm3', ne_of_gt hgap]
    ring
  have h1pos : 0 < (m1 * x) / (a + m1 * x) := by positivity
  have h2pos : 0 < (m2 * ((m1 * x) / (a + m1 * x))) / (a + m2 * ((m1 * x) / (a + m1 * x))) := by positivity
  have h1'pos : 0 < (m1' * x) / (a + m1' * x) := by positivity
  have h2'pos : 0 < (m2' * ((m1' * x) / (a + m1' * x))) / (a + m2' * ((m1' * x) / (a + m1' * x))) := by positivity
  have d1 : a + m1 * x ≠ 0 := by positivity
  have d2 : a + m2 * ((m1 * x) / (a + m1 * x)) ≠ 0 := by positivity
  have d3 : a + m3 * ((m2 * ((m1 * x) / (a + m1 * x))) / (a + m2 * ((m1 * x) / (a + m1 * x)))) ≠ 0 := by positivity
  have d1' : a + m1' * x ≠ 0 := by positivity
  have d2' : a + m2' * ((m1' * x) / (a + m1' * x)) ≠ 0 := by positivity
  have d3' : a + m3' * ((m2' * ((m1' * x) / (a + m1' * x))) / (a + m2' * ((m1' * x) / (a + m1' * x)))) ≠ 0 := by positivity
  -- Show 1/y = 1/y' using hprod and hsum
  have hyinv : a ^ 3 / (m1 * m2 * m3 * x) + (1 + a / m3 + a ^ 2 / (m2 * m3)) =
      a ^ 3 / (m1' * m2' * m3' * x) + (1 + a / m3' + a ^ 2 / (m2' * m3')) := by
    rw [hprod]; linarith
  have hL : (a + m3 * ((m2 * ((m1 * x) / (a + m1 * x))) / (a + m2 * ((m1 * x) / (a + m1 * x))))) /
      (m3 * ((m2 * ((m1 * x) / (a + m1 * x))) / (a + m2 * ((m1 * x) / (a + m1 * x))))) =
      a ^ 3 / (m1 * m2 * m3 * x) + (1 + a / m3 + a ^ 2 / (m2 * m3)) := by
    field_simp [d1, d2, ne_of_gt ha, ne_of_gt hm1, ne_of_gt hm2, ne_of_gt hm3, ne_of_gt hx]; ring
  have hR : (a + m3' * ((m2' * ((m1' * x) / (a + m1' * x))) / (a + m2' * ((m1' * x) / (a + m1' * x))))) /
      (m3' * ((m2' * ((m1' * x) / (a + m1' * x))) / (a + m2' * ((m1' * x) / (a + m1' * x))))) =
      a ^ 3 / (m1' * m2' * m3' * x) + (1 + a / m3' + a ^ 2 / (m2' * m3')) := by
    field_simp [d1', d2', ne_of_gt ha, ne_of_gt hm1', ne_of_gt hm2', ne_of_gt hm3'pos, ne_of_gt hx]; ring
  have hrecip : (a + m3 * ((m2 * ((m1 * x) / (a + m1 * x))) / (a + m2 * ((m1 * x) / (a + m1 * x))))) /
      (m3 * ((m2 * ((m1 * x) / (a + m1 * x))) / (a + m2 * ((m1 * x) / (a + m1 * x))))) =
      (a + m3' * ((m2' * ((m1' * x) / (a + m1' * x))) / (a + m2' * ((m1' * x) / (a + m1' * x))))) /
      (m3' * ((m2' * ((m1' * x) / (a + m1' * x))) / (a + m2' * ((m1' * x) / (a + m1' * x))))) := by
    rw [hL, hR, hyinv]
  have := congrArg Inv.inv hrecip
  simpa [inv_div] using this

/-- **Quadratic (`k = 2`) Breaks Depth-3 Möbius Closure (`R16_05`):**
Upgrading the middle layer of a 3-hop chain to quadratic (`k_2 = 2`) breaks the Möbius closure of
`R16_04`: `1 / y(x)` becomes a degree-2 Laurent polynomial in `1 / x` with 3 independent rational
invariants `(A2, A1, A0)`, uniquely recovering ALL THREE hidden weights `(m1, m2, m3)` from just
THREE distinct external pulses `x1, x2, x3 > 0` with ZERO access to either hidden layer. -/
theorem r16_depth3_quadratic_breaks_mobius_closure_identifiability
    (a m1 m2 m3 m1' m2' m3' x1 x2 x3 : ℝ)
    (ha : 0 < a) (hm1 : 0 < m1) (hm2 : 0 < m2) (hm3 : 0 < m3)
    (hm1' : 0 < m1') (hm2' : 0 < m2') (hm3' : 0 < m3')
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3)
    (hy : ∀ x ∈ ({x1, x2, x3} : Set ℝ),
      let h1 := (m1 * x) / (a + m1 * x)
      let h2 := (m2 * h1 ^ 2) / (a + m2 * h1 ^ 2)
      let h1' := (m1' * x) / (a + m1' * x)
      let h2' := (m2' * h1' ^ 2) / (a + m2' * h1' ^ 2)
      (m3 * h2) / (a + m3 * h2) = (m3' * h2') / (a + m3' * h2')) :
    m1 = m1' ∧ m2 = m2' ∧ m3 = m3' := by
  let A2 := a ^ 4 / (m1 ^ 2 * m2 * m3)
  let A1 := 2 * a ^ 3 / (m1 * m2 * m3)
  let A0 := a ^ 2 / (m2 * m3) + a / m3
  let A2' := a ^ 4 / (m1' ^ 2 * m2' * m3')
  let A1' := 2 * a ^ 3 / (m1' * m2' * m3')
  let A0' := a ^ 2 / (m2' * m3') + a / m3'
  have hpoly : ∀ {x : ℝ}, 0 < x → x ∈ ({x1, x2, x3} : Set ℝ) →
      (A2 - A2') * (1 / x) ^ 2 + (A1 - A1') * (1 / x) + (A0 - A0') = 0 := by
    intro x hx hmem
    have hyx := hy x hmem
    dsimp only at hyx
    have h1pos : 0 < (m1 * x) / (a + m1 * x) := by positivity
    have h1'pos : 0 < (m1' * x) / (a + m1' * x) := by positivity
    have hS : m3 * ((m2 * ((m1 * x) / (a + m1 * x)) ^ 2) / (a + m2 * ((m1 * x) / (a + m1 * x)) ^ 2)) =
        m3' * ((m2' * ((m1' * x) / (a + m1' * x)) ^ 2) / (a + m2' * ((m1' * x) / (a + m1' * x)) ^ 2)) :=
      r16_div_self_inj ha (by positivity) (by positivity) hyx
    have hinv := congrArg (fun v => a / v) hS
    have d1 : a + m1 * x ≠ 0 := by positivity
    have d2 : a + m2 * ((m1 * x) / (a + m1 * x)) ^ 2 ≠ 0 := by positivity
    have d1' : a + m1' * x ≠ 0 := by positivity
    have d2' : a + m2' * ((m1' * x) / (a + m1' * x)) ^ 2 ≠ 0 := by positivity
    have hL : a / (m3 * ((m2 * ((m1 * x) / (a + m1 * x)) ^ 2) / (a + m2 * ((m1 * x) / (a + m1 * x)) ^ 2))) =
        A2 * (1 / x) ^ 2 + A1 * (1 / x) + A0 := by
      dsimp only [A2, A1, A0]
      field_simp [d1, d2, ne_of_gt ha, ne_of_gt hm1, ne_of_gt hm2, ne_of_gt hm3, ne_of_gt hx]; ring
    have hR : a / (m3' * ((m2' * ((m1' * x) / (a + m1' * x)) ^ 2) / (a + m2' * ((m1' * x) / (a + m1' * x)) ^ 2))) =
        A2' * (1 / x) ^ 2 + A1' * (1 / x) + A0' := by
      dsimp only [A2', A1', A0']
      field_simp [d1', d2', ne_of_gt ha, ne_of_gt hm1', ne_of_gt hm2', ne_of_gt hm3', ne_of_gt hx]; ring
    rw [hL, hR] at hinv
    linarith
  have hne_inv : ∀ {u v : ℝ}, 0 < u → 0 < v → u ≠ v → 1 / u ≠ 1 / v := by
    intro u v hu hv hne h0
    field_simp [ne_of_gt hu, ne_of_gt hv] at h0
    exact hne h0.symm
  have hq := r16_quad_zero_of_three_pts
    (hne_inv hx1 hx2 h12) (hne_inv hx1 hx3 h13) (hne_inv hx2 hx3 h23)
    (hpoly hx1 (by simp)) (hpoly hx2 (by simp)) (hpoly hx3 (by simp))
  have hA2 : A2 = A2' := sub_eq_zero.mp hq.1
  have hA1 : A1 = A1' := sub_eq_zero.mp hq.2.1
  have hA0 : A0 = A0' := sub_eq_zero.mp hq.2.2
  have hm1eq : m1 = m1' := by
    have hrat : A1 / A2 = A1' / A2' := by rw [hA1, hA2]
    dsimp only [A1, A2, A1', A2'] at hrat
    field_simp [ne_of_gt ha, ne_of_gt hm1, ne_of_gt hm2, ne_of_gt hm3,
                ne_of_gt hm1', ne_of_gt hm2', ne_of_gt hm3'] at hrat
    nlinarith
  have hprod23 : m2 * m3 = m2' * m3' := by
    dsimp only [A1, A1'] at hA1
    rw [← hm1eq] at hA1
    field_simp [ne_of_gt ha, ne_of_gt hm1, ne_of_gt hm2, ne_of_gt hm3,
                ne_of_gt hm2', ne_of_gt hm3'] at hA1
    nlinarith
  have hm3eq : m3 = m3' := by
    dsimp only [A0, A0'] at hA0
    rw [hprod23] at hA0
    have : a / m3 = a / m3' := by linarith
    field_simp [ne_of_gt ha, ne_of_gt hm3, ne_of_gt hm3'] at this
    nlinarith
  have hm2eq : m2 = m2' := by rw [hm3eq] at hprod23; nlinarith
  exact ⟨hm1eq, hm2eq, hm3eq⟩

/-- **Hidden Recurrent Self-Loop Shatters the Hidden-Shunt Scaling Gauge (`R16_06`):**
Equipping the hidden node of `R16_03` with a `k = 2` recurrent self-loop `(+1, ms, (1, 1))` and
observing just TWO external output ticks (`t = 3` and `t = 4`) breaks the hidden-shunt scaling
gauge completely, uniquely recovering ALL FOUR hidden parameters `(m1, d1, ms, m2)` — including the
hidden shunt `d1` and hidden recurrent weight `ms` — from external I/O alone. -/
theorem r16_hidden_recurrent_selfloop_breaks_shunt_gauge_identifiability
    (a m1 d1 ms m2 m1' d1' ms' m2' x1 x2 x3 : ℝ)
    (ha : 0 < a) (hm1 : 0 < m1) (hd1 : 0 ≤ d1) (hms : 0 < ms) (hm2 : 0 < m2)
    (hm1' : 0 < m1') (hd1' : 0 ≤ d1') (hms' : 0 < ms') (hm2' : 0 < m2')
    (hx1 : 0 < x1) (hx2 : 0 < x2) (hx3 : 0 < x3)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3)
    (hy3 : ∀ x ∈ ({x1, x2} : Set ℝ),
      let h := (m1 * x) / (a + (m1 + d1) * x)
      let h' := (m1' * x) / (a + (m1' + d1') * x)
      (m2 * h) / (a + m2 * h) = (m2' * h') / (a + m2' * h'))
    (hy4 : ∀ x ∈ ({x1, x2, x3} : Set ℝ),
      let h := (m1 * x) / (a + (m1 + d1) * x)
      let hn := (ms * h ^ 2) / (a + ms * h ^ 2)
      let h' := (m1' * x) / (a + (m1' + d1') * x)
      let hn' := (ms' * h' ^ 2) / (a + ms' * h' ^ 2)
      (m2 * hn) / (a + m2 * hn) = (m2' * hn') / (a + m2' * hn')) :
    m1 = m1' ∧ d1 = d1' ∧ ms = ms' ∧ m2 = m2' := by
  let M := m1 + d1
  let M' := m1' + d1'
  have hMpos : 0 < M := by dsimp only [M]; linarith
  have hM'pos : 0 < M' := by dsimp only [M']; linarith
  -- Step 1: From tick t=3 at x1, x2, recover P := m1*m2 and M := m1 + d1
  have ht3 : ∀ {x : ℝ}, 0 < x → x ∈ ({x1, x2} : Set ℝ) →
      (a / (m1 * m2) - a / (m1' * m2')) * (1 / x) + (M / (m1 * m2) - M' / (m1' * m2')) = 0 := by
    intro x hx hmem
    have hyx := hy3 x hmem
    dsimp only at hyx
    have hS : m2 * ((m1 * x) / (a + M * x)) = m2' * ((m1' * x) / (a + M' * x)) :=
      r16_div_self_inj ha (by positivity) (by positivity) hyx
    have dA : a + M * x ≠ 0 := by positivity
    have dB : a + M' * x ≠ 0 := by positivity
    field_simp [dA, dB, ne_of_gt hm1, ne_of_gt hm2, ne_of_gt hm1', ne_of_gt hm2', ne_of_gt hx] at hS ⊢
    nlinarith
  have hne_inv : ∀ {u v : ℝ}, 0 < u → 0 < v → u ≠ v → 1 / u ≠ 1 / v := by
    intro u v hu hv hne h0
    field_simp [ne_of_gt hu, ne_of_gt hv] at h0
    exact hne h0.symm
  have e31 := ht3 hx1 (by simp)
  have e32 := ht3 hx2 (by simp)
  have hslope : a / (m1 * m2) - a / (m1' * m2') = 0 := by
    have hmul : (a / (m1 * m2) - a / (m1' * m2')) * (1 / x1 - 1 / x2) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr (hne_inv hx1 hx2 h12))
  have hPeq : m1 * m2 = m1' * m2' := by
    have : a / (m1 * m2) = a / (m1' * m2') := sub_eq_zero.mp hslope
    field_simp [ne_of_gt ha, ne_of_gt hm1, ne_of_gt hm2, ne_of_gt hm1', ne_of_gt hm2'] at this
    nlinarith
  have hMeq : M = M' := by
    have hint : M / (m1 * m2) - M' / (m1' * m2') = 0 := by
      rw [hslope, zero_mul, zero_add] at e31; exact e31
    have : M / (m1 * m2) = M' / (m1' * m2') := sub_eq_zero.mp hint
    rw [hPeq] at this
    field_simp [ne_of_gt hm1', ne_of_gt hm2'] at this
    exact this
  -- Step 2: From tick t=4 at x1, x2, x3, recover B2, B0 -> m2 -> m1 -> d1 -> ms!
  let B2 := a ^ 4 / (m2 * ms * m1 ^ 2)
  let B1 := 2 * a ^ 3 * M / (m2 * ms * m1 ^ 2)
  let B0 := a ^ 2 * M ^ 2 / (m2 * ms * m1 ^ 2) + a / m2
  let B2' := a ^ 4 / (m2' * ms' * m1' ^ 2)
  let B1' := 2 * a ^ 3 * M' / (m2' * ms' * m1' ^ 2)
  let B0' := a ^ 2 * M' ^ 2 / (m2' * ms' * m1' ^ 2) + a / m2'
  have ht4 : ∀ {x : ℝ}, 0 < x → x ∈ ({x1, x2, x3} : Set ℝ) →
      (B2 - B2') * (1 / x) ^ 2 + (B1 - B1') * (1 / x) + (B0 - B0') = 0 := by
    intro x hx hmem
    have hyx := hy4 x hmem
    dsimp only at hyx
    have hApos : 0 < (m1 * x) / (a + M * x) := by positivity
    have hBpos : 0 < (m1' * x) / (a + M' * x) := by positivity
    have hS : m2 * ((ms * ((m1 * x) / (a + M * x)) ^ 2) / (a + ms * ((m1 * x) / (a + M * x)) ^ 2)) =
        m2' * ((ms' * ((m1' * x) / (a + M' * x)) ^ 2) / (a + ms' * ((m1' * x) / (a + M' * x)) ^ 2)) :=
      r16_div_self_inj ha (by positivity) (by positivity) hyx
    have hinv := congrArg (fun v => a / v) hS
    have dA1 : a + M * x ≠ 0 := by positivity
    have dA2 : a + ms * ((m1 * x) / (a + M * x)) ^ 2 ≠ 0 := by positivity
    have dB1 : a + M' * x ≠ 0 := by positivity
    have dB2 : a + ms' * ((m1' * x) / (a + M' * x)) ^ 2 ≠ 0 := by positivity
    have hL : a / (m2 * ((ms * ((m1 * x) / (a + M * x)) ^ 2) / (a + ms * ((m1 * x) / (a + M * x)) ^ 2))) =
        B2 * (1 / x) ^ 2 + B1 * (1 / x) + B0 := by
      dsimp only [B2, B1, B0]
      field_simp [dA1, dA2, ne_of_gt ha, ne_of_gt hm1, ne_of_gt hms, ne_of_gt hm2, ne_of_gt hx]; ring
    have hR : a / (m2' * ((ms' * ((m1' * x) / (a + M' * x)) ^ 2) / (a + ms' * ((m1' * x) / (a + M' * x)) ^ 2))) =
        B2' * (1 / x) ^ 2 + B1' * (1 / x) + B0' := by
      dsimp only [B2', B1', B0']
      field_simp [dB1, dB2, ne_of_gt ha, ne_of_gt hm1', ne_of_gt hms', ne_of_gt hm2', ne_of_gt hx]; ring
    rw [hL, hR] at hinv
    linarith
  have hq := r16_quad_zero_of_three_pts
    (hne_inv hx1 hx2 h12) (hne_inv hx1 hx3 h13) (hne_inv hx2 hx3 h23)
    (ht4 hx1 (by simp)) (ht4 hx2 (by simp)) (ht4 hx3 (by simp))
  have hB2 : B2 = B2' := sub_eq_zero.mp hq.1
  have hB0 : B0 = B0' := sub_eq_zero.mp hq.2.2
  have hterm : a ^ 2 * M ^ 2 / (m2 * ms * m1 ^ 2) = a ^ 2 * M' ^ 2 / (m2' * ms' * m1' ^ 2) := by
    have hL : a ^ 2 * M ^ 2 / (m2 * ms * m1 ^ 2) = B2 * (M / a) ^ 2 := by
      dsimp only [B2]; field_simp [ne_of_gt ha, ne_of_gt hm1, ne_of_gt hms, ne_of_gt hm2]
    have hR : a ^ 2 * M' ^ 2 / (m2' * ms' * m1' ^ 2) = B2' * (M' / a) ^ 2 := by
      dsimp only [B2']; field_simp [ne_of_gt ha, ne_of_gt hm1', ne_of_gt hms', ne_of_gt hm2']
    rw [hL, hR, hB2, hMeq]
  have hm2eq : m2 = m2' := by
    dsimp only [B0, B0'] at hB0
    have hdiv : a / m2 = a / m2' := by linarith
    have hmul : a * m2' = a * m2 := by
      have := (div_eq_div_iff (ne_of_gt hm2) (ne_of_gt hm2')).mp hdiv
      exact this
    exact (mul_left_cancel₀ (ne_of_gt ha) hmul).symm
  have hm1eq : m1 = m1' := by
    rw [hm2eq] at hPeq
    exact mul_right_cancel₀ (ne_of_gt hm2') hPeq
  have hd1eq : d1 = d1' := by dsimp only [M, M'] at hMeq; linarith
  have hmseq : ms = ms' := by
    dsimp only [B2, B2'] at hB2
    rw [hm1eq, hm2eq] at hB2
    have hdA : m2' * ms * m1' ^ 2 ≠ 0 := by positivity
    have hdB : m2' * ms' * m1' ^ 2 ≠ 0 := by positivity
    have hmul : a ^ 4 * (m2' * ms' * m1' ^ 2) = a ^ 4 * (m2' * ms * m1' ^ 2) :=
      (div_eq_div_iff hdA hdB).mp hB2
    have h1 : m2' * ms' * m1' ^ 2 = m2' * ms * m1' ^ 2 :=
      mul_left_cancel₀ (pow_ne_zero 4 (ne_of_gt ha)) hmul
    have h2 : m2' * ms' = m2' * ms := mul_right_cancel₀ (pow_ne_zero 2 (ne_of_gt hm1')) h1
    exact (mul_left_cancel₀ (ne_of_gt hm2') h2).symm
  exact ⟨hm1eq, hd1eq, hmseq, hm2eq⟩

/-!
## §5. Rung 17 — Local Append-Only Positive-Cone Plasticity Under Delayed Consequences

Exact closed-form algebra for purely local, gradient-free, append-only (`+1`, capped at `m ≤ M`,
zero negative edges, zero weight deletion) positive-cone plasticity in a delayed-consequence
task (`Cue -> tick-1 -> Safe/Hazard -> tick-2 -> Action`), proving:
1. `r17_delayed_brake_futility_tick1_misfire` — any ungated Order-1 shortcut `m₁ > a θ / (x_c (1 - θ))`
   misfires at tick 1 regardless of any 2-hop hazard brake `d_br` (since hazard arrives at tick 2).
2. `r17_append_only_impulsive_addiction_wall_iff` — exact `iff` separatrix separating recoverable
   impulsivity from permanent append-only addiction under capacity cap `d ≤ M`.
3. `r17_quenched_shortcut_and_completion_gate_goldilocks_window_iff` — exact `iff` Goldilocks shunt
   window `[d_min, d_max]` where tick-1 impulsivity is quenched AND the Order-2 completion gate
   still fires, with **exact parameter-free window width** `d_max - d_min = m₂ z_s (1 - θ) / θ`
   independent of `m₁`, `x_c`, and `a`.
4. `r17_over_quenching_paralysis_wall` — exact over-quenching paralysis ceiling `d > d_max`.
5. `r17_error_driven_minimal_stopping_avoids_paralysis` — error-driven minimal integer stopping `d*`
   avoids paralysis whenever the Goldilocks window width is at least `1`.
6. `r17_append_only_shunt_strict_monotone_decrease` — every append-only `+1` shunt strictly
   decreases the tick-1 impulsive response.
-/

/-- **R17_01 (Delayed-Brake Futility).**
    An ungated Order-1 shortcut with multiplicity `m1 > a * theta / (xc * (1 - theta))`
    misfires at tick 1 regardless of any delayed 2-hop hazard brake `dbr`, because the
    hazard signal is still `0` at tick 1. -/
theorem r17_delayed_brake_futility_tick1_misfire
    (a m1 xc theta dbr : ℝ)
    (ha : 0 < a) (hm1 : 0 < m1) (hxc : 0 < xc)
    (ht0 : 0 < theta) (ht1 : theta < 1)
    (hshortcut : a * theta / (xc * (1 - theta)) < m1) :
    theta < (m1 * xc) / (a + m1 * xc + dbr * 0) := by
  rw [mul_zero, add_zero]
  have _ := ht0
  have ht1' : 0 < 1 - theta := by linarith
  have hden : 0 < a + m1 * xc := by positivity
  have hmul : a * theta < m1 * (xc * (1 - theta)) :=
    (div_lt_iff₀ (by positivity)).mp hshortcut
  rw [lt_div_iff₀ hden]
  linarith

/-- **R17_02 (Append-Only Impulsive Addiction Wall — Exact `iff`).**
    Under an append-only cue-shunt multiplicity cap `d ∈ [0, M]`, tick-1 impulsive misfiring
    can be quenched (`y_t1 ≤ theta`) if and only if
    `m1 ≤ (a + M * xc) * theta / (xc * (1 - theta))`. -/
theorem r17_append_only_impulsive_addiction_wall_iff
    (a m1 xc theta M : ℝ)
    (ha : 0 < a) (hm1 : 0 ≤ m1) (hxc : 0 < xc)
    (ht0 : 0 < theta) (ht1 : theta < 1) (hM : 0 ≤ M) :
    (∃ d : ℝ, 0 ≤ d ∧ d ≤ M ∧ (m1 * xc) / (a + (m1 + d) * xc) ≤ theta) ↔
      m1 ≤ (a + M * xc) * theta / (xc * (1 - theta)) := by
  have ht1' : 0 < 1 - theta := by linarith
  have hxc1 : 0 < xc * (1 - theta) := by positivity
  constructor
  · rintro ⟨d, hd0, hdM, hle⟩
    have hden : 0 < a + (m1 + d) * xc := by positivity
    have h1 : m1 * xc ≤ theta * (a + (m1 + d) * xc) := (div_le_iff₀ hden).mp hle
    have hd_xc : d * xc ≤ M * xc := mul_le_mul_of_nonneg_right hdM (le_of_lt hxc)
    have htd : theta * (d * xc) ≤ theta * (M * xc) :=
      mul_le_mul_of_nonneg_left hd_xc (le_of_lt ht0)
    rw [le_div_iff₀ hxc1]
    linarith
  · intro hm1_le
    refine ⟨M, hM, le_refl M, ?_⟩
    have h1 : m1 * (xc * (1 - theta)) ≤ (a + M * xc) * theta :=
      (le_div_iff₀ hxc1).mp hm1_le
    have hden : 0 < a + (m1 + M) * xc := by positivity
    rw [div_le_iff₀ hden]
    linarith

/-- **R17_03 (Quenched Shortcut + Completion Gate Goldilocks Window — Exact `iff`).**
    A cue-shunt multiplicity `d ≥ 0` simultaneously quenches the tick-1 impulsive shortcut
    (`y_t1 ≤ theta`) and preserves safe tick-2 firing (`theta ≤ y_safe`) when paired with an
    Order-2 completion gate `m2 * xc * zs` if and only if `d` lies in the closed Goldilocks
    window `[d_min, d_min + m2 * zs * (1 - theta) / theta]`, whose exact width
    `m2 * zs * (1 - theta) / theta` is strictly independent of `m1`, `xc`, and `a`. -/
theorem r17_quenched_shortcut_and_completion_gate_goldilocks_window_iff
    (a m1 d m2 xc zs theta : ℝ)
    (ha : 0 < a) (hm1 : 0 ≤ m1) (hd : 0 ≤ d) (hm2 : 0 < m2)
    (hxc : 0 < xc) (hzs : 0 < zs) (ht0 : 0 < theta) (ht1 : theta < 1) :
    ((m1 * xc) / (a + (m1 + d) * xc) ≤ theta ∧
        theta ≤ (m1 * xc + m2 * xc * zs) / (a + (m1 + d) * xc + m2 * xc * zs)) ↔
      (m1 * (1 - theta) / theta - a / xc ≤ d ∧
        d ≤ m1 * (1 - theta) / theta - a / xc + m2 * zs * (1 - theta) / theta) := by
  have _ := ht1
  have htx : 0 < theta * xc := by positivity
  have hden1 : 0 < a + (m1 + d) * xc := by positivity
  have hden2 : 0 < a + (m1 + d) * xc + m2 * xc * zs := by positivity
  have hL_id :
      (m1 * (1 - theta) / theta - a / xc) * (theta * xc) =
        m1 * (1 - theta) * xc - a * theta := by
    field_simp [ne_of_gt ht0, ne_of_gt hxc]
  have hR_id :
      (m1 * (1 - theta) / theta - a / xc + m2 * zs * (1 - theta) / theta) * (theta * xc) =
        m1 * (1 - theta) * xc - a * theta + m2 * zs * (1 - theta) * xc := by
    field_simp [ne_of_gt ht0, ne_of_gt hxc]
  apply and_congr
  · rw [div_le_iff₀ hden1]
    constructor
    · intro h
      have hmul : (m1 * (1 - theta) / theta - a / xc) * (theta * xc) ≤ d * (theta * xc) := by
        rw [hL_id]; linarith
      exact le_of_mul_le_mul_right hmul htx
    · intro h
      have hmul := mul_le_mul_of_nonneg_right h (le_of_lt htx)
      rw [hL_id] at hmul
      linarith
  · rw [le_div_iff₀ hden2]
    constructor
    · intro h
      have hmul :
          d * (theta * xc) ≤
            (m1 * (1 - theta) / theta - a / xc + m2 * zs * (1 - theta) / theta) * (theta * xc) := by
        rw [hR_id]; linarith
      exact le_of_mul_le_mul_right hmul htx
    · intro h
      have hmul := mul_le_mul_of_nonneg_right h (le_of_lt htx)
      rw [hR_id] at hmul
      linarith

/-- **R17_04 (Over-Quenching Paralysis Wall).**
    Any cue-shunt multiplicity `d` strictly exceeding the Goldilocks ceiling
    `d_max = m1 * (1 - theta) / theta - a / xc + m2 * zs * (1 - theta) / theta`
    drives the safe completion-gate response strictly below threshold `theta` (paralysis). -/
theorem r17_over_quenching_paralysis_wall
    (a m1 d m2 xc zs theta : ℝ)
    (ha : 0 < a) (hm1 : 0 ≤ m1) (hd : 0 ≤ d) (hm2 : 0 < m2)
    (hxc : 0 < xc) (hzs : 0 < zs) (ht0 : 0 < theta) (ht1 : theta < 1)
    (hover : m1 * (1 - theta) / theta - a / xc + m2 * zs * (1 - theta) / theta < d) :
    (m1 * xc + m2 * xc * zs) / (a + (m1 + d) * xc + m2 * xc * zs) < theta := by
  have _ := ht1
  have htx : 0 < theta * xc := by positivity
  have hden2 : 0 < a + (m1 + d) * xc + m2 * xc * zs := by positivity
  have hR_id :
      (m1 * (1 - theta) / theta - a / xc + m2 * zs * (1 - theta) / theta) * (theta * xc) =
        m1 * (1 - theta) * xc - a * theta + m2 * zs * (1 - theta) * xc := by
    field_simp [ne_of_gt ht0, ne_of_gt hxc]
  have hmul := mul_lt_mul_of_pos_right hover htx
  rw [hR_id] at hmul
  rw [div_lt_iff₀ hden2]
  linarith

/-- **R17_05 (Error-Driven Minimal Stopping Avoids Paralysis).**
    If an append-only `+1` shunt learner increments `d` only on tick-1 misfires and stops
    at the minimal quenching integer `dstar`, then whenever the Goldilocks window has width
    at least `1` (`1 ≤ m2 * zs * (1 - theta) / theta`), `dstar` is guaranteed to lie inside
    the Goldilocks window, quenching impulsivity without inducing paralysis. -/
theorem r17_error_driven_minimal_stopping_avoids_paralysis
    (a m1 m2 xc zs theta : ℝ) (dstar : ℕ)
    (ha : 0 < a) (hm1 : 0 ≤ m1) (hm2 : 0 < m2)
    (hxc : 0 < xc) (hzs : 0 < zs) (ht0 : 0 < theta) (ht1 : theta < 1)
    (hquench : (m1 * xc) / (a + (m1 + (dstar : ℝ)) * xc) ≤ theta)
    (hmin : 0 < dstar → theta < (m1 * xc) / (a + (m1 + ((dstar - 1 : ℕ) : ℝ)) * xc))
    (hwidth : 1 ≤ m2 * zs * (1 - theta) / theta)
    (hnonneg_ok : dstar = 0 →
      0 ≤ m1 * (1 - theta) / theta - a / xc + m2 * zs * (1 - theta) / theta) :
    (m1 * xc) / (a + (m1 + (dstar : ℝ)) * xc) ≤ theta ∧
      theta ≤ (m1 * xc + m2 * xc * zs) / (a + (m1 + (dstar : ℝ)) * xc + m2 * xc * zs) := by
  have hd_nonneg : (0 : ℝ) ≤ (dstar : ℝ) := Nat.cast_nonneg dstar
  have htx : 0 < theta * xc := by positivity
  have hL_id :
      (m1 * (1 - theta) / theta - a / xc) * (theta * xc) =
        m1 * (1 - theta) * xc - a * theta := by
    field_simp [ne_of_gt ht0, ne_of_gt hxc]
  have hd_le_max :
      (dstar : ℝ) ≤ m1 * (1 - theta) / theta - a / xc + m2 * zs * (1 - theta) / theta := by
    by_cases h0 : dstar = 0
    · rw [h0]; simp only [Nat.cast_zero]; exact hnonneg_ok h0
    · have hpos : 0 < dstar := Nat.pos_of_ne_zero h0
      have hfail := hmin hpos
      have hsub_cast : ((dstar - 1 : ℕ) : ℝ) = (dstar : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.succ_le_of_lt hpos), Nat.cast_one]
      have hd_prev_nonneg : (0 : ℝ) ≤ ((dstar - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hden_prev : 0 < a + (m1 + ((dstar - 1 : ℕ) : ℝ)) * xc := by positivity
      have h1 : theta * (a + (m1 + ((dstar - 1 : ℕ) : ℝ)) * xc) < m1 * xc :=
        (lt_div_iff₀ hden_prev).mp hfail
      rw [hsub_cast] at h1
      have hmul :
          ((dstar : ℝ) - 1) * (theta * xc) <
            (m1 * (1 - theta) / theta - a / xc) * (theta * xc) := by
        rw [hL_id]; linarith
      have hprev_lt : (dstar : ℝ) - 1 < m1 * (1 - theta) / theta - a / xc :=
        lt_of_mul_lt_mul_right hmul (le_of_lt htx)
      linarith
  have hd_ge_min : m1 * (1 - theta) / theta - a / xc ≤ (dstar : ℝ) := by
    have hden : 0 < a + (m1 + (dstar : ℝ)) * xc := by positivity
    have h1 : m1 * xc ≤ theta * (a + (m1 + (dstar : ℝ)) * xc) := (div_le_iff₀ hden).mp hquench
    have hmul : (m1 * (1 - theta) / theta - a / xc) * (theta * xc) ≤ (dstar : ℝ) * (theta * xc) := by
      rw [hL_id]; linarith
    exact le_of_mul_le_mul_right hmul htx
  exact (r17_quenched_shortcut_and_completion_gate_goldilocks_window_iff
    a m1 (dstar : ℝ) m2 xc zs theta ha hm1 hd_nonneg hm2 hxc hzs ht0 ht1).mpr
    ⟨hd_ge_min, hd_le_max⟩

/-- **R17_06 (Strict Monotonicity of Append-Only Shunt Recruitment).**
    Every `+1` increment to the integer cue-shunt multiplicity `d` strictly decreases
    the tick-1 impulsive shortcut response. -/
theorem r17_append_only_shunt_strict_monotone_decrease
    (a m1 xc : ℝ) (d : ℕ)
    (ha : 0 < a) (hm1 : 0 < m1) (hxc : 0 < xc) :
    (m1 * xc) / (a + (m1 + ((d + 1 : ℕ) : ℝ)) * xc) <
      (m1 * xc) / (a + (m1 + (d : ℝ)) * xc) := by
  have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hnum : 0 < m1 * xc := by positivity
  have hden0 : 0 < a + (m1 + (d : ℝ)) * xc := by positivity
  rw [Nat.cast_add, Nat.cast_one]
  refine div_lt_div_of_pos_left hnum hden0 ?_
  linarith

end Arche.Calculus.SteeringFoundations3
