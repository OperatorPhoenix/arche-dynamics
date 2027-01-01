import Mathlib
import Arche.Core
import Arche.Calculus.CausalEmergenceAndReadout

/-!
# Pure One-Law Coupled Plinko Charts, `[0, 1)^N` Positive Cone & Space-Time Resultant Laws

Machine-checked (`0 sorry`, standard axioms `[Classical.choice, Quot.sound, propext]` only, pure
`NO DATA` / `law` extent) formal foundation for the Pure-Math Coupled Plinko Atlas and `THEIA`
Space-Time Resultant Tracer (positive-cone coupled Plinko resultant calculus):

1. **§1 Bounded-Degree Shunt Floor, Negative-State Renshaw Paralysis & Cubic Rectifier Impossibility (`PL1`):**
   - `plinko_boundedDegree_shuntFloor_and_negativeRenshawParalysis`: under `D ≤ 64` at canonical
     `g = 11/32, gL = 1/2`, pure division `s_e = 0` obeys `(g S)/(gL + g D) ≥ (11/720) S` (cannot
     cancel an `O(1)` drive alone), while any negative effector state `y_veto < 0` injects
     `m_comp |y_veto| > 0` into peers' Renshaw denominators, strictly suppressing valid actions.
   - `plinko_noSingleStepCubic_halfWaveRectifier`: every degree-`≤ 3` polynomial `c1 s + c2 s^2 + c3 s^3`
     with positive linear sensitivity `c1 > 0` takes strictly negative values on `(-1, 0)`.
2. **§2 All-Time `[0, 1)^N` Positive-Cone Invariance, Conservative Plinko Forks & Disruption Squares (`PL2`, `PL3`):**
   - `plinko_positiveCone_allTime_invariance`: any `OneLawHypergraph N` whose `signedSum` is
     non-negative on `[0, 1)^N` preserves `0 ≤ z(t)_i < 1` for all `t ∈ ℕ` and all `i` from `z(0) = 0`.
   - `plinko_conservativeFork_and_disruptionSquare`: the conservative Plinko fork
     `(S_L, S_R) = (m x (1 - p), m x p)` satisfies `S_L ≥ 0, S_R ≥ 0`, and exact force conservation
     `S_L + S_R = m x` for all `p ∈ [0, 1)`, while the positive-cone disruption square
     `m x^2 - 2 m x xb + m xb^2` is globally `≥ 0` and vanishes iff `x = xb`.
3. **§3 Exact `12×` Rational Divisive Consolidation Window & Competing Choice Basins (`PL4`, `PL5`):**
   - `plinko_twelveFold_divisiveConsolidation_window`: at `g = 11/32, gL = 1/2`, surface (`m = 6`)
     and consolidated (`m = 8`) pure-denominator quench thresholds equal `1/22` and `6/11`
     (`ratio = 12`), and every homeostatic shunt `D0 ∈ (1/22, 6/11)` strictly collapses `m = 6`
     traces while preserving the `[1/2, 1)` basin on `m = 8` pegs.
   - `plinko_competingBasins_standoffFizzle_vs_tractionCommitment`: mutual cancellation `(1 - A_other)`
     plus Renshaw division `+6 A_other` forces symmetric rival standoffs `A1 = A2 = a ∈ (0, 1)` to
     contract strictly (`< a`, fizzling to `0`), whereas an un-opposed basin at `a = 3/10` expands
     strictly above `3/10` into settled commitment.
4. **§4 Disjoint-Pulse Space-Time Resultant Pullback & Zero-Tag Snowballing-Salience Deformation (`PL6`, `PL7`):**
   - `plinko_bystanderPeg_independence_and_pivotalPeg_annihilation` and
     `plinko_threeChart_disjointPulse_resultantLocus`: formalizes multi-chart Plinko peg actuation
     across pairwise-disjoint pulse trajectories (`Chart A -> Peg B -> Chart B -> Peg C -> Chart C -> Action`)
     on `ol1Iter`, proving strict external activation at `t = 4`, exact `0` collapse upon suppressing
     either earlier chart's internal peg-setting pulse, and exact invariance to un-struck bystander pegs.
   - `plinko_zeroTag_elasticRelaxation_vs_salienceLock`: proves subcritical `m = 5` elastic relaxation
     and sub-rim `p = 1/5` structural relaxation (`D0 = 9/20`) alongside permanent `[1/2, 1)` lock-in
     once snowballing salience lifts `p` to `≥ 1/2`.
5. **§5 Backward Input-Preimage Constraint Tubes & `[0, 1)` Peg Change-of-Mind Tipping Partitions (`PL8`, `PL9`):**
   - `le_shrinkTau_iff_add_le` and `plinko_stepThreshold_preimageHalfspace_iff`: proves that crossing any
     positive actuation threshold `θ > 0` (`τ ≥ 0`) pulls back across nonlinear `shrinkTau` and divisive
     normalization to an exact linear half-space `(θ + τ)(gL + u_i) ≤ u_i + g S_i - (θ + τ) g D_i`.
   - `plinko_inputPreimage_conjunctiveTight_vs_invarianceTube`: proves exact closed-form 1D preimage
     intervals separating tight conjunctive perceptual predicates (`xb ≥ z_min`), tight divisive veto
     ceilings (`xv ≤ z_max`), and unconstrained `[0, 1]` invariance tubes (`width = 1`, `tightness = 0`).
   - `plinko_pegChangeOfMind_exactTippingPartition_on_unitInterval`: proves that because `[0, 1)` is the
     exhaustive physical state space of every holding peg `p`, a conservative Plinko fork partitions
     `p ∈ [0, 1)` by two exact rational change-of-mind tipping thresholds `(p_L*, p_R*)`, witnessing
     both the hesitation dead-zone `(4/11, 5/11)` (`x = 1/10`) and the simultaneous multi-wire chord
     zone `[1/11, 20/33]` (`x = 1/2`) at canonical `g = 11/32, gL = 1/2, θ = 1/5, m = 8`.
6. **§6 Universal Transition-Work Thermodynamics, Zero-Rest Worn Terrain & No-Free-Sleep-Reset (`PL10`):**
   - `internalTransitionWork` and `plinko_wornTerrain_equilibrium_zeroTransitionWork`: defines label-free
     internal state-displacement work `∑_{i ∈ I} |z_i^+ - z_i|`, proving `0 ≤ W_int` and `W_int = 0` iff
     every internal coordinate sits at equilibrium (`ol1Step ... i = z i` — so settled worn pathways and
     unrecruited dormant reserve both incur `0` resting metabolic cost).
   - `coordShift_le_cumulativeInternalWork` and
     `plinko_terrainModification_and_sleepWashout_noFreeReset`: proves that raising a terrain peg during
     waking (`0..T1`) and washing/modifying it during dark sleep (`T1..T1+T2`) incurs cumulative internal
     transition work at least `|z(T1)_p - z(0)_p| + |z(T1+T2)_p - z(T1)_p|` (`0` free sleep reset), while
     a `T1`-step saddle oscillation of step amplitude `≥ δ` burns `≥ T1 * δ` despite `0` net progress.
   - `plinko_changeOfMind_minimumThermodynamicWork_bound`: bridges `PL9` and `PL10`, proving that any
     waking or sleep trajectory flipping holding peg `p ∈ I` across its `PL9` conservative-fork tipping
     point `p_R*` expends cumulative internal transition work at least `|p_R* - z(0)_p|`.
-/

set_option autoImplicit false

namespace Arche.Calculus.PositiveConeAndPreimage

open scoped BigOperators
open Arche.Core

/-! ## §1. Bounded-Degree Shunt Floor, Negative Renshaw Paralysis & Cubic Rectifier Impossibility -/

/-- **Bounded-Degree Pure-Shunt Floor (`11/720`) & Negative-State Renshaw Peer Paralysis (`PL1`):**
Under bounded degree `D ≤ 64` at `g = 11/32, gL = 1/2`, pure division (`s_e = 0`) compresses a
positive numerator `S > 0` to no less than `(11 / 720) * S` (so pure division alone cannot veto an
`O(1)` drive to `0`), while a negative vetoed coordinate `y_veto < 0` injects `m_comp * |y_veto| > 0`
into peers' denominators and strictly depresses peer activation. -/
theorem plinko_boundedDegree_shuntFloor_and_negativeRenshawParalysis
    (g gL S D m_comp y_veto num_peer den_peer : ℝ)
    (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (hS : 0 < S) (hD0 : 0 ≤ D) (hD64 : D ≤ 64)
    (hmc : 0 < m_comp) (hy : y_veto < 0)
    (hnp : 0 < num_peer) (hdp : 0 ≤ den_peer) :
    (11 / 720) * S ≤ (g * S) / (gL + g * D) ∧
    (g * num_peer) / (gL + g * (den_peer + m_comp * |y_veto|)) <
      (g * num_peer) / (gL + g * den_peer) := by
  subst hg hgL
  have hden1 : 0 < (1 : ℝ) / 2 + (11 / 32) * D := by linarith
  have habs : 0 < |y_veto| := abs_pos.2 hy.ne
  have hden_p0 : 0 < (1 : ℝ) / 2 + (11 / 32) * den_peer := by linarith
  have hden_p1 : 0 < (1 : ℝ) / 2 + (11 / 32) * (den_peer + m_comp * |y_veto|) := by nlinarith
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hden1]
    nlinarith
  · rw [div_lt_div_iff₀ hden_p1 hden_p0]
    have hprod : 0 < num_peer * (m_comp * |y_veto|) := mul_pos hnp (mul_pos hmc habs)
    linarith

/-- **No Single-Step Degree-`≤ 3` Polynomial Half-Wave Rectifier:**
Any cubic polynomial `P(s) = c1 * s + c2 * s^2 + c3 * s^3` with positive linear sensitivity `c1 > 0`
at the origin takes strictly negative values at some `s ∈ (-1, 0)`. -/
theorem plinko_noSingleStepCubic_halfWaveRectifier
    (c1 c2 c3 : ℝ) (hc1 : 0 < c1) :
    ∃ s : ℝ, -1 < s ∧ s < 0 ∧ c1 * s + c2 * s ^ 2 + c3 * s ^ 3 < 0 := by
  set eps : ℝ := min (1 / 2) (c1 / (2 * (|c2| + |c3| + 1)))
  have habs2 : 0 ≤ |c2| := abs_nonneg c2
  have habs3 : 0 ≤ |c3| := abs_nonneg c3
  have hden : 0 < 2 * (|c2| + |c3| + 1) := by linarith
  have heps_pos : 0 < eps := lt_min (by norm_num) (div_pos hc1 hden)
  have heps_half : eps ≤ 1 / 2 := min_le_left _ _
  have heps_lt1 : eps ≤ 1 := by linarith
  have heps_bound : eps * (2 * (|c2| + |c3| + 1)) ≤ c1 :=
    (le_div_iff₀ hden).1 (min_le_right _ _)
  have hsq_pos : 0 < eps ^ 2 := sq_pos_of_pos heps_pos
  refine ⟨-eps, by linarith, by linarith, ?_⟩
  have h1 : c2 * (-eps) ^ 2 ≤ |c2| * eps ^ 2 := by
    have hrew : (-eps) ^ 2 = eps ^ 2 := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right (le_abs_self c2) hsq_pos.le
  have h2 : c3 * (-eps) ^ 3 ≤ |c3| * eps ^ 2 := by
    have hrew : c3 * (-eps) ^ 3 = (-c3) * (eps ^ 2 * eps) := by ring
    rw [hrew]
    calc (-c3) * (eps ^ 2 * eps)
        ≤ |c3| * (eps ^ 2 * eps) :=
          mul_le_mul_of_nonneg_right (neg_le_abs c3) (mul_nonneg hsq_pos.le heps_pos.le)
      _ ≤ |c3| * (eps ^ 2 * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left heps_lt1 hsq_pos.le) habs3
      _ = |c3| * eps ^ 2 := by ring
  have h3 : (|c2| + |c3|) * eps ^ 2 < c1 * eps := by nlinarith
  linarith

/-! ## §2. All-Time `[0, 1)^N` Positive-Cone Invariance & Conservative Plinko Forks -/

lemma shrinkTau_nonneg_of_nonneg {tau y : ℝ} (htau : 0 ≤ tau) (hy : 0 ≤ y) :
    0 ≤ shrinkTau tau y := by
  unfold shrinkTau
  split_ifs <;> linarith

lemma shrinkTau_le_self_of_nonneg {tau y : ℝ} (htau : 0 ≤ tau) (hy : 0 ≤ y) :
    shrinkTau tau y ≤ y := by
  unfold shrinkTau
  split_ifs <;> linarith

/-- **All-Time `[0, 1)^N` Positive-Cone Trajectory Invariance (`PL2`):**
Whenever a `OneLawHypergraph N` satisfies `0 ≤ G.signedSum z i` on `[0, 1)^N` and sensory inputs are
non-negative (`0 ≤ u t i`), the synchronous trajectory `ol1Iter` from `z(0) = 0` remains inside
`[0, 1)^N` for all `t ∈ ℕ`. -/
theorem plinko_positiveCone_allTime_invariance {N : ℕ}
    (g gL tau : ℝ) (hg0 : 0 ≤ g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (G : OneLawHypergraph N)
    (hpos : ∀ (z : Fin N → ℝ), (∀ j, 0 ≤ z j ∧ z j < 1) → ∀ i, 0 ≤ G.signedSum z i)
    (u : ℕ → Fin N → ℝ) (hu : ∀ t i, 0 ≤ u t i) :
    ∀ (t : ℕ) (i : Fin N),
      0 ≤ ol1Iter g gL tau G u (fun _ => 0) t i ∧
      ol1Iter g gL tau G u (fun _ => 0) t i < 1 := by
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨le_rfl, zero_lt_one⟩
  | succ t ih =>
    intro i
    set zt := ol1Iter g gL tau G u (fun _ => 0) t
    have hS : 0 ≤ G.signedSum zt i := hpos zt ih i
    have hD : 0 ≤ G.denomSum zt i := denomSum_nonneg G zt i
    have hut : 0 ≤ u t i := hu t i
    have hnum : 0 ≤ u t i + g * G.signedSum zt i := add_nonneg hut (mul_nonneg hg0 hS)
    have hden : 0 < gL + |u t i| + g * G.denomSum zt i := by
      have habs : 0 ≤ |u t i| := abs_nonneg (u t i)
      have hgd : 0 ≤ g * G.denomSum zt i := mul_nonneg hg0 hD
      linarith
    have htarg_nonneg : 0 ≤ ol1Target g gL G (u t) zt i := by
      unfold ol1Target
      exact div_nonneg hnum hden.le
    have hstep_nonneg : 0 ≤ ol1Step g gL tau G (u t) zt i :=
      shrinkTau_nonneg_of_nonneg htau htarg_nonneg
    have hstep_lt : ol1Step g gL tau G (u t) zt i < 1 :=
      (abs_lt.1 (ol1Step_abs_lt_one g gL tau hg0 hgL htau G (u t) zt i)).2
    exact ⟨hstep_nonneg, hstep_lt⟩

/-- **Conservative Plinko Fork Identity & Equilibrium-Disruption Square (`PL3`):**
For `x ≥ 0` and peg height `p ∈ [0, 1)`, Default Chute `m x (1 - p)` and Deflected Chute `m x p`
are both non-negative and sum identically to `m x`, while the positive-cone equilibrium-disruption
numerator `m x^2 - 2 m x xb + m xb^2` is globally non-negative and vanishes iff `x = xb`. -/
theorem plinko_conservativeFork_and_disruptionSquare
    (m x p xb : ℝ) (hm : 0 < m) (hx0 : 0 ≤ x) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    (0 ≤ m * x * (1 - p) ∧ 0 ≤ m * x * p ∧ m * x * (1 - p) + m * x * p = m * x) ∧
    (0 ≤ m * x ^ 2 - 2 * m * x * xb + m * xb ^ 2 ∧
      (m * x ^ 2 - 2 * m * x * xb + m * xb ^ 2 = 0 ↔ x = xb)) := by
  have h1p : 0 < 1 - p := by linarith
  have hsq_id : m * x ^ 2 - 2 * m * x * xb + m * xb ^ 2 = m * (x - xb) ^ 2 := by ring
  refine ⟨⟨mul_nonneg (mul_nonneg hm.le hx0) h1p.le,
           mul_nonneg (mul_nonneg hm.le hx0) hp0, by ring⟩, ?_, ?_⟩
  · rw [hsq_id]
    exact mul_nonneg hm.le (sq_nonneg (x - xb))
  · rw [hsq_id]
    constructor
    · intro h0
      have hsq0 : (x - xb) ^ 2 = 0 := (mul_eq_zero.1 h0).resolve_left hm.ne'
      linarith [sq_eq_zero_iff.1 hsq0]
    · intro hxeq
      subst hxeq
      ring

/-! ## §3. Exact `12×` Divisive Consolidation Window & Competing Choice Basins -/

/-- **Exact `12×` Rational Divisive Consolidation Window (`(1/22, 6/11)`, `PL4`):**
At canonical `g = 11/32, gL = 1/2`, the pure-denominator fold-collapse thresholds for `m = 6`
surface traces (`1/22`) and `m = 8` consolidated pegs (`6/11`) stand in an exact `12 : 1` ratio,
and any homeostatic wave `D0 ∈ (1/22, 6/11)` strictly collapses every `m = 6` amplitude `z > 0`
while holding `m = 8` targets strictly above `1/2` at the basin boundary `z = 1/2`. -/
theorem plinko_twelveFold_divisiveConsolidation_window
    (g gL tau D0 : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2) (htau : 0 ≤ tau)
    (hlo : 1 / 22 < D0) (hhi : D0 < 6 / 11) :
    ((6 - 4 * gL / g) / 4 = 1 / 22 ∧
      (8 - 4 * gL / g) / 4 = 6 / 11 ∧
      ((8 - 4 * gL / g) / 4) / ((6 - 4 * gL / g) / 4) = 12) ∧
    (∀ z : ℝ, 0 < z →
      shrinkTau tau ((g * (6 * z ^ 2)) / (gL + g * (6 * z ^ 2 + D0))) < z) ∧
    ((1 : ℝ) / 2 <
      (g * (8 * ((1 : ℝ) / 2) ^ 2)) / (gL + g * (8 * ((1 : ℝ) / 2) ^ 2 + D0))) := by
  subst hg hgL
  refine ⟨by norm_num, ?_, ?_⟩
  · intro z hz
    have hsq0 : 0 < z ^ 2 := sq_pos_of_pos hz
    have hden6 : 0 < (1 : ℝ) / 2 + (11 / 32) * (6 * z ^ 2 + D0) := by nlinarith
    have hy0 : 0 ≤ ((11 : ℝ) / 32 * (6 * z ^ 2)) / ((1 : ℝ) / 2 + (11 / 32) * (6 * z ^ 2 + D0)) :=
      div_nonneg (by nlinarith) hden6.le
    have hlt_raw : ((11 : ℝ) / 32 * (6 * z ^ 2)) / ((1 : ℝ) / 2 + (11 / 32) * (6 * z ^ 2 + D0)) < z := by
      rw [div_lt_iff₀ hden6]
      have hsq_half : 0 ≤ (z - 1 / 2) ^ 2 := sq_nonneg (z - 1 / 2)
      nlinarith
    exact (shrinkTau_le_self_of_nonneg htau hy0).trans_lt hlt_raw
  · have hden8 : 0 < (1 : ℝ) / 2 + (11 / 32) * (8 * ((1 : ℝ) / 2) ^ 2 + D0) := by linarith
    rw [lt_div_iff₀ hden8]
    linarith

/-- **Competing Choice Basins — Symmetric Standoff Fizzle vs. Solo Traction Commitment (`PL5`):**
Under rival cancellation `(1 - A_other)` and Renshaw shunting `+ 6 A_other`, any symmetric standoff
`A1 = A2 = a ∈ (0, 1)` strictly contracts (`< a`) once external pulses cease, whereas an un-opposed
basin at `a = 3/10` expands strictly above `3/10` toward settled commitment. -/
theorem plinko_competingBasins_standoffFizzle_vs_tractionCommitment
    (g gL tau a : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau : 0 ≤ tau) (htau_small : tau ≤ 1 / 1000)
    (ha0 : 0 < a) (ha1 : a < 1) :
    shrinkTau tau ((g * (8 * a ^ 2 * (1 - a))) / (gL + g * (8 * a ^ 2 * (1 + a) + 6 * a))) < a ∧
    (3 : ℝ) / 10 < shrinkTau tau ((g * (8 * ((3 : ℝ) / 10) ^ 2)) / (gL + g * (8 * ((3 : ℝ) / 10) ^ 2))) := by
  subst hg hgL
  have h1a : 0 < 1 - a := by linarith
  have hsq : 0 < a ^ 2 := sq_pos_of_pos ha0
  have hcub : 0 < a ^ 3 := pow_pos ha0 3
  have hden : 0 < (1 : ℝ) / 2 + (11 / 32) * (8 * a ^ 2 * (1 + a) + 6 * a) := by nlinarith
  have hy0 : 0 ≤ ((11 : ℝ) / 32 * (8 * a ^ 2 * (1 - a))) /
      ((1 : ℝ) / 2 + (11 / 32) * (8 * a ^ 2 * (1 + a) + 6 * a)) :=
    div_nonneg (by nlinarith) hden.le
  refine ⟨?_, ?_⟩
  · have hlt : ((11 : ℝ) / 32 * (8 * a ^ 2 * (1 - a))) /
        ((1 : ℝ) / 2 + (11 / 32) * (8 * a ^ 2 * (1 + a) + 6 * a)) < a := by
      rw [div_lt_iff₀ hden]
      have hcomp_sq : 0 ≤ (a - 1 / 16) ^ 2 := sq_nonneg (a - 1 / 16)
      nlinarith
    exact (shrinkTau_le_self_of_nonneg htau hy0).trans_lt hlt
  · have htarg : ((11 : ℝ) / 32 * (8 * ((3 : ℝ) / 10) ^ 2)) /
        ((1 : ℝ) / 2 + (11 / 32) * (8 * ((3 : ℝ) / 10) ^ 2)) = 99 / 299 := by norm_num
    rw [htarg]
    unfold shrinkTau
    rw [if_pos (by linarith)]
    linarith

/-! ## §4. Disjoint-Pulse Space-Time Resultant Pullback & Zero-Tag Salience Deformation -/

/-- **Pivotal-Peg Annihilation & Bystander-Peg Independence (`PL6`):**
At any firewalled coordinate `j` (`u j = 0`), if every active (`s_e ≠ 0`) incoming edge requires
pivotal peg `p_piv` and `z1 p_piv = 0`, then `ol1Step` annihilates `j` to `0`; furthermore, any
perturbation to un-referenced bystander coordinates leaving `j`'s incoming factor values unchanged
leaves `ol1Step ... j` identically invariant. -/
theorem plinko_bystanderPeg_independence_and_pivotalPeg_annihilation {N : ℕ}
    (g gL tau : ℝ) (htau : 0 ≤ tau)
    (G : OneLawHypergraph N) (u z1 z2 : Fin N → ℝ) (j p_piv : Fin N)
    (huj : u j = 0)
    (hpiv : ∀ e ∈ G.incoming j, e.sign ≠ TermSign.zero → p_piv ∈ e.factors)
    (hp0 : z1 p_piv = 0)
    (hagree : ∀ e ∈ G.incoming j, ∀ k ∈ e.factors, z1 k = z2 k) :
    ol1Step g gL tau G u z1 j = 0 ∧
    ol1Step g gL tau G u z1 j = ol1Step g gL tau G u z2 j := by
  refine ⟨ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G u z1 j huj
    (fun e he hs => ⟨p_piv, hpiv e he hs, hp0⟩), ?_⟩
  have hS : G.signedSum z1 j = G.signedSum z2 j := by
    unfold OneLawHypergraph.signedSum
    congr 1
    exact List.map_congr_left fun e he => by
      rw [OneLawTerm.evalProd_congr e (hagree e he)]
  have hD : G.denomSum z1 j = G.denomSum z2 j := by
    unfold OneLawHypergraph.denomSum
    congr 1
    exact List.map_congr_left fun e he => by
      rw [OneLawTerm.evalProd_congr e (hagree e he)]
  unfold ol1Step ol1Target
  rw [hS, hD]

/-- Canonical 3-chart, 7-coordinate Coupled Plinko witness (`0`: Chart-A ball, `1`: Peg B,
`2`: Chart-B ball, `3`: Peg C, `4`: Chart-C ball, `5`: Bystander Peg Idle, `6`: External Action)
with **zero** direct kinetic edges between balls `0`, `2`, and `4`. -/
def threeChartPlinkoGraph : OneLawHypergraph 7 where
  incoming := fun i =>
    match i.val with
    | 0 => []
    | 1 => [⟨.pos, 8, [⟨0, by decide⟩]⟩, ⟨.pos, 8, [⟨1, by decide⟩, ⟨1, by decide⟩]⟩]
    | 2 => []
    | 3 => [⟨.pos, 8, [⟨2, by decide⟩, ⟨1, by decide⟩]⟩, ⟨.pos, 8, [⟨3, by decide⟩, ⟨3, by decide⟩]⟩]
    | 4 => []
    | 5 => [⟨.pos, 8, [⟨5, by decide⟩, ⟨5, by decide⟩]⟩]
    | _ => [⟨.pos, 8, [⟨4, by decide⟩, ⟨3, by decide⟩]⟩]

/-- **Three-Chart Disjoint-Pulse Space-Time Resultant Locus Theorem:**
On `threeChartPlinkoGraph` (`g = 11/32, gL = 1/2, τ = 0` for closed rational form, or `0 ≤ τ ≤ 1/1000`),
three temporally and spatially disjoint pulses (`Chart A` at `t = 0` only, `Chart B` at `t = 2` only,
`Chart C` at `t = 4` only — sharing zero coordinates and zero direct kinetic ball-to-ball edges)
stitch across `Peg B` and `Peg C` to fire `External Action` (`coord 6`) strictly positive at `t = 6`,
while omitting either earlier internal peg-actuating pulse collapses `External Action` at `t = 6`
to exact `0`, and arbitrary bystander activity on `coord 5` leaves `External Action` invariant. -/
theorem plinko_threeChart_disjointPulse_resultantLocus
    (idleAmp : ℝ) :
    let g : ℝ := 11 / 32
    let gL : ℝ := 1 / 2
    let tau : ℝ := (1 : ℝ) / 2 ^ 20
    let z0 : Fin 7 → ℝ := fun _ => 0
    let cA : Fin 7 := ⟨0, by decide⟩
    let cB : Fin 7 := ⟨2, by decide⟩
    let cC : Fin 7 := ⟨4, by decide⟩
    let cIdle : Fin 7 := ⟨5, by decide⟩
    let cAct : Fin 7 := ⟨6, by decide⟩
    let uFull : ℕ → Fin 7 → ℝ := fun t i =>
      if t = 0 ∧ i = cA then 1
      else if t = 2 ∧ i = cB then 1
      else if t = 4 ∧ i = cC then 1
      else 0
    let uNoA : ℕ → Fin 7 → ℝ := fun t i =>
      if t = 2 ∧ i = cB then 1
      else if t = 4 ∧ i = cC then 1
      else 0
    let uNoB : ℕ → Fin 7 → ℝ := fun t i =>
      if t = 0 ∧ i = cA then 1
      else if t = 4 ∧ i = cC then 1
      else 0
    let uWithIdle : ℕ → Fin 7 → ℝ := fun t i =>
      if i = cIdle then idleAmp else uFull t i
    0 < ol1Iter g gL tau threeChartPlinkoGraph uFull z0 6 cAct ∧
    ol1Iter g gL tau threeChartPlinkoGraph uNoA z0 6 cAct = 0 ∧
    ol1Iter g gL tau threeChartPlinkoGraph uNoB z0 6 cAct = 0 ∧
    ol1Iter g gL tau threeChartPlinkoGraph uWithIdle z0 6 cAct =
      ol1Iter g gL tau threeChartPlinkoGraph uFull z0 6 cAct := by
  intro g gL tau z0 cA cB cC cIdle cAct uFull uNoA uNoB uWithIdle
  let cPB : Fin 7 := ⟨1, by decide⟩
  let cPC : Fin 7 := ⟨3, by decide⟩
  have htau : 0 ≤ tau := by dsimp [tau]; norm_num
  have hg : 0 < g := by dsimp [g]; norm_num
  have hgL : 0 < gL := by dsimp [gL]; norm_num
  have h_qtr : ∀ {a b : ℝ}, 1 / 2 ≤ a → 1 / 2 ≤ b → (1 : ℝ) / 4 ≤ a * b :=
    fun ha hb => by nlinarith
  have hpos_graph : ∀ (z : Fin 7 → ℝ), (∀ j, 0 ≤ z j ∧ z j < 1) →
      ∀ i, 0 ≤ threeChartPlinkoGraph.signedSum z i := by
    intro z hz i
    have hz0 : ∀ j, 0 ≤ z j := fun j => (hz j).1
    fin_cases i <;>
      simp only [threeChartPlinkoGraph, OneLawHypergraph.signedSum, OneLawTerm.evalProd,
        TermSign.toReal, List.map, List.prod_cons, List.prod_nil, mul_one, one_mul,
        Nat.cast_ofNat, List.sum_cons, List.sum_nil, add_zero]
    · exact le_rfl
    · exact add_nonneg (mul_nonneg (by norm_num) (hz0 _)) (mul_nonneg (by norm_num) (mul_self_nonneg _))
    · exact le_rfl
    · exact add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (hz0 _) (hz0 _)))
        (mul_nonneg (by norm_num) (mul_self_nonneg _))
    · exact le_rfl
    · exact mul_nonneg (by norm_num) (mul_self_nonneg _)
    · exact mul_nonneg (by norm_num) (mul_nonneg (hz0 _) (hz0 _))
  have huFull0 : ∀ t i, 0 ≤ uFull t i := by
    intro t i; dsimp only [uFull]; split_ifs <;> norm_num
  have hzFull0 : ∀ t i, 0 ≤ ol1Iter g gL tau threeChartPlinkoGraph uFull z0 t i := fun t i =>
    (plinko_positiveCone_allTime_invariance g gL tau hg.le hgL htau
      threeChartPlinkoGraph hpos_graph uFull huFull0 t i).1
  -- Helper: sensory pulse u = 1 on empty-incoming port steps >= 1/2
  have h_sens1 : ∀ (u : Fin 7 → ℝ) (z : Fin 7 → ℝ) (idx : Fin 7),
      idx.val = 0 ∨ idx.val = 2 ∨ idx.val = 4 → u idx = 1 →
      1 / 2 ≤ ol1Step g gL tau threeChartPlinkoGraph u z idx := by
    intro u z idx hidx hu1
    have hinc : threeChartPlinkoGraph.incoming idx = [] := by
      rcases hidx with h0 | h2 | h4
      · simp [threeChartPlinkoGraph, h0]
      · simp [threeChartPlinkoGraph, h2]
      · simp [threeChartPlinkoGraph, h4]
    unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    rw [hinc, hu1]
    simp only [List.map_nil, List.sum_nil, mul_zero, add_zero, abs_one]
    dsimp [g, gL, tau]
    unfold shrinkTau
    rw [if_pos (by norm_num)]
    norm_num
  -- Helper: once a sum S >= 2 enters an all-positive firewalled coordinate, step >= 1/2
  have h_step_ge_half : ∀ (S : ℝ), 2 ≤ S →
      1 / 2 ≤ shrinkTau tau ((g * S) / (gL + g * S)) := by
    intro S hS2
    have htarg : 1 / 2 + tau < (g * S) / (gL + g * S) := by
      dsimp [g, gL, tau]
      rw [lt_div_iff₀ (by linarith)]
      linarith
    unfold shrinkTau
    rw [if_pos (by linarith)]
    linarith
  -- 1. Live trajectory lower bounds across t = 1..6:
  have hF1_A : 1 / 2 ≤ ol1Iter g gL tau threeChartPlinkoGraph uFull z0 1 cA :=
    h_sens1 (uFull 0) z0 cA (Or.inl rfl) (by simp [uFull, cA])
  have h_pB_from : ∀ (t : ℕ) (z : Fin 7 → ℝ),
      uFull t cPB = 0 → 0 ≤ z cA → 0 ≤ z cPB → 2 ≤ 8 * z cA + 8 * (z cPB * z cPB) →
      1 / 2 ≤ ol1Step g gL tau threeChartPlinkoGraph (uFull t) z cPB := by
    intro t z hu0 hA0 hp0 hS2
    unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp only [threeChartPlinkoGraph, cPB, hu0, abs_zero, zero_add, OneLawTerm.evalProd,
      TermSign.toReal, List.map, List.prod_cons, List.prod_nil, mul_one, List.sum_cons, List.sum_nil, add_zero]
    change 1 / 2 ≤ shrinkTau tau
      ((g * (1 * 8 * z cA + 1 * 8 * (z cPB * z cPB))) /
       (gL + g * (8 * |z cA| + 8 * |z cPB * z cPB|)))
    rw [abs_of_nonneg hA0, abs_of_nonneg (mul_nonneg hp0 hp0)]
    have hrew : 1 * 8 * z cA + 1 * 8 * (z cPB * z cPB) = 8 * z cA + 8 * (z cPB * z cPB) := by ring
    rw [hrew]
    exact h_step_ge_half _ hS2
  have h_pC_from : ∀ (t : ℕ) (z : Fin 7 → ℝ),
      uFull t cPC = 0 → 0 ≤ z cB → 0 ≤ z cPB → 0 ≤ z cPC →
      2 ≤ 8 * (z cB * z cPB) + 8 * (z cPC * z cPC) →
      1 / 2 ≤ ol1Step g gL tau threeChartPlinkoGraph (uFull t) z cPC := by
    intro t z hu0 hB0 hpB0 hpC0 hS2
    unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp only [threeChartPlinkoGraph, cPC, hu0, abs_zero, zero_add, OneLawTerm.evalProd,
      TermSign.toReal, List.map, List.prod_cons, List.prod_nil, mul_one, List.sum_cons, List.sum_nil, add_zero]
    change 1 / 2 ≤ shrinkTau tau
      ((g * (1 * 8 * (z cB * z cPB) + 1 * 8 * (z cPC * z cPC))) /
       (gL + g * (8 * |z cB * z cPB| + 8 * |z cPC * z cPC|)))
    rw [abs_of_nonneg (mul_nonneg hB0 hpB0), abs_of_nonneg (mul_nonneg hpC0 hpC0)]
    have hrew : 1 * 8 * (z cB * z cPB) + 1 * 8 * (z cPC * z cPC) =
        8 * (z cB * z cPB) + 8 * (z cPC * z cPC) := by ring
    rw [hrew]
    exact h_step_ge_half _ hS2
  have hF2_pB : 1 / 2 ≤ ol1Iter g gL tau threeChartPlinkoGraph uFull z0 2 cPB := by
    apply h_pB_from 1 _ (by simp [uFull, cA, cB, cC, cPB]) (hzFull0 1 cA) (hzFull0 1 cPB)
    calc (2 : ℝ) ≤ 8 * ((1 : ℝ) / 2) + 0 := by norm_num
      _ ≤ 8 * ol1Iter g gL tau threeChartPlinkoGraph uFull z0 1 cA +
          8 * (ol1Iter g gL tau threeChartPlinkoGraph uFull z0 1 cPB *
               ol1Iter g gL tau threeChartPlinkoGraph uFull z0 1 cPB) :=
        add_le_add (mul_le_mul_of_nonneg_left hF1_A (by norm_num))
          (mul_nonneg (by norm_num) (mul_self_nonneg _))
  have hF3_pB : 1 / 2 ≤ ol1Iter g gL tau threeChartPlinkoGraph uFull z0 3 cPB := by
    apply h_pB_from 2 _ (by simp [uFull, cA, cB, cC, cPB]) (hzFull0 2 cA) (hzFull0 2 cPB)
    calc (2 : ℝ) ≤ 0 + 8 * ((1 : ℝ) / 4) := by norm_num
      _ ≤ 8 * ol1Iter g gL tau threeChartPlinkoGraph uFull z0 2 cA +
          8 * (ol1Iter g gL tau threeChartPlinkoGraph uFull z0 2 cPB *
               ol1Iter g gL tau threeChartPlinkoGraph uFull z0 2 cPB) :=
        add_le_add (mul_nonneg (by norm_num) (hzFull0 2 cA))
          (mul_le_mul_of_nonneg_left (h_qtr hF2_pB hF2_pB) (by norm_num))
  have hF3_B : 1 / 2 ≤ ol1Iter g gL tau threeChartPlinkoGraph uFull z0 3 cB :=
    h_sens1 (uFull 2) _ cB (Or.inr (Or.inl rfl)) (by simp [uFull, cA, cB])
  have hF4_pC : 1 / 2 ≤ ol1Iter g gL tau threeChartPlinkoGraph uFull z0 4 cPC := by
    apply h_pC_from 3 _ (by simp [uFull, cA, cB, cC, cPC])
      (hzFull0 3 cB) (hzFull0 3 cPB) (hzFull0 3 cPC)
    calc (2 : ℝ) ≤ 8 * ((1 : ℝ) / 4) + 0 := by norm_num
      _ ≤ 8 * (ol1Iter g gL tau threeChartPlinkoGraph uFull z0 3 cB *
               ol1Iter g gL tau threeChartPlinkoGraph uFull z0 3 cPB) +
          8 * (ol1Iter g gL tau threeChartPlinkoGraph uFull z0 3 cPC *
               ol1Iter g gL tau threeChartPlinkoGraph uFull z0 3 cPC) :=
        add_le_add (mul_le_mul_of_nonneg_left (h_qtr hF3_B hF3_pB) (by norm_num))
          (mul_nonneg (by norm_num) (mul_self_nonneg _))
  have hF5_pC : 1 / 2 ≤ ol1Iter g gL tau threeChartPlinkoGraph uFull z0 5 cPC := by
    apply h_pC_from 4 _ (by simp [uFull, cA, cB, cC, cPC])
      (hzFull0 4 cB) (hzFull0 4 cPB) (hzFull0 4 cPC)
    calc (2 : ℝ) ≤ 0 + 8 * ((1 : ℝ) / 4) := by norm_num
      _ ≤ 8 * (ol1Iter g gL tau threeChartPlinkoGraph uFull z0 4 cB *
               ol1Iter g gL tau threeChartPlinkoGraph uFull z0 4 cPB) +
          8 * (ol1Iter g gL tau threeChartPlinkoGraph uFull z0 4 cPC *
               ol1Iter g gL tau threeChartPlinkoGraph uFull z0 4 cPC) :=
        add_le_add (mul_nonneg (by norm_num) (mul_nonneg (hzFull0 4 cB) (hzFull0 4 cPB)))
          (mul_le_mul_of_nonneg_left (h_qtr hF4_pC hF4_pC) (by norm_num))
  have hF5_C : 1 / 2 ≤ ol1Iter g gL tau threeChartPlinkoGraph uFull z0 5 cC :=
    h_sens1 (uFull 4) _ cC (Or.inr (Or.inr rfl)) (by simp [uFull, cA, cB, cC])
  have hAct_pos : 0 < ol1Iter g gL tau threeChartPlinkoGraph uFull z0 6 cAct := by
    set z5 := ol1Iter g gL tau threeChartPlinkoGraph uFull z0 5
    change 0 < ol1Step g gL tau threeChartPlinkoGraph (uFull 5) z5 cAct
    have hu5 : uFull 5 cAct = 0 := by simp [uFull, cA, cB, cC, cAct]
    unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp only [threeChartPlinkoGraph, cAct, hu5, abs_zero, zero_add, OneLawTerm.evalProd,
      TermSign.toReal, List.map, List.prod_cons, List.prod_nil, mul_one, List.sum_cons, List.sum_nil, add_zero]
    change 0 < shrinkTau tau
      ((g * (1 * 8 * (z5 cC * z5 cPC))) / (gL + g * (8 * |z5 cC * z5 cPC|)))
    have hCpC : (1 : ℝ) / 4 ≤ z5 cC * z5 cPC := h_qtr hF5_C hF5_pC
    rw [abs_of_nonneg (by linarith)]
    have hrew : 1 * 8 * (z5 cC * z5 cPC) = 8 * (z5 cC * z5 cPC) := by ring
    rw [hrew]
    have hS2 : (2 : ℝ) ≤ 8 * (z5 cC * z5 cPC) :=
      calc (2 : ℝ) = 8 * ((1 : ℝ) / 4) := by norm_num
        _ ≤ 8 * (z5 cC * z5 cPC) := mul_le_mul_of_nonneg_left hCpC (by norm_num)
    have hhalf := h_step_ge_half (8 * (z5 cC * z5 cPC)) hS2
    linarith
  -- 2. Without Pulse A (`uNoA`): `{0, 1, 3, 6}` stay identically `0` for all `t`:
  have hNoA_all : ∀ t : ℕ,
      let zt := ol1Iter g gL tau threeChartPlinkoGraph uNoA z0 t
      zt cA = 0 ∧ zt ⟨1, by decide⟩ = 0 ∧ zt ⟨3, by decide⟩ = 0 ∧ zt cAct = 0 := by
    intro t; induction t with
    | zero => exact ⟨rfl, rfl, rfl, rfl⟩
    | succ t ih =>
      rcases ih with ⟨h0, h1, h3, _⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact ol1Step_exactDarkRest_of_gatedTerms g gL tau htau threeChartPlinkoGraph (uNoA t) _ cA
          (by simp [uNoA, cA, cB, cC]) (fun e he => by simp [threeChartPlinkoGraph, cA] at he)
      · exact ol1Step_exactDarkRest_of_gatedTerms g gL tau htau threeChartPlinkoGraph (uNoA t) _ ⟨1, by decide⟩
          (by simp [uNoA, cB, cC]) (fun e he _ => by
            simp only [threeChartPlinkoGraph, List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl
            · exact ⟨cA, by decide, h0⟩
            · exact ⟨⟨1, by decide⟩, by decide, h1⟩)
      · exact ol1Step_exactDarkRest_of_gatedTerms g gL tau htau threeChartPlinkoGraph (uNoA t) _ ⟨3, by decide⟩
          (by simp [uNoA, cB, cC]) (fun e he _ => by
            simp only [threeChartPlinkoGraph, List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl
            · exact ⟨⟨1, by decide⟩, by simp, h1⟩
            · exact ⟨⟨3, by decide⟩, by simp, h3⟩)
      · exact ol1Step_exactDarkRest_of_gatedTerms g gL tau htau threeChartPlinkoGraph (uNoA t) _ cAct
          (by simp [uNoA, cB, cC, cAct]) (fun e he _ => by
            simp only [threeChartPlinkoGraph, cAct, List.mem_cons, List.not_mem_nil, or_false] at he
            subst he
            exact ⟨⟨3, by decide⟩, by simp, h3⟩)
  -- 3. Without Pulse B (`uNoB`): `{2, 3, 6}` stay identically `0` for all `t`:
  have hNoB_all : ∀ t : ℕ,
      let zt := ol1Iter g gL tau threeChartPlinkoGraph uNoB z0 t
      zt cB = 0 ∧ zt ⟨3, by decide⟩ = 0 ∧ zt cAct = 0 := by
    intro t; induction t with
    | zero => exact ⟨rfl, rfl, rfl⟩
    | succ t ih =>
      rcases ih with ⟨h2, h3, _⟩
      refine ⟨?_, ?_, ?_⟩
      · exact ol1Step_exactDarkRest_of_gatedTerms g gL tau htau threeChartPlinkoGraph (uNoB t) _ cB
          (by simp [uNoB, cA, cB, cC]) (fun e he => by simp [threeChartPlinkoGraph, cB] at he)
      · exact ol1Step_exactDarkRest_of_gatedTerms g gL tau htau threeChartPlinkoGraph (uNoB t) _ ⟨3, by decide⟩
          (by simp [uNoB, cA, cC]) (fun e he _ => by
            simp only [threeChartPlinkoGraph, List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl
            · exact ⟨cB, by decide, h2⟩
            · exact ⟨⟨3, by decide⟩, by decide, h3⟩)
      · exact ol1Step_exactDarkRest_of_gatedTerms g gL tau htau threeChartPlinkoGraph (uNoB t) _ cAct
          (by simp [uNoB, cA, cC, cAct]) (fun e he _ => by
            simp only [threeChartPlinkoGraph, cAct, List.mem_cons, List.not_mem_nil, or_false] at he
            subst he
            exact ⟨⟨3, by decide⟩, by simp, h3⟩)
  -- 4. Bystander peg (`cIdle = 5`) never enters `{0, 1, 2, 3, 4, 6}`:
  have hIdle_inv : ∀ (t : ℕ) (i : Fin 7), i ≠ cIdle →
      ol1Iter g gL tau threeChartPlinkoGraph uWithIdle z0 t i =
      ol1Iter g gL tau threeChartPlinkoGraph uFull z0 t i := by
    intro t; induction t with
    | zero => intro _ _; rfl
    | succ t ih =>
      intro i hi
      have hui : uWithIdle t i = uFull t i := by simp [uWithIdle, hi]
      have hfac_ne : ∀ e ∈ threeChartPlinkoGraph.incoming i, ∀ k ∈ e.factors, k ≠ cIdle := by
        fin_cases i <;>
          simp [threeChartPlinkoGraph, cIdle] at hi ⊢
      have hS : threeChartPlinkoGraph.signedSum (ol1Iter g gL tau threeChartPlinkoGraph uWithIdle z0 t) i =
          threeChartPlinkoGraph.signedSum (ol1Iter g gL tau threeChartPlinkoGraph uFull z0 t) i := by
        unfold OneLawHypergraph.signedSum
        congr 1
        exact List.map_congr_left fun e he => by
          rw [OneLawTerm.evalProd_congr e (fun k hk => ih k (hfac_ne e he k hk))]
      have hD : threeChartPlinkoGraph.denomSum (ol1Iter g gL tau threeChartPlinkoGraph uWithIdle z0 t) i =
          threeChartPlinkoGraph.denomSum (ol1Iter g gL tau threeChartPlinkoGraph uFull z0 t) i := by
        unfold OneLawHypergraph.denomSum
        congr 1
        exact List.map_congr_left fun e he => by
          rw [OneLawTerm.evalProd_congr e (fun k hk => ih k (hfac_ne e he k hk))]
      change ol1Step g gL tau threeChartPlinkoGraph (uWithIdle t) _ i =
        ol1Step g gL tau threeChartPlinkoGraph (uFull t) _ i
      unfold ol1Step ol1Target
      rw [hui, hS, hD]
  exact ⟨hAct_pos, (hNoA_all 6).2.2.2, (hNoB_all 6).2.2, hIdle_inv 6 cAct (by decide)⟩

/-- **Zero-Tag Two-Tier Elastic Relaxation vs. Salience-Snowballed Structural Lock (`PL7`):**
At `g = 11/32, gL = 1/2`:
1. Subcritical `m = 5 < 64/11` elastic warmth `w > 0` strictly contracts in one quiet step;
2. A sub-rim nudge `p = 1/5` on a stiff structural peg (`m = 8, D0 = 9/20`) strictly contracts
   below `1/5`;
3. Once consequence-snowballed salience pushes `p` onto `[1/2, 1)`, `p = 1/2` steps strictly back
   into `[1/2, 1)` for all `0 ≤ τ ≤ 1/1000`. -/
theorem plinko_zeroTag_elasticRelaxation_vs_salienceLock
    (g gL tau w : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau : 0 ≤ tau) (htau_small : tau ≤ 1 / 1000) (hw : 0 < w) :
    shrinkTau tau ((g * (5 * w ^ 2)) / (gL + g * (5 * w ^ 2))) < w ∧
    shrinkTau tau ((g * (8 * ((1 : ℝ) / 5) ^ 2)) / (gL + g * (8 * ((1 : ℝ) / 5) ^ 2 + 9 / 20))) <
      (1 : ℝ) / 5 ∧
    (1 : ℝ) / 2 ≤
      shrinkTau tau ((g * (8 * ((1 : ℝ) / 2) ^ 2)) / (gL + g * (8 * ((1 : ℝ) / 2) ^ 2 + 9 / 20))) := by
  subst hg hgL
  refine ⟨?_, ?_, ?_⟩
  · have hsq : 0 < w ^ 2 := sq_pos_of_pos hw
    have hden5 : 0 < (1 : ℝ) / 2 + (11 / 32) * (5 * w ^ 2) := by linarith
    have hy0 : 0 ≤ ((11 : ℝ) / 32 * (5 * w ^ 2)) / ((1 : ℝ) / 2 + (11 / 32) * (5 * w ^ 2)) :=
      div_nonneg (by linarith) hden5.le
    have hlt5 : ((11 : ℝ) / 32 * (5 * w ^ 2)) / ((1 : ℝ) / 2 + (11 / 32) * (5 * w ^ 2)) < w := by
      rw [div_lt_iff₀ hden5]
      have hwh : 0 ≤ (w - 1 / 2) ^ 2 := sq_nonneg (w - 1 / 2)
      nlinarith
    exact (shrinkTau_le_self_of_nonneg htau hy0).trans_lt hlt5
  · have htarg1 : ((11 : ℝ) / 32 * (8 * ((1 : ℝ) / 5) ^ 2)) /
        ((1 : ℝ) / 2 + (11 / 32) * (8 * ((1 : ℝ) / 5) ^ 2 + 9 / 20)) = 352 / 2447 := by norm_num
    rw [htarg1]
    have hsub : shrinkTau tau (352 / 2447) ≤ (352 : ℝ) / 2447 :=
      shrinkTau_le_self_of_nonneg htau (by norm_num)
    have hrat1 : (352 : ℝ) / 2447 < 1 / 5 := by norm_num
    linarith
  · have htarg2 : ((11 : ℝ) / 32 * (8 * ((1 : ℝ) / 2) ^ 2)) /
        ((1 : ℝ) / 2 + (11 / 32) * (8 * ((1 : ℝ) / 2) ^ 2 + 9 / 20)) = 440 / 859 := by norm_num
    rw [htarg2]
    have hrat2 : (1 : ℝ) / 2 + 1 / 1000 < 440 / 859 := by norm_num
    unfold shrinkTau
    rw [if_pos (by linarith)]
    linarith

/-! ## §5. Backward Input-Preimage Constraint Tubes & `[0, 1)` Peg Change-of-Mind Partitions -/

/-- Exact threshold inversion across `shrinkTau`: for `0 ≤ tau` and `0 < theta`,
`theta ≤ shrinkTau tau y` holds if and only if `theta + tau ≤ y`. -/
lemma le_shrinkTau_iff_add_le {tau theta y : ℝ} (_htau : 0 ≤ tau) (htheta : 0 < theta) :
    theta ≤ shrinkTau tau y ↔ theta + tau ≤ y := by
  constructor
  · unfold shrinkTau
    split_ifs <;> intro h <;> linarith
  · intro h
    unfold shrinkTau
    rw [if_pos (by linarith)]
    linarith

/-- **Single-Step Threshold Preimage Half-Space Equivalence (`PL8a`):**
For `g ≥ 0, gL > 0, τ ≥ 0, θ > 0`, and non-negative boundary drive `u_i ≥ 0` and denominator `D ≥ 0`,
crossing `θ` after `shrinkTau` and divisive normalization is equivalent to an exact linear half-space
inequality in `(u_i, S, D)` (and specializations directly to `ol1Step g gL tau G u z i`). -/
theorem plinko_stepThreshold_preimageHalfspace_iff {N : ℕ}
    (g gL tau theta u_i S D : ℝ)
    (hg0 : 0 ≤ g) (hgL : 0 < gL) (htau : 0 ≤ tau) (htheta : 0 < theta)
    (hu0 : 0 ≤ u_i) (hD0 : 0 ≤ D)
    (G : OneLawHypergraph N) (u : Fin N → ℝ) (z : Fin N → ℝ) (i : Fin N)
    (hui0 : 0 ≤ u i) :
    (theta ≤ shrinkTau tau ((u_i + g * S) / (gL + |u_i| + g * D)) ↔
      (theta + tau) * (gL + u_i) ≤ u_i + g * S - (theta + tau) * g * D) ∧
    (theta ≤ ol1Step g gL tau G u z i ↔
      (theta + tau) * (gL + u i) ≤
        u i + g * G.signedSum z i - (theta + tau) * g * G.denomSum z i) := by
  have hhalf : ∀ (u0 s0 d0 : ℝ), 0 ≤ u0 → 0 ≤ d0 →
      (theta ≤ shrinkTau tau ((u0 + g * s0) / (gL + |u0| + g * d0)) ↔
        (theta + tau) * (gL + u0) ≤ u0 + g * s0 - (theta + tau) * g * d0) := by
    intro u0 s0 d0 hu_nn hd_nn
    have hden : 0 < gL + u0 + g * d0 := by
      have hgd : 0 ≤ g * d0 := mul_nonneg hg0 hd_nn
      linarith
    rw [le_shrinkTau_iff_add_le htau htheta, abs_of_nonneg hu_nn, le_div_iff₀ hden]
    constructor <;> intro h <;> linarith
  exact ⟨hhalf u_i S D hu0 hD0, hhalf (u i) (G.signedSum z i) (G.denomSum z i) hui0 (denomSum_nonneg G z i)⟩

/-- **Backward Input-Preimage Constraint Tightness — Conjunctive Floor, Veto Ceiling & `[0, 1]` Invariance Tube (`PL8b`):**
For `g > 0, gL > 0, τ ≥ 0, θ > 0` with `θ + τ < 1`:
1. *Tight Conjunctive Predicate Floor:* An `Order-2` gate `m * xa * xb` (`m > 0, xa > 0, xb ≥ 0`) crosses `θ`
   iff `xb ≥ ((θ + τ) * gL) / (g * m * (1 - (θ + τ)) * xa)`.
2. *Divisive Veto Upper Ceiling:* Under baseline drive `S0 ≥ 0` and denominator `D_base + mv * xv`
   (`D_base ≥ 0, mv > 0, xv ≥ 0`), output crosses `θ` iff
   `xv ≤ (g * S0 - (θ + τ) * (gL + g * D_base)) / ((θ + τ) * g * mv)`.
3. *Full `[0, 1]` Unconstrained Invariance Tube:* Whenever `(θ + τ) * (gL + g * (D_base + mv)) ≤ g * S0`,
   the threshold `θ` is cleared across **all** `x_inv ∈ [0, 1]` (`width = 1`, `0%` input constraint). -/
theorem plinko_inputPreimage_conjunctiveTight_vs_invarianceTube
    (g gL tau theta m xa xb S0 D_base mv xv : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (htheta : 0 < theta)
    (hrho1 : theta + tau < 1)
    (hm : 0 < m) (hxa : 0 < xa) (hxb : 0 ≤ xb)
    (hDbase : 0 ≤ D_base) (hmv : 0 < mv) (hxv : 0 ≤ xv) :
    (theta ≤ shrinkTau tau ((g * (m * xa * xb)) / (gL + g * (m * xa * xb))) ↔
      ((theta + tau) * gL) / (g * m * (1 - (theta + tau)) * xa) ≤ xb) ∧
    (theta ≤ shrinkTau tau ((g * S0) / (gL + g * (D_base + mv * xv))) ↔
      xv ≤ (g * S0 - (theta + tau) * (gL + g * D_base)) / ((theta + tau) * g * mv)) ∧
    ((theta + tau) * (gL + g * (D_base + mv)) ≤ g * S0 →
      ∀ x_inv : ℝ, 0 ≤ x_inv → x_inv ≤ 1 →
        theta ≤ shrinkTau tau ((g * S0) / (gL + g * (D_base + mv * x_inv)))) := by
  have h1mr : 0 < 1 - (theta + tau) := by linarith
  have hrho_pos : 0 < theta + tau := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have hprod_nn : 0 ≤ m * xa * xb := mul_nonneg (mul_nonneg hm.le hxa.le) hxb
    have hden1 : 0 < gL + g * (m * xa * xb) := by
      have hgp : 0 ≤ g * (m * xa * xb) := mul_nonneg hg.le hprod_nn
      linarith
    have hden2 : 0 < g * m * (1 - (theta + tau)) * xa :=
      mul_pos (mul_pos (mul_pos hg hm) h1mr) hxa
    rw [le_shrinkTau_iff_add_le htau htheta, le_div_iff₀ hden1, div_le_iff₀ hden2]
    have hid1 : g * (m * xa * xb) - (theta + tau) * (gL + g * (m * xa * xb)) =
        xb * (g * m * (1 - (theta + tau)) * xa) - (theta + tau) * gL := by ring
    constructor <;> intro h <;> linarith
  · have hden_v1 : 0 < gL + g * (D_base + mv * xv) := by
      have hmvx : 0 ≤ mv * xv := mul_nonneg hmv.le hxv
      have hgd : 0 ≤ g * (D_base + mv * xv) := mul_nonneg hg.le (add_nonneg hDbase hmvx)
      linarith
    have hden_v2 : 0 < (theta + tau) * g * mv := mul_pos (mul_pos hrho_pos hg) hmv
    rw [le_shrinkTau_iff_add_le htau htheta, le_div_iff₀ hden_v1, le_div_iff₀ hden_v2]
    have hid2 : g * S0 - (theta + tau) * (gL + g * (D_base + mv * xv)) =
        (g * S0 - (theta + tau) * (gL + g * D_base)) - xv * ((theta + tau) * g * mv) := by ring
    constructor <;> intro h <;> linarith
  · intro hmargin x_inv hx0 hx1
    have hmv_le : mv * x_inv ≤ mv := by nlinarith
    have hden_inv : 0 < gL + g * (D_base + mv * x_inv) := by
      have hmx0 : 0 ≤ mv * x_inv := mul_nonneg hmv.le hx0
      have hgd : 0 ≤ g * (D_base + mv * x_inv) := mul_nonneg hg.le (add_nonneg hDbase hmx0)
      linarith
    rw [le_shrinkTau_iff_add_le htau htheta, le_div_iff₀ hden_inv]
    have hstep_le : (theta + tau) * (gL + g * (D_base + mv * x_inv)) ≤
        (theta + tau) * (gL + g * (D_base + mv)) := by
      have hg_le : g * (D_base + mv * x_inv) ≤ g * (D_base + mv) :=
        mul_le_mul_of_nonneg_left (by linarith) hg.le
      exact mul_le_mul_of_nonneg_left (by linarith) hrho_pos.le
    exact hstep_le.trans hmargin

/-- **`[0, 1)` Peg Change-of-Mind Tipping Partition on Conservative Plinko Forks (`PL9`):**
Because `[0, 1)` is the exhaustive physical state space of every holding peg `p` (`PL2`), sweeping
`p ∈ [0, 1)` across a conservative Plinko fork (`S_R = D_R = m x p`; `S_L = m x (1 - p), D_L = m x (1 + p)`)
partitions the unit interval by two exact rational tipping points:
- Deflected action `R` fires (`≥ θ`) iff `p ≥ p_R* = ((θ + τ) gL) / (g m x (1 - (θ + τ)))`,
- Default action `L` fires (`≥ θ`) iff `p ≤ p_L* = (g m x (1 - (θ + τ)) - (θ + τ) gL) / (g m x (1 + (θ + τ)))`.
At canonical One-Law constants (`g = 11/32, gL = 1/2, τ = 0, θ = 1/5, m = 8`):
- Weak carrier `x = 1/10` yields `(p_L*, p_R*) = (4/11, 5/11)` with exact hesitation dead-zone `(4/11, 5/11)`;
- Strong carrier `x = 1/2` yields `(p_R*, p_L*) = (1/11, 20/33)` with exact simultaneous chord `[1/11, 20/33]`. -/
theorem plinko_pegChangeOfMind_exactTippingPartition_on_unitInterval
    (g gL tau theta m x p : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (htheta : 0 < theta)
    (hrho1 : theta + tau < 1)
    (hm : 0 < m) (hx : 0 < x) (hp0 : 0 ≤ p) :
    (theta ≤ shrinkTau tau ((g * (m * x * p)) / (gL + g * (m * x * p))) ↔
      ((theta + tau) * gL) / (g * m * x * (1 - (theta + tau))) ≤ p) ∧
    (theta ≤ shrinkTau tau ((g * (m * x * (1 - p))) / (gL + g * (m * x * (1 + p)))) ↔
      p ≤ (g * m * x * (1 - (theta + tau)) - (theta + tau) * gL) /
        (g * m * x * (1 + (theta + tau)))) ∧
    ((((1 : ℝ) / 5) * (1 / 2)) / ((11 / 32) * 8 * (1 / 10) * (1 - 1 / 5)) = 5 / 11 ∧
      ((11 : ℝ) / 32 * 8 * (1 / 10) * (1 - 1 / 5) - (1 / 5) * (1 / 2)) /
        ((11 / 32) * 8 * (1 / 10) * (1 + 1 / 5)) = 4 / 11 ∧
      (((1 : ℝ) / 5) * (1 / 2)) / ((11 / 32) * 8 * (1 / 2) * (1 - 1 / 5)) = 1 / 11 ∧
      ((11 : ℝ) / 32 * 8 * (1 / 2) * (1 - 1 / 5) - (1 / 5) * (1 / 2)) /
        ((11 / 32) * 8 * (1 / 2) * (1 + 1 / 5)) = 20 / 33) := by
  have h1mr : 0 < 1 - (theta + tau) := by linarith
  have h1pr : 0 < 1 + (theta + tau) := by linarith
  have hgm_x : 0 < g * m * x := mul_pos (mul_pos hg hm) hx
  refine ⟨?_, ?_, by norm_num⟩
  · have hmxp : 0 ≤ m * x * p := mul_nonneg (mul_pos hm hx).le hp0
    have hdenR1 : 0 < gL + g * (m * x * p) := by
      have hgp : 0 ≤ g * (m * x * p) := mul_nonneg hg.le hmxp
      linarith
    have hdenR2 : 0 < g * m * x * (1 - (theta + tau)) := mul_pos hgm_x h1mr
    rw [le_shrinkTau_iff_add_le htau htheta, le_div_iff₀ hdenR1, div_le_iff₀ hdenR2]
    have hidR : g * (m * x * p) - (theta + tau) * (gL + g * (m * x * p)) =
        p * (g * m * x * (1 - (theta + tau))) - (theta + tau) * gL := by ring
    constructor <;> intro h <;> linarith
  · have hmx1p : 0 ≤ m * x * (1 + p) := mul_nonneg (mul_pos hm hx).le (by linarith)
    have hdenL1 : 0 < gL + g * (m * x * (1 + p)) := by
      have hgp : 0 ≤ g * (m * x * (1 + p)) := mul_nonneg hg.le hmx1p
      linarith
    have hdenL2 : 0 < g * m * x * (1 + (theta + tau)) := mul_pos hgm_x h1pr
    rw [le_shrinkTau_iff_add_le htau htheta, le_div_iff₀ hdenL1, le_div_iff₀ hdenL2]
    have hidL : g * (m * x * (1 - p)) - (theta + tau) * (gL + g * (m * x * (1 + p))) =
        (g * m * x * (1 - (theta + tau)) - (theta + tau) * gL) -
          p * (g * m * x * (1 + (theta + tau))) := by ring
    constructor <;> intro h <;> linarith

/-! ## §6. Universal Transition-Work Thermodynamics, Zero-Rest Worn Terrain & No-Free-Sleep-Reset -/

/-- Universal label-free internal transition-work functional over non-sensory internal coordinates `I`:
sums mechanical displacement `|zNext i - z i|` identically across kinetic pulses and terrain pegs. -/
def internalTransitionWork {N : ℕ} (I : Finset (Fin N)) (z zNext : Fin N → ℝ) : ℝ :=
  ∑ i ∈ I, |zNext i - z i|

/-- **Worn-Terrain Equilibrium Zero-Work Law (`PL10a`):**
Internal transition work `internalTransitionWork I z (ol1Step g gL tau G u z)` is globally non-negative
and vanishes if and only if every internal coordinate `i ∈ I` sits at local equilibrium
(`ol1Step g gL tau G u z i = z i`). Consequently, both unrecruited dormant reserve (`z_i = 0`) and
settled lifelong facilitation/inhibition terrain pegs (`z_i = z_i* > 0`) pay exact `0` resting cost. -/
theorem plinko_wornTerrain_equilibrium_zeroTransitionWork {N : ℕ}
    (I : Finset (Fin N)) (g gL tau : ℝ) (G : OneLawHypergraph N) (u z : Fin N → ℝ) :
    0 ≤ internalTransitionWork I z (ol1Step g gL tau G u z) ∧
    (internalTransitionWork I z (ol1Step g gL tau G u z) = 0 ↔
      ∀ i ∈ I, ol1Step g gL tau G u z i = z i) := by
  unfold internalTransitionWork
  refine ⟨Finset.sum_nonneg (fun i _ => abs_nonneg _), ?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg _)]
  constructor
  · intro h i hi
    exact sub_eq_zero.mp (abs_eq_zero.mp (h i hi))
  · intro h i hi
    rw [h i hi, sub_self, abs_zero]

/-- Multi-step coordinate displacement bound: shifting any internal coordinate `p ∈ I` from `z t0 p`
to `z (t0 + k) p` across `k` steps requires cumulative internal transition work at least
`|z (t0 + k) p - z t0 p|`. -/
lemma coordShift_le_cumulativeInternalWork {N : ℕ}
    (I : Finset (Fin N)) (p : Fin N) (hp : p ∈ I)
    (t0 k : ℕ) (z : ℕ → Fin N → ℝ) :
    |z (t0 + k) p - z t0 p| ≤
      ∑ t ∈ Finset.range k, internalTransitionWork I (z (t0 + t)) (z (t0 + t + 1)) := by
  induction k with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hstep : |z (t0 + m + 1) p - z (t0 + m) p| ≤
        internalTransitionWork I (z (t0 + m)) (z (t0 + m + 1)) := by
      unfold internalTransitionWork
      exact Finset.single_le_sum (f := fun i => |z (t0 + m + 1) i - z (t0 + m) i|)
        (fun i _ => abs_nonneg _) hp
    have htri : |z (t0 + (m + 1)) p - z t0 p| ≤
        |z (t0 + m) p - z t0 p| + |z (t0 + m + 1) p - z (t0 + m) p| := by
      have hidx : t0 + (m + 1) = t0 + m + 1 := by omega
      rw [hidx]
      have heq : z (t0 + m + 1) p - z t0 p =
          (z (t0 + m) p - z t0 p) + (z (t0 + m + 1) p - z (t0 + m) p) := by ring
      rw [heq]
      exact abs_add_le _ _
    linarith

/-- **Terrain Modification, No-Free-Sleep-Reset & Saddle-Oscillation Friction Law (`PL10b`):**
1. *Bidirectional Carve + Sleep-Washout Cost (`0` Free Sleep Reset):* Deforming peg `p ∈ I` from `z(0)_p`
   to `z(T1)_p` during waking (`0..T1`) and then modifying/washing it to `z(T1+T2)_p` during sleep
   (`T1..T1+T2`) costs cumulative internal transition work at least
   `|z(T1)_p - z(0)_p| + |z(T1+T2)_p - z(T1)_p|` (strictly `> 0` whenever `z(T1)_p ≠ z(0)_p`, even if
   sleep restores `z(T1+T2)_p = z(0)_p = 0`).
2. *Competing-Pulse Saddle Oscillation Burn:* Any `T1`-step standoff where peg/basin `p ∈ I` oscillates
   by at least `δ` per step (`δ ≤ |z(t+1)_p - z(t)_p|`) burns at least `T1 * δ` cumulative internal work
   even when net displacement vanishes (`z(T1)_p = z(0)_p`). -/
theorem plinko_terrainModification_and_sleepWashout_noFreeReset {N : ℕ}
    (I : Finset (Fin N)) (p : Fin N) (hp : p ∈ I)
    (T1 T2 : ℕ) (z : ℕ → Fin N → ℝ) (delta : ℝ)
    (hosc : ∀ t ∈ Finset.range T1, delta ≤ |z (t + 1) p - z t p|) :
    |z T1 p - z 0 p| + |z (T1 + T2) p - z T1 p| ≤
      (∑ t ∈ Finset.range (T1 + T2), internalTransitionWork I (z t) (z (t + 1))) ∧
    (T1 : ℝ) * delta ≤
      ∑ t ∈ Finset.range T1, internalTransitionWork I (z t) (z (t + 1)) := by
  refine ⟨?_, ?_⟩
  · have h1 : |z T1 p - z 0 p| ≤
        ∑ t ∈ Finset.range T1, internalTransitionWork I (z t) (z (t + 1)) := by
      simpa using coordShift_le_cumulativeInternalWork I p hp 0 T1 z
    have h2 : |z (T1 + T2) p - z T1 p| ≤
        ∑ t ∈ Finset.range T2, internalTransitionWork I (z (T1 + t)) (z (T1 + t + 1)) :=
      coordShift_le_cumulativeInternalWork I p hp T1 T2 z
    rw [Finset.sum_range_add]
    have h2eq : (∑ t ∈ Finset.range T2, internalTransitionWork I (z (T1 + t)) (z (T1 + t + 1))) =
        ∑ t ∈ Finset.range T2, internalTransitionWork I (z (T1 + t)) (z (T1 + t + 1)) := rfl
    linarith
  · have hterm : ∀ t ∈ Finset.range T1,
        delta ≤ internalTransitionWork I (z t) (z (t + 1)) := by
      intro t ht
      have hsingle : |z (t + 1) p - z t p| ≤ internalTransitionWork I (z t) (z (t + 1)) := by
        unfold internalTransitionWork
        exact Finset.single_le_sum (f := fun i => |z (t + 1) i - z t i|)
          (fun i _ => abs_nonneg _) hp
      exact (hosc t ht).trans hsingle
    have hsum : (∑ _t ∈ Finset.range T1, delta) ≤
        ∑ t ∈ Finset.range T1, internalTransitionWork I (z t) (z (t + 1)) :=
      Finset.sum_le_sum hterm
    simpa [Finset.sum_const, nsmul_eq_mul] using hsum

/-- **Minimum Thermodynamic Work of Changing One's Mind (`PL10c`):**
Bridges `PL9` (`plinko_pegChangeOfMind_exactTippingPartition_on_unitInterval`) and `PL10`: if peg `p ∈ I`
(`z(0)_p ≥ 0, z(T)_p ≥ 0`) flips the deflected conservative-fork decision (`≥ θ` vs. `< θ`) between step `0`
and step `T` under carrier `x > 0` and multiplicity `m > 0`, then cumulative internal transition work across
`0..T-1` is bounded below by the exact `PL9` tipping distance
`|((θ + τ) gL) / (g m x (1 - (θ + τ))) - z(0)_p|`. -/
theorem plinko_changeOfMind_minimumThermodynamicWork_bound {N : ℕ}
    (I : Finset (Fin N)) (p : Fin N) (hp : p ∈ I)
    (T : ℕ) (z : ℕ → Fin N → ℝ)
    (g gL tau theta m x : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (htheta : 0 < theta)
    (hrho1 : theta + tau < 1) (hm : 0 < m) (hx : 0 < x)
    (hp0 : 0 ≤ z 0 p) (hpT : 0 ≤ z T p)
    (hflip : (theta ≤ shrinkTau tau ((g * (m * x * z 0 p)) / (gL + g * (m * x * z 0 p)))) ↔
      ¬ (theta ≤ shrinkTau tau ((g * (m * x * z T p)) / (gL + g * (m * x * z T p))))) :
    |((theta + tau) * gL) / (g * m * x * (1 - (theta + tau))) - z 0 p| ≤
      ∑ t ∈ Finset.range T, internalTransitionWork I (z t) (z (t + 1)) := by
  set pStar : ℝ := ((theta + tau) * gL) / (g * m * x * (1 - (theta + tau)))
  have htip0 : (theta ≤ shrinkTau tau ((g * (m * x * z 0 p)) / (gL + g * (m * x * z 0 p)))) ↔
      pStar ≤ z 0 p :=
    (plinko_pegChangeOfMind_exactTippingPartition_on_unitInterval
      g gL tau theta m x (z 0 p) hg hgL htau htheta hrho1 hm hx hp0).1
  have htipT : (theta ≤ shrinkTau tau ((g * (m * x * z T p)) / (gL + g * (m * x * z T p)))) ↔
      pStar ≤ z T p :=
    (plinko_pegChangeOfMind_exactTippingPartition_on_unitInterval
      g gL tau theta m x (z T p) hg hgL htau htheta hrho1 hm hx hpT).1
  have hcross : (pStar ≤ z 0 p) ↔ ¬ (pStar ≤ z T p) := by
    rw [← htip0, ← htipT]
    exact hflip
  have hdist : |pStar - z 0 p| ≤ |z T p - z 0 p| := by
    by_cases h0 : pStar ≤ z 0 p
    · have hT : z T p < pStar := lt_of_not_ge (hcross.mp h0)
      rw [abs_of_nonpos (by linarith), abs_of_neg (by linarith)]
      linarith
    · have h0lt : z 0 p < pStar := lt_of_not_ge h0
      have hT : pStar ≤ z T p := by
        by_contra hnot
        exact h0 (hcross.mpr hnot)
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
      linarith
  have hcum : |z T p - z 0 p| ≤
      ∑ t ∈ Finset.range T, internalTransitionWork I (z t) (z (t + 1)) := by
    simpa using coordShift_le_cumulativeInternalWork I p hp 0 T z
  exact hdist.trans hcum

/-! ## §7. Intrinsic Topological Energy Conservation, Shared-Clique Memory Revision & Kinetic Pain Escape (`PL11`–`PL15`) -/

/-- **Reciprocal Sender Back-Loading & Redundant-Branch Load-Shedding Gain Boost (`PL11` / `TEC-1`):**
When an upstream coordinate (`uPos > 0`) carries reciprocal pure-denominator load `mBack > 0` from two
downstream branches `(zA, zB)` (`zA ≥ 0, zB > 0`), silencing the redundant branch (`zB ↦ 0`) strictly
boosts the upstream coordinate's divisive equilibrium, whereas zero back-loading (`mBack = 0`) leaves
the sender completely blind to redundant active fan-out. -/
theorem plinko_reciprocalBackload_loadShedding_gainBoost
    (g gL uPos dBase mBack zA zB : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (hu : 0 < uPos)
    (hd : 0 ≤ dBase) (hm : 0 < mBack) (hA : 0 ≤ zA) (hB : 0 < zB) :
    uPos / (gL + uPos + g * (dBase + mBack * zA + mBack * zB)) <
      uPos / (gL + uPos + g * (dBase + mBack * zA)) ∧
    uPos / (gL + uPos + g * (dBase + 0 * zA + 0 * zB)) =
      uPos / (gL + uPos + g * (dBase + 0 * zA)) := by
  refine ⟨?_, by ring⟩
  have hd1 : 0 < gL + uPos + g * (dBase + mBack * zA) := by positivity
  have hd2 : gL + uPos + g * (dBase + mBack * zA) <
      gL + uPos + g * (dBase + mBack * zA + mBack * zB) := by
    have hgb : 0 < g * (mBack * zB) := mul_pos hg (mul_pos hm hB)
    linarith
  exact div_lt_div_of_pos_left hu hd1 hd2

/-- **Shared-Clique `D⁰ ≥ 6/11` Memory Budget, Co-Calcification Impossibility & Opponent Erasure (`PL12` / `TEC-2`):**
At canonical `g = 11/32, gL = 1/2, τ > 0`, any pair of `m = 8` self-sustaining memory pegs `(p, q)`
sharing mutual pure-denominator incidence `mLat ≥ 2`:
1. **Cannot co-calcify on `[1/2, 1)^2`:** No dark fixed point satisfies `1/2 ≤ p < 1` and `1/2 ≤ q < 1`
   simultaneously (ruling out `GO ≈ NO-GO` perpetual latch saturation across continuous lifetimes).
2. **Opponent / Rival Erasure Above `6/11`:** Whenever competing clique load reaches `6/11 ≤ mLat * q`,
   peg `p ∈ [0, 1)` contracts strictly by at least `τ` per step (`≤ max 0 (p - τ)`), collapsing to `0`
   in finite steps. -/
theorem plinko_sharedClique_noCoCalcification_and_opponentErasure
    (g gL tau mLat p q : ℝ)
    (hg : g = 11 / 32) (hgL : gL = 1 / 2) (htau : 0 < tau) (hm : 2 ≤ mLat) :
    ¬ (1 / 2 ≤ p ∧ p < 1 ∧ 1 / 2 ≤ q ∧ q < 1 ∧
        shrinkTau tau ((g * (8 * p ^ 2)) / (gL + g * (8 * p ^ 2 + mLat * q))) = p ∧
        shrinkTau tau ((g * (8 * q ^ 2)) / (gL + g * (8 * q ^ 2 + mLat * p))) = q) ∧
    (0 ≤ p → p < 1 → 6 / 11 ≤ mLat * q →
      shrinkTau tau ((g * (8 * p ^ 2)) / (gL + g * (8 * p ^ 2 + mLat * q))) ≤ max 0 (p - tau)) := by
  have h_erase : 0 ≤ p → p < 1 → 6 / 11 ≤ mLat * q →
      shrinkTau tau ((g * (8 * p ^ 2)) / (gL + g * (8 * p ^ 2 + mLat * q))) ≤ max 0 (p - tau) := by
    intro hp0 _hp1 hload
    have hrew : gL + g * (8 * p ^ 2 + mLat * q) = gL + g * (mLat * q) + g * (8 * p ^ 2) := by ring
    rw [hrew]
    refine Arche.Calculus.CausalEmergenceAndReadout.theia_internalDisinhibition_shuntOverride_unlocksCore
      g gL tau (mLat * q) 8 p (by subst hg; norm_num) (by subst hgL; norm_num) htau.le
      (by linarith) (by norm_num) hp0 ?_
    subst hg hgL
    linarith
  refine ⟨?_, h_erase⟩
  rintro ⟨hp_lo, hp_hi, hq_lo, _hq_hi, hfp, _hfq⟩
  have hload1 : (6 : ℝ) / 11 ≤ mLat * q := by nlinarith
  have hle : p ≤ max 0 (p - tau) := by
    have hc := h_erase (by linarith) hp_hi hload1
    rwa [hfp] at hc
  rcases le_max_iff.1 hle with h0 | hpt <;> linarith

/-- **Non-Bipartite Self+Peer Overlap Eliminates Period-2 Phase Splitting in One Step (`PL13` / `TEC-3`):**
Splitting `m = 8` dyad recurrence into non-bipartite `4 a^2 + 4 b^2` overlap synchronizes arbitrary
asymmetric or anti-phase initial states `(a0, b0)` in a single synchronous step while preserving the
exact diagonal `8 y^2` consolidation equation. -/
theorem plinko_nonBipartiteOverlap_oneStepPhaseSync
    (g gL tau d0 a0 b0 : ℝ) (_hg : 0 < g) (_hgL : 0 < gL) (_hd0 : 0 ≤ d0) :
    shrinkTau tau ((g * (4 * a0 ^ 2 + 4 * b0 ^ 2)) / (gL + g * (4 * a0 ^ 2 + 4 * b0 ^ 2 + d0))) =
      shrinkTau tau ((g * (4 * b0 ^ 2 + 4 * a0 ^ 2)) / (gL + g * (4 * b0 ^ 2 + 4 * a0 ^ 2 + d0))) ∧
    ∀ y : ℝ, 4 * y ^ 2 + 4 * y ^ 2 = 8 * y ^ 2 := by
  refine ⟨?_, fun y => by ring⟩
  congr 1
  ring

/-- **`Order-3` Committed Credit Selectivity vs. `Order-2` Bystander False Latch-In (`PL14` / `TEC-4`):**
At canonical `g = 11/32, gL = 1/2, τ = 2^{-20}` under salience `zSal = 3/4`, cubic `Order-3` credit
`8 * act^2 * zSal` drives a committed winner (`aWin = 3/4`) strictly across the `1/2` saddle-latch rim
while keeping a sub-threshold bystander (`aBys = 1/4`) strictly below `1/4 < 1/2`—whereas linear
`Order-2` credit `8 * act * zSal` falsely drives the `1/4` bystander strictly above `1/2`. -/
theorem plinko_order3CommittedCredit_vs_order2BystanderFalseLatch
    (g gL tau zSal aWin aBys : ℝ)
    (hg : g = 11 / 32) (hgL : gL = 1 / 2) (htau : tau = (1 : ℝ) / 2 ^ 20)
    (hSal : zSal = 3 / 4) (hWin : aWin = 3 / 4) (hBys : aBys = 1 / 4) :
    1 / 2 < shrinkTau tau ((g * (8 * aWin ^ 2 * zSal)) / (gL + g * (8 * aWin ^ 2 * zSal))) ∧
    shrinkTau tau ((g * (8 * aBys ^ 2 * zSal)) / (gL + g * (8 * aBys ^ 2 * zSal))) < 1 / 4 ∧
    1 / 2 < shrinkTau tau ((g * (8 * aBys * zSal)) / (gL + g * (8 * aBys * zSal))) := by
  subst hg hgL htau hSal hWin hBys
  refine ⟨?_, ?_, ?_⟩
  · unfold shrinkTau
    rw [if_pos (by norm_num)]
    norm_num
  · unfold shrinkTau
    rw [if_pos (by norm_num)]
    norm_num
  · unfold shrinkTau
    rw [if_pos (by norm_num)]
    norm_num

/-- **Kinetic Pain Escape From `0x00` Stillness vs. Sedative-Only Pain Paralysis (`PL15` / `TEC-5`):**
At dead motor stillness (`z_path = 0, z_act = 0`) under positive nociceptive drive `zPain ≥ 1/4`
(`g = 11/32, gL = 1/2, τ = 2^{-20}`), pure-denominator sedative pain (`S = 0, D = 8 * zPain`) leaves
effector output identically `0`, whereas kinetic pain routing (`4 * zPain`) drives effector output
strictly above `1/4` in a single step. -/
theorem plinko_kineticPainEscape_vs_sedativeParalysis
    (g gL tau zPain : ℝ)
    (hg : g = 11 / 32) (hgL : gL = 1 / 2) (htau : tau = (1 : ℝ) / 2 ^ 20)
    (hPain : 1 / 4 ≤ zPain) :
    shrinkTau tau ((g * 0) / (gL + g * (8 * zPain))) = 0 ∧
    1 / 4 < shrinkTau tau ((g * (4 * zPain)) / (gL + g * (4 * zPain))) := by
  subst hg hgL htau
  refine ⟨?_, ?_⟩
  · have hz0 : (((11 : ℝ) / 32) * 0) / (1 / 2 + (11 / 32) * (8 * zPain)) = 0 := by simp
    rw [hz0]
    unfold shrinkTau
    norm_num
  · have hden : 0 < (1 : ℝ) / 2 + (11 / 32) * (4 * zPain) := by linarith
    have hy : (11 : ℝ) / 27 ≤ ((11 / 32) * (4 * zPain)) / (1 / 2 + (11 / 32) * (4 * zPain)) := by
      rw [le_div_iff₀ hden]
      linarith
    have hgt : (1 : ℝ) / 2 ^ 20 < ((11 / 32) * (4 * zPain)) / (1 / 2 + (11 / 32) * (4 * zPain)) := by
      linarith [show (1 : ℝ) / 2 ^ 20 < 11 / 27 by norm_num]
    unfold shrinkTau
    rw [if_pos hgt]
    linarith [show (1 : ℝ) / 4 < 11 / 27 - 1 / 2 ^ 20 by norm_num]

end Arche.Calculus.PositiveConeAndPreimage
