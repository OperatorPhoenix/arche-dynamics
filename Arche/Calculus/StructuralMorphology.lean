import Mathlib
import Arche.Core
import Arche.Calculus.SteeringFoundations1
import Arche.Calculus.SteeringFoundations3

/-!
# Structural Morphology Laws — Cross-Domain Representation Reach, Hard Expressive Obstructions, Emergent Twins & Iatrogenic Repair (`StructuralMorphologyLaws`)

Machine-checked Lean 4 capstone formalization (`0 sorry`, `0` warnings, `0` unused hypotheses,
standard axioms `[Classical.choice, Quot.sound, propext]` only) answering:
*What systems can THEIA (`OneLawHypergraph`) represent faithfully, where are its exact mathematical
boundaries, and why do distinct emergent structural morphologies exhibit distinct failure signatures
and opposite responses to mismatched interventions?*

1. **Constructive Cross-Domain Representation & Structural Lifting Laws (`§1`, `SM_01..SM_05`):**
   - `sm_cooperative_hill_and_competitive_inhibitor_positive_cone_embedding` (`SM_01`, Layer A):
     extends `r49_one_law_exact_holling_type2_type3_functional_response_isomorphism` to competitive
     enzymatic inhibition via pure `s = 0` denominator shunts (`> 3/4` free vs. `< 2/5` inhibited);
   - `sm_conserved_two_pool_simplex_complement_lifting_vs_unlifted_drift` (`SM_02`, Layer C):
     exact mass conservation `zA' + zB' = 1` and `[0, 1]` invariance under leaky complement lifting
     `yB = 1 - yA` (`r ∈ (0, 1]`), contrasted against unlifted asymmetric denominator mass loss;
   - `sm_autocatalytic_siphon_ring_dead_trap_vs_all_time_autonomy` (`SM_03`, Layer A):
     on a 3-node conjunctive metabolic/clearing/Muller cycle (`ATP / Eisenberg-Noe / C-element`),
     proves coexistence of the all-time dead siphon (`z = 0`), all-time autonomous persistence
     (`z ≥ 3/4`), and sub-separatrix trickle collapse (`< 1/5`);
   - `sm_two_timescale_slow_foundation_fast_masking_and_post_stressor_hysteresis` (`SM_04`, Layer A):
     fast consumer output stays green (`> 4/5`) while slow foundation stock erodes (`z0' < z0`),
     and once `z0 = 1/5 < 4/11`, completely removing the stressor (`z2 = 0`) still fails to halt
     collapse (`z0' < z0`, irreversible hysteretic regime shift);
   - `sm_transport_delay_lagged_brake_overshoot_vs_anticipatory_shunt_damping` (`SM_05`, Layer A):
     lagged negative feedback overshoots `> 4/5` then crashes `< 1/4`, whereas feed-forward
     anticipatory pure shunting bounds response cleanly inside `(1/2, 3/5)`.

2. **Exact Expressive Obstructions & Domain Boundaries (`§2`, `SM_06..SM_09`):**
   - `sm_symplectic_reversible_flow_obstruction_deadzone_many_to_one_collapse` (`SM_06`, Layer A):
     for every `tau > 0`, distinct positive states `0 < z1 < z2` collapse in `1` step to exact `0`,
     proving `ol1Step` is non-injective and cannot represent lossless symplectic Hamiltonian flows
     without pumped limit-cycle or dual-rail lifting;
   - `sm_pure_excitatory_positive_cone_scalar_no_period_two_oscillation` (`SM_07`, Layer C):
     every 1D purely excitatory positive-cone One-Law coordinate is order-preserving on `[0, ∞)`
     and therefore admits zero non-trivial Period-2 oscillations (`f(f(z)) = z → f(z) = z`);
   - `sm_bounded_box_extensive_ceiling_and_high_amplitude_weber_compression` (`SM_08`, Layer A/C):
     credits `ol1Step_abs_lt_one` (`|z'| < 1`) and proves asymptotic `O(1/M)` Weber compression
     `y(u2) - y(u1) ≤ (gL + 2 g D)/(gL + M + g D)` across arbitrarily large shocks `M ≤ u1 ≤ u2`;
   - `sm_arity3_single_hop_four_way_quorum_polynomial_obstruction_and_tree_rescue` (`SM_09`, Layer A/C):
     no degree-`≤ 3` single-hop numerator vanishing on partial quorum counts `{0, 1, 2, 3}` can
     ignite at `4` (`P(4) = 0`), whereas a depth-2 `OneLawHypergraph 7` relay tree achieves exact
     `0` on 3-of-4 and `> 3/5` on 4-of-4.

3. **Emergent Morphological Twins, Boundary Bifurcations & Wrong-Medicine Backfire (`§3`, `SM_10..SM_14`):**
   - `sm_cross_domain_structural_twin_all_time_trajectory_bisimulation` (`SM_10`, Layer A):
     extends `ol3_graphAutomorphism_stepEquivariance` and `r74_exact_block_lumpability_quotient_commutation_all_time`
     to two-graph cross-domain permutation bisimulation `GA ≅_π GB` across arbitrary initial states
     and all `t : ℕ`;
   - `sm_exit_permeability_open_hollowing_vs_locked_shadow_discrepancy` (`SM_11`, Layer A):
     identical overload routes into active-retention hollowing (`< 4/11`) under open exit vs.
     masked surface headcount (`> 3/4`) + internal shadow-ledger surge (`> 4/5`) under locked exit;
   - `sm_wrong_medicine_coercive_audit_collapses_open_community_vs_load_split` (`SM_12`, Layer A):
     applying locked-firm coercive KPI shunts to a strained open-exit mentor pushes retention below
     `4/11`, whereas apprenticeship load-splitting rescues capacity `> 1/2`;
   - `sm_wrong_medicine_fast_stimulus_accelerates_slow_stock_collapse_vs_restoration` (`SM_13`, Layer A):
     injecting fast-consumer stimulus onto an eroded slow foundation (`1/4 < 4/11`) accelerates
     collapse below unstimulated decay, whereas foundation seeding + moratorium lifts `> 1/2`;
   - `sm_hybrid_swarm_to_human_hub_seam_fracture_and_impedance_adapter` (`SM_14`, Layer A):
     wiring unthrottled zero-cost swarm generators directly into a human verification hub collapses
     hub capacity `< 1/3`, whereas an `Order-2` proof-carrying impedance adapter holds `> 3/4`.
-/

set_option autoImplicit false

namespace Arche.Calculus.StructuralMorphology

open Real
open Arche.Core
open Arche.Calculus.SteeringFoundations1
open Arche.Calculus.SteeringFoundations3

private lemma sm_shrinkTau_le_self_of_nonneg {tau y : ℝ}
    (htau : 0 ≤ tau) (hy : 0 ≤ y) : shrinkTau tau y ≤ y := by
  unfold shrinkTau
  split_ifs with h1 h2
  · linarith
  · linarith
  · exact hy

private lemma sm_shrinkTau_nonneg_of_nonneg {tau y : ℝ}
    (htau : 0 ≤ tau) (hy : 0 ≤ y) : 0 ≤ shrinkTau tau y := by
  unfold shrinkTau
  split_ifs with h1 h2
  · linarith
  · linarith
  · linarith

private lemma sm_shrinkTau_ge_of_add_le {tau y c : ℝ}
    (hc : 0 < c) (hle : c + tau ≤ y) : c ≤ shrinkTau tau y := by
  have hgt : tau < y := by linarith
  unfold shrinkTau
  rw [if_pos hgt]
  linarith

private lemma sm_shrinkTau_eq_zero_of_nonneg_le {tau y : ℝ}
    (hy0 : 0 ≤ y) (hyle : y ≤ tau) : shrinkTau tau y = 0 := by
  unfold shrinkTau
  have h1 : ¬ (tau < y) := not_lt.2 hyle
  have h2 : ¬ (y < -tau) := by linarith
  rw [if_neg h1, if_neg h2]

private lemma sm_shrinkTau_mono_nonneg {tau y1 y2 : ℝ}
    (htau : 0 ≤ tau) (hy1 : 0 ≤ y1) (hle : y1 ≤ y2) :
    shrinkTau tau y1 ≤ shrinkTau tau y2 := by
  unfold shrinkTau
  split_ifs with h1 h2 h3 h4 h5 h6 <;> linarith

/-! ## §1. Constructive Cross-Domain Representation & Structural Lifting Laws (`SM_01..SM_05`) -/

/-- **SM_01 (Cooperative Hill `k = 2` & Competitive Enzymatic Inhibitor Pure-Shunt Embedding — Layer A).** -/
theorem sm_cooperative_hill_and_competitive_inhibitor_positive_cone_embedding
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000) :
    let G : OneLawHypergraph 3 :=
      ⟨fun k => if k = (2 : Fin 3) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 8, [1]⟩] else []⟩
    let u : Fin 3 → ℝ := fun _ => 0
    let z_free : Fin 3 → ℝ := fun k => if k = 0 then 4 / 5 else 0
    let z_inhib : Fin 3 → ℝ := fun k => if k = 0 ∨ k = 1 then 4 / 5 else 0
    ol1Target g gL G u z_inhib 2 =
      (g * 8 * (4 / 5) ^ 2) / (gL + g * 8 * (4 / 5) ^ 2 + g * 8 * (4 / 5)) ∧
    3 / 4 < ol1Step g gL tau G u z_free 2 ∧
    ol1Step g gL tau G u z_inhib 2 < 2 / 5 := by
  dsimp only
  set G : OneLawHypergraph 3 :=
    ⟨fun k => if k = (2 : Fin 3) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 8, [1]⟩] else []⟩
  set u : Fin 3 → ℝ := fun _ => 0
  set z_free : Fin 3 → ℝ := fun k => if k = 0 then 4 / 5 else 0
  set z_inhib : Fin 3 → ℝ := fun k => if k = 0 ∨ k = 1 then 4 / 5 else 0
  have hTi_id : ol1Target g gL G u z_inhib 2 =
      (g * 8 * (4 / 5) ^ 2) / (gL + g * 8 * (4 / 5) ^ 2 + g * 8 * (4 / 5)) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_inhib, OneLawTerm.evalProd, TermSign.toReal]
    ring
  have hTf : ol1Target g gL G u z_free 2 = (88 : ℝ) / 113 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_free, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  have hTi : ol1Target g gL G u z_inhib 2 = (88 : ℝ) / 223 := by
    rw [hTi_id, hg, hgL]
    norm_num
  refine ⟨hTi_id, ?_, ?_⟩
  · unfold ol1Step
    rw [hTf]
    have hge := sm_shrinkTau_ge_of_add_le (tau := tau) (y := (88 : ℝ) / 113) (c := (77 : ℝ) / 100)
      (by norm_num) (by linarith)
    linarith
  · unfold ol1Step
    rw [hTi]
    have hle := sm_shrinkTau_le_self_of_nonneg htau0 (by norm_num : (0 : ℝ) ≤ 88 / 223)
    linarith

/-- **SM_02 (Conserved Two-Pool Simplex Complement Lifting vs. Unlifted Denominator Drift — Layer C).** -/
theorem sm_conserved_two_pool_simplex_complement_lifting_vs_unlifted_drift
    (r zA zB yA g gL S D1 D2 : ℝ)
    (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hzA : 0 ≤ zA) (hzB : 0 ≤ zB) (hz : zA + zB = 1)
    (hy0 : 0 ≤ yA) (hy1 : yA ≤ 1)
    (hg : 0 < g) (hgL : 0 < gL) (hS : 0 < S) (hD1 : 0 ≤ D1) (hD2 : D1 < D2) :
    let yB := 1 - yA
    let zA' := (1 - r) * zA + r * yA
    let zB' := (1 - r) * zB + r * yB
    zA' + zB' = 1 ∧
    0 ≤ zA' ∧
    zA' ≤ 1 ∧
    (g * S) / (gL + g * (S + D2)) + (gL + g * D1) / (gL + g * (S + D1)) < 1 := by
  dsimp only
  have h1mr : 0 ≤ 1 - r := by linarith
  have hzA_le1 : zA ≤ 1 := by linarith
  have hsum : (1 - r) * zA + r * yA + ((1 - r) * zB + r * (1 - yA)) = 1 := by
    calc (1 - r) * zA + r * yA + ((1 - r) * zB + r * (1 - yA))
        = (1 - r) * (zA + zB) + r := by ring
      _ = (1 - r) * 1 + r := by rw [hz]
      _ = 1 := by ring
  have hzA'_nn : 0 ≤ (1 - r) * zA + r * yA :=
    add_nonneg (mul_nonneg h1mr hzA) (mul_nonneg hr0.le hy0)
  have hzA'_le1 : (1 - r) * zA + r * yA ≤ 1 := by
    have h1 : (1 - r) * zA ≤ (1 - r) * 1 := mul_le_mul_of_nonneg_left hzA_le1 h1mr
    have h2 : r * yA ≤ r * 1 := mul_le_mul_of_nonneg_left hy1 hr0.le
    linarith
  have hden1 : 0 < gL + g * (S + D1) := by nlinarith
  have hden2 : 0 < gL + g * (S + D2) := by nlinarith
  have hlt_frac : (g * S) / (gL + g * (S + D2)) < (g * S) / (gL + g * (S + D1)) := by
    rw [div_lt_div_iff₀ hden2 hden1]
    have hgS : 0 < g * S := mul_pos hg hS
    have hden_lt : gL + g * (S + D1) < gL + g * (S + D2) := by nlinarith
    exact mul_lt_mul_of_pos_left hden_lt hgS
  have hcomp_id : (g * S) / (gL + g * (S + D1)) + (gL + g * D1) / (gL + g * (S + D1)) = 1 := by
    rw [← add_div, div_eq_iff hden1.ne']
    ring
  exact ⟨hsum, hzA'_nn, hzA'_le1, by linarith⟩

/-- **SM_03 (Autocatalytic Siphon Ring — All-Time Dead Trap vs. All-Time Autonomy & Sub-Separatrix Collapse — Layer A).** -/
theorem sm_autocatalytic_siphon_ring_dead_trap_vs_all_time_autonomy
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000)
    (z_hi : Fin 3 → ℝ) (hz_hi : ∀ i, 3 / 4 ≤ z_hi i) (t : ℕ) :
    let G : OneLawHypergraph 3 :=
      ⟨fun k =>
        if k = (0 : Fin 3) then [⟨.pos, 8, [0, 2]⟩]
        else if k = (1 : Fin 3) then [⟨.pos, 8, [0, 0]⟩]
        else [⟨.pos, 8, [1, 1]⟩]⟩
    let u0 : ℕ → Fin 3 → ℝ := fun _ _ => 0
    let z_zero : Fin 3 → ℝ := fun _ => 0
    let z_sub : Fin 3 → ℝ := fun _ => 1 / 5
    (∀ i : Fin 3, ol1Iter g gL tau G u0 z_zero t i = 0) ∧
    (∀ i : Fin 3, 3 / 4 ≤ ol1Iter g gL tau G u0 z_hi t i) ∧
    ol1Step g gL tau G (u0 0) z_sub 0 < 1 / 5 := by
  dsimp only
  set G : OneLawHypergraph 3 :=
    ⟨fun k =>
      if k = (0 : Fin 3) then [⟨.pos, 8, [0, 2]⟩]
      else if k = (1 : Fin 3) then [⟨.pos, 8, [0, 0]⟩]
      else [⟨.pos, 8, [1, 1]⟩]⟩
  set u0 : ℕ → Fin 3 → ℝ := fun _ _ => 0
  set z_zero : Fin 3 → ℝ := fun _ => 0
  set z_sub : Fin 3 → ℝ := fun _ => 1 / 5
  have h_dead : ∀ n : ℕ, ∀ i : Fin 3, ol1Iter g gL tau G u0 z_zero n i = 0 := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro i
      dsimp only [ol1Iter]
      fin_cases i
      · change ol1Step g gL tau G (u0 n) (ol1Iter g gL tau G u0 z_zero n) 0 = 0
        apply ol1Step_exactDarkRest_of_gatedTerms g gL tau htau0 G (u0 n) _ 0 rfl
        intro e he _
        have he' : e = ⟨.pos, 8, [0, 2]⟩ := by simpa [G] using he
        rw [he']; exact ⟨0, by simp, ih 0⟩
      · change ol1Step g gL tau G (u0 n) (ol1Iter g gL tau G u0 z_zero n) 1 = 0
        apply ol1Step_exactDarkRest_of_gatedTerms g gL tau htau0 G (u0 n) _ 1 rfl
        intro e he _
        have he' : e = ⟨.pos, 8, [0, 0]⟩ := by simpa [G] using he
        rw [he']; exact ⟨0, by simp, ih 0⟩
      · change ol1Step g gL tau G (u0 n) (ol1Iter g gL tau G u0 z_zero n) 2 = 0
        apply ol1Step_exactDarkRest_of_gatedTerms g gL tau htau0 G (u0 n) _ 2 rfl
        intro e he _
        have he' : e = ⟨.pos, 8, [1, 1]⟩ := by simpa [G] using he
        rw [he']; exact ⟨1, by simp, ih 1⟩
  have h_mono_ratio : ∀ p : ℝ, (9 : ℝ) / 16 ≤ p →
      (3 : ℝ) / 4 ≤ shrinkTau tau ((g * 8 * p) / (gL + g * 8 * p)) := by
    intro p hp
    have hden_p : 0 < gL + g * 8 * p := by rw [hg, hgL]; linarith
    have hge_targ : (99 : ℝ) / 131 ≤ (g * 8 * p) / (gL + g * 8 * p) := by
      rw [le_div_iff₀ hden_p, hg, hgL]
      linarith
    exact sm_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
  have h_auto : ∀ n : ℕ, ∀ i : Fin 3, 3 / 4 ≤ ol1Iter g gL tau G u0 z_hi n i := by
    intro n
    induction n with
    | zero => exact hz_hi
    | succ n ih =>
      intro i
      set zn := ol1Iter g gL tau G u0 z_hi n
      have h0_nn : 0 ≤ zn 0 := by linarith [ih 0]
      have h1_nn : 0 ≤ zn 1 := by linarith [ih 1]
      have h2_nn : 0 ≤ zn 2 := by linarith [ih 2]
      dsimp only [ol1Iter]
      fin_cases i
      · change 3 / 4 ≤ ol1Step g gL tau G (u0 n) zn 0
        have hp02 : (9 : ℝ) / 16 ≤ zn 0 * zn 2 := by nlinarith [ih 0, ih 2]
        have hp_nn : 0 ≤ zn 0 * zn 2 := mul_nonneg h0_nn h2_nn
        have hT0 : ol1Target g gL G (u0 n) zn 0 = (g * 8 * (zn 0 * zn 2)) / (gL + g * 8 * (zn 0 * zn 2)) := by
          unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
          simp [G, u0, OneLawTerm.evalProd, TermSign.toReal, abs_of_nonneg hp_nn]
          ring
        unfold ol1Step; rw [hT0]; exact h_mono_ratio (zn 0 * zn 2) hp02
      · change 3 / 4 ≤ ol1Step g gL tau G (u0 n) zn 1
        have hp00 : (9 : ℝ) / 16 ≤ zn 0 * zn 0 := by nlinarith [ih 0]
        have hp_nn : 0 ≤ zn 0 * zn 0 := mul_nonneg h0_nn h0_nn
        have hT1 : ol1Target g gL G (u0 n) zn 1 = (g * 8 * (zn 0 * zn 0)) / (gL + g * 8 * (zn 0 * zn 0)) := by
          unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
          simp [G, u0, OneLawTerm.evalProd, TermSign.toReal, abs_of_nonneg hp_nn]
          ring
        unfold ol1Step; rw [hT1]; exact h_mono_ratio (zn 0 * zn 0) hp00
      · change 3 / 4 ≤ ol1Step g gL tau G (u0 n) zn 2
        have hp11 : (9 : ℝ) / 16 ≤ zn 1 * zn 1 := by nlinarith [ih 1]
        have hp_nn : 0 ≤ zn 1 * zn 1 := mul_nonneg h1_nn h1_nn
        have hT2 : ol1Target g gL G (u0 n) zn 2 = (g * 8 * (zn 1 * zn 1)) / (gL + g * 8 * (zn 1 * zn 1)) := by
          unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
          simp [G, u0, OneLawTerm.evalProd, TermSign.toReal, abs_of_nonneg hp_nn]
          ring
        unfold ol1Step; rw [hT2]; exact h_mono_ratio (zn 1 * zn 1) hp11
  have hT_sub : ol1Target g gL G (u0 0) z_sub 0 = (11 : ℝ) / 61 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u0, z_sub, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  have h_sub : ol1Step g gL tau G (u0 0) z_sub 0 < 1 / 5 := by
    unfold ol1Step; rw [hT_sub]
    have hle := sm_shrinkTau_le_self_of_nonneg htau0 (by norm_num : (0 : ℝ) ≤ 11 / 61)
    linarith
  exact ⟨h_dead t, h_auto t, h_sub⟩

/-- **SM_04 (Two-Timescale Slow-Foundation Fast-Consumer Masking & Post-Stressor Hysteretic Collapse — Layer A).** -/
theorem sm_two_timescale_slow_foundation_fast_masking_and_post_stressor_hysteresis
    (g gL tau r_slow : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000)
    (hr0 : 0 < r_slow) (hr1 : r_slow ≤ 1) :
    let G : OneLawHypergraph 3 :=
      ⟨fun k =>
        if k = (0 : Fin 3) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 8, [2]⟩]
        else if k = (1 : Fin 3) then [⟨.pos, 8, [0]⟩]
        else []⟩
    let u : Fin 3 → ℝ := fun _ => 0
    let z_masked : Fin 3 → ℝ := fun k => if k = 0 then 3 / 4 else if k = 2 then 3 / 5 else 0
    let z_eroded_clean : Fin 3 → ℝ := fun k => if k = 0 then 1 / 5 else 0
    4 / 5 < ol1Step g gL tau G u z_masked 1 ∧
    0 ≤ (1 - r_slow) * z_masked 0 + r_slow * ol1Step g gL tau G u z_masked 0 ∧
    (1 - r_slow) * z_masked 0 + r_slow * ol1Step g gL tau G u z_masked 0 < z_masked 0 ∧
    (1 - r_slow) * z_eroded_clean 0 + r_slow * ol1Step g gL tau G u z_eroded_clean 0 < z_eroded_clean 0 := by
  dsimp only
  set G : OneLawHypergraph 3 :=
    ⟨fun k =>
      if k = (0 : Fin 3) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 8, [2]⟩]
      else if k = (1 : Fin 3) then [⟨.pos, 8, [0]⟩]
      else []⟩
  set u : Fin 3 → ℝ := fun _ => 0
  set z_masked : Fin 3 → ℝ := fun k => if k = 0 then 3 / 4 else if k = 2 then 3 / 5 else 0
  set z_eroded_clean : Fin 3 → ℝ := fun k => if k = 0 then 1 / 5 else 0
  have hT_fast : ol1Target g gL G u z_masked 1 = (33 : ℝ) / 41 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_masked, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  have hT_slow_stress : ol1Target g gL G u z_masked 0 = (495 : ℝ) / 1183 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_masked, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  have hT_eroded : ol1Target g gL G u z_eroded_clean 0 = (11 : ℝ) / 61 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_eroded_clean, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]
    norm_num
  have h_fast : 4 / 5 < ol1Step g gL tau G u z_masked 1 := by
    unfold ol1Step; rw [hT_fast]
    have hge := sm_shrinkTau_ge_of_add_le (tau := tau) (y := (33 : ℝ) / 41) (c := (803 : ℝ) / 1000)
      (by norm_num) (by linarith)
    linarith
  have h_step_nn : 0 ≤ ol1Step g gL tau G u z_masked 0 := by
    unfold ol1Step; rw [hT_slow_stress]
    exact sm_shrinkTau_nonneg_of_nonneg htau0 (by norm_num)
  have h_step_lt : ol1Step g gL tau G u z_masked 0 < 3 / 4 := by
    unfold ol1Step; rw [hT_slow_stress]
    have hle := sm_shrinkTau_le_self_of_nonneg htau0 (by norm_num : (0 : ℝ) ≤ 495 / 1183)
    linarith
  have h_eroded_lt : ol1Step g gL tau G u z_eroded_clean 0 < 1 / 5 := by
    unfold ol1Step; rw [hT_eroded]
    have hle := sm_shrinkTau_le_self_of_nonneg htau0 (by norm_num : (0 : ℝ) ≤ 11 / 61)
    linarith
  have h1mr : 0 ≤ 1 - r_slow := by linarith
  refine ⟨h_fast, ?_, ?_, ?_⟩
  · simp only [↓reduceIte]
    exact add_nonneg (mul_nonneg h1mr (by norm_num)) (mul_nonneg hr0.le h_step_nn)
  · simp only [↓reduceIte]
    nlinarith
  · simp only [↓reduceIte]
    nlinarith

/-- **SM_05 (Transport-Delay Lagged-Brake Overshoot vs. Feed-Forward Anticipatory Shunt Damping — Layer A).** -/
theorem sm_transport_delay_lagged_brake_overshoot_vs_anticipatory_shunt_damping
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000) :
    let G_lag : OneLawHypergraph 3 :=
      ⟨fun k => if k = (2 : Fin 3) then [⟨.pos, 8, [0]⟩, ⟨.zero, 8, [1]⟩] else []⟩
    let G_ant : OneLawHypergraph 3 :=
      ⟨fun k => if k = (2 : Fin 3) then [⟨.pos, 8, [0]⟩, ⟨.zero, 4, [0]⟩, ⟨.zero, 4, [1]⟩] else []⟩
    let u : Fin 3 → ℝ := fun _ => 0
    let z_t0 : Fin 3 → ℝ := fun k => if k = 0 then 4 / 5 else 0
    let z_t1 : Fin 3 → ℝ := fun k => if k = 0 then 1 / 4 else if k = 1 then 4 / 5 else 0
    4 / 5 < ol1Step g gL tau G_lag u z_t0 2 ∧
    ol1Step g gL tau G_lag u z_t1 2 < 1 / 4 ∧
    1 / 2 < ol1Step g gL tau G_ant u z_t0 2 ∧
    ol1Step g gL tau G_ant u z_t0 2 < 3 / 5 := by
  dsimp only
  set G_lag : OneLawHypergraph 3 :=
    ⟨fun k => if k = (2 : Fin 3) then [⟨.pos, 8, [0]⟩, ⟨.zero, 8, [1]⟩] else []⟩
  set G_ant : OneLawHypergraph 3 :=
    ⟨fun k => if k = (2 : Fin 3) then [⟨.pos, 8, [0]⟩, ⟨.zero, 4, [0]⟩, ⟨.zero, 4, [1]⟩] else []⟩
  set u : Fin 3 → ℝ := fun _ => 0
  set z_t0 : Fin 3 → ℝ := fun k => if k = 0 then 4 / 5 else 0
  set z_t1 : Fin 3 → ℝ := fun k => if k = 0 then 1 / 4 else if k = 1 then 4 / 5 else 0
  have hT_over : ol1Target g gL G_lag u z_t0 2 = (22 : ℝ) / 27 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G_lag, u, z_t0, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]; norm_num
  have hT_crash : ol1Target g gL G_lag u z_t1 2 = (55 : ℝ) / 271 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G_lag, u, z_t1, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]; norm_num
  have hT_ant : ol1Target g gL G_ant u z_t0 2 = (11 : ℝ) / 19 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G_ant, u, z_t0, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold ol1Step; rw [hT_over]
    have hge := sm_shrinkTau_ge_of_add_le (tau := tau) (y := (22 : ℝ) / 27) (c := (813 : ℝ) / 1000)
      (by norm_num) (by linarith)
    linarith
  · unfold ol1Step; rw [hT_crash]
    have hle := sm_shrinkTau_le_self_of_nonneg htau0 (by norm_num : (0 : ℝ) ≤ 55 / 271)
    linarith
  · unfold ol1Step; rw [hT_ant]
    have hge := sm_shrinkTau_ge_of_add_le (tau := tau) (y := (11 : ℝ) / 19) (c := (57 : ℝ) / 100)
      (by norm_num) (by linarith)
    linarith
  · unfold ol1Step; rw [hT_ant]
    have hle := sm_shrinkTau_le_self_of_nonneg htau0 (by norm_num : (0 : ℝ) ≤ 11 / 19)
    linarith

/-! ## §2. Exact Expressive Obstructions & Mathematical Boundaries (`SM_06..SM_09`) -/

/-- **SM_06 (Symplectic / Reversible Flow Obstruction — `shrinkTau` Open-Interval Many-to-One Collapse — Layer A).** -/
theorem sm_symplectic_reversible_flow_obstruction_deadzone_many_to_one_collapse
    (g gL tau : ℝ) (hg : 0 ≤ g) (hgL : 0 < gL) (htau : 0 < tau) :
    let G : OneLawHypergraph 1 := ⟨fun _ => [⟨.pos, 1, [0]⟩]⟩
    let u0 : Fin 1 → ℝ := fun _ => 0
    let z1 : Fin 1 → ℝ := fun _ => (gL * tau) / (4 * (g + 1))
    let z2 : Fin 1 → ℝ := fun _ => (gL * tau) / (2 * (g + 1))
    z1 0 ≠ z2 0 ∧
    0 < z1 0 ∧
    z1 0 < z2 0 ∧
    ol1Step g gL tau G u0 z1 0 = 0 ∧
    ol1Step g gL tau G u0 z2 0 = 0 := by
  dsimp only
  set G : OneLawHypergraph 1 := ⟨fun _ => [⟨.pos, 1, [0]⟩]⟩
  set u0 : Fin 1 → ℝ := fun _ => 0
  set a : ℝ := (gL * tau) / (4 * (g + 1))
  set b : ℝ := (gL * tau) / (2 * (g + 1))
  have hgp1 : 0 < g + 1 := by linarith
  have hnum : 0 < gL * tau := mul_pos hgL htau
  have ha_pos : 0 < a := div_pos hnum (by linarith)
  have hab : a < b := by
    dsimp only [a, b]
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have h_zero_of_le_b : ∀ x : ℝ, 0 ≤ x → x ≤ b →
      ol1Step g gL tau G u0 (fun _ => x) 0 = 0 := by
    intro x hx0 hxb
    have hden : 0 < gL + g * x := by nlinarith
    have hT : ol1Target g gL G u0 (fun _ => x) 0 = (g * x) / (gL + g * x) := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      simp [G, u0, OneLawTerm.evalProd, TermSign.toReal, abs_of_nonneg hx0]
    have hgb : g * b ≤ gL * tau := by
      dsimp only [b]
      have h2gp1 : (0 : ℝ) < 2 * (g + 1) := by linarith
      rw [mul_div_assoc', div_le_iff₀ h2gp1]
      nlinarith
    have hgx_le : g * x ≤ tau * (gL + g * x) := by
      have h1 : g * x ≤ g * b := mul_le_mul_of_nonneg_left hxb hg
      have htgx : 0 ≤ tau * (g * x) := mul_nonneg htau.le (mul_nonneg hg hx0)
      linarith
    have hy0 : 0 ≤ (g * x) / (gL + g * x) := div_nonneg (mul_nonneg hg hx0) hden.le
    have hyle : (g * x) / (gL + g * x) ≤ tau := (div_le_iff₀ hden).2 hgx_le
    unfold ol1Step; rw [hT]
    exact sm_shrinkTau_eq_zero_of_nonneg_le hy0 hyle
  exact ⟨hab.ne, ha_pos, hab, h_zero_of_le_b a ha_pos.le hab.le, h_zero_of_le_b b (ha_pos.trans hab).le le_rfl⟩

/-- **SM_07 (Pure Excitatory Positive-Cone Scalar Anti-Oscillation Obstruction — Zero Non-Trivial Period-2 Points — Layer C).** -/
theorem sm_pure_excitatory_positive_cone_scalar_no_period_two_oscillation
    (g gL tau u : ℝ) (S : ℝ → ℝ)
    (hg : 0 ≤ g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hu : 0 ≤ u)
    (hS_nn : ∀ z, 0 ≤ z → 0 ≤ S z)
    (hS_mono : ∀ z1 z2, 0 ≤ z1 → z1 ≤ z2 → S z1 ≤ S z2) :
    let f : ℝ → ℝ := fun z => shrinkTau tau ((u + g * S z) / (gL + |u| + g * S z))
    (∀ z1 z2, 0 ≤ z1 → z1 ≤ z2 → f z1 ≤ f z2) ∧
    (∀ z, 0 ≤ z → f (f z) = z → f z = z) := by
  dsimp only
  set f : ℝ → ℝ := fun z => shrinkTau tau ((u + g * S z) / (gL + |u| + g * S z))
  have hf_nn : ∀ z, 0 ≤ z → 0 ≤ f z := by
    intro z hz
    have hSz : 0 ≤ S z := hS_nn z hz
    have hden : 0 < gL + |u| + g * S z := by nlinarith [abs_nonneg u]
    have hy : 0 ≤ (u + g * S z) / (gL + |u| + g * S z) :=
      div_nonneg (by nlinarith) hden.le
    exact sm_shrinkTau_nonneg_of_nonneg htau hy
  have hf_mono : ∀ z1 z2, 0 ≤ z1 → z1 ≤ z2 → f z1 ≤ f z2 := by
    intro z1 z2 hz1 h12
    have hS1 : 0 ≤ S z1 := hS_nn z1 hz1
    have hS2 : 0 ≤ S z2 := hS_nn z2 (hz1.trans h12)
    have hS12 : S z1 ≤ S z2 := hS_mono z1 z2 hz1 h12
    have hden1 : 0 < gL + |u| + g * S z1 := by nlinarith [abs_nonneg u]
    have hden2 : 0 < gL + |u| + g * S z2 := by nlinarith [abs_nonneg u]
    have hy1_nn : 0 ≤ (u + g * S z1) / (gL + |u| + g * S z1) :=
      div_nonneg (by nlinarith) hden1.le
    have hy_le : (u + g * S z1) / (gL + |u| + g * S z1) ≤ (u + g * S z2) / (gL + |u| + g * S z2) := by
      have hd1 : 0 < gL + u + g * S z1 := by simpa [abs_of_nonneg hu] using hden1
      have hd2 : 0 < gL + u + g * S z2 := by simpa [abs_of_nonneg hu] using hden2
      rw [abs_of_nonneg hu, div_le_div_iff₀ hd1 hd2]
      have hdiff : (u + g * S z2) * (gL + u + g * S z1) - (u + g * S z1) * (gL + u + g * S z2) =
          gL * g * (S z2 - S z1) := by ring
      have hnn : 0 ≤ gL * g * (S z2 - S z1) := mul_nonneg (mul_nonneg hgL.le hg) (by linarith)
      linarith
    exact sm_shrinkTau_mono_nonneg htau hy1_nn hy_le
  refine ⟨hf_mono, ?_⟩
  intro z hz hff
  rcases le_total z (f z) with hle | hge
  · have h2 : f z ≤ f (f z) := hf_mono z (f z) hz hle
    linarith
  · have h2 : f (f z) ≤ f z := hf_mono (f z) z (hf_nn z hz) hge
    linarith

/-- **SM_08 (Bounded-Box Extensive-Growth Ceiling & High-Amplitude `O(1/M)` Weber Compression Obstruction — Layer A/C).** -/
theorem sm_bounded_box_extensive_ceiling_and_high_amplitude_weber_compression
    {N : ℕ} (g gL tau : ℝ) (G : OneLawHypergraph N)
    (S D M u1 u2 : ℝ)
    (hg : 0 ≤ g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (hSD : |S| ≤ D) (hM : 0 ≤ M) (hu1 : M ≤ u1) (hu2 : u1 ≤ u2) :
    (∀ (u z : Fin N → ℝ) (i : Fin N), |ol1Step g gL tau G u z i| < 1) ∧
    0 ≤ (u2 + g * S) / (gL + |u2| + g * D) - (u1 + g * S) / (gL + |u1| + g * D) ∧
    (u2 + g * S) / (gL + |u2| + g * D) - (u1 + g * S) / (gL + |u1| + g * D) ≤
      (gL + 2 * g * D) / (gL + M + g * D) := by
  have hbox : ∀ (u z : Fin N → ℝ) (i : Fin N), |ol1Step g gL tau G u z i| < 1 :=
    fun u z i => ol1Step_abs_lt_one g gL tau hg hgL htau G u z i
  have hD : 0 ≤ D := (abs_nonneg S).trans hSD
  have hS_le : S ≤ D := (le_abs_self S).trans hSD
  have hnegS_le : -S ≤ D := (neg_le_abs S).trans hSD
  have hu1_nn : 0 ≤ u1 := hM.trans hu1
  have hu2_nn : 0 ≤ u2 := hu1_nn.trans hu2
  have hdenM : 0 < gL + M + g * D := by nlinarith
  have hden1 : 0 < gL + u1 + g * D := by nlinarith
  have hden2 : 0 < gL + u2 + g * D := by nlinarith
  rw [abs_of_nonneg hu1_nn, abs_of_nonneg hu2_nn]
  have hmono : (u1 + g * S) / (gL + u1 + g * D) ≤ (u2 + g * S) / (gL + u2 + g * D) := by
    rcases eq_or_lt_of_le hu2 with rfl | hlt
    · exact le_rfl
    · have hstrict := r0_universal_input_strict_monotonicity g gL S D u1 u2 hg hgL hSD hlt
      simpa [abs_of_nonneg hu1_nn, abs_of_nonneg hu2_nn] using hstrict.le
  have hy2_le1 : (u2 + g * S) / (gL + u2 + g * D) ≤ 1 :=
    (div_le_one hden2).2 (by nlinarith)
  have hrem : 1 - (u1 + g * S) / (gL + u1 + g * D) = (gL + g * (D - S)) / (gL + u1 + g * D) := by
    rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff hden1.ne']
    ring
  have hrem_le : (gL + g * (D - S)) / (gL + u1 + g * D) ≤ (gL + 2 * g * D) / (gL + M + g * D) := by
    rw [div_le_div_iff₀ hden1 hdenM]
    have hnum_le : gL + g * (D - S) ≤ gL + 2 * g * D := by nlinarith
    have hnum_nn : 0 ≤ gL + g * (D - S) := by nlinarith
    nlinarith
  refine ⟨hbox, by linarith, ?_⟩
  linarith

/-- **SM_09 (Arity-3 `k ≤ 3` Single-Hop 4-Way Quorum Polynomial Obstruction & Depth-2 Relay Tree Rescue — Layer A/C).** -/
theorem sm_arity3_single_hop_four_way_quorum_polynomial_obstruction_and_tree_rescue
    (c0 c1 c2 c3 g gL tau : ℝ)
    (h0 : c0 + c1 * 0 + c2 * 0 ^ 2 + c3 * 0 ^ 3 = 0)
    (h1 : c0 + c1 * 1 + c2 * 1 ^ 2 + c3 * 1 ^ 3 = 0)
    (h2 : c0 + c1 * 2 + c2 * 2 ^ 2 + c3 * 2 ^ 3 = 0)
    (h3 : c0 + c1 * 3 + c2 * 3 ^ 2 + c3 * 3 ^ 3 = 0)
    (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000) :
    let G_tree : OneLawHypergraph 7 :=
      ⟨fun k =>
        if k = (4 : Fin 7) then [⟨.pos, 8, [0, 1]⟩]
        else if k = (5 : Fin 7) then [⟨.pos, 8, [2, 3]⟩]
        else if k = (6 : Fin 7) then [⟨.pos, 8, [4, 5]⟩]
        else []⟩
    let u0 : ℕ → Fin 7 → ℝ := fun _ _ => 0
    let z_partial3 : Fin 7 → ℝ := fun k => if k = 0 ∨ k = 1 ∨ k = 2 then 4 / 5 else 0
    let z_all4 : Fin 7 → ℝ := fun k => if k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 then 4 / 5 else 0
    c0 + c1 * 4 + c2 * 4 ^ 2 + c3 * 4 ^ 3 = 0 ∧
    ol1Iter g gL tau G_tree u0 z_partial3 2 6 = 0 ∧
    3 / 5 < ol1Iter g gL tau G_tree u0 z_all4 2 6 := by
  dsimp only
  have hpoly : c0 + c1 * 4 + c2 * 4 ^ 2 + c3 * 4 ^ 3 = 0 := by linarith
  set G_tree : OneLawHypergraph 7 :=
    ⟨fun k =>
      if k = (4 : Fin 7) then [⟨.pos, 8, [0, 1]⟩]
      else if k = (5 : Fin 7) then [⟨.pos, 8, [2, 3]⟩]
      else if k = (6 : Fin 7) then [⟨.pos, 8, [4, 5]⟩]
      else []⟩
  set u0 : ℕ → Fin 7 → ℝ := fun _ _ => 0
  set z_partial3 : Fin 7 → ℝ := fun k => if k = 0 ∨ k = 1 ∨ k = 2 then 4 / 5 else 0
  set z_all4 : Fin 7 → ℝ := fun k => if k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 then 4 / 5 else 0
  have h_p3_5 : ol1Step g gL tau G_tree (u0 0) z_partial3 5 = 0 := by
    apply ol1Step_exactDarkRest_of_gatedTerms g gL tau htau0 G_tree (u0 0) z_partial3 5 rfl
    intro e he _
    simp only [G_tree, Fin.isValue, Fin.reduceEq, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    exact ⟨3, by simp, by simp [z_partial3]⟩
  have h_p3_6 : ol1Iter g gL tau G_tree u0 z_partial3 2 6 = 0 := by
    dsimp only [ol1Iter]
    apply ol1Step_exactDarkRest_of_gatedTerms g gL tau htau0 G_tree (u0 1) _ 6 rfl
    intro e he _
    simp only [G_tree, Fin.isValue, Fin.reduceEq, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    exact ⟨5, by simp, h_p3_5⟩
  have hT_a4 : ol1Target g gL G_tree (u0 0) z_all4 4 = (88 : ℝ) / 113 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G_tree, u0, z_all4, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]; norm_num
  have hT_a5 : ol1Target g gL G_tree (u0 0) z_all4 5 = (88 : ℝ) / 113 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G_tree, u0, z_all4, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]; norm_num
  have h_s4 : (3 : ℝ) / 4 ≤ ol1Step g gL tau G_tree (u0 0) z_all4 4 := by
    unfold ol1Step; rw [hT_a4]
    exact sm_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
  have h_s5 : (3 : ℝ) / 4 ≤ ol1Step g gL tau G_tree (u0 0) z_all4 5 := by
    unfold ol1Step; rw [hT_a5]
    exact sm_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
  have h_a6 : 3 / 5 < ol1Iter g gL tau G_tree u0 z_all4 2 6 := by
    dsimp only [ol1Iter]
    set z1 := ol1Step g gL tau G_tree (u0 0) z_all4
    have hp45 : (9 : ℝ) / 16 ≤ z1 4 * z1 5 := by nlinarith [h_s4, h_s5]
    have hp_nn : 0 ≤ z1 4 * z1 5 := mul_nonneg (by linarith [h_s4]) (by linarith [h_s5])
    have hT6 : ol1Target g gL G_tree (u0 1) z1 6 = (g * 8 * (z1 4 * z1 5)) / (gL + g * 8 * (z1 4 * z1 5)) := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      simp [G_tree, u0, OneLawTerm.evalProd, TermSign.toReal, abs_of_nonneg hp_nn]
      ring
    have hden6 : 0 < gL + g * 8 * (z1 4 * z1 5) := by rw [hg, hgL]; linarith
    have hge6 : (99 : ℝ) / 131 ≤ ol1Target g gL G_tree (u0 1) z1 6 := by
      rw [hT6, le_div_iff₀ hden6, hg, hgL]
      linarith
    unfold ol1Step
    have hge_fin := sm_shrinkTau_ge_of_add_le (tau := tau) (y := ol1Target g gL G_tree (u0 1) z1 6)
      (c := (75 : ℝ) / 100) (by norm_num) (by linarith)
    linarith
  exact ⟨hpoly, h_p3_6, h_a6⟩

/-! ## §3. Emergent Morphological Twins, Boundary Bifurcations & Wrong-Medicine Backfire (`SM_10..SM_14`) -/

/-- **SM_10 (Two-Graph Cross-Domain Structural Twin All-Time Trajectory Bisimulation — Layer A).** -/
theorem sm_cross_domain_structural_twin_all_time_trajectory_bisimulation
    {N : ℕ} (g gL tau : ℝ)
    (GA GB : OneLawHypergraph N) (perm : Fin N ≃ Fin N)
    (hiso : ∀ i : Fin N, (GB.incoming (perm i)).Perm ((GA.incoming i).map (OneLawTerm.mapFun perm)))
    (uB : ℕ → Fin N → ℝ) (zB0 : Fin N → ℝ) (t : ℕ) (i : Fin N) :
    ol1Iter g gL tau GB uB zB0 t (perm i) =
      ol1Iter g gL tau GA (fun s => uB s ∘ perm) (zB0 ∘ perm) t i := by
  have hstep : ∀ (u z : Fin N → ℝ) (k : Fin N),
      ol1Step g gL tau GB u z (perm k) = ol1Step g gL tau GA (u ∘ perm) (z ∘ perm) k := by
    intro u z k
    have hS : GB.signedSum z (perm k) = GA.signedSum (z ∘ perm) k := by
      unfold OneLawHypergraph.signedSum
      rw [(hiso k).map _ |>.sum_eq, List.map_map]
      congr 1
      exact List.map_congr_left fun e _ => by
        dsimp only [Function.comp_apply]
        rw [OneLawTerm.evalProd_mapFun perm e z]
        simp [OneLawTerm.mapFun]
    have hD : GB.denomSum z (perm k) = GA.denomSum (z ∘ perm) k := by
      unfold OneLawHypergraph.denomSum
      rw [(hiso k).map _ |>.sum_eq, List.map_map]
      congr 1
      exact List.map_congr_left fun e _ => by
        dsimp only [Function.comp_apply]
        rw [OneLawTerm.evalProd_mapFun perm e z]
        simp [OneLawTerm.mapFun]
    unfold ol1Step ol1Target
    rw [hS, hD]
    rfl
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    dsimp only [ol1Iter]
    have hfun : (ol1Iter g gL tau GB uB zB0 t ∘ perm) =
        ol1Iter g gL tau GA (fun s => uB s ∘ perm) (zB0 ∘ perm) t := by
      funext k
      exact ih k
    rw [hstep (uB t) (ol1Iter g gL tau GB uB zB0 t) i, hfun]

/-- **SM_11 (Exit-Permeability Morphological Bifurcation — Open-Exit Hollowing vs. Locked-Boundary Shadow Surge — Layer A).** -/
theorem sm_exit_permeability_open_hollowing_vs_locked_shadow_discrepancy
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000) :
    let G : OneLawHypergraph 4 :=
      ⟨fun k =>
        if k = (0 : Fin 4) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 8, [3]⟩]
        else if k = (1 : Fin 4) then [⟨.pos, 8, [2]⟩, ⟨.zero, 8, [3]⟩]
        else []⟩
    let u : Fin 4 → ℝ := fun _ => 0
    let z_open : Fin 4 → ℝ := fun k => if k = 0 then 3 / 4 else if k = 2 then 4 / 5 else if k = 3 then 9 / 10 else 0
    let z_locked : Fin 4 → ℝ := fun k => if k = 0 then 3 / 4 else if k = 2 then 4 / 5 else 0
    ol1Step g gL tau G u z_open 0 < 4 / 11 ∧
    ol1Step g gL tau G u z_open 1 < 1 / 2 ∧
    3 / 4 < ol1Step g gL tau G u z_locked 0 ∧
    4 / 5 < ol1Step g gL tau G u z_locked 1 := by
  dsimp only
  set G : OneLawHypergraph 4 :=
    ⟨fun k =>
      if k = (0 : Fin 4) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 8, [3]⟩]
      else if k = (1 : Fin 4) then [⟨.pos, 8, [2]⟩, ⟨.zero, 8, [3]⟩]
      else []⟩
  set u : Fin 4 → ℝ := fun _ => 0
  set z_open : Fin 4 → ℝ := fun k => if k = 0 then 3 / 4 else if k = 2 then 4 / 5 else if k = 3 then 9 / 10 else 0
  set z_locked : Fin 4 → ℝ := fun k => if k = 0 then 3 / 4 else if k = 2 then 4 / 5 else 0
  have h20 : (2 : Fin 4) ≠ 0 := by decide
  have h30 : (3 : Fin 4) ≠ 0 := by decide
  have h32 : (3 : Fin 4) ≠ 2 := by decide
  have hTo0 : ol1Target g gL G u z_open 0 = (495 : ℝ) / 1447 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_open, OneLawTerm.evalProd, TermSign.toReal, hg, hgL, h30, h32]; norm_num
  have hTo1 : ol1Target g gL G u z_open 1 = (88 : ℝ) / 207 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_open, OneLawTerm.evalProd, TermSign.toReal, hg, hgL, h20, h30, h32]; norm_num
  have hTl0 : ol1Target g gL G u z_locked 0 = (99 : ℝ) / 131 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_locked, OneLawTerm.evalProd, TermSign.toReal, hg, hgL, h30, h32]; norm_num
  have hTl1 : ol1Target g gL G u z_locked 1 = (22 : ℝ) / 27 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_locked, OneLawTerm.evalProd, TermSign.toReal, hg, hgL, h20, h30, h32]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold ol1Step; rw [hTo0]
    have hle := sm_shrinkTau_le_self_of_nonneg htau0 (by norm_num : (0 : ℝ) ≤ 495 / 1447)
    linarith
  · unfold ol1Step; rw [hTo1]
    have hle := sm_shrinkTau_le_self_of_nonneg htau0 (by norm_num : (0 : ℝ) ≤ 88 / 207)
    linarith
  · unfold ol1Step; rw [hTl0]
    have hge := sm_shrinkTau_ge_of_add_le (tau := tau) (y := (99 : ℝ) / 131) (c := (754 : ℝ) / 1000)
      (by norm_num) (by linarith)
    linarith
  · unfold ol1Step; rw [hTl1]
    have hge := sm_shrinkTau_ge_of_add_le (tau := tau) (y := (22 : ℝ) / 27) (c := (813 : ℝ) / 1000)
      (by norm_num) (by linarith)
    linarith

/-- **SM_12 (Wrong-Medicine Iatrogenic Backfire I — Coercive Audit Shunt Collapses Open-Exit Mentor vs. Load-Split Rescue — Layer A).** -/
theorem sm_wrong_medicine_coercive_audit_collapses_open_community_vs_load_split
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000) :
    let G : OneLawHypergraph 3 :=
      ⟨fun k => if k = (0 : Fin 3) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 4, [1]⟩, ⟨.zero, 6, [2]⟩] else []⟩
    let u : Fin 3 → ℝ := fun _ => 0
    let z_base : Fin 3 → ℝ := fun k => if k = 0 then 3 / 5 else if k = 1 then 1 / 2 else 0
    let z_wrong_coerc : Fin 3 → ℝ := fun k => if k = 0 then 3 / 5 else if k = 1 then 1 / 2 else 4 / 5
    let z_matched_split : Fin 3 → ℝ := fun k => if k = 0 then 3 / 5 else if k = 1 then 1 / 5 else 0
    4 / 11 < ol1Step g gL tau G u z_base 0 ∧
    ol1Step g gL tau G u z_wrong_coerc 0 < 4 / 11 ∧
    1 / 2 < ol1Step g gL tau G u z_matched_split 0 := by
  dsimp only
  set G : OneLawHypergraph 3 :=
    ⟨fun k => if k = (0 : Fin 3) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 4, [1]⟩, ⟨.zero, 6, [2]⟩] else []⟩
  set u : Fin 3 → ℝ := fun _ => 0
  set z_base : Fin 3 → ℝ := fun k => if k = 0 then 3 / 5 else if k = 1 then 1 / 2 else 0
  set z_wrong_coerc : Fin 3 → ℝ := fun k => if k = 0 then 3 / 5 else if k = 1 then 1 / 2 else 4 / 5
  set z_matched_split : Fin 3 → ℝ := fun k => if k = 0 then 3 / 5 else if k = 1 then 1 / 5 else 0
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have hTb : ol1Target g gL G u z_base 0 = (396 : ℝ) / 871 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_base, OneLawTerm.evalProd, TermSign.toReal, hg, hgL, h20, h21]; norm_num
  have hTw : ol1Target g gL G u z_wrong_coerc 0 = (396 : ℝ) / 1531 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_wrong_coerc, OneLawTerm.evalProd, TermSign.toReal, hg, hgL, h20, h21]; norm_num
  have hTm : ol1Target g gL G u z_matched_split 0 = (198 : ℝ) / 353 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u, z_matched_split, OneLawTerm.evalProd, TermSign.toReal, hg, hgL, h20, h21]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · unfold ol1Step; rw [hTb]
    have hge := sm_shrinkTau_ge_of_add_le (tau := tau) (y := (396 : ℝ) / 871) (c := (45 : ℝ) / 100)
      (by norm_num) (by linarith)
    linarith
  · unfold ol1Step; rw [hTw]
    have hle := sm_shrinkTau_le_self_of_nonneg htau0 (by norm_num : (0 : ℝ) ≤ 396 / 1531)
    linarith
  · unfold ol1Step; rw [hTm]
    have hge := sm_shrinkTau_ge_of_add_le (tau := tau) (y := (198 : ℝ) / 353) (c := (55 : ℝ) / 100)
      (by norm_num) (by linarith)
    linarith

/-- **SM_13 (Wrong-Medicine Iatrogenic Backfire II — Fast-Flow Stimulus Accelerates Slow-Stock Collapse vs. Foundation Restoration — Layer A).** -/
theorem sm_wrong_medicine_fast_stimulus_accelerates_slow_stock_collapse_vs_restoration
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000) :
    let G : OneLawHypergraph 2 :=
      ⟨fun k => if k = (0 : Fin 2) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 8, [1]⟩] else []⟩
    let u0 : Fin 2 → ℝ := fun _ => 0
    let u_restore : Fin 2 → ℝ := fun k => if k = 0 then 1 / 2 else 0
    let z_eroded : Fin 2 → ℝ := fun k => if k = 0 then 1 / 4 else 0
    let z_wrong_stim : Fin 2 → ℝ := fun k => if k = 0 then 1 / 4 else 4 / 5
    ol1Step g gL tau G u0 z_wrong_stim 0 < ol1Step g gL tau G u0 z_eroded 0 ∧
    ol1Step g gL tau G u0 z_eroded 0 < 4 / 11 ∧
    1 / 2 < ol1Step g gL tau G u_restore z_eroded 0 := by
  dsimp only
  set G : OneLawHypergraph 2 :=
    ⟨fun k => if k = (0 : Fin 2) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 8, [1]⟩] else []⟩
  set u0 : Fin 2 → ℝ := fun _ => 0
  set u_restore : Fin 2 → ℝ := fun k => if k = 0 then 1 / 2 else 0
  set z_eroded : Fin 2 → ℝ := fun k => if k = 0 then 1 / 4 else 0
  set z_wrong_stim : Fin 2 → ℝ := fun k => if k = 0 then 1 / 4 else 4 / 5
  have hTe : ol1Target g gL G u0 z_eroded 0 = (11 : ℝ) / 43 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u0, z_eroded, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]; norm_num
  have hTw : ol1Target g gL G u0 z_wrong_stim 0 = (55 : ℝ) / 919 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u0, z_wrong_stim, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]; norm_num
  have hTr : ol1Target g gL G u_restore z_eroded 0 = (43 : ℝ) / 75 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G, u_restore, z_eroded, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]; norm_num
  have h_e_ge : (1 / 4 : ℝ) ≤ ol1Step g gL tau G u0 z_eroded 0 := by
    unfold ol1Step; rw [hTe]
    exact sm_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
  have h_w_le : ol1Step g gL tau G u0 z_wrong_stim 0 ≤ (55 : ℝ) / 919 := by
    unfold ol1Step; rw [hTw]
    exact sm_shrinkTau_le_self_of_nonneg htau0 (by norm_num)
  have h_e_le : ol1Step g gL tau G u0 z_eroded 0 ≤ (11 : ℝ) / 43 := by
    unfold ol1Step; rw [hTe]
    exact sm_shrinkTau_le_self_of_nonneg htau0 (by norm_num)
  have h_r_ge : (57 : ℝ) / 100 ≤ ol1Step g gL tau G u_restore z_eroded 0 := by
    unfold ol1Step; rw [hTr]
    exact sm_shrinkTau_ge_of_add_le (by norm_num) (by linarith)
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **SM_14 (Hybrid Morphological Seam Fracture & Proof-Carrying Impedance-Adapter Rescue — Layer A).** -/
theorem sm_hybrid_swarm_to_human_hub_seam_fracture_and_impedance_adapter
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 1000) :
    let G_raw : OneLawHypergraph 5 :=
      ⟨fun k => if k = (0 : Fin 5) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 6, [1]⟩, ⟨.zero, 6, [2]⟩, ⟨.zero, 6, [3]⟩] else []⟩
    let G_adapt : OneLawHypergraph 5 :=
      ⟨fun k => if k = (0 : Fin 5) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 6, [1, 4]⟩, ⟨.zero, 6, [2, 4]⟩, ⟨.zero, 6, [3, 4]⟩] else []⟩
    let u : Fin 5 → ℝ := fun _ => 0
    let z_spam : Fin 5 → ℝ := fun k => if k = 0 then 3 / 4 else if k = 4 then 0 else 4 / 5
    ol1Step g gL tau G_raw u z_spam 0 < 1 / 3 ∧
    3 / 4 < ol1Step g gL tau G_adapt u z_spam 0 := by
  dsimp only
  set G_raw : OneLawHypergraph 5 :=
    ⟨fun k => if k = (0 : Fin 5) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 6, [1]⟩, ⟨.zero, 6, [2]⟩, ⟨.zero, 6, [3]⟩] else []⟩
  set G_adapt : OneLawHypergraph 5 :=
    ⟨fun k => if k = (0 : Fin 5) then [⟨.pos, 8, [0, 0]⟩, ⟨.zero, 6, [1, 4]⟩, ⟨.zero, 6, [2, 4]⟩, ⟨.zero, 6, [3, 4]⟩] else []⟩
  set u : Fin 5 → ℝ := fun _ => 0
  set z_spam : Fin 5 → ℝ := fun k => if k = 0 then 3 / 4 else if k = 4 then 0 else 4 / 5
  have hT_raw : ol1Target g gL G_raw u z_spam 0 = (495 : ℝ) / 2239 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G_raw, u, z_spam, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]; norm_num
  have hT_ad : ol1Target g gL G_adapt u z_spam 0 = (99 : ℝ) / 131 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp [G_adapt, u, z_spam, OneLawTerm.evalProd, TermSign.toReal, hg, hgL]; norm_num
  refine ⟨?_, ?_⟩
  · unfold ol1Step; rw [hT_raw]
    have hle := sm_shrinkTau_le_self_of_nonneg htau0 (by norm_num : (0 : ℝ) ≤ 495 / 2239)
    linarith
  · unfold ol1Step; rw [hT_ad]
    have hge := sm_shrinkTau_ge_of_add_le (tau := tau) (y := (99 : ℝ) / 131) (c := (754 : ℝ) / 1000)
      (by norm_num) (by linarith)
    linarith

end Arche.Calculus.StructuralMorphology
