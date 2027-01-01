import Mathlib
import Arche.Core
import Arche.Calculus.SteeringFoundations3

/-!
# Asynchronous Hypergraph Stepping, Weak Fairness & Monotone BFT Consensus (`Arche.Core.Async`)

Verbatim pure-Mathlib + `Arche.Core` lift of asynchronous stepping (`ol1AsyncStep`,
`ol1AsyncIter`, `WeaklyFair`) from canonical `OneLawSteeringFoundationsPart6` and
pure-excitatory BFT monotonicity/survival (`R37_02`, `R37_03`) from canonical
`OneLawSteeringFoundationsPart9`.
-/

set_option autoImplicit false

namespace Arche.Core.Async

open Arche.Core

/-- Single asynchronous subset & heterogeneous-rate step on `OneLawHypergraph N` (`R15_06` form). -/
noncomputable def ol1AsyncStep {N : ℕ} (g gL tau : ℝ) (G : OneLawHypergraph N)
    (S : Fin N → Bool) (r : Fin N → ℝ) (u z : Fin N → ℝ) (i : Fin N) : ℝ :=
  if S i then (1 - r i) * z i + r i * ol1Step g gL tau G u z i else z i

/-- Asynchronous trajectory from `z0` under schedule `S : ℕ → Fin N → Bool` and rate stream `r`. -/
noncomputable def ol1AsyncIter {N : ℕ} (g gL tau : ℝ) (G : OneLawHypergraph N)
    (S : ℕ → Fin N → Bool) (r : ℕ → Fin N → ℝ) (u : ℕ → Fin N → ℝ) (z0 : Fin N → ℝ) :
    ℕ → Fin N → ℝ
  | 0 => z0
  | t + 1 => ol1AsyncStep g gL tau G (S t) (r t) (u t) (ol1AsyncIter g gL tau G S r u z0 t)

/-- A node scheduler `S` is weakly fair iff every coordinate `i : Fin N` fires infinitely often. -/
def WeaklyFair {N : ℕ} (S : ℕ → Fin N → Bool) : Prop :=
  ∀ (t0 : ℕ) (i : Fin N), ∃ t : ℕ, t0 ≤ t ∧ S t i = true

/-- **R37_02 (Pure-Excitatory Positive-Cone Hypergraph Global State & Input Monotonicity — Layer A).**
    On any `OneLawHypergraph N` whose incoming edges at `i` are purely excitatory (`e.sign = .pos`,
    `0 ≤ g, 0 < gL, 0 ≤ tau`), `ol1Step` is globally non-negative and monotone non-decreasing in both
    external drive (`0 ≤ u1 i ≤ u2 i`) and state (`∀ j, 0 ≤ z1 j ≤ z2 j`). -/
theorem r37_bft_pure_excitatory_hypergraph_global_state_monotonicity
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau : ℝ)
    (hg : 0 ≤ g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (u1 u2 z1 z2 : Fin N → ℝ) (i : Fin N)
    (hexc : ∀ e ∈ G.incoming i, e.sign = TermSign.pos)
    (hu1 : 0 ≤ u1 i) (hu12 : u1 i ≤ u2 i)
    (hz1 : ∀ j : Fin N, 0 ≤ z1 j) (hz12 : ∀ j : Fin N, z1 j ≤ z2 j) :
    0 ≤ ol1Step g gL tau G u1 z1 i ∧
    ol1Step g gL tau G u1 z1 i ≤ ol1Step g gL tau G u2 z2 i := by
  have hprod_mono : ∀ fs : List (Fin N),
      0 ≤ (fs.map z1).prod ∧ (fs.map z1).prod ≤ (fs.map z2).prod := by
    intro fs
    induction fs with
    | nil => simp
    | cons j rest ih =>
      simp only [List.map_cons, List.prod_cons]
      have hzj2 : 0 ≤ z2 j := le_trans (hz1 j) (hz12 j)
      exact ⟨mul_nonneg (hz1 j) ih.1, mul_le_mul (hz12 j) ih.2 ih.1 hzj2⟩
  have hsum_mono : ∀ es : List (OneLawTerm N), (∀ e ∈ es, e.sign = TermSign.pos) →
      let s1 := (es.map fun e => e.sign.toReal * (e.mult : ℝ) * e.evalProd z1).sum
      let d1 := (es.map fun e => (e.mult : ℝ) * |e.evalProd z1|).sum
      let s2 := (es.map fun e => e.sign.toReal * (e.mult : ℝ) * e.evalProd z2).sum
      let d2 := (es.map fun e => (e.mult : ℝ) * |e.evalProd z2|).sum
      0 ≤ s1 ∧ s1 = d1 ∧ s2 = d2 ∧ s1 ≤ s2 := by
    intro es hes
    induction es with
    | nil => simp
    | cons e tl ih =>
      obtain ⟨hs1_nn, hsd1, hsd2, hs12⟩ := ih (fun e' he' => hes e' (List.mem_cons_of_mem e he'))
      have hsign := hes e List.mem_cons_self
      obtain ⟨hp1_nn, hp12⟩ := hprod_mono e.factors
      have hp1_ev : 0 ≤ e.evalProd z1 := hp1_nn
      have hp12_ev : e.evalProd z1 ≤ e.evalProd z2 := hp12
      have hp2_ev : 0 ≤ e.evalProd z2 := le_trans hp1_ev hp12_ev
      dsimp only
      simp only [List.map_cons, List.sum_cons]
      rw [hsign, show TermSign.pos.toReal = 1 from rfl, one_mul,
          abs_of_nonneg hp1_ev, abs_of_nonneg hp2_ev]
      have hme_nn : 0 ≤ (e.mult : ℝ) * e.evalProd z1 :=
        mul_nonneg (Nat.cast_nonneg _) hp1_ev
      have hme_le : (e.mult : ℝ) * e.evalProd z1 ≤ (e.mult : ℝ) * e.evalProd z2 :=
        mul_le_mul_of_nonneg_left hp12_ev (Nat.cast_nonneg _)
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨hS1_nn, hSD1, hSD2, hS12⟩ := hsum_mono (G.incoming i) hexc
  have hu2_nn : 0 ≤ u2 i := le_trans hu1 hu12
  have ht1_eq : ol1Target g gL G u1 z1 i =
      (u1 i + g * G.signedSum z1 i) / (gL + (u1 i + g * G.signedSum z1 i)) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    rw [abs_of_nonneg hu1, ← hSD1]; ring
  have ht2_eq : ol1Target g gL G u2 z2 i =
      (u2 i + g * G.signedSum z2 i) / (gL + (u2 i + g * G.signedSum z2 i)) := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    rw [abs_of_nonneg hu2_nn, ← hSD2]; ring
  set X1 := u1 i + g * G.signedSum z1 i
  set X2 := u2 i + g * G.signedSum z2 i
  have hX1_nn : 0 ≤ X1 := add_nonneg hu1 (mul_nonneg hg hS1_nn)
  have hX12 : X1 ≤ X2 := add_le_add hu12 (mul_le_mul_of_nonneg_left hS12 hg)
  have hden1 : 0 < gL + X1 := by linarith
  have hden2 : 0 < gL + X2 := by linarith
  have hy1_nn : 0 ≤ X1 / (gL + X1) := div_nonneg hX1_nn hden1.le
  have hy12 : X1 / (gL + X1) ≤ X2 / (gL + X2) := by
    rw [div_le_div_iff₀ hden1 hden2]; nlinarith
  unfold ol1Step
  rw [ht1_eq, ht2_eq]
  refine ⟨?_, ?_⟩
  · unfold shrinkTau; split_ifs with hA hB <;> linarith
  · unfold shrinkTau; split_ifs with hA hB hC hD <;> linarith

/-- **R37_03 (All-Time Async BFT `1`-Consensus Survival Under Arbitrary Byzantine Silence, Surge & Churn — Layer A).**
    On any pure-excitatory `OneLawHypergraph N` (`e.sign = .pos`, `0 < g, 0 < gL, 0 ≤ tau`), if the
    silent-traitor floor `zFloor = fun j => if Honest j then zhi else 0` (`0 ≤ zhi`) self-sustains on
    `Honest` (`∀ h, Honest h → zhi ≤ ol1Step g gL tau G 0 zFloor h`), then across **ALL `t ∈ ℕ`**,
    **ALL async schedules `S`**, **ALL leaky rates `r t i ∈ (0, 1]`**, and **ARBITRARY non-negative
    Byzantine traitor churn `u t b ≥ 0`**, every honest node maintains `zhi ≤ ol1AsyncIter ... t h < 1`! -/
theorem r37_bft_quorum_all_time_async_one_consensus_under_arbitrary_byzantine_churn
    {N : ℕ} (G : OneLawHypergraph N) (Honest : Fin N → Prop) [DecidablePred Honest]
    (g gL tau zhi : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hzhi : 0 ≤ zhi)
    (hexc : ∀ i : Fin N, ∀ e ∈ G.incoming i, e.sign = TermSign.pos)
    (hfloor_hold : ∀ h : Fin N, Honest h →
      zhi ≤ ol1Step g gL tau G (fun _ => 0) (fun j => if Honest j then zhi else 0) h)
    (S : ℕ → Fin N → Bool) (r : ℕ → Fin N → ℝ) (u : ℕ → Fin N → ℝ) (z0 : Fin N → ℝ)
    (hr0 : ∀ t i, 0 < r t i) (hr1 : ∀ t i, r t i ≤ 1)
    (hu : ∀ t i, 0 ≤ u t i)
    (hz0_nn : ∀ i, 0 ≤ z0 i) (hz0_lt1 : ∀ i, z0 i < 1)
    (hz0_hon : ∀ h : Fin N, Honest h → zhi ≤ z0 h) :
    ∀ t : ℕ,
      (∀ i : Fin N, 0 ≤ ol1AsyncIter g gL tau G S r u z0 t i ∧
        ol1AsyncIter g gL tau G S r u z0 t i < 1) ∧
      (∀ h : Fin N, Honest h → zhi ≤ ol1AsyncIter g gL tau G S r u z0 t h) := by
  have hposG : ∀ i : Fin N, ∀ e ∈ G.incoming i, e.sign ≠ TermSign.neg := by
    intro i e he; rw [hexc i e he]; decide
  set zFloor : Fin N → ℝ := fun j => if Honest j then zhi else 0
  have hzFloor_nn : ∀ j : Fin N, 0 ≤ zFloor j := by
    intro j; dsimp only [zFloor]; split_ifs <;> linarith
  intro t
  induction t with
  | zero => exact ⟨fun i => ⟨hz0_nn i, hz0_lt1 i⟩, hz0_hon⟩
  | succ t ih =>
    set zt := ol1AsyncIter g gL tau G S r u z0 t
    have hbox_next : ∀ i : Fin N, 0 ≤ ol1AsyncIter g gL tau G S r u z0 (t + 1) i ∧
        ol1AsyncIter g gL tau G S r u z0 (t + 1) i < 1 := by
      intro i
      have hstep :=
        Arche.Calculus.SteeringFoundations3.r15_arbitrary_async_subset_leaky_step_preserves_positive_cone
          N G g gL tau hg hgL htau hposG (fun j => S t j = true) (r t) (hr0 t) (hr1 t)
          (u t) zt (hu t) (fun j => (ih.1 j).1) (fun j => (ih.1 j).2) i
      simpa only [ol1AsyncIter, ol1AsyncStep] using hstep
    refine ⟨hbox_next, fun h hh => ?_⟩
    have hzFloor_le : ∀ j : Fin N, zFloor j ≤ zt j := by
      intro j; dsimp only [zFloor]
      split_ifs with hj
      · exact ih.2 j hj
      · exact (ih.1 j).1
    have hmono := (r37_bft_pure_excitatory_hypergraph_global_state_monotonicity
      G g gL tau hg.le hgL htau (fun _ => 0) (u t) zFloor zt h (hexc h)
      le_rfl (hu t h) hzFloor_nn hzFloor_le).2
    have hstep_ge : zhi ≤ ol1Step g gL tau G (u t) zt h := le_trans (hfloor_hold h hh) hmono
    have hcur_ge : zhi ≤ zt h := ih.2 h hh
    simp only [ol1AsyncIter, ol1AsyncStep]
    split_ifs with hSt
    · have hr_pos : 0 ≤ r t h := (hr0 t h).le
      have h1r_nn : 0 ≤ 1 - r t h := sub_nonneg.2 (hr1 t h)
      nlinarith
    · exact hcur_ge

end Arche.Core.Async
