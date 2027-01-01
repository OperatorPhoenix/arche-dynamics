import Mathlib
import Arche.Core
import Arche.Calculus.SteeringFoundations1
import Arche.Core.Async
import Arche.Calculus.CausalEmergenceAndReadout
import Arche.Calculus.StructuralMorphology

/-!
# Master Parametric Structural Laws (`MSL_1`–`MSL_7`, `Arche.Seeds.MasterSeedLaws`)

Machine-checked (`0 sorry`, standard axioms `[Classical.choice, Quot.sound, propext]`)
pure parametric theorems of Saturating Hypergraph Dynamics (`ARCHĒ`):
- `MSL_1`: Zero-factor multiplicative firewall & sync/async capability diode.
- `MSL_2`: Quadratic saddle-node rim (`c*(m_s, 0) = m_s/4`, `6/11` at `τ = 0`) & holding.
- `MSL_3`: Positive-cone relative-complement bandpass (`A ∧ ¬B`).
- `MSL_4`: Weber–Fechner scale invariance & `O(1/M)` saturation compression.
- `MSL_5`: Hypergraph hitting-set quorum separation & degree-`k` polynomial wall.
- `MSL_6`: Categorical quotient semiconjugacy & CEGAR leakage refutation.
- `MSL_7`: Convex relaxation separatrix invariance, two-timescale hysteretic tipping,
  multi-channel kernel rescue & costly-signaling separation.

*(The 7 cross-domain `msl*_bridge_*` corollaries remain in `ATLAS-CORE` / downstream
cross-pillar bridges.)*
-/

set_option autoImplicit false

namespace Arche.Seeds.MasterSeedLaws

open Real
open Arche.Core
open Arche.Calculus.SteeringFoundations1
open Arche.Core.Async
open Arche.Calculus.CausalEmergenceAndReadout
open Arche.Calculus.StructuralMorphology

/-! ## §0. Shared Arithmetic & Shrinkage Helpers -/

private lemma msl_shrinkTau_zero {tau : ℝ} (htau : 0 ≤ tau) : shrinkTau tau 0 = 0 := by
  unfold shrinkTau
  rw [if_neg (not_lt.2 htau), if_neg (by linarith)]

private lemma msl_shrinkTau_le_self {tau y : ℝ} (htau : 0 ≤ tau) (hy : 0 ≤ y) :
    shrinkTau tau y ≤ y := by
  unfold shrinkTau
  split_ifs <;> linarith

private lemma msl_shrinkTau_ge_of_add_le {tau y c : ℝ} (hc : 0 < c) (hle : c + tau ≤ y) :
    c ≤ shrinkTau tau y := by
  have hgt : tau < y := by linarith
  unfold shrinkTau
  rw [if_pos hgt]
  linarith

private lemma msl_shrinkTau_eq_zero_of_nonneg_le {tau y : ℝ}
    (htau : 0 ≤ tau) (hy0 : 0 ≤ y) (hyle : y ≤ tau) :
    shrinkTau tau y = 0 := by
  unfold shrinkTau
  have h1 : ¬ (tau < y) := not_lt.2 hyle
  have h2 : ¬ (y < -tau) := by linarith
  rw [if_neg h1, if_neg h2]

private lemma msl_div_mono_num_den {g gL a1 a2 d1 d2 : ℝ}
    (hg : 0 < g) (hgL : 0 < gL) (ha1 : 0 ≤ a1) (ha : a1 ≤ a2) (hd2 : 0 ≤ d2) (hd : d2 ≤ d1) :
    (g * a1) / (gL + g * (a1 + d1)) ≤ (g * a2) / (gL + g * (a2 + d2)) := by
  have ha2 : 0 ≤ a2 := ha1.trans ha
  have hd1 : 0 ≤ d1 := hd2.trans hd
  have hden1 : 0 < gL + g * (a1 + d1) := by nlinarith
  have hden2 : 0 < gL + g * (a2 + d2) := by nlinarith
  rw [div_le_div_iff₀ hden1 hden2]
  have h1 : 0 ≤ g * gL * (a2 - a1) := mul_nonneg (mul_nonneg hg.le hgL.le) (by linarith)
  have h2 : 0 ≤ g * g * (a2 * d1 - a1 * d2) := mul_nonneg (mul_nonneg hg.le hg.le) (by nlinarith)
  linarith

private lemma msl_list_prod_abs_le_one {N : ℕ} (z : Fin N → ℝ) (hz : ∀ j, |z j| ≤ 1)
    (l : List (Fin N)) : |(l.map z).prod| ≤ 1 := by
  induction l with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons, List.prod_cons, abs_mul]
    calc |z j| * |(js.map z).prod| ≤ 1 * 1 :=
        mul_le_mul (hz j) ih (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1

private lemma msl_list_sum_le_of_forall_le {α : Type*} (l : List α) (f g : α → ℝ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

/-! ## §1. `MSL_1` — Parametric Multiplicative Zero-Factor Firewall & All-Time Sync/Async Capability Diode -/

/-- **`MSL_1a` (Parametric Multiplicative Zero-Factor Step Firewall):**
If external drive `u i = 0` and every active (`sign ≠ .zero`) incoming hyperedge carries a
quiescent factor `z j = 0`, then both `signedSum z i = 0` and `ol1Step g gL tau G u z i = 0`,
regardless of unbounded magnitudes on all other coordinates or active pure-denominator shunts. -/
theorem msl1_zero_factor_step_firewall
    {N : ℕ} (g gL tau : ℝ) (htau : 0 ≤ tau)
    (G : OneLawHypergraph N) (u z : Fin N → ℝ) (i : Fin N)
    (hu : u i = 0)
    (hgated : ∀ e ∈ G.incoming i, e.sign ≠ .zero → ∃ j ∈ e.factors, z j = 0) :
    G.signedSum z i = 0 ∧ ol1Step g gL tau G u z i = 0 := by
  have hS : G.signedSum z i = 0 := by
    unfold OneLawHypergraph.signedSum
    refine List.sum_eq_zero fun x hx => ?_
    rcases List.mem_map.1 hx with ⟨e, he, rfl⟩
    by_cases hs : e.sign = .zero
    · simp [hs, TermSign.toReal]
    · obtain ⟨j, hj, hzj⟩ := hgated e he hs
      rw [e.evalProd_eq_zero_of_mem z hj hzj, mul_zero]
  refine ⟨hS, ?_⟩
  unfold ol1Step ol1Target
  rw [hu, hS, mul_zero, add_zero, zero_div]
  exact msl_shrinkTau_zero htau

/-- **`MSL_1b` (All-Time Synchronous & Asynchronous Capability Diode Under Arbitrary Schedules):**
For any closed diode subset `D : Finset (Fin N)` (every active incoming hyperedge of every `i ∈ D`
carries at least one factor in `D`, and `u t i = 0` on `D`), starting quiescent on `D` (`z0 i = 0`)
locks `z_t(i) = 0` for ALL `t : ℕ`, ALL `i ∈ D`, ALL asynchronous schedules `S : ℕ → Fin N → Bool`,
ALL heterogeneous update rates `r : ℕ → Fin N → ℝ`, and arbitrary unbounded surges outside `D`. -/
theorem msl1_all_time_sync_and_async_capability_diode
    {N : ℕ} (g gL tau : ℝ) (htau : 0 ≤ tau)
    (G : OneLawHypergraph N) (D : Finset (Fin N))
    (S : ℕ → Fin N → Bool) (r : ℕ → Fin N → ℝ)
    (u : ℕ → Fin N → ℝ) (z0 : Fin N → ℝ)
    (hz0 : ∀ i ∈ D, z0 i = 0)
    (hu : ∀ t : ℕ, ∀ i ∈ D, u t i = 0)
    (hclosed : ∀ i ∈ D, ∀ e ∈ G.incoming i, e.sign ≠ .zero → ∃ j ∈ D, j ∈ e.factors) :
    (∀ t : ℕ, ∀ i ∈ D, ol1Iter g gL tau G u z0 t i = 0) ∧
    (∀ t : ℕ, ∀ i ∈ D, ol1AsyncIter g gL tau G S r u z0 t i = 0) := by
  constructor
  · intro t
    induction t with
    | zero => exact hz0
    | succ t ih =>
      intro i hi
      dsimp only [ol1Iter]
      exact (msl1_zero_factor_step_firewall g gL tau htau G (u t) _ i (hu t i hi)
        fun e he hs => let ⟨j, hjD, hjf⟩ := hclosed i hi e he hs; ⟨j, hjf, ih j hjD⟩).2
  · intro t
    induction t with
    | zero => exact hz0
    | succ t ih =>
      intro i hi
      dsimp only [ol1AsyncIter, ol1AsyncStep]
      have hstep0 : ol1Step g gL tau G (u t) (ol1AsyncIter g gL tau G S r u z0 t) i = 0 :=
        (msl1_zero_factor_step_firewall g gL tau htau G (u t) _ i (hu t i hi)
          fun e he hs => let ⟨j, hjD, hjf⟩ := hclosed i hi e he hs; ⟨j, hjf, ih j hjD⟩).2
      split_ifs
      · rw [ih i hi, hstep0]; ring
      · exact ih i hi

/-- **`MSL_1c` (Powered Coincidence Ignition Companion):**
When a single positive coincidence term `⟨.pos, m, factors⟩` has `u i = 0` and factor product
`≥ prod_lo ≥ 0` clearing threshold headroom `out_lo + tau`, `ol1Step` ignites `≥ out_lo`. -/
theorem msl1_powered_coincidence_ignition_companion
    {N : ℕ} (g gL tau prod_lo out_lo : ℝ) (m : ℕ) (factors : List (Fin N))
    (G : OneLawHypergraph N) (u z : Fin N → ℝ) (i : Fin N)
    (hg : 0 < g) (hgL : 0 < gL) (hout : 0 < out_lo)
    (hG : G.incoming i = [⟨.pos, m, factors⟩]) (hu : u i = 0)
    (hprod0 : 0 ≤ prod_lo) (hprod : prod_lo ≤ (factors.map z).prod)
    (hdrive : out_lo + tau ≤ (g * ((m : ℝ) * prod_lo)) / (gL + g * ((m : ℝ) * prod_lo))) :
    out_lo ≤ ol1Step g gL tau G u z i := by
  have hp_nn : 0 ≤ (factors.map z).prod := hprod0.trans hprod
  have hS : G.signedSum z i = (m : ℝ) * (factors.map z).prod := by
    unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
    rw [hG]; simp [TermSign.toReal]
  have hD : G.denomSum z i = (m : ℝ) * (factors.map z).prod := by
    unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
    rw [hG]; simp [abs_of_nonneg hp_nn]
  have hT : ol1Target g gL G u z i =
      (g * ((m : ℝ) * (factors.map z).prod)) / (gL + g * ((m : ℝ) * (factors.map z).prod)) := by
    unfold ol1Target; rw [hu, hS, hD]; simp
  have hmono :
      (g * ((m : ℝ) * prod_lo)) / (gL + g * ((m : ℝ) * prod_lo)) ≤
        (g * ((m : ℝ) * (factors.map z).prod)) / (gL + g * ((m : ℝ) * (factors.map z).prod)) := by
    simpa [add_zero] using msl_div_mono_num_den hg hgL
      (mul_nonneg (Nat.cast_nonneg m) hprod0)
      (mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg m)) le_rfl le_rfl
  unfold ol1Step
  rw [hT]
  exact msl_shrinkTau_ge_of_add_le hout (hdrive.trans hmono)

/-! ## §2. `MSL_2` — Parametric Quadratic Saddle-Node Latch Discriminant & Universal Denominator Rim -/

/-- **`MSL_2a` (Parametric Quadratic Saddle-Node Latch Discriminant & Universal Rim `D_ext ≷ m_s / 4 - gL / g`):**
For any positive `(g, gL, m_s)` and non-negative external shunt load `D_ext`:
1. **Below rim (`D_ext < m_s / 4 - gL / g`):** real separatrix `zm < 1/2` and stable latch `zp > 1/2`
   exist as exact fixed points (`f(zm) = zm`, `f(zp) = zp`), and `1/2 < f(1/2)` (positive holding margin).
2. **At exact rim (`D_ext = m_s / 4 - gL / g`):** `f(1/2) = 1/2` is the unique tangent fixed point,
   and `f(z) < z` for every `z > 0, z ≠ 1/2`.
3. **Above rim (`m_s / 4 - gL / g < D_ext`):** strict 1-step sub-separatrix collapse `f(z) < z`
   for EVERY `z > 0`. -/
theorem msl2_quadratic_saddle_node_rim_holding_vs_collapse
    (g gL m_s D_ext : ℝ) (hg : 0 < g) (hgL : 0 < gL) (hms : 0 < m_s) (hD : 0 ≤ D_ext) :
    let f : ℝ → ℝ := fun z => (g * m_s * z ^ 2) / (gL + g * (m_s * z ^ 2 + D_ext))
    (D_ext < m_s / 4 - gL / g →
      let disc := Real.sqrt (1 - 4 * (gL + g * D_ext) / (g * m_s))
      let zm := (1 - disc) / 2
      let zp := (1 + disc) / 2
      0 < zm ∧ zm < 1 / 2 ∧ 1 / 2 < zp ∧ zp < 1 ∧
      f zm = zm ∧ f zp = zp ∧ 1 / 2 < f (1 / 2)) ∧
    (D_ext = m_s / 4 - gL / g →
      f (1 / 2) = 1 / 2 ∧ ∀ z : ℝ, 0 < z → z ≠ 1 / 2 → f z < z) ∧
    (m_s / 4 - gL / g < D_ext →
      ∀ z : ℝ, 0 < z → f z < z) := by
  dsimp only
  have hgm : 0 < g * m_s := mul_pos hg hms
  have hden_pos : ∀ z : ℝ, 0 < gL + g * (m_s * z ^ 2 + D_ext) := fun z => by
    have h1 : 0 ≤ m_s * z ^ 2 := mul_nonneg hms.le (sq_nonneg z)
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    have hcrit : 4 * (gL + g * D_ext) < g * m_s := by
      have hmul := mul_lt_mul_of_pos_left hlt hg
      field_simp [hg.ne'] at hmul
      linarith
    have hroots := r0_single_node_k2_exact_saddle_node_roots g gL m_s D_ext hg hgL hms hD hcrit
    dsimp only at hroots
    have hhalf : 1 / 2 < (g * m_s * (1 / 2) ^ 2) / (gL + g * (m_s * (1 / 2) ^ 2 + D_ext)) := by
      rw [lt_div_iff₀ (hden_pos (1 / 2))]
      linarith
    exact ⟨hroots.1, hroots.2.1, hroots.2.2.1, hroots.2.2.2.1,
      hroots.2.2.2.2.1, hroots.2.2.2.2.2, hhalf⟩
  · intro heq
    have hcrit_eq : 4 * (gL + g * D_ext) = g * m_s := by
      have hmul := congrArg (fun x => g * x) heq
      field_simp [hg.ne'] at hmul
      linarith
    constructor
    · rw [div_eq_iff (hden_pos (1 / 2)).ne']
      linarith
    · intro z hz hne
      rw [div_lt_iff₀ (hden_pos z)]
      have hsq : 0 < (z - 1 / 2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hne)
      have hid : z * (gL + g * (m_s * z ^ 2 + D_ext)) - g * m_s * z ^ 2 =
          g * m_s * z * (z - 1 / 2) ^ 2 := by nlinarith
      have hpos : 0 < g * m_s * z * (z - 1 / 2) ^ 2 := mul_pos (mul_pos hgm hz) hsq
      linarith
  · intro hgt z hz
    rw [div_lt_iff₀ (hden_pos z)]
    have hcrit_gt : g * m_s < 4 * (gL + g * D_ext) := by
      have hmul := mul_lt_mul_of_pos_left hgt hg
      field_simp [hg.ne'] at hmul
      linarith
    have hsq : 0 ≤ (z - 1 / 2) ^ 2 := sq_nonneg (z - 1 / 2)
    have hq : g * m_s * (z - z ^ 2) ≤ g * m_s / 4 := by nlinarith
    have hgap : g * m_s * (z - z ^ 2) < gL + g * D_ext := by linarith
    have hmul := mul_lt_mul_of_pos_left hgap hz
    nlinarith

/-- **`MSL_2b` (All-Time `OneLawHypergraph` Latch Holding Invariant Below Rim):**
If node `i` has incoming edges `⟨.pos, m_s, [i, i]⟩ :: shunts` where every edge in `shunts` is a
pure-denominator shunt (`sign = .zero`) with total multiplicity `M_sh := (shunts.map (fun e => (e.mult : ℝ))).sum`,
and `z_hold > 0` clears the shrinkage headroom against worst-case unit-box load `M_sh`, then starting
from `|z0 j| ≤ 1` and `z_hold ≤ z0 i` guarantees `z_hold ≤ ol1Iter g gL tau G u z0 t i` for ALL `t : ℕ`,
regardless of arbitrary activity across the rest of the hypergraph! -/
theorem msl2_all_time_hypergraph_latch_holding_below_rim
    {N : ℕ} (g gL tau z_hold : ℝ) (m_s : ℕ) (shunts : List (OneLawTerm N))
    (G : OneLawHypergraph N) (i : Fin N) (u : ℕ → Fin N → ℝ) (z0 : Fin N → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hhold_pos : 0 < z_hold)
    (hG : G.incoming i = ⟨.pos, m_s, [i, i]⟩ :: shunts)
    (hshunts : ∀ e ∈ shunts, e.sign = .zero)
    (hu : ∀ t : ℕ, u t i = 0)
    (hz0_box : ∀ j : Fin N, |z0 j| ≤ 1)
    (hz0_i : z_hold ≤ z0 i)
    (hmargin :
      z_hold + tau ≤
        (g * ((m_s : ℝ) * z_hold ^ 2)) /
          (gL + g * ((m_s : ℝ) * z_hold ^ 2 + (shunts.map fun e => (e.mult : ℝ)).sum))) :
    ∀ t : ℕ, z_hold ≤ ol1Iter g gL tau G u z0 t i := by
  have hstep_box : ∀ t : ℕ, ∀ j : Fin N, |ol1Iter g gL tau G u z0 t j| ≤ 1 := by
    intro t
    cases t with
    | zero => exact hz0_box
    | succ t =>
      intro j
      exact (ol1Step_abs_lt_one g gL tau hg.le hgL htau G (u t) _ j).le
  intro t
  induction t with
  | zero => exact hz0_i
  | succ t ih =>
    set z := ol1Iter g gL tau G u z0 t
    have hzi_nn : 0 ≤ z i := hhold_pos.le.trans ih
    have hS_sh : (shunts.map fun e => e.sign.toReal * (e.mult : ℝ) * e.evalProd z).sum = 0 := by
      refine List.sum_eq_zero fun x hx => ?_
      rcases List.mem_map.1 hx with ⟨e, he, rfl⟩
      simp [hshunts e he, TermSign.toReal]
    have hS : G.signedSum z i = (m_s : ℝ) * (z i) ^ 2 := by
      unfold OneLawHypergraph.signedSum
      rw [hG, List.map_cons, List.sum_cons, hS_sh, add_zero]
      simp [TermSign.toReal, OneLawTerm.evalProd, sq]
    set D_sh : ℝ := (shunts.map fun e => (e.mult : ℝ) * |e.evalProd z|).sum
    set M_sh : ℝ := (shunts.map fun e => (e.mult : ℝ)).sum
    have hD_sh_nn : 0 ≤ D_sh := List.sum_nonneg fun x hx => by
      rcases List.mem_map.1 hx with ⟨e, _, rfl⟩
      exact mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
    have hD_sh_le : D_sh ≤ M_sh := by
      refine msl_list_sum_le_of_forall_le shunts _ _ fun e _ => ?_
      have habs : |e.evalProd z| ≤ 1 := msl_list_prod_abs_le_one z (hstep_box t) e.factors
      calc (e.mult : ℝ) * |e.evalProd z| ≤ (e.mult : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left habs (Nat.cast_nonneg _)
        _ = (e.mult : ℝ) := mul_one _
    have hD : G.denomSum z i = (m_s : ℝ) * (z i) ^ 2 + D_sh := by
      unfold OneLawHypergraph.denomSum
      rw [hG, List.map_cons, List.sum_cons]
      have hsq_nn : 0 ≤ z i * (z i * 1) := by positivity
      change (m_s : ℝ) * |z i * (z i * 1)| + D_sh = (m_s : ℝ) * (z i) ^ 2 + D_sh
      rw [abs_of_nonneg hsq_nn]
      ring
    have hsq_le : z_hold ^ 2 ≤ (z i) ^ 2 := by nlinarith
    have hT : ol1Target g gL G (u t) z i =
        (g * ((m_s : ℝ) * (z i) ^ 2)) / (gL + g * ((m_s : ℝ) * (z i) ^ 2 + D_sh)) := by
      unfold ol1Target
      rw [hu t, abs_zero, hS, hD]; ring
    have hmono := msl_div_mono_num_den hg hgL
      (mul_nonneg (Nat.cast_nonneg m_s) (sq_nonneg z_hold))
      (mul_le_mul_of_nonneg_left hsq_le (Nat.cast_nonneg m_s))
      hD_sh_nn hD_sh_le
    dsimp only [ol1Iter, ol1Step]
    rw [hT]
    exact msl_shrinkTau_ge_of_add_le hhold_pos (hmargin.trans hmono)

/-- **`MSL_2c` (Canonical `(g = 11/32, gL = 1/2, m_s = 8)` Universal `6/11` Headroom Rim):**
At canonical parameters, the exact saddle-node rim is `m_s / 4 - gL / g = 6 / 11`: any load
`D_ext < 6/11` sustains `1/2 < f(1/2)` while any load `D_ext > 6/11` forces strict 1-step collapse
`f(z) < z` for every `z > 0`. -/
theorem msl2_canonical_six_elevenths_rim
    (g gL D_ext z : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2) :
    (8 : ℝ) / 4 - gL / g = 6 / 11 ∧
    (0 ≤ D_ext → D_ext < 6 / 11 →
      1 / 2 < (g * 8 * (1 / 2) ^ 2) / (gL + g * (8 * (1 / 2) ^ 2 + D_ext))) ∧
    (6 / 11 < D_ext → 0 < z →
      (g * 8 * z ^ 2) / (gL + g * (8 * z ^ 2 + D_ext)) < z) := by
  have hrim : (8 : ℝ) / 4 - gL / g = 6 / 11 := by rw [hg, hgL]; norm_num
  have hg_pos : 0 < g := by rw [hg]; norm_num
  have hgL_pos : 0 < gL := by rw [hgL]; norm_num
  refine ⟨hrim, ?_, ?_⟩
  · intro hD0 hDlt
    have h := (msl2_quadratic_saddle_node_rim_holding_vs_collapse g gL 8 D_ext
      hg_pos hgL_pos (by norm_num) hD0).1 (by linarith)
    exact h.2.2.2.2.2.2
  · intro hDgt hz
    have hD0 : 0 ≤ D_ext := by linarith
    exact (msl2_quadratic_saddle_node_rim_holding_vs_collapse g gL 8 D_ext
      hg_pos hgL_pos (by norm_num) hD0).2.2 (by linarith) z hz

/-! ## §3. `MSL_3` — Parametric Positive-Cone Relative-Complement Bandpass (`A ∧ ¬B`) -/

/-- **`MSL_3a` (Parametric Positive-Cone Relative-Complement Bandpass `A ∧ ¬B`, Zero Negative Weights):**
The purely non-negative rational gate `y(A, B) = g * m_e * A^p / (gL + g * (m_e * A^p + m_s * B^q))`
realizes relative complement `A ∧ ¬B` with zero negative weights:
1. Exact `0` when `A = 0` (`p ≥ 1`) for arbitrary `B`;
2. Ignition `≥ theta` across the entire passband `A ≥ a_lo`, `0 ≤ B ≤ b_quiet`;
3. Sub-threshold quench `< theta` (and exact `0` dead-zone quench when target `≤ tau`) whenever
   `0 ≤ A ≤ a_hi` and `B ≥ b_veto`. -/
theorem msl3_positive_cone_relative_complement_bandpass
    (g gL tau m_e m_s a_lo a_hi b_quiet b_veto theta : ℝ) (p q : ℕ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (hme : 0 ≤ m_e) (hms : 0 ≤ m_s) (hp : 1 ≤ p)
    (ha_lo : 0 ≤ a_lo) (hb_v : 0 ≤ b_veto) (htheta : 0 < theta) :
    let bp : ℝ → ℝ → ℝ := fun A B =>
      shrinkTau tau ((g * m_e * A ^ p) / (gL + g * (m_e * A ^ p + m_s * B ^ q)))
    (∀ B : ℝ, bp 0 B = 0) ∧
    (theta + tau ≤ (g * m_e * a_lo ^ p) / (gL + g * (m_e * a_lo ^ p + m_s * b_quiet ^ q)) →
      ∀ A B : ℝ, a_lo ≤ A → 0 ≤ B → B ≤ b_quiet → theta ≤ bp A B) ∧
    ((g * m_e * a_hi ^ p) / (gL + g * (m_e * a_hi ^ p + m_s * b_veto ^ q)) < theta →
      ∀ A B : ℝ, 0 ≤ A → A ≤ a_hi → b_veto ≤ B → bp A B < theta) ∧
    ((g * m_e * a_hi ^ p) / (gL + g * (m_e * a_hi ^ p + m_s * b_veto ^ q)) ≤ tau →
      ∀ A B : ℝ, 0 ≤ A → A ≤ a_hi → b_veto ≤ B → bp A B = 0) := by
  dsimp only
  have hp_ne : p ≠ 0 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B
    rw [zero_pow hp_ne, mul_zero, zero_div]
    exact msl_shrinkTau_zero htau
  · intro hign A B hA hB0 hBq
    have hAp : a_lo ^ p ≤ A ^ p := pow_le_pow_left₀ ha_lo hA p
    have hBq' : B ^ q ≤ b_quiet ^ q := pow_le_pow_left₀ hB0 hBq q
    have hmono :
        (g * (m_e * a_lo ^ p)) / (gL + g * (m_e * a_lo ^ p + m_s * b_quiet ^ q)) ≤
          (g * (m_e * A ^ p)) / (gL + g * (m_e * A ^ p + m_s * B ^ q)) :=
      msl_div_mono_num_den hg hgL
        (mul_nonneg hme (pow_nonneg ha_lo p))
        (mul_le_mul_of_nonneg_left hAp hme)
        (mul_nonneg hms (pow_nonneg hB0 q))
        (mul_le_mul_of_nonneg_left hBq' hms)
    have hrew : (g * m_e * A ^ p) / (gL + g * (m_e * A ^ p + m_s * B ^ q)) =
        (g * (m_e * A ^ p)) / (gL + g * (m_e * A ^ p + m_s * B ^ q)) := by ring
    have hrew0 : (g * m_e * a_lo ^ p) / (gL + g * (m_e * a_lo ^ p + m_s * b_quiet ^ q)) =
        (g * (m_e * a_lo ^ p)) / (gL + g * (m_e * a_lo ^ p + m_s * b_quiet ^ q)) := by ring
    rw [hrew]
    exact msl_shrinkTau_ge_of_add_le htheta ((by rwa [← hrew0] : _ ≤ _).trans hmono)
  · intro hq A B hA0 hAhi hBv
    have hAp : A ^ p ≤ a_hi ^ p := pow_le_pow_left₀ hA0 hAhi p
    have hBv' : b_veto ^ q ≤ B ^ q := pow_le_pow_left₀ hb_v hBv q
    have hB0 : 0 ≤ B := hb_v.trans hBv
    have hmono :
        (g * (m_e * A ^ p)) / (gL + g * (m_e * A ^ p + m_s * B ^ q)) ≤
          (g * (m_e * a_hi ^ p)) / (gL + g * (m_e * a_hi ^ p + m_s * b_veto ^ q)) :=
      msl_div_mono_num_den hg hgL
        (mul_nonneg hme (pow_nonneg hA0 p))
        (mul_le_mul_of_nonneg_left hAp hme)
        (mul_nonneg hms (pow_nonneg hb_v q))
        (mul_le_mul_of_nonneg_left hBv' hms)
    have hden_pos : 0 < gL + g * (m_e * A ^ p + m_s * B ^ q) := by
      have h1 : 0 ≤ m_e * A ^ p := mul_nonneg hme (pow_nonneg hA0 p)
      have h2 : 0 ≤ m_s * B ^ q := mul_nonneg hms (pow_nonneg hB0 q)
      nlinarith
    have hy_nn : 0 ≤ (g * m_e * A ^ p) / (gL + g * (m_e * A ^ p + m_s * B ^ q)) :=
      div_nonneg (mul_nonneg (mul_nonneg hg.le hme) (pow_nonneg hA0 p)) hden_pos.le
    have hle := msl_shrinkTau_le_self htau hy_nn
    have hrew1 : (g * m_e * A ^ p) / (gL + g * (m_e * A ^ p + m_s * B ^ q)) =
        (g * (m_e * A ^ p)) / (gL + g * (m_e * A ^ p + m_s * B ^ q)) := by ring
    have hrew2 : (g * m_e * a_hi ^ p) / (gL + g * (m_e * a_hi ^ p + m_s * b_veto ^ q)) =
        (g * (m_e * a_hi ^ p)) / (gL + g * (m_e * a_hi ^ p + m_s * b_veto ^ q)) := by ring
    rw [hrew1] at hle ⊢
    rw [hrew2] at hq
    exact lt_of_le_of_lt (hle.trans hmono) hq
  · intro hq A B hA0 hAhi hBv
    have hAp : A ^ p ≤ a_hi ^ p := pow_le_pow_left₀ hA0 hAhi p
    have hBv' : b_veto ^ q ≤ B ^ q := pow_le_pow_left₀ hb_v hBv q
    have hB0 : 0 ≤ B := hb_v.trans hBv
    have hmono :
        (g * (m_e * A ^ p)) / (gL + g * (m_e * A ^ p + m_s * B ^ q)) ≤
          (g * (m_e * a_hi ^ p)) / (gL + g * (m_e * a_hi ^ p + m_s * b_veto ^ q)) :=
      msl_div_mono_num_den hg hgL
        (mul_nonneg hme (pow_nonneg hA0 p))
        (mul_le_mul_of_nonneg_left hAp hme)
        (mul_nonneg hms (pow_nonneg hb_v q))
        (mul_le_mul_of_nonneg_left hBv' hms)
    have hden_pos : 0 < gL + g * (m_e * A ^ p + m_s * B ^ q) := by
      have h1 : 0 ≤ m_e * A ^ p := mul_nonneg hme (pow_nonneg hA0 p)
      have h2 : 0 ≤ m_s * B ^ q := mul_nonneg hms (pow_nonneg hB0 q)
      nlinarith
    have hy_nn : 0 ≤ (g * m_e * A ^ p) / (gL + g * (m_e * A ^ p + m_s * B ^ q)) :=
      div_nonneg (mul_nonneg (mul_nonneg hg.le hme) (pow_nonneg hA0 p)) hden_pos.le
    have hrew1 : (g * m_e * A ^ p) / (gL + g * (m_e * A ^ p + m_s * B ^ q)) =
        (g * (m_e * A ^ p)) / (gL + g * (m_e * A ^ p + m_s * B ^ q)) := by ring
    have hrew2 : (g * m_e * a_hi ^ p) / (gL + g * (m_e * a_hi ^ p + m_s * b_veto ^ q)) =
        (g * (m_e * a_hi ^ p)) / (gL + g * (m_e * a_hi ^ p + m_s * b_veto ^ q)) := by ring
    rw [hrew2] at hq
    exact msl_shrinkTau_eq_zero_of_nonneg_le htau hy_nn ((by rw [hrew1] : _ = _).trans_le (hmono.trans hq))

/-- **`MSL_3b` (Layer-A `OneLawHypergraph` Positive-Cone Bandpass Node):**
Realizes `MSL_3` directly on any `OneLawHypergraph N` node `y` with one excitatory monomial
`⟨.pos, m_e, exc⟩` and one pure-denominator veto shunt `⟨.zero, m_s, vet⟩` (zero negative weights). -/
theorem msl3_hypergraph_bandpass_node
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau e_lo e_hi v_quiet v_veto theta : ℝ)
    (m_e m_s : ℕ) (exc vet : List (Fin N)) (y : Fin N) (u : Fin N → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (htheta : 0 < theta)
    (he_lo : 0 ≤ e_lo) (hv_v : 0 ≤ v_veto)
    (hG : G.incoming y = [⟨.pos, m_e, exc⟩, ⟨.zero, m_s, vet⟩])
    (hu : u y = 0) :
    (∀ z : Fin N → ℝ, (∃ j ∈ exc, z j = 0) → ol1Step g gL tau G u z y = 0) ∧
    (theta + tau ≤ (g * ((m_e : ℝ) * e_lo)) / (gL + g * ((m_e : ℝ) * e_lo + (m_s : ℝ) * v_quiet)) →
      ∀ z : Fin N → ℝ, e_lo ≤ (exc.map z).prod → 0 ≤ (vet.map z).prod → (vet.map z).prod ≤ v_quiet →
        theta ≤ ol1Step g gL tau G u z y) ∧
    ((g * ((m_e : ℝ) * e_hi)) / (gL + g * ((m_e : ℝ) * e_hi + (m_s : ℝ) * v_veto)) < theta →
      ∀ z : Fin N → ℝ, 0 ≤ (exc.map z).prod → (exc.map z).prod ≤ e_hi → v_veto ≤ (vet.map z).prod →
        ol1Step g gL tau G u z y < theta) ∧
    ((g * ((m_e : ℝ) * e_hi)) / (gL + g * ((m_e : ℝ) * e_hi + (m_s : ℝ) * v_veto)) ≤ tau →
      ∀ z : Fin N → ℝ, 0 ≤ (exc.map z).prod → (exc.map z).prod ≤ e_hi → v_veto ≤ (vet.map z).prod →
        ol1Step g gL tau G u z y = 0) := by
  have hbp := msl3_positive_cone_relative_complement_bandpass
    g gL tau (m_e : ℝ) (m_s : ℝ) e_lo e_hi v_quiet v_veto theta 1 1
    hg hgL htau (Nat.cast_nonneg m_e) (Nat.cast_nonneg m_s) le_rfl he_lo hv_v htheta
  dsimp only at hbp
  have hstep_eq : ∀ z : Fin N → ℝ, 0 ≤ (exc.map z).prod → 0 ≤ (vet.map z).prod →
      ol1Step g gL tau G u z y =
        shrinkTau tau
          ((g * (m_e : ℝ) * (exc.map z).prod ^ 1) /
            (gL + g * ((m_e : ℝ) * (exc.map z).prod ^ 1 + (m_s : ℝ) * (vet.map z).prod ^ 1))) := by
    intro z he_nn hv_nn
    have hS : G.signedSum z y = (m_e : ℝ) * (exc.map z).prod := by
      unfold OneLawHypergraph.signedSum OneLawTerm.evalProd
      rw [hG]; simp [TermSign.toReal]
    have hD : G.denomSum z y = (m_e : ℝ) * (exc.map z).prod + (m_s : ℝ) * (vet.map z).prod := by
      unfold OneLawHypergraph.denomSum OneLawTerm.evalProd
      rw [hG]; simp [abs_of_nonneg he_nn, abs_of_nonneg hv_nn]
    unfold ol1Step ol1Target
    rw [hu, abs_zero, hS, hD]
    congr 1; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z ⟨j, hj, hzj⟩
    exact (msl1_zero_factor_step_firewall g gL tau htau G u z y hu fun e he hs => by
      rw [hG] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨j, hj, hzj⟩
      · exact absurd rfl hs).2
  · intro hign z hE hV0 hVq
    rw [hstep_eq z (he_lo.trans hE) hV0]
    have hign' : theta + tau ≤
        (g * (m_e : ℝ) * e_lo ^ 1) / (gL + g * ((m_e : ℝ) * e_lo ^ 1 + (m_s : ℝ) * v_quiet ^ 1)) := by
      simpa [pow_one, mul_assoc] using hign
    exact hbp.2.1 hign' _ _ hE hV0 hVq
  · intro hq z hE0 hEhi hVv
    rw [hstep_eq z hE0 (hv_v.trans hVv)]
    have hq' :
        (g * (m_e : ℝ) * e_hi ^ 1) / (gL + g * ((m_e : ℝ) * e_hi ^ 1 + (m_s : ℝ) * v_veto ^ 1)) < theta := by
      simpa [pow_one, mul_assoc] using hq
    exact hbp.2.2.1 hq' _ _ hE0 hEhi hVv
  · intro hq z hE0 hEhi hVv
    rw [hstep_eq z hE0 (hv_v.trans hVv)]
    have hq' :
        (g * (m_e : ℝ) * e_hi ^ 1) / (gL + g * ((m_e : ℝ) * e_hi ^ 1 + (m_s : ℝ) * v_veto ^ 1)) ≤ tau := by
      simpa [pow_one, mul_assoc] using hq
    exact hbp.2.2.2 hq' _ _ hE0 hEhi hVv

/-! ## §4. `MSL_4` — Hyperbolic Möbius / Weber Order Preservation, Scale-Invariance & `O(1/M)` Compression -/

/-- **`MSL_4a` (Hyperbolic Möbius / Weber Strict Order, Homogeneous Scale-Invariance & `O(1/M)` Compression):**
For `h(A, D) = (g * A) / (gL + g * (A + D))` with `g, gL > 0`:
1. **Strict Winner-Order Preservation Under Arbitrary Shared Load `D ≥ 0`:** `A1 < A2 → h(A1, D) < h(A2, D)`;
2. **Homogeneous Scale-Invariance `(c * A, c * D)` (`c > 1, A > 0`):** strictly bounded by the exact
   scale-free ratio `A / (A + D)` with closed-form `O(1/c)` residual `(gL * A) / ((A + D) * (gL + c * g * (A + D)))`;
3. **High-Amplitude `O(1/M)` Weber Saturation Compression (`0 ≤ M ≤ A1 < A2`):**
   `0 < h(A2, D) - h(A1, D) ≤ (gL + g * D) / (gL + g * (M + D))`. -/
theorem msl4_weber_order_scale_invariance_and_compression
    (g gL A1 A2 D c M : ℝ)
    (hg : 0 < g) (hgL : 0 < gL)
    (hD : 0 ≤ D) (hM : 0 ≤ M) (hMA1 : M ≤ A1) (hA1_pos : 0 < A1) (hA12 : A1 < A2) (hc : 1 < c) :
    let h : ℝ → ℝ → ℝ := fun A load => (g * A) / (gL + g * (A + load))
    h A1 D < h A2 D ∧
    h A1 D < h (c * A1) (c * D) ∧
    h (c * A1) (c * D) < A1 / (A1 + D) ∧
    A1 / (A1 + D) - h (c * A1) (c * D) =
      (gL * A1) / ((A1 + D) * (gL + c * g * (A1 + D))) ∧
    h A2 D - h A1 D ≤ (gL + g * D) / (gL + g * (M + D)) := by
  dsimp only
  have hA2_pos : 0 < A2 := hA1_pos.trans hA12
  have hc_pos : 0 < c := by linarith
  have hAD_pos : 0 < A1 + D := by linarith
  have hd1 : 0 < gL + g * (A1 + D) := by nlinarith
  have hd2 : 0 < gL + g * (A2 + D) := by nlinarith
  have hcAD_pos : 0 < c * A1 + c * D := by nlinarith
  have hdc : 0 < gL + g * (c * A1 + c * D) := by nlinarith
  have hdM : 0 < gL + g * (M + D) := by nlinarith
  have hord : (g * A1) / (gL + g * (A1 + D)) < (g * A2) / (gL + g * (A2 + D)) := by
    rw [div_lt_div_iff₀ hd1 hd2]
    have hgap : 0 < g * (gL + g * D) * (A2 - A1) :=
      mul_pos (mul_pos hg (by nlinarith)) (by linarith)
    nlinarith
  have hscale_up : (g * A1) / (gL + g * (A1 + D)) < (g * (c * A1)) / (gL + g * (c * A1 + c * D)) := by
    rw [div_lt_div_iff₀ hd1 hdc]
    have hgap : 0 < g * A1 * gL * (c - 1) := mul_pos (mul_pos (mul_pos hg hA1_pos) hgL) (by linarith)
    nlinarith
  have hscale_lt : (g * (c * A1)) / (gL + g * (c * A1 + c * D)) < A1 / (A1 + D) := by
    rw [div_lt_div_iff₀ hdc hAD_pos]
    have hgap : 0 < A1 * gL := mul_pos hA1_pos hgL
    nlinarith
  have hscale_res :
      A1 / (A1 + D) - (g * (c * A1)) / (gL + g * (c * A1 + c * D)) =
        (gL * A1) / ((A1 + D) * (gL + c * g * (A1 + D))) := by
    have hdc' : gL + c * g * (A1 + D) ≠ 0 := by nlinarith
    have hrew : gL + g * (c * A1 + c * D) = gL + c * g * (A1 + D) := by ring
    rw [hrew]
    field_simp [hAD_pos.ne', hdc']
    ring
  have hcomp :
      (g * A2) / (gL + g * (A2 + D)) - (g * A1) / (gL + g * (A1 + D)) ≤
        (gL + g * D) / (gL + g * (M + D)) := by
    have hlt1 : (g * A2) / (gL + g * (A2 + D)) ≤ 1 := (div_le_one hd2).2 (by nlinarith)
    have hrem : 1 - (g * A1) / (gL + g * (A1 + D)) = (gL + g * D) / (gL + g * (A1 + D)) := by
      rw [sub_eq_iff_eq_add, ← add_div, eq_div_iff hd1.ne']; ring
    have hrem_le : (gL + g * D) / (gL + g * (A1 + D)) ≤ (gL + g * D) / (gL + g * (M + D)) := by
      rw [div_le_div_iff₀ hd1 hdM]
      have hnum_pos : 0 < gL + g * D := by nlinarith
      have hden_le : gL + g * (M + D) ≤ gL + g * (A1 + D) := by nlinarith
      exact mul_le_mul_of_nonneg_left hden_le hnum_pos.le
    linarith
  exact ⟨hord, hscale_up, hscale_lt, hscale_res, hcomp⟩

/-- **`MSL_4b` (Weber Peer-Normalized Contrast Anti-Paralysis & Scale Deconfounding):**
Scaling both signal and peer load by `c > 1` compresses the Weber ratio strictly below the
asymptotic tier-independent ceiling `A / D` while keeping uncompensated extraction `(c * A) / eps`
strictly above `A / D` (unifying `MDS_04` uniform `NO-GO` anti-paralysis and `MC_08` Enron
enterprise-tier size deconfounding). -/
theorem msl4_weber_scale_ratio_deconfounding_and_anti_paralysis
    (A D c eps : ℝ) (hA : 0 < A) (hD : 0 < D) (hc : 1 < c) (he0 : 0 < eps) (he1 : eps < D) :
    (c * A) / (eps + c * D) < A / D ∧
    A / D < (c * A) / eps ∧
    A / (eps + A + A) < A / (eps + A) := by
  have hc_pos : 0 < c := by linarith
  have hden1 : 0 < eps + c * D := by nlinarith
  have hden2 : 0 < eps + A + A := by linarith
  have hden3 : 0 < eps + A := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [div_lt_div_iff₀ hden1 hD]; nlinarith
  · rw [div_lt_div_iff₀ hD he0]
    have h1 : A * eps < A * D := mul_lt_mul_of_pos_left he1 hA
    have h2 : A * D < c * A * D := by nlinarith [mul_pos hA hD]
    linarith
  · rw [div_lt_div_iff₀ hden2 hden3]; nlinarith

/-! ## §5. `MSL_5` — Combinatorial Hypergraph Cover-Free Hitting-Set Quorum Separation & Polynomial Wall -/

/-- Count of hyperedges in `H` fully contained inside active vertex set `S`. -/
def hypergraphHitCount {V : Type*} [DecidableEq V] (H : Finset (Finset V)) (S : Finset V) : ℕ :=
  (H.filter (fun e => e ⊆ S)).card

/-- **`MSL_5a` (Parametric Combinatorial Hypergraph Cover-Free Hitting-Set Quorum Separation):**
Across ANY finite hyperedge family `H : Finset (Finset V)` and any allowed vs. forbidden active sets
`A, B : Finset V`, whenever hitting counts separate across the `MSL_2` saddle-node rim
`(hitCount H A) * w_e < m_s / 4 - gL / g < (hitCount H B) * w_e`, set `A` sustains its latch
(`1/2 < f_A(1/2)`) while set `B` collapses unconditionally (`f_B(z) < z` for all `z > 0`), and
`hitCount H A < hitCount H B` holds combinatorially. -/
theorem msl5_hypergraph_hitting_set_quorum_separation
    {V : Type*} [DecidableEq V] (H : Finset (Finset V)) (A B : Finset V)
    (tau_hold tau_evict : ℕ) (g gL m_s w_e : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (hms : 0 < m_s) (hw : 0 < w_e)
    (hA_cnt : hypergraphHitCount H A ≤ tau_hold)
    (hB_cnt : tau_evict ≤ hypergraphHitCount H B)
    (hhold_rim : (tau_hold : ℝ) * w_e < m_s / 4 - gL / g)
    (hevict_rim : m_s / 4 - gL / g < (tau_evict : ℝ) * w_e) :
    hypergraphHitCount H A < hypergraphHitCount H B ∧
    1 / 2 < (g * m_s * (1 / 2) ^ 2) /
      (gL + g * (m_s * (1 / 2) ^ 2 + (hypergraphHitCount H A : ℝ) * w_e)) ∧
    ∀ z : ℝ, 0 < z →
      (g * m_s * z ^ 2) /
        (gL + g * (m_s * z ^ 2 + (hypergraphHitCount H B : ℝ) * w_e)) < z := by
  have hA_le : (hypergraphHitCount H A : ℝ) * w_e ≤ (tau_hold : ℝ) * w_e :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 hA_cnt) hw.le
  have hB_ge : (tau_evict : ℝ) * w_e ≤ (hypergraphHitCount H B : ℝ) * w_e :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 hB_cnt) hw.le
  have hA_rim : (hypergraphHitCount H A : ℝ) * w_e < m_s / 4 - gL / g := lt_of_le_of_lt hA_le hhold_rim
  have hB_rim : m_s / 4 - gL / g < (hypergraphHitCount H B : ℝ) * w_e := lt_of_lt_of_le hevict_rim hB_ge
  have hcnt_lt : hypergraphHitCount H A < hypergraphHitCount H B := by
    have hmul_lt : (hypergraphHitCount H A : ℝ) * w_e < (hypergraphHitCount H B : ℝ) * w_e :=
      lt_trans hA_rim hB_rim
    have hreal_lt : (hypergraphHitCount H A : ℝ) < (hypergraphHitCount H B : ℝ) :=
      lt_of_mul_lt_mul_right hmul_lt hw.le
    exact Nat.cast_lt.1 hreal_lt
  have hmslA := (msl2_quadratic_saddle_node_rim_holding_vs_collapse g gL m_s
    ((hypergraphHitCount H A : ℝ) * w_e) hg hgL hms
    (mul_nonneg (Nat.cast_nonneg _) hw.le)).1 hA_rim
  have hmslB := (msl2_quadratic_saddle_node_rim_holding_vs_collapse g gL m_s
    ((hypergraphHitCount H B : ℝ) * w_e) hg hgL hms
    (mul_nonneg (Nat.cast_nonneg _) hw.le)).2.2 hB_rim
  exact ⟨hcnt_lt, hmslA.2.2.2.2.2.2, hmslB⟩

/-- **`MSL_5b` (Universal Degree-`≤ k` Polynomial Single-Hop `(k + 1)`-Quorum Obstruction):**
For EVERY arity `k : ℕ`, no single-hop real polynomial `P` of degree `≤ k` that vanishes on all
partial quorum counts `{0, 1, ..., k}` can ignite at full quorum `k + 1`: necessarily `P = 0` and
`P.eval ((k + 1 : ℕ) : ℝ) = 0`. Generalizes `SM_09` (`k = 3`) to all arities `k : ℕ`. -/
theorem msl5_degree_k_polynomial_quorum_obstruction
    (k : ℕ) (P : Polynomial ℝ) (hdeg : P.natDegree ≤ k)
    (hvanish : ∀ i : Fin (k + 1), P.eval ((i : ℕ) : ℝ) = 0) :
    P = 0 ∧ P.eval ((k + 1 : ℕ) : ℝ) = 0 := by
  let S : Finset ℝ := Finset.image (fun i : Fin (k + 1) => ((i : ℕ) : ℝ)) Finset.univ
  have hinj : Function.Injective (fun i : Fin (k + 1) => ((i : ℕ) : ℝ)) := by
    intro a b hab
    exact Fin.ext (Nat.cast_injective hab)
  have hcard : S.card = k + 1 := by
    dsimp only [S]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hroots : ∀ x ∈ S, P.eval x = 0 := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩
    exact hvanish i
  have hP0 : P = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' P S hroots (by omega)
  exact ⟨hP0, by rw [hP0, Polynomial.eval_zero]⟩

/-! ## §6. `MSL_6` — Categorical Zero-Leak Quotient Semiconjugacy & Deterministic CEGAR Refutation -/

/-- General discrete-time trajectory iterator driven by input stream `u : ℕ → U`. -/
def iterStep {S U : Type*} (F : S → U → S) (u : ℕ → U) (s0 : S) : ℕ → S
  | 0 => s0
  | t + 1 => F (iterStep F u s0 t) (u t)

/-- **`MSL_6a` (Categorical Zero-Leak Quotient Trajectory & Word Semiconjugacy):**
Whenever a quotient map `q : S → Q` and input projection `qU : U → Ubar` satisfy one-step
semiconjugacy `q (F s u) = Fbar (q s) (qU u)` and observation factoring `obs s = obsBar (q s)`,
exact commutation holds across ALL time horizons `t : ℕ` and ALL finite input words `ws : List U`. -/
theorem msl6_categorical_quotient_semiconjugacy
    {S Q U Ubar O : Type*}
    (F : S → U → S) (Fbar : Q → Ubar → Q)
    (q : S → Q) (qU : U → Ubar)
    (obs : S → O) (obsBar : Q → O)
    (hstep : ∀ s u, q (F s u) = Fbar (q s) (qU u))
    (hobs : ∀ s, obs s = obsBar (q s))
    (u : ℕ → U) (ws : List U) (s0 : S) (t : ℕ) :
    q (iterStep F u s0 t) = iterStep Fbar (fun n => qU (u n)) (q s0) t ∧
    obs (iterStep F u s0 t) = obsBar (iterStep Fbar (fun n => qU (u n)) (q s0) t) ∧
    q (ws.foldl F s0) = (ws.map qU).foldl Fbar (q s0) ∧
    obs (ws.foldl F s0) = obsBar ((ws.map qU).foldl Fbar (q s0)) := by
  have htraj : ∀ n : ℕ, q (iterStep F u s0 n) = iterStep Fbar (fun k => qU (u k)) (q s0) n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      dsimp only [iterStep]
      rw [hstep, ih]
  have hword : ∀ (l : List U) (s : S), q (l.foldl F s) = (l.map qU).foldl Fbar (q s) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a as ih =>
      intro s
      simp only [List.foldl_cons, List.map_cons]
      rw [ih (F s a), hstep s a]
  exact ⟨htraj t, by rw [hobs, htraj t], hword ws s0, by rw [hobs, hword ws s0]⟩

/-- **`MSL_6b` (Deterministic CEGAR Leaking-Witness Refutation):**
Any merged pair `q s1 = q s2` exhibiting divergent observable traces under some input stream
(at some step `t`) or finite input word `ws` deterministically refutes EVERY candidate sound
quotient dynamics `(Fbar, obsBar)` on `Q`. -/
theorem msl6_cegar_leaking_witness_refutes_quotient
    {S Q U Ubar O : Type*}
    (F : S → U → S) (q : S → Q) (qU : U → Ubar) (obs : S → O)
    (s1 s2 : S) (u : ℕ → U) (t : ℕ)
    (hmerge : q s1 = q s2)
    (hdiv : obs (iterStep F u s1 t) ≠ obs (iterStep F u s2 t)) :
    ¬ ∃ (Fbar : Q → Ubar → Q) (obsBar : Q → O),
        (∀ s a, q (F s a) = Fbar (q s) (qU a)) ∧ (∀ s, obs s = obsBar (q s)) := by
  rintro ⟨Fbar, obsBar, hstep, hobs⟩
  have h1 := (msl6_categorical_quotient_semiconjugacy F Fbar q qU obs obsBar hstep hobs u [] s1 t).2.1
  have h2 := (msl6_categorical_quotient_semiconjugacy F Fbar q qU obs obsBar hstep hobs u [] s2 t).2.1
  rw [hmerge] at h1
  exact hdiv (h1.trans h2.symm)

/-! ## §7. `MSL_7` — Two-Timescale Convex Relaxation, Hysteretic Tipping, Sheaf Kernel Rescue & Farkas Separation -/

/-- **`MSL_7a` (Parametric Two-Timescale Convex Relaxation Fixed-Point & Separatrix Invariance):**
For any rate `r ∈ (0, 1]`, the convex relaxation `z' = (1 - r) * z + r * y` preserves EVERY fixed
point (`z' = z ↔ y = z`), EVERY strict drift direction (`z' < z ↔ y < z` and `z < z' ↔ z < y`),
and EVERY enclosing interval `[a, b]`. -/
theorem msl7_convex_relaxation_fixed_point_and_separatrix_invariance
    (r z y a b : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    let z' := (1 - r) * z + r * y
    (z' = z ↔ y = z) ∧
    (z' < z ↔ y < z) ∧
    (z < z' ↔ z < y) ∧
    (a ≤ z → z ≤ b → a ≤ y → y ≤ b → a ≤ z' ∧ z' ≤ b) := by
  dsimp only
  have h1mr : 0 ≤ 1 - r := by linarith
  have hdiff : (1 - r) * z + r * y - z = r * (y - z) := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro h
      have h0 : r * (y - z) = 0 := by linarith
      have hyz : y - z = 0 := (mul_eq_zero.1 h0).resolve_left hr0.ne'
      linarith
    · intro h; rw [h]; ring
  · constructor
    · intro h
      have hneg : r * (y - z) < 0 := by linarith
      nlinarith
    · intro h; nlinarith
  · constructor
    · intro h
      have hpos : 0 < r * (y - z) := by linarith
      nlinarith
    · intro h; nlinarith
  · intro haz hzb hay hyb
    constructor
    · have h1 : (1 - r) * a ≤ (1 - r) * z := mul_le_mul_of_nonneg_left haz h1mr
      have h2 : r * a ≤ r * y := mul_le_mul_of_nonneg_left hay hr0.le
      linarith
    · have h1 : (1 - r) * z ≤ (1 - r) * b := mul_le_mul_of_nonneg_left hzb h1mr
      have h2 : r * y ≤ r * b := mul_le_mul_of_nonneg_left hyb hr0.le
      linarith

/-- **`MSL_7b` (Two-Timescale Hysteretic Slow-Stock Tipping Across the `MSL_2` Separatrix):**
Combining `MSL_7a` with `MSL_2a`:
1. Under super-rim stress `D_stress > m_s / 4 - gL / g`, the relaxed slow stock strictly erodes for
   every `z_slow > 0`.
2. Once `z_slow` falls strictly below the unstressed separatrix `zm = (1 - √(1 - 4 gL / (g m_s))) / 2`,
   removing stress completely (`D = 0`) STILL fails to reverse collapse (`z'_clean < z_slow`). -/
theorem msl7_two_timescale_hysteretic_slow_stock_tipping
    (g gL m_s r_slow z_slow D_stress : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (hms : 0 < m_s)
    (hcrit : 4 * gL < g * m_s)
    (hr0 : 0 < r_slow) (hr1 : r_slow ≤ 1)
    (hz_pos : 0 < z_slow) :
    let zm := (1 - Real.sqrt (1 - 4 * gL / (g * m_s))) / 2
    let f_stress := (g * m_s * z_slow ^ 2) / (gL + g * (m_s * z_slow ^ 2 + D_stress))
    let f_clean := (g * m_s * z_slow ^ 2) / (gL + g * (m_s * z_slow ^ 2))
    (m_s / 4 - gL / g < D_stress → (1 - r_slow) * z_slow + r_slow * f_stress < z_slow) ∧
    (z_slow < zm → (1 - r_slow) * z_slow + r_slow * f_clean < z_slow) := by
  dsimp only
  constructor
  · intro hDgt
    have hD0 : 0 ≤ D_stress := by
      have hpos_rim : 0 < m_s / 4 - gL / g := by
        have hdiv : gL / g < m_s / 4 := (div_lt_iff₀ hg).2 (by linarith)
        linarith
      linarith
    have hlt := (msl2_quadratic_saddle_node_rim_holding_vs_collapse g gL m_s D_stress
      hg hgL hms hD0).2.2 hDgt z_slow hz_pos
    exact ((msl7_convex_relaxation_fixed_point_and_separatrix_invariance r_slow z_slow _ 0 1 hr0 hr1).2.1).2 hlt
  · intro hlt_zm
    have hcrit0 : 4 * (gL + g * 0) < g * m_s := by linarith
    have hreg := r0_threshold_three_regimes_reflex_latch_held g gL m_s 0 z_slow hg hgL hms le_rfl hcrit0
    simp only [mul_zero, add_zero] at hreg
    have hlt := hreg.1 ⟨hz_pos, hlt_zm⟩
    exact ((msl7_convex_relaxation_fixed_point_and_separatrix_invariance r_slow z_slow _ 0 1 hr0 hr1).2.1).2 hlt

/-- **`MSL_7c` (Kernel-Image Multi-Channel Sheaf Coboundary Rescue & Irreducible Dark Floor `⋂_k ker C_k`):**
1. A perturbation `Δ ∈ ker C1` (`C1 Δ = 0`) is invisible to every aggregator of channel 1, yet
   breaks the cross-channel sheaf coboundary `C2 (s + Δ) - T (C1 (s + Δ))` **if and only if**
   `C2 Δ ≠ 0`.
2. Across an arbitrary `K`-channel observation family `obs`, every perturbation in the joint dark
   kernel `⋂_k ker (obs k)` (`∀ k, obs k Δ = 0`) is strictly invisible to ALL multi-channel
   aggregators `agg`. -/
theorem msl7_multichannel_sheaf_kernel_rescue_and_dark_floor
    {K State Obs1 Obs2 Out1 OutAll : Type*}
    [AddCommGroup State] [Module ℝ State]
    [AddCommGroup Obs1] [Module ℝ Obs1]
    [AddCommGroup Obs2] [Module ℝ Obs2]
    {ObsK : K → Type*} [∀ k, AddCommGroup (ObsK k)] [∀ k, Module ℝ (ObsK k)]
    (C1 : State →ₗ[ℝ] Obs1) (C2 : State →ₗ[ℝ] Obs2) (T : Obs1 →ₗ[ℝ] Obs2)
    (agg1 : Obs1 → Out1)
    (obsK : ∀ k : K, State →ₗ[ℝ] ObsK k) (aggAll : (∀ k : K, ObsK k) → OutAll)
    (s Δ : State)
    (hbal : C2 s = T (C1 s))
    (hdark1 : C1 Δ = 0) :
    agg1 (C1 (s + Δ)) = agg1 (C1 s) ∧
    C2 (s + Δ) - T (C1 (s + Δ)) = C2 Δ ∧
    (C2 (s + Δ) - T (C1 (s + Δ)) ≠ 0 ↔ C2 Δ ≠ 0) ∧
    ((∀ k : K, obsK k Δ = 0) →
      aggAll (fun k => obsK k (s + Δ)) = aggAll (fun k => obsK k s)) := by
  have h1 : C1 (s + Δ) = C1 s := by rw [map_add, hdark1, add_zero]
  have hcob : C2 (s + Δ) - T (C1 (s + Δ)) = C2 Δ := by
    rw [map_add, h1, hbal]; abel
  refine ⟨by rw [h1], hcob, by rw [hcob], ?_⟩
  intro hall
  have hfun : (fun k => obsK k (s + Δ)) = (fun k => obsK k s) := by
    funext k
    rw [map_add, hall k, add_zero]
  rw [hfun]

/-- **`MSL_7d` (Exact Farkas / Costly-Signaling Separation Criterion `iff`):**
For positive adversary gain `V > 0` and positive verification costs `c_hon, c_adv > 0`:
1. A separating challenge intensity `alpha > 0` satisfying `B - alpha * c_hon > 0 > V - alpha * c_adv`
   exists **if and only if** the causal cost asymmetry beats the gain ratio: `V * c_hon < B * c_adv`.
2. Whenever additionally `V < c_adv`, such a separating rate exists inside the probability simplex
   `alpha ∈ (0, 1]`. -/
theorem msl7_costly_signaling_separation_iff
    (B V c_hon c_adv : ℝ) (hV : 0 < V) (hch : 0 < c_hon) (hca : 0 < c_adv) :
    ((∃ alpha : ℝ, 0 < alpha ∧ 0 < B - alpha * c_hon ∧ V - alpha * c_adv < 0) ↔
      V * c_hon < B * c_adv) ∧
    (V < c_adv → V * c_hon < B * c_adv →
      ∃ alpha : ℝ, 0 < alpha ∧ alpha ≤ 1 ∧ 0 < B - alpha * c_hon ∧ V - alpha * c_adv < 0) := by
  constructor
  · constructor
    · rintro ⟨alpha, _, hhon, hadv⟩
      have h1 : alpha * c_hon < B := by linarith
      have h2 : V < alpha * c_adv := by linarith
      have h3 : V * c_hon < (alpha * c_adv) * c_hon := mul_lt_mul_of_pos_right h2 hch
      have h4 : (alpha * c_hon) * c_adv < B * c_adv := mul_lt_mul_of_pos_right h1 hca
      linarith
    · intro hsep
      have hlo_lt_hi : V / c_adv < B / c_hon := by
        rw [div_lt_div_iff₀ hca hch]; linarith
      have hlo_pos : 0 < V / c_adv := div_pos hV hca
      refine ⟨(V / c_adv + B / c_hon) / 2, by linarith, ?_, ?_⟩
      · have hlt : (V / c_adv + B / c_hon) / 2 < B / c_hon := by linarith
        have hmul := (lt_div_iff₀ hch).1 hlt
        linarith
      · have hgt : V / c_adv < (V / c_adv + B / c_hon) / 2 := by linarith
        have hmul := (div_lt_iff₀ hca).1 hgt
        linarith
  · intro hVc hsep
    have h_lo_pos : 0 < V / c_adv := div_pos hV hca
    have h_lo_lt_one : V / c_adv < 1 := (div_lt_one hca).mpr hVc
    have h_lo_lt_hi : V / c_adv < B / c_hon := by
      rw [div_lt_div_iff₀ hca hch]; linarith
    let hi : ℝ := min 1 (B / c_hon)
    have h_lo_lt_min : V / c_adv < hi := lt_min h_lo_lt_one h_lo_lt_hi
    have h_min_le_one : hi ≤ 1 := min_le_left 1 (B / c_hon)
    have h_min_le_bh : hi ≤ B / c_hon := min_le_right 1 (B / c_hon)
    refine ⟨(V / c_adv + hi) / 2, by linarith, by linarith, ?_, ?_⟩
    · have hlt : (V / c_adv + hi) / 2 < B / c_hon := by linarith
      have hmul := (lt_div_iff₀ hch).1 hlt
      linarith
    · have hgt : V / c_adv < (V / c_adv + hi) / 2 := by linarith
      have hmul := (div_lt_iff₀ hca).1 hgt
      linarith

end Arche.Seeds.MasterSeedLaws
