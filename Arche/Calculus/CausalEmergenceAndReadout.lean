import Mathlib
import Arche.Core
import Arche.Core.CEGAR

/-!
# Saturating Hypergraph Causal Emergence, Three-Channel Readout & Sleep Quadrature

Machine-checked (`0 sorry`, standard axioms `[Classical.choice, Quot.sound, propext]`)
core readout, equitable quotient semiconjugacy, 1-step CEGAR splitting, `τ`-deadzone
micro-noise absorption, 3-channel `(N⁺, N⁻, D⁰)` divisive fan closure, 2nd-order Möbius
synergy, cooperative `Order-2` saddle-node consolidation, two-regime sleep quadrature
(`D_sleep = 1/4` unequal-`m` vs. `F4a` equal-`m`), sharp 3-channel box enclosures,
`Order-1` 2-cycle escape vs. DAG dark extinction, and block-triangular nilpotency.

*(Cross-pillar `CE 2.0`, `DiscreteHodge`, `StageChain`, and `MultiTimescaleHierarchicalChunking`
bridge corollaries remain in `ATLAS-CORE` / downstream cross-pillar bridge packages.)*
-/

set_option autoImplicit false

namespace Arche.Calculus.CausalEmergenceAndReadout

open scoped BigOperators
open Finset
open Arche.Core
open Arche.Core.CEGAR

/-! ## §1. Signed Equitable Hypergraph Quotients, `CE 2.0` Wing Collapse & CEGAR Splitting -/

/-- `π : Fin N → Fin K` is a signed equitable One-Law hypergraph quotient from `G` onto `Gm`
when both `signedSum` and `denomSum` commute with lifting `zm ↦ zm ∘ π`. -/
def IsEquitableOneLawQuotient {N K : ℕ}
    (G : OneLawHypergraph N) (Gm : OneLawHypergraph K) (π : Fin N → Fin K) : Prop :=
  (∀ (zm : Fin K → ℝ) (i : Fin N), G.signedSum (zm ∘ π) i = Gm.signedSum zm (π i)) ∧
  (∀ (zm : Fin K → ℝ) (i : Fin N), G.denomSum (zm ∘ π) i = Gm.denomSum zm (π i))

/-- **One-step exact semiconjugacy of an equitable One-Law hypergraph quotient.** -/
theorem theia_equitableQuotient_stepSemiconjugacy {N K : ℕ} (g gL tau : ℝ)
    (G : OneLawHypergraph N) (Gm : OneLawHypergraph K) (π : Fin N → Fin K)
    (hq : IsEquitableOneLawQuotient G Gm π) (um zm : Fin K → ℝ) (i : Fin N) :
    ol1Step g gL tau G (um ∘ π) (zm ∘ π) i = ol1Step g gL tau Gm um zm (π i) := by
  unfold ol1Step ol1Target
  simp only [Function.comp_apply, hq.1 zm i, hq.2 zm i]

/-- **All-time trajectory semiconjugacy of an equitable One-Law hypergraph quotient.** -/
theorem theia_equitableQuotient_trajectorySemiconjugacy {N K : ℕ} (g gL tau : ℝ)
    (G : OneLawHypergraph N) (Gm : OneLawHypergraph K) (π : Fin N → Fin K)
    (hS : ∀ (zm : Fin K → ℝ) (i : Fin N), G.signedSum (zm ∘ π) i = Gm.signedSum zm (π i))
    (hD : ∀ (zm : Fin K → ℝ) (i : Fin N), G.denomSum (zm ∘ π) i = Gm.denomSum zm (π i))
    (um : ℕ → Fin K → ℝ) (z0m : Fin K → ℝ) (t : ℕ) (i : Fin N) :
    ol1Iter g gL tau G (fun s => um s ∘ π) (z0m ∘ π) t i = ol1Iter g gL tau Gm um z0m t (π i) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    have hfun : ol1Iter g gL tau G (fun s => um s ∘ π) (z0m ∘ π) t =
        (ol1Iter g gL tau Gm um z0m t) ∘ π := funext ih
    unfold ol1Iter
    rw [hfun]
    exact theia_equitableQuotient_stepSemiconjugacy g gL tau G Gm π ⟨hS, hD⟩ (um t) _ i

/-- **Non-equitable fiber leakage on `ol1Step` blocks every macro transition map on `Q`.** -/
theorem theia_ol1Step_fiberLeakage_blocksSemiconjugacy {N : ℕ} {Q : Type*} (g gL tau : ℝ)
    (G : OneLawHypergraph N) (u z1 z2 : Fin N → ℝ) (q : (Fin N → ℝ) → Q)
    (hsame : q z1 = q z2)
    (hsplit : q (ol1Step g gL tau G u z1) ≠ q (ol1Step g gL tau G u z2)) :
    ¬ ∃ fQ : Q → Q, ∀ z : Fin N → ℝ, q (ol1Step g gL tau G u z) = fQ (q z) := by
  rintro ⟨fQ, hfQ⟩
  exact hsplit (by rw [hfQ z1, hfQ z2, hsame])

/-- **Automated 1-step CEGAR refinement strictly splits every fiber-leaking `ol1Step` state pair.** -/
theorem theia_ol1Step_fiberLeakage_cegarSplits {N : ℕ} {Q : Type*} (g gL tau : ℝ)
    (G : OneLawHypergraph N) (u z1 z2 : Fin N → ℝ) (q : (Fin N → ℝ) → Q)
    (hsplit : q (ol1Step g gL tau G u z1) ≠ q (ol1Step g gL tau G u z2)) :
    cegarRefineStep [ol1Step g gL tau G u] q z1 ≠ cegarRefineStep [ol1Step g gL tau G u] q z2 :=
  cegar_refine_strictly_splits_leakage [ol1Step g gL tau G u] q z1 z2
    (ol1Step g gL tau G u) (by simp) hsplit

/-! ## §2. `τ`-Deadzone Micro-Noise Absorption & Shunt-Contracted Fiber-Leakage Ceiling -/

/-- `shrinkTau τ` is globally `1`-Lipschitz (`|shrinkTau τ a - shrinkTau τ b| ≤ |a - b|`). -/
theorem theia_shrinkTau_lipschitz (tau a b : ℝ) (htau : 0 ≤ tau) :
    |shrinkTau tau a - shrinkTau tau b| ≤ |a - b| := by
  have hab1 : a - b ≤ |a - b| := le_abs_self (a - b)
  have hab2 : b - a ≤ |a - b| := by rw [abs_sub_comm]; exact le_abs_self (b - a)
  have hab0 : 0 ≤ |a - b| := abs_nonneg (a - b)
  unfold shrinkTau
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

/-- Sub-threshold micro-fluctuations inside `[-τ, τ]` collapse identically to `0` fiber difference. -/
theorem theia_shrinkTau_deadzone_absorbsMicroNoise (tau a b : ℝ)
    (ha : |a| ≤ tau) (hb : |b| ≤ tau) :
    shrinkTau tau a - shrinkTau tau b = 0 := by
  rcases abs_le.1 ha with ⟨ha1, ha2⟩
  rcases abs_le.1 hb with ⟨hb1, hb2⟩
  unfold shrinkTau
  split_ifs <;> linarith

/-- Combined `1`-Lipschitz and `τ`-deadzone micro-noise absorption law for `shrinkTau`. -/
theorem theia_shrinkTau_lipschitz_and_deadzoneNoiseAbsorption (tau a b : ℝ) (htau : 0 ≤ tau) :
    |shrinkTau tau a - shrinkTau tau b| ≤ |a - b| ∧
    (|a| ≤ tau → |b| ≤ tau → shrinkTau tau a - shrinkTau tau b = 0) :=
  ⟨theia_shrinkTau_lipschitz tau a b htau, theia_shrinkTau_deadzone_absorbsMicroNoise tau a b⟩

/-- **Shunt-contracted perturbation bound on `ol1Target`.** Because `|ol1Target| < 1` holds on
every pure-integer `OneLawHypergraph`, state discrepancy propagates inversely with total divisive
denominator `gL + |u_i| + g * D_i(z')`. -/
theorem theia_ol1Target_shuntContracted_perturbation {N : ℕ} (g gL : ℝ)
    (hg : 0 ≤ g) (hgL : 0 < gL) (G : OneLawHypergraph N) (u z z' : Fin N → ℝ) (i : Fin N) :
    |ol1Target g gL G u z i - ol1Target g gL G u z' i| ≤
      g * (|G.signedSum z i - G.signedSum z' i| + |G.denomSum z i - G.denomSum z' i|) /
        (gL + |u i| + g * G.denomSum z' i) := by
  set S := G.signedSum z i
  set S' := G.signedSum z' i
  set D := G.denomSum z i
  set D' := G.denomSum z' i
  set den := gL + |u i| + g * D
  set den' := gL + |u i| + g * D'
  set y := ol1Target g gL G u z i
  set y' := ol1Target g gL G u z' i
  have hD : 0 ≤ D := denomSum_nonneg G z i
  have hD' : 0 ≤ D' := denomSum_nonneg G z' i
  have hden : 0 < den := by positivity
  have hden' : 0 < den' := by positivity
  have hy_lt : |y| < 1 := by
    have hSA : |S| ≤ D := signedSum_abs_le_denomSum G z i
    change |(u i + g * S) / den| < 1
    rw [abs_div, abs_of_pos hden, div_lt_one hden]
    have htri : |u i + g * S| ≤ |u i| + |g * S| := abs_add_le (u i) (g * S)
    rw [abs_mul, abs_of_nonneg hg] at htri
    dsimp only [den]
    nlinarith
  have hyden : y * den = u i + g * S := by
    change ((u i + g * S) / den) * den = u i + g * S
    exact div_mul_cancel₀ _ hden.ne'
  have hy'den' : y' * den' = u i + g * S' := by
    change ((u i + g * S') / den') * den' = u i + g * S'
    exact div_mul_cancel₀ _ hden'.ne'
  have hid : (y - y') * den' = g * (S - S') + y * (g * (D' - D)) := by
    calc (y - y') * den'
        = y * den + y * (den' - den) - y' * den' := by ring
      _ = (u i + g * S) + y * (g * (D' - D)) - (u i + g * S') := by
          rw [hyden, hy'den']
          have hdd : den' - den = g * (D' - D) := by dsimp [den, den']; ring
          rw [hdd]
      _ = g * (S - S') + y * (g * (D' - D)) := by ring
  rw [le_div_iff₀ hden']
  have habs_prod : |y - y'| * den' = |(y - y') * den'| := by
    rw [abs_mul, abs_of_pos hden']
  rw [habs_prod, hid]
  have h1 : |g * (S - S') + y * (g * (D' - D))| ≤ |g * (S - S')| + |y * (g * (D' - D))| :=
    abs_add_le _ _
  have h2 : |g * (S - S')| = g * |S - S'| := by rw [abs_mul, abs_of_nonneg hg]
  have h3 : |y * (g * (D' - D))| ≤ g * |D - D'| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hg, abs_sub_comm D' D]
    have hgd : 0 ≤ g * |D - D'| := mul_nonneg hg (abs_nonneg _)
    calc |y| * (g * |D - D'|) ≤ 1 * (g * |D - D'|) := mul_le_mul_of_nonneg_right hy_lt.le hgd
      _ = g * |D - D'| := one_mul _
  linarith

/-- **Shunt-contracted fiber-perturbation ceiling for `ol1Step`.** -/
theorem theia_ol1Step_shuntContracted_fiberPerturbation {N : ℕ} (g gL tau : ℝ)
    (hg : 0 ≤ g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (G : OneLawHypergraph N) (u z z' : Fin N → ℝ) (i : Fin N) :
    |ol1Step g gL tau G u z i - ol1Step g gL tau G u z' i| ≤
      g * (|G.signedSum z i - G.signedSum z' i| + |G.denomSum z i - G.denomSum z' i|) /
        (gL + |u i| + g * G.denomSum z' i) :=
  (theia_shrinkTau_lipschitz tau _ _ htau).trans
    (theia_ol1Target_shuntContracted_perturbation g gL hg hgL G u z z' i)

/-- Adding any active pure-denominator shunt `sh > 0` strictly contracts the fiber-leakage ceiling. -/
theorem theia_pureShunt_strictlyContracts_leakageCeiling (g gL u_abs D_base err_num sh : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (hu : 0 ≤ u_abs) (hD : 0 ≤ D_base)
    (herr : 0 < err_num) (hsh : 0 < sh) :
    err_num / (gL + u_abs + g * (D_base + sh)) < err_num / (gL + u_abs + g * D_base) :=
  div_lt_div_of_pos_left herr (by positivity) (by nlinarith)

/-! ## §3. Exhaustive 3-Channel Divisive Force Calculus `(N⁺, N⁻, D⁰)` & Subtractive Scar Unmasking -/

/-- Total excitatory numerator drive `N_i⁺(z) ≥ 0` across incoming hyperedges of coordinate `i`. -/
def posFlux {N : ℕ} (G : OneLawHypergraph N) (z : Fin N → ℝ) (i : Fin N) : ℝ :=
  ((G.incoming i).map fun e => max 0 (e.sign.toReal * (e.mult : ℝ) * e.evalProd z)).sum

/-- Total inhibitory numerator drive `N_i⁻(z) ≥ 0` across incoming hyperedges of coordinate `i`. -/
def negFlux {N : ℕ} (G : OneLawHypergraph N) (z : Fin N → ℝ) (i : Fin N) : ℝ :=
  ((G.incoming i).map fun e => max 0 (-(e.sign.toReal * (e.mult : ℝ) * e.evalProd z))).sum

/-- Total pure-denominator shunting load `D_i⁰(z) ≥ 0` (`s_e = 0`) at coordinate `i`. -/
def pureShuntFlux {N : ℕ} (G : OneLawHypergraph N) (z : Fin N → ℝ) (i : Fin N) : ℝ :=
  ((G.incoming i).map fun e => if e.sign = .zero then (e.mult : ℝ) * |e.evalProd z| else 0).sum

/-- All three canonical force channels `(N_i⁺, N_i⁻, D_i⁰)` are nonnegative everywhere. -/
theorem theia_threeChannel_nonneg {N : ℕ} (G : OneLawHypergraph N) (z : Fin N → ℝ) (i : Fin N) :
    0 ≤ posFlux G z i ∧ 0 ≤ negFlux G z i ∧ 0 ≤ pureShuntFlux G z i := by
  refine ⟨List.sum_nonneg fun x hx => ?_, List.sum_nonneg fun x hx => ?_, List.sum_nonneg fun x hx => ?_⟩
  · rcases List.mem_map.1 hx with ⟨e, _, rfl⟩; exact le_max_left _ _
  · rcases List.mem_map.1 hx with ⟨e, _, rfl⟩; exact le_max_left _ _
  · rcases List.mem_map.1 hx with ⟨e, _, rfl⟩; split_ifs <;> positivity

/-- **Exact numerator decomposition:** `S_i(z) = N_i⁺(z) - N_i⁻(z)` identically. -/
theorem theia_signedSum_eq_posFlux_sub_negFlux {N : ℕ}
    (G : OneLawHypergraph N) (z : Fin N → ℝ) (i : Fin N) :
    G.signedSum z i = posFlux G z i - negFlux G z i := by
  unfold OneLawHypergraph.signedSum posFlux negFlux
  induction G.incoming i with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    set x := e.sign.toReal * (e.mult : ℝ) * e.evalProd z
    rcases le_or_gt 0 x with hx | hx
    · rw [max_eq_right hx, max_eq_left (by linarith)]; ring
    · rw [max_eq_left hx.le, max_eq_right (by linarith)]; ring

/-- **Exact denominator decomposition:** `D_i(z) = N_i⁺(z) + N_i⁻(z) + D_i⁰(z)` identically. -/
theorem theia_denomSum_eq_threeChannel_sum {N : ℕ}
    (G : OneLawHypergraph N) (z : Fin N → ℝ) (i : Fin N) :
    G.denomSum z i = posFlux G z i + negFlux G z i + pureShuntFlux G z i := by
  unfold OneLawHypergraph.denomSum posFlux negFlux pureShuntFlux
  induction G.incoming i with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have hmax_abs : ∀ x : ℝ, max 0 x + max 0 (-x) = |x| := fun x => by
      rcases le_or_gt 0 x with hx | hx
      · rw [max_eq_right hx, max_eq_left (by linarith), abs_of_nonneg hx]; ring
      · rw [max_eq_left hx.le, max_eq_right (by linarith), abs_of_neg hx]; ring
    have hterm : (e.mult : ℝ) * |e.evalProd z| =
        max 0 (e.sign.toReal * (e.mult : ℝ) * e.evalProd z) +
        max 0 (-(e.sign.toReal * (e.mult : ℝ) * e.evalProd z)) +
        (if e.sign = .zero then (e.mult : ℝ) * |e.evalProd z| else 0) := by
      rw [hmax_abs]
      have hm : |(e.mult : ℝ)| = (e.mult : ℝ) := abs_of_nonneg (Nat.cast_nonneg e.mult)
      cases hs : e.sign <;> simp [TermSign.toReal, abs_mul, hm]
    linarith

/-- Pure-denominator gating at zero numerator (`N⁺ = N⁻ = 0`) is immune to arbitrary shunt jitter. -/
theorem theia_pureShunt_zeroNumerator_jitterImmunity (g gL D0 eps_0 : ℝ) :
    (g * 0) / (gL + g * ((1 - eps_0) * D0)) = 0 := by simp

/-- Differential perturbation `eps_p ≠ eps_m` on a subtractively balanced scar `N⁺ = N⁻ = M > 0`
unmasks strictly nonzero divisive drift while burning `2M` baseline denominator load. -/
theorem theia_subtractiveScar_differentialUnmasking (g gL M eps_p eps_m : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (hM : 0 < M) (hp : eps_p < 1) (hm : eps_m < 1)
    (hne : eps_p ≠ eps_m) :
    (g * ((1 - eps_p) * M - (1 - eps_m) * M)) /
      (gL + g * ((1 - eps_p) * M + (1 - eps_m) * M)) ≠ 0 := by
  have hden : 0 < gL + g * ((1 - eps_p) * M + (1 - eps_m) * M) := by
    have h1 : 0 < (1 - eps_p) * M := mul_pos (by linarith) hM
    have h2 : 0 < (1 - eps_m) * M := mul_pos (by linarith) hM
    nlinarith
  have hnum : g * ((1 - eps_p) * M - (1 - eps_m) * M) ≠ 0 := by
    have hrew : g * ((1 - eps_p) * M - (1 - eps_m) * M) = g * (eps_m - eps_p) * M := by ring
    rw [hrew]
    exact mul_ne_zero (mul_ne_zero hg.ne' (sub_ne_zero.2 hne.symm)) hM.ne'
  exact div_ne_zero hnum hden.ne'

/-- Combined subtractive-scar unmasking vs. pure-shunt jitter immunity contrast. -/
theorem theia_subtractiveScar_unmasking_vs_pureShunt_jitterImmunity
    (g gL M D0 eps_p eps_m eps_0 : ℝ) (hg : 0 < g) (hgL : 0 < gL) (hM : 0 < M)
    (_hD0 : 0 ≤ D0) (hp : eps_p < 1) (hm : eps_m < 1) (_h0 : eps_0 < 1) (hne : eps_p ≠ eps_m) :
    (g * 0) / (gL + g * ((1 - eps_0) * D0)) = 0 ∧
    (g * ((1 - eps_p) * M - (1 - eps_m) * M)) /
      (gL + g * ((1 - eps_p) * M + (1 - eps_m) * M)) ≠ 0 :=
  ⟨theia_pureShunt_zeroNumerator_jitterImmunity g gL D0 eps_0,
   theia_subtractiveScar_differentialUnmasking g gL M eps_p eps_m hg hgL hM hp hm hne⟩

/-! ## §4. Exact Divisive Fan Closure, Finite Cohort-Removal Identity & 2nd-Order Möbius Synergy -/

/-- **Exact Divisive Fan Closure Identity:** at pre-shrinkage target `y = (u + g S)/(gL + |u| + g D)`,
boundary residual `u - y * (gL + |u|)` plus hyperedge fan `g * (S - y * D)` closes identically to `0`. -/
theorem theia_divisiveFanClosure_identity (g gL u S D : ℝ) (hden : gL + |u| + g * D ≠ 0) :
    let y := (u + g * S) / (gL + |u| + g * D)
    (u - y * (gL + |u|)) + g * (S - y * D) = 0 := by
  intro y
  dsimp only [y]
  field_simp [hden]
  ring

/-- **Exact Finite Cohort-Removal Identity (`O(1)` `muted_edges` formula):** muting any cohort of
incoming hyperedges with signed sum `dS` and denominator sum `dD` shifts `y` by the exact rational
quantity `g * (dS - y * dD) / (gL + |u| + g * (D - dD))` (unifying `±1` drivers and `s_e = 0` shunts). -/
theorem theia_exactCohortRemoval_identity (g gL u S D dS dD : ℝ)
    (hden : gL + |u| + g * D ≠ 0) (hdenC : gL + |u| + g * (D - dD) ≠ 0) :
    let y := (u + g * S) / (gL + |u| + g * D)
    let yC := (u + g * (S - dS)) / (gL + |u| + g * (D - dD))
    y - yC = g * (dS - y * dD) / (gL + |u| + g * (D - dD)) := by
  intro y yC
  dsimp only [y, yC]
  field_simp [hden, hdenC]
  ring

/-- Combined divisive fan closure and exact finite cohort-removal theorem. -/
theorem theia_divisiveFanClosure_and_exactCohortRemovalIdentity (g gL u S D dS dD : ℝ)
    (hden : gL + |u| + g * D ≠ 0) (hdenC : gL + |u| + g * (D - dD) ≠ 0) :
    let y := (u + g * S) / (gL + |u| + g * D)
    let yC := (u + g * (S - dS)) / (gL + |u| + g * (D - dD))
    (u - y * (gL + |u|)) + g * (S - y * D) = 0 ∧
    y - yC = g * (dS - y * dD) / (gL + |u| + g * (D - dD)) :=
  ⟨theia_divisiveFanClosure_identity g gL u S D hden,
   theia_exactCohortRemoval_identity g gL u S D dS dD hden hdenC⟩

/-- Per-hyperedge signed-vs-denominator fan contribution `g * (s_e m_e p_e - y_i * m_e |p_e|)`. -/
noncomputable def edgeDivisiveFan {N : ℕ} (g y : ℝ) (z : Fin N → ℝ) (e : OneLawTerm N) : ℝ :=
  g * (e.sign.toReal * (e.mult : ℝ) * e.evalProd z - y * ((e.mult : ℝ) * |e.evalProd z|))

/-- **Graph-Level Per-Hyperedge Divisive Fan Closure on `OneLawHypergraph N`:** summing
`edgeDivisiveFan` over `G.incoming i` plus boundary term `u_i - y_i * (g_L + |u_i|)` equals `0`. -/
theorem theia_hypergraph_divisiveFan_perEdgeClosure {N : ℕ} (g gL : ℝ)
    (hg : 0 ≤ g) (hgL : 0 < gL) (G : OneLawHypergraph N) (u z : Fin N → ℝ) (i : Fin N) :
    let y := ol1Target g gL G u z i
    (u i - y * (gL + |u i|)) + ((G.incoming i).map (edgeDivisiveFan g y z)).sum = 0 := by
  intro y
  have hD : 0 ≤ G.denomSum z i := denomSum_nonneg G z i
  have hden : gL + |u i| + g * G.denomSum z i ≠ 0 := by
    have hpos : 0 < gL + |u i| + g * G.denomSum z i := by positivity
    exact hpos.ne'
  have hsum : ((G.incoming i).map (edgeDivisiveFan g y z)).sum =
      g * (G.signedSum z i - y * G.denomSum z i) := by
    unfold OneLawHypergraph.signedSum OneLawHypergraph.denomSum edgeDivisiveFan
    induction G.incoming i with
    | nil => simp
    | cons e es ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring
  rw [hsum]
  exact theia_divisiveFanClosure_identity g gL (u i) (G.signedSum z i) (G.denomSum z i) hden

/-- Parallel redundant excitatory wings exhibit strictly negative 2nd-order Möbius interaction
(sub-additive divisive compression / saturation masking). -/
theorem theia_secondOrderMobius_redundantWings_neg (g gL w : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (hw : 0 < w) :
    let fWing := fun x : ℝ => (g * x) / (gL + g * x)
    fWing (2 * w) - fWing w - fWing w + fWing 0 < 0 := by
  intro fWing
  dsimp only [fWing]
  have hd1 : 0 < gL + g * w := by positivity
  have hd2 : 0 < gL + g * (2 * w) := by positivity
  have h0 : (g * (0 : ℝ)) / (gL + g * 0) = 0 := by simp
  rw [h0, add_zero]
  have hrew : (g * (2 * w)) / (gL + g * (2 * w)) - (g * w) / (gL + g * w) -
      (g * w) / (gL + g * w) =
      (-2 * g ^ 2 * w ^ 2) / ((gL + g * (2 * w)) * (gL + g * w)) := by
    field_simp [hd1.ne', hd2.ne']
    ring
  rw [hrew]
  exact div_neg_of_neg_of_pos (by nlinarith [sq_pos_of_pos hg, sq_pos_of_pos hw])
    (mul_pos hd2 hd1)

/-- Multiplicative `Order-2/3` conjunctions exhibit strictly positive 2nd-order Möbius synergy. -/
theorem theia_secondOrderMobius_conjunction_pos (g gL m a b : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (hm : 0 < m) (ha : 0 < a) (hb : 0 < b) :
    let fConj := fun (x y : ℝ) => (g * (m * (x * y))) / (gL + g * (m * (x * y)))
    0 < fConj a b - fConj a 0 - fConj 0 b + fConj 0 0 := by
  intro fConj
  dsimp only [fConj]
  simp only [mul_zero, zero_mul, add_zero, zero_div, sub_zero]
  exact div_pos (by positivity) (by positivity)

/-- **2nd-order Möbius interaction strictly separates redundant saturation wings (`< 0`) from
multiplicative `Order-2/3` conjunctions (`> 0`).** -/
theorem theia_secondOrderMobius_separates_conjunctionFromRedundantWings (g gL m w a b : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (hm : 0 < m) (hw : 0 < w) (ha : 0 < a) (hb : 0 < b) :
    let fWing := fun x : ℝ => (g * x) / (gL + g * x)
    let fConj := fun (x y : ℝ) => (g * (m * (x * y))) / (gL + g * (m * (x * y)))
    fWing (2 * w) - fWing w - fWing w + fWing 0 < 0 ∧
    0 < fConj a b - fConj a 0 - fConj 0 b + fConj 0 0 :=
  ⟨theia_secondOrderMobius_redundantWings_neg g gL w hg hgL hw,
   theia_secondOrderMobius_conjunction_pos g gL m a b hg hgL hm ha hb⟩

/-! ## §6. Cooperative `Order-2` Saddle-Node Consolidation & Selective Sleep-Shunt Pruning -/

/-- `|shrinkTau τ y| = shrinkTau τ |y|` for all `τ ≥ 0`. -/
lemma theia_abs_shrinkTau_eq (tau y : ℝ) (htau : 0 ≤ tau) :
    |shrinkTau tau y| = shrinkTau tau |y| := by
  by_cases h1 : tau < y
  · have hy0 : 0 ≤ y := by linarith
    rw [abs_of_nonneg hy0]
    unfold shrinkTau
    rw [if_pos h1]
    exact abs_of_pos (by linarith)
  · by_cases h2 : y < -tau
    · have hyneg : y < 0 := by linarith
      have habs_gt : tau < -y := by linarith
      rw [abs_of_neg hyneg]
      unfold shrinkTau
      rw [if_neg h1, if_pos h2, if_pos habs_gt, abs_of_neg (by linarith)]
      ring
    · have habs_le : ¬ tau < |y| := by
        rcases le_or_gt 0 y with hy0 | hyneg
        · rw [abs_of_nonneg hy0]; exact h1
        · rw [abs_of_neg hyneg]; linarith
      have habs_nneg : ¬ |y| < -tau := by linarith [abs_nonneg y]
      unfold shrinkTau
      rw [if_neg h1, if_neg h2, if_neg habs_le, if_neg habs_nneg, abs_zero]

/-- `shrinkTau τ` is monotone nondecreasing on `ℝ` for `τ ≥ 0`. -/
lemma theia_shrinkTau_mono (tau a b : ℝ) (_htau : 0 ≤ tau) (hab : a ≤ b) :
    shrinkTau tau a ≤ shrinkTau tau b := by
  unfold shrinkTau
  split_ifs <;> linarith

/-- **Subcritical `Order-2` Dark Contraction Law (`g * mEff ≤ 4 * (gL + g * D0)`):**
Whenever effective `Order-2` multiplicity `mEff` lies at or below the quadratic saddle-node threshold
`4 * (gL + g * D0) / g`, one `ol1Step` contracts every nonnegative amplitude `y` by at least `τ`
(`≤ max 0 (y - τ)`), ruling out positive dark equilibria and forcing finite-time `0` rest for `τ > 0`. -/
theorem theia_order2_subcritical_stepContraction
    (g gL tau D0 mEff y : ℝ) (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hD0 : 0 ≤ D0)
    (hm : 0 ≤ mEff) (hy : 0 ≤ y) (hsub : g * mEff ≤ 4 * (gL + g * D0)) :
    shrinkTau tau ((g * (mEff * y ^ 2)) / (gL + g * D0 + g * (mEff * y ^ 2))) ≤
      max 0 (y - tau) := by
  set L := gL + g * D0
  set G := g * mEff
  have hL : 0 < L := by nlinarith
  have hG : 0 ≤ G := mul_nonneg hg.le hm
  have hden : 0 < L + G * y ^ 2 := by nlinarith [sq_nonneg y]
  have hrew : g * (mEff * y ^ 2) = G * y ^ 2 := by dsimp [G]; ring
  rw [hrew]
  have htarg0 : 0 ≤ (G * y ^ 2) / (L + G * y ^ 2) :=
    div_nonneg (mul_nonneg hG (sq_nonneg y)) hden.le
  have htarg_le : (G * y ^ 2) / (L + G * y ^ 2) ≤ y := by
    rw [div_le_iff₀ hden]
    have hsq : 0 ≤ G * (y - 1 / 2) ^ 2 := mul_nonneg hG (sq_nonneg _)
    have hgap : 0 ≤ L - G / 4 := by dsimp [L, G]; linarith
    have hprod : 0 ≤ y * (G * (y - 1 / 2) ^ 2 + (L - G / 4)) :=
      mul_nonneg hy (add_nonneg hsq hgap)
    have hid : y * (L + G * y ^ 2) - G * y ^ 2 =
        y * (G * (y - 1 / 2) ^ 2 + (L - G / 4)) := by ring
    linarith
  unfold shrinkTau
  split_ifs with h1 h2
  · exact le_trans (by linarith) (le_max_right 0 (y - tau))
  · linarith
  · exact le_max_left 0 (y - tau)

/-- **Finite-time exact `0` extinction of any `τ`-contracting envelope `0 ≤ M(t+1) ≤ max 0 (M(t) - τ)`.** -/
theorem theia_subcriticalEnvelope_finiteTime_zero
    (tau : ℝ) (htau : 0 ≤ tau) (M : ℕ → ℝ) (h0 : ∀ t, 0 ≤ M t)
    (hstep : ∀ t, M (t + 1) ≤ max 0 (M t - tau)) :
    (∀ t : ℕ, M t ≤ max 0 (M 0 - (t : ℝ) * tau)) ∧
    (∀ t : ℕ, M 0 ≤ (t : ℝ) * tau → M t = 0) := by
  have hind : ∀ t : ℕ, M t ≤ max 0 (M 0 - (t : ℝ) * tau) := by
    intro t
    induction t with
    | zero =>
      simp [max_eq_right (h0 0)]
    | succ t ih =>
      refine (hstep t).trans ?_
      rw [max_le_iff]
      refine ⟨le_max_left _ _, ?_⟩
      have hsub_le : M t - tau ≤ max 0 (M 0 - (t : ℝ) * tau) - tau := sub_le_sub_right ih tau
      refine hsub_le.trans ?_
      rcases le_or_gt 0 (M 0 - (t : ℝ) * tau) with hpos | hneg
      · rw [max_eq_right hpos]
        have hcast : M 0 - (t : ℝ) * tau - tau = M 0 - ((t + 1 : ℕ) : ℝ) * tau := by
          push_cast; ring
        rw [hcast]
        exact le_max_right _ _
      · rw [max_eq_left hneg.le]
        exact le_trans (by linarith) (le_max_left 0 _)
  refine ⟨hind, fun t ht => le_antisymm ?_ (h0 t)⟩
  refine (hind t).trans ?_
  rw [max_eq_left (by linarith)]

/-- **Asymmetric Signed Hypergraph Dark Contraction (`Order-2+` subcritical coordinate):**
For any signed state `z` (not required to be symmetric or nonnegative) on a dark coordinate `i`
(`u i = 0`) whose active (`s_e ≠ 0`) incoming flux `posFlux + negFlux` is bounded by `mEff * M^2`
(`0 ≤ M`) under pure-denominator shunt `pureShuntFlux G z i ≥ D0` with `g * mEff ≤ 4 * (gL + g * D0)`,
`|ol1Step g gL tau G u z i| ≤ max 0 (M - tau)`. -/
theorem theia_order2_asymmetricDark_stepContraction {N : ℕ}
    (g gL tau D0 mEff M : ℝ) (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hD0 : 0 ≤ D0)
    (hm : 0 ≤ mEff) (hM : 0 ≤ M) (hsub : g * mEff ≤ 4 * (gL + g * D0))
    (G : OneLawHypergraph N) (u z : Fin N → ℝ) (i : Fin N)
    (hu : u i = 0)
    (hact : posFlux G z i + negFlux G z i ≤ mEff * M ^ 2)
    (hsh : D0 ≤ pureShuntFlux G z i) :
    |ol1Step g gL tau G u z i| ≤ max 0 (M - tau) := by
  unfold ol1Step
  rw [theia_abs_shrinkTau_eq tau _ htau]
  set A := posFlux G z i + negFlux G z i
  have h3 := theia_threeChannel_nonneg G z i
  have hA0 : 0 ≤ A := add_nonneg h3.1 h3.2.1
  have hS_le : |G.signedSum z i| ≤ A := by
    rw [theia_signedSum_eq_posFlux_sub_negFlux]
    dsimp [A]
    rcases le_or_gt 0 (posFlux G z i - negFlux G z i) with h | h
    · rw [abs_of_nonneg h]; linarith [h3.2.1]
    · rw [abs_of_neg h]; linarith [h3.1]
  have hD_ge : gL + g * D0 + g * A ≤ gL + g * G.denomSum z i := by
    rw [theia_denomSum_eq_threeChannel_sum]
    dsimp [A]
    nlinarith
  have hden0 : 0 < gL + g * D0 + g * A := by nlinarith
  have hden_real : 0 < gL + g * G.denomSum z i := lt_of_lt_of_le hden0 hD_ge
  have htarg_abs : |ol1Target g gL G u z i| ≤ (g * A) / (gL + g * D0 + g * A) := by
    unfold ol1Target
    rw [hu, zero_add, abs_zero, add_zero, abs_div, abs_mul, abs_of_pos hg, abs_of_pos hden_real]
    calc (g * |G.signedSum z i|) / (gL + g * G.denomSum z i)
        ≤ (g * A) / (gL + g * G.denomSum z i) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS_le hg.le) hden_real.le
      _ ≤ (g * A) / (gL + g * D0 + g * A) := by
          rcases eq_or_lt_of_le hA0 with hAz | hAp
          · rw [← hAz]; simp
          · exact div_le_div_of_nonneg_left (mul_pos hg hAp).le hden0 hD_ge
  have hmono_A : (g * A) / (gL + g * D0 + g * A) ≤
      (g * (mEff * M ^ 2)) / (gL + g * D0 + g * (mEff * M ^ 2)) := by
    have hdenM : 0 < gL + g * D0 + g * (mEff * M ^ 2) := by
      nlinarith [mul_nonneg hm (sq_nonneg M)]
    rw [div_le_div_iff₀ hden0 hdenM]
    have hdiff : g * (mEff * M ^ 2) * (gL + g * D0 + g * A) -
        g * A * (gL + g * D0 + g * (mEff * M ^ 2)) =
        g * (gL + g * D0) * (mEff * M ^ 2 - A) := by ring
    have hpos : 0 ≤ g * (gL + g * D0) * (mEff * M ^ 2 - A) :=
      mul_nonneg (mul_nonneg hg.le (by nlinarith)) (by linarith)
    linarith
  exact (theia_shrinkTau_mono tau _ _ htau (htarg_abs.trans hmono_A)).trans
    (theia_order2_subcritical_stepContraction g gL tau D0 mEff M hg hgL htau hD0 hm hM hsub)

/-- **Supercritical `Order-2` Co-Ignition Dark Lock-In (`4 * L * (1 + 2τ) ≤ g * mEff * (1 - 2τ)`):**
Above the saddle-node threshold, `[1/2, 1)` is a positively invariant dark-memory basin. -/
theorem theia_order2_supercritical_lockIn_step
    (g gL tau D0 mEff y : ℝ) (hg : 0 < g) (hgL : 0 < gL) (htau0 : 0 ≤ tau)
    (_htauHalf : tau < 1 / 2) (hD0 : 0 ≤ D0) (hm : 0 < mEff) (hy : 1 / 2 ≤ y)
    (hsup : 4 * (gL + g * D0) * (1 + 2 * tau) ≤ g * mEff * (1 - 2 * tau)) :
    1 / 2 ≤ shrinkTau tau ((g * (mEff * y ^ 2)) / (gL + g * D0 + g * (mEff * y ^ 2))) ∧
    shrinkTau tau ((g * (mEff * y ^ 2)) / (gL + g * D0 + g * (mEff * y ^ 2))) < 1 := by
  set L := gL + g * D0
  set G := g * mEff
  have hL : 0 < L := by nlinarith
  have hG : 0 < G := mul_pos hg hm
  have hy2 : (1 : ℝ) / 4 ≤ y ^ 2 := by nlinarith
  have hden4 : 0 < L + G * (1 / 4) := by positivity
  have hdenY : 0 < L + G * y ^ 2 := by nlinarith
  have hrew : g * (mEff * y ^ 2) = G * y ^ 2 := by dsimp [G]; ring
  rw [hrew]
  have hmono : (G * (1 / 4)) / (L + G * (1 / 4)) ≤ (G * y ^ 2) / (L + G * y ^ 2) := by
    rw [div_le_div_iff₀ hden4 hdenY]
    have hd : G * y ^ 2 * (L + G * (1 / 4)) - G * (1 / 4) * (L + G * y ^ 2) =
        G * L * (y ^ 2 - 1 / 4) := by ring
    linarith [mul_nonneg (mul_pos hG hL).le (sub_nonneg.2 hy2)]
  have hbase : 1 / 2 + tau ≤ (G * (1 / 4)) / (L + G * (1 / 4)) := by
    rw [le_div_iff₀ hden4]
    have hid : G * (1 / 4) - (1 / 2 + tau) * (L + G * (1 / 4)) =
        (g * mEff * (1 - 2 * tau) - 4 * (gL + g * D0) * (1 + 2 * tau)) / 8 := by
      dsimp [L, G]; ring
    linarith
  have htarg_ge : 1 / 2 + tau ≤ (G * y ^ 2) / (L + G * y ^ 2) := hbase.trans hmono
  have htarg_lt : (G * y ^ 2) / (L + G * y ^ 2) < 1 := (div_lt_one hdenY).2 (by linarith)
  refine ⟨?_, shrinkTau_abs_lt_one htau0 (by rw [abs_of_pos (by linarith)]; exact htarg_lt) |>.trans_le (le_refl 1) |> fun _ => ?_⟩
  · unfold shrinkTau
    rw [if_pos (by linarith)]
    linarith
  · unfold shrinkTau
    rw [if_pos (by linarith)]
    linarith

/-- **All-time dark persistence of a supercritical `Order-2` trajectory from `y0 ≥ 1/2`.** -/
theorem theia_order2_supercritical_allTime_basin
    (g gL tau D0 mEff : ℝ) (hg : 0 < g) (hgL : 0 < gL) (htau0 : 0 ≤ tau)
    (htauHalf : tau < 1 / 2) (hD0 : 0 ≤ D0) (hm : 0 < mEff)
    (hsup : 4 * (gL + g * D0) * (1 + 2 * tau) ≤ g * mEff * (1 - 2 * tau))
    (y : ℕ → ℝ) (hy0 : 1 / 2 ≤ y 0)
    (hstep : ∀ t, y (t + 1) =
      shrinkTau tau ((g * (mEff * (y t) ^ 2)) / (gL + g * D0 + g * (mEff * (y t) ^ 2)))) :
    ∀ t : ℕ, 1 / 2 ≤ y t := by
  intro t
  induction t with
  | zero => exact hy0
  | succ t ih =>
    rw [hstep t]
    exact (theia_order2_supercritical_lockIn_step g gL tau D0 mEff (y t)
      hg hgL htau0 htauHalf hD0 hm ih hsup).1

/-- **Canonical Pure One-Law (`g = 11/32, gL = 1/2, τ = 2^-20`) Cooperative Consolidation &
Tononi–Cirelli Sleep-Shunt Pruning Theorem:**
1. Isolated `m = 4` echoes (`4 < 64/11`) self-clear (`≤ max 0 (y - τ)`) in the dark (`D0 = 0`);
2. Two `m = 4` echoes co-igniting on shared coordinates (`mEff = 8 > 64/11`) lock permanently in `[1/2, 1)`;
3. A uniform pure-denominator sleep shunt `Dsleep = 1/4` (`∈ (1/22, 6/11)`) selectively prunes
   fragile `m = 6` surface latches to `0` while preserving consolidated `m = 8` cores in `[1/2, 1)`. -/
theorem theia_canonicalConstants_cooperativeConsolidation_and_sleepPruning :
    let g : ℝ := 11 / 32
    let gL : ℝ := 1 / 2
    let tau : ℝ := (1 : ℝ) / 2 ^ 20
    let Dsleep : ℝ := 1 / 4
    (∀ y : ℝ, 0 ≤ y →
      shrinkTau tau ((g * (4 * y ^ 2)) / (gL + g * (4 * y ^ 2))) ≤ max 0 (y - tau)) ∧
    (∀ y : ℝ, 1 / 2 ≤ y →
      1 / 2 ≤ shrinkTau tau ((g * (8 * y ^ 2)) / (gL + g * (8 * y ^ 2)))) ∧
    (∀ y : ℝ, 0 ≤ y →
      shrinkTau tau ((g * (6 * y ^ 2)) / (gL + g * Dsleep + g * (6 * y ^ 2))) ≤ max 0 (y - tau)) ∧
    (∀ y : ℝ, 1 / 2 ≤ y →
      1 / 2 ≤ shrinkTau tau ((g * (8 * y ^ 2)) / (gL + g * Dsleep + g * (8 * y ^ 2)))) := by
  dsimp only
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_⟩
  · have h := theia_order2_subcritical_stepContraction
      (11 / 32) (1 / 2) ((1 : ℝ) / 2 ^ 20) 0 4 y
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hy (by norm_num)
    simpa using h
  · have h := (theia_order2_supercritical_lockIn_step
      (11 / 32) (1 / 2) ((1 : ℝ) / 2 ^ 20) 0 8 y
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hy (by norm_num)).1
    simpa using h
  · exact theia_order2_subcritical_stepContraction
      (11 / 32) (1 / 2) ((1 : ℝ) / 2 ^ 20) (1 / 4) 6 y
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hy (by norm_num)
  · exact (theia_order2_supercritical_lockIn_step
      (11 / 32) (1 / 2) ((1 : ℝ) / 2 ^ 20) (1 / 4) 8 y
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hy (by norm_num)).1

/-! ## §7. External-Amplitude Rigidity Ceiling vs. Internal Disinhibition Override -/

private lemma list_prod_abs_le_one {N : ℕ} (w : Fin N → ℝ) (hw : ∀ j, |w j| ≤ 1) :
    ∀ l : List (Fin N), |(l.map w).prod| ≤ 1
  | [] => by norm_num
  | a :: as => by
    simp only [List.map_cons, List.prod_cons, abs_mul]
    calc |w a| * |(as.map w).prod|
        ≤ 1 * 1 := mul_le_mul (hw a) (list_prod_abs_le_one w hw as) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- **Post-Step Monomial Amplitude Ceiling (`< 1` for arbitrary external sensory amplitude `u0`):**
Because `u0` enters both numerator and denominator of `ol1Step`, even unbounded external stimulus
amplitudes (`|u0| → ∞`) yield `|e.evalProd (ol1Step ... u0 zPrev)| < 1` on every non-empty hyperedge. -/
theorem theia_externalAmplitude_monomial_strictlyLtOne {N : ℕ}
    (g gL tau : ℝ) (hg : 0 ≤ g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (G : OneLawHypergraph N) (u0 zPrev : Fin N → ℝ) (e : OneLawTerm N)
    (hne : e.factors ≠ []) :
    |e.evalProd (ol1Step g gL tau G u0 zPrev)| < 1 := by
  unfold OneLawTerm.evalProd
  set w := ol1Step g gL tau G u0 zPrev
  have hw_lt : ∀ j, |w j| < 1 := fun j => ol1Step_abs_lt_one g gL tau hg hgL htau G u0 zPrev j
  have hw_le : ∀ j, |w j| ≤ 1 := fun j => (hw_lt j).le
  cases hf : e.factors with
  | nil => exact absurd hf hne
  | cons a as =>
    simp only [List.map_cons, List.prod_cons, abs_mul]
    calc |w a| * |(as.map w).prod|
        ≤ |w a| * 1 := mul_le_mul_of_nonneg_left (list_prod_abs_le_one w hw_le as) (abs_nonneg _)
      _ = |w a| := mul_one _
      _ < 1 := hw_lt a

/-- **External-Amplitude Core Rigidity Shielding:**
Because opposing cross-writes from saturated boundary pathways satisfy `|sOpp| ≤ dOpp ≤ mOpp`
independently of external stimulus amplitude `|u0| < ∞`, any entrenched internal core whose
internal support `Score` and protective shunt `D0` satisfy the basin-margin inequality stays
locked at `≥ 1/2` against arbitrarily large external sensory contradiction. -/
theorem theia_externalAmplitude_coreRigidity_shielding
    (g gL tau Score Dcore D0 mOpp sOpp dOpp : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau0 : 0 ≤ tau)
    (hDc : 0 ≤ Dcore) (hD0 : 0 ≤ D0) (hd0 : 0 ≤ dOpp)
    (hs_abs : |sOpp| ≤ dOpp) (hd_cap : dOpp ≤ mOpp)
    (hshield : (1 / 2 + tau) * (gL + g * (Dcore + D0 + mOpp)) ≤ g * (Score - mOpp)) :
    1 / 2 ≤ shrinkTau tau ((g * (Score + sOpp)) / (gL + g * (Dcore + D0 + dOpp))) := by
  have hden_real : 0 < gL + g * (Dcore + D0 + dOpp) := by nlinarith
  have hden_max : gL + g * (Dcore + D0 + dOpp) ≤ gL + g * (Dcore + D0 + mOpp) := by nlinarith
  have hs_low : -mOpp ≤ sOpp := by
    have h1 := (abs_le.1 hs_abs).1
    linarith
  have hnum_ge : g * (Score - mOpp) ≤ g * (Score + sOpp) := by nlinarith
  have hpos_lhs : 0 < (1 / 2 + tau) * (gL + g * (Dcore + D0 + mOpp)) :=
    mul_pos (by linarith) (lt_of_lt_of_le hden_real hden_max)
  have hnum_pos : 0 < g * (Score - mOpp) := lt_of_lt_of_le hpos_lhs hshield
  have htarg_ge : 1 / 2 + tau ≤ (g * (Score + sOpp)) / (gL + g * (Dcore + D0 + dOpp)) := by
    calc 1 / 2 + tau
        ≤ (g * (Score - mOpp)) / (gL + g * (Dcore + D0 + mOpp)) :=
          (le_div_iff₀ (lt_of_lt_of_le hden_real hden_max)).2 hshield
      _ ≤ (g * (Score - mOpp)) / (gL + g * (Dcore + D0 + dOpp)) :=
          div_le_div_of_nonneg_left hnum_pos.le hden_real hden_max
      _ ≤ (g * (Score + sOpp)) / (gL + g * (Dcore + D0 + dOpp)) :=
          div_le_div_of_nonneg_right hnum_ge hden_real.le
  unfold shrinkTau
  rw [if_pos (by linarith)]
  linarith

/-- **Internal Disinhibition / Shunt-Override Reversal Necessity:**
On an entrenched core of multiplicity `mCore` that external sensory amplitude cannot overwrite,
raising *internal* pure-denominator shunt load to `D0 ≥ mCore / 4 - gL / g` collapses the core
into the subcritical `≤ max 0 (y - τ)` contraction regime, unlocking it in finite ticks. -/
theorem theia_internalDisinhibition_shuntOverride_unlocksCore
    (g gL tau D0 mCore y : ℝ) (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (hD0 : 0 ≤ D0) (hm : 0 ≤ mCore) (hy : 0 ≤ y)
    (hdis : mCore / 4 - gL / g ≤ D0) :
    shrinkTau tau ((g * (mCore * y ^ 2)) / (gL + g * D0 + g * (mCore * y ^ 2))) ≤
      max 0 (y - tau) := by
  have hsub : g * mCore ≤ 4 * (gL + g * D0) := by
    have hmul : g * (mCore / 4 - gL / g) ≤ g * D0 := mul_le_mul_of_nonneg_left hdis hg.le
    have hrew : g * (mCore / 4 - gL / g) = (g * mCore) / 4 - gL := by
      field_simp [hg.ne']
    linarith
  exact theia_order2_subcritical_stepContraction g gL tau D0 mCore y hg hgL htau hD0 hm hy hsub

/-! ## §8. Permutation-Equivariant Block-Design Incidence (`0` Clone Collapse & Pairwise Binding) -/

/-- Block-summed One-Law column response on `C` columns wired to `Finset (Fin P)` port subsets `B c`. -/
noncomputable def blockColumnStep {P C : ℕ} (g gL tau : ℝ)
    (B : Fin C → Finset (Fin P)) (u : Fin P → ℝ) (c : Fin C) : ℝ :=
  shrinkTau tau ((g * ∑ p ∈ B c, u p) / (gL + g * ∑ p ∈ B c, |u p|))

/-- **Exact `S_P` Port-Permutation Equivariance of Combinatorial Block Incidence:**
Whenever port permutation `σ` permutes blocks by column permutation `π` (`B (π c) = (B c).map σ`),
permuting external ports commutes identically with column responses (`0` privileged port indices). -/
theorem theia_blockIncidence_portPermEquivariance {P C : ℕ} (g gL tau : ℝ)
    (B : Fin C → Finset (Fin P)) (σ : Equiv.Perm (Fin P)) (π : Equiv.Perm (Fin C))
    (hπ : ∀ c : Fin C, B (π c) = (B c).map σ.toEmbedding)
    (u : Fin P → ℝ) (c : Fin C) :
    blockColumnStep g gL tau B (fun p => u (σ.symm p)) (π c) =
      blockColumnStep g gL tau B u c := by
  unfold blockColumnStep
  rw [hπ c, Finset.sum_map, Finset.sum_map]
  simp

/-- **Injective Block Incidence Eliminates All Clone-Column Pairs from Zero Birth:**
Whenever `B` assigns distinct port subsets to distinct columns (`Function.Injective B`) and
`τ < g / (gL + g)`, every column pair `c1 ≠ c2` separates strictly at `t = 1` on a `{0, 1}` probe. -/
theorem theia_blockIncidence_injective_breaksAllClones {P C : ℕ} (g gL tau : ℝ)
    (_hg : 0 < g) (_hgL : 0 < gL) (htau0 : 0 ≤ tau) (htauSmall : tau < g / (gL + g))
    (B : Fin C → Finset (Fin P)) (hinj : Function.Injective B)
    (c1 c2 : Fin C) (hne : c1 ≠ c2) :
    ∃ u : Fin P → ℝ,
      blockColumnStep g gL tau B u c1 ≠ blockColumnStep g gL tau B u c2 := by
  have hdiff : ∃ p : Fin P, (p ∈ B c1 ∧ p ∉ B c2) ∨ (p ∈ B c2 ∧ p ∉ B c1) := by
    by_contra hno
    apply hne
    apply hinj
    ext p
    constructor <;> intro hp <;> by_contra hnp
    · exact hno ⟨p, Or.inl ⟨hp, hnp⟩⟩
    · exact hno ⟨p, Or.inr ⟨hp, hnp⟩⟩
  rcases hdiff with ⟨p, hcase⟩
  refine ⟨fun q => if q = p then (1 : ℝ) else 0, ?_⟩
  have habs : ∀ q : Fin P, |if q = p then (1 : ℝ) else 0| = if q = p then (1 : ℝ) else 0 := by
    intro q; split_ifs <;> norm_num
  have heval : ∀ S : Finset (Fin P),
      shrinkTau tau ((g * ∑ q ∈ S, (if q = p then (1 : ℝ) else 0)) /
        (gL + g * ∑ q ∈ S, |if q = p then (1 : ℝ) else 0|)) =
      if p ∈ S then g / (gL + g) - tau else 0 := by
    intro S
    simp_rw [habs, Finset.sum_ite_eq']
    by_cases hp : p ∈ S
    · simp only [hp, ite_true, mul_one]
      unfold shrinkTau
      rw [if_pos htauSmall]
    · simp only [hp, ite_false, mul_zero, add_zero, zero_div]
      exact shrinkTau_zero htau0
  unfold blockColumnStep
  rw [heval (B c1), heval (B c2)]
  have hpos : 0 < g / (gL + g) - tau := by linarith
  rcases hcase with ⟨h1, h2⟩ | ⟨h2, h1⟩
  · simp only [h1, h2, ite_true, ite_false]; exact hpos.ne'
  · simp only [h1, h2, ite_true, ite_false]; exact hpos.ne

/-- **`2`-Covering Block Incidence Guarantees Universal Pairwise Feature Coincidence:**
For every pair of distinct active ports `p1 ≠ p2`, a `2`-covering block family guarantees at least
one dedicated column receiving full `2 * a` coincidence drive strictly above single-port responses. -/
theorem theia_blockIncidence_twoDesign_universalPairCoincidence {P C : ℕ} (g gL tau a : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (_htau0 : 0 ≤ tau) (ha : 0 < a)
    (htau2 : tau < (g * (2 * a)) / (gL + g * (2 * a)))
    (B : Fin C → Finset (Fin P))
    (hcov : ∀ p1 p2 : Fin P, ∃ c : Fin C, p1 ∈ B c ∧ p2 ∈ B c)
    (p1 p2 : Fin P) (hp : p1 ≠ p2) :
    let u : Fin P → ℝ := fun q => if q = p1 ∨ q = p2 then a else 0
    ∃ c : Fin C,
      p1 ∈ B c ∧ p2 ∈ B c ∧
      shrinkTau tau ((g * a) / (gL + g * a)) < blockColumnStep g gL tau B u c := by
  intro u
  rcases hcov p1 p2 with ⟨c, hp1, hp2⟩
  refine ⟨c, hp1, hp2, ?_⟩
  have hu_nonneg : ∀ q, 0 ≤ u q := fun q => by dsimp [u]; split_ifs <;> linarith
  have habs : ∀ q, |u q| = u q := fun q => abs_of_nonneg (hu_nonneg q)
  have hpair_sub : ({p1, p2} : Finset (Fin P)) ⊆ B c := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> assumption
  have hsum_ge : 2 * a ≤ ∑ q ∈ B c, u q := by
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg hpair_sub (fun q _ _ => hu_nonneg q)
    rw [Finset.sum_pair hp] at hsub
    have hu1 : u p1 = a := by dsimp [u]; rw [if_pos (Or.inl rfl)]
    have hu2 : u p2 = a := by dsimp [u]; rw [if_pos (Or.inr rfl)]
    linarith
  unfold blockColumnStep
  simp_rw [habs]
  set S := ∑ q ∈ B c, u q
  have hden1 : 0 < gL + g * a := by positivity
  have hden2 : 0 < gL + g * (2 * a) := by positivity
  have hdenS : 0 < gL + g * S := by nlinarith
  have ht12 : (g * a) / (gL + g * a) < (g * (2 * a)) / (gL + g * (2 * a)) := by
    rw [div_lt_div_iff₀ hden1 hden2]
    have hd : g * (2 * a) * (gL + g * a) - g * a * (gL + g * (2 * a)) = g * gL * a := by ring
    linarith [mul_pos (mul_pos hg hgL) ha]
  have ht2S : (g * (2 * a)) / (gL + g * (2 * a)) ≤ (g * S) / (gL + g * S) := by
    rw [div_le_div_iff₀ hden2 hdenS]
    have hd : g * S * (gL + g * (2 * a)) - g * (2 * a) * (gL + g * S) =
        g * gL * (S - 2 * a) := by ring
    linarith [mul_nonneg (mul_pos hg hgL).le (sub_nonneg.2 hsum_ge)]
  have htS_gt_tau : tau < (g * S) / (gL + g * S) := htau2.trans_le ht2S
  have ht1_lt_S : (g * a) / (gL + g * a) < (g * S) / (gL + g * S) := ht12.trans_le ht2S
  unfold shrinkTau
  rw [if_pos htS_gt_tau]
  split_ifs with h1 h2
  · linarith
  · linarith [div_pos (mul_pos hg ha) hden1]
  · linarith

/-! ## §9. Two-Stage Offline Consolidation–Pruning Impossibility & Quadrature Sufficiency -/

private lemma shrinkTau_nonneg_of_nonneg (tau y : ℝ) (htau : 0 ≤ tau) (hy : 0 ≤ y) :
    0 ≤ shrinkTau tau y := by
  unfold shrinkTau
  split_ifs with h1 h2
  · linarith
  · linarith
  · exact le_rfl

/-- **Single-Phase Sleep Deep-Erasure Wall (`STBA1`):**
Whenever an offline sleep phase keeps neuromodulatory deep-plasticity shunting `D_deep` active in
the revisable regime (`g * m_deep < 4 * (gL + g * D_deep)`) so stale deep beliefs can be revised
once surface support vanishes (`s = 0`), running that single static phase for `n ≥ d0 / τ` steps
unconditionally erases every unrehearsed prior-day consolidated memory `(s = 0, d0 ≥ 0)` to `0`. -/
theorem theia_singlePhaseSleep_deepRevisability_erasesPriorCores
    (g gL tau m_deep D_deep d0 : ℝ) (n : ℕ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 < tau)
    (hm : 0 ≤ m_deep) (hD : 0 ≤ D_deep)
    (hsub : g * m_deep < 4 * (gL + g * D_deep))
    (hd0 : 0 ≤ d0) (hn : d0 / tau ≤ (n : ℝ)) :
    ((fun d : ℝ =>
      shrinkTau tau ((g * (m_deep * d ^ 2)) / (gL + g * (m_deep * d ^ 2 + D_deep))))^[n]) d0 = 0 := by
  set f : ℝ → ℝ := fun d =>
    shrinkTau tau ((g * (m_deep * d ^ 2)) / (gL + g * (m_deep * d ^ 2 + D_deep)))
  set M : ℕ → ℝ := fun t => (f^[t]) d0
  have hM0 : ∀ t : ℕ, 0 ≤ M t := by
    intro t
    induction t with
    | zero => exact hd0
    | succ t ih =>
      rw [show M (t + 1) = f (M t) from Function.iterate_succ_apply' f t d0]
      refine shrinkTau_nonneg_of_nonneg tau _ htau.le ?_
      exact div_nonneg (mul_nonneg hg.le (mul_nonneg hm (sq_nonneg _)))
        (by nlinarith [mul_nonneg hm (sq_nonneg (M t))])
  have hstep : ∀ t : ℕ, M (t + 1) ≤ max 0 (M t - tau) := by
    intro t
    rw [show M (t + 1) = f (M t) from Function.iterate_succ_apply' f t d0]
    dsimp [f]
    have hrew : gL + g * (m_deep * (M t) ^ 2 + D_deep) =
        gL + g * D_deep + g * (m_deep * (M t) ^ 2) := by ring
    rw [hrew]
    exact theia_order2_subcritical_stepContraction
      g gL tau D_deep m_deep (M t) hg hgL htau.le hD hm (hM0 t) hsub.le
  have hfin := (theia_subcriticalEnvelope_finiteTime_zero tau htau.le M hM0 hstep).2 n
  have hd_le : M 0 ≤ (n : ℝ) * tau := by
    dsimp [M]
    exact (div_le_iff₀ htau).1 hn
  exact hfin hd_le

/-- **Single-Phase Offline Consolidation–Pruning Impossibility Corollary:**
No single static offline phase keeping `D_deep` in the revisable regime (`g * m_deep < 4 * (gL + g * D_deep)`)
across a full `[0, 1]` surface-pruning horizon (`1 / τ ≤ n`) can retain any unrehearsed prior-day
consolidated memory `d_prior ∈ [1/2, 1)` above `1/2`. -/
theorem theia_singlePhaseSleep_consolidationPruning_impossibility
    (g gL tau m_deep D_deep d_prior : ℝ) (n : ℕ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 < tau)
    (hm : 0 ≤ m_deep) (hD : 0 ≤ D_deep)
    (hsub : g * m_deep < 4 * (gL + g * D_deep))
    (hd : 1 / 2 ≤ d_prior ∧ d_prior < 1) (hn : 1 / tau ≤ (n : ℝ)) :
    ¬ (1 / 2 ≤ ((fun d : ℝ =>
      shrinkTau tau ((g * (m_deep * d ^ 2)) / (gL + g * (m_deep * d ^ 2 + D_deep))))^[n]) d_prior) := by
  have hd0 : 0 ≤ d_prior := by linarith [hd.1]
  have hn_d : d_prior / tau ≤ (n : ℝ) := by
    calc d_prior / tau ≤ 1 / tau := div_le_div_of_nonneg_right hd.2.le htau.le
      _ ≤ (n : ℝ) := hn
  rw [theia_singlePhaseSleep_deepRevisability_erasesPriorCores
    g gL tau m_deep D_deep d_prior n hg hgL htau hm hD hsub hd0 hn_d]
  norm_num

/-- **Two-Phase Quadrature Sleep Sufficiency (`STBA2`, `swr_win * trn_down = 0`):**
Separating NREM sleep into orthogonal phases so Phase 2 shuts off neuromodulatory deep shunting
(`D_deep = 0`) while applying global surface-pruning shunt `D_surf` simultaneously:
1. Prunes untagged labile surface traces (`s_untagged ≥ 0`) to exact `0` in `n ≥ s_untagged / τ` ticks, and
2. Preserves both newly promoted and unrehearsed prior-day consolidated deep cores inside `[1/2, 1)`. -/
theorem theia_twoPhaseQuadratureSleep_selectivePruning_and_corePreservation
    (g gL tau m_surf m_deep D_surf s_untagged d_prior : ℝ) (n : ℕ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 < tau) (htauHalf : tau < 1 / 2)
    (hms : 0 ≤ m_surf) (hD : 0 ≤ D_surf)
    (hsurf_sub : g * m_surf < 4 * (gL + g * D_surf))
    (hdeep_sup : 4 * gL * (1 + 2 * tau) ≤ g * m_deep * (1 - 2 * tau))
    (hs0 : 0 ≤ s_untagged) (hd0 : 1 / 2 ≤ d_prior ∧ d_prior < 1)
    (hn : s_untagged / tau ≤ (n : ℝ)) :
    ((fun s : ℝ =>
      shrinkTau tau ((g * (m_surf * s ^ 2)) / (gL + g * (m_surf * s ^ 2 + D_surf))))^[n]) s_untagged = 0 ∧
    1 / 2 ≤ ((fun d : ℝ =>
      shrinkTau tau ((g * (m_deep * d ^ 2)) / (gL + g * (m_deep * d ^ 2))))^[n]) d_prior ∧
    ((fun d : ℝ =>
      shrinkTau tau ((g * (m_deep * d ^ 2)) / (gL + g * (m_deep * d ^ 2))))^[n]) d_prior < 1 := by
  have hprune := theia_singlePhaseSleep_deepRevisability_erasesPriorCores
    g gL tau m_surf D_surf s_untagged n hg hgL htau hms hD hsurf_sub hs0 hn
  have hm_pos : 0 < m_deep := by
    have h1 : 0 < 4 * gL * (1 + 2 * tau) := by positivity
    have h2 : 0 < 1 - 2 * tau := by linarith
    have h3 : 0 < g * m_deep * (1 - 2 * tau) := lt_of_lt_of_le h1 hdeep_sup
    have h4 : 0 < g * m_deep := pos_of_mul_pos_left h3 h2.le
    exact pos_of_mul_pos_right h4 hg.le
  set fd : ℝ → ℝ := fun d => shrinkTau tau ((g * (m_deep * d ^ 2)) / (gL + g * (m_deep * d ^ 2)))
  have hkeep : ∀ k : ℕ, 1 / 2 ≤ (fd^[k]) d_prior ∧ (fd^[k]) d_prior < 1 := by
    intro k
    induction k with
    | zero => exact hd0
    | succ k ih =>
      rw [Function.iterate_succ_apply' fd k d_prior]
      dsimp [fd]
      have hrew : gL + g * (m_deep * ((fd^[k]) d_prior) ^ 2) =
          gL + g * 0 + g * (m_deep * ((fd^[k]) d_prior) ^ 2) := by ring
      rw [hrew]
      refine theia_order2_supercritical_lockIn_step
        g gL tau 0 m_deep ((fd^[k]) d_prior) hg hgL htau.le htauHalf le_rfl hm_pos ih.1 ?_
      simpa using hdeep_sup
  exact ⟨hprune, (hkeep n).1, (hkeep n).2⟩

/-- **Canonical `F4a` Quadrature Sleep Instantiation (`g = 11/32, gL = 1/2, τ = 2^-20, m = 7`):**
At `F4a`'s canonical multiplicity `m_surf = m_deep = 7`, an active `mod_sq` shunt `(0, 6)` at
`mod ≥ 1/2` (`D_deep = 3/2`) puts the deep core into the revisable/erasable regime, whereas
quadrature Phase-2 `trn_down` `(0, 4)` at `trn ≥ 1/2` (`D_surf = 1, D_deep = 0`) prunes untagged
`m = 7` surface latches to `0` while keeping consolidated `m = 7` deep cores locked in `[1/2, 1)`. -/
theorem theia_canonicalSleepQuadrature_f4a (s_untagged d_prior : ℝ) (n : ℕ)
    (hs0 : 0 ≤ s_untagged) (hd0 : 1 / 2 ≤ d_prior ∧ d_prior < 1)
    (hn : s_untagged / ((1 : ℝ) / 2 ^ 20) ≤ (n : ℝ)) :
    let g : ℝ := 11 / 32
    let gL : ℝ := 1 / 2
    let tau : ℝ := (1 : ℝ) / 2 ^ 20
    ((fun d : ℝ =>
      shrinkTau tau ((g * (7 * d ^ 2)) / (gL + g * (7 * d ^ 2 + 3 / 2))))^[n]) s_untagged = 0 ∧
    ((fun s : ℝ =>
      shrinkTau tau ((g * (7 * s ^ 2)) / (gL + g * (7 * s ^ 2 + 1))))^[n]) s_untagged = 0 ∧
    1 / 2 ≤ ((fun d : ℝ =>
      shrinkTau tau ((g * (7 * d ^ 2)) / (gL + g * (7 * d ^ 2))))^[n]) d_prior ∧
    ((fun d : ℝ =>
      shrinkTau tau ((g * (7 * d ^ 2)) / (gL + g * (7 * d ^ 2))))^[n]) d_prior < 1 := by
  dsimp only
  have h1 := theia_singlePhaseSleep_deepRevisability_erasesPriorCores
    (11 / 32) (1 / 2) ((1 : ℝ) / 2 ^ 20) 7 (3 / 2) s_untagged n
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs0 hn
  have h2 := theia_twoPhaseQuadratureSleep_selectivePruning_and_corePreservation
    (11 / 32) (1 / 2) ((1 : ℝ) / 2 ^ 20) 7 7 1 s_untagged d_prior n
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs0 hd0 hn
  exact ⟨h1, h2.1, h2.2.1, h2.2.2⟩

/-! ## §10. Exact 3-Channel Rational Box Corner Law, `StageChain` Chart-Basin Licensing & Degree-Mismatch Polarity Inversion -/

/-- **Degree-Mismatch Polarity-Inversion Threshold & Matched-Degree Cure (`STBA3`):**
1. Combining a higher-order cubic excitatory hyperedge `+m3 * x^3` with a lower-order quadratic
   inhibitory hyperedge `-m2 * x^2` (`m3, m2 > 0`) creates a sub-threshold negative polarity-inversion
   pocket across the entire interval `0 < x < m2 / m3` (e.g. `+6 x^3 - 4 x^2 < 0` on `(0, 2/3)`).
2. Adding a matched-degree `Order-2` excitatory hyperedge `+m2_pos * x^2` with `m2 ≤ m2_pos`
   restores strict positivity across all `x > 0`. -/
theorem theia_degreeMismatch_cubicMinusQuad_signFlip_iff
    (m3 m2 m2_pos x : ℝ) (hm3 : 0 < m3) (_hm2 : 0 < m2) (hx : 0 < x) :
    (m3 * x ^ 3 - m2 * x ^ 2 < 0 ↔ x < m2 / m3) ∧
    (m2 ≤ m2_pos → 0 < m2_pos * x ^ 2 + m3 * x ^ 3 - m2 * x ^ 2) := by
  have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx
  have hx3 : 0 < x ^ 3 := pow_pos hx 3
  refine ⟨?_, fun hge => ?_⟩
  · have hfac : m3 * x ^ 3 - m2 * x ^ 2 = x ^ 2 * (m3 * x - m2) := by ring
    rw [hfac]
    constructor
    · intro hneg
      have hlin : m3 * x - m2 < 0 := by
        by_contra hnn
        have hge0 : 0 ≤ m3 * x - m2 := not_lt.1 hnn
        linarith [mul_nonneg hx2.le hge0]
      exact (lt_div_iff₀ hm3).2 (by linarith)
    · intro hlt
      have hlin : m3 * x - m2 < 0 := by linarith [(lt_div_iff₀ hm3).1 hlt]
      exact mul_neg_of_pos_of_neg hx2 hlin
  · have hrew : m2_pos * x ^ 2 + m3 * x ^ 3 - m2 * x ^ 2 =
        (m2_pos - m2) * x ^ 2 + m3 * x ^ 3 := by ring
    rw [hrew]
    have h1 : 0 ≤ (m2_pos - m2) * x ^ 2 := mul_nonneg (by linarith) hx2.le
    have h2 : 0 < m3 * x ^ 3 := mul_pos hm3 hx3
    linarith

private lemma threeChannel_raw_mono_PM (g gL P1 P2 M1 M2 S : ℝ)
    (hg : 0 < g) (hgL : 0 < gL)
    (hP1 : 0 ≤ P1) (hP : P1 ≤ P2) (hM2 : 0 ≤ M2) (hM : M2 ≤ M1) (hS : 0 ≤ S) :
    (g * (P1 - M1)) / (gL + g * (P1 + M1 + S)) ≤
      (g * (P2 - M2)) / (gL + g * (P2 + M2 + S)) := by
  have hD1 : 0 < gL + g * (P1 + M1 + S) := by nlinarith
  have hD2 : 0 < gL + g * (P2 + M2 + S) := by nlinarith
  rw [div_le_div_iff₀ hD1 hD2]
  have hid : g * (P2 - M2) * (gL + g * (P1 + M1 + S)) -
      g * (P1 - M1) * (gL + g * (P2 + M2 + S)) =
      g * (gL + g * S) * ((P2 - P1) + (M1 - M2)) +
      2 * g ^ 2 * ((P2 - P1) * M1 + P1 * (M1 - M2)) := by ring
  have hterm1 : 0 ≤ g * (gL + g * S) * ((P2 - P1) + (M1 - M2)) :=
    mul_nonneg (mul_nonneg hg.le (by nlinarith)) (by linarith)
  have hterm2 : 0 ≤ 2 * g ^ 2 * ((P2 - P1) * M1 + P1 * (M1 - M2)) :=
    mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by linarith) (by linarith))
      (mul_nonneg hP1 (by linarith)))
  linarith

/-- **Exact Sharp 3-Channel Divisive Rational Box Enclosure (`STBA4`):**
For any independent channel intervals `P ∈ [P_lo, P_hi] ⊆ [0, ∞)`, `M ∈ [M_lo, M_hi] ⊆ [0, ∞)`,
and `S ∈ [S_lo, S_hi] ⊆ [0, ∞)`, the 3-channel One-Law update is tightly enclosed by two explicit
box corners (selecting `S_hi` vs. `S_lo` according to the sign of `P - M` at each corner). -/
theorem theia_threeChannel_sharpBoxEnclosure
    (g gL tau P P_lo P_hi M M_lo M_hi S S_lo S_hi : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (hP0 : 0 ≤ P_lo) (hP : P_lo ≤ P ∧ P ≤ P_hi)
    (hM0 : 0 ≤ M_lo) (hM : M_lo ≤ M ∧ M ≤ M_hi)
    (hS0 : 0 ≤ S_lo) (hS : S_lo ≤ S ∧ S ≤ S_hi) :
    let S_for_lo := if M_hi ≤ P_lo then S_hi else S_lo
    let S_for_hi := if M_lo ≤ P_hi then S_lo else S_hi
    shrinkTau tau ((g * (P_lo - M_hi)) / (gL + g * (P_lo + M_hi + S_for_lo))) ≤
      shrinkTau tau ((g * (P - M)) / (gL + g * (P + M + S))) ∧
    shrinkTau tau ((g * (P - M)) / (gL + g * (P + M + S))) ≤
      shrinkTau tau ((g * (P_hi - M_lo)) / (gL + g * (P_hi + M_lo + S_for_hi))) := by
  have hS_pos : 0 ≤ S := le_trans hS0 hS.1
  have hM_pos : 0 ≤ M := le_trans hM0 hM.1
  have hPM_lo := threeChannel_raw_mono_PM g gL P_lo P M_hi M S hg hgL hP0 hP.1
    hM_pos hM.2 hS_pos
  have hPM_hi := threeChannel_raw_mono_PM g gL P P_hi M M_lo S hg hgL (le_trans hP0 hP.1)
    hP.2 hM0 hM.1 hS_pos
  refine ⟨theia_shrinkTau_mono tau _ _ htau (le_trans ?_ hPM_lo),
          theia_shrinkTau_mono tau _ _ htau (le_trans hPM_hi ?_)⟩
  · have hDS : 0 < gL + g * (P_lo + M_hi + S) := by nlinarith
    split_ifs with hsign
    · have hDhi : 0 < gL + g * (P_lo + M_hi + S_hi) := by nlinarith
      rw [div_le_div_iff₀ hDhi hDS]
      have hid : g * (P_lo - M_hi) * (gL + g * (P_lo + M_hi + S_hi)) -
          g * (P_lo - M_hi) * (gL + g * (P_lo + M_hi + S)) =
          g ^ 2 * (P_lo - M_hi) * (S_hi - S) := by ring
      have hnn : 0 ≤ g ^ 2 * (P_lo - M_hi) * (S_hi - S) :=
        mul_nonneg (mul_nonneg (sq_nonneg g) (by linarith)) (by linarith)
      linarith
    · have hlt : P_lo < M_hi := not_le.1 hsign
      have hDlo : 0 < gL + g * (P_lo + M_hi + S_lo) := by nlinarith
      rw [div_le_div_iff₀ hDlo hDS]
      have hid : g * (P_lo - M_hi) * (gL + g * (P_lo + M_hi + S_lo)) -
          g * (P_lo - M_hi) * (gL + g * (P_lo + M_hi + S)) =
          g ^ 2 * (M_hi - P_lo) * (S - S_lo) := by ring
      have hnn : 0 ≤ g ^ 2 * (M_hi - P_lo) * (S - S_lo) :=
        mul_nonneg (mul_nonneg (sq_nonneg g) (by linarith)) (by linarith)
      linarith
  · have hDS : 0 < gL + g * (P_hi + M_lo + S) := by nlinarith
    split_ifs with hsign
    · have hDlo : 0 < gL + g * (P_hi + M_lo + S_lo) := by nlinarith
      rw [div_le_div_iff₀ hDS hDlo]
      have hid : g * (P_hi - M_lo) * (gL + g * (P_hi + M_lo + S)) -
          g * (P_hi - M_lo) * (gL + g * (P_hi + M_lo + S_lo)) =
          g ^ 2 * (P_hi - M_lo) * (S - S_lo) := by ring
      have hnn : 0 ≤ g ^ 2 * (P_hi - M_lo) * (S - S_lo) :=
        mul_nonneg (mul_nonneg (sq_nonneg g) (by linarith)) (by linarith)
      linarith
    · have hlt : P_hi < M_lo := not_le.1 hsign
      have hDhi : 0 < gL + g * (P_hi + M_lo + S_hi) := by nlinarith
      rw [div_le_div_iff₀ hDS hDhi]
      have hid : g * (P_hi - M_lo) * (gL + g * (P_hi + M_lo + S)) -
          g * (P_hi - M_lo) * (gL + g * (P_hi + M_lo + S_hi)) =
          g ^ 2 * (M_lo - P_hi) * (S_hi - S) := by ring
      have hnn : 0 ≤ g ^ 2 * (M_lo - P_hi) * (S_hi - S) :=
        mul_nonneg (mul_nonneg (sq_nonneg g) (by linarith)) (by linarith)
      linarith

/-! ## §11. Origin `Order-1` 2-Cycle Escape vs. Cascaded Acyclic DAG Dark-Extinction Horizon Sum -/

private lemma sub_tau_le_shrinkTau_of_nonneg (tau y : ℝ) (htau : 0 ≤ tau) (hy : 0 ≤ y) :
    y - tau ≤ shrinkTau tau y := by
  unfold shrinkTau
  split_ifs with h1 h2
  · exact le_rfl
  · linarith
  · linarith

private lemma mmHop_mono (G gL u1 u2 : ℝ) (hG : 0 < G) (hgL : 0 < gL)
    (hu1 : 0 ≤ u1) (hu : u1 ≤ u2) :
    (G * u1) / (gL + G * u1) ≤ (G * u2) / (gL + G * u2) := by
  have hD1 : 0 < gL + G * u1 := by nlinarith
  have hD2 : 0 < gL + G * u2 := by nlinarith
  rw [div_le_div_iff₀ hD1 hD2]
  have hid : G * u2 * (gL + G * u1) - G * u1 * (gL + G * u2) =
      G * gL * (u2 - u1) := by ring
  linarith [mul_nonneg (mul_pos hG hgL).le (sub_nonneg.2 hu)]

private lemma mmHop_lipschitz_nonneg (G gL u1 u2 : ℝ) (hG : 0 < G) (hgL : 0 < gL)
    (hu1 : 0 ≤ u1) (hu : u1 ≤ u2) :
    (G * u2) / (gL + G * u2) - (G * u1) / (gL + G * u1) ≤ (G / gL) * (u2 - u1) := by
  have hD1 : 0 < gL + G * u1 := by nlinarith
  have hD2 : 0 < gL + G * u2 := by nlinarith
  have hdiff : (G * u2) / (gL + G * u2) - (G * u1) / (gL + G * u1) =
      (G * gL * (u2 - u1)) / ((gL + G * u2) * (gL + G * u1)) := by
    field_simp [hD1.ne', hD2.ne']
    ring
  rw [hdiff]
  have hden_ge : gL ^ 2 ≤ (gL + G * u2) * (gL + G * u1) := by
    have hu2 : 0 ≤ u2 := le_trans hu1 hu
    nlinarith [mul_nonneg hG.le hu1, mul_nonneg hG.le hu2]
  have hnum_nn : 0 ≤ G * gL * (u2 - u1) :=
    mul_nonneg (mul_pos hG hgL).le (sub_nonneg.2 hu)
  calc (G * gL * (u2 - u1)) / ((gL + G * u2) * (gL + G * u1))
      ≤ (G * gL * (u2 - u1)) / gL ^ 2 :=
        div_le_div_of_nonneg_left hnum_nn (sq_pos_of_pos hgL) hden_ge
    _ = (G / gL) * (u2 - u1) := by
        field_simp [hgL.ne']

/-- **Origin `Order-1` Positive 2-Cycle Escape (`STBA5A`, Crick–Koch Strong-Loop Obstruction):**
Whenever two coordinates form a reciprocal positive `Order-1` (`k = 1`) feedback loop with
2-hop origin loop gain `(g * m1) * (g * m2) > gL^2`, there exists `τ_max > 0` such that for every
`0 ≤ τ < τ_max`, a dark perturbation `(x0, 0)` with `x0 > 0` never extinguishes to `0` (`x(2k) ≥ x0`
for all `k ∈ ℕ`). -/
theorem theia_order1_twoCycle_originEscape
    (g gL m1 m2 : ℝ) (hg : 0 < g) (hgL : 0 < gL) (hm1 : 0 < m1) (hm2 : 0 < m2)
    (hloop : gL ^ 2 < (g * m1) * (g * m2)) :
    ∃ tau_max > 0, ∀ tau : ℝ, 0 ≤ tau → tau < tau_max →
      ∃ x0 > 0, ∀ k : ℕ,
        x0 ≤ (((fun p : ℝ × ℝ =>
          (shrinkTau tau ((g * (m1 * p.2)) / (gL + g * |m1 * p.2|)),
           shrinkTau tau ((g * (m2 * p.1)) / (gL + g * |m2 * p.1|))))^[2 * k]) (x0, 0)).1 := by
  set G1 := g * m1
  set G2 := g * m2
  have hG1 : 0 < G1 := mul_pos hg hm1
  have hG2 : 0 < G2 := mul_pos hg hm2
  set Δ := G1 * G2 - gL ^ 2
  have hΔ : 0 < Δ := sub_pos.2 hloop
  set x0 := Δ / (2 * G2 * (gL + G1))
  have hx0 : 0 < x0 := div_pos hΔ (by positivity)
  set δ := (x0 * (Δ / 2)) / (gL ^ 2 + Δ / 2)
  have hδ : 0 < δ := div_pos (mul_pos hx0 (half_pos hΔ)) (by positivity)
  set L := 1 + G1 / gL
  have hL : 0 < L := by positivity
  refine ⟨δ / L, div_pos hδ hL, fun tau htau0 htau_lt => ⟨x0, hx0, ?_⟩⟩
  set h1 : ℝ → ℝ := fun y => shrinkTau tau ((g * (m1 * y)) / (gL + g * |m1 * y|))
  set h2 : ℝ → ℝ := fun x => shrinkTau tau ((g * (m2 * x)) / (gL + g * |m2 * x|))
  set F : ℝ × ℝ → ℝ × ℝ := fun p => (h1 p.2, h2 p.1)
  have h1_zero : h1 0 = 0 := by
    dsimp [h1]; simp [shrinkTau_zero htau0]
  have h2_zero : h2 0 = 0 := by
    dsimp [h2]; simp [shrinkTau_zero htau0]
  have h1_eq_nonneg : ∀ y : ℝ, 0 ≤ y → h1 y = shrinkTau tau ((G1 * y) / (gL + G1 * y)) := by
    intro y hy
    dsimp [h1, G1]
    have hmy : 0 ≤ m1 * y := mul_nonneg hm1.le hy
    rw [abs_of_nonneg hmy]
    ring_nf
  have h2_eq_nonneg : ∀ x : ℝ, 0 ≤ x → h2 x = shrinkTau tau ((G2 * x) / (gL + G2 * x)) := by
    intro x hx
    dsimp [h2, G2]
    have hmx : 0 ≤ m2 * x := mul_nonneg hm2.le hx
    rw [abs_of_nonneg hmx]
    ring_nf
  have h1_mono : ∀ u1 u2 : ℝ, 0 ≤ u1 → u1 ≤ u2 → h1 u1 ≤ h1 u2 := by
    intro u1 u2 hu1 hu
    rw [h1_eq_nonneg u1 hu1, h1_eq_nonneg u2 (le_trans hu1 hu)]
    exact theia_shrinkTau_mono tau _ _ htau0 (mmHop_mono G1 gL u1 u2 hG1 hgL hu1 hu)
  have h2_mono : ∀ u1 u2 : ℝ, 0 ≤ u1 → u1 ≤ u2 → h2 u1 ≤ h2 u2 := by
    intro u1 u2 hu1 hu
    rw [h2_eq_nonneg u1 hu1, h2_eq_nonneg u2 (le_trans hu1 hu)]
    exact theia_shrinkTau_mono tau _ _ htau0 (mmHop_mono G2 gL u1 u2 hG2 hgL hu1 hu)
  have h2_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ h2 x := by
    intro x hx
    rw [← h2_zero]
    exact h2_mono 0 x le_rfl hx
  -- Prove `x0 ≤ h1 (h2 x0)` at the base point `x0`
  have hbase : x0 ≤ h1 (h2 x0) := by
    set y0 := (G2 * x0) / (gL + G2 * x0)
    have hy0_nn : 0 ≤ y0 := div_nonneg (mul_nonneg hG2.le hx0.le) (by positivity)
    have hy1_nn : 0 ≤ h2 x0 := h2_nonneg x0 hx0.le
    have hy1_le_y0 : h2 x0 ≤ y0 := by
      rw [h2_eq_nonneg x0 hx0.le]
      unfold shrinkTau
      split_ifs with ha hb <;> linarith
    have hy1_ge : y0 - tau ≤ h2 x0 := by
      rw [h2_eq_nonneg x0 hx0.le]
      exact sub_tau_le_shrinkTau_of_nonneg tau y0 htau0 hy0_nn
    have hf0_eq : (G1 * y0) / (gL + G1 * y0) = x0 + δ := by
      have hDx : 0 < gL + G2 * x0 := by positivity
      have hDy : 0 < gL + G1 * y0 := by positivity
      have hD2 : 0 < gL ^ 2 + G2 * (gL + G1) * x0 := by positivity
      have hcomp : (G1 * y0) / (gL + G1 * y0) =
          (G1 * G2 * x0) / (gL ^ 2 + G2 * (gL + G1) * x0) := by
        dsimp [y0]
        field_simp [hDx.ne', hDy.ne', hD2.ne']
        ring
      have hGx0 : G2 * (gL + G1) * x0 = Δ / 2 := by
        dsimp [x0]
        have hG2g : 0 < 2 * G2 * (gL + G1) := by positivity
        field_simp [hG2g.ne']
      rw [hcomp, hGx0]
      dsimp [δ]
      have hDdel : 0 < gL ^ 2 + Δ / 2 := by positivity
      field_simp [hDdel.ne']
      dsimp [Δ]
      ring
    have hlip := mmHop_lipschitz_nonneg G1 gL (h2 x0) y0 hG1 hgL hy1_nn hy1_le_y0
    have hy0_diff : y0 - h2 x0 ≤ tau := by linarith
    have hstep2_raw_ge : x0 + δ - (G1 / gL) * tau ≤ (G1 * (h2 x0)) / (gL + G1 * (h2 x0)) := by
      have hmul_tau : (G1 / gL) * (y0 - h2 x0) ≤ (G1 / gL) * tau :=
        mul_le_mul_of_nonneg_left hy0_diff (by positivity)
      linarith [hf0_eq, hlip, hmul_tau]
    have hstep2_nn : 0 ≤ (G1 * (h2 x0)) / (gL + G1 * (h2 x0)) :=
      div_nonneg (mul_nonneg hG1.le hy1_nn) (by positivity)
    have h1_ge := sub_tau_le_shrinkTau_of_nonneg tau ((G1 * (h2 x0)) / (gL + G1 * (h2 x0)))
      htau0 hstep2_nn
    rw [h1_eq_nonneg (h2 x0) hy1_nn]
    have htau_bound : tau * L < δ := (lt_div_iff₀ hL).1 htau_lt
    dsimp [L] at htau_bound
    linarith
  have htwo : ∀ x : ℝ, (F^[2]) (x, 0) = (h1 (h2 x), 0) := by
    intro x
    change F (F (x, 0)) = (h1 (h2 x), 0)
    dsimp [F]
    rw [h1_zero, h2_zero]
  have hind : ∀ k : ℕ, ∃ xk : ℝ, x0 ≤ xk ∧ ((F^[2 * k]) (x0, 0)) = (xk, 0) := by
    intro k
    induction k with
    | zero => exact ⟨x0, le_rfl, rfl⟩
    | succ k ih =>
      rcases ih with ⟨xk, hxk, heq⟩
      refine ⟨h1 (h2 xk), ?_, ?_⟩
      · have h2_step : h2 x0 ≤ h2 xk := h2_mono x0 xk hx0.le hxk
        have h1_step : h1 (h2 x0) ≤ h1 (h2 xk) :=
          h1_mono (h2 x0) (h2 xk) (h2_nonneg x0 hx0.le) h2_step
        exact le_trans hbase h1_step
      · have hmul : 2 * (k + 1) = 2 + 2 * k := by ring
        rw [hmul, Function.iterate_add_apply, heq, htwo xk]
  intro k
  rcases hind k with ⟨xk, hxk, heq⟩
  rw [heq]
  exact hxk

/-- **Cascaded Acyclic DAG Dark-Extinction Horizon Sum (`STBA5B`):**
For any two-stage triangular DAG `F (x, y) = (f1 x, f2 x y)` with rest point `(z1, z2)`
(`f1 z1 = z1`, `f2 z1 z2 = z2`), if upstream stage `f1` extinguishes to `z1` in `T1` ticks and
downstream stage `f2 z1` extinguishes to `z2` in `T2` ticks once upstream activity reaches `z1`,
then the coupled system extinguishes to `(z1, z2)` for all `n ≥ T1 + T2`. -/
theorem theia_cascadedDag_darkExtinction_horizonSum
    {S1 S2 : Type*} (z1 : S1) (z2 : S2)
    (f1 : S1 → S1) (f2 : S1 → S2 → S2) (T1 T2 : ℕ)
    (h1_zero : f1 z1 = z1) (h2_zero : f2 z1 z2 = z2)
    (hT1 : (f1^[T1]) = fun _ => z1) :
    ∀ x0 : S1, ∀ y0 : S2,
      ((f2 z1)^[T2]) (((fun p : S1 × S2 => (f1 p.1, f2 p.1 p.2))^[T1]) (x0, y0)).2 = z2 →
      ∀ n : ℕ, T1 + T2 ≤ n →
        ((fun p : S1 × S2 => (f1 p.1, f2 p.1 p.2))^[n]) (x0, y0) = (z1, z2) := by
  set F : S1 × S2 → S1 × S2 := fun p => (f1 p.1, f2 p.1 p.2)
  have hfst : ∀ (k : ℕ) (p : S1 × S2), ((F^[k]) p).1 = (f1^[k]) p.1 := by
    intro k p
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply' F k p, Function.iterate_succ_apply' f1 k p.1]
      dsimp [F]
      rw [ih]
  have hafter : ∀ (k : ℕ) (y : S2), (F^[k]) (z1, y) = (z1, ((f2 z1)^[k]) y) := by
    intro k y
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply' F k (z1, y), Function.iterate_succ_apply' (f2 z1) k y, ih]
      dsimp [F]
      rw [h1_zero]
  have hfix : ∀ k : ℕ, (F^[k]) (z1, z2) = (z1, z2) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply' F k (z1, z2), ih]
      dsimp [F]
      rw [h1_zero, h2_zero]
  intro x0 y0 hyT2 n hn
  have hdecomp : n = (n - (T1 + T2)) + (T2 + T1) := by omega
  rw [hdecomp, Function.iterate_add_apply, Function.iterate_add_apply]
  set p1 := (F^[T1]) (x0, y0)
  have hp1_fst : p1.1 = z1 := by
    dsimp [p1]
    rw [hfst T1 (x0, y0), hT1]
  have hp1_eq : p1 = (z1, p1.2) := Prod.ext hp1_fst rfl
  rw [hp1_eq, hafter T2 p1.2, hyT2, hfix (n - (T1 + T2))]

/-- **Sharpness of Serial DAG Horizon Addition (`R`-Rank Relay Waterfall Lower Bound):**
On a serial `(R + 1)`-rank relay `z(t+1, 0) = 0`, `z(t+1, r+1) = hop (z(t, r))` where `hop 0 = 0`
and `hop^[r] a > 0`, an initial rank-`0` state `(a, 0, …, 0)` remains strictly nonzero at rank `r`
at step `t = r`, proving that serial dark-relaxation waterfalls take at least `R + 1` ticks (`∑ 1`)
rather than `max = 1` tick. -/
theorem theia_serialRelay_impulseHorizon_addsAcrossRanks
    {R : ℕ} (hop : ℝ → ℝ) (a : ℝ)
    (hpos : ∀ r : ℕ, r ≤ R → 0 < (hop^[r]) a) :
    let step : (Fin (R + 1) → ℝ) → (Fin (R + 1) → ℝ) := fun z i =>
      if _ : i.val = 0 then 0
      else hop (z ⟨i.val - 1, by omega⟩)
    let z0 : Fin (R + 1) → ℝ := fun i => if i.val = 0 then a else 0
    0 < ((step^[R]) z0) ⟨R, Nat.lt_succ_self R⟩ := by
  intro step z0
  have hdiag : ∀ (t : ℕ) (ht : t ≤ R),
      ((step^[t]) z0) ⟨t, Nat.lt_succ_of_le ht⟩ = (hop^[t]) a := by
    intro t
    induction t with
    | zero =>
      intro _
      simp [z0]
    | succ t ih =>
      intro ht
      rw [Function.iterate_succ_apply' step t z0, Function.iterate_succ_apply' hop t a]
      have hstep_succ : step ((step^[t]) z0) ⟨t + 1, Nat.lt_succ_of_le ht⟩ =
          hop (((step^[t]) z0) ⟨t, Nat.lt_succ_of_le (by omega)⟩) := by
        dsimp only [step]
        rw [dif_neg (Nat.succ_ne_zero t)]
        rfl
      rw [hstep_succ, ih (by omega)]
  rw [hdiag R le_rfl]
  exact hpos R le_rfl

/-! ## §12. Conjunctive Dark-Support Step Annihilation & Sub-Hypergraph Flux Reduction -/

/-- **Conjunctive Dark-Support Step Annihilation (`EDA1`):**
If every active (`s_e ≠ 0`) incoming hyperedge at dark coordinate `i` (`u i = 0`) contains at least
one factor outside `K` (e.g. waking coincidence `pp ∉ K` multiplying sleep replay `mod ∈ K`), then
`ol1Step` steps `i` to exact `0` for every state `z` supported on `K` (`0 * z_mod = 0`). -/
theorem theia_conjunctiveDarkSupport_stepZero {N : ℕ}
    (g gL tau : ℝ) (htau : 0 ≤ tau)
    (G : OneLawHypergraph N) (K : Finset (Fin N)) (u z : Fin N → ℝ) (i : Fin N)
    (hu : u i = 0)
    (hzK : ∀ j : Fin N, j ∉ K → z j = 0)
    (hconj : ∀ e ∈ G.incoming i, e.sign ≠ TermSign.zero → ∃ j ∈ e.factors, j ∉ K) :
    ol1Step g gL tau G u z i = 0 :=
  ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G u z i hu fun e he hs =>
    let ⟨j, hjf, hjK⟩ := hconj e he hs
    ⟨j, hjf, hzK j hjK⟩

private lemma list_map_sum_filter_of_false_zero {α : Type*} (l : List α) (p : α → Bool)
    (f : α → ℝ) (hf : ∀ a ∈ l, p a = false → f a = 0) :
    (l.map f).sum = ((l.filter p).map f).sum := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    have ihas : (as.map f).sum = ((as.filter p).map f).sum :=
      ih fun x hx hp => hf x (List.mem_cons_of_mem a hx) hp
    cases hp : p a
    · rw [List.map_cons, List.sum_cons, List.filter_cons_of_neg (by simp [hp]),
        hf a List.mem_cons_self hp, zero_add, ihas]
    · rw [List.map_cons, List.sum_cons, List.filter_cons_of_pos hp, List.map_cons,
        List.sum_cons, ihas]

/-- **Conjunctive Dark-Support Sub-Hypergraph Flux Reduction (`EDA1B`):**
For any state `z` vanishing outside `K`, both `signedSum` and `denomSum` at coordinate `i` reduce
identically to the sub-hypergraph `G_K` retaining only hyperedges whose **entire** factor tuple lies
inside `K`—justifying conjunctive (`all`-factor) static dark-calcification multiplicity bounds. -/
theorem theia_conjunctiveDarkSupport_fluxReduction {N : ℕ}
    (G : OneLawHypergraph N) (K : Finset (Fin N)) (z : Fin N → ℝ) (i : Fin N)
    (hzK : ∀ j : Fin N, j ∉ K → z j = 0) :
    let G_K : OneLawHypergraph N :=
      ⟨fun v => (G.incoming v).filter (fun e => e.factors.all (fun j => decide (j ∈ K)))⟩
    G.signedSum z i = G_K.signedSum z i ∧ G.denomSum z i = G_K.denomSum z i := by
  intro G_K
  have hzero : ∀ e ∈ G.incoming i,
      e.factors.all (fun j => decide (j ∈ K)) = false → e.evalProd z = 0 := by
    intro e _ hall_false
    obtain ⟨j, hj_mem, hj_false⟩ := List.all_eq_false.1 hall_false
    have hj_not : j ∉ K := by simpa using hj_false
    exact OneLawTerm.evalProd_eq_zero_of_mem e z hj_mem (hzK j hj_not)
  refine ⟨?_, ?_⟩
  · unfold OneLawHypergraph.signedSum
    exact list_map_sum_filter_of_false_zero (G.incoming i)
      (fun e => e.factors.all (fun j => decide (j ∈ K)))
      (fun e => e.sign.toReal * (e.mult : ℝ) * e.evalProd z)
      (fun e he hp => by rw [hzero e he hp, mul_zero])
  · unfold OneLawHypergraph.denomSum
    exact list_map_sum_filter_of_false_zero (G.incoming i)
      (fun e => e.factors.all (fun j => decide (j ∈ K)))
      (fun e => (e.mult : ℝ) * |e.evalProd z|)
      (fun e he hp => by rw [hzero e he hp, abs_zero, mul_zero])

/-! ## §13. Plasticity Saturation Contrast Collapse, Sparse Selectivity & Coach-Overshadowing Transfer Drop -/

/-- **Blanket Latch Flood Annihilates Differential Action Contrast (`EDA2`):**
When two competing action channels read symmetric associative memory pools (`∑ wA = ∑ wB = W`) and
indiscriminate plasticity saturates every memory latch to a uniform level `d_star ≥ 0` ("Blanket Latch
Flood"), post-shunt differential motor contrast collapses identically to `0`. -/
theorem theia_blanketLatchFlood_collapses_differentialMargin {C : ℕ}
    (g gL tau D0 W d_star : ℝ) (wA wB : Fin C → ℝ)
    (hwA_sum : ∑ c : Fin C, wA c = W) (hwB_sum : ∑ c : Fin C, wB c = W)
    (hd : 0 ≤ d_star) :
    shrinkTau tau ((g * ∑ c : Fin C, wA c * d_star) / (gL + g * ((∑ c : Fin C, wA c * |d_star|) + D0))) -
    shrinkTau tau ((g * ∑ c : Fin C, wB c * d_star) / (gL + g * ((∑ c : Fin C, wB c * |d_star|) + D0))) = 0 := by
  rw [abs_of_nonneg hd, ← Finset.sum_mul, ← Finset.sum_mul, hwA_sum, hwB_sum]
  exact sub_self _

/-- **Sparse Selective Consolidation Preserves Strictly Positive Action Contrast:**
On the same competing readout architecture, consolidating a sparse selective latch at `c0` where
`wB c0 = 0 < wA c0` and `(g * (wA c0 * d_star)) / (gL + g * (wA c0 * d_star + D0)) > τ` produces
strictly positive post-shunt differential motor margin. -/
theorem theia_sparseLatch_strictlyPositive_differentialMargin {C : ℕ}
    (g gL tau D0 d_star : ℝ) (wA wB : Fin C → ℝ) (c0 : Fin C)
    (htau0 : 0 ≤ tau) (hd : 0 ≤ d_star)
    (hwB0 : wB c0 = 0)
    (hfire : tau < (g * (wA c0 * d_star)) / (gL + g * (wA c0 * d_star + D0))) :
    let d : Fin C → ℝ := fun c => if c = c0 then d_star else 0
    0 < shrinkTau tau ((g * ∑ c : Fin C, wA c * d c) / (gL + g * ((∑ c : Fin C, wA c * |d c|) + D0))) -
        shrinkTau tau ((g * ∑ c : Fin C, wB c * d c) / (gL + g * ((∑ c : Fin C, wB c * |d c|) + D0))) := by
  intro d
  have habs : ∀ c : Fin C, |d c| = d c := by
    intro c; dsimp [d]; split_ifs <;> [exact abs_of_nonneg hd; norm_num]
  simp_rw [habs]
  have hsumA : ∑ c : Fin C, wA c * d c = wA c0 * d_star := by
    dsimp [d]
    simp [mul_ite]
  have hsumB : ∑ c : Fin C, wB c * d c = 0 := by
    dsimp [d]
    simp [mul_ite, hwB0]
  rw [hsumA, hsumB, mul_zero, zero_div, shrinkTau_zero htau0, sub_zero]
  unfold shrinkTau
  rw [if_pos hfire]
  linarith

/-- **Coach-Overshadowing Counterfactual Transfer Drop (`EDA3`):**
If coached `L4` motor drive `(S_world + S_coach)` clears winner threshold `θ_win`, yet the
cohort-removed autonomous world-geometry target `(g * S_world) / (gL + g * (D_world + D0))` lies at
or below `θ_win + τ`, removing the external coach on `L5` (`S_coach = D_coach = 0`) deterministically
drops post-shrinkage motor output to `≤ θ_win`. -/
theorem theia_coachOvershadowing_transferDrop
    (g gL tau S_world D_world S_coach D_coach D0 theta_win : ℝ)
    (_hg : 0 < g) (_hgL : 0 < gL) (_htau : 0 ≤ tau) (htheta : 0 ≤ theta_win)
    (_hSw : 0 ≤ S_world) (_hDw : S_world ≤ D_world) (_hD0 : 0 ≤ D0)
    (hcoach_ok : theta_win + tau < (g * (S_world + S_coach)) / (gL + g * (D_world + D_coach + D0)))
    (hworld_weak : (g * S_world) / (gL + g * (D_world + D0)) ≤ theta_win + tau) :
    theta_win < shrinkTau tau ((g * (S_world + S_coach)) / (gL + g * (D_world + D_coach + D0))) ∧
    shrinkTau tau ((g * S_world) / (gL + g * (D_world + D0))) ≤ theta_win := by
  refine ⟨?_, ?_⟩
  · unfold shrinkTau
    rw [if_pos (by linarith)]
    linarith
  · unfold shrinkTau
    split_ifs with h1 h2
    · linarith
    · linarith
    · exact htheta

/-! ## §14. Standard-Cell EDA: Block-Triangular Macro-Sheet `Order-1` Nilpotency & Additive Layer Equivariance -/

/-- **Scale-Free Block-Triangular Macro-Sheet `Order-1` Nilpotency (`EDA4`):**
Whenever every coordinate carries a composite `(macro_sheet, intra_cell)` topological rank `< R`
such that every nonzero linear coupling `J i j ≠ 0` (`Order-1` active edge `j → i`) strictly advances
rank (`rank j < rank i`—satisfied whenever standard cells are `Order-1`-acyclic, feedforward `P1/P2`
tracts advance sheet rank, and feedback `P4` / lateral `P3` / sleep `P7` tracts use `Order-2+` or
`s_e = 0`), the global origin Jacobian matrix satisfies `J ^ R = 0` at every sheet scale `N`. -/
theorem theia_blockTriangular_macroSheet_order1Nilpotency {N : ℕ}
    (R : ℕ) (rank : Fin N → ℕ) (J : Matrix (Fin N) (Fin N) ℝ)
    (hrank_bound : ∀ i : Fin N, rank i < R)
    (hacyc : ∀ i j : Fin N, J i j ≠ 0 → rank j < rank i) :
    J ^ R = 0 := by
  have hpow : ∀ (k : ℕ) (i j : Fin N), (J ^ k) i j ≠ 0 → rank j + k ≤ rank i := by
    intro k
    induction k with
    | zero =>
      intro i j hne
      rw [pow_zero] at hne
      by_cases hij : i = j
      · subst hij; omega
      · exfalso; apply hne; simp [hij]
    | succ k ih =>
      intro i j hne
      rw [pow_succ, Matrix.mul_apply] at hne
      obtain ⟨m, _, hmul⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hk : (J ^ k) i m ≠ 0 := left_ne_zero_of_mul hmul
      have h1 : J m j ≠ 0 := right_ne_zero_of_mul hmul
      have hle := ih i m hk
      have hlt := hacyc m j h1
      omega
  ext i j
  simp only [Matrix.zero_apply]
  by_contra hne
  have hle := hpow R i j hne
  have hlt := hrank_bound i
  omega

/-- **Additive Hypergraph-Layer Permutation Equivariance Composition (`EDA5`):**
Superposing two `π`-equivariant pure-integer hypergraph layers (`G1.incoming ++ G2.incoming`, e.g.
stamped bilateral standard cells plus a mirror-equivariant `P1..P7` sheet projection) preserves
exact `ol1Step` permutation equivariance without global Weisfeiler-Lehman re-verification. -/
theorem theia_additiveLayer_equivariance_composition {N : ℕ}
    (g gL tau : ℝ) (G1 G2 : OneLawHypergraph N) (π : Equiv.Perm (Fin N))
    (h1 : ∀ (z : Fin N → ℝ) (i : Fin N),
      G1.signedSum (z ∘ π) i = G1.signedSum z (π i) ∧
      G1.denomSum (z ∘ π) i = G1.denomSum z (π i))
    (h2 : ∀ (z : Fin N → ℝ) (i : Fin N),
      G2.signedSum (z ∘ π) i = G2.signedSum z (π i) ∧
      G2.denomSum (z ∘ π) i = G2.denomSum z (π i))
    (u z : Fin N → ℝ) (i : Fin N) :
    let G12 : OneLawHypergraph N := ⟨fun v => G1.incoming v ++ G2.incoming v⟩
    ol1Step g gL tau G12 (u ∘ π) (z ∘ π) i = ol1Step g gL tau G12 u z (π i) := by
  intro G12
  have hS : ∀ (w : Fin N → ℝ) (v : Fin N),
      G12.signedSum w v = G1.signedSum w v + G2.signedSum w v := by
    intro w v
    unfold OneLawHypergraph.signedSum
    simp [G12, List.map_append, List.sum_append]
  have hD : ∀ (w : Fin N → ℝ) (v : Fin N),
      G12.denomSum w v = G1.denomSum w v + G2.denomSum w v := by
    intro w v
    unfold OneLawHypergraph.denomSum
    simp [G12, List.map_append, List.sum_append]
  unfold ol1Step ol1Target
  rw [hS (z ∘ π) i, hS z (π i), hD (z ∘ π) i, hD z (π i),
      (h1 z i).1, (h2 z i).1, (h1 z i).2, (h2 z i).2]
  rfl

end Arche.Calculus.CausalEmergenceAndReadout
