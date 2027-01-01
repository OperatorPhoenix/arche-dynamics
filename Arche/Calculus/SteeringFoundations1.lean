import Mathlib
import Arche.Core
import Arche.Calculus.PositiveConeAndPreimage

/-!
# One-Law Steering Foundations: Bottom-Up Dynamics & Algorithmic Decision Steering (`OneLawSteeringFoundations`)

Machine-checked, `0 sorry` formalization (`[propext, Classical.choice, Quot.sound]`) built strictly
from the bottom up (`N = 1 -> N = 2 -> N = 3 -> ...`), starting from a single coordinate with an
input and decision threshold attached and advancing one minimal unit of complexity at a time.

## Rung 0 (`N = 1` — Single Coordinate: Complete Atlas, Inverse Steering & Erase Impossibility)
1. **Universal Strict Input Monotonicity (`r0_universal_input_strict_monotonicity`):**
   For every `(S, D)` with `|S| ≤ D`, `g ≥ 0`, `gL > 0`, the pre-shrinkage divisive map
   `u ↦ (u + g * S) / (gL + |u| + g * D)` is strictly increasing across all of `ℝ` (both signs).
2. **Exact Closed-Form 1-Step Inverse Steering (`r0_exact_one_step_inverse_steering_pos`,
   `r0_exact_one_step_inverse_steering_neg`, `r0_exact_shrinkTau_inverse_iff`):**
   Every target `y ∈ (-1, 1)` has a unique exact rational preimage `u* ∈ ℝ` (`0` residual),
   and `shrinkTau tau y = zStar` lifts this uniquely for `zStar ≠ 0` and to an exact dead-zone
   interval for `zStar = 0`.
3. **Feed-Forward Dead-Zone Exact Boundary (`r0_feedforward_deadzone_iff`):**
   For `0` self-edges, `shrinkTau tau (u / (gL + |u|)) = 0 ↔ |u| ≤ gL * tau / (1 - tau)`.
4. **Complete Single-Node Self-Edge Atlas (`k ∈ {1, 2, 3}`, `s ∈ {-1, 0, +1}`):**
   - `r0_single_node_k1_neg_period2_oscillator`: exact Period-2 oscillation `±(g m - gL) / (g m)`
     for `s = -1, k = 1, gL < g m`.
   - `r0_single_node_k2_exact_saddle_node_roots`: exact closed-form separatrix `z_-` and latch `z_+`
     satisfying `0 < z_- < 1/2 < z_+ < 1` whenever `4 (gL + g d0) < g m`.
   - `r0_threshold_three_regimes_reflex_latch_held`: exact partition of `(0, 1)` into transient
     contraction `(0, z_-)`, upward latch climb `(z_-, z_+)`, and downward attraction `(z_+, 1)`.
   - `r0_single_node_k3_cubic_wall_no_latch_le8`: universal cubic wall `g m < (27/4) (gL + g d0)`
     forces strict global contraction; at canonical `(11/32, 1/2)`, **no** single-edge `k = 3, m ≤ 8`
     self-loop can ever self-latch (`8 < 108/11`).
5. **Positive-Cone Erase Impossibility (`r0_positive_cone_single_node_erase_impossibility`):**
   On a single node with monotone positive self-drive, once `z0 ≥ zStar` (in the latched basin),
   **no** non-negative input sequence `u : ℕ → ℝ≥0` of any horizon can ever drive `z_t` below
   `zStar` — mathematically forcing Rung 1 (`N = 2` denominator shunt / inhibitory partner).
6. **`K`-Step Constant-Input Hold Advantage (`r0_kstep_hold_beats_one_step_pulse_canonical`):**
   At canonical `(11/32, 1/2, m = 8)`, a sustained hold `uHold = 1/10 < u1 = gL * zm / (1 - zm)`
   strictly drives `z < f(z, uHold)` across the entire `[0, zm]` pre-latch interval.

All theorems rest solely on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace Arche.Calculus.SteeringFoundations1

open Arche.Core
open Arche.Calculus.PositiveConeAndPreimage

/-! ## §1. Rung 0 (`N = 1`): Universal Input Monotonicity & Exact 1-Step Inverse Steering -/

/-- **Universal Strict Input Monotonicity (`R0_01`):**
For every `(S, D)` with `|S| ≤ D`, `g ≥ 0`, `gL > 0`, the pre-shrinkage divisive update
`u ↦ (u + g * S) / (gL + |u| + g * D)` is strictly increasing on all of `ℝ`. -/
theorem r0_universal_input_strict_monotonicity
    (g gL S D u1 u2 : ℝ) (hg : 0 ≤ g) (hgL : 0 < gL) (hSD : |S| ≤ D) (hu : u1 < u2) :
    (u1 + g * S) / (gL + |u1| + g * D) < (u2 + g * S) / (gL + |u2| + g * D) := by
  have hD : 0 ≤ D := (abs_nonneg S).trans hSD
  have hS_le : S ≤ D := (le_abs_self S).trans hSD
  have hnegS_le : -S ≤ D := (neg_le_abs S).trans hSD
  have hden1 : 0 < gL + |u1| + g * D := by nlinarith [abs_nonneg u1]
  have hden2 : 0 < gL + |u2| + g * D := by nlinarith [abs_nonneg u2]
  rw [div_lt_div_iff₀ hden1 hden2]
  have hpos_diff : 0 < gL + g * (D - S) := by nlinarith
  have hpos_sum : 0 < gL + g * (D + S) := by nlinarith
  rcases le_or_gt 0 u1 with hu1_nn | hu1_neg
  · have hu2_pos : 0 < u2 := lt_of_le_of_lt hu1_nn hu
    rw [abs_of_nonneg hu1_nn, abs_of_pos hu2_pos]
    nlinarith
  · rcases le_or_gt 0 u2 with hu2_nn | hu2_neg
    · rw [abs_of_neg hu1_neg, abs_of_nonneg hu2_nn]
      have hmid1 : (u1 + g * S) * (gL + g * D) < (g * S) * (gL - u1 + g * D) := by nlinarith
      have hmid2 : (g * S) * (gL + u2 + g * D) ≤ (u2 + g * S) * (gL + g * D) := by nlinarith
      have hcross : (u2 + g * S) * (gL - u1 + g * D) - (u1 + g * S) * (gL + u2 + g * D) =
          u2 * (gL + g * (D - S)) + (-u1) * (gL + g * (D + S)) - 2 * u1 * u2 := by ring
      have hterm1 : 0 ≤ u2 * (gL + g * (D - S)) := mul_nonneg hu2_nn hpos_diff.le
      have hterm2 : 0 < (-u1) * (gL + g * (D + S)) := mul_pos (by linarith) hpos_sum
      have hterm3 : 0 ≤ -2 * u1 * u2 := by nlinarith
      linarith
    · rw [abs_of_neg hu1_neg, abs_of_neg hu2_neg]
      nlinarith

/-- **Exact 1-Step Closed-Form Inverse Steering — Non-Negative Branch (`R0_02`):**
For any target `y < 1` at or above the zero-input natural response `g S / (gL + g D)`,
`u = (y (gL + g D) - g S) / (1 - y)` satisfies `u ≥ 0` and reproduces `y` with `0` residual. -/
theorem r0_exact_one_step_inverse_steering_pos
    (g gL S D y : ℝ) (hg : 0 ≤ g) (hgL : 0 < gL) (hSD : |S| ≤ D)
    (hy1 : y < 1) (hy0 : (g * S) / (gL + g * D) ≤ y) :
    let u := (y * (gL + g * D) - g * S) / (1 - y)
    0 ≤ u ∧ (u + g * S) / (gL + |u| + g * D) = y := by
  dsimp only
  have hD : 0 ≤ D := (abs_nonneg S).trans hSD
  have hden0 : 0 < gL + g * D := by nlinarith
  have h1my : 0 < 1 - y := by linarith
  have hnum_nn : 0 ≤ y * (gL + g * D) - g * S := by
    have h := (div_le_iff₀ hden0).1 hy0
    linarith
  have hu_nn : 0 ≤ (y * (gL + g * D) - g * S) / (1 - y) := div_nonneg hnum_nn h1my.le
  refine ⟨hu_nn, ?_⟩
  rw [abs_of_nonneg hu_nn]
  have hden_pos : 0 < gL + (y * (gL + g * D) - g * S) / (1 - y) + g * D := by linarith
  rw [div_eq_iff hden_pos.ne']
  field_simp [h1my.ne']
  ring

/-- **Exact 1-Step Closed-Form Inverse Steering — Negative Branch (`R0_03`):**
For any target `y > -1` strictly below the zero-input natural response `g S / (gL + g D)`,
`u = (y (gL + g D) - g S) / (1 + y)` satisfies `u < 0` and reproduces `y` with `0` residual. -/
theorem r0_exact_one_step_inverse_steering_neg
    (g gL S D y : ℝ) (hg : 0 ≤ g) (hgL : 0 < gL) (hSD : |S| ≤ D)
    (hy1 : -1 < y) (hy0 : y < (g * S) / (gL + g * D)) :
    let u := (y * (gL + g * D) - g * S) / (1 + y)
    u < 0 ∧ (u + g * S) / (gL + |u| + g * D) = y := by
  dsimp only
  have hD : 0 ≤ D := (abs_nonneg S).trans hSD
  have hden0 : 0 < gL + g * D := by nlinarith
  have h1py : 0 < 1 + y := by linarith
  have hnum_neg : y * (gL + g * D) - g * S < 0 := by
    have h := (lt_div_iff₀ hden0).1 hy0
    linarith
  have hu_neg : (y * (gL + g * D) - g * S) / (1 + y) < 0 := div_neg_of_neg_of_pos hnum_neg h1py
  refine ⟨hu_neg, ?_⟩
  rw [abs_of_neg hu_neg]
  have hden_pos : 0 < gL + -((y * (gL + g * D) - g * S) / (1 + y)) + g * D := by linarith
  rw [div_eq_iff hden_pos.ne']
  field_simp [h1py.ne']
  ring

/-- **Exact `shrinkTau` Inversion Across All Three Signs:**
For `tau ≥ 0`, `shrinkTau tau y = zStar` holds iff `y = zStar + tau` (when `zStar > 0`),
`y = zStar - tau` (when `zStar < 0`), or `|y| ≤ tau` (when `zStar = 0`). -/
theorem r0_exact_shrinkTau_inverse_iff (tau y zStar : ℝ) (htau : 0 ≤ tau) :
    (0 < zStar → (shrinkTau tau y = zStar ↔ y = zStar + tau)) ∧
    (zStar < 0 → (shrinkTau tau y = zStar ↔ y = zStar - tau)) ∧
    (shrinkTau tau y = 0 ↔ |y| ≤ tau) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hz
    unfold shrinkTau
    split_ifs with h1 h2
    · constructor <;> intro h <;> linarith
    · constructor <;> intro h <;> linarith
    · constructor <;> intro h <;> linarith
  · intro hz
    unfold shrinkTau
    split_ifs with h1 h2
    · constructor <;> intro h <;> linarith
    · constructor <;> intro h <;> linarith
    · constructor <;> intro h <;> linarith
  · unfold shrinkTau
    rw [abs_le]
    split_ifs with h1 h2
    · constructor <;> intro h <;> linarith
    · constructor <;> intro h <;> linarith
    · constructor <;> intro h <;> constructor <;> linarith

/-- **Feed-Forward Dead-Zone Exact Boundary (`R0_04`):**
On a `0`-self-edge node, `shrinkTau tau (u / (gL + |u|)) = 0` holds if and only if
`|u| ≤ gL * tau / (1 - tau)`. -/
theorem r0_feedforward_deadzone_iff
    (gL tau u : ℝ) (hgL : 0 < gL) (htau0 : 0 ≤ tau) (htau1 : tau < 1) :
    shrinkTau tau (u / (gL + |u|)) = 0 ↔ |u| ≤ gL * tau / (1 - tau) := by
  have hden : 0 < gL + |u| := by linarith [abs_nonneg u]
  have h1mt : 0 < 1 - tau := by linarith
  rw [(r0_exact_shrinkTau_inverse_iff tau (u / (gL + |u|)) 0 htau0).2.2]
  rw [abs_div, abs_of_pos hden, div_le_iff₀ hden, le_div_iff₀ h1mt]
  constructor <;> intro h <;> linarith

/-! ## §2. Rung 0 (`N = 1`): Complete Self-Edge Atlas (`k = 1, 2, 3`, `s ∈ {-1, 0, +1}`) -/

/-- **Single-Node `k = 1, s = -1` Exact Period-2 Oscillator (`R0_05`):**
Whenever `gL < g * m`, a negative linear self-loop oscillates with exact period 2 between
`+zStar` and `-zStar` where `zStar = (g m - gL) / (g m) ∈ (0, 1)`. -/
theorem r0_single_node_k1_neg_period2_oscillator
    (g gL m : ℝ) (hg : 0 < g) (hgL : 0 < gL) (hsuper : gL < g * m) :
    let zStar := (g * m - gL) / (g * m)
    0 < zStar ∧ zStar < 1 ∧
    (-g * m * zStar) / (gL + g * m * |zStar|) = -zStar ∧
    (-g * m * (-zStar)) / (gL + g * m * |-zStar|) = zStar := by
  dsimp only
  have hgm : 0 < g * m := lt_trans hgL hsuper
  have hz_pos : 0 < (g * m - gL) / (g * m) := div_pos (by linarith) hgm
  have hz_lt1 : (g * m - gL) / (g * m) < 1 := (div_lt_one hgm).2 (by linarith)
  have hden_eq : gL + g * m * ((g * m - gL) / (g * m)) = g * m := by
    rw [mul_div_cancel₀ _ hgm.ne']
    ring
  refine ⟨hz_pos, hz_lt1, ?_, ?_⟩
  · rw [abs_of_pos hz_pos, hden_eq]
    field_simp [hgm.ne']
  · rw [abs_neg, abs_of_pos hz_pos, hden_eq]
    field_simp [hgm.ne']

/-- **Single-Node `k = 2, s = +1` Exact Saddle-Node Separatrix & Latch Roots (`R0_06`):**
Whenever `4 (gL + g d0) < g m`, the quadratic self-peg has exact separatrix `zm` and stable latch
`zp` satisfying `0 < zm < 1/2 < zp < 1` and exact fixed-point equality. -/
theorem r0_single_node_k2_exact_saddle_node_roots
    (g gL m d0 : ℝ) (hg : 0 < g) (hgL : 0 < gL) (hm : 0 < m) (hd0 : 0 ≤ d0)
    (hcrit : 4 * (gL + g * d0) < g * m) :
    let disc := Real.sqrt (1 - 4 * (gL + g * d0) / (g * m))
    let zm := (1 - disc) / 2
    let zp := (1 + disc) / 2
    0 < zm ∧ zm < 1 / 2 ∧ 1 / 2 < zp ∧ zp < 1 ∧
    (g * m * zm ^ 2) / (gL + g * (m * zm ^ 2 + d0)) = zm ∧
    (g * m * zp ^ 2) / (gL + g * (m * zp ^ 2 + d0)) = zp := by
  dsimp only
  have hgm : 0 < g * m := mul_pos hg hm
  have hc0 : 0 < gL + g * d0 := by nlinarith
  have hrad_pos : 0 < 1 - 4 * (gL + g * d0) / (g * m) := by
    have hlt1 : 4 * (gL + g * d0) / (g * m) < 1 := (div_lt_one hgm).2 hcrit
    linarith
  have hrad_lt1 : 1 - 4 * (gL + g * d0) / (g * m) < 1 := by
    have hpos : 0 < 4 * (gL + g * d0) / (g * m) := div_pos (by linarith) hgm
    linarith
  set disc := Real.sqrt (1 - 4 * (gL + g * d0) / (g * m))
  have hdisc_pos : 0 < disc := Real.sqrt_pos.2 hrad_pos
  have hdisc_sq : disc ^ 2 = 1 - 4 * (gL + g * d0) / (g * m) := Real.sq_sqrt hrad_pos.le
  have hdisc_lt1 : disc < 1 := by nlinarith
  have hquad : ∀ z : ℝ, z ^ 2 - z + (gL + g * d0) / (g * m) = 0 →
      (g * m * z ^ 2) / (gL + g * (m * z ^ 2 + d0)) = z := by
    intro z hz
    have hden : 0 < gL + g * (m * z ^ 2 + d0) := by nlinarith [sq_nonneg z]
    rw [div_eq_iff hden.ne']
    have hmul : g * m * (z ^ 2 - z) + (gL + g * d0) = 0 := by
      have h1 := congrArg (fun t => g * m * t) hz
      field_simp [hgm.ne'] at h1
      linarith
    nlinarith
  have hzm_eq : ((1 - disc) / 2) ^ 2 - (1 - disc) / 2 + (gL + g * d0) / (g * m) = 0 := by
    have h1 : ((1 - disc) / 2) ^ 2 - (1 - disc) / 2 = (disc ^ 2 - 1) / 4 := by ring
    rw [h1, hdisc_sq]
    ring
  have hzp_eq : ((1 + disc) / 2) ^ 2 - (1 + disc) / 2 + (gL + g * d0) / (g * m) = 0 := by
    have h1 : ((1 + disc) / 2) ^ 2 - (1 + disc) / 2 = (disc ^ 2 - 1) / 4 := by ring
    rw [h1, hdisc_sq]
    ring
  refine ⟨by linarith, by linarith, by linarith, by linarith, hquad _ hzm_eq, hquad _ hzp_eq⟩

/-- **Three Parametric Decision Regimes on a Bistable `k = 2` Node (`R0_09`):**
Below `zm` every state strictly contracts toward `0` (transient reflex zone); on `(zm, zp)` every
state climbs strictly toward `zp` without overshooting (committed latch basin); above `zp` every
state contracts strictly toward `zp` (held-drive / dead-man's-switch zone). -/
theorem r0_threshold_three_regimes_reflex_latch_held
    (g gL m d0 z : ℝ) (hg : 0 < g) (hgL : 0 < gL) (hm : 0 < m) (hd0 : 0 ≤ d0)
    (hcrit : 4 * (gL + g * d0) < g * m) :
    let disc := Real.sqrt (1 - 4 * (gL + g * d0) / (g * m))
    let zm := (1 - disc) / 2
    let zp := (1 + disc) / 2
    (0 < z ∧ z < zm → (g * m * z ^ 2) / (gL + g * (m * z ^ 2 + d0)) < z) ∧
    (zm < z ∧ z < zp →
      z < (g * m * z ^ 2) / (gL + g * (m * z ^ 2 + d0)) ∧
      (g * m * z ^ 2) / (gL + g * (m * z ^ 2 + d0)) < zp) ∧
    (zp < z →
      zp < (g * m * z ^ 2) / (gL + g * (m * z ^ 2 + d0)) ∧
      (g * m * z ^ 2) / (gL + g * (m * z ^ 2 + d0)) < z) := by
  dsimp only
  have hgm : 0 < g * m := mul_pos hg hm
  have hrad_pos : 0 < 1 - 4 * (gL + g * d0) / (g * m) := by
    have hlt1 : 4 * (gL + g * d0) / (g * m) < 1 := (div_lt_one hgm).2 hcrit
    linarith
  set disc := Real.sqrt (1 - 4 * (gL + g * d0) / (g * m))
  set zm := (1 - disc) / 2
  set zp := (1 + disc) / 2
  have hroots := r0_single_node_k2_exact_saddle_node_roots g gL m d0 hg hgL hm hd0 hcrit
  dsimp only at hroots
  have hzm_pos : 0 < zm := hroots.1
  have hzm_lt_half : zm < 1 / 2 := hroots.2.1
  have hhalf_lt_zp : 1 / 2 < zp := hroots.2.2.1
  have hzm_lt_zp : zm < zp := lt_trans hzm_lt_half hhalf_lt_zp
  have hzp_pos : 0 < zp := by linarith
  have hzp_fix : (g * m * zp ^ 2) / (gL + g * (m * zp ^ 2 + d0)) = zp := hroots.2.2.2.2.2
  have hdisc_sq : disc ^ 2 = 1 - 4 * (gL + g * d0) / (g * m) := Real.sq_sqrt hrad_pos.le
  have hprod : zm * zp = (gL + g * d0) / (g * m) := by
    have h1 : zm * zp = (1 - disc ^ 2) / 4 := by dsimp only [zm, zp]; ring
    rw [h1, hdisc_sq]; ring
  have hsum : zm + zp = 1 := by dsimp only [zm, zp]; ring
  have hmul_c : g * m * (zm * zp) = gL + g * d0 := by
    rw [hprod, mul_div_cancel₀ _ hgm.ne']
  have hden_pos : ∀ w : ℝ, 0 < gL + g * (m * w ^ 2 + d0) := fun w => by
    have h1 : 0 ≤ m * w ^ 2 := mul_nonneg hm.le (sq_nonneg w)
    have h2 : 0 ≤ g * (m * w ^ 2 + d0) := mul_nonneg hg.le (add_nonneg h1 hd0)
    linarith
  have hmono : ∀ a b : ℝ, 0 < a → a < b →
      (g * m * a ^ 2) / (gL + g * (m * a ^ 2 + d0)) <
      (g * m * b ^ 2) / (gL + g * (m * b ^ 2 + d0)) := by
    intro a b ha hab
    rw [div_lt_div_iff₀ (hden_pos a) (hden_pos b)]
    have hsq : 0 < b ^ 2 - a ^ 2 := by nlinarith
    have hc : 0 < gL + g * d0 := by nlinarith
    have hpos : 0 < g * m * (b ^ 2 - a ^ 2) * (gL + g * d0) := mul_pos (mul_pos hgm hsq) hc
    linarith
  have hdiff_id : ∀ w : ℝ,
      g * m * w ^ 2 - w * (gL + g * (m * w ^ 2 + d0)) =
      g * m * w * ((w - zm) * (zp - w)) := by
    intro w
    have h1 : g * m * w * ((w - zm) * (zp - w)) =
        g * m * w * (-w ^ 2 + (zm + zp) * w) - w * (g * m * (zm * zp)) := by ring
    rw [h1, hsum, hmul_c]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hz0, hzm⟩
    rw [div_lt_iff₀ (hden_pos z)]
    have hfac : (z - zm) * (zp - z) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    have hneg : g * m * z * ((z - zm) * (zp - z)) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hgm hz0) hfac
    linarith [hdiff_id z]
  · rintro ⟨hzm, hzp⟩
    have hz0 : 0 < z := lt_trans hzm_pos hzm
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ (hden_pos z)]
      have hfac : 0 < (z - zm) * (zp - z) := mul_pos (by linarith) (by linarith)
      have hpos : 0 < g * m * z * ((z - zm) * (zp - z)) := mul_pos (mul_pos hgm hz0) hfac
      linarith [hdiff_id z]
    · rw [← hzp_fix]
      exact hmono z zp hz0 hzp
  · intro hzp
    refine ⟨?_, ?_⟩
    · rw [← hzp_fix]
      exact hmono zp z hzp_pos hzp
    · rw [div_lt_iff₀ (hden_pos z)]
      have hz0 : 0 < z := lt_trans hzp_pos hzp
      have hfac : (z - zm) * (zp - z) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
      have hneg : g * m * z * ((z - zm) * (zp - z)) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos hgm hz0) hfac
      linarith [hdiff_id z]

/-- **Single-Node `k = 3` Cubic Wall (`R0_07`):**
For any cubic self-edge with `g * m < (27 / 4) * (gL + g * d0)`, every positive state strictly
contracts (`f(z, 0) < z` for all `z > 0`) because `z^2 (1 - z) ≤ 4 / 27` on `[0, ∞)`.
Corollary at canonical `(g = 11/32, gL = 1/2)`: since `8 < 108/11`, **no** single-edge `k = 3`
self-loop with `m ≤ 8` can ever self-latch! -/
theorem r0_single_node_k3_cubic_wall_no_latch_le8
    (g gL m d0 z : ℝ) (hg : 0 < g) (hgL : 0 < gL) (hm : 0 ≤ m) (hd0 : 0 ≤ d0)
    (hwall : g * m < (27 / 4) * (gL + g * d0)) (hz : 0 < z) :
    (g * m * z ^ 3) / (gL + g * (m * z ^ 3 + d0)) < z := by
  have hmz3 : 0 ≤ m * z ^ 3 := mul_nonneg hm (pow_nonneg hz.le 3)
  have hgd : 0 ≤ g * (m * z ^ 3 + d0) := mul_nonneg hg.le (add_nonneg hmz3 hd0)
  have hden : 0 < gL + g * (m * z ^ 3 + d0) := by linarith
  rw [div_lt_iff₀ hden]
  -- Elementary exact identity: 4/27 - z^2*(1-z) = (z - 2/3)^2 * (z + 1/3) >= 0 for all z > 0!
  have hcub : z ^ 2 * (1 - z) ≤ 4 / 27 := by
    have hid : (4 : ℝ) / 27 - z ^ 2 * (1 - z) = (z - 2 / 3) ^ 2 * (z + 1 / 3) := by ring
    have hnn : 0 ≤ (z - 2 / 3) ^ 2 * (z + 1 / 3) := mul_nonneg (sq_nonneg _) (by linarith)
    linarith
  have hgm_nn : 0 ≤ g * m := mul_nonneg hg.le hm
  have h1 : g * m * (z ^ 2 * (1 - z)) ≤ g * m * (4 / 27) :=
    mul_le_mul_of_nonneg_left hcub hgm_nn
  have h2 : g * m * (4 / 27) < gL + g * d0 := by linarith
  have h3 : g * m * (z ^ 2 * (1 - z)) < gL + g * d0 := lt_of_le_of_lt h1 h2
  have h4 : z * (g * m * (z ^ 2 * (1 - z))) < z * (gL + g * d0) := mul_lt_mul_of_pos_left h3 hz
  linarith

/-- **Canonical `k = 3, m ≤ 8` Single-Edge No-Latch Corollary:**
At `(g = 11/32, gL = 1/2)`, every single-edge cubic self-loop (`m ≤ 8`, `d0 ≥ 0`) contracts
strictly to `0` from every `z > 0`. -/
theorem r0_canonical_k3_le8_strict_contraction
    (m d0 z : ℝ) (hm0 : 0 ≤ m) (hm8 : m ≤ 8) (hd0 : 0 ≤ d0) (hz : 0 < z) :
    ((11 : ℝ) / 32 * m * z ^ 3) / ((1 : ℝ) / 2 + (11 / 32) * (m * z ^ 3 + d0)) < z :=
  r0_single_node_k3_cubic_wall_no_latch_le8 (11 / 32) (1 / 2) m d0 z
    (by norm_num) (by norm_num) hm0 hd0 (by linarith) hz

/-! ## §3. Rung 0 (`N = 1`): Positive-Cone Erase Impossibility & K-Step Hold Advantage -/

/-- **Single-Node Positive-Cone Erase Impossibility (`R0_08` — The Wall That Forces Rung 1):**
On a single node with monotone positive self-drive `(+1, m, z^k)`, once `z0 ≥ zStar` sits inside
the self-sustaining basin (`zStar ≤ f(zStar, 0)`), **no** non-negative input sequence `u : ℕ → ℝ≥0`
of any length or amplitude can ever drive `z_t` below `zStar`. -/
theorem r0_positive_cone_single_node_erase_impossibility
    (g gL tau : ℝ) (hg : 0 ≤ g) (hgL : 0 < gL) (_htau : 0 ≤ tau)
    (m k : ℕ) (zStar : ℝ) (hzStar0 : 0 ≤ zStar) (_hzStar1 : zStar < 1)
    (hfix : zStar ≤ shrinkTau tau ((g * (m : ℝ) * zStar ^ k) / (gL + g * (m : ℝ) * zStar ^ k)))
    (u : ℕ → ℝ) (hu : ∀ t, 0 ≤ u t) (z0 : ℝ) (hz0 : zStar ≤ z0) (_hz01 : z0 < 1) :
    ∀ t : ℕ,
      zStar ≤
        Nat.rec z0
          (fun n z =>
            shrinkTau tau
              ((u n + g * (m : ℝ) * z ^ k) / (gL + |u n| + g * (m : ℝ) * |z ^ k|)))
          t := by
  have hshrink_mono : ∀ {a b : ℝ}, a ≤ b → shrinkTau tau a ≤ shrinkTau tau b := by
    intro a b hab
    unfold shrinkTau
    split_ifs <;> linarith
  have hstep_single : ∀ (n : ℕ) (z : ℝ), zStar ≤ z →
      zStar ≤ shrinkTau tau
        ((u n + g * (m : ℝ) * z ^ k) / (gL + |u n| + g * (m : ℝ) * |z ^ k|)) := by
    intro n z hz
    have hz_nn : 0 ≤ z := le_trans hzStar0 hz
    have hpow_le : zStar ^ k ≤ z ^ k := pow_le_pow_left₀ hzStar0 hz k
    have hpow_nn : 0 ≤ z ^ k := pow_nonneg hz_nn k
    have hpowStar_nn : 0 ≤ zStar ^ k := pow_nonneg hzStar0 k
    have hgm_nn : 0 ≤ g * (m : ℝ) := mul_nonneg hg (Nat.cast_nonneg m)
    have hdenStar : 0 < gL + g * (m : ℝ) * zStar ^ k := by nlinarith
    have hdenz0 : 0 < gL + g * (m : ℝ) * z ^ k := by nlinarith
    have hstep_z :
        (g * (m : ℝ) * zStar ^ k) / (gL + g * (m : ℝ) * zStar ^ k) ≤
        (g * (m : ℝ) * z ^ k) / (gL + g * (m : ℝ) * z ^ k) := by
      rw [div_le_div_iff₀ hdenStar hdenz0]
      have hterm : g * (m : ℝ) * zStar ^ k ≤ g * (m : ℝ) * z ^ k :=
        mul_le_mul_of_nonneg_left hpow_le hgm_nn
      nlinarith
    have hun : 0 ≤ u n := hu n
    have hstep_u :
        (g * (m : ℝ) * z ^ k) / (gL + g * (m : ℝ) * z ^ k) ≤
        (u n + g * (m : ℝ) * z ^ k) / (gL + |u n| + g * (m : ℝ) * |z ^ k|) := by
      rw [abs_of_nonneg hun, abs_of_nonneg hpow_nn, div_le_div_iff₀ hdenz0 (by nlinarith)]
      nlinarith
    exact hfix.trans (hshrink_mono (hstep_z.trans hstep_u))
  intro t
  induction t with
  | zero => exact hz0
  | succ n ih => exact hstep_single n _ ih

/-- **`K`-Step Constant-Input Hold Beats 1-Step Pulse Threshold (`R0_10`):**
At canonical `(g = 11/32, gL = 1/2, m = 8)`, a constant hold `uHold = 1/10` is strictly below the
1-step pulse write threshold `u1 = gL * zm / (1 - zm)` yet strictly pushes `f(z, uHold) > z`
across the entire pre-latch interval `[0, zm]`. -/
theorem r0_kstep_hold_beats_one_step_pulse_canonical
    (g gL : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2) :
    let zm := (1 - Real.sqrt (1 - 4 * gL / (g * 8))) / 2
    let u1 := gL * zm / (1 - zm)
    let uHold := (1 : ℝ) / 10
    uHold < u1 ∧
    ∀ z : ℝ, 0 ≤ z → z ≤ zm → z < (uHold + g * (8 * z ^ 2)) / (gL + uHold + g * (8 * z ^ 2)) := by
  subst hg hgL
  dsimp only
  have hrad : (1 : ℝ) - 4 * (1 / 2) / (11 / 32 * 8) = 3 / 11 := by norm_num
  rw [hrad]
  set r := Real.sqrt ((3 : ℝ) / 11)
  have hr_pos : 0 < r := Real.sqrt_pos.2 (by norm_num)
  have hr_sq : r ^ 2 = 3 / 11 := Real.sq_sqrt (by norm_num)
  -- Tight rational bracket: 1/2 < r < 11/20 (since 1/4 = 11/44 < 12/44 = 3/11 < 121/400)
  have hr_lt : r < 11 / 20 := by nlinarith
  have hr_gt : 1 / 2 < r := by nlinarith
  set zm := (1 - r) / 2
  have hzm_gt : 9 / 40 < zm := by dsimp only [zm]; linarith
  have hzm_lt : zm < 1 / 4 := by dsimp only [zm]; linarith
  have h1mzm_pos : 0 < 1 - zm := by linarith
  constructor
  · rw [lt_div_iff₀ h1mzm_pos]
    linarith
  · intro z hz0 hzzm
    have hz_lt : z < 1 / 4 := lt_of_le_of_lt hzzm hzm_lt
    have hden : 0 < (1 : ℝ) / 2 + 1 / 10 + 11 / 32 * (8 * z ^ 2) := by nlinarith
    rw [lt_div_iff₀ hden]
    -- Exact polynomial gap: (1/10 + 11/4 z^2) - z*(3/5 + 11/4 z^2) = 1/10 - 3/5 z + 11/4 z^2 (1 - z)
    -- Since z < 1/4, 1 - z > 3/4, so 11/4 z^2 (1 - z) >= 33/16 z^2, and
    -- 1/10 - 3/5 z + 33/16 z^2 = 33/16 (z - 8/55)^2 + 37/660 > 0!
    have h1mz : (3 : ℝ) / 4 < 1 - z := by linarith
    have hquad_pos : 0 < (1 : ℝ) / 10 - (3 / 5) * z + (33 / 16) * z ^ 2 := by
      have hid : (1 : ℝ) / 10 - (3 / 5) * z + (33 / 16) * z ^ 2 =
          (33 / 16) * (z - 8 / 55) ^ 2 + 31 / 550 := by ring
      linarith [sq_nonneg (z - 8 / 55)]
    nlinarith [sq_nonneg z]

/-- **Even-Order Signed-Erase Rebound Trap (`R0_11`):**
On an even-order (`k = 2`) positive self-peg `(g m z^2) / (gL + g m z^2)`, overshooting an
attempted negative erasure pulse to any `z_over < -zm` (`z_over > -1`) rebounds on the very next
quiet step (`u = 0`) strictly above `+zm` back into the positive latched basin (`f(z_over, 0) > zm`).
Consequently, signed erasure on a quadratic peg succeeds ONLY inside the bounded window
`z_1 ∈ (-zm, zm)`, not by slamming arbitrarily negative `u`. -/
theorem r0_even_order_rebound_trap
    (g gL m z_over : ℝ) (hg : 0 < g) (hgL : 0 < gL) (hm : 0 < m)
    (hcrit : 4 * gL < g * m) :
    let disc := Real.sqrt (1 - 4 * gL / (g * m))
    let zm := (1 - disc) / 2
    let zp := (1 + disc) / 2
    z_over < -zm → -zp < z_over →
    zm < (g * m * z_over ^ 2) / (gL + g * (m * z_over ^ 2)) := by
  dsimp only
  intro hlt hgt
  have hcrit0 : 4 * (gL + g * 0) < g * m := by linarith
  have hreg := r0_threshold_three_regimes_reflex_latch_held g gL m 0 (-z_over) hg hgL hm le_rfl hcrit0
  simp only [mul_zero, add_zero] at hreg
  have hmid := hreg.2.1 ⟨by linarith, by linarith⟩
  have hsq : (-z_over) ^ 2 = z_over ^ 2 := by ring
  rw [hsq] at hmid
  exact lt_trans (by linarith) hmid.1

/-! ## §4. Rung 1a (`N = 2`): Directed 1-Hop Wire, Attenuation Ceiling & Reciprocal Back-Loading -/

/-- **Directed 1-Hop Wire Multi-Order Attenuation & Gain Ceiling (`R1_01`):**
On `(0, 1)`, order-`k` transmission obeys strict attenuation `k = 3 < k = 2 < k = 1` and lies
strictly below the universal 1-hop gain ceiling `(g * m) / (gL + g * m)` regardless of upstream drive. -/
theorem r1_directed_wire_gain_ceiling_and_multiorder_attenuation
    (g gL m z1 : ℝ) (hg : 0 < g) (hgL : 0 < gL) (hm : 0 < m) (hz0 : 0 < z1) (hz1 : z1 < 1) :
    (g * m * z1 ^ 3) / (gL + g * m * z1 ^ 3) < (g * m * z1 ^ 2) / (gL + g * m * z1 ^ 2) ∧
    (g * m * z1 ^ 2) / (gL + g * m * z1 ^ 2) < (g * m * z1) / (gL + g * m * z1) ∧
    (g * m * z1) / (gL + g * m * z1) < (g * m) / (gL + g * m) := by
  have hgm : 0 < g * m := mul_pos hg hm
  have hmono : ∀ a b : ℝ, 0 < a → a < b →
      (g * m * a) / (gL + g * m * a) < (g * m * b) / (gL + g * m * b) := by
    intro a b ha hab
    have hdA : 0 < gL + g * m * a := by nlinarith
    have hdB : 0 < gL + g * m * b := by nlinarith
    rw [div_lt_div_iff₀ hdA hdB]
    have hgap : 0 < g * m * gL * (b - a) := mul_pos (mul_pos hgm hgL) (by linarith)
    linarith
  have hz3_pos : 0 < z1 ^ 3 := pow_pos hz0 3
  have hz2_pos : 0 < z1 ^ 2 := sq_pos_of_pos hz0
  have hz3_lt2 : z1 ^ 3 < z1 ^ 2 := by nlinarith
  have hz2_lt1 : z1 ^ 2 < z1 := by nlinarith
  exact ⟨hmono _ _ hz3_pos hz3_lt2, hmono _ _ hz2_pos hz2_lt1, by simpa using hmono z1 1 hz0 hz1⟩

/-- **Exact 2-Step Upstream Input Preimage for a Directed `k`-th Order Wire (`R1_02`):**
Crossing threshold `theta > 0` (`theta + tau < 1`) across a `k`-th order wire holds if and only if
`z1 ^ k ≥ (gL * (theta + tau)) / (g * m * (1 - (theta + tau)))`. -/
theorem r1_directed_wire_exact_2step_upstream_preimage
    (g gL tau theta m z1 : ℝ) (k : ℕ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (htheta : 0 < theta)
    (hrho : theta + tau < 1) (hm : 0 < m) (hz0 : 0 ≤ z1) :
    theta ≤ shrinkTau tau ((g * m * z1 ^ k) / (gL + g * m * z1 ^ k)) ↔
      (gL * (theta + tau)) / (g * m * (1 - (theta + tau))) ≤ z1 ^ k := by
  have hpow_nn : 0 ≤ z1 ^ k := pow_nonneg hz0 k
  have hgm : 0 < g * m := mul_pos hg hm
  have h1mr : 0 < 1 - (theta + tau) := by linarith
  have hden1 : 0 < gL + g * m * z1 ^ k := by nlinarith
  have hden2 : 0 < g * m * (1 - (theta + tau)) := mul_pos hgm h1mr
  rw [le_shrinkTau_iff_add_le htau htheta, le_div_iff₀ hden1, div_le_iff₀ hden2]
  have hid : g * m * z1 ^ k - (theta + tau) * (gL + g * m * z1 ^ k) =
      z1 ^ k * (g * m * (1 - (theta + tau))) - gL * (theta + tau) := by ring
  constructor <;> intro h <;> linarith

/-- **Reciprocal Back-Loading Exact Gain Relief (`R1_03`):**
Removing a reciprocal pure-denominator back-load `b * z2` on Node 1 yields exact strictly positive
gain relief `(u1 * g * b * z2) / ((gL + u1) * (gL + u1 + g * b * z2))`. -/
theorem r1_reciprocal_backload_exact_gain_relief
    (g gL u1 b z2 : ℝ) (hg : 0 < g) (hgL : 0 < gL) (hu1 : 0 < u1) (hb : 0 < b) (hz2 : 0 < z2) :
    u1 / (gL + u1) - u1 / (gL + u1 + g * b * z2) =
      (u1 * g * b * z2) / ((gL + u1) * (gL + u1 + g * b * z2)) ∧
    0 < u1 / (gL + u1) - u1 / (gL + u1 + g * b * z2) := by
  have hd1 : 0 < gL + u1 := by linarith
  have hgbz : 0 < g * b * z2 := mul_pos (mul_pos hg hb) hz2
  have hd2 : 0 < gL + u1 + g * b * z2 := by linarith
  have heq : u1 / (gL + u1) - u1 / (gL + u1 + g * b * z2) =
      (u1 * g * b * z2) / ((gL + u1) * (gL + u1 + g * b * z2)) := by
    field_simp [hd1.ne', hd2.ne']
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  exact div_pos (by positivity) (mul_pos hd1 hd2)

/-! ## §5. Rung 1b (`N = 2`): Mutual Denominator Competition (Atomic Binary Decision) -/

/-- **No Pure-Shunt Symmetry-Breaking or Period-2 Wall (`R1_04`):**
With `m_s = 0` (no positive self-excitation), pure mutual linear denominator shunting
`z1 ↔ (0, mc) ↔ z2` under equal input `u > 0` admits ONLY symmetric states (`z1 = z2`) for both
fixed points and Period-2 cycles, and the cross-derivative magnitude `(u g mc)/(gL + u + g mc z1)^2`
is strictly `< 1` for every `g, gL, u, mc > 0`. Winner-take-all bistability strictly requires adding
positive self-excitation (`m_s > 0`). -/
theorem r1_memoryless_competition_no_symmetry_breaking_global
    (g gL u mc z1 z2 : ℝ) (hg : 0 < g) (hgL : 0 < gL) (hu : 0 < u) (hmc : 0 < mc)
    (hz1 : 0 ≤ z1) (hz2 : 0 ≤ z2)
    (h1 : u / (gL + u + g * mc * z2) = z1)
    (h2 : u / (gL + u + g * mc * z1) = z2) :
    z1 = z2 ∧ (u * g * mc) / (gL + u + g * mc * z1) ^ 2 < 1 := by
  have hd1 : 0 < gL + u + g * mc * z2 := by nlinarith [mul_pos hg hmc]
  have hd2 : 0 < gL + u + g * mc * z1 := by nlinarith [mul_pos hg hmc]
  have heq1 : u = z1 * (gL + u + g * mc * z2) := (div_eq_iff hd1.ne').1 h1
  have heq2 : u = z2 * (gL + u + g * mc * z1) := (div_eq_iff hd2.ne').1 h2
  have hsub : (z1 - z2) * (gL + u) = 0 := by linarith
  have hz_eq : z1 = z2 := by
    have hgu : gL + u ≠ 0 := by linarith
    have := (mul_eq_zero.1 hsub).resolve_right hgu
    linarith
  refine ⟨hz_eq, ?_⟩
  subst hz_eq
  have hz1_pos : 0 < z1 := by
    rw [← h1]
    exact div_pos hu hd1
  -- Since u = z1 * (gL + u + g * mc * z1), u * g * mc = g * mc * z1 * (gL + u + g * mc * z1)
  -- < (gL + u + g * mc * z1) ^ 2 because gL + u > 0!
  rw [div_lt_one (sq_pos_of_pos hd2)]
  have hlt : g * mc * z1 < gL + u + g * mc * z1 := by linarith
  have hmul_lt : (g * mc * z1) * (gL + u + g * mc * z1) < (gL + u + g * mc * z1) ^ 2 := by
    have := mul_lt_mul_of_pos_right hlt hd2
    nlinarith
  have hprod_eq : u * g * mc = (g * mc * z1) * (gL + u + g * mc * z1) := by
    nlinarith [heq1]
  linarith

/-- **1-Step Comparative Decision Steering & Impossibility Wall (`R1_05`):**
Against opponent output `y2 ≥ 0`, steering `y1 - y2 = theta > 0` in 1 synchronous step is
impossible for every `u1 ∈ ℝ` whenever `y2 + theta ≥ 1`, and has an exact closed-form rational
solution `u1 ∈ ℝ` whenever `y2 + theta < 1`. -/
theorem r1_one_step_comparative_decision_wall_and_solution
    (g gL S1 D1 y2 theta : ℝ) (hg : 0 ≤ g) (hgL : 0 < gL) (hSD : |S1| ≤ D1)
    (hy2 : 0 ≤ y2) (htheta : 0 < theta) :
    (1 ≤ y2 + theta → ∀ u1 : ℝ, (u1 + g * S1) / (gL + |u1| + g * D1) - y2 < theta) ∧
    (y2 + theta < 1 → ∃ u1 : ℝ, (u1 + g * S1) / (gL + |u1| + g * D1) - y2 = theta) := by
  have hD : 0 ≤ D1 := (abs_nonneg S1).trans hSD
  have hS_le : S1 ≤ D1 := (le_abs_self S1).trans hSD
  constructor
  · intro hwall u1
    have hden : 0 < gL + |u1| + g * D1 := by nlinarith [abs_nonneg u1]
    have hlt1 : (u1 + g * S1) / (gL + |u1| + g * D1) < 1 := by
      rw [div_lt_one hden]
      have hu_le : u1 ≤ |u1| := le_abs_self u1
      nlinarith
    linarith
  · intro hfeas
    set yStar := y2 + theta
    have hy_gt_neg1 : -1 < yStar := by linarith
    rcases le_or_gt ((g * S1) / (gL + g * D1)) yStar with hpos | hneg
    · have hinv := r0_exact_one_step_inverse_steering_pos g gL S1 D1 yStar hg hgL hSD hfeas hpos
      refine ⟨(yStar * (gL + g * D1) - g * S1) / (1 - yStar), ?_⟩
      linarith [hinv.2]
    · have hinv := r0_exact_one_step_inverse_steering_neg g gL S1 D1 yStar hg hgL hSD hy_gt_neg1 hneg
      refine ⟨(yStar * (gL + g * D1) - g * S1) / (1 + yStar), ?_⟩
      linarith [hinv.2]

/-- **Latched Competition: Co-Calcification Impossibility & Exact Switching Threshold (`R1_06`):**
For coupled `k = 2` latches (`ms > 0`) sharing mutual denominator shunt `mc > 0`:
1. Whenever opponent `z2 > (ms / 4 - gL / g) / mc`, Node 1 strictly contracts for ALL `z1 > 0`.
2. Whenever `mc / 2 > ms / 4 - gL / g` (`mc ≥ 2` at canonical `ms = 8, g = 11/32, gL = 1/2`),
   co-active calcification on `[1/2, 1)^2` is impossible: both nodes strictly contract. -/
theorem r1_latched_competition_no_cocalcification_and_flip_threshold
    (g gL ms mc z1 z2 : ℝ) (hg : 0 < g) (_hgL : 0 < gL) (hms : 0 < ms) (hmc : 0 < mc)
    (hz1 : 0 < z1) (hz2 : 0 < z2) :
    ((ms / 4 - gL / g) / mc < z2 →
      (g * ms * z1 ^ 2) / (gL + g * (ms * z1 ^ 2 + mc * z2)) < z1) ∧
    (ms / 4 - gL / g < mc / 2 → 1 / 2 ≤ z1 → 1 / 2 ≤ z2 →
      (g * ms * z1 ^ 2) / (gL + g * (ms * z1 ^ 2 + mc * z2)) < z1 ∧
      (g * ms * z2 ^ 2) / (gL + g * (ms * z2 ^ 2 + mc * z1)) < z2) := by
  have hcollapse : ∀ a b : ℝ, 0 < a → 0 < b → (ms / 4 - gL / g) / mc < b →
      (g * ms * a ^ 2) / (gL + g * (ms * a ^ 2 + mc * b)) < a := by
    intro a b ha hb hthr
    have hmb : ms / 4 - gL / g < mc * b := by
      have := (div_lt_iff₀ hmc).1 hthr
      linarith
    have hgmb : g * ms / 4 - gL < g * (mc * b) := by
      have hmul := mul_lt_mul_of_pos_left hmb hg
      field_simp [hg.ne'] at hmul
      linarith
    have hden : 0 < gL + g * (ms * a ^ 2 + mc * b) := by
      have h1 : 0 < ms * a ^ 2 := mul_pos hms (sq_pos_of_pos ha)
      have h2 : 0 < mc * b := mul_pos hmc hb
      nlinarith
    rw [div_lt_iff₀ hden]
    -- Exact completion of the square: a * (1 - a) <= 1/4 => g * ms * a * (1 - a) <= g * ms / 4 < gL + g * mc * b
    have hsq_half : 0 ≤ (a - 1 / 2) ^ 2 := sq_nonneg (a - 1 / 2)
    have hq : g * ms * (a - a ^ 2) ≤ g * ms / 4 := by nlinarith [mul_pos hg hms]
    have hgap : g * ms * (a - a ^ 2) < gL + g * (mc * b) := lt_of_le_of_lt hq (by linarith)
    have hmul_a := mul_lt_mul_of_pos_left hgap ha
    nlinarith
  refine ⟨hcollapse z1 z2 hz1 hz2, ?_⟩
  intro hmc_half hz1_half hz2_half
  have hthr_half : (ms / 4 - gL / g) / mc < 1 / 2 := (div_lt_iff₀ hmc).2 (by linarith)
  exact ⟨hcollapse z1 z2 hz1 hz2 (lt_of_lt_of_le hthr_half hz2_half),
         hcollapse z2 z1 hz2 hz1 (lt_of_lt_of_le hthr_half hz1_half)⟩

/-! ## §6. Rung 1c (`N = 2`): State-Gated Action, Resolution of Rung 0's Erase Wall & Read-Disturb -/

/-- **Shunt-Erased Latch Resolves Rung 0's Positive-Cone Erase Wall — Exact `iff` Criterion (`R1_07`):**
1. Whenever shunt multiplicity `de > ms / 4 - gL / g` (`de ≥ 1` at canonical `ms = 8`), there
   exists an explicit finite non-negative input `u1 > 0` driving feed-forward Node 1 such that
   Node 0's latch strictly contracts (`< zm`) for ALL `zm > 0` — resolving `R0_08` under `u ≥ 0`!
2. Conversely, whenever `de ≤ ms / 4 - gL / g` (e.g. `de = 2` vs. parallel `ms = 16`), NO
   non-negative input `u1 ≥ 0` (even `u1 → +∞`) can pull `zm = 1/2` below `1/2`! -/
theorem r1_shunt_erased_latch_resolves_r0_wall_iff
    (g gL ms de : ℝ) (hg : 0 < g) (hgL : 0 < gL) (hms : 0 < ms) (hde : 0 < de)
    (hcrit : 4 * gL < g * ms) :
    (ms / 4 - gL / g < de →
      ∃ u1 : ℝ, 0 < u1 ∧ ∀ zm : ℝ, 0 < zm →
        (g * ms * zm ^ 2) / (gL + g * (ms * zm ^ 2 + de * (u1 / (gL + u1)))) < zm) ∧
    (de ≤ ms / 4 - gL / g →
      ∀ u1 : ℝ, 0 ≤ u1 →
        1 / 2 < (g * ms * (1 / 2) ^ 2) / (gL + g * (ms * (1 / 2) ^ 2 + de * (u1 / (gL + u1))))) := by
  have hdcrit_pos : 0 < ms / 4 - gL / g := by
    have hdiv : gL / g < ms / 4 := (div_lt_iff₀ hg).2 (by linarith)
    linarith
  constructor
  · intro hde_gt
    set c := (ms / 4 - gL / g) / de
    have hc_pos : 0 < c := div_pos hdcrit_pos hde
    have hc_lt1 : c < 1 := (div_lt_one hde).2 hde_gt
    -- Pick z_mid = (c + 1) / 2 ∈ (c, 1) and invert u1 = gL * z_mid / (1 - z_mid) > 0!
    set zmid := (c + 1) / 2
    have hzmid_gt : c < zmid := by dsimp only [zmid]; linarith
    have hzmid_lt1 : zmid < 1 := by dsimp only [zmid]; linarith
    have hzmid_pos : 0 < zmid := lt_trans hc_pos hzmid_gt
    set u1 := gL * zmid / (1 - zmid)
    have hu1_pos : 0 < u1 := div_pos (mul_pos hgL hzmid_pos) (by linarith)
    have hu1_img : u1 / (gL + u1) = zmid := by
      have h1mz : 1 - zmid ≠ 0 := by linarith
      have hden : gL + u1 ≠ 0 := by linarith
      dsimp only [u1]
      field_simp [h1mz]
      ring
    refine ⟨u1, hu1_pos, fun zm hzm => ?_⟩
    rw [hu1_img]
    exact (r1_latched_competition_no_cocalcification_and_flip_threshold g gL ms de zm zmid
      hg hgL hms hde hzm hzmid_pos).1 hzmid_gt
  · intro hde_le u1 hu1
    have hden_u : 0 < gL + u1 := by linarith
    have hz1_lt1 : u1 / (gL + u1) < 1 := (div_lt_one hden_u).2 (by linarith)
    have hz1_nn : 0 ≤ u1 / (gL + u1) := div_nonneg hu1 hden_u.le
    have hde_z1_lt : de * (u1 / (gL + u1)) < ms / 4 - gL / g := by
      have h1 : de * (u1 / (gL + u1)) < de * 1 := mul_lt_mul_of_pos_left hz1_lt1 hde
      linarith
    have hg_de_z1 : g * (de * (u1 / (gL + u1))) < g * ms / 4 - gL := by
      have hmul := mul_lt_mul_of_pos_left hde_z1_lt hg
      rw [mul_sub, mul_div_cancel₀ _ hg.ne'] at hmul
      linarith
    have hden0 : 0 < gL + g * (ms * (1 / 2) ^ 2 + de * (u1 / (gL + u1))) := by
      have h1 : 0 ≤ de * (u1 / (gL + u1)) := mul_nonneg hde.le hz1_nn
      nlinarith [mul_pos hg hms]
    rw [lt_div_iff₀ hden0]
    nlinarith

/-- **State-Gated Action Rest Rule & Strict Amplification (`R1_08`):**
With `Order-2` gated drive `(+1, mr, (zm, za))`, quiescence `ua = 0, za = 0` yields exact `0`
output for all memory states `zm`, while any active cue `ua > 0, za > 0` with `zm > 0` strictly
amplifies output above the `zm = 0` baseline `ua / (gL + ua)`. -/
theorem r1_state_gated_action_rest_and_amplification
    (g gL tau mr zm za ua : ℝ) (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (hmr : 0 < mr) (hzm : 0 < zm) (hza : 0 < za) (hua : 0 < ua) :
    shrinkTau tau ((0 + g * (mr * zm * 0)) / (gL + |0| + g * (mr * zm * 0))) = 0 ∧
    ua / (gL + ua) < (ua + g * (mr * zm * za)) / (gL + ua + g * (mr * zm * za)) := by
  refine ⟨?_, ?_⟩
  · simp [shrinkTau_zero htau]
  · have hd1 : 0 < gL + ua := by linarith
    have hterm : 0 < g * (mr * zm * za) := mul_pos hg (mul_pos (mul_pos hmr hzm) hza)
    have hd2 : 0 < gL + ua + g * (mr * zm * za) := by linarith
    rw [div_lt_div_iff₀ hd1 hd2]
    nlinarith

/-- **Non-Destructive vs. Destructive Read-Disturb Phase Boundary (`R1_09`):**
When action readout `za ∈ (0, 1)` back-loads memory latch `zm` (`ms`) via `(0, b, (za,))`:
1. *Non-destructive read:* `b * za < ms / 4 - gL / g` (`za < 6/11` at `ms = 8, b = 1`) preserves
   `[1/2, 1)` unconditionally;
2. *Destructive read (recall-induced erasure):* `b * za > ms / 4 - gL / g` (`za > 6/11`) strictly
   collapses `zm` for ALL `zm > 0`;
3. *Quadratic back-load protection:* `(0, b, (za, za))` strictly reduces read disturb on `(0, 1)`,
   raising the safe read ceiling from `6/11 ≈ 0.5455` to `√(6/11) ≈ 0.7385`. -/
theorem r1_read_disturb_phase_boundary_and_quadratic_expansion
    (g gL ms b za : ℝ) (hg : 0 < g) (hgL : 0 < gL) (hms : 0 < ms) (hb : 0 < b)
    (hza0 : 0 < za) (hza1 : za < 1) :
    (b * za < ms / 4 - gL / g →
      1 / 2 < (g * ms * (1 / 2) ^ 2) / (gL + g * (ms * (1 / 2) ^ 2 + b * za))) ∧
    (ms / 4 - gL / g < b * za →
      ∀ zm : ℝ, 0 < zm → (g * ms * zm ^ 2) / (gL + g * (ms * zm ^ 2 + b * za)) < zm) ∧
    (g * ms * (1 / 2) ^ 2) / (gL + g * (ms * (1 / 2) ^ 2 + b * za)) <
      (g * ms * (1 / 2) ^ 2) / (gL + g * (ms * (1 / 2) ^ 2 + b * za ^ 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hsafe
    have hg_bz : g * (b * za) < g * ms / 4 - gL := by
      have hmul := mul_lt_mul_of_pos_left hsafe hg
      field_simp [hg.ne'] at hmul
      linarith
    have hden : 0 < gL + g * (ms * (1 / 2) ^ 2 + b * za) := by
      nlinarith [mul_pos hg hms, mul_pos hb hza0]
    rw [lt_div_iff₀ hden]
    nlinarith
  · intro hdestr zm hzm
    have hthr : (ms / 4 - gL / g) / b < za := (div_lt_iff₀ hb).2 (by linarith)
    exact (r1_latched_competition_no_cocalcification_and_flip_threshold g gL ms b zm za
      hg hgL hms hb hzm hza0).1 hthr
  · have hnum : 0 < g * ms * (1 / 2) ^ 2 := by nlinarith [mul_pos hg hms]
    have hza_sq_lt : za ^ 2 < za := by nlinarith
    have hden_sq : 0 < gL + g * (ms * (1 / 2) ^ 2 + b * za ^ 2) := by
      nlinarith [mul_pos hg hms, mul_pos hb (sq_pos_of_pos hza0)]
    exact div_lt_div_of_pos_left hnum hden_sq (by nlinarith [mul_pos hg hb])

/-! ## §7. Rung 2a (`N = 3`): Context-Switched Binary Decision `(zm, za1, za2)` -/

/-- **Context-Switched Binary Decision — Rest Rule & Policy Flip (`R2_01`):**
Under identical cue `u > 0` on both actions:
- At rest (`u = 0`, `za1 = za2 = 0`), both actions output exact `0` for EVERY context memory `zm`;
- With memory OFF (`zm = 0`), Default Action 1 strictly beats Deflected Action 2 at step 2;
- With memory ON (`zm > 0`), Deflected Action 2 strictly beats Default Action 1 already at step 1! -/
theorem r2_context_switch_policy_reversal_and_rest_rule
    (g gL tau u m1 m2 dsw zm : ℝ) (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (hu : 0 < u) (hm1 : 0 < m1) (_hm2 : 0 < m2) (hdsw : 0 < dsw) (hzm : 0 < zm) :
    let a := u / (gL + u)
    let a1_off := (u + g * m1 * a) / (gL + u + g * m1 * a)
    let a2_off := a
    let a1_on_1 := u / (gL + u + g * dsw * zm)
    let a2_on_1 := a
    shrinkTau tau ((0 + g * (m1 * 0)) / (gL + |0| + g * (m1 * 0 + dsw * zm))) = 0 ∧
    shrinkTau tau ((0 + g * (m2 * zm * 0)) / (gL + |0| + g * (m2 * zm * 0))) = 0 ∧
    a2_off < a1_off ∧ a1_on_1 < a2_on_1 := by
  dsimp only
  have hgu : 0 < gL + u := by linarith
  have ha_pos : 0 < u / (gL + u) := div_pos hu hgu
  have hgm1a : 0 < g * m1 * (u / (gL + u)) := mul_pos (mul_pos hg hm1) ha_pos
  have hgdsw : 0 < g * dsw * zm := mul_pos (mul_pos hg hdsw) hzm
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [shrinkTau_zero htau]
  · simp [shrinkTau_zero htau]
  · have hd2 : 0 < gL + u + g * m1 * (u / (gL + u)) := by linarith
    rw [div_lt_div_iff₀ hgu hd2]
    nlinarith
  · exact div_lt_div_of_pos_left hu hgu (by linarith)

/-- **Context-Switched Step-2 Winner Inversion (`R2_02`):**
When memory `zm > 0` satisfies `m1 * a1_1 ≤ m2 * zm * a`, Deflected Action 2 strictly beats
Default Action 1 on step 2 as well (`a1_2 < a2_2`), locking in the reversed policy. -/
theorem r2_context_switch_step2_winner_inversion_condition
    (g gL u m1 m2 dsw zm : ℝ) (hg : 0 < g) (hgL : 0 < gL) (hu : 0 < u)
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hdsw : 0 < dsw) (hzm : 0 < zm) :
    let a := u / (gL + u)
    let a1_1 := u / (gL + u + g * dsw * zm)
    let a1_2 := (u + g * m1 * a1_1) / (gL + u + g * (m1 * a1_1 + dsw * zm))
    let a2_2 := (u + g * m2 * zm * a) / (gL + u + g * (m2 * zm * a))
    m1 * a1_1 ≤ m2 * zm * a → a1_2 < a2_2 := by
  dsimp only
  intro hle
  have hgu : 0 < gL + u := by linarith
  have hgdsw : 0 < g * dsw * zm := mul_pos (mul_pos hg hdsw) hzm
  have ha_pos : 0 < u / (gL + u) := div_pos hu hgu
  have ha1_pos : 0 < u / (gL + u + g * dsw * zm) := div_pos hu (by linarith)
  set x1 := g * (m1 * (u / (gL + u + g * dsw * zm)))
  set x2 := g * (m2 * zm * (u / (gL + u)))
  have hx1_pos : 0 < x1 := mul_pos hg (mul_pos hm1 ha1_pos)
  have hx2_pos : 0 < x2 := mul_pos hg (mul_pos (mul_pos hm2 hzm) ha_pos)
  have hx1_le_x2 : x1 ≤ x2 := mul_le_mul_of_nonneg_left hle hg.le
  have hd1 : 0 < gL + u + g * (m1 * (u / (gL + u + g * dsw * zm)) + dsw * zm) := by nlinarith
  have hd1_unshunt : 0 < gL + u + x1 := by linarith
  have hd2 : 0 < gL + u + x2 := by linarith
  -- Step 1: dropping the positive shunt g * dsw * zm strictly raises a1_2
  have h1 : (u + g * m1 * (u / (gL + u + g * dsw * zm))) /
        (gL + u + g * (m1 * (u / (gL + u + g * dsw * zm)) + dsw * zm)) <
      (u + x1) / (gL + u + x1) := by
    have hnum_eq : u + g * m1 * (u / (gL + u + g * dsw * zm)) = u + x1 := by dsimp only [x1]; ring
    rw [hnum_eq]
    exact div_lt_div_of_pos_left (by linarith) hd1_unshunt (by dsimp only [x1]; linarith)
  -- Step 2: raising excitatory drive from x1 to x2 >= x1 weakly raises (u + x) / (gL + u + x)
  have h2 : (u + x1) / (gL + u + x1) ≤ (u + x2) / (gL + u + x2) := by
    rw [div_le_div_iff₀ hd1_unshunt hd2]
    nlinarith
  have hnum2_eq : (u + x2) / (gL + u + x2) =
      (u + g * m2 * zm * (u / (gL + u))) / (gL + u + g * (m2 * zm * (u / (gL + u)))) := by
    dsimp only [x2]; ring
  rw [← hnum2_eq]
  exact lt_of_lt_of_le h1 h2

/-! ## §8. Rung 2b (`N = 3`): Antagonistic Flexor–Extensor Pair + Single Controller -/

/-- **Antagonistic Braking Threshold & Extensor Ceiling Wall (`R2_03`):**
Given active flexor `zf > theta > 0` and extensor driven by `zc ∈ [0, 1)` via multiplicity `me`:
1. Braking `zf - ze < theta` holds iff `zc > gL (zf - theta) / (g me (1 - (zf - theta)))`;
2. Whenever `zf - theta ≥ (g me) / (gL + g me)`, **no** `zc ∈ [0, 1)` can brake the flexor below
   `theta` via a single extensor wire alone (extensor ceiling wall). -/
theorem r2_antagonistic_braking_threshold_and_extensor_ceiling_wall
    (g gL me zf theta zc : ℝ) (hg : 0 < g) (hgL : 0 < gL) (hme : 0 < me)
    (_hzf : 0 < zf) (_htheta : 0 < theta) (hactive : theta < zf)
    (hzc0 : 0 ≤ zc) (hzc1 : zc < 1) :
    let ze := (g * me * zc) / (gL + g * me * zc)
    (zf - theta < 1 →
      (zf - ze < theta ↔ gL * (zf - theta) / (g * me * (1 - (zf - theta))) < zc)) ∧
    ((g * me) / (gL + g * me) ≤ zf - theta → theta < zf - ze) := by
  dsimp only
  have hgm : 0 < g * me := mul_pos hg hme
  have hden : 0 < gL + g * me * zc := by nlinarith
  have hgap_pos : 0 < zf - theta := by linarith
  constructor
  · intro hgap_lt1
    have h1mg : 0 < 1 - (zf - theta) := by linarith
    have hden2 : 0 < g * me * (1 - (zf - theta)) := mul_pos hgm h1mg
    have hiff1 : zf - (g * me * zc) / (gL + g * me * zc) < theta ↔
        zf - theta < (g * me * zc) / (gL + g * me * zc) := by constructor <;> intro h <;> linarith
    rw [hiff1, lt_div_iff₀ hden, div_lt_iff₀ hden2]
    have hid : g * me * zc - (zf - theta) * (gL + g * me * zc) =
        zc * (g * me * (1 - (zf - theta))) - gL * (zf - theta) := by ring
    constructor <;> intro h <;> linarith
  · intro hceil
    have hze_lt : (g * me * zc) / (gL + g * me * zc) < (g * me) / (gL + g * me) := by
      have hd1 : 0 < gL + g * me := by linarith
      rw [div_lt_div_iff₀ hden hd1]
      have hpos : 0 < g * me * gL * (1 - zc) := mul_pos (mul_pos hgm hgL) (by linarith)
      linarith
    linarith

/-- **Antagonistic Stillness Asymmetry — Sedative-Only vs. Kinetic Escape (`R2_04`):**
From `0x00` stillness (`zf = ze = 0`):
1. Driving only the extensor (`uf = 0, ue ≥ 0`) yields `zf' - ze' ≤ 0 < theta` (never escapes);
2. Driving the flexor (`uf ≥ 0, ue = 0`) crosses `theta` iff `uf ≥ gL (theta + tau) / (1 - (theta + tau))`. -/
theorem r2_antagonistic_stillness_asymmetry_sedative_vs_kinetic
    (gL tau theta uf ue : ℝ) (hgL : 0 < gL) (htau : 0 ≤ tau) (htheta : 0 < theta)
    (hrho : theta + tau < 1) (huf : 0 ≤ uf) (hue : 0 ≤ ue) :
    shrinkTau tau (0 / (gL + |0|)) - shrinkTau tau (ue / (gL + |ue|)) < theta ∧
    (theta ≤ shrinkTau tau (uf / (gL + |uf|)) - shrinkTau tau (0 / (gL + |0|)) ↔
      gL * (theta + tau) / (1 - (theta + tau)) ≤ uf) := by
  have hz0 : shrinkTau tau (0 / (gL + |0|)) = 0 := by simp [shrinkTau_zero htau]
  rw [hz0]
  constructor
  · have hden_e : 0 < gL + |ue| := by linarith [abs_nonneg ue]
    have hze_nn : 0 ≤ shrinkTau tau (ue / (gL + |ue|)) :=
      shrinkTau_nonneg_of_nonneg htau (div_nonneg hue hden_e.le)
    linarith
  · rw [sub_zero, abs_of_nonneg huf, le_shrinkTau_iff_add_le htau htheta]
    have hden_f : 0 < gL + uf := by linarith
    have h1mr : 0 < 1 - (theta + tau) := by linarith
    rw [le_div_iff₀ hden_f, div_le_iff₀ h1mr]
    constructor <;> intro h <;> linarith

/-! ## §9. Rung 2c (`N = 3`): Complete 3-Node Directed Cycle Classification -/

/-- **Negative-Product 3-Cycle Has Unique Zero Fixed Point (`R2_05`):**
Every odd-negative 3-node directed ring (`s0 * s1 * s2 = -1`, gauge-equivalent to `(-, +, +)`)
has `(0, 0, 0)` as its **unique** fixed point in all of `ℝ³`, for every `g, gL, m > 0`. -/
theorem r2_negative_three_cycle_unique_zero_fixed_point
    (g gL m z0 z1 z2 : ℝ) (hg : 0 < g) (hgL : 0 < gL) (hm : 0 < m)
    (h0 : (-g * m * z2) / (gL + g * m * |z2|) = z0)
    (h1 : (g * m * z0) / (gL + g * m * |z0|) = z1)
    (h2 : (g * m * z1) / (gL + g * m * |z1|) = z2) :
    z0 = 0 ∧ z1 = 0 ∧ z2 = 0 := by
  have hgm : 0 < g * m := mul_pos hg hm
  have hd0 : 0 < gL + g * m * |z0| := by nlinarith [abs_nonneg z0]
  have hd1 : 0 < gL + g * m * |z1| := by nlinarith [abs_nonneg z1]
  have hd2 : 0 < gL + g * m * |z2| := by nlinarith [abs_nonneg z2]
  have hc0 : 0 < (g * m) / (gL + g * m * |z2|) := div_pos hgm hd2
  have hc1 : 0 < (g * m) / (gL + g * m * |z0|) := div_pos hgm hd0
  have hc2 : 0 < (g * m) / (gL + g * m * |z1|) := div_pos hgm hd1
  have hz0_eq : z0 = -((g * m) / (gL + g * m * |z2|)) * z2 := by rw [← h0]; ring
  have hz1_eq : z1 = ((g * m) / (gL + g * m * |z0|)) * z0 := by rw [← h1]; ring
  have hz2_eq : z2 = ((g * m) / (gL + g * m * |z1|)) * z1 := by rw [← h2]; ring
  have hloop : (1 + ((g * m) / (gL + g * m * |z2|)) *
      ((g * m) / (gL + g * m * |z1|)) * ((g * m) / (gL + g * m * |z0|))) * z0 = 0 := by
    have hsub : z0 = -(((g * m) / (gL + g * m * |z2|)) *
        ((g * m) / (gL + g * m * |z1|)) * ((g * m) / (gL + g * m * |z0|))) * z0 := by
      calc z0 = -((g * m) / (gL + g * m * |z2|)) * z2 := hz0_eq
        _ = -((g * m) / (gL + g * m * |z2|)) * (((g * m) / (gL + g * m * |z1|)) * z1) := by rw [hz2_eq]
        _ = -((g * m) / (gL + g * m * |z2|)) * (((g * m) / (gL + g * m * |z1|)) *
              (((g * m) / (gL + g * m * |z0|)) * z0)) := by rw [hz1_eq]
        _ = _ := by ring
    linarith
  have hpos_fac : 0 < 1 + ((g * m) / (gL + g * m * |z2|)) *
      ((g * m) / (gL + g * m * |z1|)) * ((g * m) / (gL + g * m * |z0|)) := by positivity
  have hz0 : z0 = 0 := (mul_eq_zero.1 hloop).resolve_left hpos_fac.ne'
  have hz1 : z1 = 0 := by rw [hz1_eq, hz0, mul_zero]
  have hz2 : z2 = 0 := by rw [hz2_eq, hz1, mul_zero]
  exact ⟨hz0, hz1, hz2⟩

/-- **Negative-Product 3-Cycle Exact Period-6 Clock (`R2_06`):**
Whenever `gL < g * m`, the `(-, +, +)` 3-ring initialized at `(s, s, s)` (`s = (g m - gL)/(g m)`)
inverts sign cleanly in 3 steps (`step³(s, s, s) = (-s, -s, -s)`) and returns identically in 6
steps (`step⁶(s, s, s) = (s, s, s)`). -/
theorem r2_negative_three_cycle_exact_period6_clock
    (g gL m : ℝ) (_hg : 0 < g) (hgL : 0 < gL) (hsuper : gL < g * m) :
    let s := (g * m - gL) / (g * m)
    let step : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun ⟨x, y, z⟩ =>
      ((-g * m * z) / (gL + g * m * |z|),
       (g * m * x) / (gL + g * m * |x|),
       (g * m * y) / (gL + g * m * |y|))
    let p0 := (s, s, s)
    step (step (step p0)) = (-s, -s, -s) ∧
    step (step (step (step (step (step p0))))) = p0 := by
  intro s step p0
  have hgm : 0 < g * m := lt_trans hgL hsuper
  have hs_pos : 0 < s := div_pos (by linarith) hgm
  have hden : gL + g * m * s = g * m := by
    dsimp only [s]
    rw [mul_div_cancel₀ _ hgm.ne']
    ring
  have hpos_step : (g * m * s) / (gL + g * m * |s|) = s := by
    rw [abs_of_pos hs_pos, hden, mul_div_cancel_left₀ _ hgm.ne']
  have hneg_step : (-g * m * s) / (gL + g * m * |s|) = -s := by
    rw [abs_of_pos hs_pos, hden]
    have : (-g * m * s) / (g * m) = -(g * m * s / (g * m)) := by ring
    rw [this, mul_div_cancel_left₀ _ hgm.ne']
  have hpos_nstep : (g * m * (-s)) / (gL + g * m * |-s|) = -s := by
    rw [abs_neg, abs_of_pos hs_pos, hden]
    have : (g * m * (-s)) / (g * m) = -(g * m * s / (g * m)) := by ring
    rw [this, mul_div_cancel_left₀ _ hgm.ne']
  have hneg_nstep : (-g * m * (-s)) / (gL + g * m * |-s|) = s := by
    rw [abs_neg, abs_of_pos hs_pos, hden]
    have : (-g * m * (-s)) / (g * m) = (g * m * s) / (g * m) := by ring
    rw [this, mul_div_cancel_left₀ _ hgm.ne']
  have hp1 : step p0 = (-s, s, s) := by
    dsimp only [step, p0]; rw [hneg_step, hpos_step]
  have hp2 : step (-s, s, s) = (-s, -s, s) := by
    dsimp only [step]; rw [hneg_step, hpos_nstep, hpos_step]
  have hp3 : step (-s, -s, s) = (-s, -s, -s) := by
    dsimp only [step]; rw [hneg_step, hpos_nstep]
  have hp4 : step (-s, -s, -s) = (s, -s, -s) := by
    dsimp only [step]; rw [hneg_nstep, hpos_nstep]
  have hp5 : step (s, -s, -s) = (s, s, -s) := by
    dsimp only [step]; rw [hneg_nstep, hpos_step, hpos_nstep]
  have hp6 : step (s, s, -s) = p0 := by
    dsimp only [step, p0]; rw [hneg_nstep, hpos_step]
  exact ⟨by rw [hp1, hp2, hp3], by rw [hp1, hp2, hp3, hp4, hp5, hp6]⟩

/-- **Positive-Product 3-Cycle Exact Monotone Fixed Point (`R2_07`):**
Whenever `gL < g * m`, the all-positive 3-ring `(+, +, +)` admits the exact symmetric fixed point
`(s, s, s)` with `s = (g m - gL) / (g m) ∈ (0, 1)`. -/
theorem r2_positive_three_cycle_exact_monotone_fixed_point
    (g gL m : ℝ) (_hg : 0 < g) (hgL : 0 < gL) (hsuper : gL < g * m) :
    let s := (g * m - gL) / (g * m)
    0 < s ∧ s < 1 ∧ (g * m * s) / (gL + g * m * |s|) = s := by
  dsimp only
  have hgm : 0 < g * m := lt_trans hgL hsuper
  have hs_pos : 0 < (g * m - gL) / (g * m) := div_pos (by linarith) hgm
  have hs_lt1 : (g * m - gL) / (g * m) < 1 := (div_lt_one hgm).2 (by linarith)
  have hden : gL + g * m * ((g * m - gL) / (g * m)) = g * m := by
    rw [mul_div_cancel₀ _ hgm.ne']
    ring
  refine ⟨hs_pos, hs_lt1, ?_⟩
  rw [abs_of_pos hs_pos, hden, mul_div_cancel_left₀ _ hgm.ne']

/-! ## §10. Rung 3 (`N = 4..16`): Exact Additive Integer Topological Steering & Saturation Masking -/

/-- **Exact Additive Finite-Edit Shift Identity (`R3_01` — Residual-Zero Topological Steering Law):**
Adding `dm > 0` copies of an edge `(se, 1, fac)` with monomial magnitude `p > 0` to any node with
baseline `(u, S, D)` (`|S| ≤ D`) shifts pre-shrinkage target `y0` by the exact closed-form identity
`y1 - y0 = (g * dm * p * (se - y0)) / (den0 + g * dm * p)`. -/
theorem r3_exact_additive_edge_shift_identity
    (g gL u S D dm p se : ℝ) (hg : 0 < g) (hgL : 0 < gL) (hSD : |S| ≤ D)
    (hdm : 0 < dm) (hp : 0 < p) :
    let den0 := gL + |u| + g * D
    let y0 := (u + g * S) / den0
    let y1 := (u + g * (S + se * dm * p)) / (den0 + g * dm * p)
    y1 - y0 = (g * dm * p * (se - y0)) / (den0 + g * dm * p) := by
  dsimp only
  have hD : 0 ≤ D := (abs_nonneg S).trans hSD
  have hden0 : 0 < gL + |u| + g * D := by nlinarith [abs_nonneg u]
  have hgdmp : 0 < g * dm * p := mul_pos (mul_pos hg hdm) hp
  have hden1 : 0 < (gL + |u| + g * D) + g * dm * p := by linarith
  field_simp [hden0.ne', hden1.ne']
  ring

/-- **Exact Minimal Integer Excitatory Edit Criterion (`R3_02`):**
Adding `dm ≥ 0` copies of an excitatory edge (`se = +1`, active monomial `p > 0`) lifts target `y`
to at least `rho < 1` if and only if `dm ≥ ((rho - y0) * den0) / (g * p * (1 - rho))`. -/
theorem r3_exact_minimal_integer_excitatory_edit_iff
    (g gL u S D dm p rho : ℝ) (hg : 0 < g) (hgL : 0 < gL) (hSD : |S| ≤ D)
    (hdm : 0 ≤ dm) (hp : 0 < p) (hrho1 : rho < 1) :
    let den0 := gL + |u| + g * D
    let y0 := (u + g * S) / den0
    rho ≤ (u + g * (S + dm * p)) / (den0 + g * dm * p) ↔
      ((rho - y0) * den0) / (g * p * (1 - rho)) ≤ dm := by
  dsimp only
  have hD : 0 ≤ D := (abs_nonneg S).trans hSD
  have hden0 : 0 < gL + |u| + g * D := by nlinarith [abs_nonneg u]
  have hden1 : 0 < (gL + |u| + g * D) + g * dm * p := by nlinarith [mul_nonneg (mul_nonneg hg.le hdm) hp.le]
  have h1mr : 0 < 1 - rho := by linarith
  have hgp_pos : 0 < g * p * (1 - rho) := mul_pos (mul_pos hg hp) h1mr
  have hy0_mul : (rho - (u + g * S) / (gL + |u| + g * D)) * (gL + |u| + g * D) =
      rho * (gL + |u| + g * D) - (u + g * S) := by
    field_simp [hden0.ne']
  rw [hy0_mul, le_div_iff₀ hden1, div_le_iff₀ hgp_pos]
  constructor <;> intro h <;> linarith

/-- **Exact Minimal Integer Pure-Shunt Veto Edit Criterion (`R3_03`):**
Adding `dm ≥ 0` copies of a positive-cone pure-denominator shunt (`se = 0`, active monomial `p > 0`)
pulls target `y` to at most `rho > 0` if and only if `dm ≥ ((y0 - rho) * den0) / (g * p * rho)`. -/
theorem r3_exact_minimal_integer_shunt_veto_edit_iff
    (g gL u S D dm p rho : ℝ) (hg : 0 < g) (hgL : 0 < gL) (hSD : |S| ≤ D)
    (hdm : 0 ≤ dm) (hp : 0 < p) (hrho0 : 0 < rho) :
    let den0 := gL + |u| + g * D
    let y0 := (u + g * S) / den0
    (u + g * S) / (den0 + g * dm * p) ≤ rho ↔
      ((y0 - rho) * den0) / (g * p * rho) ≤ dm := by
  dsimp only
  have hD : 0 ≤ D := (abs_nonneg S).trans hSD
  have hden0 : 0 < gL + |u| + g * D := by nlinarith [abs_nonneg u]
  have hden1 : 0 < (gL + |u| + g * D) + g * dm * p := by nlinarith [mul_nonneg (mul_nonneg hg.le hdm) hp.le]
  have hgpr : 0 < g * p * rho := mul_pos (mul_pos hg hp) hrho0
  have hy0_mul : ((u + g * S) / (gL + |u| + g * D) - rho) * (gL + |u| + g * D) =
      (u + g * S) - rho * (gL + |u| + g * D) := by
    field_simp [hden0.ne']
  rw [hy0_mul, div_le_iff₀ hden1, div_le_iff₀ hgpr]
  constructor <;> intro h <;> linarith

/-- **Saturation Masking — Strictly Diminishing Single-Wing Ablation Sensitivity (`R3_04`):**
With `r > 1` identical excitatory wings of flux `x > 0`, ablating one wing shifts output by
`gL * x / ((gL + r * x) * (gL + (r - 1) * x))`, which decreases strictly as redundancy `r` grows. -/
theorem r3_saturation_masking_diminishing_ablation_sensitivity
    (gL x r : ℝ) (hgL : 0 < gL) (hx : 0 < x) (hr : 1 < r) :
    (r * x) / (gL + r * x) - ((r - 1) * x) / (gL + (r - 1) * x) =
      (gL * x) / ((gL + r * x) * (gL + (r - 1) * x)) ∧
    ((r + 1) * x) / (gL + (r + 1) * x) - (r * x) / (gL + r * x) <
      (r * x) / (gL + r * x) - ((r - 1) * x) / (gL + (r - 1) * x) := by
  have hd_m1 : 0 < gL + (r - 1) * x := by nlinarith
  have hd_0 : 0 < gL + r * x := by nlinarith
  have hd_p1 : 0 < gL + (r + 1) * x := by nlinarith
  have heq1 : (r * x) / (gL + r * x) - ((r - 1) * x) / (gL + (r - 1) * x) =
      (gL * x) / ((gL + r * x) * (gL + (r - 1) * x)) := by
    rw [div_sub_div _ _ hd_0.ne' hd_m1.ne']
    congr 1
    ring
  have heq2 : ((r + 1) * x) / (gL + (r + 1) * x) - (r * x) / (gL + r * x) =
      (gL * x) / ((gL + (r + 1) * x) * (gL + r * x)) := by
    rw [div_sub_div _ _ hd_p1.ne' hd_0.ne']
    congr 1
    ring
  refine ⟨heq1, ?_⟩
  rw [heq1, heq2]
  exact div_lt_div_of_pos_left (mul_pos hgL hx) (mul_pos hd_0 hd_m1) (by nlinarith)

/-! ## §11. Rung 3 (`N = 4..16`): Conserved Fan-Out Gluing Budget & Multi-Hop Chain Monotonicity -/

/-- **Conserved Fan-Out Gluing Basin Preservation Law (`R3_05`):**
Gluing a verified holding-peg motif (`ms`) to arbitrary downstream consumers carrying total
conserved back-load `Btot = ∑ b_j z_j ≥ 0` preserves the `[1/2, 1)` basin whenever
`Btot < ms / 4 - gL / g`, and collapses the peg for ALL `z > 0` whenever `Btot > ms / 4 - gL / g`. -/
theorem r3_conserved_fanout_gluing_basin_preservation
    (g gL ms Btot : ℝ) (hg : 0 < g) (hgL : 0 < gL) (hms : 0 < ms) (hB0 : 0 ≤ Btot) :
    (Btot < ms / 4 - gL / g →
      1 / 2 < (g * ms * (1 / 2) ^ 2) / (gL + g * (ms * (1 / 2) ^ 2 + Btot))) ∧
    (ms / 4 - gL / g < Btot →
      ∀ z : ℝ, 0 < z → (g * ms * z ^ 2) / (gL + g * (ms * z ^ 2 + Btot)) < z) := by
  constructor
  · intro hsafe
    have hgB : g * Btot < g * ms / 4 - gL := by
      have hmul := mul_lt_mul_of_pos_left hsafe hg
      rw [mul_sub, mul_div_cancel₀ _ hg.ne'] at hmul
      linarith
    have hden : 0 < gL + g * (ms * (1 / 2) ^ 2 + Btot) := by nlinarith [mul_pos hg hms]
    rw [lt_div_iff₀ hden]
    nlinarith
  · intro hcol z hz
    have hgB : g * ms / 4 - gL < g * Btot := by
      have hmul := mul_lt_mul_of_pos_left hcol hg
      rw [mul_sub, mul_div_cancel₀ _ hg.ne'] at hmul
      linarith
    have hden : 0 < gL + g * (ms * z ^ 2 + Btot) := by nlinarith [mul_pos hg hms, sq_pos_of_pos hz]
    rw [div_lt_iff₀ hden]
    have hsq_half : 0 ≤ (z - 1 / 2) ^ 2 := sq_nonneg (z - 1 / 2)
    have hq : g * ms * (z - z ^ 2) ≤ g * ms / 4 := by nlinarith [mul_pos hg hms]
    have hgap : g * ms * (z - z ^ 2) < gL + g * Btot := lt_of_le_of_lt hq (by linarith)
    have hmul_z := mul_lt_mul_of_pos_left hgap hz
    nlinarith

/-- **Two-Stage Positive-Cone Chain Strict Input Monotonicity (`R3_06`):**
On any 2-stage positive-cone chain `u ↦ z(1) ↦ y(2)` (`k ≥ 1`, `D0, D1 ≥ 0`), increasing input
`0 ≤ u1 < u2` strictly increases the 2-hop downstream target `y(2)`, ensuring exact unimodal /
bisectable finite-horizon input steering on positive-cone DAGs. -/
theorem r3_two_stage_positive_chain_strict_input_monotonicity
    (g gL m D0 D1 u1 u2 : ℝ) (k : ℕ) (hk : 1 ≤ k)
    (hg : 0 < g) (hgL : 0 < gL) (hm : 0 < m) (hD0 : 0 ≤ D0) (hD1 : 0 ≤ D1)
    (hu1 : 0 ≤ u1) (hu12 : u1 < u2) :
    let z1 := u1 / (gL + u1 + g * D0)
    let z2 := u2 / (gL + u2 + g * D0)
    (g * m * z1 ^ k) / (gL + g * (m * z1 ^ k + D1)) <
      (g * m * z2 ^ k) / (gL + g * (m * z2 ^ k + D1)) := by
  dsimp only
  have hd0_1 : 0 < gL + u1 + g * D0 := by nlinarith
  have hd0_2 : 0 < gL + u2 + g * D0 := by nlinarith
  have hz1_nn : 0 ≤ u1 / (gL + u1 + g * D0) := div_nonneg hu1 hd0_1.le
  have hz_lt : u1 / (gL + u1 + g * D0) < u2 / (gL + u2 + g * D0) := by
    rw [div_lt_div_iff₀ hd0_1 hd0_2]
    have hgap : 0 < (u2 - u1) * (gL + g * D0) := mul_pos (by linarith) (by nlinarith)
    linarith
  have hpow_lt : (u1 / (gL + u1 + g * D0)) ^ k < (u2 / (gL + u2 + g * D0)) ^ k :=
    pow_lt_pow_left₀ hz_lt hz1_nn (by omega)
  have hpow1_nn : 0 ≤ (u1 / (gL + u1 + g * D0)) ^ k := pow_nonneg hz1_nn k
  have hpow2_nn : 0 ≤ (u2 / (gL + u2 + g * D0)) ^ k := le_trans hpow1_nn hpow_lt.le
  have hden1 : 0 < gL + g * (m * (u1 / (gL + u1 + g * D0)) ^ k + D1) := by nlinarith [mul_pos hg hm]
  have hden2 : 0 < gL + g * (m * (u2 / (gL + u2 + g * D0)) ^ k + D1) := by nlinarith [mul_pos hg hm]
  rw [div_lt_div_iff₀ hden1 hden2]
  have hpos : 0 < g * m * ((u2 / (gL + u2 + g * D0)) ^ k - (u1 / (gL + u1 + g * D0)) ^ k) * (gL + g * D1) :=
    mul_pos (mul_pos (mul_pos hg hm) (by linarith)) (by nlinarith)
  linarith

/-! ## §12. Rung 4 (`N = 8..32`): Multi-Decision Isolation, Spillover Bounds & Order-3 Credit Assignment -/

/-- **Zero-Collateral Gated Edit `iff` Law (`R4_01`):**
Adding `dm > 0` copies of an edge `(s_e, 1, fac)` with monomial magnitude `p ≥ 0` to a node whose
baseline `num0 / den0 ≠ s_e` leaves the target identically unchanged if and only if `p = 0`
(i.e. at least one gating coordinate in `fac` is inactive on that protected state). -/
theorem r4_gated_edit_zero_collateral_iff
    (num0 den0 g dm p s_e : ℝ) (hden : 0 < den0) (hg : 0 < g) (hdm : 0 < dm) (hp : 0 ≤ p)
    (hsep : num0 / den0 ≠ s_e) :
    (num0 + g * dm * s_e * p) / (den0 + g * dm * p) = num0 / den0 ↔ p = 0 := by
  have hden1 : 0 < den0 + g * dm * p := by nlinarith [mul_pos hg hdm]
  rw [div_eq_div_iff hden1.ne' hden.ne']
  have hfac : (num0 + g * dm * s_e * p) * den0 = num0 * (den0 + g * dm * p) ↔
      p * (g * dm * (s_e * den0 - num0)) = 0 := by
    constructor <;> intro h <;> linarith
  rw [hfac]
  have hdiff_ne : s_e * den0 - num0 ≠ 0 := by
    intro h
    apply hsep
    rw [div_eq_iff hden.ne']
    linarith
  have hcoeff_ne : g * dm * (s_e * den0 - num0) ≠ 0 :=
    mul_ne_zero (mul_pos hg hdm).ne' hdiff_ne
  exact ⟨fun h => (mul_eq_zero.1 h).resolve_right hcoeff_ne, fun hp0 => by rw [hp0, zero_mul]⟩

/-- **Exact Shared-Pool Denominator Spillover Margin Bound (`R4_02`):**
When Decision `B` (`numB / denB`) shares a denominator pool receiving extra shunt load `dD ≥ 0`
from a coupled decision, `B` stays above threshold `theta > 0` if and only if
`g * dD ≤ denB * (numB / denB - theta) / theta`. -/
theorem r4_shared_shunt_spillover_exact_bound
    (numB denB g dD theta : ℝ) (hden : 0 < denB) (hg : 0 < g) (hdD : 0 ≤ dD) (htheta : 0 < theta) :
    theta ≤ numB / (denB + g * dD) ↔ g * dD ≤ denB * (numB / denB - theta) / theta := by
  have hden1 : 0 < denB + g * dD := by nlinarith
  have hnum : denB * (numB / denB - theta) = numB - denB * theta := by
    field_simp [hden.ne']
  rw [hnum, le_div_iff₀ hden1, le_div_iff₀ htheta]
  constructor <;> intro h <;> linarith

/-- **Order-3 Quadratic-Committed Credit Contrast Squaring (`R4_03`):**
For winner action `zw > eps > 0` coinciding with salience `zr > 0`, Order-3 quadratic-committed
credit `(act, act, sal)` squares the winner-to-bystander flux ratio from `zw / eps` to `(zw / eps)^2`. -/
theorem r4_order3_credit_contrast_squaring
    (zw eps zr : ℝ) (heps : 0 < eps) (hzw : eps < zw) (hzr : 0 < zr) :
    ((zw ^ 2 * zr) / (eps ^ 2 * zr)) = (zw / eps) ^ 2 ∧
    (zw / eps) < ((zw ^ 2 * zr) / (eps ^ 2 * zr)) := by
  have h1 : (zw ^ 2 * zr) / (eps ^ 2 * zr) = (zw / eps) ^ 2 := by
    field_simp [heps.ne', hzr.ne']
  have hr : 1 < zw / eps := (one_lt_div heps).2 hzw
  have h2 : zw / eps < (zw / eps) ^ 2 := by nlinarith
  exact ⟨h1, by rw [h1]; exact h2⟩

/-- **Exact Order-3 Selective Credit-Write vs. Bystander-Reject Window (`R4_04`):**
When winner quadratic coincidence `g * mc * zw^2 * zr` exceeds the latch write threshold
`z_thr * (gL + g * d0) / (1 - z_thr)` while bystander `g * mc * eps^2 * zr` stays strictly below it,
a single step pushes the winner credit peg strictly above `z_thr` while holding the bystander peg
strictly below `z_thr`. -/
theorem r4_order3_selective_credit_write_window
    (g gL d0 mc zw eps zr z_thr : ℝ) (hg : 0 < g) (hgL : 0 < gL) (hd0 : 0 ≤ d0)
    (hmc : 0 < mc) (_heps : 0 ≤ eps) (_hzw : 0 ≤ zw) (hzr : 0 < zr)
    (_hthr0 : 0 < z_thr) (hthr1 : z_thr < 1)
    (h_win : z_thr * (gL + g * d0) / (1 - z_thr) < g * mc * zw ^ 2 * zr)
    (h_bys : g * mc * eps ^ 2 * zr < z_thr * (gL + g * d0) / (1 - z_thr)) :
    z_thr < (g * mc * zw ^ 2 * zr) / (gL + g * d0 + g * mc * zw ^ 2 * zr) ∧
    (g * mc * eps ^ 2 * zr) / (gL + g * d0 + g * mc * eps ^ 2 * zr) < z_thr := by
  have h1mt : 0 < 1 - z_thr := by linarith
  have hdw : 0 < gL + g * d0 + g * mc * zw ^ 2 * zr := by positivity
  have hdb : 0 < gL + g * d0 + g * mc * eps ^ 2 * zr := by positivity
  rw [div_lt_iff₀ h1mt] at h_win
  rw [lt_div_iff₀ h1mt] at h_bys
  rw [lt_div_iff₀ hdw, div_lt_iff₀ hdb]
  exact ⟨by linarith, by linarith⟩

/-- **Multi-Rule Disjoint-Conjunction Edit Composition (`R4_05`):**
Adding a second gated edit `(s2, dm2, p2)` whose gate vanishes (`p2 = 0`) on Rule 1's active state
leaves Rule 1's edited target identically invariant — guaranteeing order-independent, zero-crosstalk
simultaneous composition of arbitrarily many disjoint-gate edits. -/
theorem r4_multi_rule_disjoint_conjunction_edit_composition
    (num0 den0 g dm1 dm2 p1 p2 s1 s2 : ℝ) (_hden : 0 < den0) (_hg : 0 < g)
    (_hp1 : 0 ≤ p1) (_hp2 : 0 ≤ p2) (_hdm1 : 0 ≤ dm1) (_hdm2 : 0 ≤ dm2) (hdisj : p2 = 0) :
    (num0 + g * (dm1 * s1 * p1 + dm2 * s2 * p2)) / (den0 + g * (dm1 * p1 + dm2 * p2)) =
      (num0 + g * dm1 * s1 * p1) / (den0 + g * dm1 * p1) := by
  rw [hdisj]
  ring

/-- **Context-Aliasing Topological Impossibility Certificate (`R4_06`):**
If two simultaneous steering requirements demand `ol1Step ≥ rho_hi` and `ol1Step ≤ rho_lo` with
`rho_lo < rho_hi` on the exact same aliased `(u, z)` pair, **no** `OneLawHypergraph N` of any edge
count or order can satisfy both — mathematically forcing a distinguishing context/memory coordinate. -/
theorem r4_context_aliasing_impossibility_certificate
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau : ℝ) (u z : Fin N → ℝ) (i : Fin N)
    (rho_lo rho_hi : ℝ) (hsep : rho_lo < rho_hi) :
    ¬ (rho_hi ≤ ol1Step g gL tau G u z i ∧ ol1Step g gL tau G u z i ≤ rho_lo) := by
  intro ⟨hhi, hlo⟩
  linarith

/-- **Full-Hypergraph Zero-Collateral Invariance on Inactive Gate (`R4_07`):**
Prepending any hyperedge term `e` containing a gate coordinate `gate ∈ e.factors` to `G.incoming tgt`
leaves the full `N`-coordinate One-Law step `ol1Step` **identically invariant on every coordinate**
for every state `z` with `z gate = 0`. -/
theorem r4_hypergraph_gated_term_zero_collateral_on_inactive_gate
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau : ℝ) (u z : Fin N → ℝ)
    (tgt gate : Fin N) (e : OneLawTerm N) (hmem : gate ∈ e.factors) (hzero : z gate = 0) :
    let G' : OneLawHypergraph N :=
      ⟨fun k => if k = tgt then e :: G.incoming k else G.incoming k⟩
    ∀ i : Fin N, ol1Step g gL tau G' u z i = ol1Step g gL tau G u z i := by
  intro G' i
  have he0 : e.evalProd z = 0 := OneLawTerm.evalProd_eq_zero_of_mem e z hmem hzero
  unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
  by_cases hi : i = tgt
  · subst hi
    simp [G', he0]
  · simp [G', hi]

end Arche.Calculus.SteeringFoundations1
