import Mathlib
import Arche.Calculus.SteeringFoundations1
import Arche.Calculus.CausalEmergenceAndReadout

/-!
# One-Law Steering Foundations — Part 2 (`Rungs 5–8+`: Multi-Hop Credit Inversion, Mixed-Rate Dynamics & Robustness)

Machine-checked, `0 sorry`, `0` warning formalization (`[propext, Classical.choice, Quot.sound]`)
continuing `AtlasTheory.OrganismDynamics.OneLawSteeringFoundations` (`Rungs 0–4`, 42 theorems) into:
- **Rung 5 (`N = 4..32`):** Single-hop `m ≤ M_max` capacity walls, exact 2-hop linear & quadratic
  upstream preimage inversion, the **Linear-Wire No-Free-Lunch Ratio (`X_up = (den_r / g_L) X_down`)**,
  the **Quadratic Upstream Amplification `iff` (`X_up < X_down ↔ den_r / g_L - 1 < z_r / z_r*`)**,
  serial 2-hop multiplicative attenuation, and full-hypergraph downstream collateral cone invariance.

All theorems rest solely on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace Arche.Calculus.SteeringFoundations2

open Arche.Core
open Arche.Calculus.PositiveConeAndPreimage
open Arche.Calculus.SteeringFoundations1
open Arche.Calculus.CausalEmergenceAndReadout

/-! ## §1. Rung 5 (`N = 4..32`): Capacity Walls, Multi-Hop Credit Inversion & Collateral Cone Invariance -/

/-- **Exact Single-Hop `m ≤ M_max` Pure-Shunt Capacity Ceiling (`R5_01`):**
No single pure-shunt edge `(0, dm, fac)` with `0 ≤ dm ≤ Mmax` and active monomial `p > 0` can pull
`num0 / (den0 + g * dm * p)` down to `≤ rho` if and only if `g * Mmax * p * rho < num0 - rho * den0`. -/
theorem r5_single_hop_shunt_capacity_wall
    (g num0 den0 Mmax p rho : ℝ) (hg : 0 < g) (hden : 0 < den0) (hM : 0 ≤ Mmax)
    (hp : 0 < p) (hrho0 : 0 < rho) :
    (∀ dm : ℝ, 0 ≤ dm → dm ≤ Mmax → rho < num0 / (den0 + g * dm * p)) ↔
      g * Mmax * p * rho < num0 - rho * den0 := by
  constructor
  · intro hall
    have hM_lt := hall Mmax hM le_rfl
    have hdM : 0 < den0 + g * Mmax * p := by nlinarith [mul_pos hg hp]
    rw [lt_div_iff₀ hdM] at hM_lt
    linarith
  · intro hwall dm hdm0 hdmM
    have hdm_den : 0 < den0 + g * dm * p := by nlinarith [mul_pos hg hp]
    rw [lt_div_iff₀ hdm_den]
    have hmono : g * dm * p * rho ≤ g * Mmax * p * rho := by
      have hgpr : 0 < g * p * rho := mul_pos (mul_pos hg hp) hrho0
      nlinarith
    linarith

/-- **Exact 2-Hop Linear Upstream Relay Preimage Target (`R5_02`):**
On a linear relay-to-output wire `g * mout * zr`, output target `y_o(zr) ≤ rho` holds if and only if
the upstream relay obeys `zr ≤ (rho * (gL + g * Do)) / (g * mout * (1 - rho))`. -/
theorem r5_two_hop_linear_upstream_preimage_iff
    (g gL mout Do zr rho : ℝ) (hg : 0 < g) (hgL : 0 < gL) (hm : 0 < mout)
    (hDo : 0 ≤ Do) (hzr : 0 ≤ zr) (_hrho0 : 0 < rho) (hrho1 : rho < 1) :
    (g * mout * zr) / (gL + g * (mout * zr + Do)) ≤ rho ↔
      zr ≤ (rho * (gL + g * Do)) / (g * mout * (1 - rho)) := by
  have hgm : 0 < g * mout := mul_pos hg hm
  have hden : 0 < gL + g * (mout * zr + Do) := by nlinarith
  have h1mr : 0 < 1 - rho := by linarith
  have hgm1 : 0 < g * mout * (1 - rho) := mul_pos hgm h1mr
  rw [div_le_iff₀ hden, le_div_iff₀ hgm1]
  constructor <;> intro h <;> linarith

/-- **Linear-Wire 2-Hop Shunt Flux No-Free-Lunch Identity (`R5_03`):**
For a linear (`k = 1`) relay-to-output wire (`Do = 0`), the required upstream shunt flux `Xup` at the
relay equals `(denr / gL) * Xdown` identically. Because `denr > gL`, moving a pure shunt upstream
across a linear wire never reduces raw flux by itself — upstream savings require nonlinearity (`k ≥ 2`)
or larger upstream monomial leverage. -/
theorem r5_linear_two_hop_shunt_flux_no_free_lunch
    (g gL mout numr denr rho : ℝ) (hg : 0 < g) (hgL : 0 < gL) (hm : 0 < mout)
    (hdenr : 0 < denr) (hrho0 : 0 < rho) (hrho1 : rho < 1) :
    let zr := numr / denr
    let zrStar := (rho * gL) / (g * mout * (1 - rho))
    let Xdown := (g * mout * zr - rho * (gL + g * mout * zr)) / rho
    let Xup := (numr - zrStar * denr) / zrStar
    Xup = (denr / gL) * Xdown := by
  dsimp only
  have h1mr : 0 < 1 - rho := by linarith
  field_simp [hg.ne', hgL.ne', hm.ne', hdenr.ne', hrho0.ne', h1mr.ne']
  ring

/-- **Quadratic 2-Hop Upstream Amplification `iff` Law (`R5_04`):**
When the output reads relay `r` quadratically (`g * mout * zr^2`), an upstream shunt at `r` requires
strictly less shunt flux than a direct downstream shunt at the output (`Xup < Xdown`) if and only if
the required attenuation factor exceeds `denr / gL - 1`, i.e. `denr / gL - 1 < zr / zrStar`. -/
theorem r5_quadratic_two_hop_upstream_amplification_iff
    (g gL mout denr zr zrStar rho : ℝ) (hg : 0 < g) (hgL : 0 < gL) (hm : 0 < mout)
    (_hdenr : 0 < denr) (hzrStar : 0 < zrStar) (hzr_gt : zrStar < zr)
    (hrho0 : 0 < rho) (hrho1 : rho < 1)
    (hroot : zrStar ^ 2 = (rho * gL) / (g * mout * (1 - rho))) :
    let Xdown := (g * mout * zr ^ 2 - rho * (gL + g * mout * zr ^ 2)) / rho
    let Xup := denr * (zr / zrStar - 1)
    Xup < Xdown ↔ denr / gL - 1 < zr / zrStar := by
  dsimp only
  have h1mr : 0 < 1 - rho := by linarith
  have hgm : 0 < g * mout := mul_pos hg hm
  have hgm_zsq : g * mout * (1 - rho) * zrStar ^ 2 = rho * gL := by
    rw [hroot]
    field_simp [hg.ne', hm.ne', h1mr.ne']
  have hXdown :
      (g * mout * zr ^ 2 - rho * (gL + g * mout * zr ^ 2)) / rho =
        gL * (zr / zrStar - 1) * (zr / zrStar + 1) := by
    have hsq_ne : zrStar ^ 2 ≠ 0 := (sq_pos_of_pos hzrStar).ne'
    have hnum_eq :
        (g * mout * zr ^ 2 - rho * (gL + g * mout * zr ^ 2)) * zrStar ^ 2 =
          rho * gL * (zr ^ 2 - zrStar ^ 2) := by
      have h1 : g * mout * zr ^ 2 - rho * (gL + g * mout * zr ^ 2) =
          g * mout * (1 - rho) * zr ^ 2 - rho * gL := by ring
      rw [h1]
      calc (g * mout * (1 - rho) * zr ^ 2 - rho * gL) * zrStar ^ 2
          = (g * mout * (1 - rho) * zrStar ^ 2) * zr ^ 2 - rho * gL * zrStar ^ 2 := by ring
        _ = (rho * gL) * zr ^ 2 - rho * gL * zrStar ^ 2 := by rw [hgm_zsq]
        _ = rho * gL * (zr ^ 2 - zrStar ^ 2) := by ring
    have hdiv :
        (g * mout * zr ^ 2 - rho * (gL + g * mout * zr ^ 2)) / rho =
          gL * (zr ^ 2 - zrStar ^ 2) / zrStar ^ 2 := by
      rw [div_eq_div_iff hrho0.ne' hsq_ne]
      linarith
    rw [hdiv]
    field_simp [hzrStar.ne']
    ring
  rw [hXdown]
  have hrat_pos : 0 < zr / zrStar - 1 := by
    have : 1 < zr / zrStar := (one_lt_div hzrStar).2 hzr_gt
    linarith
  constructor
  · intro hlt
    have h1 : denr < gL * (zr / zrStar + 1) := by
      have hfac : (gL * (zr / zrStar + 1) - denr) * (zr / zrStar - 1) > 0 := by linarith
      nlinarith
    have h2 : denr / gL < zr / zrStar + 1 := (div_lt_iff₀ hgL).2 (by linarith)
    linarith
  · intro hlt
    have h1 : denr < gL * (zr / zrStar + 1) := by
      have h2 : denr / gL < zr / zrStar + 1 := by linarith
      have := (div_lt_iff₀ hgL).1 h2
      linarith
    nlinarith

/-- **Serial 2-Hop Shunting Strictly Beats Single-Hop Ceiling (`R5_05`):**
Adding any positive upstream shunt `X1 > 0` at relay `r` strictly lowers the downstream output below
any single-hop downstream shunt `X2 ≥ 0` alone, enabling multiplicative capacity breakthrough when
`Mmax = 8` caps each individual edge. -/
theorem r5_serial_two_hop_shunt_strictly_beats_single_hop
    (g gL mout numr denr X1 X2 : ℝ) (hg : 0 < g) (hgL : 0 < gL) (hm : 0 < mout)
    (hnumr : 0 < numr) (hdenr : 0 < denr) (hX1 : 0 < X1) (hX2 : 0 ≤ X2) :
    let zr0 := numr / denr
    let zr1 := numr / (denr + X1)
    (g * mout * zr1) / (gL + g * mout * zr1 + X2) <
      (g * mout * zr0) / (gL + g * mout * zr0 + X2) := by
  dsimp only
  have hdenr1 : 0 < denr + X1 := by linarith
  have hzr1_pos : 0 < numr / (denr + X1) := div_pos hnumr hdenr1
  have hzr0_pos : 0 < numr / denr := div_pos hnumr hdenr
  have hzr_lt : numr / (denr + X1) < numr / denr :=
    div_lt_div_of_pos_left hnumr hdenr (by linarith)
  have hgm : 0 < g * mout := mul_pos hg hm
  have hd1 : 0 < gL + g * mout * (numr / (denr + X1)) + X2 := by nlinarith
  have hd0 : 0 < gL + g * mout * (numr / denr) + X2 := by nlinarith
  rw [div_lt_div_iff₀ hd1 hd0]
  have hgap : 0 < g * mout * (numr / denr - numr / (denr + X1)) * (gL + X2) :=
    mul_pos (mul_pos hgm (by linarith)) (by linarith)
  linarith

/-- **Exact 2-Hop Quadratic Upstream Relay Preimage Target (`R5_06`):**
On a quadratic relay-to-output wire `g * mout * zr^2`, output target `y_o(zr) ≤ rho` holds if and
only if `zr^2 ≤ (rho * (gL + g * Do)) / (g * mout * (1 - rho))`. -/
theorem r5_two_hop_quadratic_preimage_iff
    (g gL mout Do zr rho : ℝ) (hg : 0 < g) (hgL : 0 < gL) (hm : 0 < mout)
    (hDo : 0 ≤ Do) (_hzr : 0 ≤ zr) (_hrho0 : 0 < rho) (hrho1 : rho < 1) :
    (g * mout * zr ^ 2) / (gL + g * (mout * zr ^ 2 + Do)) ≤ rho ↔
      zr ^ 2 ≤ (rho * (gL + g * Do)) / (g * mout * (1 - rho)) := by
  have hgm : 0 < g * mout := mul_pos hg hm
  have hden : 0 < gL + g * (mout * zr ^ 2 + Do) := by nlinarith [sq_nonneg zr]
  have h1mr : 0 < 1 - rho := by linarith
  have hgm1 : 0 < g * mout * (1 - rho) := mul_pos hgm h1mr
  rw [div_le_iff₀ hden, le_div_iff₀ hgm1]
  constructor <;> intro h <;> linarith

/-- **Full-Hypergraph Downstream Collateral Cone Invariance (`R5_07`):**
Any two states `z1, z2` that agree on every factor coordinate referenced by `G.incoming d` produce
the **exact same** One-Law next state `ol1Step g gL tau G u z1 d = ol1Step g gL tau G u z2 d` on
coordinate `d`, guaranteeing exact `0.0` collateral outside the causal reach of an upstream edit. -/
theorem r5_downstream_collateral_cone_invariance
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau : ℝ) (u z1 z2 : Fin N → ℝ) (d : Fin N)
    (hagree : ∀ e ∈ G.incoming d, ∀ j ∈ e.factors, z1 j = z2 j) :
    ol1Step g gL tau G u z1 d = ol1Step g gL tau G u z2 d := by
  unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
  have hs :
      ((G.incoming d).map fun e => e.sign.toReal * (e.mult : ℝ) * e.evalProd z1) =
        ((G.incoming d).map fun e => e.sign.toReal * (e.mult : ℝ) * e.evalProd z2) := by
    apply List.map_congr_left
    intro e he
    rw [OneLawTerm.evalProd_congr e (hagree e he)]
  have hd :
      ((G.incoming d).map fun e => (e.mult : ℝ) * |e.evalProd z1|) =
        ((G.incoming d).map fun e => (e.mult : ℝ) * |e.evalProd z2|) := by
    apply List.map_congr_left
    intro e he
    rw [OneLawTerm.evalProd_congr e (hagree e he)]
  rw [hs, hd]

/-! ## §2. Rung 6: Mixed-Rate Leaky Integration (`r ∈ (0, 1]`), Oscillator Damping Boundaries,
Asynchronous Gauss-Seidel Symmetry Breaking & Delay-Line Order Preservation -/

/-- **Leaky Fixed-Point & Drift-Sign Rate Invariance (`R6_01`):**
For every leaky integration rate `r > 0`, `z' = (1 - r) * z + r * Fz` has the exact same fixed
points (`z' = z ↔ Fz = z`) and exact same drift sign (`z < z' ↔ z < Fz`, `z' < z ↔ Fz < z`) as the
synchronous `r = 1` map — making every fixed-point boundary (`R0_06`, `R0_07`, `R1_07`, `R3_05`)
100% rate-invariant. -/
theorem r6_leaky_fixed_point_and_drift_sign_rate_invariance
    (r z Fz : ℝ) (hr0 : 0 < r) :
    (((1 - r) * z + r * Fz = z) ↔ Fz = z) ∧
    ((z < (1 - r) * z + r * Fz) ↔ z < Fz) ∧
    (((1 - r) * z + r * Fz < z) ↔ Fz < z) := by
  have hid : (1 - r) * z + r * Fz - z = r * (Fz - z) := by ring
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      have h0 : r * (Fz - z) = 0 := by linarith
      have hsub : Fz - z = 0 := (mul_eq_zero.1 h0).resolve_left hr0.ne'
      linarith
    · intro h
      rw [h]; ring
  · constructor
    · intro h
      have hpos : 0 < r * (Fz - z) := by linarith
      nlinarith
    · intro h
      have hpos : 0 < r * (Fz - z) := mul_pos hr0 (by linarith)
      linarith
  · constructor
    · intro h
      have hneg : r * (Fz - z) < 0 := by linarith
      nlinarith
    · intro h
      have hneg : r * (Fz - z) < 0 := mul_neg_of_pos_of_neg hr0 (by linarith)
      linarith

/-- **Leaky Unit-Box & Monotonicity Preservation (`R6_02`):**
For any `r ∈ (0, 1]`, convex leaky mixing `(1 - r) * z + r * F(z)` preserves the strict open unit
box `(-1, 1)` and preserves order-monotonicity of `F`. -/
theorem r6_leaky_invariant_box_and_monotone_preservation
    (r z1 z2 F1 F2 : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (|z1| < 1 → |F1| < 1 → |(1 - r) * z1 + r * F1| < 1) ∧
    (z1 ≤ z2 → F1 ≤ F2 → (1 - r) * z1 + r * F1 ≤ (1 - r) * z2 + r * F2) := by
  have h1mr : 0 ≤ 1 - r := by linarith
  constructor
  · intro hz hF
    rw [abs_lt] at hz hF ⊢
    constructor <;> nlinarith
  · intro hz hF
    nlinarith

/-- **Leaky `k = 1, s = -1` Oscillator Exact Global Damping Wall (`R6_03`):**
Whenever `r ≤ (2 * gL) / (gL + g * m)`, the leaky negative-feedback single node contracts strictly
toward `0` (`|z'| < |z|`) for **every** nonzero `z ∈ ℝ`. -/
theorem r6_leaky_k1_neg_global_damping_wall
    (g gL m r z : ℝ) (hg : 0 < g) (hgL : 0 < gL) (hm : 0 < m)
    (hr0 : 0 < r) (_hr1 : r ≤ 1) (hdamp : r ≤ (2 * gL) / (gL + g * m)) (hz : z ≠ 0) :
    |(1 - r) * z + r * ((-g * m * z) / (gL + g * m * |z|))| < |z| := by
  have hgm : 0 < g * m := mul_pos hg hm
  have haz : 0 < |z| := abs_pos.2 hz
  have hden : 0 < gL + g * m * |z| := by nlinarith
  have hfac : (1 - r) * z + r * ((-g * m * z) / (gL + g * m * |z|)) =
      z * (1 - r - (r * g * m) / (gL + g * m * |z|)) := by ring
  rw [hfac, abs_mul]
  suffices hmul : |1 - r - (r * g * m) / (gL + g * m * |z|)| < 1 by
    calc |z| * |1 - r - (r * g * m) / (gL + g * m * |z|)| < |z| * 1 :=
          mul_lt_mul_of_pos_left hmul haz
      _ = |z| := mul_one |z|
  rw [abs_lt]
  have hterm_pos : 0 < (r * g * m) / (gL + g * m * |z|) :=
    div_pos (mul_pos (mul_pos hr0 hg) hm) hden
  constructor
  · have hlt_lin : (r * g * m) / (gL + g * m * |z|) < (r * g * m) / gL :=
      div_lt_div_of_pos_left (mul_pos (mul_pos hr0 hg) hm) hgL (by nlinarith)
    have hsum_pos : 0 < gL + g * m := by linarith
    have hmul_damp : r * (gL + g * m) ≤ 2 * gL := (le_div_iff₀ hsum_pos).1 hdamp
    have hlin_le : (r * g * m) / gL ≤ 2 - r := by
      rw [div_le_iff₀ hgL]
      linarith
    linarith
  · linarith

/-- **Leaky `k = 1, s = -1` Exact Supercritical Period-2 Limit-Cycle Amplitude (`R6_04`):**
Whenever `r > (2 * gL) / (gL + g * m)`, the leaky negative-feedback single node admits an exact
closed-form Period-2 oscillation `±s(r)` with `s(r) = (r (g m + gL) - 2 gL) / ((2 - r) g m) ∈ (0, 1)`,
recovering `R0_05` identically at `r = 1`. -/
theorem r6_leaky_k1_neg_exact_period2_amplitude
    (g gL m r : ℝ) (hg : 0 < g) (hgL : 0 < gL) (hm : 0 < m)
    (hr0 : 0 < r) (hr1 : r ≤ 1) (hosc : (2 * gL) / (gL + g * m) < r) :
    let s := (r * (g * m + gL) - 2 * gL) / ((2 - r) * g * m)
    0 < s ∧ s < 1 ∧ (1 - r) * s + r * ((-g * m * s) / (gL + g * m * |s|)) = -s := by
  intro s
  have hgm : 0 < g * m := mul_pos hg hm
  have hsum_pos : 0 < gL + g * m := by linarith
  have h2mr : 0 < 2 - r := by linarith
  have hden_s : 0 < (2 - r) * g * m := by nlinarith
  have hnum_pos : 0 < r * (g * m + gL) - 2 * gL := by
    have := (div_lt_iff₀ hsum_pos).1 hosc
    linarith
  have hs_pos : 0 < s := div_pos hnum_pos hden_s
  have hs_lt1 : s < 1 := by
    dsimp only [s]
    rw [div_lt_one hden_s]
    nlinarith
  have hden_eq : gL + g * m * s = (r * g * m) / (2 - r) := by
    dsimp only [s]
    field_simp [hg.ne', hm.ne', h2mr.ne']
    ring
  refine ⟨hs_pos, hs_lt1, ?_⟩
  rw [abs_of_pos hs_pos, hden_eq]
  have hrgm_ne : r * g * m ≠ 0 := (mul_pos (mul_pos hr0 hg) hm).ne'
  have hterm : r * ((-g * m * s) / ((r * g * m) / (2 - r))) = -(2 - r) * s := by
    field_simp [hrgm_ne, h2mr.ne']
  rw [hterm]
  ring

/-- **Negative 3-Cycle Discrete Hopf / Neimark-Sacker Rate Boundary (`R6_05`):**
For linearized loop gain `a = g m / gL > 0` and leaky rate `r > 0`, the complex Hopf eigenvalue
modulus squared `|λ_Hopf(r, a)|^2` satisfies:
1. Exact polynomial identity `1 + r (a - 2) + r^2 (a^2 - a + 1)`;
2. Unconditional instability (`|λ_Hopf|^2 > 1`) for ALL `r > 0` whenever `a ≥ 2`;
3. For `a < 2`, strict damping (`|λ_Hopf|^2 < 1`) if and only if `r < (2 - a) / (a^2 - a + 1)`. -/
theorem r6_leaky_neg_three_cycle_hopf_boundary
    (r a : ℝ) (hr0 : 0 < r) (_ha0 : 0 < a) :
    let lamSq := (1 - r + r * a / 2) ^ 2 + (3 / 4) * (r * a) ^ 2
    lamSq = 1 + r * (a - 2) + r ^ 2 * (a ^ 2 - a + 1) ∧
    (2 ≤ a → 1 < lamSq) ∧
    (a < 2 → (lamSq < 1 ↔ r < (2 - a) / (a ^ 2 - a + 1))) := by
  intro lamSq
  have heq : lamSq = 1 + r * (a - 2) + r ^ 2 * (a ^ 2 - a + 1) := by
    dsimp only [lamSq]; ring
  have hq_pos : 0 < a ^ 2 - a + 1 := by nlinarith [sq_nonneg (a - 1 / 2)]
  refine ⟨heq, ?_, ?_⟩
  · intro ha2
    rw [heq]
    have h1 : 0 ≤ r * (a - 2) := mul_nonneg hr0.le (by linarith)
    have h2 : 0 < r ^ 2 * (a ^ 2 - a + 1) := mul_pos (sq_pos_of_pos hr0) hq_pos
    linarith
  · intro ha_lt2
    rw [heq, lt_div_iff₀ hq_pos]
    constructor
    · intro hlt
      have hfac : r * (r * (a ^ 2 - a + 1) - (2 - a)) < 0 := by linarith
      nlinarith
    · intro hlt
      have hfac : r * (r * (a ^ 2 - a + 1) - (2 - a)) < 0 := mul_neg_of_pos_of_neg hr0 (by linarith)
      linarith

/-- **Asynchronous Gauss-Seidel Breaks WTA Diagonal Symmetry in 1 Sweep (`R6_06`):**
On a symmetric 2-node WTA initialized on the exact diagonal `(z0, z0)` where synchronous Jacobi
preserves `z1 = z2` forever, updating Node 1 first to `z1 > z0` forces Node 2's Gauss-Seidel update
`z2_gs` to satisfy `z2_gs < z1` strictly in a single sweep. -/
theorem r6_async_gauss_seidel_breaks_wta_diagonal_symmetry
    (g gL ms mc u z0 : ℝ) (hg : 0 < g) (hgL : 0 < gL) (hms : 0 < ms) (hmc : 0 < mc)
    (hu : 0 ≤ u) (hz0 : 0 < z0) :
    let z1 := (u + g * ms * z0 ^ 2) / (gL + u + g * (ms * z0 ^ 2 + mc * z0))
    let z2_gs := (u + g * ms * z0 ^ 2) / (gL + u + g * (ms * z0 ^ 2 + mc * z1))
    z0 < z1 → z2_gs < z1 := by
  dsimp only
  intro hclimb
  have hnum : 0 < u + g * ms * z0 ^ 2 := by nlinarith [mul_pos hg hms, sq_pos_of_pos hz0]
  have hd1 : 0 < gL + u + g * (ms * z0 ^ 2 + mc * z0) := by
    nlinarith [mul_pos hg hms, mul_pos hg hmc, sq_pos_of_pos hz0]
  have hd_lt : gL + u + g * (ms * z0 ^ 2 + mc * z0) <
      gL + u + g * (ms * z0 ^ 2 + mc * ((u + g * ms * z0 ^ 2) / (gL + u + g * (ms * z0 ^ 2 + mc * z0)))) := by
    have : 0 < g * mc * (((u + g * ms * z0 ^ 2) / (gL + u + g * (ms * z0 ^ 2 + mc * z0))) - z0) :=
      mul_pos (mul_pos hg hmc) (by linarith)
    linarith
  exact div_lt_div_of_pos_left hnum hd1 hd_lt

/-- **Delay-Line Strict Order Preservation Across Arbitrary Hops (`R6_07`):**
For any `L`-hop linear One-Law delay chain `T(x) = g m x / (gL + g m x)` (`g, gL, m > 0`),
strict positivity and strict winner-over-bystander ordering (`0 < eps < w`) are preserved at every
delay tap `L : ℕ`. -/
theorem r6_delay_line_strict_order_preservation
    (g gL m : ℝ) (hg : 0 < g) (hgL : 0 < gL) (hm : 0 < m) :
    let T : ℝ → ℝ := fun x => (g * m * x) / (gL + g * m * x)
    ∀ (L : ℕ) (eps w : ℝ), 0 < eps → eps < w → 0 < T^[L] eps ∧ T^[L] eps < T^[L] w := by
  intro T L
  have hgm : 0 < g * m := mul_pos hg hm
  have hT_pos : ∀ x, 0 < x → 0 < T x := fun x hx =>
    div_pos (mul_pos hgm hx) (by nlinarith)
  have hT_mono : ∀ x y, 0 < x → x < y → T x < T y := by
    intro x y hx hxy
    have hy : 0 < y := lt_trans hx hxy
    have hdx : 0 < gL + g * m * x := by nlinarith
    have hdy : 0 < gL + g * m * y := by nlinarith
    dsimp only [T]
    rw [div_lt_div_iff₀ hdx hdy]
    have hgap : 0 < g * m * (y - x) * gL := mul_pos (mul_pos hgm (by linarith)) hgL
    linarith
  induction L with
  | zero =>
    intro eps w heps hlt
    exact ⟨heps, hlt⟩
  | succ k ih =>
    intro eps w heps hlt
    obtain ⟨hpos_k, hlt_k⟩ := ih eps w heps hlt
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ⟨hT_pos _ hpos_k, hT_mono _ _ hpos_k hlt_k⟩

/-! ## §3. Rung 7: Perturbation Robustness, Lipschitz / Contraction Tubes & Integer Quantization Margins

Note on pre-work collision (`rung7/COLLISION.md`): `R7_03` (`shrinkTau` 1-Lipschitz non-expansiveness)
was closed by the existing owned lemma `theia_shrinkTau_lipschitz` in
`AtlasTheory.OrganismDynamics.OneLawCausalEmergenceAndReadout`, which is directly imported and
composed below without duplication. -/

/-- **Positive-Cone Input Lipschitz & Divisive Shunt Contraction (`R7_01`):**
On the positive cone (`0 ≤ S ≤ D`, `u1, u2 ≥ 0`), the pre-shrinkage divisive map is globally
`1 / (gL + g * D)`-Lipschitz in `u`, strictly contracting input sensitivity as denominator load `D`
increases (and universally bounded by `1 / gL`). -/
theorem r7_positive_cone_input_lipschitz_and_shunt_contraction
    (g gL S D u1 u2 : ℝ) (hg : 0 ≤ g) (hgL : 0 < gL) (hS0 : 0 ≤ S) (hSD : S ≤ D)
    (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) :
    |(u2 + g * S) / (gL + u2 + g * D) - (u1 + g * S) / (gL + u1 + g * D)| ≤
      (1 / (gL + g * D)) * |u2 - u1| ∧
    (1 / (gL + g * D)) * |u2 - u1| ≤ (1 / gL) * |u2 - u1| := by
  have hD : 0 ≤ D := le_trans hS0 hSD
  have hd0 : 0 < gL + g * D := by nlinarith
  have hd1 : 0 < gL + u1 + g * D := by linarith
  have hd2 : 0 < gL + u2 + g * D := by linarith
  have hnum_pos : 0 < gL + g * (D - S) := by nlinarith
  have hdiff : (u2 + g * S) / (gL + u2 + g * D) - (u1 + g * S) / (gL + u1 + g * D) =
      ((u2 - u1) * (gL + g * (D - S))) / ((gL + u2 + g * D) * (gL + u1 + g * D)) := by
    rw [div_sub_div _ _ hd2.ne' hd1.ne']
    congr 1
    ring
  constructor
  · rw [hdiff, abs_div, abs_mul, abs_of_pos hnum_pos, abs_of_pos (mul_pos hd2 hd1)]
    have hcoeff : (gL + g * (D - S)) / ((gL + u2 + g * D) * (gL + u1 + g * D)) ≤
        1 / (gL + g * D) := by
      rw [div_le_div_iff₀ (mul_pos hd2 hd1) hd0]
      have h1 : gL + g * (D - S) ≤ gL + g * D := by nlinarith
      have h2 : (gL + g * D) * (gL + g * D) ≤ (gL + u2 + g * D) * (gL + u1 + g * D) := by nlinarith
      nlinarith
    have hrew : |u2 - u1| * (gL + g * (D - S)) / ((gL + u2 + g * D) * (gL + u1 + g * D)) =
        ((gL + g * (D - S)) / ((gL + u2 + g * D) * (gL + u1 + g * D))) * |u2 - u1| := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)
  · have hle : 1 / (gL + g * D) ≤ 1 / gL :=
      one_div_le_one_div_of_le hgL (by nlinarith)
    exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)

/-- **Global Signed Input Lipschitz Bound (`R7_02`):**
Across ALL real inputs `u1, u2 ∈ ℝ` and all local sums `|S| ≤ D`, the divisive One-Law target is
globally `2 / (gL + g * D)`-Lipschitz in `u`. -/
theorem r7_global_signed_input_lipschitz_bound
    (g gL S D u1 u2 : ℝ) (hg : 0 ≤ g) (hgL : 0 < gL) (hSD : |S| ≤ D) :
    |(u2 + g * S) / (gL + |u2| + g * D) - (u1 + g * S) / (gL + |u1| + g * D)| ≤
      (2 / (gL + g * D)) * |u2 - u1| := by
  have hD : 0 ≤ D := (abs_nonneg S).trans hSD
  have hS_le : S ≤ D := (le_abs_self S).trans hSD
  have hnegS_le : -S ≤ D := (neg_le_abs S).trans hSD
  have hd0 : 0 < gL + g * D := by nlinarith
  have h_pos_side : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      |(b + g * S) / (gL + |b| + g * D) - (a + g * S) / (gL + |a| + g * D)| ≤
        (2 / (gL + g * D)) * |b - a| := by
    intro a b ha hb
    rw [abs_of_nonneg ha, abs_of_nonneg hb]
    have hda : 0 < gL + a + g * D := by linarith
    have hdb : 0 < gL + b + g * D := by linarith
    have hnum_pos : 0 < gL + g * (D - S) := by nlinarith
    have hdiff : (b + g * S) / (gL + b + g * D) - (a + g * S) / (gL + a + g * D) =
        ((b - a) * (gL + g * (D - S))) / ((gL + b + g * D) * (gL + a + g * D)) := by
      rw [div_sub_div _ _ hdb.ne' hda.ne']; congr 1; ring
    rw [hdiff, abs_div, abs_mul, abs_of_pos hnum_pos, abs_of_pos (mul_pos hdb hda)]
    have hcoeff : (gL + g * (D - S)) / ((gL + b + g * D) * (gL + a + g * D)) ≤
        2 / (gL + g * D) := by
      rw [div_le_div_iff₀ (mul_pos hdb hda) hd0]
      have h1 : gL + g * (D - S) ≤ 2 * (gL + g * D) := by nlinarith
      have h2 : (gL + g * D) * (gL + g * D) ≤ (gL + b + g * D) * (gL + a + g * D) := by nlinarith
      nlinarith
    have hrew : |b - a| * (gL + g * (D - S)) / ((gL + b + g * D) * (gL + a + g * D)) =
        ((gL + g * (D - S)) / ((gL + b + g * D) * (gL + a + g * D))) * |b - a| := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)
  have h_neg_side : ∀ a b : ℝ, a ≤ 0 → b ≤ 0 →
      |(b + g * S) / (gL + |b| + g * D) - (a + g * S) / (gL + |a| + g * D)| ≤
        (2 / (gL + g * D)) * |b - a| := by
    intro a b ha hb
    rw [abs_of_nonpos ha, abs_of_nonpos hb]
    have hda : 0 < gL + -a + g * D := by linarith
    have hdb : 0 < gL + -b + g * D := by linarith
    have hnum_pos : 0 < gL + g * (D + S) := by nlinarith
    have hdiff : (b + g * S) / (gL + -b + g * D) - (a + g * S) / (gL + -a + g * D) =
        ((b - a) * (gL + g * (D + S))) / ((gL + -b + g * D) * (gL + -a + g * D)) := by
      rw [div_sub_div _ _ hdb.ne' hda.ne']; congr 1; ring
    rw [hdiff, abs_div, abs_mul, abs_of_pos hnum_pos, abs_of_pos (mul_pos hdb hda)]
    have hcoeff : (gL + g * (D + S)) / ((gL + -b + g * D) * (gL + -a + g * D)) ≤
        2 / (gL + g * D) := by
      rw [div_le_div_iff₀ (mul_pos hdb hda) hd0]
      have h1 : gL + g * (D + S) ≤ 2 * (gL + g * D) := by nlinarith
      have h2 : (gL + g * D) * (gL + g * D) ≤ (gL + -b + g * D) * (gL + -a + g * D) := by nlinarith
      nlinarith
    have hrew : |b - a| * (gL + g * (D + S)) / ((gL + -b + g * D) * (gL + -a + g * D)) =
        ((gL + g * (D + S)) / ((gL + -b + g * D) * (gL + -a + g * D))) * |b - a| := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)
  rcases le_total 0 u1 with hu1_nn | hu1_np
  · rcases le_total 0 u2 with hu2_nn | hu2_np
    · exact h_pos_side u1 u2 hu1_nn hu2_nn
    · calc |(u2 + g * S) / (gL + |u2| + g * D) - (u1 + g * S) / (gL + |u1| + g * D)|
          ≤ |(u2 + g * S) / (gL + |u2| + g * D) - (0 + g * S) / (gL + |0| + g * D)| +
            |(0 + g * S) / (gL + |0| + g * D) - (u1 + g * S) / (gL + |u1| + g * D)| :=
              abs_sub_le _ _ _
        _ ≤ (2 / (gL + g * D)) * |u2 - 0| + (2 / (gL + g * D)) * |0 - u1| :=
              add_le_add (h_neg_side 0 u2 le_rfl hu2_np) (h_pos_side u1 0 hu1_nn le_rfl)
        _ = (2 / (gL + g * D)) * |u2 - u1| := by
              rw [sub_zero, zero_sub, abs_neg, abs_of_nonpos hu2_np, abs_of_nonneg hu1_nn,
                abs_of_nonpos (by linarith : u2 - u1 ≤ 0)]
              ring
  · rcases le_total 0 u2 with hu2_nn | hu2_np
    · calc |(u2 + g * S) / (gL + |u2| + g * D) - (u1 + g * S) / (gL + |u1| + g * D)|
          ≤ |(u2 + g * S) / (gL + |u2| + g * D) - (0 + g * S) / (gL + |0| + g * D)| +
            |(0 + g * S) / (gL + |0| + g * D) - (u1 + g * S) / (gL + |u1| + g * D)| :=
              abs_sub_le _ _ _
        _ ≤ (2 / (gL + g * D)) * |u2 - 0| + (2 / (gL + g * D)) * |0 - u1| :=
              add_le_add (h_pos_side 0 u2 le_rfl hu2_nn) (h_neg_side u1 0 hu1_np le_rfl)
        _ = (2 / (gL + g * D)) * |u2 - u1| := by
              rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg hu2_nn, abs_of_nonpos hu1_np,
                abs_of_nonneg (by linarith : 0 ≤ u2 - u1)]
              ring
    · exact h_neg_side u1 u2 hu1_np hu2_np

/-- **1-Step Decision Margin Robustness Tube (`R7_04`, composing `theia_shrinkTau_lipschitz` + `R7_01`):**
If a positive-cone node clears threshold `theta` by margin `mu ≥ 0`, then **every** perturbed input
`uTilde ≥ 0` within `|uTilde - u| ≤ mu * (gL + g * D)` preserves `z' ≥ theta` (zero decision flip). -/
theorem r7_one_step_decision_margin_robustness_tube
    (g gL tau S D u uTilde theta mu : ℝ) (hg : 0 ≤ g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (hS0 : 0 ≤ S) (hSD : S ≤ D) (hu : 0 ≤ u) (huT : 0 ≤ uTilde) (_hmu : 0 ≤ mu)
    (hmargin : theta + mu ≤ shrinkTau tau ((u + g * S) / (gL + u + g * D)))
    (hpert : |uTilde - u| ≤ mu * (gL + g * D)) :
    theta ≤ shrinkTau tau ((uTilde + g * S) / (gL + uTilde + g * D)) := by
  have hd0 : 0 < gL + g * D := by nlinarith [le_trans hS0 hSD]
  have hsh := theia_shrinkTau_lipschitz tau
    ((uTilde + g * S) / (gL + uTilde + g * D))
    ((u + g * S) / (gL + u + g * D)) htau
  have hlip := (r7_positive_cone_input_lipschitz_and_shunt_contraction g gL S D u uTilde
    hg hgL hS0 hSD hu huT).1
  have hbound : |shrinkTau tau ((uTilde + g * S) / (gL + uTilde + g * D)) -
      shrinkTau tau ((u + g * S) / (gL + u + g * D))| ≤ mu := by
    calc |shrinkTau tau ((uTilde + g * S) / (gL + uTilde + g * D)) -
            shrinkTau tau ((u + g * S) / (gL + u + g * D))|
        ≤ |(uTilde + g * S) / (gL + uTilde + g * D) - (u + g * S) / (gL + u + g * D)| := hsh
      _ ≤ (1 / (gL + g * D)) * |uTilde - u| := hlip
      _ ≤ (1 / (gL + g * D)) * (mu * (gL + g * D)) :=
            mul_le_mul_of_nonneg_left hpert (by positivity)
      _ = mu := by field_simp [hd0.ne']
  have hlow := (abs_le.1 hbound).1
  linarith

/-- **2-Hop Positive-Cone Chain Lipschitz Tube (`R7_05`):**
End-to-end 2-hop perturbation sensitivity across `u ↦ z1 ↦ z2` is bounded by the exact product
`((g * m) / ((gL + g * D1) * (gL + g * D0))) * |u2 - u1|`. -/
theorem r7_two_hop_positive_chain_lipschitz_tube
    (g gL tau m D0 D1 u1 u2 : ℝ) (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (hm : 0 < m) (hD0 : 0 ≤ D0) (hD1 : 0 ≤ D1) (hu1 : 0 ≤ u1) (hu2 : 0 ≤ u2) :
    let z1 := shrinkTau tau (u1 / (gL + u1 + g * D0))
    let z2 := shrinkTau tau (u2 / (gL + u2 + g * D0))
    |shrinkTau tau ((g * m * z2) / (gL + g * m * z2 + g * D1)) -
      shrinkTau tau ((g * m * z1) / (gL + g * m * z1 + g * D1))| ≤
      ((g * m) / ((gL + g * D1) * (gL + g * D0))) * |u2 - u1| := by
  intro z1 z2
  have hgm : 0 < g * m := mul_pos hg hm
  have hd0 : 0 < gL + g * D0 := by nlinarith
  have hd1 : 0 < gL + g * D1 := by nlinarith
  have hz1_nn : 0 ≤ z1 := shrinkTau_nonneg_of_nonneg htau (div_nonneg hu1 (by nlinarith))
  have hz2_nn : 0 ≤ z2 := shrinkTau_nonneg_of_nonneg htau (div_nonneg hu2 (by nlinarith))
  have hstage1 : |z2 - z1| ≤ (1 / (gL + g * D0)) * |u2 - u1| := by
    have hsh1 := theia_shrinkTau_lipschitz tau
      (u2 / (gL + u2 + g * D0)) (u1 / (gL + u1 + g * D0)) htau
    have hlip1 := (r7_positive_cone_input_lipschitz_and_shunt_contraction g gL 0 D0 u1 u2
      hg.le hgL le_rfl hD0 hu1 hu2).1
    simp only [mul_zero, add_zero] at hlip1
    exact le_trans hsh1 hlip1
  have hstage2 :
      |shrinkTau tau ((g * m * z2) / (gL + g * m * z2 + g * D1)) -
        shrinkTau tau ((g * m * z1) / (gL + g * m * z1 + g * D1))| ≤
        ((g * m) / (gL + g * D1)) * |z2 - z1| := by
    have hsh2 := theia_shrinkTau_lipschitz tau
      ((g * m * z2) / (gL + g * m * z2 + g * D1))
      ((g * m * z1) / (gL + g * m * z1 + g * D1)) htau
    have hlip2 := (r7_positive_cone_input_lipschitz_and_shunt_contraction g gL 0 D1
      (g * m * z1) (g * m * z2) hg.le hgL le_rfl hD1
      (mul_nonneg hgm.le hz1_nn) (mul_nonneg hgm.le hz2_nn)).1
    simp only [mul_zero, add_zero] at hlip2
    calc _ ≤ (1 / (gL + g * D1)) * |g * m * z2 - g * m * z1| := le_trans hsh2 hlip2
      _ = ((g * m) / (gL + g * D1)) * |z2 - z1| := by
            have hfac : g * m * z2 - g * m * z1 = (g * m) * (z2 - z1) := by ring
            rw [hfac, abs_mul, abs_of_pos hgm]
            ring
  calc _ ≤ ((g * m) / (gL + g * D1)) * |z2 - z1| := hstage2
    _ ≤ ((g * m) / (gL + g * D1)) * ((1 / (gL + g * D0)) * |u2 - u1|) :=
          mul_le_mul_of_nonneg_left hstage1 (by positivity)
    _ = ((g * m) / ((gL + g * D1) * (gL + g * D0))) * |u2 - u1| := by
          field_simp [hd1.ne', hd0.ne']

/-- **Exact Integer-Shunt Quantization Free-Margin Identity (`R7_06`):**
Rounding continuous shunt multiplicity `rExact` up to integer `dm = rExact + eta` (`eta ≥ 0`) yields
exact non-negative safety margin `rho - y(dm) = (g * eta * p * rho^2) / (num0 + g * eta * p * rho)`
below target ceiling `rho`. -/
theorem r7_integer_shunt_quantization_free_margin_identity
    (g num0 den0 p rho rExact eta : ℝ) (hg : 0 < g) (hnum : 0 < num0) (hden : 0 < den0)
    (hp : 0 < p) (hrho : 0 < rho) (hrEx : 0 ≤ rExact) (heta : 0 ≤ eta)
    (hmatch : num0 / (den0 + g * rExact * p) = rho) :
    rho - num0 / (den0 + g * (rExact + eta) * p) =
      (g * eta * p * rho ^ 2) / (num0 + g * eta * p * rho) ∧
    0 ≤ rho - num0 / (den0 + g * (rExact + eta) * p) := by
  have hd_ex : 0 < den0 + g * rExact * p := by nlinarith [mul_pos hg hp]
  have hd_int : 0 < den0 + g * (rExact + eta) * p := by nlinarith [mul_pos hg hp]
  have hd_rhs : 0 < num0 + g * eta * p * rho := by positivity
  have hden_eq : den0 + g * rExact * p = num0 / rho := by
    rw [eq_div_iff hrho.ne']
    have := (div_eq_iff hd_ex.ne').1 hmatch
    linarith
  have heq : rho - num0 / (den0 + g * (rExact + eta) * p) =
      (g * eta * p * rho ^ 2) / (num0 + g * eta * p * rho) := by
    have hsplit : den0 + g * (rExact + eta) * p = num0 / rho + g * eta * p := by
      have : den0 + g * (rExact + eta) * p = (den0 + g * rExact * p) + g * eta * p := by ring
      rw [this, hden_eq]
    rw [hsplit]
    field_simp [hrho.ne', hd_rhs.ne']
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  exact div_nonneg (by positivity) hd_rhs.le

/-- **Certified `float32` Rounding Margin Preservation (`R7_07`):**
Whenever exact rational output `zExact` clears `theta` by margin `mu > eps` and IEEE-754 `float32`
execution error satisfies `|zF32 - zExact| ≤ eps`, hardware execution strictly preserves `theta < zF32`. -/
theorem r7_float32_rounding_margin_preservation
    (zExact zF32 theta mu eps : ℝ) (heps : eps < mu)
    (hmargin : theta + mu ≤ zExact) (herr : |zF32 - zExact| ≤ eps) :
    theta < zF32 := by
  have hlow := (abs_le.1 herr).1
  linarith

/-! ## §4. Rung 9: Autonomous Positive-Cone Ring Sequencers & Phase-Locked Decision Gating (`u ≥ 0`) -/

/-- **Positive-Cone Ring Anti-Co-Calcification Law (`R9_01`):**
In a positive-cone ring sequencer (`s ∈ {0, +1}`) with `ms` self-latch, `mfwd` forward handover,
and `derase` backward pure-shunt erase, whenever `g * ms / 4 + g * mfwd / 2 < gL + g * derase / 2`,
**no** symmetric all-ON latched fixed point exists anywhere on `[1/2, 1)`. -/
theorem r9_positive_cone_ring_anti_cocalcification
    (g gL ms mfwd derase s : ℝ) (hg : 0 < g) (hgL : 0 < gL) (hms : 0 < ms)
    (hmf : 0 ≤ mfwd) (hde : 0 < derase) (hs_lo : 1 / 2 ≤ s) (hs_hi : s < 1)
    (hanti : g * ms / 4 + g * mfwd / 2 < gL + g * derase / 2) :
    (g * (ms * s ^ 2 + mfwd * s)) / (gL + g * (ms * s ^ 2 + mfwd * s + derase * s)) < s := by
  have hs_pos : 0 < s := by linarith
  have hden : 0 < gL + g * (ms * s ^ 2 + mfwd * s + derase * s) := by positivity
  rw [div_lt_iff₀ hden]
  have hquad : s * (1 - s) ≤ 1 / 4 := by nlinarith [sq_nonneg (s - 1 / 2)]
  have h1 : g * ms * (s * (1 - s)) ≤ g * ms / 4 := by
    have hgm : 0 < g * ms := mul_pos hg hms
    nlinarith
  have h2 : g * mfwd * (1 - s) ≤ g * mfwd / 2 := by
    have hgmf : 0 ≤ g * mfwd := mul_nonneg hg.le hmf
    nlinarith
  have h3 : g * derase / 2 ≤ g * derase * s := by
    have hgde : 0 < g * derase := mul_pos hg hde
    nlinarith
  have hgap : g * ms * (s * (1 - s)) + g * mfwd * (1 - s) < gL + g * derase * s := by linarith
  have hmul := mul_lt_mul_of_pos_left hgap hs_pos
  nlinarith

/-- **Positive-Cone Sequencer Handover Ignition `iff` (`R9_02`):**
Active phase `zp > 0` pushes a quiet successor phase strictly above separatrix `zminus ∈ (0, 1)`
in 1 step if and only if `(zminus * gL) / (1 - zminus) < g * mfwd * zp`. -/
theorem r9_positive_cone_sequencer_handover_ignition_iff
    (g gL mfwd zp zminus : ℝ) (hg : 0 < g) (hgL : 0 < gL) (hmf : 0 < mfwd)
    (hzp : 0 < zp) (_hzm0 : 0 < zminus) (hzm1 : zminus < 1) :
    zminus < (g * mfwd * zp) / (gL + g * mfwd * zp) ↔
      (zminus * gL) / (1 - zminus) < g * mfwd * zp := by
  have hden : 0 < gL + g * mfwd * zp := by positivity
  have h1mz : 0 < 1 - zminus := by linarith
  rw [lt_div_iff₀ hden, div_lt_iff₀ h1mz]
  constructor <;> intro h <;> linarith

/-- **Positive-Cone Sequencer Trailing-Phase Erase (`R9_03`, composing `R3_05`):**
Once successor phase reaches `znext > 0` with `ms / 4 - gL / g < derase * znext`, backward pure
shunting strictly collapses the trailing phase for every `z > 0`. -/
theorem r9_positive_cone_sequencer_trailing_erase
    (g gL ms derase znext z : ℝ) (hg : 0 < g) (hgL : 0 < gL) (hms : 0 < ms)
    (hde : 0 < derase) (hzn : 0 < znext) (hz : 0 < z)
    (herase : ms / 4 - gL / g < derase * znext) :
    (g * ms * z ^ 2) / (gL + g * (ms * z ^ 2 + derase * znext)) < z :=
  (r3_conserved_fanout_gluing_basin_preservation g gL ms (derase * znext)
    hg hgL hms (by positivity)).2 herase z hz

/-- **Full-Hypergraph Phase-Locked Action Exclusivity (`R9_04`):**
When action coordinate `act` has `u act = 0` and every incoming hyperedge is gated by phase
coordinate `phase`, any state with `z phase = 0` guarantees `ol1Step g gL tau G u z act = 0`. -/
theorem r9_phase_locked_action_exclusivity
    {N : ℕ} (G : OneLawHypergraph N) (g gL tau : ℝ) (u z : Fin N → ℝ) (act phase : Fin N)
    (htau : 0 ≤ tau) (hu0 : u act = 0)
    (hgated : ∀ e ∈ G.incoming act, phase ∈ e.factors) (hphase0 : z phase = 0) :
    ol1Step g gL tau G u z act = 0 := by
  unfold ol1Step ol1Target OneLawHypergraph.signedSum
  have hs0 : ((G.incoming act).map fun e => e.sign.toReal * (e.mult : ℝ) * e.evalProd z).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    rcases List.mem_map.1 hx with ⟨e, he, rfl⟩
    rw [OneLawTerm.evalProd_eq_zero_of_mem e z (hgated e he) hphase0]
    ring
  rw [hu0, hs0, mul_zero, add_zero, zero_div]
  exact shrinkTau_zero htau

/-- **Positive-Cone Global Pause-Brake Stalling `iff` (`R9_05`):**
Applying a non-negative global pause shunt `db * zb` stalls forward phase handover at or below
separatrix `zminus` if and only if `(g * mfwd * zp * (1 - zminus) - zminus * gL) / zminus ≤ g * db * zb`. -/
theorem r9_positive_cone_global_pause_brake_iff
    (g gL mfwd zp db zb zminus : ℝ) (hg : 0 < g) (hgL : 0 < gL) (hmf : 0 < mfwd)
    (hzp : 0 < zp) (hdb : 0 ≤ db) (hzb : 0 ≤ zb) (hzm0 : 0 < zminus) (_hzm1 : zminus < 1) :
    (g * mfwd * zp) / (gL + g * (mfwd * zp + db * zb)) ≤ zminus ↔
      (g * mfwd * zp * (1 - zminus) - zminus * gL) / zminus ≤ g * db * zb := by
  have hden : 0 < gL + g * (mfwd * zp + db * zb) := by positivity
  rw [div_le_iff₀ hden, div_le_iff₀ hzm0]
  constructor <;> intro h <;> linarith

/-! ## §5. Rung 10 (`u ≥ 0`, `N = 8..32`): Positive-Cone Branching FSMs, Loops & Subroutines

Note on pre-work collision (`rung10/COLLISION.md`):
- `R10_03` (loop halt shunt collapses body) was closed by owned `r9_positive_cone_sequencer_trailing_erase`.
- `R10_05` (shared subroutine return dispatch exclusivity) was closed by owned `r9_phase_locked_action_exclusivity`.
Both are credited and reused without duplication; the 3 genuinely open Rung-10 laws are proved below. -/

/-- **Positive-Cone Conditional Branching — Zero-Context Exclusivity (`R10_01`):**
When context latch `zctx = 0`, the context-gated `Order-3` branch `2B` stays at exact `0`, while
the default branch `2A` ignites strictly above separatrix `zminus` whenever
`(zminus * gL) / (1 - zminus) < g * ma * zr^2`. -/
theorem r10_positive_cone_branch_zero_context_exclusivity
    (g gL ma mb zr zctx zminus : ℝ) (hg : 0 < g) (hgL : 0 < gL) (hma : 0 < ma) (_hmb : 0 < mb)
    (hzr : 0 < zr) (hctx0 : zctx = 0) (hzm0 : 0 < zminus) (hzm1 : zminus < 1)
    (hign : (zminus * gL) / (1 - zminus) < g * ma * zr ^ 2) :
    (g * mb * zr ^ 2 * zctx) / (gL + g * mb * zr ^ 2 * zctx) = 0 ∧
    zminus < (g * ma * zr ^ 2) / (gL + g * ma * zr ^ 2) := by
  constructor
  · rw [hctx0]
    simp
  · exact (r9_positive_cone_sequencer_handover_ignition_iff g gL ma (zr ^ 2) zminus
      hg hgL hma (sq_pos_of_pos hzr) hzm0 hzm1).2 hign

/-- **Positive-Cone Conditional Branching — Active-Context Deflection (`R10_02`):**
When context latch `zctx > 0`, pure-shunt suppression `dsw * zctx` above the `R9_05` stall bound
holds default branch `2A` at or below `zminus`, while `Order-3` conjunctive drive ignites branch
`2B` strictly above `zminus`. -/
theorem r10_positive_cone_branch_active_context_deflection
    (g gL ma mb dsw zr zctx zminus : ℝ) (hg : 0 < g) (hgL : 0 < gL) (hma : 0 < ma) (hmb : 0 < mb)
    (hdsw : 0 ≤ dsw) (hzr : 0 < zr) (hctx : 0 < zctx) (hzm0 : 0 < zminus) (hzm1 : zminus < 1)
    (hshunt : (g * ma * zr ^ 2 * (1 - zminus) - zminus * gL) / zminus ≤ g * dsw * zctx)
    (hignB : (zminus * gL) / (1 - zminus) < g * mb * zr ^ 2 * zctx) :
    (g * ma * zr ^ 2) / (gL + g * (ma * zr ^ 2 + dsw * zctx)) ≤ zminus ∧
    zminus < (g * mb * zr ^ 2 * zctx) / (gL + g * mb * zr ^ 2 * zctx) := by
  constructor
  · exact (r9_positive_cone_global_pause_brake_iff g gL ma (zr ^ 2) dsw zctx zminus
      hg hgL hma (sq_pos_of_pos hzr) hdsw hctx.le hzm0 hzm1).2 hshunt
  · have hignB' : (zminus * gL) / (1 - zminus) < g * mb * (zr ^ 2 * zctx) := by linarith
    have hres := (r9_positive_cone_sequencer_handover_ignition_iff g gL mb (zr ^ 2 * zctx) zminus
      hg hgL hmb (mul_pos (sq_pos_of_pos hzr) hctx) hzm0 hzm1).2 hignB'
    have heq : g * mb * (zr ^ 2 * zctx) = g * mb * zr ^ 2 * zctx := by ring
    rw [heq] at hres
    exact hres

/-- **Subroutine Return-Latch Basin Preservation (`R10_04`, composing `R3_05`):**
While a child subroutine runs with state `zchild ≥ 0` exerting conserved quadratic back-load
`bret * zchild^2 < ms / 4 - gL / g` on the caller's return latch `RET`, the `[1/2, 1)` basin of
`RET` is strictly preserved across arbitrary child duration. -/
theorem r10_subroutine_return_latch_basin_preservation
    (g gL ms bret zchild : ℝ) (hg : 0 < g) (hgL : 0 < gL) (hms : 0 < ms)
    (hbr : 0 ≤ bret) (_hzc : 0 ≤ zchild) (hsafe : bret * zchild ^ 2 < ms / 4 - gL / g) :
    1 / 2 < (g * ms * (1 / 2) ^ 2) / (gL + g * (ms * (1 / 2) ^ 2 + bret * zchild ^ 2)) :=
  (r3_conserved_fanout_gluing_basin_preservation g gL ms (bret * zchild ^ 2)
    hg hgL hms (by positivity)).1 hsafe

/-! ## §6. Rung 11 (`N = 4..32`): Endogenous Local Plasticity, Integer Granularity & Shunt Reversibility -/

/-- **Exact Integer Granularity Blind-Spot Theorem (`R11_01`):**
Discrete `+1` excitatory multiplicity steps `m → m + 1` skip completely over target band
`[rhoLo, rhoHi]` (`y(m) < rhoLo ∧ rhoHi < y(m + 1)`) if and only if the continuous preimages
`rLo, rHi` both lie strictly inside the open unit interval `(m, m + 1)`. -/
theorem r11_integer_granularity_blind_spot_iff
    (g num0 den0 p rhoLo rhoHi : ℝ) (m : ℕ) (hg : 0 < g) (hden : 0 < den0)
    (hp : 0 < p) (hlo1 : rhoLo < 1) (hhi1 : rhoHi < 1) :
    let y : ℝ → ℝ := fun x => (num0 + g * x * p) / (den0 + g * x * p)
    let rLo := (rhoLo * den0 - num0) / (g * p * (1 - rhoLo))
    let rHi := (rhoHi * den0 - num0) / (g * p * (1 - rhoHi))
    (y (m : ℝ) < rhoLo ∧ rhoHi < y ((m : ℝ) + 1)) ↔ ((m : ℝ) < rLo ∧ rHi < (m : ℝ) + 1) := by
  dsimp only
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hd_m : 0 < den0 + g * (m : ℝ) * p := by positivity
  have hd_m1 : 0 < den0 + g * ((m : ℝ) + 1) * p := by positivity
  have h1mlo : 0 < 1 - rhoLo := by linarith
  have h1mhi : 0 < 1 - rhoHi := by linarith
  have hgp_lo : 0 < g * p * (1 - rhoLo) := by positivity
  have hgp_hi : 0 < g * p * (1 - rhoHi) := by positivity
  apply and_congr
  · rw [div_lt_iff₀ hd_m, lt_div_iff₀ hgp_lo]
    constructor <;> intro h <;> linarith
  · rw [lt_div_iff₀ hd_m1, div_lt_iff₀ hgp_hi]
    constructor <;> intro h <;> linarith

/-- **Monomial Refinement Stretches Feasible Band Width (`R11_02`):**
Refining active monomial `p` to a smaller gated/higher-order monomial `p * q` (`0 < q < 1`)
stretches the continuous feasible multiplicity band width by exact factor `1 / q > 1`, eliminating
integer blind spots whenever `q ≤ w(p)`. -/
theorem r11_monomial_refinement_stretches_band_width
    (g num0 den0 p q rhoLo rhoHi : ℝ) (hg : 0 < g) (_hden : 0 < den0) (hnd : num0 < den0)
    (hp : 0 < p) (hq0 : 0 < q) (hq1 : q < 1) (hlo_hi : rhoLo < rhoHi) (hhi1 : rhoHi < 1) :
    let w := fun pv =>
      (rhoHi * den0 - num0) / (g * pv * (1 - rhoHi)) -
        (rhoLo * den0 - num0) / (g * pv * (1 - rhoLo))
    w (p * q) = w p / q ∧ w p < w (p * q) := by
  intro w
  have h1mlo : 0 < 1 - rhoLo := by linarith
  have h1mhi : 0 < 1 - rhoHi := by linarith
  have hscale : w (p * q) = w p / q := by
    dsimp only [w]
    field_simp [hg.ne', hp.ne', hq0.ne', h1mlo.ne', h1mhi.ne']
  have hwp_pos : 0 < w p := by
    have hrew : w p = ((rhoHi - rhoLo) * (den0 - num0)) / (g * p * (1 - rhoHi) * (1 - rhoLo)) := by
      dsimp only [w]
      field_simp [hg.ne', hp.ne', h1mlo.ne', h1mhi.ne']
      ring
    rw [hrew]
    have hnum : 0 < (rhoHi - rhoLo) * (den0 - num0) := mul_pos (by linarith) (by linarith)
    have hden_w : 0 < g * p * (1 - rhoHi) * (1 - rhoLo) := by positivity
    exact div_pos hnum hden_w
  refine ⟨hscale, ?_⟩
  rw [hscale, lt_div_iff₀ hq0]
  nlinarith

/-- **Discrete `+1` Plasticity Step Identity & Strict Diminishing Returns (`R11_03`):**
Each `+1` excitatory increment yields exact shift `(g * p * (den0 - num0)) / ((den0 + g x p)(den0 + g (x + 1) p))`,
strictly decreasing as multiplicity `x ≥ 0` grows (automatic sublinear self-braking). -/
theorem r11_discrete_plus_one_step_diminishing_returns
    (g num0 den0 p x : ℝ) (hg : 0 < g) (hden : 0 < den0) (hnd : num0 < den0)
    (hp : 0 < p) (hx : 0 ≤ x) :
    let y : ℝ → ℝ := fun t => (num0 + g * t * p) / (den0 + g * t * p)
    y (x + 1) - y x = (g * p * (den0 - num0)) / ((den0 + g * x * p) * (den0 + g * (x + 1) * p)) ∧
    y (x + 2) - y (x + 1) < y (x + 1) - y x := by
  intro y
  have hd0 : 0 < den0 + g * x * p := by positivity
  have hd1 : 0 < den0 + g * (x + 1) * p := by positivity
  have hd2 : 0 < den0 + g * (x + 2) * p := by positivity
  have hstep1 : y (x + 1) - y x =
      (g * p * (den0 - num0)) / ((den0 + g * x * p) * (den0 + g * (x + 1) * p)) := by
    dsimp only [y]
    rw [div_sub_div _ _ hd1.ne' hd0.ne']
    congr 1 <;> ring
  have hstep2 : y (x + 2) - y (x + 1) =
      (g * p * (den0 - num0)) / ((den0 + g * (x + 1) * p) * (den0 + g * (x + 2) * p)) := by
    dsimp only [y]
    rw [div_sub_div _ _ hd2.ne' hd1.ne']
    congr 1 <;> ring
  refine ⟨hstep1, ?_⟩
  rw [hstep1, hstep2]
  have hnum_pos : 0 < g * p * (den0 - num0) := mul_pos (mul_pos hg hp) (by linarith)
  have hden_lt : (den0 + g * x * p) * (den0 + g * (x + 1) * p) <
      (den0 + g * (x + 1) * p) * (den0 + g * (x + 2) * p) := by
    have hgap : den0 + g * x * p < den0 + g * (x + 2) * p := by nlinarith [mul_pos hg hp]
    nlinarith
  exact div_lt_div_of_pos_left hnum_pos (mul_pos hd0 hd1) hden_lt

/-- **Positive-Cone Append-Only Shunt Compensation Reversibility `iff` (`R11_04`):**
When direct weight decrement is forbidden after an excitatory overshoot `mover`, adding a positive-cone
pure shunt `(0, dcomp, pcomp)` restores `y ≤ rho` if and only if
`((num0 + g * mover * p) - rho * (den0 + g * mover * p)) / (g * pcomp * rho) ≤ dcomp`. -/
theorem r11_positive_cone_shunt_compensation_reversibility_iff
    (g num0 den0 mover p dcomp pcomp rho : ℝ) (hg : 0 < g) (hden : 0 < den0)
    (hmover : 0 ≤ mover) (hp : 0 ≤ p) (hdcomp : 0 ≤ dcomp) (hpcomp : 0 < pcomp) (hrho0 : 0 < rho) :
    (num0 + g * mover * p) / (den0 + g * mover * p + g * dcomp * pcomp) ≤ rho ↔
      ((num0 + g * mover * p) - rho * (den0 + g * mover * p)) / (g * pcomp * rho) ≤ dcomp := by
  have hd : 0 < den0 + g * mover * p + g * dcomp * pcomp := by positivity
  have hgp : 0 < g * pcomp * rho := by positivity
  rw [div_le_iff₀ hd, div_le_iff₀ hgp]
  constructor <;> intro h <;> linarith

/-- **Self-Limiting Monotone `+1` Plasticity Exact Minimal Stopping (`R11_05`):**
Any strictly increasing discrete trajectory `y : ℕ → ℝ` whose error gate halts `+1` increments once
`theta ≤ y k` satisfies `theta ≤ y k ↔ mStar ≤ k` at the unique minimal integer `mStar`. -/
theorem r11_monotone_plus_one_plasticity_minimal_stopping
    (y : ℕ → ℝ) (theta : ℝ) (mStar : ℕ)
    (hmono : ∀ a b : ℕ, a < b → y a < y b)
    (hreach : theta ≤ y mStar) (hmin : ∀ k : ℕ, k < mStar → y k < theta) :
    ∀ k : ℕ, theta ≤ y k ↔ mStar ≤ k := by
  intro k
  constructor
  · intro hk
    by_contra hlt
    exact (not_lt_of_ge hk) (hmin k (Nat.lt_of_not_ge hlt))
  · intro hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact hreach
    · exact le_of_lt (lt_of_le_of_lt hreach (hmono mStar k hlt))

end Arche.Calculus.SteeringFoundations2
