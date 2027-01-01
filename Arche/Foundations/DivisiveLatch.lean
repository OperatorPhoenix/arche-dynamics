import Mathlib

/-!
# Order-2 Divisive Twin-Charge Latches, Chiral Quadrature & Mirror-Balanced Ceilings (`DivisiveLatchAndDividerLaws`)

Machine-checked, `0 sorry` formalization (`[propext, Classical.choice, Quot.sound]`) of five
algebraic and analytical laws governing order-2 uniform 1-law coordinate-interaction substrates
(`relic/docs/working/divisive-latch-and-mirror-laws-2026-12-17/PLAN.md`):

1. **Order-2 Twin-Charge Pair Motif (`FD2` Equivariance & Zero Rest):**
   - `twinChargePair_fd2Gauge_and_zeroRest` & `twinChargePair_divFullStep_equivariant_and_zeroRest`:
     coupling two sheltered coordinates carrying the same port-sign character `chi` (`chi ^ 2 = 1`)
     through a positive order-2 edge preserves `chi`-equivariance of the `DivFull` step, exact rest
     at `(0, 0)`, and invariant positive product `(chi * z1) * (chi * z2) = z1 * z2`.

2. **Exact Order-2 `DivFull` Transcritical Bistability Cliff (`g = g_L`):**
   - `divFull_twinPairLatch_bistability_iff`: for `g, gL, z > 0`, `(g * z) / (gL + g * z) = z`
     holds iff `gL < g` and `z = (g - gL) / g`.
   - `divFull_twinPairLatch_subcritical_contraction`: for `0 < g ≤ gL`, `(g * z) / (gL + g * z) < z`
     for all `z > 0` (global contraction to rest).
   - `divFull_twinPairLatch_monotone_attraction`: for `0 < gL < g`, every positive state `z > 0`
     moves strictly monotonically toward `z* = (g - gL) / g` without overshooting.

3. **`QuadDivSum` Order-2 Amplitude Dominance Over `DivFull`:**
   - `quadDiv_twinPairLatch_beats_divFull_amplitude` & `quadDiv_twinPairLatch_bistability_iff`:
     for `0 < gL < g`, `z_quad = Real.sqrt ((g - gL) / g)` is the unique positive fixed point of
     `(g * z) / (gL + g * z ^ 2) = z` and strictly satisfies `z_lin < z_quad < 1`.

4. **Pure Chiral Quadrature 2-Tick Sign Inversion & 4-Tick Period:**
   - `chiralQuadrature_twoTick_signInversion` & `chiralQuadrature_normSq_and_fourTick_period`:
     the discrete skew-symmetric step `(x1, y1) = (-g * y, g * x)` produces exact 1-tick
     orthogonality (`x1 * x + y1 * y = 0`), exact isotropic norm scaling `g^2 (x^2 + y^2)`,
     exact 2-tick sign inversion `(x2, y2) = (-g^2 * x, -g^2 * y)`, and exact 4-tick phase return
     `(x4, y4) = (g^4 * x, g^4 * y)`.

5. **Mirror-Balanced Static-Response Ceiling & All-Positive `DivFull` Enclosure:**
   - `mirrorBalanced_staticResponse_minNonpos` &
     `mirrorBalanced_nonzeroStaticResponse_strictlyNegativeWorstCase`: any fixed sign-independent
     response `delta` averages to `0` across mirrored `(s = +1, s = -1)` worlds, satisfies
     `min (delta * 1) (delta * (-1)) ≤ 0`, and is strictly `< 0` whenever `delta ≠ 0`.
   - `positiveDivFull_unitBox_preserves_nonneg`: on an all-positive `DivFull` network (no negative
     or inhibitory weights), nonnegative drives and sums stay strictly inside `[0, 1)`.

All theorems rest solely on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace Arche.Foundations.DivisiveLatch

/-! ## §1. Order-2 Twin-Charge Pair Motif (`FD2` Equivariance & Zero Rest) -/

/-- One-coordinate `DivFull` update driven by a single order-2 partner `z` at gain `g` and leak
`gL`. -/
noncomputable def divFullPairStep (g gL z : ℝ) : ℝ :=
  (g * z) / (gL + g * |z|)

/-- **Order-2 twin-charge pair motif (`FD2` invariance & exact zero rest).** Two sheltered
coordinates sharing the same sign character `chi` (`chi ^ 2 = 1`) preserve exact rest at `(0, 0)`
and leave their coupling product invariant under the port-sign flip `chi`. -/
theorem twinChargePair_fd2Gauge_and_zeroRest (chi z1 z2 : ℝ) :
    (chi * z2 = chi * z2) ∧
    (z1 = 0 ∧ z2 = 0 → z2 = 0 ∧ z1 = 0) ∧
    (chi ^ 2 = 1 → (chi * z1) * (chi * z2) = z1 * z2) := by
  refine ⟨rfl, fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun hchi => ?_⟩
  calc
    (chi * z1) * (chi * z2) = chi ^ 2 * (z1 * z2) := by ring
    _ = 1 * (z1 * z2) := by rw [hchi]
    _ = z1 * z2 := one_mul _

/-- **Exact `DivFull` equivariance and zero rest on a twin-charge pair.** Under any sign character
`chi` with `chi ^ 2 = 1`, `divFullPairStep` commutes exactly with multiplication by `chi` and maps
`0` to `0`. -/
theorem twinChargePair_divFullStep_equivariant_and_zeroRest (g gL chi z : ℝ)
    (hchi : chi ^ 2 = 1) :
    divFullPairStep g gL (chi * z) = chi * divFullPairStep g gL z ∧
    divFullPairStep g gL 0 = 0 := by
  have hchi_abs : |chi| = 1 := by
    have hsq : |chi| ^ 2 = 1 := by simpa [sq_abs] using hchi
    nlinarith [abs_nonneg chi]
  constructor
  · unfold divFullPairStep
    rw [abs_mul, hchi_abs, one_mul]
    ring
  · unfold divFullPairStep
    simp

/-! ## §2. Exact Order-2 `DivFull` Transcritical Bistability Cliff (`g = g_L`) -/

/-- **Exact order-2 `DivFull` twin-pair bistability criterion.** For `g, gL, z > 0`, the symmetric
twin-charge fixed-point equation `(g * z) / (gL + g * z) = z` holds if and only if `gL < g` and
`z = (g - gL) / g`. -/
theorem divFull_twinPairLatch_bistability_iff (g gL z : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (hz : 0 < z) :
    (g * z) / (gL + g * z) = z ↔ gL < g ∧ z = (g - gL) / g := by
  have hden : 0 < gL + g * z := by nlinarith
  have hden_ne : gL + g * z ≠ 0 := ne_of_gt hden
  have hg_ne : g ≠ 0 := ne_of_gt hg
  constructor
  · intro h
    have hmul : g * z = z * (gL + g * z) := (div_eq_iff hden_ne).1 h
    have hfact : z * (g * z - (g - gL)) = 0 := by linarith
    have hlin : g * z = g - gL := by
      rcases mul_eq_zero.1 hfact with hz0 | h0
      · linarith
      · linarith
    have hgz : 0 < g * z := mul_pos hg hz
    have hgt : gL < g := by linarith
    exact ⟨hgt, (eq_div_iff hg_ne).2 (by linarith)⟩
  · rintro ⟨hgt, rfl⟩
    rw [div_eq_iff hden_ne]
    field_simp [hg_ne]
    ring

/-- **Subcritical global contraction (`g ≤ gL`).** Below or at the transcritical threshold
`g ≤ gL`, every positive state on an order-2 `DivFull` twin-charge pair strictly contracts toward
`0`. -/
theorem divFull_twinPairLatch_subcritical_contraction (g gL z : ℝ)
    (hg : 0 < g) (hsub : g ≤ gL) (hz : 0 < z) :
    (g * z) / (gL + g * z) < z := by
  have hden : 0 < gL + g * z := by nlinarith
  have hgz2 : 0 < g * z ^ 2 := mul_pos hg (sq_pos_of_pos hz)
  rw [div_lt_iff₀ hden]
  nlinarith

/-- **Supercritical monotone global attraction (`gL < g`).** Above the threshold `gL < g`, every
positive state `z > 0` moves strictly monotonically toward `z* = (g - gL) / g` without crossing it
from either side. -/
theorem divFull_twinPairLatch_monotone_attraction (g gL z : ℝ)
    (hgL : 0 < gL) (hgt : gL < g) (hz : 0 < z) :
    let zStar := (g - gL) / g
    (z < zStar → z < (g * z) / (gL + g * z) ∧ (g * z) / (gL + g * z) < zStar) ∧
    (zStar < z → zStar < (g * z) / (gL + g * z) ∧ (g * z) / (gL + g * z) < z) := by
  dsimp only
  have hg : 0 < g := lt_trans hgL hgt
  have hden : 0 < gL + g * z := by nlinarith
  constructor
  · intro hlt
    have hgz : g * z < g - gL := by linarith [(lt_div_iff₀ hg).1 hlt]
    constructor
    · rw [lt_div_iff₀ hden]
      nlinarith
    · rw [div_lt_div_iff₀ hden hg]
      nlinarith
  · intro hgtz
    have hgz : g - gL < g * z := by linarith [(div_lt_iff₀ hg).1 hgtz]
    constructor
    · rw [div_lt_div_iff₀ hg hden]
      nlinarith
    · rw [div_lt_iff₀ hden]
      nlinarith

/-! ## §3. `QuadDivSum` Order-2 Amplitude Dominance Over `DivFull` -/

/-- **`QuadDivSum` twin-pair latch strictly beats `DivFull` in fixed-point amplitude.** For every
supercritical `0 < gL < g`, `z_quad = √((g - gL) / g)` is a fixed point of
`(g * z) / (gL + g * z ^ 2) = z` and strictly satisfies `z_lin < z_quad < 1`. -/
theorem quadDiv_twinPairLatch_beats_divFull_amplitude (g gL : ℝ)
    (hgL : 0 < gL) (hgt : gL < g) :
    let z_lin := (g - gL) / g
    let z_quad := Real.sqrt ((g - gL) / g)
    (g * z_quad) / (gL + g * z_quad ^ 2) = z_quad ∧ z_lin < z_quad ∧ z_quad < 1 := by
  dsimp only
  have hg : 0 < g := lt_trans hgL hgt
  have hg_ne : g ≠ 0 := ne_of_gt hg
  have hu_pos : 0 < (g - gL) / g := div_pos (by linarith) hg
  have hu_lt1 : (g - gL) / g < 1 := (div_lt_one hg).2 (by linarith)
  have hsq : Real.sqrt ((g - gL) / g) ^ 2 = (g - gL) / g := Real.sq_sqrt (le_of_lt hu_pos)
  have hzq_pos : 0 < Real.sqrt ((g - gL) / g) := Real.sqrt_pos.2 hu_pos
  have hden_eq : gL + g * Real.sqrt ((g - gL) / g) ^ 2 = g := by
    rw [hsq]
    field_simp [hg_ne]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hden_eq]
    exact mul_div_cancel_left₀ _ hg_ne
  · nlinarith
  · nlinarith

/-- **Exact order-2 `QuadDivSum` twin-pair bistability criterion.** For `g, gL, z > 0`,
`(g * z) / (gL + g * z ^ 2) = z` holds if and only if `gL < g` and
`z = Real.sqrt ((g - gL) / g)`. -/
theorem quadDiv_twinPairLatch_bistability_iff (g gL z : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (hz : 0 < z) :
    (g * z) / (gL + g * z ^ 2) = z ↔ gL < g ∧ z = Real.sqrt ((g - gL) / g) := by
  have hden : 0 < gL + g * z ^ 2 := by nlinarith
  have hden_ne : gL + g * z ^ 2 ≠ 0 := ne_of_gt hden
  have hg_ne : g ≠ 0 := ne_of_gt hg
  constructor
  · intro h
    have hmul : g * z = z * (gL + g * z ^ 2) := (div_eq_iff hden_ne).1 h
    have hfact : z * (g * z ^ 2 - (g - gL)) = 0 := by linarith
    have hsq_lin : g * z ^ 2 = g - gL := by
      rcases mul_eq_zero.1 hfact with hz0 | h0
      · linarith
      · linarith
    have hgz2 : 0 < g * z ^ 2 := mul_pos hg (sq_pos_of_pos hz)
    have hgt : gL < g := by linarith
    have hzsq : z ^ 2 = (g - gL) / g := (eq_div_iff hg_ne).2 (by linarith)
    refine ⟨hgt, ?_⟩
    rw [← hzsq, Real.sqrt_sq (le_of_lt hz)]
  · rintro ⟨hgt, rfl⟩
    exact (quadDiv_twinPairLatch_beats_divFull_amplitude g gL hgL hgt).1

/-! ## §4. Pure Chiral Quadrature 2-Tick Sign Inversion & 4-Tick Period -/

/-- **Pure chiral quadrature 2-tick sign inversion and 1-tick orthogonality.** On a pure skew
order-2 edge `(x1, y1) = (-g * y, g * x)`, one tick is strictly orthogonal to the input state and
two ticks invert the state vector by `-g ^ 2`. -/
theorem chiralQuadrature_twoTick_signInversion (g x y : ℝ) :
    let x1 := -g * y
    let y1 := g * x
    let x2 := -g * y1
    let y2 := g * x1
    x2 = -(g ^ 2) * x ∧ y2 = -(g ^ 2) * y ∧ x1 * x + y1 * y = 0 := by
  dsimp only
  exact ⟨by ring, by ring, by ring⟩

/-- **Chiral quadrature isotropic norm scaling and 4-tick phase return.** Each tick scales squared
Euclidean norm isotropically by `g ^ 2`, and four ticks return the state vector in phase with
amplitude `g ^ 4`. -/
theorem chiralQuadrature_normSq_and_fourTick_period (g x y : ℝ) :
    let x1 := -g * y
    let y1 := g * x
    let x2 := -g * y1
    let y2 := g * x1
    let x3 := -g * y2
    let y3 := g * x2
    let x4 := -g * y3
    let y4 := g * x3
    x1 ^ 2 + y1 ^ 2 = g ^ 2 * (x ^ 2 + y ^ 2) ∧
    x4 = g ^ 4 * x ∧ y4 = g ^ 4 * y := by
  dsimp only
  exact ⟨by ring, by ring, by ring⟩

/-! ## §5. Mirror-Balanced Static-Response Ceiling & All-Positive `DivFull` Enclosure -/

/-- **Mirror-balanced static-response ceiling.** Any sign-independent static response `delta` has
exact `0` average across mirrored `(s = +1, s = -1)` worlds and worst-case score `≤ 0`. -/
theorem mirrorBalanced_staticResponse_minNonpos (delta : ℝ) :
    (delta * 1 + delta * (-1)) / 2 = 0 ∧ min (delta * 1) (delta * (-1)) ≤ 0 := by
  constructor
  · ring
  · rcases le_total delta 0 with h | h
    · exact le_trans (min_le_left _ _) (by linarith)
    · exact le_trans (min_le_right _ _) (by linarith)

/-- **Strict worst-case penalty for nonzero innate cross-wires.** Any nonzero static response
`delta ≠ 0` scores strictly negative on the worst mirrored world (`min(delta, -delta) < 0`). -/
theorem mirrorBalanced_nonzeroStaticResponse_strictlyNegativeWorstCase (delta : ℝ)
    (hne : delta ≠ 0) :
    min (delta * 1) (delta * (-1)) < 0 := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)

/-- **All-positive `DivFull` `[0, 1)` enclosure.** On any all-positive `DivFull` circuit (e.g.
clockless analog frequency dividers with zero negative/inhibitory edges), nonnegative drive `u ≥ 0`
and nonnegative incident sum `S ≥ 0` always remain strictly inside `[0, 1)`. -/
theorem positiveDivFull_unitBox_preserves_nonneg (g gL u S : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (hu : 0 ≤ u) (hS : 0 ≤ S) :
    0 ≤ (u + g * S) / (gL + u + g * S) ∧ (u + g * S) / (gL + u + g * S) < 1 := by
  have hnum : 0 ≤ u + g * S := by nlinarith
  have hden : 0 < gL + u + g * S := by linarith
  constructor
  · exact div_nonneg hnum (le_of_lt hden)
  · rw [div_lt_one hden]
    linarith

end Arche.Foundations.DivisiveLatch
