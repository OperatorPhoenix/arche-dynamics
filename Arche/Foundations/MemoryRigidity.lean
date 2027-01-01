import Mathlib

/-!
# The coercive write of a consolidated relational memory (`MemoryRigidityLaws`)

Machine-checked, `0 sorry` statements about why a consolidated link memory in the one-law
organism resists being rewritten, and why that resistance grows with each link's plaquette degree
(`relic/docs/working/memory-rigidity-and-birth-graph-degree-2026-12-17/`).

In the one-law organism a consolidated link memory is held by plaquettes `{H_ab, H_bc, H_ca}`.
When one port is relabelled, the links that must flip move together; call their common value `y`,
measured in the old relation's frame (so `y > 0` means the old relation still stands). Each such
link has `k` triangles whose other link is also flipping, so its plaquette support is `K y` with
`K = k h`, where `h` is the value of the unchanged links. The write opposes it with
`w = x_a x_b (G + I) > 0`. The link's divisive target is

  `g (K y - w) / (g_L + g (K y + w))`.

Clearing the positive denominator, the target lies below `y` exactly when the gap

  `g K y ^ 2 + (g_L + g w - g K) y + g w`

is positive. Its discriminant is `Δ = (g_L + g w - g K) ^ 2 - 4 g ^ 2 K w`.

1. `collectiveRelabel_noRestoringFixedPoint`: if `Δ < 0`, the target is below `y` for every
   `y > 0`, so no fixed point holds the old relation.
   (With `K = 0` the hypothesis `Δ < 0` is impossible, so the statement is vacuous there.)
2. `collectiveRelabel_restoringFixedPoint`: if `g K > g_L + g w` and `Δ ≥ 0`, the positive
   root `y = ((g K - g_L - g w) + √Δ) / (2 g K)` is a fixed point of the target, so the old
   relation can hold. Neither the converse nor the stability of this fixed point is proved here.

Hence the coercive write grows with `K`, that is with each link's plaquette degree. Setting
`Δ = 0` gives the critical write `(√(2K - g_L/g) - √K) ^ 2`, which tends to `(3 - 2√2) K ≈ 0.17 K`
when `g_L / g` is small; this estimate is derived, not stated as a theorem. That is why complete-graph memories freeze as the
number of ports grows (each link's degree grows with it), and bounded-degree birth graphs do not.

3. `noveltyWriteGate_lt_inverseDegree`: for a novel pattern (no signed familiarity) the write gate
   `G + I` at the divisive targets is `g Ar / (g_L + g (Ar + Fa))`. With `Fa = D Ar` it is below
   `1 / (1 + D)`. This is an instance of `divTarget_gainIndependent_dilution_ceiling`
   (`SimplicialTopologyLaws`) with `g_L` rescaled to `g_L / Ar`; it is restated here in the
   organism's variables. `D = Fa / Ar` grows with the number of familiar links at a port.

Scope: these are statements about a reduced scalar map (one common value `y` for the flipping
links, a fixed write `w`) and about the divisive targets. The organism's quantized dynamics
(the quantizer, the soft threshold, the fast and slow rates, the actual relabelling run) are not
formalized here.

All results rest only on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace Arche.Foundations.MemoryRigidity

/-- A real quadratic with nonnegative leading coefficient and negative discriminant is positive
everywhere (the negative discriminant forces the leading coefficient to be positive). -/
private lemma quadratic_pos_of_neg_discriminant (a b c y : ℝ) (ha : 0 ≤ a)
    (hdisc : b ^ 2 < 4 * a * c) : 0 < a * y ^ 2 + b * y + c := by
  have ha' : 0 < a := by
    rcases ha.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h] at hdisc
      nlinarith [sq_nonneg b]
  have key : 4 * a * (a * y ^ 2 + b * y + c) = (2 * a * y + b) ^ 2 + (4 * a * c - b ^ 2) := by
    ring
  have hprod : 0 < 4 * a * (a * y ^ 2 + b * y + c) := by
    rw [key]
    nlinarith [sq_nonneg (2 * a * y + b)]
  exact pos_of_mul_pos_right hprod (by positivity)

/-- With a negative discriminant `(g_L + g w - g K) ^ 2 - 4 g ^ 2 K w < 0`, the divisive target of a
collectively flipping link lies strictly below its current value `y` for every `y > 0`: the old
relation has no restoring fixed point, so the relabelling write goes through. -/
theorem collectiveRelabel_noRestoringFixedPoint
    (g gL K w : ℝ) (hg : 0 < g) (hgL : 0 < gL) (hK : 0 ≤ K) (hw : 0 ≤ w)
    (hdisc : (gL + g * w - g * K) ^ 2 < 4 * g ^ 2 * K * w) :
    ∀ y : ℝ, 0 < y → g * (K * y - w) / (gL + g * (K * y + w)) < y := by
  intro y hy
  have hden : 0 < gL + g * (K * y + w) := by positivity
  rw [div_lt_iff₀ hden]
  have hdisc' : (gL + g * w - g * K) ^ 2 < 4 * (g * K) * (g * w) := by
    have h : 4 * (g * K) * (g * w) = 4 * g ^ 2 * K * w := by ring
    rw [h]
    exact hdisc
  have hgap : 0 < g * K * y ^ 2 + (gL + g * w - g * K) * y + g * w :=
    quadratic_pos_of_neg_discriminant (g * K) (gL + g * w - g * K) (g * w) y
      (mul_nonneg hg.le hK) hdisc'
  nlinarith [hgap]

/-- When the plaquette support beats leak plus write, `g K > g_L + g w`, and the discriminant is
nonnegative, the divisive target of a collectively flipping link has a positive fixed point
`y = ((g K - g_L - g w) + √Δ) / (2 g K)`: the old relation can hold against the write. -/
theorem collectiveRelabel_restoringFixedPoint
    (g gL K w : ℝ) (hg : 0 < g) (hgL : 0 < gL) (hw : 0 ≤ w) (hK : gL + g * w < g * K)
    (hdisc : 4 * g ^ 2 * K * w ≤ (gL + g * w - g * K) ^ 2) :
    ∃ y : ℝ, 0 < y ∧ g * (K * y - w) / (gL + g * (K * y + w)) = y := by
  have hgw : 0 ≤ g * w := mul_nonneg hg.le hw
  have ha : 0 < g * K := by linarith
  have hKpos : 0 < K := pos_of_mul_pos_right ha hg.le
  have hDnn : 0 ≤ (gL + g * w - g * K) ^ 2 - 4 * g ^ 2 * K * w := by linarith
  have hs : Real.sqrt ((gL + g * w - g * K) ^ 2 - 4 * g ^ 2 * K * w) ^ 2 =
      (gL + g * w - g * K) ^ 2 - 4 * g ^ 2 * K * w := Real.sq_sqrt hDnn
  have hs0 : 0 ≤ Real.sqrt ((gL + g * w - g * K) ^ 2 - 4 * g ^ 2 * K * w) := Real.sqrt_nonneg _
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (-(gL + g * w - g * K) +
      Real.sqrt ((gL + g * w - g * K) ^ 2 - 4 * g ^ 2 * K * w)) / (2 * (g * K)) := ⟨_, rfl⟩
  have hypos : 0 < y := by
    rw [hy]
    apply div_pos
    · linarith
    · positivity
  have h2 : 2 * (g * K) * y + (gL + g * w - g * K) =
      Real.sqrt ((gL + g * w - g * K) ^ 2 - 4 * g ^ 2 * K * w) := by
    rw [hy]
    field_simp
    ring
  have hq4 : 4 * (g * K) * (g * K * y ^ 2 + (gL + g * w - g * K) * y + g * w) = 0 := by
    have hsq : (2 * (g * K) * y + (gL + g * w - g * K)) ^ 2 =
        (gL + g * w - g * K) ^ 2 - 4 * g ^ 2 * K * w := by
      rw [h2]
      exact hs
    linear_combination hsq
  have hq : g * K * y ^ 2 + (gL + g * w - g * K) * y + g * w = 0 := by
    rcases mul_eq_zero.mp hq4 with h | h
    · exfalso
      linarith
    · exact h
  have hden : 0 < gL + g * (K * y + w) := by positivity
  refine ⟨y, hypos, ?_⟩
  rw [div_eq_iff hden.ne']
  linear_combination -hq

/-- For a novel pattern (no signed familiarity) the write gate at the divisive targets is
`g Ar / (g_L + g (Ar + Fa))`; with absolute familiarity `Fa = D Ar` it is strictly below
`1 / (1 + D)`, so the write available for a new world falls like the inverse of the degree. -/
theorem noveltyWriteGate_lt_inverseDegree
    (g gL Ar D : ℝ) (hg : 0 < g) (hgL : 0 < gL) (hAr : 0 < Ar) (hD : 0 ≤ D) :
    g * Ar / (gL + g * (Ar + D * Ar)) < 1 / (1 + D) := by
  have h1 : 0 < gL + g * (Ar + D * Ar) := by positivity
  have h2 : 0 < 1 + D := by linarith
  rw [div_lt_div_iff₀ h1 h2]
  nlinarith [hgL]

end Arche.Foundations.MemoryRigidity
