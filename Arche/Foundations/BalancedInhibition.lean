import Mathlib

/-!
# Energy arousal and familiarity inhibition in the gated one-law organism (`BalancedInhibitionLaws`)

Machine-checked, `0 sorry` statements of the three algebraic facts behind the energy-arousal gate
of the gated one-law organism
(`relic/docs/working/balanced-inhibition-termination-2026-12-17/`).

The organism carries two neutral fast coordinates.

* A neutral arousal `G` is driven by activity energy: its rows are `{G, x_a, x_a}`, so each row
  contributes `x_a * x_a = x_a ^ 2 ≥ 0`, and its signed and absolute arousal sums are both
  `Ar = Σ_a x_a ^ 2 ≥ 0`.
* A neutral inhibitor `I` is driven by familiarity alone: every gated hop `{x_a, x_b, H_ab, G}`
  has an inhibitory twin `{x_a, x_b, H_ab, I}` with orientations
  `(x_a : -1, x_b : -1, H_ab : +1, I : +1)`. Write `Fs` for the signed familiarity sum and
  `Fa` for the absolute familiarity sum, so `|Fs| ≤ Fa`.

1. `twinGatedHop_netSignedInput`: a hop and its twin together hand the port the signed input
   `x_a H (G - I)` (times the gain `g`).
2. `energyArousal_gateDifference_identity`: at their divisive targets
   `G = g (Ar + Fs) / (g_L + g (Ar + Fa))` and `I = g Fs / (g_L + g Fa)`,
   `G - I = g Ar (g_L + g (Fa - Fs)) / ((g_L + g (Ar + Fa)) (g_L + g Fa))`.
3. `energyArousal_gateNeverInverts`: with `|Fs| ≤ Fa` that difference is nonnegative, so the gate
   never inverts whatever the signs of the familiarity terms.

The earlier coherent-sign identity, `G - I = g g_L Ar / ((g_L + g (Ar + Fam)) (g_L + g Fam))`, is the
case `Fs = Fa` of item 2; it is owned in another form as
`divisiveCanvas_marginalIncrement_and_catalysisAmortization` (`SimplicialTopologyLaws`).

Scope: these are statements about the divisive targets and the summed port input only. The
organism-level dynamics (the quantizer, the soft threshold, the fast/slow rates, termination of
the up-state, recall and consolidation) are not formalized here.

All results rest only on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace Arche.Foundations.BalancedInhibition

/-- The gate difference at the divisive targets: arousal energy `Ar` plus signed familiarity `Fs`
drives `G` against the absolute load `Ar + Fa`, signed familiarity alone drives `I` against `Fa`,
and the difference is `g Ar (g_L + g (Fa - Fs))` over the product of the two denominators. -/
theorem energyArousal_gateDifference_identity
    (g gL Ar Fs Fa : ℝ) (hg : 0 < g) (hgL : 0 < gL) (hAr : 0 ≤ Ar) (hFa : 0 ≤ Fa) :
    g * (Ar + Fs) / (gL + g * (Ar + Fa)) - g * Fs / (gL + g * Fa) =
      g * Ar * (gL + g * (Fa - Fs)) / ((gL + g * (Ar + Fa)) * (gL + g * Fa)) := by
  have h1 : 0 < gL + g * (Ar + Fa) := by positivity
  have h2 : 0 < gL + g * Fa := by positivity
  rw [div_sub_div _ _ h1.ne' h2.ne']
  congr 1
  ring

/-- The gate never inverts: whenever the signed familiarity is bounded by the absolute familiarity,
`|Fs| ≤ Fa`, the gate difference at the divisive targets is nonnegative. -/
theorem energyArousal_gateNeverInverts
    (g gL Ar Fs Fa : ℝ) (hg : 0 < g) (hgL : 0 < gL) (hAr : 0 ≤ Ar) (hFs : |Fs| ≤ Fa) :
    0 ≤ g * (Ar + Fs) / (gL + g * (Ar + Fa)) - g * Fs / (gL + g * Fa) := by
  have hFa : 0 ≤ Fa := (abs_nonneg Fs).trans hFs
  have hdiff : 0 ≤ Fa - Fs := by linarith [le_abs_self Fs]
  rw [energyArousal_gateDifference_identity g gL Ar Fs Fa hg hgL hAr hFa]
  have h1 : 0 < gL + g * (Ar + Fa) := by positivity
  have h2 : 0 < gL + g * Fa := by positivity
  have hnum : 0 ≤ gL + g * (Fa - Fs) := by positivity
  positivity

/-- A gated hop and its neutral inhibitory twin (orientation `-1` on the port's partner product)
hand the port the signed input `g x_a H (G - I)`. -/
theorem twinGatedHop_netSignedInput (g xa H G I : ℝ) :
    (g * (xa * H * G)) + (g * (-1 * (xa * H * I))) = g * xa * H * (G - I) := by
  ring

end Arche.Foundations.BalancedInhibition
