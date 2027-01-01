import Mathlib

/-!
# Automated Leakage-Driven CEGAR / Moore Quotient Refinement (`Arche.Core.CEGAR`)

Verbatim pure-Mathlib lift of Section 4 (`EQ4`) from canonical
`AtlasTheory.RDT.EquivariantQuotientLiftingAndCEGARRefinement`.
-/

set_option autoImplicit false

namespace Arche.Core.CEGAR

/-! ## Section 4: Automated Leakage-Driven CEGAR / Moore Quotient Refinement (`EQ4`) -/

/-- One automatic Moore / CEGAR quotient refinement step adjoining the next-op images under `ops`. -/
def cegarRefineStep {X Q : Type*} (ops : List (X → X)) (q : X → Q) (x : X) : Q × List Q :=
  (q x, ops.map (fun f => q (f x)))

/-- **CEGAR Step Strictly Splits Every Fiber-Leakage Witness (`EQ4a`):**
    If `q x₁ = q x₂` yet some `f ∈ ops` splits their images (`q (f x₁) ≠ q (f x₂)`), then
    `cegarRefineStep ops q x₁ ≠ cegarRefineStep ops q x₂`. -/
theorem cegar_refine_strictly_splits_leakage {X Q : Type*}
    (ops : List (X → X)) (q : X → Q) (x₁ x₂ : X)
    (f : X → X) (hf : f ∈ ops) (hsplit : q (f x₁) ≠ q (f x₂)) :
    cegarRefineStep ops q x₁ ≠ cegarRefineStep ops q x₂ := by
  intro heq
  have hmap : ops.map (fun g => q (g x₁)) = ops.map (fun g => q (g x₂)) :=
    congrArg Prod.snd heq
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hf
  have hget := congrArg (fun l => l[i.1]?) hmap
  simp only [List.getElem?_map, List.getElem?_eq_getElem i.2, Option.map_some, Option.some.injEq] at hget
  exact hsplit hget

/-- **CEGAR Fixed-Point Stabilization Equals Exact Semiconjugacy Congruence (`EQ4b`):**
    One CEGAR refinement step leaves all equivalence classes of `q` unchanged if and only if
    every `f ∈ ops` respects `q` (`q x₁ = q x₂ → q (f x₁) = q (f x₂)`). -/
theorem cegar_stable_iff_congruence {X Q : Type*}
    (ops : List (X → X)) (q : X → Q) :
    (∀ x₁ x₂ : X, q x₁ = q x₂ → cegarRefineStep ops q x₁ = cegarRefineStep ops q x₂) ↔
      (∀ f ∈ ops, ∀ x₁ x₂ : X, q x₁ = q x₂ → q (f x₁) = q (f x₂)) := by
  constructor
  · intro hstab f hf x₁ x₂ hq
    by_contra hne
    exact cegar_refine_strictly_splits_leakage ops q x₁ x₂ f hf hne (hstab x₁ x₂ hq)
  · intro hcong x₁ x₂ hq
    unfold cegarRefineStep
    refine Prod.ext hq ?_
    exact List.map_congr_left fun f hf => hcong f hf x₁ x₂ hq

/-- **CEGAR Minimality / Never Over-Splits Any True Congruence (`EQ4c`):**
    If `r : X → R` is any finer congruence refining `q` (`r x₁ = r x₂ → q x₁ = q x₂` and
    `∀ f ∈ ops, r x₁ = r x₂ → r (f x₁) = r (f x₂)`), then `r` also refines `cegarRefineStep ops q`. -/
theorem cegar_preserves_finer_congruence {X Q R : Type*}
    (ops : List (X → X)) (q : X → Q) (r : X → R)
    (href : ∀ x₁ x₂, r x₁ = r x₂ → q x₁ = q x₂)
    (hcong : ∀ f ∈ ops, ∀ x₁ x₂, r x₁ = r x₂ → r (f x₁) = r (f x₂)) :
    ∀ x₁ x₂, r x₁ = r x₂ → cegarRefineStep ops q x₁ = cegarRefineStep ops q x₂ := by
  intro x₁ x₂ hr
  unfold cegarRefineStep
  refine Prod.ext (href x₁ x₂ hr) ?_
  exact List.map_congr_left fun f hf => href (f x₁) (f x₂) (hcong f hf x₁ x₂ hr)

end Arche.Core.CEGAR
