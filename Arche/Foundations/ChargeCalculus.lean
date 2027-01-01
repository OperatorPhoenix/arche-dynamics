import Mathlib

/-!
# The charge calculus of a one-law organism (`ChargeCalculusLaws`)

Machine-checked, `0 sorry` statements of the three laws of the charge calculus on the one-law
substrate (`relic/docs/working/charge-calculus-interaction-table-2026-12-16/PLAN.md`).

Every coordinate of a one-law organism carries a *charge*: the set of exposed ports whose sign
flip (FD2) flips it. A port carries itself, a relation link between `a` and `b` carries
`{a, b}`, a latch carries nothing. A hyperedge multiplies its members, so it sees the sign
flip of a port once for every member whose charge contains that port. Three things follow.

1. **Charge parity: which interactions are allowed at all.**
   `chargeParity_equivariance_iff`: the product over a hyperedge is unchanged by every choice
   of port signs exactly when every port appears an even number of times among its members'
   charges. So the FD2-equivariant interactions are the zero-sum (cycle) member sets of the charge
   vectors over GF(2) (the minimal ones are the circuits of the charge matroid), and they can be
   generated from the charges instead of typed by hand. Being merely GF(2)-dependent is not enough:
   `{x_a, x_b, H_ab, x_c}` is dependent but sums to `{c}` and is refused.

2. **Dead by symmetry: which coordinates can never wake.** This is a symmetry-preservation
   (Curie) principle and needs no locality: it holds for global flips too. When the flip is of the
   links at a matter-free vertex it is the Z2 gauge transformation there, and the result is the
   deterministic analogue of Elitzur's theorem; elsewhere "Elitzur" is an analogy only.
   `equivariantFlow_invariantBirth_oddCoordinates_vanish`: if every step of a flow commutes
   with a sign flip `τ` and the birth state is fixed by it, the whole trajectory is fixed by it,
   so every coordinate odd under the flip (`τ v = -1`) is exactly `0` on every tick.
   `oneLawStep_evenOverlapFlip_equivariance`: the canonical one-law step (signed divisive
   target, odd quantizer `Q`, soft threshold `shrink` with `tau ≥ 0`) commutes with the
   flip of any coordinate set `T` that meets every hyperedge in an even number of members,
   as long as no input drives `T` (the symmetry is unbroken).
   `oneLaw_deadBySymmetry_zeroBirth`: hence from an empty birth every coordinate of `T` stays
   exactly `0` forever, for every input history that leaves `T` undriven.

3. **Rest rule: which interactions keep exact rest.**
   `oneLaw_restRule_exactRest`: if every hyperedge that contains an activity coordinate
   contains a second one, then at zero input and zero activity each activity coordinate's next
   value is exactly `0`, whatever the memory coordinates hold. This is one-step invariance; that
   zero activity then stays zero is the trivial induction, and convergence to rest after a drive is
   not claimed. The converse direction (a hyperedge with a single activity member lets latched
   memory drive a port at rest) is not formalized here; it is the planted case of the track's E3.

All results rest only on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace Arche.Foundations.ChargeCalculus

/-! ## §1. Charge parity -/

/-- A unit of `ℤ` raised to an even power is `1`. -/
private lemma int_units_pow_of_even {u : ℤˣ} {n : ℕ} (hn : Even n) : u ^ n = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact one_pow n
  · exact hn.neg_one_pow

private lemma int_units_neg_one_ne_one : (-1 : ℤˣ) ≠ 1 := by
  intro h
  have h' := congrArg Units.val h
  norm_num at h'

/-- **Charge parity (FD2 equivariance criterion).** A hyperedge `e` whose member `w` carries the
charge `supp w` is invariant under every port-sign assignment `σ` if and only if every port lies
in the charges of an even number of members. -/
theorem chargeParity_equivariance_iff {P W : Type} [DecidableEq P] [DecidableEq W]
    (supp : W → Finset P) (e : Finset W) :
    (∀ σ : P → ℤˣ, ∏ w ∈ e, ∏ p ∈ supp w, σ p = 1) ↔
      ∀ p : P, Even (e.filter (fun w => p ∈ supp w)).card := by
  constructor
  · intro h p
    have hσ := h (fun q => if q = p then -1 else 1)
    have hinner : ∀ w ∈ e, (∏ q ∈ supp w, (if q = p then (-1 : ℤˣ) else 1)) =
        if p ∈ supp w then -1 else 1 := fun w _ => Finset.prod_ite_eq' (supp w) p (fun _ => -1)
    rw [Finset.prod_congr rfl hinner, Finset.prod_ite, Finset.prod_const_one, mul_one,
      Finset.prod_const] at hσ
    exact (neg_one_pow_eq_one_iff_even int_units_neg_one_ne_one).1 hσ
  · intro h σ
    have hswap : ∀ w p, w ∈ e ∧ p ∈ supp w ↔
        w ∈ e.filter (fun w => p ∈ supp w) ∧ p ∈ e.biUnion supp := by
      intro w p
      simp only [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨hw, hp⟩
        exact ⟨⟨hw, hp⟩, w, hw, hp⟩
      · rintro ⟨⟨hw, hp⟩, _⟩
        exact ⟨hw, hp⟩
    rw [Finset.prod_comm' hswap]
    refine Finset.prod_eq_one fun p _ => ?_
    rw [Finset.prod_const]
    exact int_units_pow_of_even (h p)

/-! ## §2. Equivariant flows from an invariant birth -/

/-- **Odd coordinates of an equivariant flow from an invariant birth vanish.** If every step
`F t` commutes with the sign flip `τ` and the birth `z0` is fixed by `τ`, then every coordinate
with `τ v = -1` is exactly `0` on every tick of the trajectory. -/
theorem equivariantFlow_invariantBirth_oddCoordinates_vanish {V : Type}
    (F : ℕ → (V → ℝ) → (V → ℝ)) (τ : V → ℝ) (hτ : ∀ v, τ v = 1 ∨ τ v = -1)
    (hF : ∀ t z, F t (fun v => τ v * z v) = fun v => τ v * F t z v)
    (z0 : V → ℝ) (h0 : ∀ v, τ v * z0 v = z0 v) :
    ∀ t v, τ v = -1 → (Nat.rec (motive := fun _ => V → ℝ) z0 (fun t z => F t z) t) v = 0 := by
  have hinv : ∀ t, (fun v => τ v * (Nat.rec (motive := fun _ => V → ℝ) z0
      (fun t z => F t z) t) v) = Nat.rec (motive := fun _ => V → ℝ) z0 (fun t z => F t z) t := by
    intro t
    induction t with
    | zero => funext v; exact h0 v
    | succ n ih =>
      show (fun v => τ v * F n (Nat.rec (motive := fun _ => V → ℝ) z0 (fun t z => F t z) n) v) =
        F n (Nat.rec (motive := fun _ => V → ℝ) z0 (fun t z => F t z) n)
      rw [← hF n, ih]
  intro t v hv
  have h := congrFun (hinv t) v
  rcases hτ v with h1 | h1
  · rw [h1] at hv
    norm_num at hv
  · rw [h1] at h
    linarith

/-! ## §3. The one-law step commutes with an even-overlap flip -/

/-- The flip of a coordinate set `T` is a sign. -/
private lemma flip_cases {V : Type} [DecidableEq V] (T : Finset V) (v : V) :
    (if v ∈ T then (-1 : ℝ) else 1) = 1 ∨ (if v ∈ T then (-1 : ℝ) else 1) = -1 := by
  by_cases hv : v ∈ T
  · right; exact if_pos hv
  · left; exact if_neg hv

private lemma flip_mul_self {V : Type} [DecidableEq V] (T : Finset V) (v : V) :
    (if v ∈ T then (-1 : ℝ) else 1) * (if v ∈ T then (-1 : ℝ) else 1) = 1 := by
  rcases flip_cases T v with h | h <;> rw [h] <;> norm_num

/-- The flip multiplies a member set `e` by `(-1) ^ |e ∩ T|`. -/
private lemma prod_flip {V : Type} [DecidableEq V] (T e : Finset V) :
    ∏ w ∈ e, (if w ∈ T then (-1 : ℝ) else 1) = (-1) ^ (e ∩ T).card := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
    Finset.filter_mem_eq_inter]

/-- On a hyperedge that meets `T` evenly, the flip of the other members equals the flip of
the member `v` itself. -/
private lemma prod_erase_flip {V : Type} [DecidableEq V] (T e : Finset V)
    (he : Even (e ∩ T).card) {v : V} (hv : v ∈ e) :
    ∏ w ∈ e.erase v, (if w ∈ T then (-1 : ℝ) else 1) = if v ∈ T then -1 else 1 := by
  have h1 : (if v ∈ T then (-1 : ℝ) else 1) * ∏ w ∈ e.erase v, (if w ∈ T then (-1 : ℝ) else 1) =
      1 := by
    rw [Finset.mul_prod_erase e (fun w => if w ∈ T then (-1 : ℝ) else 1) hv, prod_flip,
      he.neg_one_pow]
  calc ∏ w ∈ e.erase v, (if w ∈ T then (-1 : ℝ) else 1)
      = ((if v ∈ T then (-1 : ℝ) else 1) * (if v ∈ T then (-1 : ℝ) else 1)) *
          ∏ w ∈ e.erase v, (if w ∈ T then (-1 : ℝ) else 1) := by
        rw [flip_mul_self, one_mul]
    _ = (if v ∈ T then (-1 : ℝ) else 1) * ((if v ∈ T then (-1 : ℝ) else 1) *
          ∏ w ∈ e.erase v, (if w ∈ T then (-1 : ℝ) else 1)) := by ring
    _ = if v ∈ T then -1 else 1 := by rw [h1, mul_one]

private lemma prod_erase_flip_mul {V : Type} [DecidableEq V] (T e : Finset V)
    (he : Even (e ∩ T).card) {v : V} (hv : v ∈ e) (z : V → ℝ) :
    ∏ w ∈ e.erase v, ((if w ∈ T then (-1 : ℝ) else 1) * z w) =
      (if v ∈ T then -1 else 1) * ∏ w ∈ e.erase v, z w := by
  rw [Finset.prod_mul_distrib, prod_erase_flip T e he hv]

/-- The soft threshold with `tau ≥ 0` commutes with a sign (the owned `shrink_odd_gauge` in
`SimplicialTopologyLaws`, restated here for the inline `let` form). -/
private lemma shrink_sign {tau : ℝ} (htau : 0 ≤ tau) (s x : ℝ) (hs : s = 1 ∨ s = -1) :
    (if tau < s * x then s * x - tau else if s * x < -tau then s * x + tau else 0) =
      s * (if tau < x then x - tau else if x < -tau then x + tau else 0) := by
  rcases hs with rfl | rfl
  · simp only [one_mul]
  · split_ifs <;> linarith

/-- An odd map commutes with a sign. -/
private lemma odd_sign {Q : ℝ → ℝ} (hQ : ∀ x, Q (-x) = -Q x) (s x : ℝ) (hs : s = 1 ∨ s = -1) :
    Q (s * x) = s * Q x := by
  rcases hs with rfl | rfl
  · simp only [one_mul]
  · simp only [neg_one_mul, hQ]

/-- **The one-law step commutes with every undriven even-overlap flip.** Let `T` meet every
hyperedge in an even number of members and let the input vanish on `T`. Then flipping the sign
of every coordinate of `T` before the canonical one-law step (signed divisive target, soft
threshold with `tau ≥ 0`, odd quantizer `Q`) flips exactly the coordinates of `T` after it. -/
theorem oneLawStep_evenOverlapFlip_equivariance {V : Type} [DecidableEq V]
    (E : Finset (Finset V)) (sgn : Finset V → V → ℝ) (T : Finset V)
    (hT : ∀ e ∈ E, Even (e ∩ T).card) (g gL tau : ℝ) (htau : 0 ≤ tau) (r : V → ℝ)
    (Q : ℝ → ℝ) (hQ : ∀ x, Q (-x) = -Q x) (u z : V → ℝ) (hu : ∀ v ∈ T, u v = 0) :
    let shrink : ℝ → ℝ := fun x => if tau < x then x - tau else if x < -tau then x + tau else 0
    let step : (V → ℝ) → V → ℝ := fun z v =>
      Q (shrink (z v + r v * ((u v + g * ∑ e ∈ E.filter (fun e => v ∈ e), sgn e v * ∏ w ∈ e.erase v, z w) /
        (gL + |u v| + g * ∑ e ∈ E.filter (fun e => v ∈ e), |∏ w ∈ e.erase v, z w|) - z v)))
    ∀ v, step (fun w => (if w ∈ T then -1 else 1) * z w) v = (if v ∈ T then -1 else 1) * step z v := by
  intro shrink step v
  have hs := flip_cases T v
  have huv : u v = (if v ∈ T then (-1 : ℝ) else 1) * u v := by
    by_cases hv : v ∈ T
    · rw [hu v hv, mul_zero]
    · rw [if_neg hv, one_mul]
  have hprod : ∀ e ∈ E.filter (fun e => v ∈ e),
      ∏ w ∈ e.erase v, ((if w ∈ T then (-1 : ℝ) else 1) * z w) =
        (if v ∈ T then (-1 : ℝ) else 1) * ∏ w ∈ e.erase v, z w := by
    intro e he
    rw [Finset.mem_filter] at he
    exact prod_erase_flip_mul T e (hT e he.1) he.2 z
  have hS : ∑ e ∈ E.filter (fun e => v ∈ e),
      sgn e v * ∏ w ∈ e.erase v, ((if w ∈ T then (-1 : ℝ) else 1) * z w) =
      (if v ∈ T then (-1 : ℝ) else 1) *
        ∑ e ∈ E.filter (fun e => v ∈ e), sgn e v * ∏ w ∈ e.erase v, z w := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [hprod e he]
    ring
  have hA : ∑ e ∈ E.filter (fun e => v ∈ e),
      |∏ w ∈ e.erase v, ((if w ∈ T then (-1 : ℝ) else 1) * z w)| =
      ∑ e ∈ E.filter (fun e => v ∈ e), |∏ w ∈ e.erase v, z w| := by
    refine Finset.sum_congr rfl fun e he => ?_
    rw [hprod e he, abs_mul]
    rcases hs with h | h <;> rw [h] <;> norm_num
  have hshrink : ∀ x, shrink ((if v ∈ T then (-1 : ℝ) else 1) * x) =
      (if v ∈ T then (-1 : ℝ) else 1) * shrink x := fun x => shrink_sign htau _ x hs
  simp only [step]
  rw [hS, hA]
  have harg : (if v ∈ T then (-1 : ℝ) else 1) * z v +
      r v * ((u v + g * ((if v ∈ T then (-1 : ℝ) else 1) *
        ∑ e ∈ E.filter (fun e => v ∈ e), sgn e v * ∏ w ∈ e.erase v, z w)) /
        (gL + |u v| + g * ∑ e ∈ E.filter (fun e => v ∈ e), |∏ w ∈ e.erase v, z w|) -
        (if v ∈ T then (-1 : ℝ) else 1) * z v) =
      (if v ∈ T then (-1 : ℝ) else 1) *
        (z v + r v * ((u v + g * ∑ e ∈ E.filter (fun e => v ∈ e), sgn e v * ∏ w ∈ e.erase v, z w) /
        (gL + |u v| + g * ∑ e ∈ E.filter (fun e => v ∈ e), |∏ w ∈ e.erase v, z w|) - z v)) := by
    generalize (if v ∈ T then (-1 : ℝ) else 1) = s at huv ⊢
    generalize (∑ e ∈ E.filter (fun e => v ∈ e), sgn e v * ∏ w ∈ e.erase v, z w) = S
    generalize (gL + |u v| + g * ∑ e ∈ E.filter (fun e => v ∈ e), |∏ w ∈ e.erase v, z w|) = D
    have hnum : u v + g * (s * S) = s * (u v + g * S) := by
      calc u v + g * (s * S) = s * u v + g * (s * S) := by rw [← huv]
        _ = s * (u v + g * S) := by ring
    rw [hnum, mul_div_assoc]
    ring
  rw [harg, hshrink, odd_sign hQ _ _ hs]

/-! ## §4. Dead by symmetry from an empty birth -/

/-- **Dead by symmetry.** If a coordinate set `T` meets every hyperedge
in an even number of members and no input ever drives `T`, then from the empty birth every
coordinate of `T` is exactly `0` on every tick of the one-law flow, for every input history. -/
theorem oneLaw_deadBySymmetry_zeroBirth {V : Type} [DecidableEq V] (E : Finset (Finset V))
    (sgn : Finset V → V → ℝ) (T : Finset V) (hT : ∀ e ∈ E, Even (e ∩ T).card) (g gL tau : ℝ)
    (htau : 0 ≤ tau) (r : V → ℝ) (Q : ℝ → ℝ) (hQ : ∀ x, Q (-x) = -Q x) (u : ℕ → V → ℝ)
    (hu : ∀ t, ∀ v ∈ T, u t v = 0) :
    let shrink : ℝ → ℝ := fun x => if tau < x then x - tau else if x < -tau then x + tau else 0
    let step : ℕ → (V → ℝ) → V → ℝ := fun t z v =>
      Q (shrink (z v + r v * ((u t v + g * ∑ e ∈ E.filter (fun e => v ∈ e), sgn e v * ∏ w ∈ e.erase v, z w) /
        (gL + |u t v| + g * ∑ e ∈ E.filter (fun e => v ∈ e), |∏ w ∈ e.erase v, z w|) - z v)))
    ∀ t, ∀ v ∈ T, (Nat.rec (motive := fun _ => V → ℝ) (fun _ => 0) (fun t z => step t z) t) v = 0 := by
  intro shrink step t v hv
  have hF : ∀ t z, step t (fun v => (if v ∈ T then (-1 : ℝ) else 1) * z v) =
      fun v => (if v ∈ T then (-1 : ℝ) else 1) * step t z v := by
    intro t z
    funext w
    exact oneLawStep_evenOverlapFlip_equivariance E sgn T hT g gL tau htau r Q hQ (u t) z (hu t) w
  exact equivariantFlow_invariantBirth_oddCoordinates_vanish step
    (fun v => if v ∈ T then (-1 : ℝ) else 1) (fun v => flip_cases T v) hF (fun _ => 0)
    (fun _ => mul_zero _) t v (if_pos hv)

/-! ## §5. The rest rule -/

/-- **Rest rule (exact rest at zero input).** If every hyperedge that contains an activity
coordinate contains a second activity coordinate, then at zero input and zero activity the
one-law step returns exactly `0` on every activity coordinate, whatever the other (memory)
coordinates hold. -/
theorem oneLaw_restRule_exactRest {V : Type} [DecidableEq V] (E : Finset (Finset V))
    (sgn : Finset V → V → ℝ) (act : Finset V)
    (hrest : ∀ e ∈ E, ∀ v ∈ e, v ∈ act → ∃ w ∈ e, w ≠ v ∧ w ∈ act) (g gL tau : ℝ)
    (htau : 0 ≤ tau) (r : V → ℝ) (Q : ℝ → ℝ) (hQ0 : Q 0 = 0) (z : V → ℝ)
    (hz : ∀ v ∈ act, z v = 0) :
    let shrink : ℝ → ℝ := fun x => if tau < x then x - tau else if x < -tau then x + tau else 0
    let step : (V → ℝ) → V → ℝ := fun z v =>
      Q (shrink (z v + r v * ((0 + g * ∑ e ∈ E.filter (fun e => v ∈ e), sgn e v * ∏ w ∈ e.erase v, z w) /
        (gL + |(0:ℝ)| + g * ∑ e ∈ E.filter (fun e => v ∈ e), |∏ w ∈ e.erase v, z w|) - z v)))
    ∀ v ∈ act, step z v = 0 := by
  intro shrink step v hv
  have hprod : ∀ e ∈ E.filter (fun e => v ∈ e), ∏ w ∈ e.erase v, z w = 0 := by
    intro e he
    rw [Finset.mem_filter] at he
    obtain ⟨w, hwe, hwv, hwa⟩ := hrest e he.1 v he.2 hv
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hwv, hwe⟩) (hz w hwa)
  have hS : ∑ e ∈ E.filter (fun e => v ∈ e), sgn e v * ∏ w ∈ e.erase v, z w = 0 :=
    Finset.sum_eq_zero fun e he => by rw [hprod e he, mul_zero]
  have hA : ∑ e ∈ E.filter (fun e => v ∈ e), |∏ w ∈ e.erase v, z w| = 0 :=
    Finset.sum_eq_zero fun e he => by rw [hprod e he, abs_zero]
  have hshrink0 : shrink 0 = 0 := by
    show (if tau < 0 then 0 - tau else if (0 : ℝ) < -tau then 0 + tau else 0) = 0
    rw [if_neg (not_lt.2 htau), if_neg (by linarith)]
  simp only [step]
  rw [hS, hA, hz v hv, mul_zero, add_zero, zero_div, sub_zero, mul_zero, add_zero, hshrink0, hQ0]

end Arche.Foundations.ChargeCalculus
