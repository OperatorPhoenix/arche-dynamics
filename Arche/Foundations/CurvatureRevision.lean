import Mathlib

/-!
# Curvature revision and a memory-independent rest basin (`CurvatureRevisionLaws`)

Machine-checked, `0 sorry` statements for the curvature-revision and rest-basin track on the
one-law substrate (`relic/docs/working/curvature-revision-and-strong-rest-2026-12-17/PLAN.md`).
It continues `ChargeCalculusLaws` (the charge calculus, dead by symmetry, the rest rule).

1. **The plaquette field (silent revision of a memory).** Ports `a`, links `H a b`, plaquettes
   `{H a c, H c b, H b a}`. The field a link `(a, b)` receives from its plaquettes is
   `∑ c ≠ a, b, H a c * H c b`.
   `plaquetteField_independent_of_ownLink`: that field does not involve the link itself, so
   changing `H a b` (and `H b a`) leaves it unchanged.
   `consistentConfig_plaquetteField`: on a consistent configuration `H a b = h s_a s_b` with
   port signs `s` it is `(n - 2) h ^ 2` times the link's sign `s_a s_b`.
   `flippedConfig_plaquetteField_majorityCount`: with links negated by signs `e` it is
   `h ^ 2 s_a s_b ((n - 2) - 2 k)`, where `k` counts the triangles through `(a, b)` broken by
   exactly one negation (`e a c * e c b = -1`).
   `flippedConfig_fieldSign_iff_minorityBroken`: so the field has the consistent sign exactly
   when fewer than `(n - 2) / 2` of those triangles are broken. This is the decision rule of one-step
   majority-logic decoding of the complete graph's cut code (each link has `n - 2` orthogonal triangle
   checks). The organism's dynamics are an iterative soft decoder (dead zone, divisive target,
   memory rate); this file does not formalize them, their convergence, or the erasure outcome.

2. **Memory-independent one-step rest bounds.** `superlinearActivity_targetBound`: if every
   interaction touching an activity coordinate `v` has at least two other activity members, then at
   zero input, with every coordinate in `[-1, 1]` and the activity in `[-ρ, ρ]`, the divisive
   target of `v` is at most `(g / g_L) D ρ ^ 2` in absolute value (`D` the number of interactions
   at `v`), whatever the memory coordinates hold.
   `mixedActivity_targetBound`: if instead each such interaction either has at least two other
   activity members or consists of activity only (a nonempty set of other members, all activity),
   the bound is `(g / g_L) (P ρ + D ρ ^ 2)` with `P` the interactions with fewer than two other activity
   members and `D` the rest.
   `mixedActivity_exactRestOneStep`: once that bound is at most the dead zone `tau`, the canonical
   step at rate `1` returns exactly `0` on `v` in one step (soft threshold, any quantizer with
   `Q 0 = 0`).
   `mixedRecursion_reachesAnyLevel`: a nonnegative scalar recursion `a' ≤ lam a + c a ^ 2` started with
   `lam + c a 0 < 1` (that is, `c a 0 < 1 - lam`) reaches any level `ε > 0` (the proof uses that it is
   nonincreasing and decays at least geometrically at ratio `lam + c a 0`; only the reaching is exported).

**Limits.** The bounds of part 2 are one-step bounds on one coordinate's target; that the organism's
sup-norm activity obeys the scalar recursion of the last theorem is not formalized here. The memory
can still sustain a large or long activity pattern (an up-state); nothing here excludes that.

All results rest only on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace Arche.Foundations.CurvatureRevision

/-! ## §1. The plaquette field -/

/-- **The plaquette field on a link does not involve that link.** If two link configurations
agree everywhere except possibly on `(a, b)` and `(b, a)`, the plaquette fields they put on
`(a, b)` are equal. -/
theorem plaquetteField_independent_of_ownLink {n : ℕ} (H H' : Fin n → Fin n → ℝ) (a b : Fin n)
    (hsame : ∀ i j, ¬ ((i = a ∧ j = b) ∨ (i = b ∧ j = a)) → H' i j = H i j) :
    (∑ c ∈ (Finset.univ.erase a).erase b, H' a c * H' c b) =
      ∑ c ∈ (Finset.univ.erase a).erase b, H a c * H c b := by
  refine Finset.sum_congr rfl fun c hc => ?_
  have hcb : c ≠ b := Finset.ne_of_mem_erase hc
  have hca : c ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)
  have h1 : H' a c = H a c := hsame a c (by
    rintro (⟨-, h⟩ | ⟨-, h⟩)
    · exact hcb h
    · exact hca h)
  have h2 : H' c b = H c b := hsame c b (by
    rintro (⟨h, -⟩ | ⟨h, -⟩)
    · exact hca h
    · exact hcb h)
  rw [h1, h2]

/-- Two distinct points of `Fin n` force `2 ≤ n`. -/
private lemma two_le_of_ne {n : ℕ} {a b : Fin n} (hab : a ≠ b) : 2 ≤ n := by
  have ha := a.isLt
  have hb := b.isLt
  have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
  omega

/-- The third vertices of the triangles through `(a, b)` number `n - 2`. -/
private lemma card_erase_erase {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    ((Finset.univ.erase a).erase b).card = n - 2 := by
  rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩),
    Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
  omega

/-- **The plaquette field counts the broken triangles.** With port signs `s` and link negations
`e`, the field on `(a, b)` is `h ^ 2 s_a s_b ((n - 2) - 2 k)`, where `k` is the number of
triangles `(a, c, b)` broken by exactly one negation. -/
theorem flippedConfig_plaquetteField_majorityCount {n : ℕ} (s : Fin n → ℝ)
    (hs : ∀ i, s i * s i = 1) (e : Fin n → Fin n → ℝ) (he : ∀ i j, e i j = 1 ∨ e i j = -1)
    (h : ℝ) (a b : Fin n) (hab : a ≠ b) :
    (∑ c ∈ (Finset.univ.erase a).erase b, (h * e a c * s a * s c) * (h * e c b * s c * s b)) =
      h ^ 2 * (s a * s b) * (((n : ℝ) - 2) -
        2 * ((((Finset.univ.erase a).erase b).filter (fun c => e a c * e c b = -1)).card : ℝ)) := by
  have hterm : ∀ c ∈ (Finset.univ.erase a).erase b,
      (h * e a c * s a * s c) * (h * e c b * s c * s b) =
        h ^ 2 * (s a * s b) * (1 - 2 * (if e a c * e c b = -1 then (1 : ℝ) else 0)) := by
    intro c _
    have hp : e a c * e c b = 1 - 2 * (if e a c * e c b = -1 then (1 : ℝ) else 0) := by
      rcases he a c with h1 | h1 <;> rcases he c b with h2 | h2 <;> rw [h1, h2] <;> norm_num
    linear_combination (h ^ 2 * (s a * s b) * (e a c * e c b)) * hs c + (h ^ 2 * (s a * s b)) * hp
  have hsum : ∑ c ∈ (Finset.univ.erase a).erase b,
      (1 - 2 * (if e a c * e c b = -1 then (1 : ℝ) else 0)) =
        ((n : ℝ) - 2) -
          2 * ((((Finset.univ.erase a).erase b).filter (fun c => e a c * e c b = -1)).card : ℝ) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
      card_erase_erase hab, nsmul_eq_mul, mul_one, Nat.cast_sub (two_le_of_ne hab)]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hsum]

/-- **The consistent configuration.** With no negated link, the plaquette field on `(a, b)` is
`(n - 2) h ^ 2` times the link's sign `s_a s_b`. -/
theorem consistentConfig_plaquetteField {n : ℕ} (s : Fin n → ℝ) (hs : ∀ i, s i * s i = 1)
    (h : ℝ) (a b : Fin n) (hab : a ≠ b) :
    (∑ c ∈ (Finset.univ.erase a).erase b, (h * s a * s c) * (h * s c * s b)) =
      ((n : ℝ) - 2) * h ^ 2 * (s a * s b) := by
  have h4 := flippedConfig_plaquetteField_majorityCount s hs (fun _ _ => (1 : ℝ))
    (fun _ _ => Or.inl rfl) h a b hab
  have hF : (((Finset.univ.erase a).erase b).filter (fun _ => (1 : ℝ) * 1 = -1)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c _
    norm_num
  have hterm : ∀ c ∈ (Finset.univ.erase a).erase b, (h * s a * s c) * (h * s c * s b) =
      (h * 1 * s a * s c) * (h * 1 * s c * s b) := fun c _ => by ring
  rw [Finset.sum_congr rfl hterm, h4, hF, Nat.cast_zero]
  ring

/-- **The field's sign is the consistent one iff a minority of triangles is broken.** For
`h ≠ 0`, the plaquette field on `(a, b)` has the sign `s_a s_b` of the consistent configuration
exactly when twice the number of broken triangles is below `n - 2`. -/
theorem flippedConfig_fieldSign_iff_minorityBroken {n : ℕ} (s : Fin n → ℝ)
    (hs : ∀ i, s i * s i = 1) (e : Fin n → Fin n → ℝ) (he : ∀ i j, e i j = 1 ∨ e i j = -1)
    (h : ℝ) (hh : h ≠ 0) (a b : Fin n) (hab : a ≠ b) :
    0 < (s a * s b) *
        (∑ c ∈ (Finset.univ.erase a).erase b, (h * e a c * s a * s c) * (h * e c b * s c * s b)) ↔
      2 * ((((Finset.univ.erase a).erase b).filter (fun c => e a c * e c b = -1)).card : ℝ) <
        (n : ℝ) - 2 := by
  rw [flippedConfig_plaquetteField_majorityCount s hs e he h a b hab]
  generalize ((((Finset.univ.erase a).erase b).filter (fun c => e a c * e c b = -1)).card : ℝ) = k
  have hss : (s a * s b) * (s a * s b) = 1 := by
    calc (s a * s b) * (s a * s b) = (s a * s a) * (s b * s b) := by ring
      _ = 1 := by rw [hs a, hs b, one_mul]
  have hh2 : 0 < h ^ 2 := lt_of_le_of_ne (sq_nonneg h) (Ne.symm (pow_ne_zero 2 hh))
  have hrw : (s a * s b) * (h ^ 2 * (s a * s b) * (((n : ℝ) - 2) - 2 * k)) =
      h ^ 2 * (((n : ℝ) - 2) - 2 * k) := by
    linear_combination (h ^ 2 * (((n : ℝ) - 2) - 2 * k)) * hss
  rw [hrw]
  constructor
  · intro hpos
    by_contra hcon
    have hle : h ^ 2 * (((n : ℝ) - 2) - 2 * k) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hh2.le (by linarith [not_lt.1 hcon])
    linarith
  · intro hlt
    exact mul_pos hh2 (by linarith)

/-! ## §2. Memory-independent one-step rest bounds -/

/-- A product of coordinates in `[-1, 1]` is at most `ρ ^ k` in absolute value, where `k` counts
the factors in the activity set (each in `[-ρ, ρ]`). -/
private lemma abs_prod_le_pow {V : Type} [DecidableEq V] (S act : Finset V) (z : V → ℝ) (ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hz1 : ∀ w, |z w| ≤ 1) (hzact : ∀ w ∈ act, |z w| ≤ ρ) :
    |∏ w ∈ S, z w| ≤ ρ ^ (S.filter (fun w => w ∈ act)).card := by
  rw [Finset.abs_prod, ← Finset.prod_filter_mul_prod_filter_not S (fun w => w ∈ act)]
  have h1 : ∏ w ∈ S.filter (fun w => w ∈ act), |z w| ≤
      ρ ^ (S.filter (fun w => w ∈ act)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun w _ => abs_nonneg _)
      (fun w hw => hzact w (Finset.mem_filter.1 hw).2)
  have h2 : ∏ w ∈ S.filter (fun w => ¬ w ∈ act), |z w| ≤ 1 :=
    Finset.prod_le_one (fun w _ => abs_nonneg _) (fun w _ => hz1 w)
  calc (∏ w ∈ S.filter (fun w => w ∈ act), |z w|) * ∏ w ∈ S.filter (fun w => ¬ w ∈ act), |z w|
      ≤ ρ ^ (S.filter (fun w => w ∈ act)).card * 1 :=
        mul_le_mul h1 h2 (Finset.prod_nonneg fun w _ => abs_nonneg _) (pow_nonneg hρ0 _)
    _ = ρ ^ (S.filter (fun w => w ∈ act)).card := mul_one _

/-- The divisive target at zero input is at most `g / g_L` times any bound on the sum of the
absolute products. -/
private lemma abs_target_le {V : Type} (F : Finset (Finset V)) (sgn : Finset V → V → ℝ)
    (hsgn : ∀ e w, sgn e w = 1 ∨ sgn e w = -1) (v : V) [DecidableEq V] (g gL : ℝ) (hg : 0 ≤ g)
    (hgL : 0 < gL) (z : V → ℝ) (B : Finset V → ℝ)
    (hB : ∀ e ∈ F, |∏ w ∈ e.erase v, z w| ≤ B e) :
    |(0 + g * ∑ e ∈ F, sgn e v * ∏ w ∈ e.erase v, z w) /
        (gL + |(0:ℝ)| + g * ∑ e ∈ F, |∏ w ∈ e.erase v, z w|)| ≤ g / gL * ∑ e ∈ F, B e := by
  have hA0 : 0 ≤ ∑ e ∈ F, |∏ w ∈ e.erase v, z w| := Finset.sum_nonneg fun e _ => abs_nonneg _
  have hD : gL ≤ gL + |(0:ℝ)| + g * ∑ e ∈ F, |∏ w ∈ e.erase v, z w| := by
    rw [abs_zero, add_zero]
    exact le_add_of_nonneg_right (mul_nonneg hg hA0)
  have hDpos : 0 < gL + |(0:ℝ)| + g * ∑ e ∈ F, |∏ w ∈ e.erase v, z w| := lt_of_lt_of_le hgL hD
  have hnum : |0 + g * ∑ e ∈ F, sgn e v * ∏ w ∈ e.erase v, z w| ≤ g * ∑ e ∈ F, B e := by
    rw [zero_add, abs_mul, abs_of_nonneg hg]
    refine mul_le_mul_of_nonneg_left ?_ hg
    calc |∑ e ∈ F, sgn e v * ∏ w ∈ e.erase v, z w|
        ≤ ∑ e ∈ F, |sgn e v * ∏ w ∈ e.erase v, z w| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ e ∈ F, |∏ w ∈ e.erase v, z w| := Finset.sum_congr rfl fun e _ => by
          rw [abs_mul]
          rcases hsgn e v with h | h <;> rw [h] <;> norm_num
      _ ≤ ∑ e ∈ F, B e := Finset.sum_le_sum hB
  have hB0 : 0 ≤ g * ∑ e ∈ F, B e := (abs_nonneg _).trans hnum
  rw [abs_div, abs_of_pos hDpos]
  calc |0 + g * ∑ e ∈ F, sgn e v * ∏ w ∈ e.erase v, z w| /
        (gL + |(0:ℝ)| + g * ∑ e ∈ F, |∏ w ∈ e.erase v, z w|)
      ≤ (g * ∑ e ∈ F, B e) / (gL + |(0:ℝ)| + g * ∑ e ∈ F, |∏ w ∈ e.erase v, z w|) :=
        div_le_div_of_nonneg_right hnum hDpos.le
    _ ≤ (g * ∑ e ∈ F, B e) / gL := div_le_div_of_nonneg_left hB0 hgL hD
    _ = g / gL * ∑ e ∈ F, B e := by ring

/-- **Superlinear activity: a memory-independent target bound.** If every interaction at an
activity coordinate `v` has at least two other activity members, then at zero input, with every
coordinate in `[-1, 1]` and the activity in `[-ρ, ρ]`, the target of `v` is at most
`(g / g_L) D ρ ^ 2` in absolute value, whatever the memory coordinates hold. -/
theorem superlinearActivity_targetBound {V : Type} [DecidableEq V] (E : Finset (Finset V))
    (sgn : Finset V → V → ℝ) (hsgn : ∀ e w, sgn e w = 1 ∨ sgn e w = -1) (act : Finset V) (v : V)
    (hsup : ∀ e ∈ E, v ∈ e → 2 ≤ ((e.erase v).filter (fun w => w ∈ act)).card) (g gL ρ : ℝ)
    (hg : 0 ≤ g) (hgL : 0 < gL) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (z : V → ℝ)
    (hz1 : ∀ w, |z w| ≤ 1) (hzact : ∀ w ∈ act, |z w| ≤ ρ) :
    |(0 + g * ∑ e ∈ E.filter (fun e => v ∈ e), sgn e v * ∏ w ∈ e.erase v, z w) /
        (gL + |(0:ℝ)| + g * ∑ e ∈ E.filter (fun e => v ∈ e), |∏ w ∈ e.erase v, z w|)| ≤
      g / gL * (((E.filter (fun e => v ∈ e)).card : ℝ) * ρ ^ 2) := by
  have hB : ∀ e ∈ E.filter (fun e => v ∈ e), |∏ w ∈ e.erase v, z w| ≤ ρ ^ 2 := by
    intro e he
    obtain ⟨heE, hve⟩ := Finset.mem_filter.1 he
    exact (abs_prod_le_pow (e.erase v) act z ρ hρ0 hz1 hzact).trans
      (pow_le_pow_of_le_one hρ0 hρ1 (hsup e heE hve))
  have hT := abs_target_le (E.filter (fun e => v ∈ e)) sgn hsgn v g gL hg hgL z
    (fun _ => ρ ^ 2) hB
  rw [Finset.sum_const, nsmul_eq_mul] at hT
  exact hT

/-- **Mixed activity: the target bound.** If every interaction at an activity coordinate `v` either
has at least two other activity members or consists of activity only, the target of `v` is at
most `(g / g_L) (P ρ + D ρ ^ 2)` in absolute value, with `P` the interactions with fewer than two
other activity members and `D` the others, whatever the memory coordinates hold. -/
theorem mixedActivity_targetBound {V : Type} [DecidableEq V] (E : Finset (Finset V))
    (sgn : Finset V → V → ℝ) (hsgn : ∀ e w, sgn e w = 1 ∨ sgn e w = -1) (act : Finset V) (v : V)
    (hcls : ∀ e ∈ E, v ∈ e → 2 ≤ ((e.erase v).filter (fun w => w ∈ act)).card ∨
      ((e.erase v).Nonempty ∧ e.erase v ⊆ act))
    (g gL ρ : ℝ) (hg : 0 ≤ g) (hgL : 0 < gL) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (z : V → ℝ)
    (hz1 : ∀ w, |z w| ≤ 1) (hzact : ∀ w ∈ act, |z w| ≤ ρ) :
    |(0 + g * ∑ e ∈ E.filter (fun e => v ∈ e), sgn e v * ∏ w ∈ e.erase v, z w) /
        (gL + |(0:ℝ)| + g * ∑ e ∈ E.filter (fun e => v ∈ e), |∏ w ∈ e.erase v, z w|)| ≤
      g / gL * ((((E.filter (fun e => v ∈ e)).filter
          (fun e => ((e.erase v).filter (fun w => w ∈ act)).card < 2)).card : ℝ) * ρ +
        (((E.filter (fun e => v ∈ e)).filter
          (fun e => 2 ≤ ((e.erase v).filter (fun w => w ∈ act)).card)).card : ℝ) * ρ ^ 2) := by
  have hB : ∀ e ∈ E.filter (fun e => v ∈ e), |∏ w ∈ e.erase v, z w| ≤
      if ((e.erase v).filter (fun w => w ∈ act)).card < 2 then ρ else ρ ^ 2 := by
    intro e he
    obtain ⟨heE, hve⟩ := Finset.mem_filter.1 he
    have hP := abs_prod_le_pow (e.erase v) act z ρ hρ0 hz1 hzact
    split_ifs with hlt
    · rcases hcls e heE hve with h2 | ⟨hne, hsub⟩
      · omega
      · have hfeq : (e.erase v).filter (fun w => w ∈ act) = e.erase v :=
          Finset.filter_true_of_mem fun w hw => hsub hw
        have hk : 1 ≤ ((e.erase v).filter (fun w => w ∈ act)).card := by
          rw [hfeq]
          exact hne.card_pos
        calc |∏ w ∈ e.erase v, z w| ≤ ρ ^ ((e.erase v).filter (fun w => w ∈ act)).card := hP
          _ ≤ ρ ^ 1 := pow_le_pow_of_le_one hρ0 hρ1 hk
          _ = ρ := pow_one ρ
    · exact hP.trans (pow_le_pow_of_le_one hρ0 hρ1 (not_lt.1 hlt))
  have hT := abs_target_le (E.filter (fun e => v ∈ e)) sgn hsgn v g gL hg hgL z
    (fun e => if ((e.erase v).filter (fun w => w ∈ act)).card < 2 then ρ else ρ ^ 2) hB
  have hfq : (E.filter (fun e => v ∈ e)).filter
        (fun e => ¬ (((e.erase v).filter (fun w => w ∈ act)).card < 2)) =
      (E.filter (fun e => v ∈ e)).filter
        (fun e => 2 ≤ ((e.erase v).filter (fun w => w ∈ act)).card) :=
    Finset.filter_congr fun _ _ => not_lt
  rw [Finset.sum_ite, hfq, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at hT
  exact hT

/-- **Exact rest in one step.** Under the mixed hypothesis, once the target bound is at most the
dead zone `tau`, the canonical step at rate `1` and zero input returns exactly `0` on `v`, whatever
the memory coordinates hold. -/
theorem mixedActivity_exactRestOneStep {V : Type} [DecidableEq V] (E : Finset (Finset V))
    (sgn : Finset V → V → ℝ) (hsgn : ∀ e w, sgn e w = 1 ∨ sgn e w = -1) (act : Finset V) (v : V)
    (hcls : ∀ e ∈ E, v ∈ e → 2 ≤ ((e.erase v).filter (fun w => w ∈ act)).card ∨
      ((e.erase v).Nonempty ∧ e.erase v ⊆ act))
    (g gL ρ : ℝ) (hg : 0 ≤ g) (hgL : 0 < gL) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (z : V → ℝ)
    (hz1 : ∀ w, |z w| ≤ 1) (hzact : ∀ w ∈ act, |z w| ≤ ρ) (tau : ℝ) (htau : 0 ≤ tau)
    (hsmall : g / gL * ((((E.filter (fun e => v ∈ e)).filter
          (fun e => ((e.erase v).filter (fun w => w ∈ act)).card < 2)).card : ℝ) * ρ +
        (((E.filter (fun e => v ∈ e)).filter
          (fun e => 2 ≤ ((e.erase v).filter (fun w => w ∈ act)).card)).card : ℝ) * ρ ^ 2) ≤ tau)
    (Q : ℝ → ℝ) (hQ0 : Q 0 = 0) :
    let shrink : ℝ → ℝ := fun x => if tau < x then x - tau else if x < -tau then x + tau else 0
    Q (shrink (z v + 1 * ((0 + g * ∑ e ∈ E.filter (fun e => v ∈ e), sgn e v * ∏ w ∈ e.erase v, z w) /
      (gL + |(0:ℝ)| + g * ∑ e ∈ E.filter (fun e => v ∈ e), |∏ w ∈ e.erase v, z w|) - z v))) = 0 := by
  intro shrink
  -- `htau` is kept as written; it is implied by `hsmall` (the bound is nonnegative) and the
  -- proof does not need it.
  have _htau : 0 ≤ tau := htau
  have hle := (mixedActivity_targetBound E sgn hsgn act v hcls g gL ρ hg hgL hρ0 hρ1 z hz1
    hzact).trans hsmall
  generalize (0 + g * ∑ e ∈ E.filter (fun e => v ∈ e), sgn e v * ∏ w ∈ e.erase v, z w) /
      (gL + |(0:ℝ)| + g * ∑ e ∈ E.filter (fun e => v ∈ e), |∏ w ∈ e.erase v, z w|) = T at hle ⊢
  have harg : z v + 1 * (T - z v) = T := by ring
  have hT := abs_le.1 hle
  have hshrink : shrink T = 0 := by
    show (if tau < T then T - tau else if T < -tau then T + tau else 0) = 0
    rw [if_neg (not_lt.2 hT.2), if_neg (not_lt.2 hT.1)]
  rw [harg, hshrink, hQ0]

/-- **A mixed recursion started in its basin reaches any level.** A nonnegative sequence with
`a (t + 1) ≤ lam a t + c (a t) ^ 2` and `lam + c a 0 < 1` is at most `(lam + c a 0) ^ t a 0`, so it
falls below every `ε > 0`. -/
theorem mixedRecursion_reachesAnyLevel (a : ℕ → ℝ) (lam c : ℝ) (hlam : 0 ≤ lam) (hc : 0 ≤ c)
    (ha0 : 0 ≤ a 0) (hstep : ∀ t, 0 ≤ a (t + 1) ∧ a (t + 1) ≤ lam * a t + c * a t ^ 2)
    (hstart : lam + c * a 0 < 1) : ∀ ε > 0, ∃ T, a T ≤ ε := by
  have hq0 : 0 ≤ lam + c * a 0 := add_nonneg hlam (mul_nonneg hc ha0)
  have hnn : ∀ t, 0 ≤ a t := by
    intro t
    cases t with
    | zero => exact ha0
    | succ t => exact (hstep t).1
  have hgeom : ∀ t, a t ≤ (lam + c * a 0) ^ t * a 0 := by
    intro t
    induction t with
    | zero => rw [pow_zero, one_mul]
    | succ t ih =>
      have hat : a t ≤ a 0 := ih.trans (by
        calc (lam + c * a 0) ^ t * a 0 ≤ 1 * a 0 :=
              mul_le_mul_of_nonneg_right (pow_le_one₀ hq0 hstart.le) ha0
          _ = a 0 := one_mul _)
      calc a (t + 1) ≤ lam * a t + c * a t ^ 2 := (hstep t).2
        _ ≤ (lam + c * a 0) * a t := by
          nlinarith [mul_nonneg (mul_nonneg hc (hnn t)) (sub_nonneg.2 hat)]
        _ ≤ (lam + c * a 0) * ((lam + c * a 0) ^ t * a 0) := mul_le_mul_of_nonneg_left ih hq0
        _ = (lam + c * a 0) ^ (t + 1) * a 0 := by ring
  intro ε hε
  have hpos : 0 < a 0 + 1 := by linarith
  obtain ⟨T, hT⟩ := exists_pow_lt_of_lt_one (div_pos hε hpos) hstart
  refine ⟨T, (hgeom T).trans ?_⟩
  have h1 : (lam + c * a 0) ^ T * a 0 ≤ (lam + c * a 0) ^ T * (a 0 + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hq0 T)
  have h2 : (lam + c * a 0) ^ T * (a 0 + 1) < ε := (lt_div_iff₀ hpos).1 hT
  linarith

end Arche.Foundations.CurvatureRevision
