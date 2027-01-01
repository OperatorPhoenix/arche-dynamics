import Mathlib

/-!
# Pure One-Law Topological Organism (`OL1–OL7` Rev. 3) Laws (`TopologicalOrganismRev3Laws`)

Machine-checked, `0 sorry` formalization (`[propext, Classical.choice, Quot.sound]`) of eight
structural and dynamical invariants governing uniform single-rate (`r = 1`), pure-integer hypergraph
One-Law Topological Organisms (`OL1–OL7` Rev. 3):

1. **Unit-Box Enclosure & Exact Dark Rest (`OL1`, `OL3.2`):** `shrinkTau_abs_lt_one`,
   `ol1Step_abs_lt_one` (self-contained strict unit-box enclosure),
   and `ol1Step_exactDarkRest_of_gatedTerms`.
2. **Unrestricted Fan-Out Zero Back-Loading (`OL2.3`):** `ol2_unrestrictedFanOut_zeroSenderBackloading`
   and `ol2_unrestrictedFanOut_trajectoryInvariance`.
3. **Discrete-Effector Automorphism Orbit Birth Symmetry (`OL3.4`):**
   `ol3_graphAutomorphism_stepEquivariance` and `ol3_graphAutomorphism_zeroBirth_orbitSymmetry`.
4. **Clone-Column Collapse vs. Topographic Differentiation (`OL4.5`):**
   `ol4_clonedColumns_collapse_allTime` (self-contained functional congruence) and
   `ol4_distinctReceptiveFields_breakCloneSymmetry`.
5. **Algebraic Zero-Arbitrage Closed-Cycle RPE (`OL5.4`):** `ol5_zeroArbitrage_rpe_step_nonpos`,
   `ol5_zeroArbitrage_closedCycle_nonpos`, and `ol5_unexpectedNourishment_rpe_pos`.
6. **Pure-Denominator Shunt Monotonicity, `D2` Disinhibition & Renshaw Contrast (`OL4.3`, `OL6`):**
   `ol4_pureDenominatorShunt_strictAttenuation`, `ol4_daPause_d2_strictDisinhibition`,
   `ol6_renshaw_lateralShunt_strictWinnerOrder`, and `ol6_renshaw_contrastRatio_strictAmplification`.
7. **Uniform-Arity `F1c` Concentrator Tree Scale Invariance (`OL5.5`):**
   `ol5_f1c_uniformArity_fixedPoint_depthIndependent` and `ol5_f1c_mismatchedArity_strictShift`.
8. **Zero-Bypass Basal-Ganglia Cut Necessity (`OL4.4`, `OL5.6`):**
   `ol4_cutSet_zeroes_downstream_when_noBypass` and `ol4_cutSet_lesioned_blocks_downstream_allTime`.

All theorems rest solely on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace Arche.Core

/-! ## §0. Pure-Integer Hypergraph Substrate (`OL1–OL2`) -/

/-- Allowed integer sign `s_e ∈ {-1, 0, +1}` of an `OL2` term (`zero` = pure denominator shunt). -/
inductive TermSign : Type | neg | zero | pos deriving DecidableEq, Repr

/-- Real value of `TermSign`. -/
def TermSign.toReal : TermSign → ℝ | .neg => -1 | .zero => 0 | .pos => 1

lemma TermSign.abs_toReal_le_one (s : TermSign) : |s.toReal| ≤ 1 := by
  cases s <;> norm_num [TermSign.toReal]

/-- Incoming pure-integer monomial term `e = (s_e, m_e, factors)` on `Fin N` (`OL2.1`). -/
structure OneLawTerm (N : ℕ) where
  sign : TermSign
  mult : ℕ
  factors : List (Fin N)
  deriving DecidableEq

/-- Monomial product `p_e(z) = ∏_{j ∈ factors} z_j`. -/
def OneLawTerm.evalProd {N : ℕ} (e : OneLawTerm N) (z : Fin N → ℝ) : ℝ := (e.factors.map z).prod

lemma OneLawTerm.evalProd_eq_zero_of_mem {N : ℕ} (e : OneLawTerm N) (z : Fin N → ℝ)
    {j : Fin N} (hj : j ∈ e.factors) (hz : z j = 0) : e.evalProd z = 0 :=
  List.prod_eq_zero (List.mem_map.2 ⟨j, hj, hz⟩)

lemma OneLawTerm.evalProd_congr {N : ℕ} (e : OneLawTerm N) {z1 z2 : Fin N → ℝ}
    (h : ∀ j ∈ e.factors, z1 j = z2 j) : e.evalProd z1 = e.evalProd z2 := by
  unfold OneLawTerm.evalProd; congr 1; exact List.map_congr_left h

/-- Push a hyperedge term forward along `φ : Fin N → Fin N`. -/
def OneLawTerm.mapFun {N : ℕ} (φ : Fin N → Fin N) (e : OneLawTerm N) : OneLawTerm N :=
  ⟨e.sign, e.mult, e.factors.map φ⟩

lemma OneLawTerm.evalProd_mapFun {N : ℕ} (φ : Fin N → Fin N) (e : OneLawTerm N) (z : Fin N → ℝ) :
    (e.mapFun φ).evalProd z = e.evalProd (z ∘ φ) := by
  unfold OneLawTerm.evalProd OneLawTerm.mapFun; rw [List.map_map]

/-- Static pure-integer One-Law hypergraph on `N` undifferentiated coordinates (`OL1–OL2`). -/
structure OneLawHypergraph (N : ℕ) where incoming : Fin N → List (OneLawTerm N)

/-- Signed numerator sum `S_i(z) = ∑_{e ∈ in(i)} s_e * m_e * p_e(z)`. -/
def OneLawHypergraph.signedSum {N : ℕ} (G : OneLawHypergraph N) (z : Fin N → ℝ) (i : Fin N) : ℝ :=
  ((G.incoming i).map fun e => e.sign.toReal * (e.mult : ℝ) * e.evalProd z).sum

/-- Divisive denominator sum `D_i(z) = ∑_{e ∈ in(i)} m_e * |p_e(z)|`. -/
def OneLawHypergraph.denomSum {N : ℕ} (G : OneLawHypergraph N) (z : Fin N → ℝ) (i : Fin N) : ℝ :=
  ((G.incoming i).map fun e => (e.mult : ℝ) * |e.evalProd z|).sum

/-- Quiet-rest soft-threshold shrinkage `shrink_τ(y)` (`OL1.2`). -/
noncomputable def shrinkTau (tau y : ℝ) : ℝ :=
  if tau < y then y - tau else if y < -tau then y + tau else 0

/-- Pre-shrinkage divisive target `(u_i + g S_i(z)) / (g_L + |u_i| + g D_i(z))`. -/
noncomputable def ol1Target {N : ℕ} (g gL : ℝ) (G : OneLawHypergraph N) (u z : Fin N → ℝ)
    (i : Fin N) : ℝ := (u i + g * G.signedSum z i) / (gL + |u i| + g * G.denomSum z i)

/-- Single synchronous single-rate (`r = 1`) deterministic `OL1` step. -/
noncomputable def ol1Step {N : ℕ} (g gL tau : ℝ) (G : OneLawHypergraph N) (u z : Fin N → ℝ)
    (i : Fin N) : ℝ := shrinkTau tau (ol1Target g gL G u z i)

/-- Synchronous `t`-step `OL1` trajectory from initial state `z0` under input stream `u`. -/
noncomputable def ol1Iter {N : ℕ} (g gL tau : ℝ) (G : OneLawHypergraph N)
    (u : ℕ → Fin N → ℝ) (z0 : Fin N → ℝ) : ℕ → Fin N → ℝ
  | 0 => z0
  | t + 1 => ol1Step g gL tau G (u t) (ol1Iter g gL tau G u z0 t)

private lemma sums_eq_of_perm_mapFun {N : ℕ} (G : OneLawHypergraph N) (φ : Fin N → Fin N)
    (z1 z2 : Fin N → ℝ) (i1 i2 : Fin N)
    (hperm : (G.incoming i1).Perm ((G.incoming i2).map (OneLawTerm.mapFun φ)))
    (hprod : ∀ e ∈ G.incoming i2, (e.mapFun φ).evalProd z1 = e.evalProd z2) :
    G.signedSum z1 i1 = G.signedSum z2 i2 ∧ G.denomSum z1 i1 = G.denomSum z2 i2 := by
  refine ⟨?_, ?_⟩ <;> [unfold OneLawHypergraph.signedSum; unfold OneLawHypergraph.denomSum]
  · rw [hperm.map _ |>.sum_eq, List.map_map]; congr 1
    exact List.map_congr_left fun e he => by dsimp only [Function.comp_apply]; rw [hprod e he]; rfl
  · rw [hperm.map _ |>.sum_eq, List.map_map]; congr 1
    exact List.map_congr_left fun e he => by dsimp only [Function.comp_apply]; rw [hprod e he]; rfl

/-! ## §1. Unit-Box Enclosure & Exact Dark Rest Under Latched Memory (`OL1`, `OL3.2`) -/

/-- Every pure-integer `OL2` hypergraph satisfies `|S_i(z)| ≤ D_i(z)` unconditionally. -/
theorem signedSum_abs_le_denomSum {N : ℕ} (G : OneLawHypergraph N) (z : Fin N → ℝ) (i : Fin N) :
    |G.signedSum z i| ≤ G.denomSum z i := by
  unfold OneLawHypergraph.signedSum OneLawHypergraph.denomSum
  induction G.incoming i with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons]
    have hma : |(e.mult : ℝ)| = (e.mult : ℝ) := abs_of_nonneg (Nat.cast_nonneg e.mult)
    have hterm : |e.sign.toReal * (e.mult : ℝ) * e.evalProd z| ≤ (e.mult : ℝ) * |e.evalProd z| := by
      rw [abs_mul, abs_mul, hma]
      have hm : 0 ≤ (e.mult : ℝ) * |e.evalProd z| := mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
      calc |e.sign.toReal| * (e.mult : ℝ) * |e.evalProd z|
          = |e.sign.toReal| * ((e.mult : ℝ) * |e.evalProd z|) := by ring
        _ ≤ 1 * ((e.mult : ℝ) * |e.evalProd z|) :=
            mul_le_mul_of_nonneg_right e.sign.abs_toReal_le_one hm
        _ = (e.mult : ℝ) * |e.evalProd z| := one_mul _
    exact (abs_add_le _ _).trans (add_le_add hterm ih)

lemma denomSum_nonneg {N : ℕ} (G : OneLawHypergraph N) (z : Fin N → ℝ) (i : Fin N) : 0 ≤ G.denomSum z i :=
  (abs_nonneg _).trans (signedSum_abs_le_denomSum G z i)

lemma shrinkTau_zero {tau : ℝ} (htau : 0 ≤ tau) : shrinkTau tau 0 = 0 := by
  unfold shrinkTau; rw [if_neg (not_lt.2 htau), if_neg (by linarith)]

lemma shrinkTau_abs_le {tau : ℝ} (htau : 0 ≤ tau) (y : ℝ) : |shrinkTau tau y| ≤ |y| := by
  unfold shrinkTau; split_ifs with h1 h2
  · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
  · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
  · simp [abs_nonneg]

/-- **Shrinkage preserves strict `(-1, 1)` unit-box enclosure (`OL1.2`).** -/
theorem shrinkTau_abs_lt_one {tau y : ℝ} (htau : 0 ≤ tau) (hy : |y| < 1) : |shrinkTau tau y| < 1 :=
  (shrinkTau_abs_le htau y).trans_lt hy

/-- **Unconditional strict `(-1, 1)` unit-box enclosure for `ol1Step` (`OL1`, `OL2.2`).**
Self-contained strict `(-1, 1)` unit-box enclosure. -/
theorem ol1Step_abs_lt_one {N : ℕ} (g gL tau : ℝ) (hg : 0 ≤ g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (G : OneLawHypergraph N) (u z : Fin N → ℝ) (i : Fin N) :
    |ol1Step g gL tau G u z i| < 1 := by
  refine shrinkTau_abs_lt_one htau ?_
  have hSA : |G.signedSum z i| ≤ G.denomSum z i := signedSum_abs_le_denomSum G z i
  have hA : 0 ≤ G.denomSum z i := le_trans (abs_nonneg _) hSA
  have hden : 0 < gL + |u i| + g * G.denomSum z i := by nlinarith [abs_nonneg (u i)]
  change |(u i + g * G.signedSum z i) / (gL + |u i| + g * G.denomSum z i)| < 1
  rw [abs_div, abs_of_pos hden, div_lt_one hden]
  have htri : |u i + g * G.signedSum z i| ≤ |u i| + |g * G.signedSum z i| :=
    abs_add_le (u i) (g * G.signedSum z i)
  rw [abs_mul, abs_of_nonneg hg] at htri
  nlinarith

/-- **Exact dark rest under arbitrary latched memory (`OL3.2`).** If `u i = 0` and every active
(`s_e ≠ 0`) incoming term carries a quiescent factor `z j = 0`, `ol1Step` returns exact `0`
regardless of latched internal memory coordinates or active pure-denominator shunts. -/
theorem ol1Step_exactDarkRest_of_gatedTerms {N : ℕ} (g gL tau : ℝ) (htau : 0 ≤ tau)
    (G : OneLawHypergraph N) (u z : Fin N → ℝ) (i : Fin N) (hu : u i = 0)
    (hgated : ∀ e ∈ G.incoming i, e.sign ≠ .zero → ∃ j ∈ e.factors, z j = 0) :
    ol1Step g gL tau G u z i = 0 := by
  have hS : G.signedSum z i = 0 := by
    unfold OneLawHypergraph.signedSum
    refine List.sum_eq_zero fun x hx => ?_
    rcases List.mem_map.1 hx with ⟨e, he, rfl⟩
    by_cases hs : e.sign = .zero
    · simp [hs, TermSign.toReal]
    · obtain ⟨j, hj, hzj⟩ := hgated e he hs
      rw [e.evalProd_eq_zero_of_mem z hj hzj, mul_zero]
  unfold ol1Step ol1Target
  rw [hu, hS, mul_zero, add_zero, zero_div]
  exact shrinkTau_zero htau

/-! ## §2. Unrestricted Fan-Out Zero Back-Loading (`OL2.3`) -/

/-- Append an arbitrary list of directed broadcast edges `(target, term)` to `G`. -/
def OneLawHypergraph.addBroadcastEdges {N : ℕ} (G : OneLawHypergraph N)
    (extras : List (Fin N × OneLawTerm N)) : OneLawHypergraph N :=
  ⟨fun i => G.incoming i ++ (extras.filter fun p => p.1 == i).map Prod.snd⟩

lemma addBroadcastEdges_incoming_eq {N : ℕ} (G : OneLawHypergraph N)
    (extras : List (Fin N × OneLawTerm N)) {o : Fin N} (hno : ∀ p ∈ extras, p.1 ≠ o) :
    (G.addBroadcastEdges extras).incoming o = G.incoming o := by
  unfold OneLawHypergraph.addBroadcastEdges
  have hfilt : (extras.filter fun p => p.1 == o) = [] := by
    rw [List.filter_eq_nil_iff]; intro p hp; simp [hno p hp]
  simp [hfilt]

/-- **Unrestricted fan-out zero sender back-loading (`OL2.3`).** Appending arbitrarily many
outgoing broadcast edges into targets `t ≠ o` (unbounded `deg_out(o)`) leaves `o`'s incoming
sums `(S_o, D_o)` and single-step update identically invariant. -/
theorem ol2_unrestrictedFanOut_zeroSenderBackloading {N : ℕ} (g gL tau : ℝ)
    (G : OneLawHypergraph N) (extras : List (Fin N × OneLawTerm N)) (u z : Fin N → ℝ) (o : Fin N)
    (hno : ∀ p ∈ extras, p.1 ≠ o) :
    (G.addBroadcastEdges extras).signedSum z o = G.signedSum z o ∧
    (G.addBroadcastEdges extras).denomSum z o = G.denomSum z o ∧
    ol1Step g gL tau (G.addBroadcastEdges extras) u z o = ol1Step g gL tau G u z o := by
  have hinc := addBroadcastEdges_incoming_eq G extras hno
  refine ⟨by unfold OneLawHypergraph.signedSum; rw [hinc],
    by unfold OneLawHypergraph.denomSum; rw [hinc],
    by unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum; rw [hinc]⟩

/-- **Unrestricted fan-out trajectory invariance on a protected organ (`OL2.3`).** If `P` is closed
under incoming dependencies and all added broadcast edges target coordinates outside `P`, then the
entire `P`-trajectory is identically invariant for all `t : ℕ`. -/
theorem ol2_unrestrictedFanOut_trajectoryInvariance {N : ℕ} (g gL tau : ℝ)
    (G : OneLawHypergraph N) (extras : List (Fin N × OneLawTerm N)) (P : Finset (Fin N))
    (hclosed : ∀ o ∈ P, ∀ e ∈ G.incoming o, ∀ j ∈ e.factors, j ∈ P)
    (hno : ∀ p ∈ extras, p.1 ∉ P) (u : ℕ → Fin N → ℝ) (z0 : Fin N → ℝ) :
    ∀ t : ℕ, ∀ o ∈ P,
      ol1Iter g gL tau (G.addBroadcastEdges extras) u z0 t o = ol1Iter g gL tau G u z0 t o := by
  intro t; induction t with
  | zero => intro _ _; rfl
  | succ t ih =>
    intro o ho
    set z1 := ol1Iter g gL tau (G.addBroadcastEdges extras) u z0 t
    set z2 := ol1Iter g gL tau G u z0 t
    have hinc := addBroadcastEdges_incoming_eq G extras fun p hp hEq => hno p hp (hEq ▸ ho)
    have hcongr : ∀ e ∈ G.incoming o, e.evalProd z1 = e.evalProd z2 :=
      fun e he => e.evalProd_congr fun j hj => ih j (hclosed o ho e he j hj)
    have hS : (G.addBroadcastEdges extras).signedSum z1 o = G.signedSum z2 o := by
      unfold OneLawHypergraph.signedSum; rw [hinc]; congr 1
      exact List.map_congr_left fun e he => by rw [hcongr e he]
    have hD : (G.addBroadcastEdges extras).denomSum z1 o = G.denomSum z2 o := by
      unfold OneLawHypergraph.denomSum; rw [hinc]; congr 1
      exact List.map_congr_left fun e he => by rw [hcongr e he]
    unfold ol1Iter ol1Step ol1Target; rw [hS, hD]

/-! ## §3. Discrete-Effector Automorphism Orbit Birth Symmetry (`OL3.4`) -/

/-- `π : Fin N ≃ Fin N` is a hypergraph automorphism of `G` when incoming hyperedges of `π i` are a
permutation of the `π`-pushed incoming hyperedges of `i`. -/
def IsHypergraphAut {N : ℕ} (G : OneLawHypergraph N) (π : Fin N ≃ Fin N) : Prop :=
  ∀ i : Fin N, (G.incoming (π i)).Perm ((G.incoming i).map (OneLawTerm.mapFun π))

/-- **Hypergraph automorphism one-step equivariance (`OL3.4`, `OL6`).** -/
theorem ol3_graphAutomorphism_stepEquivariance {N : ℕ} (g gL tau : ℝ)
    (G : OneLawHypergraph N) (π : Fin N ≃ Fin N) (hπ : IsHypergraphAut G π)
    (u z : Fin N → ℝ) (i : Fin N) :
    ol1Step g gL tau G u z (π i) = ol1Step g gL tau G (u ∘ π) (z ∘ π) i := by
  obtain ⟨hS, hD⟩ := sums_eq_of_perm_mapFun G π z (z ∘ π) (π i) i (hπ i)
    fun e _ => e.evalProd_mapFun π z
  unfold ol1Step ol1Target; simp only [Function.comp_apply, hS, hD]

/-- **Discrete-effector automorphism orbit birth symmetry (`OL3.4`).** Under any automorphism `π`
and `π`-invariant sensory stream `u`, the trajectory from zero birth `z₀ = 0` stays constant along
every `π`-orbit for all `t : ℕ` (exact `D_4` / `S_K` discrete-effector birth neutrality). -/
theorem ol3_graphAutomorphism_zeroBirth_orbitSymmetry {N : ℕ} (g gL tau : ℝ)
    (G : OneLawHypergraph N) (π : Fin N ≃ Fin N) (hπ : IsHypergraphAut G π)
    (u : ℕ → Fin N → ℝ) (hu : ∀ t i, u t (π i) = u t i) :
    ∀ t : ℕ, ∀ i : Fin N,
      ol1Iter g gL tau G u (fun _ => 0) t (π i) = ol1Iter g gL tau G u (fun _ => 0) t i := by
  intro t; induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro i; unfold ol1Iter
    rw [ol3_graphAutomorphism_stepEquivariance g gL tau G π hπ,
      show (u t) ∘ π = u t from funext (hu t),
      show (ol1Iter g gL tau G u (fun _ => 0) t) ∘ π = ol1Iter g gL tau G u (fun _ => 0) t from funext ih]

/-! ## §4. Clone-Column Collapse Obstruction vs. Topographic Differentiation (`OL4.5`) -/

/-- **Clone-column collapse obstruction (`OL4.5`).** Two `M`-coordinate macro-columns `colA, colB`
wired with identical incoming templates over shared sources and matching internal column coordinates
under identical drive remain identically equal for all `t : ℕ` from zero birth. Self-contained functional congruence on cloned incoming templates. -/
theorem ol4_clonedColumns_collapse_allTime {N M : ℕ} (g gL tau : ℝ)
    (G : OneLawHypergraph N) (colA colB : Fin M → Fin N) (φ : Fin N → Fin N)
    (hcol : ∀ k : Fin M, φ (colA k) = colB k)
    (hshared : ∀ k : Fin M, ∀ e ∈ G.incoming (colA k), ∀ j ∈ e.factors, (∃ r : Fin M, j = colA r) ∨ φ j = j)
    (hperm : ∀ k : Fin M, (G.incoming (colB k)).Perm ((G.incoming (colA k)).map (OneLawTerm.mapFun φ)))
    (u : ℕ → Fin N → ℝ) (hu : ∀ t : ℕ, ∀ k : Fin M, u t (colB k) = u t (colA k)) :
    ∀ t : ℕ, ∀ k : Fin M,
      ol1Iter g gL tau G u (fun _ => 0) t (colB k) = ol1Iter g gL tau G u (fun _ => 0) t (colA k) := by
  intro t; induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro k; set z := ol1Iter g gL tau G u (fun _ => 0) t
    obtain ⟨hS, hD⟩ := sums_eq_of_perm_mapFun G φ z z (colB k) (colA k) (hperm k) fun e he => by
      rw [e.evalProd_mapFun]; refine e.evalProd_congr fun j hj => ?_
      rcases hshared k e he j hj with ⟨r, rfl⟩ | hfix
      · simp only [Function.comp_apply, hcol r]; exact ih r
      · simp only [Function.comp_apply, hfix]
    have htriple : (u t (colB k), G.signedSum z (colB k), G.denomSum z (colB k)) =
        (u t (colA k), G.signedSum z (colA k), G.denomSum z (colA k)) := by rw [hu t k, hS, hD]
    exact congrArg
      (fun p : ℝ × ℝ × ℝ => shrinkTau tau ((p.1 + g * p.2.1) / (gL + |p.1| + g * p.2.2))) htriple

private lemma divAbs_strictMono {gL : ℝ} (hgL : 0 < gL) {x y : ℝ} (hxy : x < y) :
    x / (gL + |x|) < y / (gL + |y|) := by
  rw [div_lt_div_iff₀ (by linarith [abs_nonneg x]) (by linarith [abs_nonneg y])]
  rcases le_or_gt 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0, abs_of_nonneg (hx0.trans hxy.le)]; nlinarith
  · rcases le_or_gt 0 y with hy0 | hy0
    · rw [abs_of_neg hx0, abs_of_nonneg hy0]; nlinarith
    · rw [abs_of_neg hx0, abs_of_neg hy0]; nlinarith

private lemma shrinkTau_lt_of_lt {tau a b : ℝ} (htau : 0 ≤ tau) (hab : a < b)
    (hfloor : tau < max |a| |b|) : shrinkTau tau a < shrinkTau tau b := by
  unfold shrinkTau
  rcases lt_max_iff.1 hfloor with ha | hb
  · rcases lt_or_ge a 0 with ha0 | ha0
    · rw [abs_of_neg ha0] at ha; split_ifs <;> linarith
    · rw [abs_of_nonneg ha0] at ha; split_ifs <;> linarith
  · rcases lt_or_ge b 0 with hb0 | hb0
    · rw [abs_of_neg hb0] at hb; split_ifs <;> linarith
    · rw [abs_of_nonneg hb0] at hb; split_ifs <;> linarith

/-- **Topographic receptive-field contrast strictly breaks clone collapse at `t = 1` (`OL4.5`).** -/
theorem ol4_distinctReceptiveFields_breakCloneSymmetry {N : ℕ} (g gL tau : ℝ)
    (hgL : 0 < gL) (htau : 0 ≤ tau) (G : OneLawHypergraph N) (u : ℕ → Fin N → ℝ)
    (colA colB : Fin N)
    (hnonemptyA : ∀ e ∈ G.incoming colA, e.factors ≠ [])
    (hnonemptyB : ∀ e ∈ G.incoming colB, e.factors ≠ [])
    (hcontrast : u 0 colA ≠ u 0 colB)
    (hfloor : tau < max (|u 0 colA| / (gL + |u 0 colA|)) (|u 0 colB| / (gL + |u 0 colB|))) :
    ol1Iter g gL tau G u (fun _ => 0) 1 colA ≠ ol1Iter g gL tau G u (fun _ => 0) 1 colB := by
  have evalZero : ∀ i : Fin N, (∀ e ∈ G.incoming i, e.factors ≠ []) →
      ol1Iter g gL tau G u (fun _ => 0) 1 i = shrinkTau tau (u 0 i / (gL + |u 0 i|)) := by
    intro i hne
    have hprod0 : ∀ e ∈ G.incoming i, e.evalProd (fun _ => 0) = 0 := fun e he =>
      let ⟨j, hj⟩ := List.exists_mem_of_ne_nil e.factors (hne e he)
      e.evalProd_eq_zero_of_mem (fun _ => 0) hj rfl
    have hS : G.signedSum (fun _ => 0) i = 0 := List.sum_eq_zero fun x hx => by
      rcases List.mem_map.1 hx with ⟨e, he, rfl⟩; rw [hprod0 e he, mul_zero]
    have hD : G.denomSum (fun _ => 0) i = 0 := List.sum_eq_zero fun x hx => by
      rcases List.mem_map.1 hx with ⟨e, he, rfl⟩; rw [hprod0 e he, abs_zero, mul_zero]
    show shrinkTau tau ((u 0 i + g * G.signedSum (fun _ => 0) i) /
      (gL + |u 0 i| + g * G.denomSum (fun _ => 0) i)) = _
    rw [hS, hD, mul_zero, add_zero, add_zero]
  rw [evalZero colA hnonemptyA, evalZero colB hnonemptyB]
  have hfloor' : tau < max |u 0 colA / (gL + |u 0 colA|)| |u 0 colB / (gL + |u 0 colB|)| := by
    simpa [abs_div, abs_of_pos (by linarith [abs_nonneg (u 0 colA)] : 0 < gL + |u 0 colA|),
      abs_of_pos (by linarith [abs_nonneg (u 0 colB)] : 0 < gL + |u 0 colB|)] using hfloor
  rcases lt_or_gt_of_ne hcontrast with hlt | hgt
  · exact ne_of_lt (shrinkTau_lt_of_lt htau (divAbs_strictMono hgL hlt) hfloor')
  · rw [max_comm] at hfloor'
    exact ne_of_gt (shrinkTau_lt_of_lt htau (divAbs_strictMono hgL hgt) hfloor')

/-! ## §5. Algebraic Zero-Arbitrage Closed-Cycle RPE (`OL5.4`) -/

/-- Structural `F5b`-type RPE readout coordinate (`OL5.4`): every `+1` term carries a nourishment
factor `food`, and every `-1` term is an even square `[j, j]` (`VP_GABA^2`, `LHb^2`). -/
def IsZeroArbitrageRPECoord {N : ℕ} (G : OneLawHypergraph N) (rpe food : Fin N) : Prop :=
  ∀ e ∈ G.incoming rpe,
    (e.sign = .pos → food ∈ e.factors) ∧ (e.sign = .neg → ∃ j : Fin N, e.factors = [j, j])

private lemma list_sum_nonpos : ∀ l : List ℝ, (∀ x ∈ l, x ≤ 0) → l.sum ≤ 0
  | [], _ => by simp
  | x :: xs, h => by simp only [List.sum_cons]; linarith [h x (by simp), list_sum_nonpos xs fun y hy => h y (by simp [hy])]

private lemma shrinkTau_nonpos_of_nonpos {tau y : ℝ} (htau : 0 ≤ tau) (hy : y ≤ 0) : shrinkTau tau y ≤ 0 := by
  unfold shrinkTau; split_ifs with h1 h2 <;> linarith

/-- **Single-step zero-arbitrage RPE ceiling (`OL5.4`).** -/
theorem ol5_zeroArbitrage_rpe_step_nonpos {N : ℕ} (g gL tau : ℝ)
    (hg : 0 ≤ g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (G : OneLawHypergraph N) (rpe food : Fin N) (hrpe : IsZeroArbitrageRPECoord G rpe food)
    (u z : Fin N → ℝ) (hu : u rpe = 0) (hfood : z food = 0) :
    ol1Step g gL tau G u z rpe ≤ 0 := by
  have hS : G.signedSum z rpe ≤ 0 := by
    unfold OneLawHypergraph.signedSum
    refine list_sum_nonpos _ fun x hx => ?_
    rcases List.mem_map.1 hx with ⟨e, he, rfl⟩
    cases hs : e.sign
    · obtain ⟨j, hfac⟩ := (hrpe e he).2 hs
      have hsq : 0 ≤ e.evalProd z := by
        unfold OneLawTerm.evalProd; rw [hfac]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        exact mul_self_nonneg (z j)
      have hm : 0 ≤ (e.mult : ℝ) * e.evalProd z := mul_nonneg (Nat.cast_nonneg _) hsq
      simp only [TermSign.toReal]; linarith
    · simp [TermSign.toReal]
    · rw [e.evalProd_eq_zero_of_mem z ((hrpe e he).1 hs) hfood, mul_zero]
  have hden : 0 < gL + |(0 : ℝ)| + g * G.denomSum z rpe := by
    have hD := denomSum_nonneg G z rpe; positivity
  refine shrinkTau_nonpos_of_nonpos htau ?_
  unfold ol1Target; rw [hu, zero_add]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hg hS) hden.le

/-- **Closed-cycle zero-arbitrage RPE ceiling (`OL5.4`).** Zero nourishment across a length-`T`
trajectory forces `∑ t : Fin T, rpe(t) ≤ 0` (`0` wirehead arbitrage). -/
theorem ol5_zeroArbitrage_closedCycle_nonpos {N T : ℕ} (g gL tau : ℝ)
    (hg : 0 ≤ g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (G : OneLawHypergraph N) (rpe food : Fin N) (hrpe : IsZeroArbitrageRPECoord G rpe food)
    (u z : Fin T → Fin N → ℝ) (hu : ∀ t : Fin T, u t rpe = 0) (hfood : ∀ t : Fin T, z t food = 0) :
    ∑ t : Fin T, ol1Step g gL tau G (u t) (z t) rpe ≤ 0 :=
  Fintype.sum_nonpos fun t =>
    ol5_zeroArbitrage_rpe_step_nonpos g gL tau hg hgL htau G rpe food hrpe (u t) (z t) (hu t) (hfood t)

/-- **Unexpected nourishment yields strictly positive RPE (`OL5.4`).** -/
theorem ol5_unexpectedNourishment_rpe_pos {N : ℕ} (g gL tau : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (G : OneLawHypergraph N) (rpe : Fin N) (u z : Fin N → ℝ)
    (hu : u rpe = 0)
    (hneg0 : ∀ e ∈ G.incoming rpe, e.sign = .neg → e.evalProd z = 0)
    (hposNN : ∀ e ∈ G.incoming rpe, e.sign = .pos → 0 ≤ e.evalProd z)
    (hwit : ∃ e0 ∈ G.incoming rpe, e0.sign = .pos ∧ 0 < e0.mult ∧ 0 < e0.evalProd z) :
    0 < ol1Target g gL G u z rpe ∧
    (tau < ol1Target g gL G u z rpe → 0 < ol1Step g gL tau G u z rpe) := by
  have hS : 0 < G.signedSum z rpe := by
    obtain ⟨e0, he0, hs0, hm0, hp0⟩ := hwit; unfold OneLawHypergraph.signedSum
    have hall : ∀ x ∈ (G.incoming rpe).map (fun e => e.sign.toReal * (e.mult : ℝ) * e.evalProd z), 0 ≤ x := by
      intro x hx; rcases List.mem_map.1 hx with ⟨e, he, rfl⟩; cases hs : e.sign
      · rw [hneg0 e he hs, mul_zero]
      · simp [TermSign.toReal]
      · simp only [TermSign.toReal, one_mul]; exact mul_nonneg (Nat.cast_nonneg _) (hposNN e he hs)
    have hpos0 : 0 < e0.sign.toReal * (e0.mult : ℝ) * e0.evalProd z := by
      rw [hs0]; simp only [TermSign.toReal, one_mul]; exact mul_pos (Nat.cast_pos.2 hm0) hp0
    exact hpos0.trans_le (List.single_le_sum hall _ (List.mem_map.2 ⟨e0, he0, rfl⟩))
  have hden : 0 < gL + |(0 : ℝ)| + g * G.denomSum z rpe := by have hD := denomSum_nonneg G z rpe; positivity
  have htarg : 0 < ol1Target g gL G u z rpe := by unfold ol1Target; rw [hu, zero_add]; exact div_pos (mul_pos hg hS) hden
  exact ⟨htarg, fun hgt => by unfold ol1Step shrinkTau; rw [if_pos hgt]; linarith⟩

/-! ## §6. Pure-Denominator Shunt Monotonicity, `D2` Disinhibition & Renshaw Contrast (`OL4.3`, `OL6`) -/

/-- **Pure-denominator shunt strict attenuation (`OL4.3`).** Appending any active pure-denominator
shunt (`sign = .zero`, `0 < mult`, `evalProd z ≠ 0`) strictly decreases `|ol1Target|` for any
nonzero numerator (`TRN` sleep gating & `F4b` branch pruning). -/
theorem ol4_pureDenominatorShunt_strictAttenuation {N : ℕ} (g gL : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (G : OneLawHypergraph N) (shunt : OneLawTerm N)
    (u z : Fin N → ℝ) (i : Fin N)
    (hsign : shunt.sign = .zero) (hmult : 0 < shunt.mult) (hact : shunt.evalProd z ≠ 0)
    (hnum : u i + g * G.signedSum z i ≠ 0) :
    let G' := G.addBroadcastEdges [(i, shunt)]
    |ol1Target g gL G' u z i| < |ol1Target g gL G u z i| := by
  intro G'
  have hinc : G'.incoming i = G.incoming i ++ [shunt] := by simp [G', OneLawHypergraph.addBroadcastEdges]
  have hS : G'.signedSum z i = G.signedSum z i := by
    unfold OneLawHypergraph.signedSum; rw [hinc, List.map_append, List.sum_append]; simp [hsign, TermSign.toReal]
  have hD : G'.denomSum z i = G.denomSum z i + (shunt.mult : ℝ) * |shunt.evalProd z| := by
    unfold OneLawHypergraph.denomSum; rw [hinc, List.map_append, List.sum_append]; simp
  have hsh : 0 < g * ((shunt.mult : ℝ) * |shunt.evalProd z|) :=
    mul_pos hg (mul_pos (Nat.cast_pos.2 hmult) (abs_pos.2 hact))
  have hdenG : 0 < gL + |u i| + g * G.denomSum z i := by nlinarith [abs_nonneg (u i), denomSum_nonneg G z i]
  have hdenG' : 0 < gL + |u i| + g * G'.denomSum z i := by rw [hD]; linarith
  unfold ol1Target; rw [hS, abs_div, abs_div, abs_of_pos hdenG', abs_of_pos hdenG]
  exact div_lt_div_of_pos_left (abs_pos.2 hnum) hdenG (by rw [hD]; linarith)

/-- **Tonic `DA` pause strictly disinhibits `D2` (`OL4.3`).** Dropping a pure-denominator shunt
`sh_low < sh_high` strictly increases `|y|` (and `|shrinkTau tau y|` above floor). -/
theorem ol4_daPause_d2_strictDisinhibition (g gL tau num D_base sh_low sh_high : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hD : 0 ≤ D_base)
    (hnum : num ≠ 0) (hlow : 0 ≤ sh_low) (hdrop : sh_low < sh_high) :
    let y_high := num / (gL + g * (D_base + sh_high))
    let y_low := num / (gL + g * (D_base + sh_low))
    |y_high| < |y_low| ∧ (tau < |y_low| → |shrinkTau tau y_high| < |shrinkTau tau y_low|) := by
  dsimp only
  have hd_low : 0 < gL + g * (D_base + sh_low) := by nlinarith
  have hd_high : 0 < gL + g * (D_base + sh_high) := by nlinarith
  have hlt : |num / (gL + g * (D_base + sh_high))| < |num / (gL + g * (D_base + sh_low))| := by
    rw [abs_div, abs_div, abs_of_pos hd_high, abs_of_pos hd_low]
    exact div_lt_div_of_pos_left (abs_pos.2 hnum) hd_low (by nlinarith)
  refine ⟨hlt, fun hfloor => ?_⟩
  have shrinkAbs : ∀ y : ℝ, |shrinkTau tau y| = max 0 (|y| - tau) := fun y => by
    unfold shrinkTau
    split_ifs with h1 h2
    · rw [abs_of_pos (by linarith), abs_of_pos (by linarith), max_eq_right (by linarith)]
    · rw [abs_of_neg (by linarith), abs_of_neg (by linarith), max_eq_right (by linarith)]; ring
    · rw [abs_zero, max_eq_left]; have hy : |y| ≤ tau := abs_le.2 ⟨by linarith, by linarith⟩; linarith
  rw [shrinkAbs, shrinkAbs]
  have hpos_low : 0 < |num / (gL + g * (D_base + sh_low))| - tau := by linarith
  rw [max_eq_right hpos_low.le]
  exact max_lt hpos_low (by linarith)

/-- **Symmetric lateral Renshaw shunting preserves strict winner order (`OL6`).** -/
theorem ol6_renshaw_lateralShunt_strictWinnerOrder (g gL a b m : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (hb : 0 < b) (hba : b < a) (hm : 0 ≤ m) :
    b / (gL + g * (b + m * a)) < a / (gL + g * (a + m * b)) := by
  have ha : 0 < a := hb.trans hba
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hgap : 0 < (a - b) * (gL + g * m * (a + b)) := mul_pos (by linarith) (by positivity)
  have hid : a * (gL + g * (b + m * a)) - b * (gL + g * (a + m * b)) =
      (a - b) * (gL + g * m * (a + b)) := by ring
  linarith

/-- **Exact Renshaw contrast-ratio amplification criterion (`OL6`).** Post-Renshaw winner-to-loser
ratio `y_A / y_B` strictly exceeds `a / b` if and only if lateral shunt multiplicity `1 < m`. -/
theorem ol6_renshaw_contrastRatio_strictAmplification (g gL a b m : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (hb : 0 < b) (hba : b < a) (hm : 0 ≤ m) :
    let yA := a / (gL + g * (a + m * b))
    let yB := b / (gL + g * (b + m * a))
    a / b < yA / yB ↔ 1 < m := by
  dsimp only
  have ha : 0 < a := hb.trans hba
  have hdA : 0 < gL + g * (a + m * b) := by positivity
  have hdB : 0 < gL + g * (b + m * a) := by positivity
  have hratio : (a / (gL + g * (a + m * b))) / (b / (gL + g * (b + m * a))) =
      (a / b) * ((gL + g * (b + m * a)) / (gL + g * (a + m * b))) := by
    field_simp [hb.ne', hdA.ne', hdB.ne']
  have hdiff : (gL + g * (b + m * a)) - (gL + g * (a + m * b)) = g * (m - 1) * (a - b) := by ring
  have hga : 0 < g * (a - b) := mul_pos hg (by linarith)
  have hab_pos : 0 < a / b := div_pos ha hb
  rw [hratio]
  constructor
  · intro h
    have h1 : 1 < (gL + g * (b + m * a)) / (gL + g * (a + m * b)) :=
      lt_of_mul_lt_mul_left (by rwa [mul_one] : (a / b) * 1 < _) hab_pos.le
    have h2 : gL + g * (a + m * b) < gL + g * (b + m * a) := (one_lt_div hdA).1 h1
    linarith [pos_of_mul_pos_left (by linarith : 0 < (m - 1) * (g * (a - b))) hga.le]
  · intro hm1
    have h3 : 0 < (m - 1) * (g * (a - b)) := mul_pos (by linarith) hga
    have h1 : 1 < (gL + g * (b + m * a)) / (gL + g * (a + m * b)) :=
      (one_lt_div hdA).2 (by linarith)
    calc a / b = (a / b) * 1 := (mul_one _).symm
      _ < (a / b) * ((gL + g * (b + m * a)) / (gL + g * (a + m * b))) :=
          mul_lt_mul_of_pos_left h1 hab_pos

/-! ## §7. Uniform-Arity `F1c` Concentrator Tree Scale Invariance (`OL5.5`) -/

/-- Single-stage `F1c` arity-`b` concentrator update on nonnegative signal `x`. -/
noncomputable def f1cStep (g gL : ℝ) (b : ℕ) (x : ℝ) : ℝ := (g * ((b : ℝ) * x)) / (gL + g * ((b : ℝ) * x))

/-- Balanced `d`-level uniform-arity `b` `F1c` concentrator tree output on uniform leaf input `x`. -/
noncomputable def f1cTree (g gL : ℝ) (b : ℕ) : ℕ → ℝ → ℝ
  | 0, x => x | d + 1, x => f1cStep g gL b (f1cTree g gL b d x)

/-- Positive equilibrium `z*(b) = (g * b - g_L) / (g * b)` of an arity-`b` `F1c` stage. -/
noncomputable def f1cEquilib (g gL : ℝ) (b : ℕ) : ℝ := (g * (b : ℝ) - gL) / (g * (b : ℝ))

/-- **Depth-independent scale invariance of a balanced uniform-arity `F1c` tree (`OL5.5`).** -/
theorem ol5_f1c_uniformArity_fixedPoint_depthIndependent (g gL : ℝ) (b : ℕ)
    (hgL : 0 < gL) (hsuper : gL < g * (b : ℝ)) :
    0 < f1cEquilib g gL b ∧ f1cEquilib g gL b < 1 ∧
    ∀ d : ℕ, f1cTree g gL b d (f1cEquilib g gL b) = f1cEquilib g gL b := by
  have hgb : 0 < g * (b : ℝ) := hgL.trans hsuper
  have hstep : f1cStep g gL b (f1cEquilib g gL b) = f1cEquilib g gL b := by
    unfold f1cStep f1cEquilib
    rw [show g * ((b : ℝ) * ((g * (b : ℝ) - gL) / (g * (b : ℝ)))) = g * (b : ℝ) - gL by
      rw [← mul_assoc]; exact mul_div_cancel₀ _ hgb.ne',
      show gL + (g * (b : ℝ) - gL) = g * (b : ℝ) by ring]
  refine ⟨div_pos (by linarith) hgb, (div_lt_one hgb).2 (by linarith), fun d => ?_⟩
  induction d with | zero => rfl | succ d ih => unfold f1cTree; rw [ih, hstep]

/-- **Mismatched `F1c` root arity strictly shifts equilibrium and output (`OL5.5`).** -/
theorem ol5_f1c_mismatchedArity_strictShift (g gL : ℝ) (b1 b2 : ℕ)
    (hg : 0 < g) (hgL : 0 < gL) (hsuper : gL < g * (b1 : ℝ)) (hlt : b1 < b2) :
    f1cEquilib g gL b1 < f1cEquilib g gL b2 ∧
    f1cEquilib g gL b1 < f1cStep g gL b2 (f1cEquilib g gL b1) := by
  have hb : (b1 : ℝ) < (b2 : ℝ) := Nat.cast_lt.2 hlt
  have hgb1 : 0 < g * (b1 : ℝ) := hgL.trans hsuper
  have hgb2 : 0 < g * (b2 : ℝ) := hgb1.trans (mul_lt_mul_of_pos_left hb hg)
  have hz1 : 0 < f1cEquilib g gL b1 := div_pos (by linarith) hgb1
  constructor
  · unfold f1cEquilib; rw [div_lt_div_iff₀ hgb1 hgb2]
    have hgap : 0 < gL * g * ((b2 : ℝ) - (b1 : ℝ)) := mul_pos (mul_pos hgL hg) (by linarith)
    linarith [show (g * (b2 : ℝ) - gL) * (g * (b1 : ℝ)) - (g * (b1 : ℝ) - gL) * (g * (b2 : ℝ)) =
      gL * g * ((b2 : ℝ) - (b1 : ℝ)) by ring]
  · have hfix := (ol5_f1c_uniformArity_fixedPoint_depthIndependent g gL b1 hgL hsuper).2.2 1
    calc f1cEquilib g gL b1 = f1cStep g gL b1 (f1cEquilib g gL b1) := hfix.symm
      _ < f1cStep g gL b2 (f1cEquilib g gL b1) := by
          unfold f1cStep; rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          have hgap : 0 < gL * g * f1cEquilib g gL b1 * ((b2 : ℝ) - (b1 : ℝ)) :=
            mul_pos (mul_pos (mul_pos hgL hg) hz1) (by linarith)
          linarith [show g * ((b2 : ℝ) * f1cEquilib g gL b1) * (gL + g * ((b1 : ℝ) * f1cEquilib g gL b1)) -
            g * ((b1 : ℝ) * f1cEquilib g gL b1) * (gL + g * ((b2 : ℝ) * f1cEquilib g gL b1)) =
            gL * g * f1cEquilib g gL b1 * ((b2 : ℝ) - (b1 : ℝ)) by ring]

/-! ## §8. Zero-Bypass Basal-Ganglia Cut Necessity (`OL4.4`, `OL5.6`) -/

/-- **Single-step zero-bypass cut necessity (`OL4.4`, `OL5.6`).** Severing a cut set `C` through
which every active incoming term of `m` passes forces exact `0` downstream output. -/
theorem ol4_cutSet_zeroes_downstream_when_noBypass {N : ℕ} (g gL tau : ℝ) (htau : 0 ≤ tau)
    (G : OneLawHypergraph N) (C : Finset (Fin N)) (u z : Fin N → ℝ) (m : Fin N) (hu : u m = 0)
    (hnoBypass : ∀ e ∈ G.incoming m, e.sign ≠ .zero → ∃ c ∈ C, c ∈ e.factors)
    (hcut : ∀ c ∈ C, z c = 0) :
    ol1Step g gL tau G u z m = 0 :=
  ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G u z m hu fun e he hs =>
    let ⟨c, hcC, hcf⟩ := hnoBypass e he hs; ⟨c, hcf, hcut c hcC⟩

/-- **All-time multi-hop zero-bypass cut necessity (`OL4.4`, `OL5.6`).** Lesioning cut set `C`
(`incoming c = []`) with zero direct bypass into downstream motor region `D` forces exact `0`
across all `d ∈ D` and all `t : ℕ` from zero birth. -/
theorem ol4_cutSet_lesioned_blocks_downstream_allTime {N : ℕ} (g gL tau : ℝ) (htau : 0 ≤ tau)
    (G : OneLawHypergraph N) (C D : Finset (Fin N)) (u : ℕ → Fin N → ℝ)
    (hlesion : ∀ c ∈ C, G.incoming c = []) (hu : ∀ t : ℕ, ∀ i ∈ C ∪ D, u t i = 0)
    (hnoBypass : ∀ d ∈ D, ∀ e ∈ G.incoming d, e.sign ≠ .zero → ∃ j ∈ C ∪ D, j ∈ e.factors) :
    ∀ t : ℕ, ∀ d ∈ D, ol1Iter g gL tau G u (fun _ => 0) t d = 0 := by
  have hall : ∀ t : ℕ, ∀ i ∈ C ∪ D, ol1Iter g gL tau G u (fun _ => 0) t i = 0 := by
    intro t; induction t with
    | zero => intro _ _; rfl
    | succ t ih =>
      intro i hi; rcases Finset.mem_union.1 hi with hc | hd
      · exact ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G (u t) _ i (hu t i hi)
          fun e he => by rw [hlesion i hc] at he; cases he
      · exact ol4_cutSet_zeroes_downstream_when_noBypass g gL tau htau G (C ∪ D) (u t) _ i
          (hu t i hi) (hnoBypass i hd) ih
  exact fun t d hd => hall t d (Finset.mem_union_right C hd)

end Arche.Core
