import Arche.Core
import Arche.Calculus.CausalEmergenceAndReadout
import Arche.Core.Async
import Arche.Phase.CTS01_05_PhaseAndQuorum
import Arche.Phase.CTS06_09_DeadzoneAndMinsky

/-!
# Canonical Phase Emergence & Semiconjugacy Laws — Part 3 (`CTS_10`–`CTS_12`)

Pure-law (`0 sorry`, `0` warnings, standard axioms `[Classical.choice, Quot.sound, propext]` only)
resolutions of three foundational architectural questions for the saturating hypergraph law (`THEIA`):

1. **`CTS_10a` & `CTS_10b` (`§1` — Native Single-Tuple Cubic Multiplicity Wall vs. Properly Scoped
   `Seed ⊆ Honest`, Distinct-Tuple `m_e ≤ 8` Two-Copy BFT Realization Under True Byzantine State Overrides):**
   - `cts10a_canonical_single_tuple_cubic_quorum_impossibility_vs_dyadic_and_multicopy_feasibility`:
     at canonical gains `g = 11/32, g_L = 1/2`, proves via `4/27 - z^2(1 - z) = (z + 1/3)(z - 2/3)^2 ≥ 0`
     that **no** single cubic (`k = 3`) tuple with multiplicity `m ≤ 9` (covering all native `1 ≤ m ≤ 8`)
     can sustain any positive state `z > 0` at any `τ ≥ 0`, whereas dyadic `k = 2` single tuples succeed
     at `m = 7 ≤ 8` and `2^3 = 8` distinct cross-copy cubic tuples of per-tuple multiplicity `m = 2 ≤ 8`
     clear `3/4 + τ` across all `0 ≤ τ ≤ 1/16`;
   - `cts10b_properly_scoped_distinct_tuple_native_m_le_8_bft_realization`:
     constructs `bftTwoCopyDistinctTupleHypergraph N (2f + 1) m_unit` on `Fin (N + N)` with **strictly
     distinct factor lists (`Nodup`, `0` duplicate tuples)** and `e.mult = m_unit ≤ 8`. Under true
     Byzantine state overrides (`ol1ByzAsyncIter`, where non-honest coordinates may jump arbitrarily to
     any `[0, 1)` value including instantaneous crash to `0` at every tick), proves with load-bearing
     `Seed ⊆ Honest` (`2f + 1 ≤ Seed.card`, allowing `Honest.card = 2f + 1 + k` for any `k ≥ 1` silent
     honest nodes!) that all honest copies converge into `[zhi, 1)`, alongside the `≤ f + ≤ f` forgery
     wall and the locally scoped `Honest.card ≤ 2f + 1` traitor-abstention converse on the same graph.

2. **`CTS_11a`, `CTS_11b`, & `CTS_11c` (`§2` — Shared-Wiring Non-Quotient Separation, Behavioral
   Quotient Congruence `iff`, & Complete Tensor-Product Fiber-Mean All-State Quotient):**
   - `cts11a_shared_wiring_leader_latch_breaks_behavioral_quotient_at_all_rates`:
     proves that `leaderSharedFiberLatch` (`N ≥ 2`) satisfies both `IsEquitableOneLawQuotient` and
     `CTS_08a` identical incoming wiring (`(1 - r)^t` transverse contraction), **yet** equal-mean
     off-diagonal states `(z_hi, 0, ..., 0)` and `(0, z_hi, 0, ..., 0)` diverge in fiber mean by at
     least `r * z*(τ) > 0` at every `t ≥ 1` and every `r ∈ (0, 1]`;
   - `cts11b_all_state_behavioral_quotient_congruence_iff`:
     characterizes existence of an all-time, all-state macro evolution `Φ ∘ F^t = F̄^t ∘ Φ` over a
     sectioned surjection `Φ : X → Y` if and only if `1`-step `Φ`-congruence holds;
   - `cts11c_complete_tensor_fiber_lift_exact_all_state_multirate_behavioral_quotient`:
     proves that lifting any positive-cone macro hypergraph `G_0` (of arbitrary mixed arities) across
     uniform `M`-fibers via complete cross-fiber tensor expansion makes linear fiber averaging
     `tensorFiberAvg` an **exact all-state, all-rate, all-threshold behavioral quotient from `t = 0`**
     across every arbitrary unsynchronized non-negative micro-state `z_{A0}`.

3. **`CTS_12` (`§3` — Un-Restored Cubic `(19/20)^d` Decay vs. All-Depth `T = 2L - 1` Gain-Restored
   Ternary Quorum-Tree `> 3/5` Margin & Exact Arrival Latency):**
   - `cts12_unrestored_cubic_decay_vs_all_depth_2L_minus_1_gain_restored_quorum_tree_margin`:
     at canonical gains `g = 11/32, g_L = 1/2, m = 8` and `0 ≤ τ ≤ 1/64`, proves via
     `9747(38 - 220x^2 + 209x^3) = (627x + 220)(57x - 40)^2 + 18386 > 0` that un-restored cubic cascades
     contract geometrically as `≤ (19/20)^d x_0 → 0`, whereas the recursive `3^(L + 1)`-leaf
     gain-restored ternary tree (`grTree 3 8 L`, `0` duplicate tuples, `e.mult = 8`, `1 ≤ k ≤ 3`)
     stays `0` for all `t < 2(L + 1) - 1` from resting internals, outputs `0` under any single leaf
     drop, and achieves **`> 3/5 > 1/2`** root output at exact physical latency `T = 2(L + 1) - 1`
     across **all** tree depths `L : ℕ`.
-/

set_option autoImplicit false

namespace Arche.Phase.CTS10_12_CubicQuotientLatency

open Real
open Arche.Core
open Arche.Calculus.CausalEmergenceAndReadout
open Arche.Core.Async
open Arche.Phase.CTS01_05_PhaseAndQuorum
open Arche.Phase.CTS06_09_DeadzoneAndMinsky

private lemma shrinkTau_le_self_of_nonneg {tau y : ℝ}
    (htau : 0 ≤ tau) (hy : 0 ≤ y) : shrinkTau tau y ≤ y := by
  unfold shrinkTau
  split_ifs <;> linarith

private lemma shrinkTau_nonneg_of_nonneg {tau y : ℝ}
    (htau : 0 ≤ tau) (hy : 0 ≤ y) : 0 ≤ shrinkTau tau y := by
  unfold shrinkTau
  split_ifs <;> linarith

private lemma shrinkTau_lt_one_of_lt_one {tau y : ℝ}
    (htau : 0 ≤ tau) (hy0 : 0 ≤ y) (hy1 : y < 1) : shrinkTau tau y < 1 := by
  have hle := shrinkTau_le_self_of_nonneg htau hy0
  linarith

private lemma shrinkTau_mono {tau y1 y2 : ℝ} (hle : y1 ≤ y2) :
    shrinkTau tau y1 ≤ shrinkTau tau y2 := by
  unfold shrinkTau
  split_ifs <;> linarith

private lemma nodup_map_on {α β : Type*} {l : List α} (hl : l.Nodup) (f : α → β)
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    obtain ⟨ha_not, has_nd⟩ := List.nodup_cons.1 hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih has_nd (fun x hx y hy =>
      hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
    intro hmem
    rcases List.mem_map.1 hmem with ⟨y, hy, hfy⟩
    have heq := hinj y (List.mem_cons_of_mem a hy) a List.mem_cons_self hfy
    subst heq
    exact ha_not hy

/-! ## §1. `CTS_10` — Canonical Single-Tuple Cubic Multiplicity Wall vs. Properly Scoped Distinct-Tuple `m ≤ 8` BFT Realization -/

/-- **`CTS_10a` (Canonical Single-Tuple Cubic `m ≤ 9` Quorum Impossibility vs. Dyadic & Distinct-Tuple Feasibility):**
At canonical gains `g = 11/32, g_L = 1/2`:
1. **Single-Tuple Cubic `m ≤ 9` Impossibility Wall:** For every `m ≤ 9` (covering all native `1 ≤ m ≤ 8`),
   every `τ ≥ 0`, and every `z > 0`, `shrink_τ((g m z^3)/(g_L + g m z^3)) < z` (`m ≥ 108/11 ≈ 9.82 > 9`);
2. **Native Dyadic `m = 7 ≤ 8` Self-Holding:** At `k = 2, m = 7 ≤ 8`, `z = 1/2` strictly exceeds `1/2`
   across all `0 ≤ τ ≤ 1/64`;
3. **Two-Copy `2^3 = 8` Distinct-Tuple `m_unit = 2 ≤ 8` Cubic Self-Holding:** `8` distinct cubic tuples
   each of per-tuple multiplicity `2 ≤ 8` (`m_eff = 16`) clear `3/4 + τ` at `z = 3/4` for all `0 ≤ τ ≤ 1/16`. -/
theorem cts10a_canonical_single_tuple_cubic_quorum_impossibility_vs_dyadic_and_multicopy_feasibility
    (g gL : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2) :
    (∀ (m : ℕ), m ≤ 9 → ∀ (tau z : ℝ), 0 ≤ tau → 0 < z →
      shrinkTau tau ((g * ((m : ℝ) * z ^ 3)) / (gL + g * ((m : ℝ) * z ^ 3))) < z) ∧
    (∀ tau : ℝ, 0 ≤ tau → tau ≤ 1 / 64 →
      (1 : ℝ) / 2 < shrinkTau tau ((g * (7 * ((1 : ℝ) / 2) ^ 2)) / (gL + g * (7 * ((1 : ℝ) / 2) ^ 2)))) ∧
    (∀ tau : ℝ, 0 ≤ tau → tau ≤ 1 / 16 →
      (3 : ℝ) / 4 + tau ≤
        (g * (((2 ^ 3 * 2 : ℕ) : ℝ) * ((3 : ℝ) / 4) ^ 3)) /
          (gL + g * (((2 ^ 3 * 2 : ℕ) : ℝ) * ((3 : ℝ) / 4) ^ 3))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m hm tau z htau hz
    have hm_le : (m : ℝ) ≤ 9 := by exact_mod_cast hm
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hnum_nn : 0 ≤ g * ((m : ℝ) * z ^ 3) := by rw [hg]; positivity
    have hden_pos : 0 < gL + g * ((m : ℝ) * z ^ 3) := by rw [hgL]; linarith
    set y := (g * ((m : ℝ) * z ^ 3)) / (gL + g * ((m : ℝ) * z ^ 3))
    have hy_nn : 0 ≤ y := div_nonneg hnum_nn hden_pos.le
    have hsh_le : shrinkTau tau y ≤ y := shrinkTau_le_self_of_nonneg htau hy_nn
    have hy_lt : y < z := by
      dsimp [y]
      rw [div_lt_iff₀ hden_pos]
      have hid_amgm : (4 : ℝ) / 27 - z ^ 2 * (1 - z) = (z + 1 / 3) * (z - 2 / 3) ^ 2 := by ring
      have hsq : 0 ≤ (z - 2 / 3) ^ 2 := sq_nonneg _
      have hpos1 : 0 ≤ z + 1 / 3 := by linarith
      have hprod_le : z ^ 2 * (1 - z) ≤ 4 / 27 := by
        have := mul_nonneg hpos1 hsq
        linarith
      have hgm_bound : g * (m : ℝ) * (z ^ 2 * (1 - z)) ≤ 11 / 24 := by
        rw [hg]
        by_cases hp : 0 ≤ z ^ 2 * (1 - z)
        · have h1 : (m : ℝ) * (z ^ 2 * (1 - z)) ≤ 9 * (4 / 27) :=
            mul_le_mul hm_le hprod_le hp (by norm_num)
          linarith
        · push Not at hp
          have h1 : (m : ℝ) * (z ^ 2 * (1 - z)) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hm_nn hp.le
          linarith
      have hdiff_id :
          z * (gL + g * ((m : ℝ) * z ^ 3)) - g * ((m : ℝ) * z ^ 3) =
            z * (gL - g * (m : ℝ) * (z ^ 2 * (1 - z))) := by ring
      have hgap_pos : (1 : ℝ) / 24 ≤ gL - g * (m : ℝ) * (z ^ 2 * (1 - z)) := by
        rw [hgL]; linarith
      have hpos_prod : 0 < z * (gL - g * (m : ℝ) * (z ^ 2 * (1 - z))) :=
        mul_pos hz (by linarith)
      linarith
    exact lt_of_le_of_lt hsh_le hy_lt
  · intro tau _ htau1
    have hval : (g * (7 * ((1 : ℝ) / 2) ^ 2)) / (gL + g * (7 * ((1 : ℝ) / 2) ^ 2)) = 77 / 141 := by
      rw [hg, hgL]; norm_num
    rw [hval]
    unfold shrinkTau
    rw [if_pos (by linarith)]
    linarith
  · intro tau _ htau1
    have hval :
        (g * (((2 ^ 3 * 2 : ℕ) : ℝ) * ((3 : ℝ) / 4) ^ 3)) /
          (gL + g * (((2 ^ 3 * 2 : ℕ) : ℝ) * ((3 : ℝ) / 4) ^ 3)) = 297 / 361 := by
      rw [hg, hgL]; norm_num
    rw [hval]
    linarith

/-- Micro-copy coordinate `(b, u)` of logical node `u : Fin N` inside `Fin (N + N)`. -/
def bftCopy (N : ℕ) (b : Bool) (u : Fin N) : Fin (N + N) :=
  if b then ⟨N + u.1, by omega⟩ else ⟨u.1, by omega⟩

/-- Logical owner `u : Fin N` of micro-copy `i : Fin (N + N)` (`N ≥ 1`). -/
def bftLogicalOwner (N : ℕ) (i : Fin (N + N)) : Fin N :=
  if hi : i.1 < N then ⟨i.1, hi⟩ else ⟨i.1 - N, by omega⟩

private lemma bftLogicalOwner_copy {N : ℕ} (b : Bool) (u : Fin N) :
    bftLogicalOwner N (bftCopy N b u) = u := by
  cases b <;> dsimp [bftLogicalOwner, bftCopy]
  · rw [dif_pos u.2]
  · rw [dif_neg (by omega)]
    ext; dsimp; omega

private lemma bftCopy_inj {N : ℕ} {b1 b2 : Bool} {u1 u2 : Fin N}
    (h : bftCopy N b1 u1 = bftCopy N b2 u2) : b1 = b2 ∧ u1 = u2 := by
  have hv := congrArg Fin.val h
  cases b1 <;> cases b2 <;> dsimp [bftCopy] at hv
  · exact ⟨rfl, Fin.ext hv⟩
  · omega
  · omega
  · exact ⟨rfl, Fin.ext (by omega)⟩

/-- True Byzantine asynchronous step on `Fin (N + N)`: coordinates belonging to `Honest` obey the
honest asynchronous One-Law update (`u = 0`), while non-honest coordinates may be overwritten by an
adversary to **arbitrary** values `byzVal i ∈ [0, 1)` (including instantaneous crash to `0`). -/
noncomputable def ol1ByzAsyncStep {N : ℕ} (Honest : Finset (Fin N)) (g gL tau : ℝ)
    (G : OneLawHypergraph (N + N)) (S : Fin (N + N) → Bool) (r : Fin (N + N) → ℝ)
    (byzVal : Fin (N + N) → ℝ) (z : Fin (N + N) → ℝ) (i : Fin (N + N)) : ℝ :=
  if bftLogicalOwner N i ∈ Honest then
    if S i then (1 - r i) * z i + r i * ol1Step g gL tau G (fun _ => 0) z i else z i
  else
    byzVal i

/-- `t`-step true Byzantine asynchronous trajectory on `Fin (N + N)`. -/
noncomputable def ol1ByzAsyncIter {N : ℕ} (Honest : Finset (Fin N)) (g gL tau : ℝ)
    (G : OneLawHypergraph (N + N)) (S : ℕ → Fin (N + N) → Bool) (r : ℕ → Fin (N + N) → ℝ)
    (byzVal : ℕ → Fin (N + N) → ℝ) (z0 : Fin (N + N) → ℝ) : ℕ → Fin (N + N) → ℝ
  | 0 => z0
  | t + 1 => ol1ByzAsyncStep Honest g gL tau G (S t) (r t) (byzVal t)
      (ol1ByzAsyncIter Honest g gL tau G S r byzVal z0 t)

/-- All Boolean bit-vectors of exact length `q` (`2^q` distinct vectors). -/
def boolVectors : ℕ → List (List Bool)
  | 0 => [[]]
  | q + 1 => (boolVectors q).map (false :: ·) ++ (boolVectors q).map (true :: ·)

private lemma boolVectors_mem_len : ∀ {q : ℕ} {bs : List Bool},
    bs ∈ boolVectors q → bs.length = q
  | 0, bs, h => by
    simp only [boolVectors, List.mem_singleton] at h
    subst h; rfl
  | q + 1, bs, h => by
    simp only [boolVectors, List.mem_append, List.mem_map] at h
    rcases h with ⟨bs', hm, rfl⟩ | ⟨bs', hm, rfl⟩
    · simp [boolVectors_mem_len hm]
    · simp [boolVectors_mem_len hm]

private lemma boolVectors_length : ∀ q : ℕ, (boolVectors q).length = 2 ^ q
  | 0 => rfl
  | q + 1 => by
    simp only [boolVectors, List.length_append, List.length_map, boolVectors_length q, pow_succ']
    omega

private lemma boolVectors_nodup : ∀ q : ℕ, (boolVectors q).Nodup
  | 0 => by simp [boolVectors]
  | q + 1 => by
    dsimp [boolVectors]
    refine List.nodup_append.2 ⟨?_, ?_, ?_⟩
    · exact (boolVectors_nodup q).map fun _ _ h => (List.cons.inj h).2
    · exact (boolVectors_nodup q).map fun _ _ h => (List.cons.inj h).2
    · intro x hx y hy hxy
      rcases List.mem_map.1 hx with ⟨_, _, rfl⟩
      rcases List.mem_map.1 hy with ⟨_, _, rfl⟩
      exact Bool.false_ne_true (List.cons.inj hxy).1

private lemma sublistsOfLen_spec' {α : Type*} :
    ∀ {q : ℕ} {l : List α}, l.Nodup → ∀ {fs : List α},
      fs ∈ sublistsOfLen q l → fs.length = q ∧ fs.Nodup ∧ (∀ y ∈ fs, y ∈ l)
  | 0, _, _, fs, hmem => by
    simp only [sublistsOfLen, List.mem_singleton] at hmem
    subst hmem
    exact ⟨rfl, List.nodup_nil, fun _ h => absurd h List.not_mem_nil⟩
  | _ + 1, [], _, _, hmem => by simp [sublistsOfLen] at hmem
  | q + 1, x :: xs, hl, fs, hmem => by
    obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.1 hl
    simp only [sublistsOfLen, List.mem_append, List.mem_map] at hmem
    rcases hmem with ⟨fs', hfs'_mem, rfl⟩ | hmem_tail
    · obtain ⟨hlen, hnd, hsub⟩ := sublistsOfLen_spec' hxs_nd hfs'_mem
      have hx_not_fs' : x ∉ fs' := fun h => hx_not (hsub x h)
      refine ⟨by simp [hlen], List.nodup_cons.2 ⟨hx_not_fs', hnd⟩, ?_⟩
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (hsub y hy')
    · obtain ⟨hlen, hnd, hsub⟩ := sublistsOfLen_spec' hxs_nd hmem_tail
      exact ⟨hlen, hnd, fun y hy => List.mem_cons_of_mem x (hsub y hy)⟩

private lemma sublistsOfLen_nodup {α : Type*} :
    ∀ (q : ℕ) {l : List α}, l.Nodup → (sublistsOfLen q l).Nodup
  | 0, _, _ => by simp [sublistsOfLen]
  | _ + 1, [], _ => by simp [sublistsOfLen]
  | q + 1, x :: xs, hl => by
    obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.1 hl
    dsimp [sublistsOfLen]
    refine List.nodup_append.2 ⟨?_, sublistsOfLen_nodup (q + 1) hxs_nd, ?_⟩
    · exact (sublistsOfLen_nodup q hxs_nd).map fun _ _ h => (List.cons.inj h).2
    · intro l1 h1 l2 h2 heq
      rcases List.mem_map.1 h1 with ⟨fs', _, rfl⟩
      obtain ⟨_, _, hsub2⟩ := sublistsOfLen_spec' hxs_nd h2
      rw [← heq] at hsub2
      exact hx_not (hsub2 x List.mem_cons_self)

private lemma exists_sublistsOfLen_subset' {α : Type*} [DecidableEq α] :
    ∀ (q : ℕ) (l : List α) (S : Finset α),
      l.Nodup → (∀ y ∈ S, y ∈ l) → q ≤ S.card →
      ∃ fs ∈ sublistsOfLen q l, ∀ y ∈ fs, y ∈ S
  | 0, _, _, _, _, _ => ⟨[], by simp [sublistsOfLen], by simp⟩
  | q + 1, [], S, _, hSl, hcard => by
    have hEmpty : S = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun y hy =>
      List.not_mem_nil (hSl y hy)
    rw [hEmpty, Finset.card_empty] at hcard
    omega
  | q + 1, x :: xs, S, hl, hSl, hcard => by
    obtain ⟨_, hxs_nd⟩ := List.nodup_cons.1 hl
    by_cases hxS : x ∈ S
    · set S' := S.erase x
      have hS'_sub : ∀ y ∈ S', y ∈ xs := by
        intro y hy
        obtain ⟨hy_ne, hyS⟩ := Finset.mem_erase.1 hy
        rcases List.mem_cons.1 (hSl y hyS) with rfl | hy_xs
        · exact absurd rfl hy_ne
        · exact hy_xs
      have hS'_card : q ≤ S'.card := by
        have hcard_er : S'.card = S.card - 1 := Finset.card_erase_of_mem hxS
        omega
      obtain ⟨fs', hfs'_mem, hfs'_S'⟩ := exists_sublistsOfLen_subset' q xs S' hxs_nd hS'_sub hS'_card
      refine ⟨x :: fs', ?_, ?_⟩
      · simp only [sublistsOfLen, List.mem_append, List.mem_map]
        exact Or.inl ⟨fs', hfs'_mem, rfl⟩
      · intro y hy
        rcases List.mem_cons.1 hy with rfl | hy'
        · exact hxS
        · exact Finset.erase_subset x S (hfs'_S' y hy')
    · have hS_xs : ∀ y ∈ S, y ∈ xs := by
        intro y hy
        rcases List.mem_cons.1 (hSl y hy) with rfl | hy_xs
        · exact absurd hy hxS
        · exact hy_xs
      obtain ⟨fs, hfs_mem, hfs_S⟩ := exists_sublistsOfLen_subset' (q + 1) xs S hxs_nd hS_xs hcard
      refine ⟨fs, ?_, hfs_S⟩
      simp only [sublistsOfLen, List.mem_append]
      exact Or.inr hfs_mem

private lemma zipWith_bftCopy_inj {N : ℕ} :
    ∀ {bs1 bs2 : List Bool} {fs1 fs2 : List (Fin N)},
      bs1.length = fs1.length → bs2.length = fs2.length →
      List.zipWith (bftCopy N) bs1 fs1 = List.zipWith (bftCopy N) bs2 fs2 →
      bs1 = bs2 ∧ fs1 = fs2 := by
  intro bs1
  induction bs1 with
  | nil =>
    intro bs2 fs1 fs2 h1 h2 h
    cases fs1 with
    | nil =>
      cases bs2 with
      | nil =>
        cases fs2 with
        | nil => exact ⟨rfl, rfl⟩
        | cons _ _ => simp at h2
      | cons _ _ =>
        cases fs2 with
        | nil => simp at h2
        | cons _ _ => simp [List.zipWith] at h
    | cons _ _ => simp at h1
  | cons b1 bs1' ih =>
    intro bs2 fs1 fs2 h1 h2 h
    cases fs1 with
    | nil => simp at h1
    | cons u1 fs1' =>
      cases bs2 with
      | nil =>
        cases fs2 with
        | nil => simp [List.zipWith] at h
        | cons _ _ => simp at h2
      | cons b2 bs2' =>
        cases fs2 with
        | nil => simp at h2
        | cons u2 fs2' =>
          simp only [List.zipWith_cons_cons, List.cons.injEq] at h
          obtain ⟨hb, hu⟩ := bftCopy_inj h.1
          obtain ⟨hbs, hfs⟩ := ih (Nat.succ.inj h1) (Nat.succ.inj h2) h.2
          subst hb hu hbs hfs
          exact ⟨rfl, rfl⟩

private lemma nodup_flatMap_of_disjoint {α β : Type*} {l : List α} (f : α → List β)
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a1 ∈ l, ∀ a2 ∈ l, ∀ y, y ∈ f a1 → y ∈ f a2 → a1 = a2) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    obtain ⟨ha_not, has_nd⟩ := List.nodup_cons.1 hl
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf a List.mem_cons_self, ?_, ?_⟩
    · exact ih has_nd (fun x hx => hf x (List.mem_cons_of_mem a hx))
        (fun a1 h1 a2 h2 y hy1 hy2 =>
          hdisj a1 (List.mem_cons_of_mem a h1) a2 (List.mem_cons_of_mem a h2) y hy1 hy2)
    · intro y1 hy1 y2 hy2 heq_y
      subst heq_y
      rcases List.mem_flatMap.1 hy2 with ⟨a2, ha2_mem, hy_a2⟩
      have heq := hdisj a List.mem_cons_self a2 (List.mem_cons_of_mem a ha2_mem) y1 hy1 hy_a2
      subst heq
      exact ha_not ha2_mem

/-- Incoming strictly-distinct-tuple `q`-quorum terms over 2-copy micro-nodes `Fin (N + N)`. -/
def bftTwoCopyTerms (N q m_unit : ℕ) : List (OneLawTerm (N + N)) :=
  (sublistsOfLen q (List.finRange N)).flatMap fun fs =>
    (boolVectors q).map fun bs =>
      ⟨.pos, m_unit, List.zipWith (bftCopy N) bs fs⟩

/-- Constructive 2-copy `q`-quorum BFT hypergraph on `Fin (N + N)` with `0` duplicate factor tuples
and per-tuple multiplicity `m_unit ≤ 8`. -/
def bftTwoCopyDistinctTupleHypergraph (N q m_unit : ℕ) : OneLawHypergraph (N + N) :=
  ⟨fun _ => bftTwoCopyTerms N q m_unit⟩

private lemma zipWith_mem_of_mem_right {N : ℕ} :
    ∀ {bs : List Bool} {fs : List (Fin N)} {u : Fin N},
      bs.length = fs.length → u ∈ fs → ∃ b : Bool, bftCopy N b u ∈ List.zipWith (bftCopy N) bs fs
  | [], [], _, _, hu => by cases hu
  | [], _ :: _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, hlen, _ => by simp at hlen
  | b :: bs, _ :: fs, u, hlen, hu => by
    rcases List.mem_cons.1 hu with rfl | hu_tail
    · exact ⟨b, by simp [List.zipWith]⟩
    · obtain ⟨b', hb'⟩ := zipWith_mem_of_mem_right (Nat.succ.inj hlen) hu_tail
      exact ⟨b', by simp [List.zipWith, hb']⟩

private lemma zipWith_bftCopy_all_mem {N : ℕ} :
    ∀ {bs : List Bool} {fs : List (Fin N)} {j : Fin (N + N)},
      j ∈ List.zipWith (bftCopy N) bs fs → ∃ (b : Bool) (u : Fin N), u ∈ fs ∧ j = bftCopy N b u
  | [], _, _, hj => by simp [List.zipWith] at hj
  | _ :: _, [], _, hj => by simp [List.zipWith] at hj
  | b :: bs, u :: fs, j, hj => by
    simp only [List.zipWith_cons_cons, List.mem_cons] at hj
    rcases hj with rfl | htail
    · exact ⟨b, u, List.mem_cons_self, rfl⟩
    · obtain ⟨b', u', hu', rfl⟩ := zipWith_bftCopy_all_mem htail
      exact ⟨b', u', List.mem_cons_of_mem u hu', rfl⟩

private lemma list_flatMap_sum_ge_mem_of_nonneg {α β : Type*} (l : List α) (g : α → List β)
    (h : β → ℝ) (hnn : ∀ a ∈ l, ∀ b ∈ g a, 0 ≤ h b) {a0 : α} (ha0 : a0 ∈ l) :
    (((g a0).map h).sum) ≤ (((l.flatMap g).map h).sum) := by
  induction l with
  | nil => cases ha0
  | cons a as ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append]
    have ha_nn : 0 ≤ ((g a).map h).sum := List.sum_nonneg fun v hv => by
      rcases List.mem_map.1 hv with ⟨b, hb, rfl⟩
      exact hnn a List.mem_cons_self b hb
    have has_nn : 0 ≤ (((as.flatMap g).map h).sum) := List.sum_nonneg fun v hv => by
      rcases List.mem_map.1 hv with ⟨b, hb, rfl⟩
      rcases List.mem_flatMap.1 hb with ⟨a', ha', hb'⟩
      exact hnn a' (List.mem_cons_of_mem a ha') b hb'
    rcases List.mem_cons.1 ha0 with rfl | hmem
    · linarith
    · have := ih (fun a' ha' b hb => hnn a' (List.mem_cons_of_mem a ha') b hb) hmem
      linarith

private lemma evalProd_const_list {M : ℕ} (facs : List (Fin M)) (z : Fin M → ℝ) (c : ℝ)
    (hconst : ∀ j ∈ facs, z j = c) :
    (facs.map z).prod = c ^ facs.length := by
  induction facs with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    rw [hconst j List.mem_cons_self, ih (fun k hk => hconst k (List.mem_cons_of_mem j hk))]

private lemma list_map_const_sum {α : Type*} (l : List α) (c : ℝ) :
    (l.map fun _ => c).sum = (l.length : ℝ) * c := by
  induction l with
  | nil => simp
  | cons _ xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    push_cast
    ring

/-- **`CTS_10b` (Properly Scoped `Seed ⊆ Honest`, Distinct-Tuple `m_unit ≤ 8` Two-Copy BFT Realization):**
On ONE explicit 2-copy hypergraph `G2 = bftTwoCopyDistinctTupleHypergraph N (2f + 1) m_unit` (`m_unit ≤ 8`):
1. **Strict `MAX_TUPLE_MULT ≤ 8` Distinct-Tuple Legality:** At every coordinate `i`, all incoming factor
   lists are pairwise distinct (`Nodup`, `0` duplicate tuples), positive-cone (`.pos`), of multiplicity
   `m_unit ≤ 8`, and of exact arity `2f + 1` (`3 ≤ 3` at `f = 1`);
2. **Properly Scoped Conflicting-Honest Fair-Async Convergence Under Arbitrary Byzantine State Overrides:**
   For ANY `Seed ⊆ Honest` with `2f + 1 ≤ Seed.card` (allowing arbitrarily many `k ≥ 1` initially silent
   conflicting honest nodes `Honest.card = 2f + 1 + k`!), even when non-honest coordinates are overwritten
   to **arbitrary** `byzVal t j ∈ [0, 1)` (including instantaneous crash to `0`) at every tick, both copies
   of every honest node `h ∈ Honest` converge into `[zhi, 1)` for all `t ≥ T`;
3. **Simultaneous `≤ f` + `≤ f` Split-Honest Forgery Wall (on `G2`):** `≤ f` active honest + `≤ f`
   traitor logical nodes produce exact `0` on `G2`;
4. **Locally Scoped `|Honest| ≤ 2f + 1` Traitor-Abstention Converse (on `G2`):** When `Honest.card ≤ 2f + 1`,
   one silent honest logical node plus abstaining traitors steps every coordinate of `G2` to exact `0`. -/
theorem cts10b_properly_scoped_distinct_tuple_native_m_le_8_bft_realization
    {N : ℕ} (f m_unit : ℕ) (hm_le : m_unit ≤ 8)
    (g gL tau zhi : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hzhi : 0 < zhi)
    (hhold : zhi + tau ≤
      (g * (((2 ^ (2 * f + 1) * m_unit : ℕ) : ℝ) * zhi ^ (2 * f + 1))) /
        (gL + g * (((2 ^ (2 * f + 1) * m_unit : ℕ) : ℝ) * zhi ^ (2 * f + 1)))) :
    let G2 := bftTwoCopyDistinctTupleHypergraph N (2 * f + 1) m_unit
    (∀ i : Fin (N + N),
      ((G2.incoming i).map OneLawTerm.factors).Nodup ∧
      ∀ e ∈ G2.incoming i,
        e.sign = TermSign.pos ∧ e.mult ≤ 8 ∧ e.factors.length = 2 * f + 1) ∧
    (∀ (T : ℕ) (Seed Honest : Finset (Fin N)) (t_sched : Fin (N + N) → ℕ)
        (S : ℕ → Fin (N + N) → Bool) (r byzVal : ℕ → Fin (N + N) → ℝ) (z0 : Fin (N + N) → ℝ),
      Seed ⊆ Honest →
      2 * f + 1 ≤ Seed.card →
      (∀ t i, 0 < r t i) → (∀ t i, r t i ≤ 1) →
      (∀ t i, 0 ≤ byzVal t i) → (∀ t i, byzVal t i < 1) →
      (∀ i, 0 ≤ z0 i) → (∀ i, z0 i < 1) →
      (∀ s ∈ Seed, ∀ b : Bool, zhi ≤ z0 (bftCopy N b s)) →
      (∀ h ∈ Honest, ∀ b : Bool,
        t_sched (bftCopy N b h) < T ∧
        S (t_sched (bftCopy N b h)) (bftCopy N b h) = true ∧
        r (t_sched (bftCopy N b h)) (bftCopy N b h) = 1) →
      ∀ t : ℕ, T ≤ t → ∀ h ∈ Honest, ∀ b : Bool,
        zhi ≤ ol1ByzAsyncIter Honest g gL tau G2 S r byzVal z0 t (bftCopy N b h) ∧
        ol1ByzAsyncIter Honest g gL tau G2 S r byzVal z0 t (bftCopy N b h) < 1) ∧
    (∀ (ActiveHon Byz : Finset (Fin N)) (z_split : Fin (N + N) → ℝ),
      ActiveHon.card ≤ f → Byz.card ≤ f →
      (∀ u_n : Fin N, u_n ∉ ActiveHon ∪ Byz → ∀ b : Bool, z_split (bftCopy N b u_n) = 0) →
      ∀ i : Fin (N + N), ol1Step g gL tau G2 (fun _ => 0) z_split i = 0) ∧
    (∀ (Honest : Finset (Fin N)) (z_abst : Fin (N + N) → ℝ),
      Honest.card ≤ 2 * f + 1 →
      (∃ h0 ∈ Honest, ∀ b : Bool, z_abst (bftCopy N b h0) = 0) →
      (∀ u_n : Fin N, u_n ∉ Honest → ∀ b : Bool, z_abst (bftCopy N b u_n) = 0) →
      ∀ i : Fin (N + N), ol1Step g gL tau G2 (fun _ => 0) z_abst i = 0) := by
  dsimp only
  set q := 2 * f + 1
  set G2 := bftTwoCopyDistinctTupleHypergraph N q m_unit
  have hexc : ∀ i : Fin (N + N), ∀ e ∈ G2.incoming i, e.sign = TermSign.pos := by
    intro i e he
    dsimp [G2, bftTwoCopyDistinctTupleHypergraph, bftTwoCopyTerms] at he
    rcases List.mem_flatMap.1 he with ⟨_, _, hb⟩
    rcases List.mem_map.1 hb with ⟨_, _, rfl⟩
    rfl
  -- Part 1: Strict distinct-tuple (`Nodup`) + `m_unit ≤ 8` + arity `2f + 1`
  have hwf : ∀ i : Fin (N + N),
      ((G2.incoming i).map OneLawTerm.factors).Nodup ∧
      ∀ e ∈ G2.incoming i,
        e.sign = TermSign.pos ∧ e.mult ≤ 8 ∧ e.factors.length = q := by
    intro i
    refine ⟨?_, ?_⟩
    · dsimp [G2, bftTwoCopyDistinctTupleHypergraph, bftTwoCopyTerms]
      rw [List.map_flatMap]
      refine nodup_flatMap_of_disjoint
        (fun fs => ((boolVectors q).map fun bs =>
          (⟨.pos, m_unit, List.zipWith (bftCopy N) bs fs⟩ : OneLawTerm (N + N))).map OneLawTerm.factors)
        (sublistsOfLen_nodup q (List.nodup_finRange N)) ?_ ?_
      · intro fs hfs
        obtain ⟨hlen_fs, _, _⟩ := sublistsOfLen_spec' (List.nodup_finRange N) hfs
        rw [List.map_map]
        refine nodup_map_on (boolVectors_nodup q) _ fun bs1 hbs1 bs2 hbs2 heq => ?_
        dsimp [Function.comp_apply] at heq
        have h1 : bs1.length = fs.length := (boolVectors_mem_len hbs1).trans hlen_fs.symm
        have h2 : bs2.length = fs.length := (boolVectors_mem_len hbs2).trans hlen_fs.symm
        exact (zipWith_bftCopy_inj h1 h2 heq).1
      · intro fs1 hfs1 fs2 hfs2 y hy1 hy2
        obtain ⟨hlen1, _, _⟩ := sublistsOfLen_spec' (List.nodup_finRange N) hfs1
        obtain ⟨hlen2, _, _⟩ := sublistsOfLen_spec' (List.nodup_finRange N) hfs2
        rw [List.map_map] at hy1 hy2
        rcases List.mem_map.1 hy1 with ⟨bs1, hbs1, rfl⟩
        rcases List.mem_map.1 hy2 with ⟨bs2, hbs2, heq⟩
        dsimp [Function.comp_apply] at heq
        have hb1 : bs1.length = fs1.length := (boolVectors_mem_len hbs1).trans hlen1.symm
        have hb2 : bs2.length = fs2.length := (boolVectors_mem_len hbs2).trans hlen2.symm
        exact (zipWith_bftCopy_inj hb1 hb2 heq.symm).2
    · intro e he
      dsimp [G2, bftTwoCopyDistinctTupleHypergraph, bftTwoCopyTerms] at he
      rcases List.mem_flatMap.1 he with ⟨fs, hfs, hb⟩
      rcases List.mem_map.1 hb with ⟨bs, hbs, rfl⟩
      obtain ⟨hlen_fs, _, _⟩ := sublistsOfLen_spec' (List.nodup_finRange N) hfs
      have hlen_bs := boolVectors_mem_len hbs
      refine ⟨rfl, hm_le, ?_⟩
      simp [List.length_zipWith, hlen_bs, hlen_fs]
  -- Part 2: Properly scoped `Seed ⊆ Honest` convergence under true Byzantine state overrides
  have hconv : ∀ (T : ℕ) (Seed Honest : Finset (Fin N)) (t_sched : Fin (N + N) → ℕ)
      (S : ℕ → Fin (N + N) → Bool) (r byzVal : ℕ → Fin (N + N) → ℝ) (z0 : Fin (N + N) → ℝ),
      Seed ⊆ Honest →
      q ≤ Seed.card →
      (∀ t i, 0 < r t i) → (∀ t i, r t i ≤ 1) →
      (∀ t i, 0 ≤ byzVal t i) → (∀ t i, byzVal t i < 1) →
      (∀ i, 0 ≤ z0 i) → (∀ i, z0 i < 1) →
      (∀ s ∈ Seed, ∀ b : Bool, zhi ≤ z0 (bftCopy N b s)) →
      (∀ h ∈ Honest, ∀ b : Bool,
        t_sched (bftCopy N b h) < T ∧
        S (t_sched (bftCopy N b h)) (bftCopy N b h) = true ∧
        r (t_sched (bftCopy N b h)) (bftCopy N b h) = 1) →
      ∀ t : ℕ, T ≤ t → ∀ h ∈ Honest, ∀ b : Bool,
        zhi ≤ ol1ByzAsyncIter Honest g gL tau G2 S r byzVal z0 t (bftCopy N b h) ∧
        ol1ByzAsyncIter Honest g gL tau G2 S r byzVal z0 t (bftCopy N b h) < 1 := by
    intro T Seed Honest t_sched S r byzVal z0 hSeed_sub hSeed_card hr0 hr1 hbyz0 hbyz1
      hz0_nn hz0_lt1 hz0_seed hfair
    set Seed2 : Finset (Fin (N + N)) :=
      Seed.biUnion fun s => {bftCopy N false s, bftCopy N true s}
    have hmem_Seed2 : ∀ (b : Bool) (s : Fin N), s ∈ Seed → bftCopy N b s ∈ Seed2 := by
      intro b s hs
      dsimp [Seed2]
      refine Finset.mem_biUnion.2 ⟨s, hs, ?_⟩
      cases b <;> simp
    set zSeed2 : Fin (N + N) → ℝ := fun j => if j ∈ Seed2 then zhi else 0
    have hzSeed2_nn : ∀ j, 0 ≤ zSeed2 j := fun j => by dsimp [zSeed2]; split_ifs <;> linarith
    have hpull_zSeed2 : ∀ i : Fin (N + N), zhi ≤ ol1Step g gL tau G2 (fun _ => 0) zSeed2 i := by
      intro i
      obtain ⟨fs0, hfs0_mem, hfs0_sub⟩ := exists_sublistsOfLen_subset' q (List.finRange N)
        Seed (List.nodup_finRange N) (fun y _ => List.mem_finRange y) hSeed_card
      obtain ⟨hfs0_len, _, _⟩ := sublistsOfLen_spec' (List.nodup_finRange N) hfs0_mem
      have hSD_eq : G2.signedSum zSeed2 i = G2.denomSum zSeed2 i := by
        unfold OneLawHypergraph.signedSum OneLawHypergraph.denomSum
        congr 1
        refine List.map_congr_left fun e he => ?_
        have hs := hexc i e he
        have hev_nn : 0 ≤ e.evalProd zSeed2 := by
          unfold OneLawTerm.evalProd
          exact List.prod_nonneg fun v hv => by
            rcases List.mem_map.1 hv with ⟨k, _, rfl⟩; exact hzSeed2_nn k
        rw [hs, abs_of_nonneg hev_nn]
        simp [TermSign.toReal]
      let termVal : OneLawTerm (N + N) → ℝ :=
        fun e => e.sign.toReal * (e.mult : ℝ) * e.evalProd zSeed2
      let fiberTerms : List (Fin N) → List (OneLawTerm (N + N)) :=
        fun fs => (boolVectors q).map fun bs => ⟨.pos, m_unit, List.zipWith (bftCopy N) bs fs⟩
      have hS_ge_chunk : ((fiberTerms fs0).map termVal).sum ≤ G2.signedSum zSeed2 i := by
        unfold OneLawHypergraph.signedSum
        dsimp [G2, bftTwoCopyDistinctTupleHypergraph, bftTwoCopyTerms]
        refine list_flatMap_sum_ge_mem_of_nonneg (sublistsOfLen q (List.finRange N))
          fiberTerms termVal (fun fs _ e he => ?_) hfs0_mem
        rcases List.mem_map.1 he with ⟨bs, _, rfl⟩
        dsimp [termVal, TermSign.toReal]
        rw [one_mul]
        refine mul_nonneg (Nat.cast_nonneg _) ?_
        unfold OneLawTerm.evalProd
        exact List.prod_nonneg fun v hv => by
          rcases List.mem_map.1 hv with ⟨k, _, rfl⟩; exact hzSeed2_nn k
      have hchunk_eq : ((fiberTerms fs0).map termVal).sum =
          ((2 ^ q * m_unit : ℕ) : ℝ) * zhi ^ q := by
        dsimp [fiberTerms]
        rw [List.map_map]
        have hconst_map :
            (boolVectors q).map (termVal ∘ fun bs =>
              (⟨.pos, m_unit, List.zipWith (bftCopy N) bs fs0⟩ : OneLawTerm (N + N))) =
            (boolVectors q).map (fun _ => (m_unit : ℝ) * zhi ^ q) := by
          refine List.map_congr_left fun bs hbs => ?_
          have hbs_len := boolVectors_mem_len hbs
          dsimp [Function.comp_apply, termVal, TermSign.toReal, OneLawTerm.evalProd]
          rw [one_mul]
          have hprod : ((List.zipWith (bftCopy N) bs fs0).map zSeed2).prod = zhi ^ q := by
            rw [evalProd_const_list _ zSeed2 zhi]
            · simp [List.length_zipWith, hbs_len, hfs0_len]
            · intro j hj
              obtain ⟨b, u, hu_fs, rfl⟩ := zipWith_bftCopy_all_mem hj
              dsimp [zSeed2]
              rw [if_pos (hmem_Seed2 b u (hfs0_sub u hu_fs))]
          rw [hprod]
        rw [hconst_map, list_map_const_sum, boolVectors_length]
        push_cast
        ring
      have hS_ge : ((2 ^ q * m_unit : ℕ) : ℝ) * zhi ^ q ≤ G2.signedSum zSeed2 i := by
        rwa [← hchunk_eq]
      set X0 : ℝ := ((2 ^ q * m_unit : ℕ) : ℝ) * zhi ^ q
      set X : ℝ := G2.signedSum zSeed2 i
      have hX0_nn : 0 ≤ X0 := by dsimp [X0]; positivity
      have hX_nn : 0 ≤ X := hX0_nn.trans hS_ge
      have hd0 : 0 < gL + g * X0 := by positivity
      have hdX : 0 < gL + g * X := by positivity
      have hT_eq : ol1Target g gL G2 (fun _ => 0) zSeed2 i = (g * X) / (gL + g * X) := by
        unfold ol1Target
        rw [← hSD_eq]
        dsimp [X]
        simp
      have hmono : (g * X0) / (gL + g * X0) ≤ (g * X) / (gL + g * X) := by
        rw [div_le_div_iff₀ hd0 hdX]
        have hgg : 0 ≤ g * gL := by positivity
        nlinarith
      have hT_ge : zhi + tau ≤ ol1Target g gL G2 (fun _ => 0) zSeed2 i := by
        rw [hT_eq]
        exact hhold.trans hmono
      unfold ol1Step shrinkTau
      rw [if_pos (by linarith)]
      linarith
    -- Box `[0, 1)` + Seed persistence across all `t : ℕ` using `Seed ⊆ Honest`!
    have hstep_box : ∀ (z : Fin (N + N) → ℝ), (∀ j, 0 ≤ z j) → ∀ i : Fin (N + N),
        0 ≤ ol1Step g gL tau G2 (fun _ => 0) z i ∧ ol1Step g gL tau G2 (fun _ => 0) z i < 1 := by
      intro z hz_nn i
      have hD_nn : 0 ≤ G2.denomSum z i := by
        unfold OneLawHypergraph.denomSum
        exact List.sum_nonneg fun v hv => by
          rcases List.mem_map.1 hv with ⟨e, _, rfl⟩
          exact mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
      have hSD : G2.signedSum z i = G2.denomSum z i := by
        unfold OneLawHypergraph.signedSum OneLawHypergraph.denomSum
        congr 1
        refine List.map_congr_left fun e he => ?_
        have hev_nn : 0 ≤ e.evalProd z := by
          unfold OneLawTerm.evalProd
          exact List.prod_nonneg fun v hv => by
            rcases List.mem_map.1 hv with ⟨k, _, rfl⟩; exact hz_nn k
        rw [hexc i e he, abs_of_nonneg hev_nn]
        simp [TermSign.toReal]
      have hy0 : 0 ≤ ol1Target g gL G2 (fun _ => 0) z i := by
        unfold ol1Target
        rw [hSD]
        have hd : 0 < gL + |(0 : ℝ)| + g * G2.denomSum z i := by
          have : 0 ≤ g * G2.denomSum z i := mul_nonneg hg.le hD_nn
          simp only [abs_zero, add_zero]
          linarith
        exact div_nonneg (by have : 0 ≤ g * G2.denomSum z i := mul_nonneg hg.le hD_nn; linarith) hd.le
      have hy1 : ol1Target g gL G2 (fun _ => 0) z i < 1 := by
        unfold ol1Target
        rw [hSD]
        simp only [zero_add, abs_zero, add_zero]
        have hd : 0 < gL + g * G2.denomSum z i := by
          have : 0 ≤ g * G2.denomSum z i := mul_nonneg hg.le hD_nn
          linarith
        rw [div_lt_one hd]
        linarith
      unfold ol1Step
      exact ⟨shrinkTau_nonneg_of_nonneg htau hy0, shrinkTau_lt_one_of_lt_one htau hy0 hy1⟩
    have hSeed_all : ∀ t : ℕ,
        (∀ i : Fin (N + N),
          0 ≤ ol1ByzAsyncIter Honest g gL tau G2 S r byzVal z0 t i ∧
          ol1ByzAsyncIter Honest g gL tau G2 S r byzVal z0 t i < 1) ∧
        (∀ s ∈ Seed, ∀ b : Bool,
          zhi ≤ ol1ByzAsyncIter Honest g gL tau G2 S r byzVal z0 t (bftCopy N b s)) := by
      intro t; induction t with
      | zero =>
        exact ⟨fun i => ⟨hz0_nn i, hz0_lt1 i⟩, hz0_seed⟩
      | succ t ih =>
        set zt := ol1ByzAsyncIter Honest g gL tau G2 S r byzVal z0 t
        have hzSeed2_le : ∀ j, zSeed2 j ≤ zt j := by
          intro j; dsimp [zSeed2]
          split_ifs with hj
          · rcases Finset.mem_biUnion.1 hj with ⟨s, hs, hpair⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hpair
            rcases hpair with rfl | rfl
            · exact ih.2 s hs false
            · exact ih.2 s hs true
          · exact (ih.1 j).1
        have hpull_zt : ∀ i : Fin (N + N), zhi ≤ ol1Step g gL tau G2 (fun _ => 0) zt i := by
          intro i
          have hmono := (r37_bft_pure_excitatory_hypergraph_global_state_monotonicity
            G2 g gL tau hg.le hgL htau (fun _ => 0) (fun _ => 0) zSeed2 zt i
            (hexc i) le_rfl le_rfl hzSeed2_nn hzSeed2_le).2
          exact (hpull_zSeed2 i).trans hmono
        refine ⟨fun i => ?_, fun s hs b => ?_⟩
        · dsimp only [ol1ByzAsyncIter, ol1ByzAsyncStep]
          split_ifs with hH hSi
          · obtain ⟨hs0, hs1⟩ := hstep_box zt (fun j => (ih.1 j).1) i
            have hr_p : 0 < r t i := hr0 t i
            have h1r : 0 ≤ 1 - r t i := sub_nonneg.2 (hr1 t i)
            have hzi0 : 0 ≤ zt i := (ih.1 i).1
            have hzi1 : zt i < 1 := (ih.1 i).2
            refine ⟨by nlinarith, ?_⟩
            calc (1 - r t i) * zt i + r t i * ol1Step g gL tau G2 (fun _ => 0) zt i
                < (1 - r t i) * 1 + r t i * 1 := by
                  have hlt2 : r t i * ol1Step g gL tau G2 (fun _ => 0) zt i < r t i * 1 :=
                    mul_lt_mul_of_pos_left hs1 hr_p
                  have hle1 : (1 - r t i) * zt i ≤ (1 - r t i) * 1 :=
                    mul_le_mul_of_nonneg_left hzi1.le h1r
                  linarith
              _ = 1 := by ring
          · exact ih.1 i
          · exact ⟨hbyz0 t i, hbyz1 t i⟩
        · -- `Seed ⊆ Honest` ensures `bftCopy N b s` executes the honest branch (not `byzVal`)!
          have hs_hon : bftLogicalOwner N (bftCopy N b s) ∈ Honest := by
            rw [bftLogicalOwner_copy]
            exact hSeed_sub hs
          dsimp only [ol1ByzAsyncIter, ol1ByzAsyncStep]
          rw [if_pos hs_hon]
          split_ifs with hSi
          · have hst := hpull_zt (bftCopy N b s)
            have hz_prev := ih.2 s hs b
            have hr_p : 0 ≤ r t (bftCopy N b s) := (hr0 t _).le
            have h1r : 0 ≤ 1 - r t (bftCopy N b s) := sub_nonneg.2 (hr1 t _)
            nlinarith
          · exact ih.2 s hs b
    have hpull_any : ∀ (t : ℕ) (i : Fin (N + N)),
        zhi ≤ ol1Step g gL tau G2 (fun _ => 0)
          (ol1ByzAsyncIter Honest g gL tau G2 S r byzVal z0 t) i := by
      intro t i
      set zt := ol1ByzAsyncIter Honest g gL tau G2 S r byzVal z0 t
      have hzSeed2_le : ∀ j, zSeed2 j ≤ zt j := by
        intro j; dsimp [zSeed2]
        split_ifs with hj
        · rcases Finset.mem_biUnion.1 hj with ⟨s, hs, hpair⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpair
          rcases hpair with rfl | rfl
          · exact (hSeed_all t).2 s hs false
          · exact (hSeed_all t).2 s hs true
        · exact ((hSeed_all t).1 j).1
      have hmono := (r37_bft_pure_excitatory_hypergraph_global_state_monotonicity
        G2 g gL tau hg.le hgL htau (fun _ => 0) (fun _ => 0) zSeed2 zt i
        (hexc i) le_rfl le_rfl hzSeed2_nn hzSeed2_le).2
      exact (hpull_zSeed2 i).trans hmono
    intro t htT h hh b
    set hc := bftCopy N b h
    have hhc_hon : bftLogicalOwner N hc ∈ Honest := by
      dsimp [hc]; rw [bftLogicalOwner_copy]; exact hh
    obtain ⟨ht_lt, hS_tr, hr_one⟩ := hfair h hh b
    have hat_succ : zhi ≤ ol1ByzAsyncIter Honest g gL tau G2 S r byzVal z0 (t_sched hc + 1) hc := by
      dsimp only [ol1ByzAsyncIter, ol1ByzAsyncStep]
      rw [if_pos hhc_hon, if_pos hS_tr, hr_one]
      have hst := hpull_any (t_sched hc) hc
      linarith
    have hpersist : ∀ d : ℕ,
        zhi ≤ ol1ByzAsyncIter Honest g gL tau G2 S r byzVal z0 (t_sched hc + 1 + d) hc := by
      intro d; induction d with
      | zero => simpa using hat_succ
      | succ d ih =>
        rw [← Nat.add_assoc]
        set tau_t := t_sched hc + 1 + d
        dsimp only [ol1ByzAsyncIter, ol1ByzAsyncStep]
        rw [if_pos hhc_hon]
        split_ifs with hSt
        · have hst := hpull_any tau_t hc
          have hr_p : 0 ≤ r tau_t hc := (hr0 tau_t hc).le
          have h1r : 0 ≤ 1 - r tau_t hc := sub_nonneg.2 (hr1 tau_t hc)
          nlinarith
        · exact ih
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (lt_of_lt_of_le ht_lt htT : t_sched hc + 1 ≤ t)
    have hd' : t = t_sched hc + 1 + d := by omega
    rw [hd']
    exact ⟨hpersist d, ((hSeed_all (t_sched hc + 1 + d)).1 hc).2⟩
  -- Part 3: `≤ f` + `≤ f` split-honest forgery wall on `G2`
  have hforge : ∀ (ActiveHon Byz : Finset (Fin N)) (z_split : Fin (N + N) → ℝ),
      ActiveHon.card ≤ f → Byz.card ≤ f →
      (∀ u_n : Fin N, u_n ∉ ActiveHon ∪ Byz → ∀ b : Bool, z_split (bftCopy N b u_n) = 0) →
      ∀ i : Fin (N + N), ol1Step g gL tau G2 (fun _ => 0) z_split i = 0 := by
    intro ActiveHon Byz z_split hAct hByz hzero i
    apply ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G2 (fun _ => 0) z_split i rfl
    intro e he _
    dsimp [G2, bftTwoCopyDistinctTupleHypergraph, bftTwoCopyTerms] at he
    rcases List.mem_flatMap.1 he with ⟨fs, hfs, hb⟩
    rcases List.mem_map.1 hb with ⟨bs, hbs, rfl⟩
    obtain ⟨hlen_fs, hnd_fs, _⟩ := sublistsOfLen_spec' (List.nodup_finRange N) hfs
    have hlen_bs := boolVectors_mem_len hbs
    have hcard_fs : fs.toFinset.card = q := by
      rw [List.toFinset_card_of_nodup hnd_fs, hlen_fs]
    have hcard_u : (ActiveHon ∪ Byz).card < fs.toFinset.card := by
      have hu_le : (ActiveHon ∪ Byz).card ≤ 2 * f := by
        calc (ActiveHon ∪ Byz).card ≤ ActiveHon.card + Byz.card := Finset.card_union_le _ _
          _ ≤ f + f := Nat.add_le_add hAct hByz
          _ = 2 * f := by omega
      rw [hcard_fs]; omega
    have hnot_sub : ¬ (fs.toFinset ⊆ ActiveHon ∪ Byz) :=
      fun hsub => not_le_of_gt hcard_u (Finset.card_le_card hsub)
    obtain ⟨u_n, hu_mem, hu_not⟩ := Finset.not_subset.1 hnot_sub
    obtain ⟨b, hb_mem⟩ := zipWith_mem_of_mem_right (hlen_bs.trans hlen_fs.symm)
      (List.mem_toFinset.1 hu_mem)
    exact ⟨bftCopy N b u_n, hb_mem, hzero u_n hu_not b⟩
  -- Part 4: Locally scoped `|Honest| ≤ 2f + 1` traitor-abstention converse on `G2`
  have habst : ∀ (Honest : Finset (Fin N)) (z_abst : Fin (N + N) → ℝ),
      Honest.card ≤ q →
      (∃ h0 ∈ Honest, ∀ b : Bool, z_abst (bftCopy N b h0) = 0) →
      (∀ u_n : Fin N, u_n ∉ Honest → ∀ b : Bool, z_abst (bftCopy N b u_n) = 0) →
      ∀ i : Fin (N + N), ol1Step g gL tau G2 (fun _ => 0) z_abst i = 0 := by
    intro Honest z_abst hHon_card h_silent habst_byz i
    obtain ⟨h0, hh0_mem, hh0_zero⟩ := h_silent
    set RemHon := Honest.erase h0
    have hRem_card : RemHon.card ≤ 2 * f := by
      have hcard_er : RemHon.card = Honest.card - 1 := Finset.card_erase_of_mem hh0_mem
      omega
    apply ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G2 (fun _ => 0) z_abst i rfl
    intro e he _
    dsimp [G2, bftTwoCopyDistinctTupleHypergraph, bftTwoCopyTerms] at he
    rcases List.mem_flatMap.1 he with ⟨fs, hfs, hb⟩
    rcases List.mem_map.1 hb with ⟨bs, hbs, rfl⟩
    obtain ⟨hlen_fs, hnd_fs, _⟩ := sublistsOfLen_spec' (List.nodup_finRange N) hfs
    have hlen_bs := boolVectors_mem_len hbs
    have hcard_fs : fs.toFinset.card = q := by
      rw [List.toFinset_card_of_nodup hnd_fs, hlen_fs]
    have hcard_rem : RemHon.card < fs.toFinset.card := by
      rw [hcard_fs]; omega
    have hnot_sub : ¬ (fs.toFinset ⊆ RemHon) :=
      fun hsub => not_le_of_gt hcard_rem (Finset.card_le_card hsub)
    obtain ⟨u_n, hu_mem, hu_not⟩ := Finset.not_subset.1 hnot_sub
    obtain ⟨b, hb_mem⟩ := zipWith_mem_of_mem_right (hlen_bs.trans hlen_fs.symm)
      (List.mem_toFinset.1 hu_mem)
    refine ⟨bftCopy N b u_n, hb_mem, ?_⟩
    by_cases huH : u_n ∈ Honest
    · have hu_eq : u_n = h0 := by
        by_contra hne
        exact hu_not (Finset.mem_erase.2 ⟨hne, huH⟩)
      rw [hu_eq]; exact hh0_zero b
    · exact habst_byz u_n huH b
  exact ⟨hwf, hconv, hforge, habst⟩

/-! ## §2. `CTS_11` — Shared-Wiring Non-Quotient Separation, Behavioral Quotient `iff`, & Complete Tensor-Product Fiber-Mean Quotient -/

/-- `N`-node shared-wiring leader-driven latch fiber (`G.incoming i = [(+1, m_s, [0, 0])]` for ALL `i`). -/
def leaderSharedFiberLatch (N : ℕ) (hN : 1 ≤ N) (m_s : ℕ) : OneLawHypergraph N :=
  ⟨fun _ => [⟨.pos, m_s, [⟨0, hN⟩, ⟨0, hN⟩]⟩]⟩

/-- **`CTS_11a` (Shared-Wiring Transverse Contraction Does NOT Imply Fiber-Mean Behavioral Quotient):**
For EVERY fiber dimension `N ≥ 2` and EVERY relaxation rate `r ∈ (0, 1]`, `leaderSharedFiberLatch N`
satisfies **both** `IsEquitableOneLawQuotient` over `singleMacroLatch m_s` AND `CTS_08a`'s identical
incoming wiring (`G.incoming i = G.incoming j`, contracting intra-fiber differences at rate `(1 - r)^t`),
**YET** `z_lead = (z_hi, 0, ..., 0)` and `z_foll = (0, z_hi, 0, ..., 0)` have the **identical** initial
fiber average `z_hi / N` while diverging by at least `r * z*(τ) > 0` in fiber average at every `t ≥ 1`. -/
theorem cts11a_shared_wiring_leader_latch_breaks_behavioral_quotient_at_all_rates
    (N m_s : ℕ) (hN : 2 ≤ N) (hms : 1 ≤ m_s)
    (g gL tau r z_hi : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau0 : 0 ≤ tau) (htau1 : tau < 1)
    (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hc_le : gL / g ≤ cStar (m_s : ℝ) tau)
    (hzhi_lo : zStar tau ≤ z_hi) (hzhi_hi : z_hi < 1) :
    let hN1 : 1 ≤ N := by omega
    let G_lead := leaderSharedFiberLatch N hN1 m_s
    let G1 := singleMacroLatch m_s
    let pi0 : Fin N → Fin 1 := fun _ => 0
    let idx0 : Fin N := ⟨0, hN1⟩
    let idx1 : Fin N := ⟨1, by omega⟩
    let z_lead : Fin N → ℝ := fun i => if i = idx0 then z_hi else 0
    let z_foll : Fin N → ℝ := fun i => if i = idx1 then z_hi else 0
    let avg : (Fin N → ℝ) → ℝ := fun z => (Finset.univ.sum z) / (N : ℝ)
    IsEquitableOneLawQuotient G_lead G1 pi0 ∧
    (∀ i j : Fin N, G_lead.incoming i = G_lead.incoming j) ∧
    avg z_lead = avg z_foll ∧
    (∀ t : ℕ, 1 ≤ t →
      0 < r * zStar tau ∧
      r * zStar tau ≤
        avg (ol1LeakyIter g gL tau G_lead (fun _ => r) (fun _ _ => 0) z_lead t) -
          avg (ol1LeakyIter g gL tau G_lead (fun _ => r) (fun _ _ => 0) z_foll t)) := by
  dsimp only
  have hN1 : 1 ≤ N := by omega
  set G_lead := leaderSharedFiberLatch N hN1 m_s
  set G1 := singleMacroLatch m_s
  set pi0 : Fin N → Fin 1 := fun _ => 0
  set idx0 : Fin N := ⟨0, hN1⟩
  set idx1 : Fin N := ⟨1, by omega⟩
  have h01 : idx0 ≠ idx1 := fun h => by
    have hv := congrArg Fin.val h; dsimp [idx0, idx1] at hv; omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hms_pos : (0 : ℝ) < (m_s : ℝ) := Nat.cast_pos.2 (by omega)
  have hc_pos : 0 < gL / g := div_pos hgL hg
  -- 1. Equitable quotient + identical incoming wiring
  have heq_quot : IsEquitableOneLawQuotient G_lead G1 pi0 := by
    refine ⟨fun zm i => ?_, fun zm i => ?_⟩
    · unfold OneLawHypergraph.signedSum
      simp [G_lead, G1, leaderSharedFiberLatch, singleMacroLatch, pi0, OneLawTerm.evalProd, TermSign.toReal]
    · unfold OneLawHypergraph.denomSum
      simp [G_lead, G1, leaderSharedFiberLatch, singleMacroLatch, pi0, OneLawTerm.evalProd]
  have hshared : ∀ i j : Fin N, G_lead.incoming i = G_lead.incoming j := fun _ _ => rfl
  -- 2. Equal initial fiber averages
  set z_lead : Fin N → ℝ := fun i => if i = idx0 then z_hi else 0
  set z_foll : Fin N → ℝ := fun i => if i = idx1 then z_hi else 0
  set avg : (Fin N → ℝ) → ℝ := fun z => (Finset.univ.sum z) / (N : ℝ)
  have havg0 : avg z_lead = avg z_foll := by
    dsimp [avg]
    have hs1 : Finset.univ.sum z_lead = z_hi := by simp [z_lead]
    have hs2 : Finset.univ.sum z_foll = z_hi := by simp [z_foll]
    rw [hs1, hs2]
  -- 3. Follower trajectory decays purely geometrically because `z idx0 = 0` gates all edges
  have hfoll_traj : ∀ t : ℕ,
      ol1LeakyIter g gL tau G_lead (fun _ => r) (fun _ _ => 0) z_foll t =
        fun i => if i = idx1 then (1 - r) ^ t * z_hi else 0 := by
    intro t; induction t with
    | zero =>
      funext i; simp [ol1LeakyIter, z_foll]
    | succ t ih =>
      funext i
      dsimp only [ol1LeakyIter, ol1LeakyStep]
      rw [ih]
      have hstep0 : ol1Step g gL tau G_lead (fun _ => 0)
          (fun k => if k = idx1 then (1 - r) ^ t * z_hi else 0) i = 0 := by
        apply ol1Step_exactDarkRest_of_gatedTerms g gL tau htau0 G_lead (fun _ => 0) _ i rfl
        intro e he _
        dsimp [G_lead, leaderSharedFiberLatch] at he
        simp only [List.mem_singleton] at he
        subst he
        exact ⟨idx0, List.mem_cons_self, by simp [h01]⟩
      rw [hstep0, mul_zero, add_zero]
      dsimp only
      split_ifs
      · rw [pow_succ']; ring
      · ring
  -- 4. Leader trajectory holds `idx0 ≥ zStar tau` and pulls all followers up via `CTS_08a`
  obtain ⟨⟨hzs_pos, hzs_ub, _⟩, _, hsurv_1a, _⟩ :=
    cts01a_positive_tau_multirate_saddle_node_phase_diagram
      (m_s : ℝ) (gL / g) tau r hms_pos hc_pos htau0 htau1 hr0 hr1
  have hsurv_z := hsurv_1a hc_le z_hi hzhi_lo hzhi_hi
  have hstep_from_idx0 : ∀ (z : Fin N → ℝ) (i : Fin N), 0 ≤ z idx0 →
      ol1Step g gL tau G_lead (fun _ => 0) z i =
        shrinkTau tau (((m_s : ℝ) * (z idx0) ^ 2) / (gL / g + (m_s : ℝ) * (z idx0) ^ 2)) := by
    intro z i hz0
    dsimp only [idx0] at hz0 ⊢
    unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    have hsq : 0 ≤ z ⟨0, hN1⟩ * (z ⟨0, hN1⟩ * 1) := by nlinarith
    simp only [G_lead, leaderSharedFiberLatch, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, OneLawTerm.evalProd, List.prod_cons, List.prod_nil, zero_add, add_zero,
      abs_zero, TermSign.toReal, one_mul, abs_of_nonneg hsq]
    congr 1
    have hden1 : gL + g * ((m_s : ℝ) * (z ⟨0, hN1⟩ * (z ⟨0, hN1⟩ * 1))) ≠ 0 := by positivity
    have hden2 : gL / g + (m_s : ℝ) * z ⟨0, hN1⟩ ^ 2 ≠ 0 := by positivity
    have hg_ne : g ≠ 0 := hg.ne'
    rw [div_eq_div_iff hden1 hden2]
    calc g * ((m_s : ℝ) * (z ⟨0, hN1⟩ * (z ⟨0, hN1⟩ * 1))) *
          (gL / g + (m_s : ℝ) * z ⟨0, hN1⟩ ^ 2)
        = ((m_s : ℝ) * z ⟨0, hN1⟩ ^ 2) *
            (g * (gL / g) + g * ((m_s : ℝ) * z ⟨0, hN1⟩ ^ 2)) := by ring
      _ = ((m_s : ℝ) * z ⟨0, hN1⟩ ^ 2) *
            (gL + g * ((m_s : ℝ) * (z ⟨0, hN1⟩ * (z ⟨0, hN1⟩ * 1)))) := by
        rw [mul_div_cancel₀ gL hg_ne]; ring
  have hlead_idx0 : ∀ t : ℕ,
      ol1LeakyIter g gL tau G_lead (fun _ => r) (fun _ _ => 0) z_lead t idx0 =
        ((latchLeakyStep (m_s : ℝ) (gL / g) tau r)^[t]) z_hi := by
    intro t; induction t with
    | zero => simp [ol1LeakyIter, z_lead]
    | succ t ih =>
      dsimp only [ol1LeakyIter, ol1LeakyStep]
      have hnn : 0 ≤ ol1LeakyIter g gL tau G_lead (fun _ => r) (fun _ _ => 0) z_lead t idx0 := by
        rw [ih]; exact hzs_pos.le.trans (hsurv_z t).1
      rw [hstep_from_idx0 _ idx0 hnn, ih]
      have hl : latchLeakyStep (m_s : ℝ) (gL / g) tau r
          (((latchLeakyStep (m_s : ℝ) (gL / g) tau r)^[t]) z_hi) =
          ((latchLeakyStep (m_s : ℝ) (gL / g) tau r)^[t + 1]) z_hi :=
        (Function.iterate_succ_apply' (latchLeakyStep (m_s : ℝ) (gL / g) tau r) t z_hi).symm
      unfold latchLeakyStep at hl
      exact hl
  -- Lower bound `z_lead_t idx0 ≥ (1 - r)^t * z_hi + (1 - (1 - r)^t) * zStar tau`
  have hsh_zstar : zStar tau ≤
      shrinkTau tau (((m_s : ℝ) * (zStar tau) ^ 2) / (gL / g + (m_s : ℝ) * (zStar tau) ^ 2)) := by
    have h1 := (hsurv_1a hc_le (zStar tau) le_rfl (by linarith) 1).1
    simp only [Function.iterate_one, latchLeakyStep] at h1
    exact le_of_mul_le_mul_left (by linarith :
      r * zStar tau ≤ r * shrinkTau tau
        (((m_s : ℝ) * (zStar tau) ^ 2) / (gL / g + (m_s : ℝ) * (zStar tau) ^ 2))) hr0
  have hlead_convex_lb : ∀ t : ℕ,
      (1 - r) ^ t * z_hi + (1 - (1 - r) ^ t) * zStar tau ≤
        ((latchLeakyStep (m_s : ℝ) (gL / g) tau r)^[t]) z_hi := by
    intro t; induction t with
    | zero =>
      change (1 : ℝ) * z_hi + (1 - 1) * zStar tau ≤ z_hi
      linarith
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      set xt := ((latchLeakyStep (m_s : ℝ) (gL / g) tau r)^[t]) z_hi
      have hxt_ge : zStar tau ≤ xt := (hsurv_z t).1
      have hfrac_mono :
          ((m_s : ℝ) * (zStar tau) ^ 2) / (gL / g + (m_s : ℝ) * (zStar tau) ^ 2) ≤
            ((m_s : ℝ) * xt ^ 2) / (gL / g + (m_s : ℝ) * xt ^ 2) := by
        have hd1 : 0 < gL / g + (m_s : ℝ) * (zStar tau) ^ 2 := by positivity
        have hd2 : 0 < gL / g + (m_s : ℝ) * xt ^ 2 := by positivity
        rw [div_le_div_iff₀ hd1 hd2]
        have hsq_le : (zStar tau) ^ 2 ≤ xt ^ 2 :=
          sq_le_sq' (by linarith) hxt_ge
        have hmg : 0 ≤ (m_s : ℝ) * (gL / g) := by positivity
        nlinarith
      have hsh_xt : zStar tau ≤
          shrinkTau tau (((m_s : ℝ) * xt ^ 2) / (gL / g + (m_s : ℝ) * xt ^ 2)) :=
        hsh_zstar.trans (shrinkTau_mono hfrac_mono)
      unfold latchLeakyStep
      change (1 - r) ^ (t + 1) * z_hi + (1 - (1 - r) ^ (t + 1)) * zStar tau ≤
        (1 - r) * xt + r * shrinkTau tau (((m_s : ℝ) * xt ^ 2) / (gL / g + (m_s : ℝ) * xt ^ 2))
      rw [pow_succ']
      have h1r : 0 ≤ 1 - r := sub_nonneg.2 hr1
      nlinarith
  -- Use `CTS_08a` transverse contraction to compute `avg(z_lead_t)` exactly!
  have htrans := (cts08a_shared_wiring_off_diagonal_fiber_contraction_and_macro_projection
    g gL tau G_lead G1 pi0 (fun _ => idx0) (fun k => Subsingleton.elim _ _)
    heq_quot.1 heq_quot.2 (fun i i' _ => rfl) (fun _ => r) (fun _ _ => 0) z_lead).1
  refine ⟨heq_quot, hshared, havg0, fun t ht1 => ⟨mul_pos hr0 hzs_pos, ?_⟩⟩
  set zl_t := ol1LeakyIter g gL tau G_lead (fun _ => r) (fun _ _ => 0) z_lead t
  set zf_t := ol1LeakyIter g gL tau G_lead (fun _ => r) (fun _ _ => 0) z_foll t
  have hzl_i : ∀ i : Fin N, zl_t i = zl_t idx0 - (1 - r) ^ t * (z_hi - z_lead i) := by
    intro i
    have hdiff := htrans t idx0 i rfl
    change zl_t idx0 - zl_t i = (1 - r) ^ t * (z_lead idx0 - z_lead i) at hdiff
    have hz0 : z_lead idx0 = z_hi := by simp [z_lead]
    rw [hz0] at hdiff
    linarith
  have hsum_zl : Finset.univ.sum zl_t =
      (N : ℝ) * zl_t idx0 - (1 - r) ^ t * (((N : ℝ) - 1) * z_hi) := by
    have h1 : Finset.univ.sum zl_t =
        Finset.univ.sum (fun i : Fin N => zl_t idx0 - (1 - r) ^ t * (z_hi - z_lead i)) :=
      Finset.sum_congr rfl fun i _ => hzl_i i
    rw [h1, Finset.sum_sub_distrib]
    have hs_const : Finset.univ.sum (fun _ : Fin N => zl_t idx0) = (N : ℝ) * zl_t idx0 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have hs_sub : Finset.univ.sum (fun i : Fin N => (1 - r) ^ t * (z_hi - z_lead i)) =
        (1 - r) ^ t * Finset.univ.sum (fun i : Fin N => z_hi - z_lead i) := by
      rw [← Finset.mul_sum]
    have hs_inner : Finset.univ.sum (fun i : Fin N => z_hi - z_lead i) = ((N : ℝ) - 1) * z_hi := by
      rw [Finset.sum_sub_distrib]
      have ha : Finset.univ.sum (fun _ : Fin N => z_hi) = (N : ℝ) * z_hi := by
        simp [Finset.sum_const, nsmul_eq_mul]
      have hb : Finset.univ.sum z_lead = z_hi := by simp [z_lead]
      rw [ha, hb]; ring
    rw [hs_const, hs_sub, hs_inner]
  have hsum_zf : Finset.univ.sum zf_t = (1 - r) ^ t * z_hi := by
    dsimp [zf_t]; rw [hfoll_traj t]; simp
  have havg_diff : avg zl_t - avg zf_t = zl_t idx0 - (1 - r) ^ t * z_hi := by
    dsimp [avg]
    rw [hsum_zl, hsum_zf]
    field_simp [hN_ne]
    ring
  rw [havg_diff]
  have hzl0_eq : zl_t idx0 = ((latchLeakyStep (m_s : ℝ) (gL / g) tau r)^[t]) z_hi := hlead_idx0 t
  rw [hzl0_eq]
  have hlb := hlead_convex_lb t
  have hpow_le : (1 - r) ^ t ≤ 1 - r := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht1
    calc (1 - r) ^ (1 + d) = (1 - r) ^ 1 * (1 - r) ^ d := pow_add (1 - r) 1 d
      _ = (1 - r) * (1 - r) ^ d := by rw [pow_one]
      _ ≤ (1 - r) * 1 := mul_le_mul_of_nonneg_left
          (pow_le_one₀ (sub_nonneg.2 hr1) (by linarith)) (sub_nonneg.2 hr1)
      _ = 1 - r := mul_one _
  have hcoeff_ge : r ≤ 1 - (1 - r) ^ t := by linarith
  have hmul_ge : r * zStar tau ≤ (1 - (1 - r) ^ t) * zStar tau :=
    mul_le_mul_of_nonneg_right hcoeff_ge hzs_pos.le
  linarith

/-- **`CTS_11b` (All-State Behavioral Quotient Congruence `iff`):**
Given any microscopic dynamics `F : X → X` and observation map `Φ : X → Y` with right-inverse section
`ι : Y → X` (`Φ (ι y) = y`), an all-time, all-state macro dynamics `F̄ : Y → Y` satisfying
`Φ (F^[t] x) = F̄^[t] (Φ x)` for **every** `x : X` and `t : ℕ` exists **if and only if** `Φ` is
`1`-step transition-congruent (`Φ x_1 = Φ x_2 → Φ (F x_1) = Φ (F x_2)`). -/
theorem cts11b_all_state_behavioral_quotient_congruence_iff
    {X Y : Type*} (F : X → X) (Φ : X → Y) (ι : Y → X)
    (hsec : ∀ y : Y, Φ (ι y) = y) :
    (∃ F_bar : Y → Y, ∀ (t : ℕ) (x : X), Φ ((F^[t]) x) = (F_bar^[t]) (Φ x)) ↔
    (∀ x1 x2 : X, Φ x1 = Φ x2 → Φ (F x1) = Φ (F x2)) := by
  constructor
  · rintro ⟨F_bar, hcomm⟩ x1 x2 hphi
    have h1 := hcomm 1 x1
    have h2 := hcomm 1 x2
    simp only [Function.iterate_one] at h1 h2
    rw [h1, h2, hphi]
  · intro hcong
    refine ⟨fun y => Φ (F (ι y)), fun t => ?_⟩
    induction t with
    | zero => intro x; simp
    | succ t ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih x]
      exact hcong ((F^[t]) x) (ι (Φ ((F^[t]) x))) (hsec _).symm

/-- Fiber projection `i ↦ i / M` from `Fin (K * M)` onto `Fin K` (`1 ≤ M`). -/
def tensorProj (K M : ℕ) (hM : 1 ≤ M) (i : Fin (K * M)) : Fin K :=
  ⟨i.1 / M, (Nat.div_lt_iff_lt_mul (by omega)).2 i.2⟩

/-- Embed fiber index `k : Fin K` and intra-fiber slot `m : Fin M` into `Fin (K * M)`. -/
def tensorEmbed (K M : ℕ) (k : Fin K) (m : Fin M) : Fin (K * M) :=
  ⟨k.1 * M + m.1, by
    have hk : k.1 + 1 ≤ K := k.2
    have hm : m.1 < M := m.2
    calc k.1 * M + m.1 < k.1 * M + M := Nat.add_lt_add_left hm _
      _ = (k.1 + 1) * M := by ring
      _ ≤ K * M := Nat.mul_le_mul_right M hk⟩

/-- Linear fiber-average projection `Φ_avg : (Fin (K * M) → ℝ) → (Fin K → ℝ)`. -/
noncomputable def tensorFiberAvg (K M : ℕ) (z : Fin (K * M) → ℝ) (k : Fin K) : ℝ :=
  (((List.finRange M).map fun m => z (tensorEmbed K M k m)).sum) / (M : ℝ)

/-- Expand a macro factor list `[k_1, ..., k_d]` into all `M^d` cross-fiber factor tuples. -/
def expandFactorChoices (K M : ℕ) : List (Fin K) → List (List (Fin (K * M)))
  | [] => [[]]
  | k :: ks =>
    (List.finRange M).flatMap fun m =>
      (expandFactorChoices K M ks).map fun rest => tensorEmbed K M k m :: rest

/-- Complete cross-fiber tensor lift of `G0 : OneLawHypergraph K` onto `Fin (K * M)`. -/
def tensorLiftHypergraph (K M : ℕ) (hM : 1 ≤ M) (G0 : OneLawHypergraph K) :
    OneLawHypergraph (K * M) :=
  ⟨fun i =>
    (G0.incoming (tensorProj K M hM i)).flatMap fun e =>
      (expandFactorChoices K M e.factors).map fun facs => ⟨e.sign, e.mult, facs⟩⟩

/-- Arity-scaled macro reference hypergraph (`e.mult ↦ M^arity * e.mult`). -/
def scaleMacroByArity (K M : ℕ) (G0 : OneLawHypergraph K) : OneLawHypergraph K :=
  ⟨fun k =>
    (G0.incoming k).map fun e => ⟨e.sign, M ^ e.factors.length * e.mult, e.factors⟩⟩

private lemma tensorProj_embed {K M : ℕ} (hM : 1 ≤ M) (k : Fin K) (m : Fin M) :
    tensorProj K M hM (tensorEmbed K M k m) = k := by
  ext
  dsimp [tensorProj, tensorEmbed]
  have h1 : (k.1 * M + m.1) / M = k.1 + m.1 / M := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.add_comm]
  rw [h1, Nat.div_eq_of_lt m.2, Nat.add_zero]

private lemma list_flatMap_map_sum' {α β : Type*} (l : List α) (g : α → List β) (h : β → ℝ) :
    ((l.flatMap g).map h).sum = (l.map fun a => ((g a).map h).sum).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private lemma list_map_mul_left_sum {α : Type*} (l : List α) (c : ℝ) (f : α → ℝ) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma list_map_mul_right_sum {α : Type*} (l : List α) (f : α → ℝ) (c : ℝ) :
    (l.map fun x => f x * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma list_map_add_sum {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma sum_evalProd_expandFactorChoices {K M : ℕ} (z : Fin (K * M) → ℝ) :
    ∀ (fs : List (Fin K)),
      ((expandFactorChoices K M fs).map fun facs => (facs.map z).prod).sum =
        (fs.map fun k => ((List.finRange M).map fun m => z (tensorEmbed K M k m)).sum).prod
  | [] => by simp [expandFactorChoices]
  | k :: ks => by
    simp only [expandFactorChoices, list_flatMap_map_sum', List.map_cons, List.prod_cons]
    have hinner : ∀ m : Fin M,
        (((expandFactorChoices K M ks).map fun rest => tensorEmbed K M k m :: rest).map
          fun facs => (facs.map z).prod).sum =
        z (tensorEmbed K M k m) *
          (ks.map fun k' => ((List.finRange M).map fun m' => z (tensorEmbed K M k' m')).sum).prod := by
      intro m
      rw [List.map_map]
      have hpull :
          ((expandFactorChoices K M ks).map
            ((fun facs => (facs.map z).prod) ∘ fun rest => tensorEmbed K M k m :: rest)).sum =
          z (tensorEmbed K M k m) *
            ((expandFactorChoices K M ks).map fun rest => (rest.map z).prod).sum :=
        list_map_mul_left_sum (expandFactorChoices K M ks)
          (z (tensorEmbed K M k m)) (fun rest => (rest.map z).prod)
      rw [hpull, sum_evalProd_expandFactorChoices z ks]
    have hcongr :
        ((List.finRange M).map fun m =>
          (((expandFactorChoices K M ks).map fun rest => tensorEmbed K M k m :: rest).map
            fun facs => (facs.map z).prod).sum) =
        ((List.finRange M).map fun m =>
          z (tensorEmbed K M k m) *
            (ks.map fun k' => ((List.finRange M).map fun m' => z (tensorEmbed K M k' m')).sum).prod) :=
      List.map_congr_left fun m _ => hinner m
    rw [hcongr, list_map_mul_right_sum]

private lemma prod_scale_const {α : Type*} (l : List α) (c : ℝ) (f : α → ℝ) :
    (l.map fun x => c * f x).prod = c ^ l.length * (l.map f).prod := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ', ih]
    ring

/-- **`CTS_11c` (Complete Cross-Fiber Tensor Lift Exact All-State Multi-Rate Behavioral Quotient):**
For EVERY positive-cone macro hypergraph `G0 : OneLawHypergraph K` (of arbitrary mixed arities and
signs in `{.zero, .pos}`), EVERY uniform fiber multiplicity `M ≥ 1`, EVERY multi-rate vector `r0`,
EVERY non-negative macro drive `u0`, EVERY threshold `τ ≥ 0`, and **EVERY arbitrary unsynchronized
off-diagonal non-negative initial micro-state `zA0 : Fin (K * M) → ℝ`**:
1. Every micro-edge of `G_lift = tensorLiftHypergraph K M hM G0` preserves the native multiplicity
   and arity of `G0`;
2. Linear fiber averaging `tensorFiberAvg K M` commutes **identically from `t = 0` across all `t : ℕ`**
   with nonlinear multi-rate `ol1LeakyIter`:
   `tensorFiberAvg (ol1LeakyIter ... G_lift ... zA0 t) = ol1LeakyIter ... (scaleMacroByArity K M G0) ... (tensorFiberAvg zA0) t`. -/
theorem cts11c_complete_tensor_fiber_lift_exact_all_state_multirate_behavioral_quotient
    {K M : ℕ} (hM : 1 ≤ M) (G0 : OneLawHypergraph K)
    (hpos : ∀ k : Fin K, ∀ e ∈ G0.incoming k, e.sign ≠ TermSign.neg)
    (g gL tau : ℝ) (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (r0 : Fin K → ℝ) (hr0 : ∀ k, 0 ≤ r0 k) (hr1 : ∀ k, r0 k ≤ 1)
    (u0 : ℕ → Fin K → ℝ) (hu0 : ∀ t k, 0 ≤ u0 t k) :
    let G_lift := tensorLiftHypergraph K M hM G0
    let G0_sc := scaleMacroByArity K M G0
    let pi := tensorProj K M hM
    let phi := tensorFiberAvg K M
    (∀ (k : Fin K) (m : Fin M), pi (tensorEmbed K M k m) = k) ∧
    (∀ i : Fin (K * M), ∀ e' ∈ G_lift.incoming i,
      ∃ e ∈ G0.incoming (pi i),
        e'.sign = e.sign ∧ e'.mult = e.mult ∧ e'.factors.length = e.factors.length) ∧
    (∀ zA0 : Fin (K * M) → ℝ, (∀ i, 0 ≤ zA0 i) →
      ∀ (t : ℕ) (k : Fin K),
        phi (ol1LeakyIter g gL tau G_lift (r0 ∘ pi) (fun s => u0 s ∘ pi) zA0 t) k =
          ol1LeakyIter g gL tau G0_sc r0 u0 (phi zA0) t k) := by
  dsimp only
  set G_lift := tensorLiftHypergraph K M hM G0
  set G0_sc := scaleMacroByArity K M G0
  set pi := tensorProj K M hM
  set phi := tensorFiberAvg K M
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 (by omega)
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  have hlen_expand : ∀ (fs : List (Fin K)) {facs : List (Fin (K * M))},
      facs ∈ expandFactorChoices K M fs → facs.length = fs.length := by
    intro fs
    induction fs with
    | nil =>
      intro facs hf
      simp only [expandFactorChoices, List.mem_singleton] at hf
      subst hf; rfl
    | cons k ks ih =>
      intro facs hf
      simp only [expandFactorChoices, List.mem_flatMap, List.mem_map] at hf
      rcases hf with ⟨m, _, rest, hrest, rfl⟩
      simp [ih hrest]
  have hmeta : ∀ i : Fin (K * M), ∀ e' ∈ G_lift.incoming i,
      ∃ e ∈ G0.incoming (pi i),
        e'.sign = e.sign ∧ e'.mult = e.mult ∧ e'.factors.length = e.factors.length := by
    intro i e' he'
    dsimp [G_lift, tensorLiftHypergraph] at he'
    rcases List.mem_flatMap.1 he' with ⟨e, he, hfac⟩
    rcases List.mem_map.1 hfac with ⟨facs, hfacs, rfl⟩
    exact ⟨e, he, rfl, rfl, hlen_expand e.factors hfacs⟩
  -- Key factorization: for EVERY non-negative `z`, `G_lift.signedSum z i = G0_sc.signedSum (phi z) (pi i)`
  -- and `G_lift.denomSum z i = G0_sc.denomSum (phi z) (pi i)`!
  have hfactor_SD : ∀ (z : Fin (K * M) → ℝ), (∀ j, 0 ≤ z j) → ∀ i : Fin (K * M),
      G_lift.signedSum z i = G0_sc.signedSum (phi z) (pi i) ∧
      G_lift.denomSum z i = G0_sc.denomSum (phi z) (pi i) := by
    intro z hz_nn i
    have hsum_eq_M_phi : ∀ k' : Fin K,
        ((List.finRange M).map fun m => z (tensorEmbed K M k' m)).sum = (M : ℝ) * phi z k' := by
      intro k'
      dsimp [phi, tensorFiberAvg]
      field_simp [hM_ne]
    have hphi_nn : ∀ k' : Fin K, 0 ≤ phi z k' := by
      intro k'
      dsimp [phi, tensorFiberAvg]
      refine div_nonneg (List.sum_nonneg fun v hv => ?_) hM_pos.le
      rcases List.mem_map.1 hv with ⟨m, _, rfl⟩
      exact hz_nn _
    have hexp_sum : ∀ fs : List (Fin K),
        ((expandFactorChoices K M fs).map fun facs => (facs.map z).prod).sum =
          (M : ℝ) ^ fs.length * (fs.map (phi z)).prod := by
      intro fs
      rw [sum_evalProd_expandFactorChoices z fs]
      have hmap : (fs.map fun k' => ((List.finRange M).map fun m => z (tensorEmbed K M k' m)).sum) =
          (fs.map fun k' => (M : ℝ) * phi z k') :=
        List.map_congr_left fun k' _ => hsum_eq_M_phi k'
      rw [hmap, prod_scale_const]
    refine ⟨?_, ?_⟩
    · unfold OneLawHypergraph.signedSum
      dsimp [G_lift, G0_sc, tensorLiftHypergraph, scaleMacroByArity]
      rw [list_flatMap_map_sum', List.map_map]
      congr 1
      refine List.map_congr_left fun e _ => ?_
      rw [List.map_map]
      have hmap_s :
          ((expandFactorChoices K M e.factors).map
            ((fun x : OneLawTerm (K * M) => x.sign.toReal * (x.mult : ℝ) * x.evalProd z) ∘
              fun facs => (⟨e.sign, e.mult, facs⟩ : OneLawTerm (K * M)))) =
          ((expandFactorChoices K M e.factors).map
            fun facs => (e.sign.toReal * (e.mult : ℝ)) * (facs.map z).prod) := by
        refine List.map_congr_left fun _ _ => rfl
      rw [hmap_s, list_map_mul_left_sum, hexp_sum e.factors]
      dsimp only [Function.comp_apply, OneLawTerm.evalProd]
      push_cast
      ring
    · unfold OneLawHypergraph.denomSum
      dsimp [G_lift, G0_sc, tensorLiftHypergraph, scaleMacroByArity]
      rw [list_flatMap_map_sum', List.map_map]
      congr 1
      refine List.map_congr_left fun e _ => ?_
      rw [List.map_map]
      have habs_each :
          ((expandFactorChoices K M e.factors).map
            ((fun x : OneLawTerm (K * M) => (x.mult : ℝ) * |x.evalProd z|) ∘
              fun facs => (⟨e.sign, e.mult, facs⟩ : OneLawTerm (K * M)))) =
          ((expandFactorChoices K M e.factors).map
            fun facs => (e.mult : ℝ) * (facs.map z).prod) := by
        refine List.map_congr_left fun facs _ => ?_
        dsimp only [Function.comp_apply, OneLawTerm.evalProd]
        have hnn_p : 0 ≤ (facs.map z).prod :=
          List.prod_nonneg fun v hv => by rcases List.mem_map.1 hv with ⟨j, _, rfl⟩; exact hz_nn j
        rw [abs_of_nonneg hnn_p]
      rw [habs_each]
      dsimp only [Function.comp_apply, OneLawTerm.evalProd]
      have habs_mac : |(e.factors.map (phi z)).prod| = (e.factors.map (phi z)).prod :=
        abs_of_nonneg (List.prod_nonneg fun v hv => by
          rcases List.mem_map.1 hv with ⟨k', _, rfl⟩; exact hphi_nn k')
      rw [habs_mac, list_map_mul_left_sum, hexp_sum e.factors]
      push_cast
      ring
  -- Non-negativity invariance of `ol1LeakyIter` on `G_lift`
  have hlift_nonneg : ∀ (zA0 : Fin (K * M) → ℝ), (∀ i, 0 ≤ zA0 i) →
      ∀ (t : ℕ) (i : Fin (K * M)),
        0 ≤ ol1LeakyIter g gL tau G_lift (r0 ∘ pi) (fun s => u0 s ∘ pi) zA0 t i := by
    intro zA0 hz0 t; induction t with
    | zero => exact hz0
    | succ t ih =>
      intro i
      set zt := ol1LeakyIter g gL tau G_lift (r0 ∘ pi) (fun s => u0 s ∘ pi) zA0 t
      dsimp only [ol1LeakyIter, ol1LeakyStep, Function.comp_apply]
      have hS_nn : 0 ≤ G_lift.signedSum zt i := by
        unfold OneLawHypergraph.signedSum
        refine List.sum_nonneg fun v hv => ?_
        rcases List.mem_map.1 hv with ⟨e', he', rfl⟩
        obtain ⟨e, he, hs_eq, _, _⟩ := hmeta i e' he'
        have hs_nn : 0 ≤ e'.sign.toReal := by
          rw [hs_eq]
          have hnot_neg := hpos (pi i) e he
          cases hs_c : e.sign
          · exact absurd hs_c hnot_neg
          · simp [TermSign.toReal]
          · simp [TermSign.toReal]
        have hp_nn : 0 ≤ e'.evalProd zt := by
          unfold OneLawTerm.evalProd
          exact List.prod_nonneg fun w hw => by rcases List.mem_map.1 hw with ⟨j, _, rfl⟩; exact ih j
        exact mul_nonneg (mul_nonneg hs_nn (Nat.cast_nonneg _)) hp_nn
      have hD_nn : 0 ≤ G_lift.denomSum zt i := by
        unfold OneLawHypergraph.denomSum
        exact List.sum_nonneg fun v hv => by
          rcases List.mem_map.1 hv with ⟨e', _, rfl⟩
          exact mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
      have hy_nn : 0 ≤ ol1Target g gL G_lift (u0 t ∘ pi) zt i := by
        unfold ol1Target
        dsimp only [Function.comp_apply]
        have hu_nn := hu0 t (pi i)
        have hnum : 0 ≤ u0 t (pi i) + g * G_lift.signedSum zt i :=
          add_nonneg hu_nn (mul_nonneg hg.le hS_nn)
        have hden : 0 < gL + |u0 t (pi i)| + g * G_lift.denomSum zt i := by
          have : 0 ≤ |u0 t (pi i)| := abs_nonneg _
          have : 0 ≤ g * G_lift.denomSum zt i := mul_nonneg hg.le hD_nn
          linarith
        exact div_nonneg hnum hden.le
      have hstep_nn : 0 ≤ ol1Step g gL tau G_lift (u0 t ∘ pi) zt i :=
        shrinkTau_nonneg_of_nonneg htau hy_nn
      have h1r : 0 ≤ 1 - r0 (pi i) := sub_nonneg.2 (hr1 (pi i))
      exact add_nonneg (mul_nonneg h1r (ih i)) (mul_nonneg (hr0 (pi i)) hstep_nn)
  refine ⟨fun k m => tensorProj_embed hM k m, hmeta, fun zA0 hz0 t => ?_⟩
  induction t with
  | zero => intro k; rfl
  | succ t ih =>
    intro k
    set zt := ol1LeakyIter g gL tau G_lift (r0 ∘ pi) (fun s => u0 s ∘ pi) zA0 t
    have hzt_nn := hlift_nonneg zA0 hz0 t
    have hstep_eq : ∀ m : Fin M,
        ol1Step g gL tau G_lift (u0 t ∘ pi) zt (tensorEmbed K M k m) =
          ol1Step g gL tau G0_sc (u0 t) (phi zt) k := by
      intro m
      obtain ⟨hS, hD⟩ := hfactor_SD zt hzt_nn (tensorEmbed K M k m)
      have hpi : pi (tensorEmbed K M k m) = k := tensorProj_embed hM k m
      unfold ol1Step ol1Target
      dsimp only [Function.comp_apply]
      rw [hS, hD, hpi]
    dsimp only [ol1LeakyIter]
    rw [← funext ih]
    dsimp only [phi, tensorFiberAvg, ol1LeakyStep, Function.comp_apply]
    have hmap_eq :
        ((List.finRange M).map fun m =>
          (1 - r0 (pi (tensorEmbed K M k m))) * zt (tensorEmbed K M k m) +
            r0 (pi (tensorEmbed K M k m)) *
              ol1Step g gL tau G_lift (u0 t ∘ pi) zt (tensorEmbed K M k m)) =
        ((List.finRange M).map fun m =>
          (1 - r0 k) * zt (tensorEmbed K M k m) +
            r0 k * ol1Step g gL tau G0_sc (u0 t) (tensorFiberAvg K M zt) k) := by
      refine List.map_congr_left fun m _ => ?_
      have hpi_m : pi (tensorEmbed K M k m) = k := tensorProj_embed hM k m
      have hst_m : ol1Step g gL tau G_lift (u0 t ∘ pi) zt (tensorEmbed K M k m) =
          ol1Step g gL tau G0_sc (u0 t) (tensorFiberAvg K M zt) k := hstep_eq m
      rw [hpi_m, hst_m]
    rw [hmap_eq, list_map_add_sum, list_map_mul_left_sum, list_map_const_sum,
      List.length_finRange]
    rw [div_eq_iff hM_ne]
    calc (1 - r0 k) * ((List.finRange M).map fun m => zt (tensorEmbed K M k m)).sum +
          (M : ℝ) * (r0 k * ol1Step g gL tau G0_sc (u0 t) (tensorFiberAvg K M zt) k)
        = (1 - r0 k) * ((((List.finRange M).map fun m => zt (tensorEmbed K M k m)).sum / (M : ℝ)) * (M : ℝ)) +
          (M : ℝ) * (r0 k * ol1Step g gL tau G0_sc (u0 t) (tensorFiberAvg K M zt) k) := by
          rw [div_mul_cancel₀ _ hM_ne]
      _ = ((1 - r0 k) * (((List.finRange M).map fun m => zt (tensorEmbed K M k m)).sum / (M : ℝ)) +
            r0 k * ol1Step g gL tau G0_sc (u0 t) (tensorFiberAvg K M zt) k) * (M : ℝ) := by ring

/-! ## §3. `CTS_12` — Un-Restored Cubic `(19/20)^d` Collapse vs. All-Depth `T = 2L - 1` Gain-Restored Ternary Quorum-Tree `> 3/5` Margin -/

/-- Map indices inside a `OneLawTerm`. -/
def mapTerm {A B : ℕ} (f : Fin A → Fin B) (e : OneLawTerm A) : OneLawTerm B :=
  ⟨e.sign, e.mult, e.factors.map f⟩

lemma mapTerm_evalProd {A B : ℕ} (f : Fin A → Fin B) (e : OneLawTerm A) (z : Fin B → ℝ) :
    (mapTerm f e).evalProd z = e.evalProd (z ∘ f) := by
  unfold mapTerm OneLawTerm.evalProd
  rw [List.map_map]

private lemma list_map_const_nat_sum {α : Type*} (l : List α) (k : ℕ) :
    (l.map fun _ => k).sum = l.length * k := by
  induction l with
  | nil => simp
  | cons _ xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    ring

/-- Node count of a depth-`(L + 1)` gain-restored `d`-ary quorum tree (`d^(L + 1)` leaves). -/
def grTreeSize (d : ℕ) : ℕ → ℕ
  | 0 => d + 1
  | L + 1 => d * grTreeSize d L + (d + 1)

private lemma grTreeSize_pos (d : ℕ) : ∀ L : ℕ, 0 < grTreeSize d L
  | 0 => by simp [grTreeSize]
  | L + 1 => by simp [grTreeSize]

/-- Embed node `j` of child subtree `c : Fin d` into the depth-`(L + 2)` tree. -/
def grChildEmbed (d L : ℕ) (c : Fin d) (j : Fin (grTreeSize d L)) :
    Fin (grTreeSize d (L + 1)) :=
  ⟨c.1 * grTreeSize d L + j.1, by
    dsimp [grTreeSize]
    have hc : c.1 + 1 ≤ d := c.2
    have hj : j.1 < grTreeSize d L := j.2
    calc c.1 * grTreeSize d L + j.1 < c.1 * grTreeSize d L + grTreeSize d L :=
        Nat.add_lt_add_left hj _
      _ = (c.1 + 1) * grTreeSize d L := by ring
      _ ≤ d * grTreeSize d L := Nat.mul_le_mul_right (grTreeSize d L) hc
      _ < d * grTreeSize d L + (d + 1) := by omega⟩

private lemma grChildEmbed_inj {d L : ℕ} {c1 c2 : Fin d} {j1 j2 : Fin (grTreeSize d L)}
    (h : grChildEmbed d L c1 j1 = grChildEmbed d L c2 j2) :
    c1 = c2 ∧ j1 = j2 := by
  have hv := congrArg Fin.val h
  dsimp [grChildEmbed] at hv
  have hn : 0 < grTreeSize d L := grTreeSize_pos d L
  have hc1 : (c1.1 * grTreeSize d L + j1.1) / grTreeSize d L = c1.1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt j1.2, Nat.zero_add]
  have hc2 : (c2.1 * grTreeSize d L + j2.1) / grTreeSize d L = c2.1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt j2.2, Nat.zero_add]
  have hce : c1.1 = c2.1 := by rw [← hc1, hv, hc2]
  exact ⟨Fin.ext hce, Fin.ext (by rw [hce] at hv; omega)⟩

/-- Top-level unary restoration relay coordinate `c : Fin d` of a depth-`(L + 2)` tree. -/
def grRestorerEmbed (d L : ℕ) (c : Fin d) : Fin (grTreeSize d (L + 1)) :=
  ⟨d * grTreeSize d L + c.1, by dsimp [grTreeSize]; omega⟩

/-- Root output coordinate of a depth-`(L + 1)` gain-restored `d`-ary quorum tree. -/
def grRootCoord (d : ℕ) : ∀ (L : ℕ), Fin (grTreeSize d L)
  | 0 => ⟨d, by simp [grTreeSize]⟩
  | L + 1 => ⟨d * grTreeSize d L + d, by simp [grTreeSize]⟩

/-- Base-level leaf coordinate `c : Fin d` of a depth-`1` tree. -/
def grBaseLeaf (d : ℕ) (c : Fin d) : Fin (grTreeSize d 0) :=
  ⟨c.1, by dsimp [grTreeSize]; omega⟩

/-- Ordered list of all `d^(L + 1)` input leaf coordinates of a depth-`(L + 1)` tree. -/
def grLeafList (d : ℕ) : ∀ (L : ℕ), List (Fin (grTreeSize d L))
  | 0 => (List.finRange d).map (grBaseLeaf d)
  | L + 1 =>
    (List.finRange d).flatMap fun c =>
      (grLeafList d L).map (grChildEmbed d L c)

/-- Recursive depth-`(L + 1)` gain-restored `d`-ary quorum tree (`L + 1` arity-`d` merge stages
interleaved with `L` unary gain-restoration stages, physical synchronous latency `2(L + 1) - 1`). -/
def grTree (d m_e : ℕ) : ∀ (L : ℕ), OneLawHypergraph (grTreeSize d L)
  | 0 =>
    ⟨fun i =>
      if i.1 = d then
        [⟨.pos, m_e, (List.finRange d).map (grBaseLeaf d)⟩]
      else []⟩
  | L + 1 =>
    ⟨fun i =>
      if hi0 : i.1 < d * grTreeSize d L then
        let c : Fin d :=
          ⟨i.1 / grTreeSize d L,
            (Nat.div_lt_iff_lt_mul (grTreeSize_pos d L)).2 hi0⟩
        let j : Fin (grTreeSize d L) :=
          ⟨i.1 % grTreeSize d L, Nat.mod_lt _ (grTreeSize_pos d L)⟩
        ((grTree d m_e L).incoming j).map (mapTerm (grChildEmbed d L c))
      else if hi1 : i.1 < d * grTreeSize d L + d then
        let c : Fin d := ⟨i.1 - d * grTreeSize d L, by omega⟩
        [⟨.pos, m_e, [grChildEmbed d L c (grRootCoord d L)]⟩]
      else
        [⟨.pos, m_e, (List.finRange d).map (grRestorerEmbed d L)⟩]⟩

private lemma grLeafList_length (d : ℕ) : ∀ L : ℕ, (grLeafList d L).length = d ^ (L + 1)
  | 0 => by simp [grLeafList]
  | L + 1 => by
    have hconst :
        ((List.finRange d).map fun c =>
          ((grLeafList d L).map (grChildEmbed d L c)).length).sum =
        d * d ^ (L + 1) := by
      have h1 : ((List.finRange d).map fun c =>
          ((grLeafList d L).map (grChildEmbed d L c)).length) =
          (List.finRange d).map (fun _ => d ^ (L + 1)) := by
        refine List.map_congr_left fun _ _ => ?_
        rw [List.length_map, grLeafList_length d L]
      rw [h1, list_map_const_nat_sum, List.length_finRange]
    dsimp [grLeafList]
    rw [List.length_flatMap, hconst]
    exact (pow_succ' d (L + 1)).symm

private lemma grLeafList_nodup (d : ℕ) : ∀ L : ℕ, (grLeafList d L).Nodup
  | 0 => (List.nodup_finRange d).map fun _ _ h =>
      Fin.ext (by have hv := congrArg Fin.val h; dsimp [grBaseLeaf] at hv; exact hv)
  | L + 1 => by
    dsimp [grLeafList]
    refine nodup_flatMap_of_disjoint
      (fun c => (grLeafList d L).map (grChildEmbed d L c))
      (List.nodup_finRange d)
      (fun c _ => (grLeafList_nodup d L).map fun _ _ h => (grChildEmbed_inj h).2)
      (fun c1 _ c2 _ y hy1 hy2 => ?_)
    rcases List.mem_map.1 hy1 with ⟨j1, _, rfl⟩
    rcases List.mem_map.1 hy2 with ⟨j2, _, heq⟩
    exact (grChildEmbed_inj heq.symm).1

private lemma grRoot_notMem_leaves (d : ℕ) : ∀ L : ℕ, grRootCoord d L ∉ grLeafList d L
  | 0 => by
    intro hmem
    rcases List.mem_map.1 hmem with ⟨c, _, heq⟩
    have hv := congrArg Fin.val heq
    dsimp [grBaseLeaf, grRootCoord] at hv
    exact Nat.ne_of_lt c.2 hv
  | L + 1 => by
    intro hmem
    dsimp [grLeafList] at hmem
    rcases List.mem_flatMap.1 hmem with ⟨c, _, hj⟩
    rcases List.mem_map.1 hj with ⟨j, _, heq⟩
    have hv := congrArg Fin.val heq
    dsimp [grChildEmbed, grRootCoord] at hv
    have hlt : c.1 * grTreeSize d L + j.1 < d * grTreeSize d L := by
      calc c.1 * grTreeSize d L + j.1 < c.1 * grTreeSize d L + grTreeSize d L :=
          Nat.add_lt_add_left j.2 _
        _ = (c.1 + 1) * grTreeSize d L := by ring
        _ ≤ d * grTreeSize d L := Nat.mul_le_mul_right _ c.2
    omega

private lemma grTree_incoming_child (d m_e L : ℕ) (c : Fin d) (j : Fin (grTreeSize d L)) :
    (grTree d m_e (L + 1)).incoming (grChildEmbed d L c j) =
      ((grTree d m_e L).incoming j).map (mapTerm (grChildEmbed d L c)) := by
  have hn : 0 < grTreeSize d L := grTreeSize_pos d L
  have hlt : (grChildEmbed d L c j).1 < d * grTreeSize d L := by
    dsimp [grChildEmbed]
    calc c.1 * grTreeSize d L + j.1 < c.1 * grTreeSize d L + grTreeSize d L :=
        Nat.add_lt_add_left j.2 _
      _ = (c.1 + 1) * grTreeSize d L := by ring
      _ ≤ d * grTreeSize d L := Nat.mul_le_mul_right _ c.2
  dsimp only [grTree]
  rw [dif_pos hlt]
  have hc_div : (c.1 * grTreeSize d L + j.1) / grTreeSize d L = c.1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt j.2, Nat.zero_add]
  have hj_mod : (c.1 * grTreeSize d L + j.1) % grTreeSize d L = j.1 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
  have hc_eq : (⟨(grChildEmbed d L c j).1 / grTreeSize d L,
      (Nat.div_lt_iff_lt_mul hn).2 hlt⟩ : Fin d) = c :=
    Fin.ext (by dsimp [grChildEmbed]; exact hc_div)
  have hj_eq : (⟨(grChildEmbed d L c j).1 % grTreeSize d L, Nat.mod_lt _ hn⟩ :
      Fin (grTreeSize d L)) = j :=
    Fin.ext (by dsimp [grChildEmbed]; exact hj_mod)
  rw [hc_eq, hj_eq]

private lemma grTree_incoming_restorer (d m_e L : ℕ) (c : Fin d) :
    (grTree d m_e (L + 1)).incoming (grRestorerEmbed d L c) =
      [⟨.pos, m_e, [grChildEmbed d L c (grRootCoord d L)]⟩] := by
  have hnot0 : ¬ (grRestorerEmbed d L c).1 < d * grTreeSize d L := by
    dsimp [grRestorerEmbed]; omega
  have hlt1 : (grRestorerEmbed d L c).1 < d * grTreeSize d L + d := by
    dsimp [grRestorerEmbed]; omega
  dsimp only [grTree]
  rw [dif_neg hnot0, dif_pos hlt1]
  have hc_eq : (⟨(grRestorerEmbed d L c).1 - d * grTreeSize d L, by omega⟩ : Fin d) = c :=
    Fin.ext (by dsimp [grRestorerEmbed]; omega)
  rw [hc_eq]

private lemma grTree_incoming_root (d m_e L : ℕ) :
    (grTree d m_e (L + 1)).incoming (grRootCoord d (L + 1)) =
      [⟨.pos, m_e, (List.finRange d).map (grRestorerEmbed d L)⟩] := by
  have hnot0 : ¬ (grRootCoord d (L + 1)).1 < d * grTreeSize d L := by
    dsimp [grRootCoord]; omega
  have hnot1 : ¬ (grRootCoord d (L + 1)).1 < d * grTreeSize d L + d := by
    dsimp [grRootCoord]; omega
  dsimp only [grTree]
  rw [dif_neg hnot0, dif_neg hnot1]

private lemma grTree_iter_child (d m_e L : ℕ) (g gL tau : ℝ)
    (z0 : Fin (grTreeSize d (L + 1)) → ℝ) (c : Fin d) :
    ∀ (t : ℕ) (j : Fin (grTreeSize d L)),
      ol1Iter g gL tau (grTree d m_e (L + 1)) (fun _ _ => 0) z0 t
          (grChildEmbed d L c j) =
        ol1Iter g gL tau (grTree d m_e L) (fun _ _ => 0)
          (z0 ∘ grChildEmbed d L c) t j := by
  set emb := grChildEmbed d L c
  have hstep_comm : ∀ (z : Fin (grTreeSize d (L + 1)) → ℝ) (j : Fin (grTreeSize d L)),
      ol1Step g gL tau (grTree d m_e (L + 1)) (fun _ => 0) z (emb j) =
        ol1Step g gL tau (grTree d m_e L) (fun _ => 0) (z ∘ emb) j := by
    intro z j
    have hS : (grTree d m_e (L + 1)).signedSum z (emb j) =
        (grTree d m_e L).signedSum (z ∘ emb) j := by
      unfold OneLawHypergraph.signedSum
      rw [grTree_incoming_child, List.map_map]
      congr 1
      refine List.map_congr_left fun e _ => ?_
      dsimp [Function.comp_apply]
      rw [mapTerm_evalProd emb e z]
      dsimp [mapTerm]
    have hD : (grTree d m_e (L + 1)).denomSum z (emb j) =
        (grTree d m_e L).denomSum (z ∘ emb) j := by
      unfold OneLawHypergraph.denomSum
      rw [grTree_incoming_child, List.map_map]
      congr 1
      refine List.map_congr_left fun e _ => ?_
      dsimp [Function.comp_apply]
      rw [mapTerm_evalProd emb e z]
      dsimp [mapTerm]
    unfold ol1Step ol1Target
    rw [hS, hD]
  intro t; induction t with
  | zero => intro j; rfl
  | succ t ih =>
    intro j
    dsimp only [ol1Iter]
    rw [hstep_comm _ j]
    have hfun : (ol1Iter g gL tau (grTree d m_e (L + 1)) (fun _ _ => 0) z0 t ∘ emb) =
        ol1Iter g gL tau (grTree d m_e L) (fun _ _ => 0) (z0 ∘ emb) t := funext ih
    rw [hfun]

private lemma grTree_wellFormed (d m_e : ℕ) (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (hm8 : m_e ≤ 8) :
    ∀ (L : ℕ) (i : Fin (grTreeSize d L)),
      (((grTree d m_e L).incoming i).map OneLawTerm.factors).Nodup ∧
      ∀ e ∈ (grTree d m_e L).incoming i,
        e.sign = TermSign.pos ∧ e.mult ≤ 8 ∧ 1 ≤ e.factors.length ∧ e.factors.length ≤ 3
  | 0, i => by
    dsimp [grTree]
    split_ifs
    · refine ⟨by simp, fun e he => ?_⟩
      simp only [List.mem_singleton] at he
      subst he
      simp [hd1, hd3, hm8]
    · simp
  | L + 1, i => by
    have hn : 0 < grTreeSize d L := grTreeSize_pos d L
    by_cases hi0 : i.1 < d * grTreeSize d L
    · set c : Fin d :=
        ⟨i.1 / grTreeSize d L,
          (Nat.div_lt_iff_lt_mul hn).2 hi0⟩
      set j : Fin (grTreeSize d L) := ⟨i.1 % grTreeSize d L, Nat.mod_lt _ hn⟩
      have hi_eq : i = grChildEmbed d L c j := Fin.ext (by
        dsimp [grChildEmbed, c, j]
        have := Nat.div_add_mod i.1 (grTreeSize d L)
        nlinarith)
      rw [hi_eq, grTree_incoming_child]
      obtain ⟨hnd_j, hwf_j⟩ := grTree_wellFormed d m_e hd1 hd3 hm8 L j
      refine ⟨?_, ?_⟩
      · have hmap_f :
            ((((grTree d m_e L).incoming j).map (mapTerm (grChildEmbed d L c))).map
              OneLawTerm.factors) =
            (((grTree d m_e L).incoming j).map OneLawTerm.factors).map
              (List.map (grChildEmbed d L c)) := by
          rw [List.map_map, List.map_map]
          rfl
        rw [hmap_f]
        exact hnd_j.map (List.map_injective_iff.2 fun _ _ h => (grChildEmbed_inj h).2)
      · intro e' he'
        rcases List.mem_map.1 he' with ⟨e, he, rfl⟩
        obtain ⟨hs, hm, hl1, hl3⟩ := hwf_j e he
        dsimp [mapTerm]
        simp [hs, hm, hl1, hl3]
    · by_cases hi1 : i.1 < d * grTreeSize d L + d
      · set c : Fin d := ⟨i.1 - d * grTreeSize d L, by omega⟩
        have hi_eq : i = grRestorerEmbed d L c := Fin.ext (by dsimp [grRestorerEmbed, c]; omega)
        rw [hi_eq, grTree_incoming_restorer]
        refine ⟨by simp, fun e he => ?_⟩
        simp only [List.mem_singleton] at he
        subst he
        exact ⟨rfl, hm8, by simp, by simp⟩
      · have hi_lt : i.1 < d * grTreeSize d L + (d + 1) := i.2
        have hi_eq : i = grRootCoord d (L + 1) := Fin.ext (by dsimp [grRootCoord]; omega)
        rw [hi_eq, grTree_incoming_root]
        refine ⟨by simp, fun e he => ?_⟩
        simp only [List.mem_singleton] at he
        subst he
        simp [hd1, hd3, hm8]

/-- **`CTS_12` (Un-Restored Cubic `(19/20)^d` Collapse vs. All-Depth `T = 2L - 1` Gain-Restored Ternary Quorum-Tree `> 3/5` Margin & Exact Arrival Latency):**
At canonical gains `g = 11/32, g_L = 1/2` and `0 ≤ τ ≤ 1/64`:
1. **Un-Restored Cubic `m = 8` Cascade Geometric Collapse (`restore_gain = false`):**
   For every `x_0 ≥ 0`, iterating `f_3(x) = shrink_τ((g · 8 x^3)/(g_L + g · 8 x^3))` satisfies
   `0 ≤ f_3^[d](x_0) ≤ (19/20)^d x_0` for all `d : ℕ` and converges to `0` as `d → ∞`;
2. **All-Depth Gain-Restored Ternary Quorum Tree (`G_L = grTree 3 8 L`, `K = 3^(L + 1)` leaves):**
   For **EVERY** tree level `L : ℕ` (`mergeDepth = L + 1 ≥ 1`, physical latency `T = 2(L + 1) - 1 = 2L + 1`):
   - *(a) Native Legality:* `3^(L + 1)` distinct leaves, `0` duplicate factor tuples (`Nodup`),
     `e.sign = .pos`, `e.mult ≤ 8`, and `1 ≤ e.factors.length ≤ 3`;
   - *(b) Exact Pre-Arrival Silence (`t < 2L + 1`):* When internal nodes start at rest (`0`), the root
     is `0` at **every** tick `t < 2L + 1` (even when all leaves are active);
   - *(c) Exact Single-Drop Soundness:* Whenever any leaf `v ∈ grLeafList 3 L` has `z_0(v) = 0`, the
     root is `0` at arrival tick `t = 2L + 1` (for arbitrary `z_0`) AND at **all `t : ℕ`** when
     internal nodes start at rest;
   - *(d) Uniform `> 3/5 > 1/2` All-Depth Root Margin at `T = 2L + 1`:* Whenever `z_0 ≥ 0` and all
     `3^(L + 1)` leaves satisfy `z_0(v) ≥ 2/3`, the root output at `t = 2L + 1` satisfies
     `3/5 < ol1Iter ... G_L 0 z_0 (2 * L + 1) (grRootCoord 3 L)`. -/
theorem cts12_unrestored_cubic_decay_vs_all_depth_2L_minus_1_gain_restored_quorum_tree_margin
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 64) :
    let cubicStep : ℝ → ℝ := fun x =>
      shrinkTau tau ((g * (8 * x ^ 3)) / (gL + g * (8 * x ^ 3)))
    (∀ x0 : ℝ, 0 ≤ x0 →
      (∀ d : ℕ, 0 ≤ (cubicStep^[d]) x0 ∧ (cubicStep^[d]) x0 ≤ (19 / 20) ^ d * x0) ∧
      Filter.Tendsto (fun d : ℕ => (cubicStep^[d]) x0) Filter.atTop (nhds 0)) ∧
    (∀ L : ℕ,
      let G_L := grTree 3 8 L
      let leaves := grLeafList 3 L
      let root := grRootCoord 3 L
      (leaves.length = 3 ^ (L + 1) ∧ leaves.Nodup ∧
        ∀ i : Fin (grTreeSize 3 L),
          ((G_L.incoming i).map OneLawTerm.factors).Nodup ∧
          ∀ e ∈ G_L.incoming i,
            e.sign = TermSign.pos ∧ e.mult ≤ 8 ∧ 1 ≤ e.factors.length ∧ e.factors.length ≤ 3) ∧
      (∀ z0 : Fin (grTreeSize 3 L) → ℝ,
        (∀ i, i ∉ leaves → z0 i = 0) →
        ∀ t : ℕ, t < 2 * L + 1 → ol1Iter g gL tau G_L (fun _ _ => 0) z0 t root = 0) ∧
      (∀ z0 : Fin (grTreeSize 3 L) → ℝ,
        (∃ v ∈ leaves, z0 v = 0) →
        ol1Iter g gL tau G_L (fun _ _ => 0) z0 (2 * L + 1) root = 0 ∧
        ((∀ i, i ∉ leaves → z0 i = 0) →
          ∀ t : ℕ, ol1Iter g gL tau G_L (fun _ _ => 0) z0 t root = 0)) ∧
      (∀ z0 : Fin (grTreeSize 3 L) → ℝ,
        (∀ v ∈ leaves, (2 : ℝ) / 3 ≤ z0 v) →
        (3 : ℝ) / 5 < ol1Iter g gL tau G_L (fun _ _ => 0) z0 (2 * L + 1) root)) := by
  dsimp only
  set cubicStep : ℝ → ℝ := fun x =>
    shrinkTau tau ((g * (8 * x ^ 3)) / (gL + g * (8 * x ^ 3)))
  -- Part 1: Un-restored cubic cascade `≤ (19/20)^d * x0 → 0`
  have hcubic_one : ∀ x : ℝ, 0 ≤ x → 0 ≤ cubicStep x ∧ cubicStep x ≤ (19 / 20) * x := by
    intro x hx
    dsimp [cubicStep]
    have hnum_nn : 0 ≤ g * (8 * x ^ 3) := by rw [hg]; positivity
    have hden_pos : 0 < gL + g * (8 * x ^ 3) := by rw [hgL]; linarith
    set y := (g * (8 * x ^ 3)) / (gL + g * (8 * x ^ 3))
    have hy_nn : 0 ≤ y := div_nonneg hnum_nn hden_pos.le
    refine ⟨shrinkTau_nonneg_of_nonneg htau0 hy_nn, ?_⟩
    have hsh : shrinkTau tau y ≤ y := shrinkTau_le_self_of_nonneg htau0 hy_nn
    have hy_bound : y ≤ (19 / 20) * x := by
      dsimp [y]
      rw [div_le_iff₀ hden_pos, hg, hgL]
      have hsos :
          9747 * (38 - 220 * x ^ 2 + 209 * x ^ 3) =
            (627 * x + 220) * (57 * x - 40) ^ 2 + 18386 := by ring
      have hsq : 0 ≤ (57 * x - 40) ^ 2 := sq_nonneg _
      have hlin : 0 ≤ 627 * x + 220 := by linarith
      have hpoly_pos : 0 ≤ 38 - 220 * x ^ 2 + 209 * x ^ 3 := by
        have := mul_nonneg hlin hsq
        linarith
      have hdiff_id :
          (19 / 20) * x * (1 / 2 + (11 / 32) * (8 * x ^ 3)) - (11 / 32) * (8 * x ^ 3) =
            (x / 80) * (38 - 220 * x ^ 2 + 209 * x ^ 3) := by ring
      have hprod_nn : 0 ≤ (x / 80) * (38 - 220 * x ^ 2 + 209 * x ^ 3) :=
        mul_nonneg (by linarith) hpoly_pos
      linarith
    exact hsh.trans hy_bound
  have hpart1 : ∀ x0 : ℝ, 0 ≤ x0 →
      (∀ d : ℕ, 0 ≤ (cubicStep^[d]) x0 ∧ (cubicStep^[d]) x0 ≤ (19 / 20) ^ d * x0) ∧
      Filter.Tendsto (fun d : ℕ => (cubicStep^[d]) x0) Filter.atTop (nhds 0) := by
    intro x0 hx0
    have hbd : ∀ d : ℕ, 0 ≤ (cubicStep^[d]) x0 ∧ (cubicStep^[d]) x0 ≤ (19 / 20) ^ d * x0 := by
      intro d; induction d with
      | zero => simp [hx0]
      | succ d ih =>
        rw [Function.iterate_succ_apply']
        obtain ⟨h0, h19⟩ := hcubic_one ((cubicStep^[d]) x0) ih.1
        refine ⟨h0, ?_⟩
        calc cubicStep ((cubicStep^[d]) x0) ≤ (19 / 20) * ((cubicStep^[d]) x0) := h19
          _ ≤ (19 / 20) * ((19 / 20) ^ d * x0) := mul_le_mul_of_nonneg_left ih.2 (by norm_num)
          _ = (19 / 20) ^ (d + 1) * x0 := by rw [pow_succ']; ring
    refine ⟨hbd, ?_⟩
    have hpow : Filter.Tendsto (fun d : ℕ => (19 / 20 : ℝ) ^ d * x0) Filter.atTop (nhds 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 19 / 20)
          (by norm_num : (19 / 20 : ℝ) < 1)).mul_const x0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
      (fun d => (hbd d).1) (fun d => (hbd d).2)
  -- Part 2: Four inductive properties on `grTree 3 8 L`
  have h_pre_silence : ∀ (L : ℕ) (z0 : Fin (grTreeSize 3 L) → ℝ),
      (∀ i, i ∉ grLeafList 3 L → z0 i = 0) →
      ∀ t : ℕ, t < 2 * L + 1 →
        ol1Iter g gL tau (grTree 3 8 L) (fun _ _ => 0) z0 t (grRootCoord 3 L) = 0 := by
    intro L; induction L with
    | zero =>
      intro z0 hz_int t ht
      have ht0 : t = 0 := by omega
      subst ht0
      exact hz_int (grRootCoord 3 0) (grRoot_notMem_leaves 3 0)
    | succ L ih =>
      intro z0 hz_int t ht
      have hchild_int : ∀ (c : Fin 3) (j : Fin (grTreeSize 3 L)),
          j ∉ grLeafList 3 L → (z0 ∘ grChildEmbed 3 L c) j = 0 := by
        intro c j hj_not
        refine hz_int (grChildEmbed 3 L c j) fun hmem => hj_not ?_
        dsimp [grLeafList] at hmem
        rcases List.mem_flatMap.1 hmem with ⟨c', _, hj'⟩
        rcases List.mem_map.1 hj' with ⟨j', hj'_mem, heq⟩
        obtain ⟨_, rfl⟩ := grChildEmbed_inj heq
        exact hj'_mem
      have hrest_not_leaf : ∀ c : Fin 3, grRestorerEmbed 3 L c ∉ grLeafList 3 (L + 1) := by
        intro c hmem
        dsimp [grLeafList] at hmem
        rcases List.mem_flatMap.1 hmem with ⟨c', _, hj'⟩
        rcases List.mem_map.1 hj' with ⟨j', _, heq⟩
        have hv := congrArg Fin.val heq
        dsimp [grChildEmbed, grRestorerEmbed] at hv
        have hlt : c'.1 * grTreeSize 3 L + j'.1 < 3 * grTreeSize 3 L := by
          calc c'.1 * grTreeSize 3 L + j'.1 < c'.1 * grTreeSize 3 L + grTreeSize 3 L :=
              Nat.add_lt_add_left j'.2 _
            _ = (c'.1 + 1) * grTreeSize 3 L := by ring
            _ ≤ 3 * grTreeSize 3 L := Nat.mul_le_mul_right _ c'.2
        omega
      rcases t with _ | t1
      · exact hz_int (grRootCoord 3 (L + 1)) (grRoot_notMem_leaves 3 (L + 1))
      · rcases t1 with _ | s
        · -- `t = 1`: root reads `z0` on restorer 0, which is `0`!
          dsimp only [ol1Iter]
          apply ol1Step_exactDarkRest_of_gatedTerms g gL tau htau0 _ (fun _ => 0) z0 _ rfl
          intro e he _
          rw [grTree_incoming_root, List.mem_singleton] at he
          subst he
          refine ⟨grRestorerEmbed 3 L 0, ?_, hz_int _ (hrest_not_leaf 0)⟩
          exact List.mem_map.2 ⟨0, List.mem_finRange 0, rfl⟩
        · -- `t = s + 2` with `s < 2 * L + 1`: at time `s`, sub-root 0 is `0`, so at `s + 1` restorer 0 is `0`!
          have hs_lt : s < 2 * L + 1 := by omega
          have hsub0 : ol1Iter g gL tau (grTree 3 8 (L + 1)) (fun _ _ => 0) z0 s
              (grChildEmbed 3 L 0 (grRootCoord 3 L)) = 0 := by
            rw [grTree_iter_child]
            exact ih (z0 ∘ grChildEmbed 3 L 0) (hchild_int 0) s hs_lt
          have hrest0 : ol1Iter g gL tau (grTree 3 8 (L + 1)) (fun _ _ => 0) z0 (s + 1)
              (grRestorerEmbed 3 L 0) = 0 := by
            dsimp only [ol1Iter]
            apply ol1Step_exactDarkRest_of_gatedTerms g gL tau htau0 _ (fun _ => 0) _ _ rfl
            intro e he _
            rw [grTree_incoming_restorer, List.mem_singleton] at he
            subst he
            exact ⟨grChildEmbed 3 L 0 (grRootCoord 3 L), List.mem_cons_self, hsub0⟩
          dsimp only [ol1Iter]
          apply ol1Step_exactDarkRest_of_gatedTerms g gL tau htau0 _ (fun _ => 0) _ _ rfl
          intro e he _
          rw [grTree_incoming_root, List.mem_singleton] at he
          subst he
          refine ⟨grRestorerEmbed 3 L 0, ?_, hrest0⟩
          exact List.mem_map.2 ⟨0, List.mem_finRange 0, rfl⟩
  have h_drop_arrival : ∀ (L : ℕ) (z0 : Fin (grTreeSize 3 L) → ℝ),
      (∃ v ∈ grLeafList 3 L, z0 v = 0) →
      ol1Iter g gL tau (grTree 3 8 L) (fun _ _ => 0) z0 (2 * L + 1) (grRootCoord 3 L) = 0 := by
    intro L; induction L with
    | zero =>
      rintro z0 ⟨v, hv_mem, hv0⟩
      dsimp only [ol1Iter]
      apply ol1Step_exactDarkRest_of_gatedTerms g gL tau htau0 _ (fun _ => 0) z0 _ rfl
      intro e he _
      dsimp [grTree, grRootCoord] at he
      simp only [List.mem_singleton] at he
      subst he
      exact ⟨v, hv_mem, hv0⟩
    | succ L ih =>
      rintro z0 ⟨v, hv_mem, hv0⟩
      dsimp [grLeafList] at hv_mem
      rcases List.mem_flatMap.1 hv_mem with ⟨c0, _, hj_mem⟩
      rcases List.mem_map.1 hj_mem with ⟨v_sub, hv_sub_mem, rfl⟩
      have hsub_zero : ol1Iter g gL tau (grTree 3 8 (L + 1)) (fun _ _ => 0) z0 (2 * L + 1)
          (grChildEmbed 3 L c0 (grRootCoord 3 L)) = 0 := by
        rw [grTree_iter_child]
        exact ih (z0 ∘ grChildEmbed 3 L c0) ⟨v_sub, hv_sub_mem, hv0⟩
      have hrest_zero : ol1Iter g gL tau (grTree 3 8 (L + 1)) (fun _ _ => 0) z0 (2 * L + 2)
          (grRestorerEmbed 3 L c0) = 0 := by
        change ol1Step g gL tau (grTree 3 8 (L + 1)) (fun _ => 0)
          (ol1Iter g gL tau (grTree 3 8 (L + 1)) (fun _ _ => 0) z0 (2 * L + 1))
          (grRestorerEmbed 3 L c0) = 0
        apply ol1Step_exactDarkRest_of_gatedTerms g gL tau htau0 _ (fun _ => 0) _ _ rfl
        intro e he _
        rw [grTree_incoming_restorer, List.mem_singleton] at he
        subst he
        exact ⟨grChildEmbed 3 L c0 (grRootCoord 3 L), List.mem_cons_self, hsub_zero⟩
      have h_idx : 2 * (L + 1) + 1 = (2 * L + 2) + 1 := by omega
      rw [h_idx]
      dsimp only [ol1Iter]
      apply ol1Step_exactDarkRest_of_gatedTerms g gL tau htau0 _ (fun _ => 0) _ _ rfl
      intro e he _
      rw [grTree_incoming_root, List.mem_singleton] at he
      subst he
      refine ⟨grRestorerEmbed 3 L c0, ?_, hrest_zero⟩
      exact List.mem_map.2 ⟨c0, List.mem_finRange c0, rfl⟩
  have h_drop_all_time : ∀ (L : ℕ) (z0 : Fin (grTreeSize 3 L) → ℝ),
      (∃ v ∈ grLeafList 3 L, z0 v = 0) →
      (∀ i, i ∉ grLeafList 3 L → z0 i = 0) →
      ∀ t : ℕ, ol1Iter g gL tau (grTree 3 8 L) (fun _ _ => 0) z0 t (grRootCoord 3 L) = 0 := by
    intro L; induction L with
    | zero =>
      rintro z0 ⟨v, hv_mem, hv0⟩ hz_int t
      induction t with
      | zero => exact hz_int (grRootCoord 3 0) (grRoot_notMem_leaves 3 0)
      | succ t _ =>
        rcases t with _ | t'
        · exact h_drop_arrival 0 z0 ⟨v, hv_mem, hv0⟩
        · -- For `t' + 2`, at time `t' + 1 ≥ 1` every leaf has stepped to `0` (`incoming = []`)!
          dsimp only [ol1Iter]
          apply ol1Step_exactDarkRest_of_gatedTerms g gL tau htau0 _ (fun _ => 0) _ _ rfl
          intro e he _
          dsimp [grTree, grRootCoord] at he
          simp only [List.mem_singleton] at he
          subst he
          have hleaf0 : ol1Step g gL tau (grTree 3 8 0) (fun _ => 0)
              (ol1Iter g gL tau (grTree 3 8 0) (fun _ _ => 0) z0 t') (grBaseLeaf 3 0) = 0 := by
            apply ol1Step_exactDarkRest_of_gatedTerms g gL tau htau0 _ (fun _ => 0) _ _ rfl
            intro e' he' _
            dsimp [grTree, grBaseLeaf] at he'
            simp at he'
          exact ⟨grBaseLeaf 3 0, List.mem_map.2 ⟨0, List.mem_finRange 0, rfl⟩, hleaf0⟩
    | succ L ih =>
      rintro z0 ⟨v, hv_mem, hv0⟩ hz_int t
      dsimp [grLeafList] at hv_mem
      rcases List.mem_flatMap.1 hv_mem with ⟨c0, _, hj_mem⟩
      rcases List.mem_map.1 hj_mem with ⟨v_sub, hv_sub_mem, rfl⟩
      have hchild_int : ∀ j : Fin (grTreeSize 3 L),
          j ∉ grLeafList 3 L → (z0 ∘ grChildEmbed 3 L c0) j = 0 := by
        intro j hj_not
        refine hz_int (grChildEmbed 3 L c0 j) fun hmem => hj_not ?_
        dsimp [grLeafList] at hmem
        rcases List.mem_flatMap.1 hmem with ⟨c', _, hj'⟩
        rcases List.mem_map.1 hj' with ⟨j', hj'_mem, heq⟩
        obtain ⟨_, rfl⟩ := grChildEmbed_inj heq
        exact hj'_mem
      have hsub_all : ∀ s : ℕ, ol1Iter g gL tau (grTree 3 8 (L + 1)) (fun _ _ => 0) z0 s
          (grChildEmbed 3 L c0 (grRootCoord 3 L)) = 0 := by
        intro s
        rw [grTree_iter_child]
        exact ih (z0 ∘ grChildEmbed 3 L c0) ⟨v_sub, hv_sub_mem, hv0⟩ hchild_int s
      have hrest_not_leaf : grRestorerEmbed 3 L c0 ∉ grLeafList 3 (L + 1) := by
        intro hmem
        dsimp [grLeafList] at hmem
        rcases List.mem_flatMap.1 hmem with ⟨c', _, hj'⟩
        rcases List.mem_map.1 hj' with ⟨j', _, heq⟩
        have hv := congrArg Fin.val heq
        dsimp [grChildEmbed, grRestorerEmbed] at hv
        have hlt : c'.1 * grTreeSize 3 L + j'.1 < 3 * grTreeSize 3 L := by
          calc c'.1 * grTreeSize 3 L + j'.1 < c'.1 * grTreeSize 3 L + grTreeSize 3 L :=
              Nat.add_lt_add_left j'.2 _
            _ = (c'.1 + 1) * grTreeSize 3 L := by ring
            _ ≤ 3 * grTreeSize 3 L := Nat.mul_le_mul_right _ c'.2
        omega
      have hrest_all : ∀ s : ℕ, ol1Iter g gL tau (grTree 3 8 (L + 1)) (fun _ _ => 0) z0 s
          (grRestorerEmbed 3 L c0) = 0 := by
        intro s; rcases s with _ | s'
        · exact hz_int _ hrest_not_leaf
        · dsimp only [ol1Iter]
          apply ol1Step_exactDarkRest_of_gatedTerms g gL tau htau0 _ (fun _ => 0) _ _ rfl
          intro e he _
          rw [grTree_incoming_restorer, List.mem_singleton] at he
          subst he
          exact ⟨grChildEmbed 3 L c0 (grRootCoord 3 L), List.mem_cons_self, hsub_all s'⟩
      rcases t with _ | t'
      · exact hz_int (grRootCoord 3 (L + 1)) (grRoot_notMem_leaves 3 (L + 1))
      · dsimp only [ol1Iter]
        apply ol1Step_exactDarkRest_of_gatedTerms g gL tau htau0 _ (fun _ => 0) _ _ rfl
        intro e he _
        rw [grTree_incoming_root, List.mem_singleton] at he
        subst he
        refine ⟨grRestorerEmbed 3 L c0, ?_, hrest_all t'⟩
        exact List.mem_map.2 ⟨c0, List.mem_finRange c0, rfl⟩
  -- Helper lemmas for single cubic merge (`≥ 2/3 → > 3/5`) and unary restorer (`> 3/5 → ≥ 2/3`)
  have hcubic_node : ∀ {M : ℕ} (G : OneLawHypergraph M) (z : Fin M → ℝ)
      (dst a0 a1 a2 : Fin M),
      G.incoming dst = [⟨.pos, 8, [a0, a1, a2]⟩] →
      (2 : ℝ) / 3 ≤ z a0 → (2 : ℝ) / 3 ≤ z a1 → (2 : ℝ) / 3 ≤ z a2 →
      (3 : ℝ) / 5 < ol1Step g gL tau G (fun _ => 0) z dst := by
    intro M G z dst a0 a1 a2 hin h0 h1 h2
    set P := z a0 * (z a1 * (z a2 * 1))
    have h12 : (4 : ℝ) / 9 ≤ z a1 * (z a2 * 1) := by
      rw [mul_one]
      have := mul_le_mul h1 h2 (by linarith) (by linarith)
      linarith
    have hP_ge : (8 : ℝ) / 27 ≤ P := by
      dsimp [P]
      have := mul_le_mul h0 h12 (by norm_num) (by linarith)
      linarith
    have hP_nn : 0 ≤ P := by linarith
    have hT : ol1Target g gL G (fun _ => 0) z dst = (g * (8 * P)) / (gL + g * (8 * P)) := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      rw [hin]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, OneLawTerm.evalProd,
        List.prod_cons, List.prod_nil, TermSign.toReal, one_mul, add_zero, zero_add, abs_zero]
      change (g * (8 * P)) / (gL + g * (8 * |P|)) = (g * (8 * P)) / (gL + g * (8 * P))
      rw [abs_of_nonneg hP_nn]
    have hden : 0 < gL + g * (8 * P) := by rw [hg, hgL]; linarith
    have hT_ge : (44 : ℝ) / 71 ≤ ol1Target g gL G (fun _ => 0) z dst := by
      rw [hT, le_div_iff₀ hden, hg, hgL]
      linarith
    unfold ol1Step
    rw [shrinkTau]
    rw [if_pos (by linarith)]
    linarith
  have hunary_node : ∀ {M : ℕ} (G : OneLawHypergraph M) (z : Fin M → ℝ)
      (dst src : Fin M),
      G.incoming dst = [⟨.pos, 8, [src]⟩] →
      (3 : ℝ) / 5 < z src →
      (2 : ℝ) / 3 ≤ ol1Step g gL tau G (fun _ => 0) z dst := by
    intro M G z dst src hin hsrc
    set P := z src * 1
    have hP_gt : (3 : ℝ) / 5 < P := by dsimp [P]; linarith
    have hP_nn : 0 ≤ P := by linarith
    have hT : ol1Target g gL G (fun _ => 0) z dst = (g * (8 * P)) / (gL + g * (8 * P)) := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      rw [hin]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, OneLawTerm.evalProd,
        List.prod_cons, List.prod_nil, TermSign.toReal, one_mul, add_zero, zero_add, abs_zero]
      change (g * (8 * P)) / (gL + g * (8 * |P|)) = (g * (8 * P)) / (gL + g * (8 * P))
      rw [abs_of_nonneg hP_nn]
    have hden : 0 < gL + g * (8 * P) := by rw [hg, hgL]; linarith
    have hT_gt : (33 : ℝ) / 43 < ol1Target g gL G (fun _ => 0) z dst := by
      rw [hT, lt_div_iff₀ hden, hg, hgL]
      linarith
    unfold ol1Step
    rw [shrinkTau]
    rw [if_pos (by linarith)]
    linarith
  have hfr3 : (List.finRange 3) = [0, 1, 2] := by decide
  have h_margin : ∀ (L : ℕ) (z0 : Fin (grTreeSize 3 L) → ℝ),
      (∀ v ∈ grLeafList 3 L, (2 : ℝ) / 3 ≤ z0 v) →
      (3 : ℝ) / 5 < ol1Iter g gL tau (grTree 3 8 L) (fun _ _ => 0) z0 (2 * L + 1) (grRootCoord 3 L) := by
    intro L; induction L with
    | zero =>
      intro z0 hleaves
      dsimp only [ol1Iter]
      have hin : (grTree 3 8 0).incoming (grRootCoord 3 0) =
          [⟨.pos, 8, [grBaseLeaf 3 0, grBaseLeaf 3 1, grBaseLeaf 3 2]⟩] := by
        dsimp [grTree, grRootCoord]
        rw [hfr3]
        rfl
      refine hcubic_node (grTree 3 8 0) z0 (grRootCoord 3 0)
        (grBaseLeaf 3 0) (grBaseLeaf 3 1) (grBaseLeaf 3 2) hin ?_ ?_ ?_
      · exact hleaves _ (by dsimp [grLeafList]; rw [hfr3]; simp)
      · exact hleaves _ (by dsimp [grLeafList]; rw [hfr3]; simp)
      · exact hleaves _ (by dsimp [grLeafList]; rw [hfr3]; simp)
    | succ L ih =>
      intro z0 hleaves
      have hsub_gt : ∀ c : Fin 3,
          (3 : ℝ) / 5 < ol1Iter g gL tau (grTree 3 8 (L + 1)) (fun _ _ => 0) z0 (2 * L + 1)
            (grChildEmbed 3 L c (grRootCoord 3 L)) := by
        intro c
        rw [grTree_iter_child]
        refine ih (z0 ∘ grChildEmbed 3 L c) fun v hv => ?_
        refine hleaves (grChildEmbed 3 L c v) ?_
        dsimp [grLeafList]
        exact List.mem_flatMap.2 ⟨c, List.mem_finRange c, List.mem_map.2 ⟨v, hv, rfl⟩⟩
      have hrest_ge : ∀ c : Fin 3,
          (2 : ℝ) / 3 ≤ ol1Iter g gL tau (grTree 3 8 (L + 1)) (fun _ _ => 0) z0 (2 * L + 2)
            (grRestorerEmbed 3 L c) := by
        intro c
        change (2 : ℝ) / 3 ≤ ol1Step g gL tau (grTree 3 8 (L + 1)) (fun _ => 0)
          (ol1Iter g gL tau (grTree 3 8 (L + 1)) (fun _ _ => 0) z0 (2 * L + 1))
          (grRestorerEmbed 3 L c)
        exact hunary_node _ _ _ _ (grTree_incoming_restorer 3 8 L c) (hsub_gt c)
      have h_idx : 2 * (L + 1) + 1 = (2 * L + 2) + 1 := by omega
      rw [h_idx]
      dsimp only [ol1Iter]
      have hin_root : (grTree 3 8 (L + 1)).incoming (grRootCoord 3 (L + 1)) =
          [⟨.pos, 8, [grRestorerEmbed 3 L 0, grRestorerEmbed 3 L 1,
            grRestorerEmbed 3 L 2]⟩] := by
        rw [grTree_incoming_root, hfr3]
        rfl
      exact hcubic_node _ _ _ _ _ _ hin_root (hrest_ge 0) (hrest_ge 1) (hrest_ge 2)
  refine ⟨hpart1, fun L => ⟨⟨grLeafList_length 3 L, grLeafList_nodup 3 L,
    grTree_wellFormed 3 8 (by decide) (by decide) (by decide) L⟩,
    h_pre_silence L,
    fun z0 hdrop => ⟨h_drop_arrival L z0 hdrop, h_drop_all_time L z0 hdrop⟩,
    h_margin L⟩⟩

end Arche.Phase.CTS10_12_CubicQuotientLatency
