import Mathlib
import Arche.Phase.CTS01_05_PhaseAndQuorum
import Arche.Phase.MinskyISA

/-!
# Canonical Positive-Shrinkage Part 2 — Fractional-Rate Geometric Tails, Single-Graph Constructive BFT, Transverse Fiber Synchronization & Physical Arity-2 Minsky Hypergraph Compilation (`CTS_06`–`CTS_09`)

Machine-checked (`0 sorry`, `[Classical.choice, Quot.sound, propext]` only, `100%` `clean_law: true`
`NO DATA` / `law` extent) formal closure of four foundational follow-up questions to
`CanonicalPhaseEmergenceAndSemiconjugacyLaws` (`CTS_01`–`CTS_05`):

1. **`CTS_06` (§1 — Fractional-Rate `0 < r < 1` Positive Floor vs. Finite-Time Entry into Exact `(1 - r)^d` Geometric Decay):**
   - Separates the rate-invariant saddle-node threshold `c*(m_s, τ)` (`CTS_01a`) from rate-dependent
     extinction kinematics: whereas `r = 1` hits exact `0` in finite steps (`CTS_01b`), every
     fractional rate `0 < r < 1` satisfies `(1 - r)^t z_0 ≤ z_t` (`0 < z_t` for all `t : ℕ` when
     `z_0 > 0`, making finite-time exact-zero extinction impossible in exact real arithmetic), while
     entering the deadzone ball in finite steps `T_dead` and thereafter obeying exact closed-form
     geometric decay `z_{T_dead + d} = (1 - r)^d z_{T_dead} → 0`.
2. **`CTS_07` (§2 — Single-Graph Constructive `(2f + 1)`-Quorum BFT Convergence, Forgery Wall & `N = 3f + 1` Abstention Dichotomy):**
   - Constructs ONE explicit computable positive-cone hypergraph `bftQuorumHypergraph N (2f + 1) m_q`
     and proves simultaneously on that single graph:
     *(a)* fair asynchronous convergence from conflicting honest states (`Seed` active, `Honest \ Seed`
     silent/mixed) into unanimous `[zhi, 1)` agreement whenever `2f + 1 ≤ Seed.card` and a single
     `(2f + 1)`-edge clears `zhi + τ` (permitting `k ≥ 1` silent honest nodes whenever
     `2f + 1 + k ≤ Honest.card`, i.e. `N ≥ 3f + 1 + k`);
     *(b)* the `≤ f`-honest + `≤ f`-traitor split forgery wall (`= 0` on the same graph); and
     *(c)* the sharp `N = 3f + 1` traitor-abstention converse (`Honest.card ≤ 2f + 1` with `≥ 1`
     silent honest node and abstaining non-honest nodes collapses to `0` in 1 step on the same graph).
3. **`CTS_08` (§3 — Transverse Off-Diagonal Fiber Synchronization vs. Decoupled Intra-Fiber Split):**
   - `cts08a`: When nodes within each fiber of an equitable quotient `π_A : Fin N_A → Fin K` share
     incoming wiring, **arbitrary unsynchronized off-diagonal micro-states `z_{A0}`** contract
     intra-fiber discrepancies identically as `z_t(i) - z_t(i') = (1 - r_0(π_A i))^t (z_0(i) - z_0(i'))`
     and at `r = 1` project onto an exact `G_0` macro trajectory from `t = 1` onward.
   - `cts08b`: Conversely, `decoupledTwinLatches m_s → singleMacroLatch m_s` satisfies
     `IsEquitableOneLawQuotient`, yet keeps off-diagonal `(z_hi, 0)` permanently split (`≥ z*(τ)` vs.
     `0` for all `t : ℕ`) and breaks fiber-average commutation between `(2a, 0)` and `(a, a)`.
4. **`CTS_09` (§4 — End-to-End Physical Positive-Cone Arity-2 Hypergraph Compiler for Arbitrary 2-Counter Minsky Programs):**
   - Compiles any program `prog : Fin P → r59_MinskyInstr P` and counter capacity `D` into an
     explicit pure positive-cone (`s_e = +1`), dyadic (`arity = 2 ≤ 3`) `OneLawHypergraph (P + (D + 1) + (D + 1))`
     executing 1 instruction per hypergraph tick (`T(t) = t`):
     `minskyDecode P D (ol1Iter g gL tau (compileMinskyHypergraph P D m_w prog) 0 (minskyEncode D z_fp cfg0) t) = some (r59_minskyIter prog cfg0 t)`
     for all `t ≤ T` whenever counters remain `≤ D`.
-/

set_option autoImplicit false

namespace Arche.Phase.CTS06_09_DeadzoneAndMinsky

open Real Finset
open scoped BigOperators
open Arche.Core
open Arche.Calculus.CausalEmergenceAndReadout
open Arche.Core.Async
open Arche.Phase.MinskyISA
open Arche.Phase.CTS01_05_PhaseAndQuorum

/-! ## §1. `CTS_06` — Fractional-Rate (`0 < r < 1`) Positive Floor & Finite-Time Entry into Exact `(1 - r)^d` Geometric Decay -/

/-- **`CTS_06` (Fractional-Rate Positive Lower Bound vs. Finite-Time Entry into Closed-Form `(1 - r)^d` Geometric Tail):**
For ALL `m_s > 0`, `c > c*(m_s, τ)`, `τ ∈ (0, 1)`, fractional rates `r ∈ (0, 1)`, and `z_0 ∈ (0, 1]`:
1. **Strict Finite-Time Positivity (`0 < r < 1`):** `(1 - r)^t * z_0 ≤ z_t` and `0 < z_t` for EVERY
   `t : ℕ` (exact finite-time extinction to `0` is impossible at fractional relaxation rates);
2. **Finite-Time Deadzone Entry & Closed-Form Geometric Tail:** There exists a finite step `T_dead : ℕ`
   such that for ALL `d : ℕ`, `z_{T_dead + d} = (1 - r)^d * z_{T_dead}`;
3. **Asymptotic Extinction:** `z_t → 0` as `t → ∞`. -/
theorem cts06_fractional_rate_positive_floor_and_finite_time_geometric_tail
    (m_s c tau r z0 : ℝ) (hms : 0 < m_s) (hc : 0 < c)
    (htau0 : 0 < tau) (htau1 : tau < 1) (hr0 : 0 < r) (hr1 : r < 1)
    (hc_gt : cStar m_s tau < c) (hz0_pos : 0 < z0) (hz0_ub : z0 ≤ 1) :
    (∀ t : ℕ,
      (1 - r) ^ t * z0 ≤ ((latchLeakyStep m_s c tau r)^[t]) z0 ∧
      0 < ((latchLeakyStep m_s c tau r)^[t]) z0) ∧
    (∃ T_dead : ℕ, ∀ d : ℕ,
      ((latchLeakyStep m_s c tau r)^[T_dead + d]) z0 =
        (1 - r) ^ d * ((latchLeakyStep m_s c tau r)^[T_dead]) z0) ∧
    Filter.Tendsto (fun t : ℕ => ((latchLeakyStep m_s c tau r)^[t]) z0)
      Filter.atTop (nhds 0) := by
  set seq : ℕ → ℝ := fun t => ((latchLeakyStep m_s c tau r)^[t]) z0
  have hseq_succ : ∀ t, seq (t + 1) = latchLeakyStep m_s c tau r (seq t) :=
    fun t => Function.iterate_succ_apply' _ t z0
  have h1mr_pos : 0 < 1 - r := by linarith
  have hsh_nn : ∀ z : ℝ, 0 ≤ shrinkTau tau ((m_s * z ^ 2) / (c + m_s * z ^ 2)) := by
    intro z
    have hd : 0 < c + m_s * z ^ 2 := by positivity
    have hy : 0 ≤ (m_s * z ^ 2) / (c + m_s * z ^ 2) := div_nonneg (by positivity) hd.le
    unfold shrinkTau
    split_ifs <;> linarith
  have hfloor : ∀ t : ℕ, (1 - r) ^ t * z0 ≤ seq t ∧ 0 < seq t := by
    intro t; induction t with
    | zero =>
      dsimp [seq]
      exact ⟨by simp, hz0_pos⟩
    | succ t ih =>
      have hge : (1 - r) * seq t ≤ seq (t + 1) := by
        rw [hseq_succ t]; unfold latchLeakyStep
        have := mul_nonneg hr0.le (hsh_nn (seq t))
        linarith
      have hpow_le : (1 - r) ^ (t + 1) * z0 ≤ seq (t + 1) := by
        calc (1 - r) ^ (t + 1) * z0 = (1 - r) * ((1 - r) ^ t * z0) := by rw [pow_succ']; ring
          _ ≤ (1 - r) * seq t := mul_le_mul_of_nonneg_left ih.1 h1mr_pos.le
          _ ≤ seq (t + 1) := hge
      exact ⟨hpow_le, lt_of_lt_of_le (mul_pos (pow_pos h1mr_pos _) hz0_pos) hpow_le⟩
  have hseq_ub : ∀ t : ℕ, seq t ≤ 1 := by
    intro t; induction t with
    | zero => exact hz0_ub
    | succ t ih =>
      rw [hseq_succ t]; unfold latchLeakyStep
      have hd : 0 < c + m_s * (seq t) ^ 2 := by positivity
      have hy_lt1 : (m_s * (seq t) ^ 2) / (c + m_s * (seq t) ^ 2) < 1 :=
        (div_lt_one hd).2 (by linarith)
      have hsh_lt1 : shrinkTau tau ((m_s * (seq t) ^ 2) / (c + m_s * (seq t) ^ 2)) < 1 := by
        unfold shrinkTau; split_ifs <;> linarith
      nlinarith
  set z_tiny : ℝ := min (tau / 2) (Real.sqrt (tau * c / m_s))
  have hzt_pos : 0 < z_tiny := lt_min (by linarith) (Real.sqrt_pos.2 (by positivity))
  have htiny_step : ∀ z : ℝ, 0 ≤ z → z ≤ z_tiny →
      latchLeakyStep m_s c tau r z = (1 - r) * z := by
    intro z hz_nn hzt
    have hle_sq : z ≤ Real.sqrt (tau * c / m_s) := hzt.trans (min_le_right _ _)
    have hz_sq : z ^ 2 ≤ tau * c / m_s := by
      calc z ^ 2 ≤ (Real.sqrt (tau * c / m_s)) ^ 2 := pow_le_pow_left₀ hz_nn hle_sq 2
        _ = tau * c / m_s := Real.sq_sqrt (by positivity)
    have hm_sq : m_s * z ^ 2 ≤ tau * c := by
      have := mul_le_mul_of_nonneg_left hz_sq hms.le
      rwa [mul_div_cancel₀ _ hms.ne'] at this
    have hden : 0 < c + m_s * z ^ 2 := by positivity
    have hy_le : (m_s * z ^ 2) / (c + m_s * z ^ 2) ≤ tau := by
      rw [div_le_iff₀ hden]
      have : 0 ≤ tau * (m_s * z ^ 2) := by positivity
      linarith
    have hy_nn : 0 ≤ (m_s * z ^ 2) / (c + m_s * z ^ 2) := div_nonneg (by positivity) hden.le
    unfold latchLeakyStep shrinkTau
    rw [if_neg (not_lt.2 hy_le), if_neg (by linarith)]
    ring
  have hex_dead : ∃ T_dead : ℕ, seq T_dead ≤ z_tiny := by
    by_cases hhi : z_tiny ≤ 1
    · set gap : ℝ → ℝ := fun z => z - latchLeakyStep m_s c tau r z
      have hcont_sh : Continuous (shrinkTau tau) := by
        have h_eq : shrinkTau tau = fun y => max 0 (y - tau) - max 0 (-y - tau) := by
          ext y; unfold shrinkTau
          split_ifs with h1 h2
          · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
          · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
          · rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
        rw [h_eq]
        exact (continuous_const.max (continuous_id.sub continuous_const)).sub
          (continuous_const.max (continuous_id.neg.sub continuous_const))
      have hcont_rat : ContinuousOn (fun z : ℝ => (m_s * z ^ 2) / (c + m_s * z ^ 2))
          (Set.Icc z_tiny 1) := by
        refine ContinuousOn.div ?_ ?_ (fun z _ => by positivity)
        · exact (continuous_const.mul (continuous_pow 2)).continuousOn
        · exact (continuous_const.add (continuous_const.mul (continuous_pow 2))).continuousOn
      have hcont_step : ContinuousOn (latchLeakyStep m_s c tau r) (Set.Icc z_tiny 1) := by
        unfold latchLeakyStep
        exact (continuousOn_const.mul continuousOn_id).add
          (continuousOn_const.mul (hcont_sh.comp_continuousOn hcont_rat))
      have hcont_gap : ContinuousOn gap (Set.Icc z_tiny 1) := continuousOn_id.sub hcont_step
      obtain ⟨z_min, hz_mem, hz_min⟩ :=
        isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 hhi) hcont_gap
      set delta := gap z_min
      have hdelta_pos : 0 < delta := by
        dsimp [delta, gap]
        have hlt := (cts01a_positive_tau_multirate_saddle_node_phase_diagram
          m_s c tau r hms hc htau0.le htau1 hr0 hr1.le).2.2.2 hc_gt z_min
          (lt_of_lt_of_le hzt_pos hz_mem.1)
        linarith
      obtain ⟨K, hK⟩ := exists_nat_gt (1 / delta)
      by_contra h_all_big
      push Not at h_all_big
      have hdrop : ∀ t ≤ K, seq t ≤ z0 - (t : ℝ) * delta := by
        intro t; induction t with
        | zero => intro _; simp [seq]
        | succ t ih =>
          intro htK
          have ht_le : t ≤ K := Nat.le_of_succ_le htK
          have hmem : seq t ∈ Set.Icc z_tiny 1 := ⟨(h_all_big t).le, hseq_ub t⟩
          have hgap_ge : delta ≤ gap (seq t) := isMinOn_iff.1 hz_min (seq t) hmem
          have hnext := hseq_succ t
          dsimp [gap] at hgap_ge
          have hih := ih ht_le
          push_cast
          linarith
      have hK_le := hdrop K le_rfl
      have hKd_gt : 1 < (K : ℝ) * delta := (div_lt_iff₀ hdelta_pos).1 hK
      have hK_pos := (hfloor K).2
      linarith
    · push Not at hhi
      exact ⟨0, hz0_ub.trans hhi.le⟩
  obtain ⟨T_dead, hT_tiny⟩ := hex_dead
  have htail : ∀ d : ℕ, seq (T_dead + d) = (1 - r) ^ d * seq T_dead ∧
      seq (T_dead + d) ≤ z_tiny := by
    intro d; induction d with
    | zero =>
      rw [Nat.add_zero, pow_zero, one_mul]
      exact ⟨rfl, hT_tiny⟩
    | succ d ih =>
      rw [← Nat.add_assoc, hseq_succ (T_dead + d)]
      have hnn : 0 ≤ seq (T_dead + d) := (hfloor (T_dead + d)).2.le
      rw [htiny_step (seq (T_dead + d)) hnn ih.2]
      have hval : (1 - r) * seq (T_dead + d) = (1 - r) ^ (d + 1) * seq T_dead := by
        rw [ih.1, pow_succ']; ring
      have hle : (1 - r) * seq (T_dead + d) ≤ z_tiny := by
        calc (1 - r) * seq (T_dead + d) ≤ 1 * seq (T_dead + d) :=
            mul_le_mul_of_nonneg_right (by linarith) hnn
          _ = seq (T_dead + d) := one_mul _
          _ ≤ z_tiny := ih.2
      exact ⟨hval, hle⟩
  have htend_shift : Filter.Tendsto (fun d : ℕ => seq (d + T_dead)) Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun d : ℕ => (1 - r) ^ d) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one h1mr_pos.le (by linarith)
    have hmul : Filter.Tendsto (fun d : ℕ => (1 - r) ^ d * seq T_dead) Filter.atTop (nhds 0) := by
      simpa only [zero_mul] using hpow.mul_const (seq T_dead)
    refine hmul.congr fun d => ?_
    have hd := (htail d).1
    rw [Nat.add_comm] at hd
    exact hd.symm
  have htend : Filter.Tendsto seq Filter.atTop (nhds 0) :=
    (Filter.tendsto_add_atTop_iff_nat T_dead).1 htend_shift
  exact ⟨hfloor, ⟨T_dead, fun d => (htail d).1⟩, htend⟩

/-! ## §2. `CTS_07` — Single-Graph Constructive `(2f + 1)`-Quorum BFT Convergence, Forgery Wall & `N = 3f + 1` Abstention Dichotomy -/

/-- All order-preserving sublists of exact length `q` drawn from `l`. -/
def sublistsOfLen {α : Type*} : ℕ → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | q + 1, x :: xs => (sublistsOfLen q xs).map (x :: ·) ++ sublistsOfLen (q + 1) xs

private lemma sublistsOfLen_spec {α : Type*} :
    ∀ {q : ℕ} {l : List α}, l.Nodup → ∀ {fs : List α},
      fs ∈ sublistsOfLen q l → fs.length = q ∧ fs.Nodup ∧ (∀ y ∈ fs, y ∈ l)
  | 0, _, _, fs, hmem => by
    simp only [sublistsOfLen, List.mem_singleton] at hmem
    subst hmem
    exact ⟨rfl, List.nodup_nil, fun _ h => absurd h (List.not_mem_nil)⟩
  | _ + 1, [], _, _, hmem => by simp [sublistsOfLen] at hmem
  | q + 1, x :: xs, hl, fs, hmem => by
    obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.1 hl
    simp only [sublistsOfLen, List.mem_append, List.mem_map] at hmem
    rcases hmem with ⟨fs', hfs'_mem, rfl⟩ | hmem_tail
    · obtain ⟨hlen, hnd, hsub⟩ := sublistsOfLen_spec hxs_nd hfs'_mem
      have hx_not_fs' : x ∉ fs' := fun h => hx_not (hsub x h)
      refine ⟨by simp [hlen], List.nodup_cons.2 ⟨hx_not_fs', hnd⟩, ?_⟩
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (hsub y hy')
    · obtain ⟨hlen, hnd, hsub⟩ := sublistsOfLen_spec hxs_nd hmem_tail
      exact ⟨hlen, hnd, fun y hy => List.mem_cons_of_mem x (hsub y hy)⟩

private lemma exists_sublistsOfLen_subset {α : Type*} [DecidableEq α] :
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
    obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.1 hl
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
      obtain ⟨fs', hfs'_mem, hfs'_S'⟩ := exists_sublistsOfLen_subset q xs S' hxs_nd hS'_sub hS'_card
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
      obtain ⟨fs, hfs_mem, hfs_S⟩ := exists_sublistsOfLen_subset (q + 1) xs S hxs_nd hS_xs hcard
      refine ⟨fs, ?_, hfs_S⟩
      simp only [sublistsOfLen, List.mem_append]
      exact Or.inr hfs_mem

/-- Explicit computable positive-cone `q`-quorum BFT hypergraph on `Fin N` (`(N choose q)` edges per node). -/
def bftQuorumHypergraph (N q m_q : ℕ) : OneLawHypergraph N :=
  ⟨fun _ => (sublistsOfLen q (List.finRange N)).map fun fs => ⟨.pos, m_q, fs⟩⟩

private lemma evalProd_const_on_factors {N : ℕ} (fs : List (Fin N)) (z : Fin N → ℝ) (c : ℝ)
    (hconst : ∀ j ∈ fs, z j = c) :
    (⟨.pos, 1, fs⟩ : OneLawTerm N).evalProd z = c ^ fs.length := by
  unfold OneLawTerm.evalProd
  induction fs with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    rw [hconst j List.mem_cons_self]
    have hrest : (js.map z).prod = c ^ js.length :=
      ih fun k hk => hconst k (List.mem_cons_of_mem j hk)
    rw [hrest]

private lemma list_sum_ge_mem_of_nonneg {α : Type*} [DecidableEq α] (l : List α) (f : α → ℝ)
    (hf : ∀ x ∈ l, 0 ≤ f x) {w : α} (hw : w ∈ l) :
    f w ≤ (l.map f).sum := by
  induction l with
  | nil => cases hw
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx_nn : 0 ≤ f x := hf x List.mem_cons_self
    have hxs_nn : 0 ≤ (xs.map f).sum := List.sum_nonneg fun v hv => by
      rcases List.mem_map.1 hv with ⟨y, hy, rfl⟩
      exact hf y (List.mem_cons_of_mem x hy)
    rcases List.mem_cons.1 hw with rfl | hmem
    · linarith
    · have := ih (fun y hy => hf y (List.mem_cons_of_mem x hy)) hmem
      linarith

/-- **`CTS_07` (Single-Graph Constructive `(2f + 1)`-Quorum BFT Convergence, Forgery Wall & `N = 3f + 1` Abstention Dichotomy):**
On ONE explicit computable hypergraph `G = bftQuorumHypergraph N (2f + 1) m_q`:
1. **Fair Asynchronous Convergence From Conflicting Honest Initial States (`|Seed| ≥ 2f + 1`):**
   Whenever `2f + 1 ≤ Seed.card` and a single `(2f + 1)`-quorum edge clears `zhi + τ`, EVERY honest
   node `h ∈ Honest` (including arbitrarily many conflicting silent honest nodes starting at `0`
   when `N ≥ 3f + 2`) converges into unanimous `[zhi, 1)` agreement for all `t ≥ T` across fair
   asynchronous schedules and arbitrary equivocating traitor surges `u ≥ 0`;
2. **Simultaneous `≤ f` + `≤ f` Split-Honest Forgery Wall (on the SAME graph `G`):**
   Whenever `ActiveHon.card ≤ f` and `Byz.card ≤ f`, even maximal traitor collusion cannot forge
   positive output (`ol1Step ... G 0 z_split i = 0`);
3. **Sharp `N = 3f + 1` Traitor-Abstention Converse (on the SAME graph `G`):**
   Whenever `Honest.card ≤ 2f + 1` (`N = 3f + 1` with `f` traitors), if at least one honest node
   starts silent (`z_abst h0 = 0`) and all non-honest nodes abstain (`= 0`), every node steps to
   exact `0` (`|Seed| ≥ 2f + 1`, hence `N ≥ 3f + 2` for `≥ 1` silent honest node, is necessary on
   any single-stage `(2f + 1)`-quorum graph). -/
theorem cts07_single_graph_bft_quorum_convergence_forgery_wall_and_3f1_abstention_dichotomy
    {N : ℕ} (f m_q T : ℕ)
    (Seed Honest ActiveHon Byz : Finset (Fin N))
    (t_sched : Fin N → ℕ)
    (g gL tau zhi : ℝ)
    (S : ℕ → Fin N → Bool) (r u : ℕ → Fin N → ℝ) (z0 z_split z_abst : Fin N → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hzhi : 0 < zhi)
    (hSeed_card : 2 * f + 1 ≤ Seed.card)
    (hhold : zhi + tau ≤
      (g * ((m_q : ℝ) * zhi ^ (2 * f + 1))) / (gL + g * ((m_q : ℝ) * zhi ^ (2 * f + 1))))
    (hr0 : ∀ t i, 0 < r t i) (hr1 : ∀ t i, r t i ≤ 1)
    (hu : ∀ t i, 0 ≤ u t i)
    (hz0_nn : ∀ i, 0 ≤ z0 i) (hz0_lt1 : ∀ i, z0 i < 1)
    (hz0_seed : ∀ s ∈ Seed, zhi ≤ z0 s)
    (hfair : ∀ h ∈ Honest, t_sched h < T ∧ S (t_sched h) h = true ∧ r (t_sched h) h = 1)
    (hAct_card : ActiveHon.card ≤ f) (hByz_card : Byz.card ≤ f)
    (hsplit_zero : ∀ j : Fin N, j ∉ ActiveHon ∪ Byz → z_split j = 0)
    (hHon_3f1 : Honest.card ≤ 2 * f + 1)
    (h_one_silent : ∃ h0 ∈ Honest, z_abst h0 = 0)
    (habst_byz : ∀ j : Fin N, j ∉ Honest → z_abst j = 0) :
    let G := bftQuorumHypergraph N (2 * f + 1) m_q
    (∀ t : ℕ, T ≤ t → ∀ h ∈ Honest,
      zhi ≤ ol1AsyncIter g gL tau G S r u z0 t h ∧ ol1AsyncIter g gL tau G S r u z0 t h < 1) ∧
    (∀ i : Fin N, ol1Step g gL tau G (fun _ => 0) z_split i = 0) ∧
    (∀ i : Fin N, ol1Step g gL tau G (fun _ => 0) z_abst i = 0) := by
  dsimp only
  set G := bftQuorumHypergraph N (2 * f + 1) m_q
  have hexc : ∀ i : Fin N, ∀ e ∈ G.incoming i, e.sign = TermSign.pos := by
    intro i e he
    dsimp [G, bftQuorumHypergraph] at he
    rcases List.mem_map.1 he with ⟨_, _, rfl⟩
    rfl
  have hcard_e : ∀ i : Fin N, ∀ e ∈ G.incoming i, e.factors.toFinset.card = 2 * f + 1 := by
    intro i e he
    dsimp [G, bftQuorumHypergraph] at he
    rcases List.mem_map.1 he with ⟨fs, hfs, rfl⟩
    obtain ⟨hlen, hnd, _⟩ := sublistsOfLen_spec (List.nodup_finRange N) hfs
    dsimp only
    rw [List.toFinset_card_of_nodup hnd, hlen]
  -- Derive `zhi ≤ ol1Step g gL tau G 0 zSeed i` for ALL `i : Fin N` directly from `|Seed| ≥ 2f + 1`!
  set zSeed : Fin N → ℝ := fun j => if j ∈ Seed then zhi else 0
  have hzSeed_nn : ∀ j, 0 ≤ zSeed j := fun j => by dsimp [zSeed]; split_ifs <;> linarith
  have hpull_zSeed : ∀ i : Fin N, zhi ≤ ol1Step g gL tau G (fun _ => 0) zSeed i := by
    intro i
    obtain ⟨fs0, hfs0_mem, hfs0_sub⟩ := exists_sublistsOfLen_subset (2 * f + 1) (List.finRange N)
      Seed (List.nodup_finRange N) (fun y _ => List.mem_finRange y) hSeed_card
    obtain ⟨hfs0_len, _, _⟩ := sublistsOfLen_spec (List.nodup_finRange N) hfs0_mem
    set e0 : OneLawTerm N := ⟨.pos, m_q, fs0⟩
    have he0_in : e0 ∈ G.incoming i := by
      dsimp [G, bftQuorumHypergraph]
      exact List.mem_map.2 ⟨fs0, hfs0_mem, rfl⟩
    have he0_prod : e0.evalProd zSeed = zhi ^ (2 * f + 1) := by
      have h1 := evalProd_const_on_factors fs0 zSeed zhi fun j hj => by
        dsimp [zSeed]; rw [if_pos (hfs0_sub j hj)]
      unfold OneLawTerm.evalProd at h1 ⊢
      dsimp [e0] at h1 ⊢
      rwa [hfs0_len] at h1
    have hSD_eq : G.signedSum zSeed i = G.denomSum zSeed i := by
      unfold OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      congr 1
      refine List.map_congr_left fun e he => ?_
      have hs := hexc i e he
      have hev_nn : 0 ≤ e.evalProd zSeed := by
        unfold OneLawTerm.evalProd
        exact List.prod_nonneg fun v hv => by rcases List.mem_map.1 hv with ⟨k, _, rfl⟩; exact hzSeed_nn k
      rw [hs, abs_of_nonneg hev_nn]
      simp [TermSign.toReal]
    have hS_ge : (m_q : ℝ) * zhi ^ (2 * f + 1) ≤ G.signedSum zSeed i := by
      unfold OneLawHypergraph.signedSum
      have hge := list_sum_ge_mem_of_nonneg (G.incoming i)
        (fun e => e.sign.toReal * (e.mult : ℝ) * e.evalProd zSeed)
        (fun e he => by
          rw [hexc i e he]
          simp only [TermSign.toReal, one_mul]
          refine mul_nonneg (Nat.cast_nonneg _) ?_
          unfold OneLawTerm.evalProd
          exact List.prod_nonneg fun v hv => by rcases List.mem_map.1 hv with ⟨k, _, rfl⟩; exact hzSeed_nn k)
        he0_in
      have he0_val : e0.sign.toReal * (e0.mult : ℝ) * e0.evalProd zSeed =
          (m_q : ℝ) * zhi ^ (2 * f + 1) := by
        rw [he0_prod]; simp [e0, TermSign.toReal]
      rwa [he0_val] at hge
    set X0 : ℝ := (m_q : ℝ) * zhi ^ (2 * f + 1)
    set X : ℝ := G.signedSum zSeed i
    have hX0_nn : 0 ≤ X0 := by dsimp [X0]; positivity
    have hX_nn : 0 ≤ X := hX0_nn.trans hS_ge
    have hd0 : 0 < gL + g * X0 := by positivity
    have hdX : 0 < gL + g * X := by positivity
    have hT_eq : ol1Target g gL G (fun _ => 0) zSeed i = (g * X) / (gL + g * X) := by
      unfold ol1Target
      rw [← hSD_eq]
      dsimp [X]
      simp
    have hmono : (g * X0) / (gL + g * X0) ≤ (g * X) / (gL + g * X) := by
      rw [div_le_div_iff₀ hd0 hdX]
      have hdiff : g * X * (gL + g * X0) - g * X0 * (gL + g * X) = (g * gL) * (X - X0) := by ring
      have hgg : 0 ≤ g * gL := by positivity
      nlinarith
    have hT_ge : zhi + tau ≤ ol1Target g gL G (fun _ => 0) zSeed i := by
      rw [hT_eq]
      exact hhold.trans hmono
    unfold ol1Step shrinkTau
    rw [if_pos (by linarith)]
    linarith
  -- Part 1: Conflicting-honest async convergence
  have hSeed_all : ∀ t : ℕ,
      (∀ i : Fin N, 0 ≤ ol1AsyncIter g gL tau G S r u z0 t i ∧
        ol1AsyncIter g gL tau G S r u z0 t i < 1) ∧
      (∀ s : Fin N, s ∈ Seed → zhi ≤ ol1AsyncIter g gL tau G S r u z0 t s) :=
    r37_bft_quorum_all_time_async_one_consensus_under_arbitrary_byzantine_churn
      G (fun j => j ∈ Seed) g gL tau zhi hg hgL htau hzhi.le hexc
      (fun s _ => hpull_zSeed s) S r u z0 hr0 hr1 hu hz0_nn hz0_lt1 hz0_seed
  have hpull_any : ∀ (t : ℕ) (h : Fin N),
      zhi ≤ ol1Step g gL tau G (u t) (ol1AsyncIter g gL tau G S r u z0 t) h := by
    intro t h
    have hzSeed_le : ∀ j, zSeed j ≤ ol1AsyncIter g gL tau G S r u z0 t j := by
      intro j; dsimp [zSeed]
      split_ifs with hj
      · exact (hSeed_all t).2 j hj
      · exact ((hSeed_all t).1 j).1
    have hmono := (r37_bft_pure_excitatory_hypergraph_global_state_monotonicity
      G g gL tau hg.le hgL htau (fun _ => 0) (u t) zSeed
      (ol1AsyncIter g gL tau G S r u z0 t) h (hexc h) le_rfl (hu t h) hzSeed_nn hzSeed_le).2
    exact (hpull_zSeed h).trans hmono
  have hconv : ∀ t : ℕ, T ≤ t → ∀ h ∈ Honest,
      zhi ≤ ol1AsyncIter g gL tau G S r u z0 t h ∧ ol1AsyncIter g gL tau G S r u z0 t h < 1 := by
    intro t htT h hh
    obtain ⟨ht_lt, hS_tr, hr_one⟩ := hfair h hh
    have hat_succ : zhi ≤ ol1AsyncIter g gL tau G S r u z0 (t_sched h + 1) h := by
      simp only [ol1AsyncIter, ol1AsyncStep, hS_tr, ↓reduceIte, hr_one]
      have hst := hpull_any (t_sched h) h
      linarith
    have hpersist : ∀ d : ℕ, zhi ≤ ol1AsyncIter g gL tau G S r u z0 (t_sched h + 1 + d) h := by
      intro d; induction d with
      | zero => simpa using hat_succ
      | succ d ih =>
        rw [← Nat.add_assoc]
        set tau_t := t_sched h + 1 + d
        simp only [ol1AsyncIter, ol1AsyncStep]
        split_ifs with hSt
        · have hst := hpull_any tau_t h
          have hr_p : 0 ≤ r tau_t h := (hr0 tau_t h).le
          have h1r_p : 0 ≤ 1 - r tau_t h := sub_nonneg.2 (hr1 tau_t h)
          nlinarith
        · exact ih
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (lt_of_lt_of_le ht_lt htT : t_sched h + 1 ≤ t)
    have hd' : t = t_sched h + 1 + d := by omega
    rw [hd']
    exact ⟨hpersist d, ((hSeed_all (t_sched h + 1 + d)).1 h).2⟩
  -- Part 2: `≤ f` + `≤ f` split forgery wall on `G`
  have hforge : ∀ i : Fin N, ol1Step g gL tau G (fun _ => 0) z_split i = 0 := by
    intro i
    apply ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G (fun _ => 0) z_split i rfl
    intro e he _
    have hcard_u : (ActiveHon ∪ Byz).card < e.factors.toFinset.card := by
      have hu_le : (ActiveHon ∪ Byz).card ≤ 2 * f := by
        calc (ActiveHon ∪ Byz).card ≤ ActiveHon.card + Byz.card := Finset.card_union_le _ _
          _ ≤ f + f := Nat.add_le_add hAct_card hByz_card
          _ = 2 * f := by omega
      rw [hcard_e i e he]; omega
    have hnot_sub : ¬ (e.factors.toFinset ⊆ ActiveHon ∪ Byz) :=
      fun hsub => not_le_of_gt hcard_u (Finset.card_le_card hsub)
    obtain ⟨j, hj_mem, hj_not⟩ := Finset.not_subset.1 hnot_sub
    exact ⟨j, List.mem_toFinset.1 hj_mem, hsplit_zero j hj_not⟩
  -- Part 3: `N = 3f + 1` (`Honest.card ≤ 2f + 1`) silent-honest + traitor-abstention collapse on `G`
  have habst : ∀ i : Fin N, ol1Step g gL tau G (fun _ => 0) z_abst i = 0 := by
    obtain ⟨h0, hh0_mem, hh0_zero⟩ := h_one_silent
    set RemHon := Honest.erase h0
    have hRem_card : RemHon.card ≤ 2 * f := by
      have hcard_er : RemHon.card = Honest.card - 1 := Finset.card_erase_of_mem hh0_mem
      omega
    intro i
    apply ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G (fun _ => 0) z_abst i rfl
    intro e he _
    have hcard_rem : RemHon.card < e.factors.toFinset.card := by
      rw [hcard_e i e he]; omega
    have hnot_sub : ¬ (e.factors.toFinset ⊆ RemHon) :=
      fun hsub => not_le_of_gt hcard_rem (Finset.card_le_card hsub)
    obtain ⟨j, hj_mem, hj_not⟩ := Finset.not_subset.1 hnot_sub
    refine ⟨j, List.mem_toFinset.1 hj_mem, ?_⟩
    by_cases hjH : j ∈ Honest
    · have hj_eq : j = h0 := by
        by_contra hne
        exact hj_not (Finset.mem_erase.2 ⟨hne, hjH⟩)
      rw [hj_eq]; exact hh0_zero
    · exact habst_byz j hjH
  exact ⟨hconv, hforge, habst⟩

/-! ## §3. `CTS_08` — Transverse Off-Diagonal Fiber Synchronization vs. Decoupled Intra-Fiber Split -/

/-- **`CTS_08a` (Transverse Off-Diagonal Fiber Contraction & Arbitrary-Micro-State Macro Projection):**
When `(G_A, π_A)` is an equitable lift of `(G_0, K)` (`sec` right inverse of `π_A`) whose intra-fiber
nodes share incoming wiring (`π_A i = π_A i' → G_A.incoming i = G_A.incoming i'`), then from **EVERY
arbitrary unsynchronized off-diagonal initial micro-state `z_{A0}`**:
1. **Exact Multi-Rate Transverse Contraction:** Intra-fiber discrepancies contract identically as
   `z_t(i) - z_t(i') = (1 - r_0(π_A i))^t (z_{A0}(i) - z_{A0}(i'))` across all `t : ℕ`;
2. **1-Tick Collapse to Exact Macro Dynamics (`r = 1`):** From `t = 1` onward, `ol1Iter ... G_A ... z_{A0} (t + 1)`
   evolves identically to `ol1Iter ... G_0 ... z_{1,mac} t ∘ π_A`. -/
theorem cts08a_shared_wiring_off_diagonal_fiber_contraction_and_macro_projection
    {NA K : ℕ} (g gL tau : ℝ)
    (GA : OneLawHypergraph NA) (G0 : OneLawHypergraph K)
    (πA : Fin NA → Fin K) (sec : Fin K → Fin NA)
    (hsec : ∀ k : Fin K, πA (sec k) = k)
    (hS : ∀ (zm : Fin K → ℝ) (i : Fin NA), GA.signedSum (zm ∘ πA) i = G0.signedSum zm (πA i))
    (hD : ∀ (zm : Fin K → ℝ) (i : Fin NA), GA.denomSum (zm ∘ πA) i = G0.denomSum zm (πA i))
    (hshared : ∀ i i' : Fin NA, πA i = πA i' → GA.incoming i = GA.incoming i')
    (r0 : Fin K → ℝ) (u0 : ℕ → Fin K → ℝ) (zA0 : Fin NA → ℝ) :
    let z1_mac : Fin K → ℝ := fun k => ol1Step g gL tau GA (u0 0 ∘ πA) zA0 (sec k)
    (∀ (t : ℕ) (i i' : Fin NA), πA i = πA i' →
      ol1LeakyIter g gL tau GA (r0 ∘ πA) (fun s => u0 s ∘ πA) zA0 t i -
        ol1LeakyIter g gL tau GA (r0 ∘ πA) (fun s => u0 s ∘ πA) zA0 t i' =
          (1 - r0 (πA i)) ^ t * (zA0 i - zA0 i')) ∧
    (∀ (t : ℕ) (i : Fin NA),
      ol1Iter g gL tau GA (fun s => u0 s ∘ πA) zA0 (t + 1) i =
        ol1Iter g gL tau G0 (fun s => u0 (s + 1)) z1_mac t (πA i)) := by
  dsimp only
  have hstep_eq_on_fiber : ∀ (u_k : Fin K → ℝ) (z : Fin NA → ℝ) (i i' : Fin NA),
      πA i = πA i' →
      ol1Step g gL tau GA (u_k ∘ πA) z i = ol1Step g gL tau GA (u_k ∘ πA) z i' := by
    intro u_k z i i' hpi
    unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    simp only [Function.comp_apply, hshared i i' hpi, hpi]
  have hpart1 : ∀ (t : ℕ) (i i' : Fin NA), πA i = πA i' →
      ol1LeakyIter g gL tau GA (r0 ∘ πA) (fun s => u0 s ∘ πA) zA0 t i -
        ol1LeakyIter g gL tau GA (r0 ∘ πA) (fun s => u0 s ∘ πA) zA0 t i' =
          (1 - r0 (πA i)) ^ t * (zA0 i - zA0 i') := by
    intro t; induction t with
    | zero =>
      intro i i' _
      simp [ol1LeakyIter]
    | succ t ih =>
      intro i i' hpi
      set zt := ol1LeakyIter g gL tau GA (r0 ∘ πA) (fun s => u0 s ∘ πA) zA0 t
      dsimp only [ol1LeakyIter, ol1LeakyStep, Function.comp_apply]
      rw [hstep_eq_on_fiber (u0 t) zt i i' hpi, ← hpi]
      have hdiff :
          ((1 - r0 (πA i)) * zt i + r0 (πA i) * ol1Step g gL tau GA (u0 t ∘ πA) zt i') -
            ((1 - r0 (πA i)) * zt i' + r0 (πA i) * ol1Step g gL tau GA (u0 t ∘ πA) zt i') =
          (1 - r0 (πA i)) * (zt i - zt i') := by ring
      rw [hdiff, ih i i' hpi, pow_succ']
      ring
  set z1_mac : Fin K → ℝ := fun k => ol1Step g gL tau GA (u0 0 ∘ πA) zA0 (sec k)
  have hz1_lifted : ol1Iter g gL tau GA (fun s => u0 s ∘ πA) zA0 1 = z1_mac ∘ πA := by
    funext i
    dsimp only [ol1Iter, z1_mac, Function.comp_apply]
    exact hstep_eq_on_fiber (u0 0) zA0 i (sec (πA i)) (hsec (πA i)).symm
  have hpart2 : ∀ (t : ℕ) (i : Fin NA),
      ol1Iter g gL tau GA (fun s => u0 s ∘ πA) zA0 (t + 1) i =
        ol1Iter g gL tau G0 (fun s => u0 (s + 1)) z1_mac t (πA i) := by
    intro t; induction t with
    | zero =>
      intro i
      exact congrFun hz1_lifted i
    | succ t ih =>
      intro i
      have hfun : ol1Iter g gL tau GA (fun s => u0 s ∘ πA) zA0 (t + 1) =
          (ol1Iter g gL tau G0 (fun s => u0 (s + 1)) z1_mac t) ∘ πA := funext ih
      change ol1Step g gL tau GA (u0 (t + 1) ∘ πA)
          (ol1Iter g gL tau GA (fun s => u0 s ∘ πA) zA0 (t + 1)) i =
        ol1Step g gL tau G0 (u0 (t + 1))
          (ol1Iter g gL tau G0 (fun s => u0 (s + 1)) z1_mac t) (πA i)
      rw [hfun]
      exact theia_equitableQuotient_stepSemiconjugacy g gL tau GA G0 πA ⟨hS, hD⟩
        (u0 (t + 1)) (ol1Iter g gL tau G0 (fun s => u0 (s + 1)) z1_mac t) i
  exact ⟨hpart1, hpart2⟩

/-- `N`-node decoupled positive-cone quadratic latches forming a single equitable fiber over `Fin 1`. -/
def decoupledFiberLatches (N m_s : ℕ) : OneLawHypergraph N :=
  ⟨fun i => [⟨.pos, m_s, [i, i]⟩]⟩

/-- Single macro quadratic latch on `Fin 1`. -/
def singleMacroLatch (m_s : ℕ) : OneLawHypergraph 1 :=
  ⟨fun _ => [⟨.pos, m_s, [0, 0]⟩]⟩

/-- **`CTS_08b` (Equitable Quotient Off-Diagonal Permanent Split & Fiber-Average Non-Commutation):**
For EVERY fiber dimension `N ≥ 2`, `decoupledFiberLatches N m_s` projects equitably onto
`singleMacroLatch m_s` via `π ≡ 0`, YET:
1. From off-diagonal state `z_off` (`z_off 0 = z_hi ∈ [z*(τ), 1)`, `z_off i = 0` for `i ≠ 0`,
   `g_L / g ≤ c*(m_s, τ)`), coordinate `0` stays `≥ z*(τ) > 0` while every coordinate `i ≠ 0`
   (including coordinate `1`) stays `= 0` across **all `t : ℕ`**;
2. At `τ = 0`, for every `a > 0` with `N * g * m_s * a^2 ≠ g_L`, `(a, ..., a)` and `(N * a, 0, ..., 0)`
   share the **identical** fiber mean `a`, yet step to strictly different next-step fiber means
   (proving no macro evolution map commutes with linear fiber averaging on arbitrary off-diagonal states). -/
theorem cts08b_equitable_quotient_off_diagonal_permanent_split_and_mean_noncommutation
    (N m_s : ℕ) (hN : 2 ≤ N) (hms : 1 ≤ m_s)
    (g gL tau z_hi a : ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau0 : 0 ≤ tau) (htau1 : tau < 1)
    (hc_le : gL / g ≤ cStar (m_s : ℝ) tau)
    (hzhi_lo : zStar tau ≤ z_hi) (hzhi_hi : z_hi < 1)
    (ha_pos : 0 < a) (ha_ne : (N : ℝ) * g * (m_s : ℝ) * a ^ 2 ≠ gL) :
    let G_fib := decoupledFiberLatches N m_s
    let G1 := singleMacroLatch m_s
    let pi0 : Fin N → Fin 1 := fun _ => 0
    let idx0 : Fin N := ⟨0, by omega⟩
    let idx1 : Fin N := ⟨1, by omega⟩
    let z_off : Fin N → ℝ := fun i => if i = idx0 then z_hi else 0
    let z_sync : Fin N → ℝ := fun _ => a
    let z_asym : Fin N → ℝ := fun i => if i = idx0 then (N : ℝ) * a else 0
    let avg : (Fin N → ℝ) → ℝ := fun z => (Finset.univ.sum z) / (N : ℝ)
    IsEquitableOneLawQuotient G_fib G1 pi0 ∧
    (∀ t : ℕ,
      zStar tau ≤ ol1Iter g gL tau G_fib (fun _ _ => 0) z_off t idx0 ∧
      (∀ i : Fin N, i ≠ idx0 → ol1Iter g gL tau G_fib (fun _ _ => 0) z_off t i = 0) ∧
      ol1Iter g gL tau G_fib (fun _ _ => 0) z_off t idx1 = 0) ∧
    (avg z_sync = avg z_asym ∧
      avg (ol1Step g gL 0 G_fib (fun _ => 0) z_sync) ≠
        avg (ol1Step g gL 0 G_fib (fun _ => 0) z_asym)) := by
  dsimp only
  set G_fib := decoupledFiberLatches N m_s
  set G1 := singleMacroLatch m_s
  set pi0 : Fin N → Fin 1 := fun _ => 0
  set idx0 : Fin N := ⟨0, by omega⟩
  set idx1 : Fin N := ⟨1, by omega⟩
  have h10 : idx1 ≠ idx0 := fun h => by
    have hv := congrArg Fin.val h; dsimp [idx1, idx0] at hv; omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hms_pos : (0 : ℝ) < (m_s : ℝ) := Nat.cast_pos.2 (by omega)
  -- 1. Equitable quotient holds identically
  have heq_quot : IsEquitableOneLawQuotient G_fib G1 pi0 := by
    refine ⟨fun zm i => ?_, fun zm i => ?_⟩
    · unfold OneLawHypergraph.signedSum
      simp [G_fib, G1, decoupledFiberLatches, singleMacroLatch, pi0, OneLawTerm.evalProd, TermSign.toReal]
    · unfold OneLawHypergraph.denomSum
      simp [G_fib, G1, decoupledFiberLatches, singleMacroLatch, pi0, OneLawTerm.evalProd]
  -- 2. Off-diagonal `(z_hi, 0, ..., 0)` stays permanently split across all `t : ℕ`
  set z_off : Fin N → ℝ := fun i => if i = idx0 then z_hi else 0
  have hnode_step : ∀ (tau' : ℝ) (z : Fin N → ℝ) (i : Fin N), 0 ≤ z i →
      ol1Step g gL tau' G_fib (fun _ => 0) z i =
        latchLeakyStep (m_s : ℝ) (gL / g) tau' 1 (z i) := by
    intro tau' z i hzi
    unfold ol1Step latchLeakyStep ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    have hsq_nn : 0 ≤ z i * (z i * 1) := by nlinarith
    simp only [G_fib, decoupledFiberLatches, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      OneLawTerm.evalProd, List.prod_cons, List.prod_nil, zero_add, add_zero, abs_zero,
      TermSign.toReal, one_mul, abs_of_nonneg hsq_nn, sub_self, zero_mul]
    congr 1
    have hg_ne : g ≠ 0 := hg.ne'
    field_simp [hg_ne]
  have hc_pos : 0 < gL / g := div_pos hgL hg
  have hsurv_0 := (cts01a_positive_tau_multirate_saddle_node_phase_diagram
    (m_s : ℝ) (gL / g) tau 1 hms_pos hc_pos htau0 htau1 zero_lt_one le_rfl).2.2.1
    hc_le z_hi hzhi_lo hzhi_hi
  have hsplit_all : ∀ t : ℕ,
      ol1Iter g gL tau G_fib (fun _ _ => 0) z_off t idx0 =
        ((latchLeakyStep (m_s : ℝ) (gL / g) tau 1)^[t]) z_hi ∧
      (∀ i : Fin N, i ≠ idx0 → ol1Iter g gL tau G_fib (fun _ _ => 0) z_off t i = 0) := by
    obtain ⟨hs_pos, _, _⟩ := (cts01a_positive_tau_multirate_saddle_node_phase_diagram
      (m_s : ℝ) (gL / g) tau 1 hms_pos hc_pos htau0 htau1 zero_lt_one le_rfl).1
    intro t; induction t with
    | zero =>
      refine ⟨by simp [ol1Iter, z_off], fun i hi => by simp [ol1Iter, z_off, hi]⟩
    | succ t ih =>
      refine ⟨?_, fun i hi => ?_⟩
      · dsimp only [ol1Iter]
        have hz0_nn : 0 ≤ ol1Iter g gL tau G_fib (fun _ _ => 0) z_off t idx0 := by
          rw [ih.1]; exact hs_pos.le.trans (hsurv_0 t).1
        rw [hnode_step tau _ idx0 hz0_nn, ih.1]
        exact (Function.iterate_succ_apply' (latchLeakyStep (m_s : ℝ) (gL / g) tau 1) t z_hi).symm
      · dsimp only [ol1Iter]
        rw [hnode_step tau _ i (by rw [ih.2 i hi]), ih.2 i hi]
        unfold latchLeakyStep shrinkTau
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
          zero_div]
        split_ifs <;> linarith
  -- 3. Fiber-average non-commutation between `(a, ..., a)` and `(N * a, 0, ..., 0)` at `τ = 0`
  set z_sync : Fin N → ℝ := fun _ => a
  set z_asym : Fin N → ℝ := fun i => if i = idx0 then (N : ℝ) * a else 0
  set avg : (Fin N → ℝ) → ℝ := fun z => (Finset.univ.sum z) / (N : ℝ)
  have havg_eq : avg z_sync = avg z_asym := by
    dsimp [avg]
    have hs1 : Finset.univ.sum z_sync = (N : ℝ) * a := by
      simp [z_sync, Finset.sum_const, nsmul_eq_mul]
    have hs2 : Finset.univ.sum z_asym = (N : ℝ) * a := by simp [z_asym]
    rw [hs1, hs2]
  have hsh0_pos : ∀ y : ℝ, 0 ≤ y → shrinkTau 0 y = y := by
    intro y hy; unfold shrinkTau
    split_ifs with h1 h2
    · ring
    · linarith
    · linarith
  have hstep_val : ∀ x : ℝ, 0 ≤ x →
      latchLeakyStep (m_s : ℝ) (gL / g) 0 1 x =
        (g * ((m_s : ℝ) * x ^ 2)) / (gL + g * ((m_s : ℝ) * x ^ 2)) := by
    intro x hx
    unfold latchLeakyStep
    have hd : 0 < gL / g + (m_s : ℝ) * x ^ 2 := by positivity
    have hy : 0 ≤ ((m_s : ℝ) * x ^ 2) / (gL / g + (m_s : ℝ) * x ^ 2) :=
      div_nonneg (by positivity) hd.le
    rw [hsh0_pos _ hy]
    have hg_ne : g ≠ 0 := hg.ne'
    field_simp [hg_ne]
    ring
  set X : ℝ := g * ((m_s : ℝ) * a ^ 2)
  have hX_pos : 0 < X := by dsimp [X]; positivity
  have hstep_sync : ∀ i : Fin N,
      ol1Step g gL 0 G_fib (fun _ => 0) z_sync i = X / (gL + X) := by
    intro i
    rw [hnode_step 0 z_sync i ha_pos.le]
    dsimp [z_sync]
    exact hstep_val a ha_pos.le
  have havg_step_sync : avg (ol1Step g gL 0 G_fib (fun _ => 0) z_sync) = X / (gL + X) := by
    dsimp [avg]
    have hsum : Finset.univ.sum (ol1Step g gL 0 G_fib (fun _ => 0) z_sync) =
        (N : ℝ) * (X / (gL + X)) := by
      simp [hstep_sync, Finset.sum_const, nsmul_eq_mul]
    rw [hsum, mul_div_cancel_left₀ _ hN_ne]
  have hstep_asym : ∀ i : Fin N,
      ol1Step g gL 0 G_fib (fun _ => 0) z_asym i =
        if i = idx0 then ((N : ℝ) ^ 2 * X) / (gL + (N : ℝ) ^ 2 * X) else 0 := by
    intro i
    by_cases hi : i = idx0
    · subst hi
      have hza0 : z_asym idx0 = (N : ℝ) * a := by simp [z_asym]
      have hnn : 0 ≤ z_asym idx0 := by rw [hza0]; positivity
      rw [hnode_step 0 z_asym idx0 hnn, hza0, hstep_val ((N : ℝ) * a) (by positivity), if_pos rfl]
      have hNX : g * ((m_s : ℝ) * ((N : ℝ) * a) ^ 2) = (N : ℝ) ^ 2 * X := by dsimp [X]; ring
      rw [hNX]
    · have hzai : z_asym i = 0 := by simp [z_asym, hi]
      rw [hnode_step 0 z_asym i (by rw [hzai]), hzai, hstep_val 0 le_rfl, if_neg hi]
      have h0X : g * ((m_s : ℝ) * 0 ^ 2) = 0 := by ring
      rw [h0X, zero_div]
  have havg_step_asym : avg (ol1Step g gL 0 G_fib (fun _ => 0) z_asym) =
      (((N : ℝ) ^ 2 * X) / (gL + (N : ℝ) ^ 2 * X)) / (N : ℝ) := by
    dsimp [avg]
    have hsum : Finset.univ.sum (ol1Step g gL 0 G_fib (fun _ => 0) z_asym) =
        ((N : ℝ) ^ 2 * X) / (gL + (N : ℝ) ^ 2 * X) := by
      simp [hstep_asym]
    rw [hsum]
  have havg_ne : avg (ol1Step g gL 0 G_fib (fun _ => 0) z_sync) ≠
      avg (ol1Step g gL 0 G_fib (fun _ => 0) z_asym) := by
    rw [havg_step_sync, havg_step_asym]
    have hd1 : 0 < gL + X := by positivity
    have hdN : 0 < gL + (N : ℝ) ^ 2 * X := by positivity
    intro heq
    have hdiff :
        ((((N : ℝ) ^ 2 * X) / (gL + (N : ℝ) ^ 2 * X)) / (N : ℝ)) - (X / (gL + X)) =
          (((N : ℝ) - 1) * X * (gL - (N : ℝ) * X)) /
            ((gL + (N : ℝ) ^ 2 * X) * (gL + X)) := by
      field_simp [hN_ne, hd1.ne', hdN.ne']
      ring
    rw [← heq, sub_self] at hdiff
    have hnum0 : ((N : ℝ) - 1) * X * (gL - (N : ℝ) * X) = 0 :=
      (div_eq_zero_iff.1 hdiff.symm).resolve_right (mul_pos hdN hd1).ne'
    have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
      have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    rcases mul_eq_zero.1 hnum0 with h12 | h3
    · exact (mul_pos hNm1_pos hX_pos).ne' h12
    · apply ha_ne
      dsimp [X] at h3
      linarith
  exact ⟨heq_quot,
    fun t => ⟨by rw [(hsplit_all t).1]; exact (hsurv_0 t).1,
      (hsplit_all t).2, (hsplit_all t).2 idx1 h10⟩,
    ⟨havg_eq, havg_ne⟩⟩

/-! ## §4. `CTS_09` — End-to-End Physical Positive-Cone Arity-2 Hypergraph Compiler for Arbitrary 2-Counter Minsky Programs -/

/-- Coordinate index of program-counter state `q : Fin P` in `Fin (P + (D + 1) + (D + 1))`. -/
def minskyPcCoord (P D : ℕ) (q : Fin P) : Fin (P + (D + 1) + (D + 1)) :=
  ⟨q.1, by omega⟩

/-- Coordinate index of Counter-0 value `v : Fin (D + 1)` in `Fin (P + (D + 1) + (D + 1))`. -/
def minskyC0Coord (P D : ℕ) (v : Fin (D + 1)) : Fin (P + (D + 1) + (D + 1)) :=
  ⟨P + v.1, by omega⟩

/-- Coordinate index of Counter-1 value `w : Fin (D + 1)` in `Fin (P + (D + 1) + (D + 1))`. -/
def minskyC1Coord (P D : ℕ) (w : Fin (D + 1)) : Fin (P + (D + 1) + (D + 1)) :=
  ⟨P + (D + 1) + w.1, by omega⟩

/-- Physical one-hot positive-cone state encoding of `cfg : r59_MinskyCfg P` at amplitude `z_fp`. -/
def minskyEncode {P : ℕ} (D : ℕ) (z_fp : ℝ) (cfg : r59_MinskyCfg P)
    (i : Fin (P + (D + 1) + (D + 1))) : ℝ :=
  if i.1 < P then
    if i.1 = cfg.pc.1 then z_fp else 0
  else if i.1 < P + (D + 1) then
    if i.1 - P = cfg.c0 then z_fp else 0
  else
    if i.1 - (P + (D + 1)) = cfg.c1 then z_fp else 0

/-- Physical readout decoder mapping a hypergraph vector back to `Option (r59_MinskyCfg P)`. -/
noncomputable def minskyDecode (P D : ℕ) (z : Fin (P + (D + 1) + (D + 1)) → ℝ) :
    Option (r59_MinskyCfg P) :=
  match (List.finRange P).find? (fun q => decide (0 < z (minskyPcCoord P D q))),
        (List.finRange (D + 1)).find? (fun v => decide (0 < z (minskyC0Coord P D v))),
        (List.finRange (D + 1)).find? (fun w => decide (0 < z (minskyC1Coord P D w))) with
  | some q, some v, some w => some ⟨q, v.1, w.1⟩
  | _, _, _ => none

private def minskyNextC0 {P : ℕ} (instr : r59_MinskyInstr P) (v : ℕ) : ℕ :=
  match instr with
  | .halt => v
  | .inc false _ => v + 1
  | .inc true _ => v
  | .decJz false _ _ => v - 1
  | .decJz true _ _ => v

private def minskyNextC1 {P : ℕ} (instr : r59_MinskyInstr P) (w : ℕ) : ℕ :=
  match instr with
  | .halt => w
  | .inc false _ => w
  | .inc true _ => w + 1
  | .decJz false _ _ => w
  | .decJz true _ _ => w - 1

private def predPcUsesC0 {P D : ℕ} (prog : Fin P → r59_MinskyInstr P) (q_tgt q : Fin P)
    (v : Fin (D + 1)) : Bool :=
  match prog q with
  | .halt => decide (q = q_tgt)
  | .inc _ qn => decide (qn = q_tgt)
  | .decJz false qnz qz => decide ((if 0 < v.1 then qnz else qz) = q_tgt)
  | .decJz true _ _ => false

private def predPcUsesC1 {P D : ℕ} (prog : Fin P → r59_MinskyInstr P) (q_tgt q : Fin P)
    (w : Fin (D + 1)) : Bool :=
  match prog q with
  | .decJz true qnz qz => decide ((if 0 < w.1 then qnz else qz) = q_tgt)
  | _ => false

private def gridTerms {A B N : ℕ} (m_w : ℕ) (fa : Fin A → Fin N) (fb : Fin B → Fin N)
    (pred : Fin A → Fin B → Bool) : List (OneLawTerm N) :=
  (List.finRange A).flatMap fun a =>
    ((List.finRange B).filter (pred a)).map fun b => ⟨.pos, m_w, [fa a, fb b]⟩

/-- Constructive positive-cone arity-2 `OneLawHypergraph` compiled from `prog : Fin P → r59_MinskyInstr P`
and counter capacity `D`. -/
def compileMinskyHypergraph (P D m_w : ℕ) (prog : Fin P → r59_MinskyInstr P) :
    OneLawHypergraph (P + (D + 1) + (D + 1)) :=
  ⟨fun i =>
    if hi0 : i.1 < P then
      let q_tgt : Fin P := ⟨i.1, hi0⟩
      gridTerms m_w (minskyPcCoord P D) (minskyC0Coord P D) (predPcUsesC0 (D := D) prog q_tgt) ++
        gridTerms m_w (minskyPcCoord P D) (minskyC1Coord P D) (predPcUsesC1 (D := D) prog q_tgt)
    else if hi1 : i.1 < P + (D + 1) then
      let v_tgt : Fin (D + 1) := ⟨i.1 - P, by omega⟩
      gridTerms m_w (minskyPcCoord P D) (minskyC0Coord P D)
        (fun q v => decide (minskyNextC0 (prog q) v.1 = v_tgt.1))
    else
      let w_tgt : Fin (D + 1) := ⟨i.1 - (P + (D + 1)), by omega⟩
      gridTerms m_w (minskyPcCoord P D) (minskyC1Coord P D)
        (fun q w => decide (minskyNextC1 (prog q) w.1 = w_tgt.1))⟩

private lemma gridTerms_sign_and_arity {A B N : ℕ} (m_w : ℕ) (fa : Fin A → Fin N)
    (fb : Fin B → Fin N) (pred : Fin A → Fin B → Bool) :
    ∀ e ∈ gridTerms m_w fa fb pred, e.sign = TermSign.pos ∧ e.factors.length = 2 := by
  intro e he
  unfold gridTerms at he
  rcases List.mem_flatMap.1 he with ⟨a, _, hb⟩
  rcases List.mem_map.1 hb with ⟨b, _, rfl⟩
  exact ⟨rfl, rfl⟩

private lemma list_sum_single_winner {α : Type*} [DecidableEq α] (l : List α) (f : α → ℝ)
    (a0 : α) (val : ℝ) (hl : l.Nodup)
    (h_zero : ∀ a ∈ l, a ≠ a0 → f a = 0)
    (h_hit : a0 ∈ l → f a0 = val) :
    (l.map f).sum = if a0 ∈ l then val else 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.1 hl
    simp only [List.map_cons, List.sum_cons]
    by_cases hxa : x = a0
    · subst hxa
      rw [if_pos List.mem_cons_self, h_hit List.mem_cons_self]
      have hxs0 : (xs.map f).sum = 0 := by
        rw [ih hxs_nd (fun a ha hne => h_zero a (List.mem_cons_of_mem _ ha) hne)
          (fun hmem => absurd hmem hx_not), if_neg hx_not]
      linarith
    · rw [h_zero x List.mem_cons_self hxa, zero_add]
      rw [ih hxs_nd (fun a ha hne => h_zero a (List.mem_cons_of_mem _ ha) hne)
        (fun hmem => h_hit (List.mem_cons_of_mem _ hmem))]
      by_cases hmem : a0 ∈ xs
      · rw [if_pos hmem, if_pos (List.mem_cons_of_mem _ hmem)]
      · have hnot_cons : a0 ∉ x :: xs := by
          intro hc
          rcases List.mem_cons.1 hc with h1 | h2
          · exact hxa h1.symm
          · exact hmem h2
        rw [if_neg hmem, if_neg hnot_cons]

private lemma list_flatMap_map_sum {α β : Type*} (l : List α) (g : α → List β) (h : β → ℝ) :
    ((l.flatMap g).map h).sum = (l.map fun a => ((g a).map h).sum).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private lemma gridTerms_sums_at_onehot {A B N : ℕ} (m_w : ℕ)
    (fa : Fin A → Fin N) (fb : Fin B → Fin N) (pred : Fin A → Fin B → Bool)
    (z : Fin N → ℝ) (z_fp : ℝ) (hzfp : 0 ≤ z_fp) (a0 : Fin A) (b0 : Fin B)
    (hfa : ∀ a : Fin A, z (fa a) = if a = a0 then z_fp else 0)
    (hfb : ∀ b : Fin B, z (fb b) = if b = b0 then z_fp else 0) :
    let val := if pred a0 b0 then (m_w : ℝ) * z_fp ^ 2 else 0
    ((gridTerms m_w fa fb pred).map fun e => e.sign.toReal * (e.mult : ℝ) * e.evalProd z).sum = val ∧
    ((gridTerms m_w fa fb pred).map fun e => (e.mult : ℝ) * |e.evalProd z|).sum = val := by
  dsimp only
  have hsq_nn : 0 ≤ z_fp * (z_fp * 1) := by nlinarith
  have hinner_S : ∀ a : Fin A,
      ((((List.finRange B).filter (pred a)).map fun b => (⟨.pos, m_w, [fa a, fb b]⟩ : OneLawTerm N)).map
        fun e => e.sign.toReal * (e.mult : ℝ) * e.evalProd z).sum =
      if a = a0 then (if pred a0 b0 then (m_w : ℝ) * z_fp ^ 2 else 0) else 0 := by
    intro a
    rw [List.map_map]
    have hnd : ((List.finRange B).filter (pred a)).Nodup := (List.nodup_finRange B).filter _
    rw [list_sum_single_winner _ _ b0 (if a = a0 then (m_w : ℝ) * z_fp ^ 2 else 0) hnd]
    · by_cases ha : a = a0
      · subst ha
        simp only [↓reduceIte, List.mem_filter, List.mem_finRange, true_and]
      · simp [ha]
    · intro b _ hne
      dsimp [Function.comp_apply, OneLawTerm.evalProd, TermSign.toReal]
      rw [hfb b, if_neg hne]
      ring
    · intro _
      dsimp [Function.comp_apply, OneLawTerm.evalProd, TermSign.toReal]
      rw [hfa a, hfb b0, if_pos rfl]
      by_cases ha : a = a0
      · subst ha; simp only [↓reduceIte]; ring
      · simp [ha]
  have hinner_D : ∀ a : Fin A,
      ((((List.finRange B).filter (pred a)).map fun b => (⟨.pos, m_w, [fa a, fb b]⟩ : OneLawTerm N)).map
        fun e => (e.mult : ℝ) * |e.evalProd z|).sum =
      if a = a0 then (if pred a0 b0 then (m_w : ℝ) * z_fp ^ 2 else 0) else 0 := by
    intro a
    rw [List.map_map]
    have hnd : ((List.finRange B).filter (pred a)).Nodup := (List.nodup_finRange B).filter _
    rw [list_sum_single_winner _ _ b0 (if a = a0 then (m_w : ℝ) * z_fp ^ 2 else 0) hnd]
    · by_cases ha : a = a0
      · subst ha
        simp only [↓reduceIte, List.mem_filter, List.mem_finRange, true_and]
      · simp [ha]
    · intro b _ hne
      dsimp [Function.comp_apply, OneLawTerm.evalProd]
      rw [hfb b, if_neg hne]
      simp
    · intro _
      dsimp [Function.comp_apply, OneLawTerm.evalProd]
      rw [hfa a, hfb b0, if_pos rfl]
      by_cases ha : a = a0
      · subst ha
        simp only [↓reduceIte]
        rw [abs_of_nonneg hsq_nn]
        ring
      · simp [ha]
  refine ⟨?_, ?_⟩
  · unfold gridTerms
    rw [list_flatMap_map_sum]
    rw [list_sum_single_winner (List.finRange A) _ a0
      (if pred a0 b0 then (m_w : ℝ) * z_fp ^ 2 else 0) (List.nodup_finRange A)]
    · rw [if_pos (List.mem_finRange a0)]
    · intro a _ hne; rw [hinner_S a, if_neg hne]
    · intro _; rw [hinner_S a0, if_pos rfl]
  · unfold gridTerms
    rw [list_flatMap_map_sum]
    rw [list_sum_single_winner (List.finRange A) _ a0
      (if pred a0 b0 then (m_w : ℝ) * z_fp ^ 2 else 0) (List.nodup_finRange A)]
    · rw [if_pos (List.mem_finRange a0)]
    · intro a _ hne; rw [hinner_D a, if_neg hne]
    · intro _; rw [hinner_D a0, if_pos rfl]

private lemma find_list_unique {α : Type*} (p : α → Bool) (target : α) :
    ∀ (l : List α), l.Nodup → target ∈ l →
      (∀ x ∈ l, p x = true ↔ x = target) → l.find? p = some target
  | [], _, hmem, _ => by cases hmem
  | x :: xs, hl, hmem, hiff => by
    obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.1 hl
    by_cases hxt : x = target
    · subst hxt
      have hp : p x = true := (hiff x List.mem_cons_self).2 rfl
      simp [List.find?, hp]
    · have hp : p x = false := by
        cases hpx : p x
        · rfl
        · exfalso; exact hxt ((hiff x List.mem_cons_self).1 hpx)
      rcases List.mem_cons.1 hmem with h1 | hmem_xs
      · exact absurd h1.symm hxt
      · simp only [List.find?, hp]
        exact find_list_unique p target xs hxs_nd hmem_xs
          (fun y hy => hiff y (List.mem_cons_of_mem x hy))

private lemma minskyDecode_encode {P : ℕ} (D : ℕ) (z_fp : ℝ) (hzfp : 0 < z_fp)
    (cfg : r59_MinskyCfg P) (hc0 : cfg.c0 ≤ D) (hc1 : cfg.c1 ≤ D) :
    minskyDecode P D (minskyEncode D z_fp cfg) = some cfg := by
  set z := minskyEncode D z_fp cfg
  have hpc : ∀ q : Fin P, z (minskyPcCoord P D q) = if q = cfg.pc then z_fp else 0 := by
    intro q
    dsimp [z, minskyEncode, minskyPcCoord]
    rw [if_pos q.2]
    by_cases hq : q = cfg.pc
    · subst hq; simp
    · rw [if_neg (fun hv => hq (Fin.ext hv)), if_neg hq]
  have hc0_val : ∀ v : Fin (D + 1),
      z (minskyC0Coord P D v) = if v = ⟨cfg.c0, by omega⟩ then z_fp else 0 := by
    intro v
    dsimp [z, minskyEncode, minskyC0Coord]
    rw [if_neg (by omega), if_pos (by omega)]
    have hsub : P + v.1 - P = v.1 := by omega
    rw [hsub]
    simp [Fin.ext_iff]
  have hc1_val : ∀ w : Fin (D + 1),
      z (minskyC1Coord P D w) = if w = ⟨cfg.c1, by omega⟩ then z_fp else 0 := by
    intro w
    dsimp [z, minskyEncode, minskyC1Coord]
    rw [if_neg (by omega), if_neg (by omega)]
    have hsub : P + (D + 1) + w.1 - (P + (D + 1)) = w.1 := by omega
    rw [hsub]
    simp [Fin.ext_iff]
  have hf_pc : (List.finRange P).find? (fun q => decide (0 < z (minskyPcCoord P D q))) =
      some cfg.pc := by
    refine find_list_unique _ cfg.pc (List.finRange P) (List.nodup_finRange P)
      (List.mem_finRange cfg.pc) fun q _ => ?_
    rw [hpc q]
    by_cases h : q = cfg.pc
    · subst h; simp [hzfp]
    · simp [h]
  set v0 : Fin (D + 1) := ⟨cfg.c0, by omega⟩
  have hf_c0 : (List.finRange (D + 1)).find? (fun v => decide (0 < z (minskyC0Coord P D v))) =
      some v0 := by
    refine find_list_unique _ v0 (List.finRange (D + 1)) (List.nodup_finRange (D + 1))
      (List.mem_finRange v0) fun v _ => ?_
    rw [hc0_val v]
    by_cases h : v = v0
    · subst h; simp [hzfp]
    · simp [h]
  set w0 : Fin (D + 1) := ⟨cfg.c1, by omega⟩
  have hf_c1 : (List.finRange (D + 1)).find? (fun w => decide (0 < z (minskyC1Coord P D w))) =
      some w0 := by
    refine find_list_unique _ w0 (List.finRange (D + 1)) (List.nodup_finRange (D + 1))
      (List.mem_finRange w0) fun w _ => ?_
    rw [hc1_val w]
    by_cases h : w = w0
    · subst h; simp [hzfp]
    · simp [h]
  unfold minskyDecode
  change (match (List.finRange P).find? (fun q => decide (0 < z (minskyPcCoord P D q))),
                (List.finRange (D + 1)).find? (fun v => decide (0 < z (minskyC0Coord P D v))),
                (List.finRange (D + 1)).find? (fun w => decide (0 < z (minskyC1Coord P D w))) with
          | some q, some v, some w => some ⟨q, v.1, w.1⟩
          | _, _, _ => none) = some cfg
  rw [hf_pc, hf_c0, hf_c1]

private lemma compileMinsky_step_commutes {P : ℕ} (D m_w : ℕ)
    (prog : Fin P → r59_MinskyInstr P) (cfg : r59_MinskyCfg P)
    (g gL tau z_fp : ℝ) (htau : 0 ≤ tau) (hzfp : 0 ≤ z_fp)
    (hfp : shrinkTau tau ((g * ((m_w : ℝ) * z_fp ^ 2)) / (gL + g * ((m_w : ℝ) * z_fp ^ 2))) = z_fp)
    (hc0 : cfg.c0 ≤ D) (hc1 : cfg.c1 ≤ D) :
    ol1Step g gL tau (compileMinskyHypergraph P D m_w prog) (fun _ => 0)
        (minskyEncode D z_fp cfg) =
      minskyEncode D z_fp (r59_minskyStep prog cfg) := by
  set G := compileMinskyHypergraph P D m_w prog
  set z := minskyEncode D z_fp cfg
  set nxt := r59_minskyStep prog cfg
  set q0 : Fin P := cfg.pc
  set v0 : Fin (D + 1) := ⟨cfg.c0, by omega⟩
  set w0 : Fin (D + 1) := ⟨cfg.c1, by omega⟩
  have hpc : ∀ q : Fin P, z (minskyPcCoord P D q) = if q = q0 then z_fp else 0 := by
    intro q
    dsimp [z, minskyEncode, minskyPcCoord, q0]
    rw [if_pos q.2]
    by_cases hq : q = cfg.pc
    · subst hq; simp
    · rw [if_neg (fun hv => hq (Fin.ext hv)), if_neg hq]
  have hc0_val : ∀ v : Fin (D + 1), z (minskyC0Coord P D v) = if v = v0 then z_fp else 0 := by
    intro v
    dsimp [z, minskyEncode, minskyC0Coord, v0]
    rw [if_neg (by omega), if_pos (by omega)]
    have hsub : P + v.1 - P = v.1 := by omega
    rw [hsub]; simp [Fin.ext_iff]
  have hc1_val : ∀ w : Fin (D + 1), z (minskyC1Coord P D w) = if w = w0 then z_fp else 0 := by
    intro w
    dsimp [z, minskyEncode, minskyC1Coord, w0]
    rw [if_neg (by omega), if_neg (by omega)]
    have hsub : P + (D + 1) + w.1 - (P + (D + 1)) = w.1 := by omega
    rw [hsub]; simp [Fin.ext_iff]
  have h_eval_step : ∀ (i : Fin (P + (D + 1) + (D + 1))) (b : Prop) [Decidable b],
      G.signedSum z i = (if b then (m_w : ℝ) * z_fp ^ 2 else 0) →
      G.denomSum z i = (if b then (m_w : ℝ) * z_fp ^ 2 else 0) →
      ol1Step g gL tau G (fun _ => 0) z i = if b then z_fp else 0 := by
    intro i b _ hS hD
    by_cases hb : b
    · rw [if_pos hb] at hS hD ⊢
      unfold ol1Step ol1Target
      rw [hS, hD]
      simpa using hfp
    · rw [if_neg hb] at hS hD ⊢
      unfold ol1Step ol1Target shrinkTau
      rw [hS, hD]
      have h0 : ((0 : ℝ) + g * 0) / (gL + |(0 : ℝ)| + g * 0) = 0 := by
        have : gL + |(0 : ℝ)| + g * 0 = gL := by simp
        rw [this]; simp
      rw [h0]
      split_ifs <;> linarith
  funext i
  by_cases hi0 : i.1 < P
  · set q_tgt : Fin P := ⟨i.1, hi0⟩
    have hin : G.incoming i =
        gridTerms m_w (minskyPcCoord P D) (minskyC0Coord P D) (predPcUsesC0 (D := D) prog q_tgt) ++
          gridTerms m_w (minskyPcCoord P D) (minskyC1Coord P D) (predPcUsesC1 (D := D) prog q_tgt) := by
      dsimp [G, compileMinskyHypergraph]
      rw [dif_pos hi0]
    obtain ⟨hS1, hD1⟩ := gridTerms_sums_at_onehot m_w (minskyPcCoord P D) (minskyC0Coord P D)
      (predPcUsesC0 (D := D) prog q_tgt) z z_fp hzfp q0 v0 hpc hc0_val
    obtain ⟨hS2, hD2⟩ := gridTerms_sums_at_onehot m_w (minskyPcCoord P D) (minskyC1Coord P D)
      (predPcUsesC1 (D := D) prog q_tgt) z z_fp hzfp q0 w0 hpc hc1_val
    have hpred_split :
        (if predPcUsesC0 (D := D) prog q_tgt q0 v0 then (m_w : ℝ) * z_fp ^ 2 else 0) +
          (if predPcUsesC1 (D := D) prog q_tgt q0 w0 then (m_w : ℝ) * z_fp ^ 2 else 0) =
        if i.1 = nxt.pc.1 then (m_w : ℝ) * z_fp ^ 2 else 0 := by
      have hqt : ∀ q : Fin P,
          (if decide (q = q_tgt) = true then (m_w : ℝ) * z_fp ^ 2 else 0) =
            if i.1 = q.1 then (m_w : ℝ) * z_fp ^ 2 else 0 := by
        intro q
        by_cases h : i.1 = q.1
        · have hd : decide (q = q_tgt) = true := decide_eq_true (Fin.ext h.symm)
          rw [if_pos hd, if_pos h]
        · have hd : ¬ (decide (q = q_tgt) = true) := by
            rw [decide_eq_true_eq]
            exact fun he => h (congrArg Fin.val he).symm
          rw [if_neg hd, if_neg h]
      have hpred_gen : ∀ ins : r59_MinskyInstr P,
          (if (match ins with
                | .halt => decide (q0 = q_tgt)
                | .inc _ qn => decide (qn = q_tgt)
                | .decJz false qnz qz => decide ((if 0 < v0.1 then qnz else qz) = q_tgt)
                | .decJz true _ _ => false) = true
            then (m_w : ℝ) * z_fp ^ 2 else 0) +
          (if (match ins with
                | .decJz true qnz qz => decide ((if 0 < w0.1 then qnz else qz) = q_tgt)
                | _ => false) = true
            then (m_w : ℝ) * z_fp ^ 2 else 0) =
          if i.1 = (match ins with
                | .halt => cfg
                | .inc false qn => ⟨qn, cfg.c0 + 1, cfg.c1⟩
                | .inc true qn => ⟨qn, cfg.c0, cfg.c1 + 1⟩
                | .decJz false qnz qz =>
                  if 0 < cfg.c0 then ⟨qnz, cfg.c0 - 1, cfg.c1⟩ else ⟨qz, 0, cfg.c1⟩
                | .decJz true qnz qz =>
                  if 0 < cfg.c1 then ⟨qnz, cfg.c0, cfg.c1 - 1⟩ else ⟨qz, cfg.c0, 0⟩).pc.1
            then (m_w : ℝ) * z_fp ^ 2 else 0 := by
        intro ins
        cases ins with
        | halt =>
          dsimp only [q0]
          rw [hqt cfg.pc, if_neg Bool.false_ne_true, add_zero]
        | inc c qn =>
          cases c <;> (dsimp only; rw [hqt qn, if_neg Bool.false_ne_true, add_zero])
        | decJz c qnz qz =>
          cases c
          · dsimp only [v0]
            rw [if_neg Bool.false_ne_true, add_zero]
            by_cases hpos : 0 < cfg.c0
            · simp only [if_pos hpos]; exact hqt qnz
            · simp only [if_neg hpos]; exact hqt qz
          · dsimp only [w0]
            rw [if_neg Bool.false_ne_true, zero_add]
            by_cases hpos : 0 < cfg.c1
            · simp only [if_pos hpos]; exact hqt qnz
            · simp only [if_neg hpos]; exact hqt qz
      exact hpred_gen (prog cfg.pc)
    have hS : G.signedSum z i = if i.1 = nxt.pc.1 then (m_w : ℝ) * z_fp ^ 2 else 0 := by
      unfold OneLawHypergraph.signedSum
      rw [hin, List.map_append, List.sum_append, hS1, hS2, hpred_split]
    have hD : G.denomSum z i = if i.1 = nxt.pc.1 then (m_w : ℝ) * z_fp ^ 2 else 0 := by
      unfold OneLawHypergraph.denomSum
      rw [hin, List.map_append, List.sum_append, hD1, hD2, hpred_split]
    rw [h_eval_step i (i.1 = nxt.pc.1) hS hD]
    dsimp [minskyEncode]
    rw [if_pos hi0]
  · by_cases hi1 : i.1 < P + (D + 1)
    · set v_tgt : Fin (D + 1) := ⟨i.1 - P, by omega⟩
      have hin : G.incoming i =
          gridTerms m_w (minskyPcCoord P D) (minskyC0Coord P D)
            (fun q v => decide (minskyNextC0 (prog q) v.1 = v_tgt.1)) := by
        dsimp [G, compileMinskyHypergraph]
        rw [dif_neg hi0, dif_pos hi1]
      obtain ⟨hS1, hD1⟩ := gridTerms_sums_at_onehot m_w (minskyPcCoord P D) (minskyC0Coord P D)
        (fun q v => decide (minskyNextC0 (prog q) v.1 = v_tgt.1)) z z_fp hzfp q0 v0 hpc hc0_val
      have hnext_c0 : minskyNextC0 (prog q0) v0.1 = nxt.c0 := by
        dsimp [nxt, r59_minskyStep, minskyNextC0, q0, v0]
        cases prog cfg.pc with
        | halt => rfl
        | inc c _ => cases c <;> rfl
        | decJz c _ _ =>
          cases c
          · by_cases hpos : 0 < cfg.c0
            · simp [hpos]
            · simp [hpos]; omega
          · by_cases hpos : 0 < cfg.c1 <;> simp [hpos]
      have hcond : (if decide (minskyNextC0 (prog q0) v0.1 = v_tgt.1) = true
          then (m_w : ℝ) * z_fp ^ 2 else 0) =
          if i.1 - P = nxt.c0 then (m_w : ℝ) * z_fp ^ 2 else 0 := by
        rw [hnext_c0]
        dsimp only [v_tgt]
        by_cases heq : i.1 - P = nxt.c0
        · have hd : decide (nxt.c0 = i.1 - P) = true := decide_eq_true heq.symm
          rw [if_pos hd, if_pos heq]
        · have hd : ¬ (decide (nxt.c0 = i.1 - P) = true) := by
            rw [decide_eq_true_eq]; exact Ne.symm heq
          rw [if_neg hd, if_neg heq]
      have hS : G.signedSum z i = if i.1 - P = nxt.c0 then (m_w : ℝ) * z_fp ^ 2 else 0 := by
        unfold OneLawHypergraph.signedSum; rw [hin, hS1, hcond]
      have hD : G.denomSum z i = if i.1 - P = nxt.c0 then (m_w : ℝ) * z_fp ^ 2 else 0 := by
        unfold OneLawHypergraph.denomSum; rw [hin, hD1, hcond]
      rw [h_eval_step i (i.1 - P = nxt.c0) hS hD]
      dsimp [minskyEncode]
      rw [if_neg hi0, if_pos hi1]
    · set w_tgt : Fin (D + 1) := ⟨i.1 - (P + (D + 1)), by omega⟩
      have hin : G.incoming i =
          gridTerms m_w (minskyPcCoord P D) (minskyC1Coord P D)
            (fun q w => decide (minskyNextC1 (prog q) w.1 = w_tgt.1)) := by
        dsimp [G, compileMinskyHypergraph]
        rw [dif_neg hi0, dif_neg hi1]
      obtain ⟨hS1, hD1⟩ := gridTerms_sums_at_onehot m_w (minskyPcCoord P D) (minskyC1Coord P D)
        (fun q w => decide (minskyNextC1 (prog q) w.1 = w_tgt.1)) z z_fp hzfp q0 w0 hpc hc1_val
      have hnext_c1 : minskyNextC1 (prog q0) w0.1 = nxt.c1 := by
        dsimp [nxt, r59_minskyStep, minskyNextC1, q0, w0]
        cases prog cfg.pc with
        | halt => rfl
        | inc c _ => cases c <;> rfl
        | decJz c _ _ =>
          cases c
          · by_cases hpos : 0 < cfg.c0 <;> simp [hpos]
          · by_cases hpos : 0 < cfg.c1
            · simp [hpos]
            · simp [hpos]; omega
      have hcond : (if decide (minskyNextC1 (prog q0) w0.1 = w_tgt.1) = true
          then (m_w : ℝ) * z_fp ^ 2 else 0) =
          if i.1 - (P + (D + 1)) = nxt.c1 then (m_w : ℝ) * z_fp ^ 2 else 0 := by
        rw [hnext_c1]
        dsimp only [w_tgt]
        by_cases heq : i.1 - (P + (D + 1)) = nxt.c1
        · have hd : decide (nxt.c1 = i.1 - (P + (D + 1))) = true := decide_eq_true heq.symm
          rw [if_pos hd, if_pos heq]
        · have hd : ¬ (decide (nxt.c1 = i.1 - (P + (D + 1))) = true) := by
            rw [decide_eq_true_eq]; exact Ne.symm heq
          rw [if_neg hd, if_neg heq]
      have hS : G.signedSum z i =
          if i.1 - (P + (D + 1)) = nxt.c1 then (m_w : ℝ) * z_fp ^ 2 else 0 := by
        unfold OneLawHypergraph.signedSum; rw [hin, hS1, hcond]
      have hD : G.denomSum z i =
          if i.1 - (P + (D + 1)) = nxt.c1 then (m_w : ℝ) * z_fp ^ 2 else 0 := by
        unfold OneLawHypergraph.denomSum; rw [hin, hD1, hcond]
      rw [h_eval_step i (i.1 - (P + (D + 1)) = nxt.c1) hS hD]
      dsimp [minskyEncode]
      rw [if_neg hi0, if_neg hi1]

/-- **`CTS_09` (End-to-End Physical Positive-Cone Arity-2 Hypergraph Compiler for Arbitrary 2-Counter Minsky Programs):**
For EVERY program size `P`, counter capacity `D`, multiplicity `m_w`, program `prog : Fin P → r59_MinskyInstr P`,
initial configuration `cfg0`, horizon `T`, and positive latch fixed point `z_fp > 0`:
1. `compileMinskyHypergraph P D m_w prog` uses **pure positive-cone (`e.sign = .pos`), dyadic (`arity = 2 ≤ 3`)
   hyperedges exclusively**;
2. Across every capacity-respecting horizon (`∀ t ≤ T, c0(t) ≤ D ∧ c1(t) ≤ D`), the physical
   hypergraph trajectory `ol1Iter` at `T(t) = t` (`1` hypergraph tick per instruction) equals
   `minskyEncode D z_fp (r59_minskyIter prog cfg0 t)` state-for-state and decodes identically via
   `minskyDecode` to `some (r59_minskyIter prog cfg0 t)`. -/
theorem cts09_end_to_end_physical_positive_cone_arity2_minsky_hypergraph_compiler
    {P : ℕ} (D m_w T : ℕ)
    (prog : Fin P → r59_MinskyInstr P) (cfg0 : r59_MinskyCfg P)
    (g gL tau z_fp : ℝ)
    (htau : 0 ≤ tau) (hzfp : 0 < z_fp)
    (hfp : shrinkTau tau ((g * ((m_w : ℝ) * z_fp ^ 2)) / (gL + g * ((m_w : ℝ) * z_fp ^ 2))) = z_fp)
    (hcap : ∀ t ≤ T, (r59_minskyIter prog cfg0 t).c0 ≤ D ∧ (r59_minskyIter prog cfg0 t).c1 ≤ D) :
    let G := compileMinskyHypergraph P D m_w prog
    (∀ i : Fin (P + (D + 1) + (D + 1)), ∀ e ∈ G.incoming i,
      e.sign = TermSign.pos ∧ e.factors.length = 2) ∧
    (∀ t ≤ T,
      ol1Iter g gL tau G (fun _ _ => 0) (minskyEncode D z_fp cfg0) t =
        minskyEncode D z_fp (r59_minskyIter prog cfg0 t) ∧
      minskyDecode P D (ol1Iter g gL tau G (fun _ _ => 0) (minskyEncode D z_fp cfg0) t) =
        some (r59_minskyIter prog cfg0 t)) := by
  dsimp only
  set G := compileMinskyHypergraph P D m_w prog
  have hwf : ∀ i : Fin (P + (D + 1) + (D + 1)), ∀ e ∈ G.incoming i,
      e.sign = TermSign.pos ∧ e.factors.length = 2 := by
    intro i e he
    dsimp [G, compileMinskyHypergraph] at he
    split_ifs at he with hi0 hi1
    · rcases List.mem_append.1 he with h1 | h2
      · exact gridTerms_sign_and_arity _ _ _ _ e h1
      · exact gridTerms_sign_and_arity _ _ _ _ e h2
    · exact gridTerms_sign_and_arity _ _ _ _ e he
    · exact gridTerms_sign_and_arity _ _ _ _ e he
  have htraj : ∀ t ≤ T,
      ol1Iter g gL tau G (fun _ _ => 0) (minskyEncode D z_fp cfg0) t =
        minskyEncode D z_fp (r59_minskyIter prog cfg0 t) := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      have ht_le : t ≤ T := Nat.le_of_succ_le ht
      obtain ⟨hc0_t, hc1_t⟩ := hcap t ht_le
      dsimp only [ol1Iter, r59_minskyIter]
      rw [ih ht_le]
      exact compileMinsky_step_commutes D m_w prog (r59_minskyIter prog cfg0 t)
        g gL tau z_fp htau hzfp.le hfp hc0_t hc1_t
  refine ⟨hwf, fun t ht => ⟨htraj t ht, ?_⟩⟩
  rw [htraj t ht]
  obtain ⟨hc0_t, hc1_t⟩ := hcap t ht
  exact minskyDecode_encode D z_fp hzfp (r59_minskyIter prog cfg0 t) hc0_t hc1_t

end Arche.Phase.CTS06_09_DeadzoneAndMinsky
