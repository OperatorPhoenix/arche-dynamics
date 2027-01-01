import Arche.Core
import Arche.Calculus.CausalEmergenceAndReadout
import Arche.Core.Async
import Arche.Phase.CTS01_05_PhaseAndQuorum
import Arche.Phase.CTS06_09_DeadzoneAndMinsky
import Arche.Phase.CTS10_12_CubicQuotientLatency

/-!
# Canonical Phase Emergence & Semiconjugacy Laws — Part 4 (`CTS_13`–`CTS_14`)

Pure-law (`0 sorry`, `0` warnings, standard axioms `[Classical.choice, Quot.sound, propext]` only)
resolutions of the remaining scope & physical-composition questions on redundant fiber behavioral
quotients and arbitrary-`f` native-arity Byzantine quorum machines:

1. **`CTS_13a` & `CTS_13b` (`§1` — Universal Canonical Fixed-Gain Obstruction Over Arbitrary
   Heterogeneous/Higher-Order/Shunt Wiring vs. Non-Canonical Escape & Arity-Compensated Prescribed
   Macro Realization With Exact Native `m ≤ 8` Budget `iff`):**
   - `cts13a_canonical_fixed_gain_all_state_fiber_quotient_impossibility_vs_noncanonical_escape`:
     at canonical gains `g = 11/32, g_L = 1/2` (`τ = 0`), proves via 1-variable rational pole
     continuation on `[0, 1)` + prime/`11`-adic divisibility that for **every** redundant fiber
     size `M ≥ 2` and **every** positive-cone hypergraph `G_micro` with non-empty edges (allowing
     arbitrary heterogeneous incoming rows, arbitrary unbounded higher-order arities `k ≥ 1`,
     arbitrary pure shunts `s_e = 0`, and arbitrary integer multiplicities), `tensorFiberAvg`
     **cannot** commute with `1` step of the unscaled unary wire; paired with an explicit
     non-canonical witness at `g = 8, g_L = 1, M = 2` where heterogeneous dyadic + pure-shunt
     wiring *does* achieve `(1 + 4Y)^2` pole cancellation and exact all-state commutation;
   - `cts13b_arity_compensated_tensor_lift_preserves_unscaled_macro_and_native_budget_iff`:
     constructs `compensatedTensorLiftHypergraph K M d_max hM G0` (`m_micro = M^(d_max - k_e) m_e`)
     so that at scaled micro-gain `g / M^d_max` (with unchanged `g_L, τ, r_0, u_0`),
     `tensorFiberAvg` is an **exact all-state, all-rate, all-threshold behavioral quotient of the
     unaltered prescribed macro-system `G0`** from `t = 0` across all `t : ℕ`, and characterizes
     exact native Tier-I resource legality (`1 ≤ k ≤ 3 ∧ m ≤ 8`) via `M^(d_max - k_e) m_e ≤ 8`.

2. **`CTS_14a` & `CTS_14b` (`§2` — Synchronous Equal-Depth Simultaneous Quorum Preservation vs.
   Asynchronous Relay-Hold Temporal-Skew Forgery, & Complete Composed Arbitrary-`f` Native
   Arity-`≤ 3`, Multiplicity-`≤ 8` Asynchronous Proposal-Commit BFT Machine):**
   - `cts14a_synchronous_balanced_tree_simultaneous_quorum_vs_async_relay_temporal_skew_forgery`:
     proves that under synchronous unit-rate (`r = 1`) execution on `grTree 3 8 L`, root output at
     `t_0 + (2L + 1)` depends exclusively on the single simultaneous leaf snapshot at `t_0` (so any
     time-varying leaf trajectory lacking a simultaneous quorum at every individual tick outputs `0`
     for all `t : ℕ`), whereas on the exact same `grTree 3 8 1` (`9` leaves: `6` honest + `3`
     traitors) and same rotating leaf trajectory (`≤ 2` honest leaves active at every tick),
     asynchronous relay holding stitches `t = 0, 1, 2` partial activity into a `> 3/5` root output;
   - `cts14b_composed_arbitrary_f_native_arity3_mult8_async_bft_relay_commit_machine`:
     constructs ONE complete physical hypergraph `bftNativeRelayCommitHypergraph 3 8 N (2f+1) L`
     for **arbitrary `N, f, L : ℕ`** (`2f + 1 ≤ N`, `2f + 1 ≤ 3^(L + 1)`, covering `q = 3, 5, 7, 11`
     and all odd quorum sizes) with explicit coordinate ownership `bftMachineOwner`, proving:
     *(i)* global native resource compliance (`Nodup`, `.pos`, `m ≤ 8`, `1 ≤ k ≤ 3`) at every
     proposal, leaf, relay, restorer, and commit coordinate;
     *(ii)* persistent seed proposals (`∈ [2/3, 1)` for all `t : ℕ`) and staged fair-asynchronous
     honest commit convergence (`∈ [2/3, 1)` hence `> 3/5`) for `Seed ⊆ Honest`, `2f + 1 ≤ |Seed|`
     (allowing `|Honest| = 2f + 1 + k` silent conflicting honest nodes) under arbitrary time-varying
     Byzantine overrides on all non-honest coordinates;
     *(iii)* all-time fixed-support split-minority forgery wall (`commit = 0` for all `t : ℕ` when
     `|ActiveHon| ≤ f`, `|Byz| ≤ f`, and resting honest relays, even under flickering traitors); and
     *(iv)* locally scoped `|Honest| ≤ 2f + 1` silent-honest + traitor-abstention converse (`= 0`
     for all `t : ℕ`) on the exact same composed graph.
-/

set_option autoImplicit false

namespace Arche.Phase.CTS13_14_ArityAndAsyncBFT

open Real
open Arche.Core
open Arche.Calculus.CausalEmergenceAndReadout
open Arche.Core.Async
open Arche.Phase.CTS01_05_PhaseAndQuorum
open Arche.Phase.CTS06_09_DeadzoneAndMinsky
open Arche.Phase.CTS10_12_CubicQuotientLatency

private lemma shrinkTau_zero_of_nonneg {v : ℝ} (hv : 0 ≤ v) : shrinkTau 0 v = v := by
  unfold shrinkTau
  split_ifs <;> linarith

private lemma shrinkTau_le_self_of_nonneg' {tau y : ℝ}
    (htau : 0 ≤ tau) (hy : 0 ≤ y) : shrinkTau tau y ≤ y := by
  unfold shrinkTau
  split_ifs <;> linarith

private lemma shrinkTau_nonneg_of_nonneg' {tau y : ℝ}
    (htau : 0 ≤ tau) (hy : 0 ≤ y) : 0 ≤ shrinkTau tau y := by
  unfold shrinkTau
  split_ifs <;> linarith

private lemma shrinkTau_lt_one_of_lt_one' {tau y : ℝ}
    (htau : 0 ≤ tau) (hy0 : 0 ≤ y) (hy1 : y < 1) : shrinkTau tau y < 1 := by
  have hle := shrinkTau_le_self_of_nonneg' htau hy0
  linarith

/-! ## §1. `CTS_13` — Universal Canonical Fixed-Gain Obstruction vs. Non-Canonical Escape & Arity-Compensated Prescribed-Macro Quotient -/

/-- Unscaled macro unary wire `0 → 1` of multiplicity `m_e` on `Fin (1 + 1)`. -/
def singleUnaryWire (m_e : ℕ) : OneLawHypergraph (1 + 1) :=
  ⟨fun k => if k.1 = 1 then [⟨.pos, m_e, [0]⟩] else []⟩

/-- All-`M` non-canonical (`g = M^2, g_L = 1`) heterogeneous dyadic + pure-shunt `M`-fiber hypergraph
achieving `(1 + M(M - 1)Y)` pole cancellation and exact all-state fiber-mean commutation. -/
def noncanonicalFixedGainEscapeGraph (M : ℕ) : OneLawHypergraph ((1 + 1) * M) :=
  let inSlots := (List.finRange M).map (tensorEmbed (1 + 1) M 0)
  let unaries (s : TermSign) : List (OneLawTerm ((1 + 1) * M)) :=
    inSlots.map fun a => ⟨s, 1, [a]⟩
  let dyads : List (OneLawTerm ((1 + 1) * M)) :=
    inSlots.flatMap fun a => inSlots.map fun b => ⟨.pos, M - 1, [a, b]⟩
  ⟨fun i =>
    if i.1 < M then
      []
    else if i.1 = M then
      unaries .pos ++ dyads
    else
      unaries .zero ++ dyads⟩

private def evalPolyR : List ℝ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => c + x * evalPolyR cs x

private def boundPolyR : List ℝ → ℝ
  | [] => 0
  | c :: cs => |c| + boundPolyR cs

private lemma boundPolyR_nonneg : ∀ cs : List ℝ, 0 ≤ boundPolyR cs
  | [] => le_rfl
  | c :: cs => add_nonneg (abs_nonneg c) (boundPolyR_nonneg cs)

private lemma abs_evalPolyR_le_on_unit : ∀ (cs : List ℝ) {y : ℝ},
    0 ≤ y → y ≤ 1 → |evalPolyR cs y| ≤ boundPolyR cs
  | [], _, _, _ => by simp [evalPolyR, boundPolyR]
  | c :: cs, y, hy0, hy1 => by
    dsimp [evalPolyR, boundPolyR]
    have hih := abs_evalPolyR_le_on_unit cs hy0 hy1
    have hmul : |y * evalPolyR cs y| ≤ 1 * boundPolyR cs := by
      rw [abs_mul, abs_of_nonneg hy0]
      exact mul_le_mul hy1 hih (abs_nonneg _) zero_le_one
    have htri := abs_add_le c (y * evalPolyR cs y)
    linarith

private lemma evalPolyR_zero_of_Ioo : ∀ (cs : List ℝ),
    (∀ y : ℝ, 0 < y → y < 1 → evalPolyR cs y = 0) →
    ∀ x : ℝ, evalPolyR cs x = 0
  | [], _ => fun _ => rfl
  | c :: cs, hzero => by
    have hc0 : c = 0 := by
      by_contra hne
      have hc_pos : 0 < |c| := abs_pos.2 hne
      obtain ⟨n, hn⟩ := exists_nat_gt (boundPolyR cs / |c|)
      set y : ℝ := 1 / ((n : ℝ) + 2)
      have hden_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hy_pos : 0 < y := by dsimp [y]; positivity
      have hy_lt1 : y < 1 := by
        dsimp [y]
        rw [div_lt_one hden_pos]
        have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      have hev := hzero y hy_pos hy_lt1
      dsimp [evalPolyR] at hev
      have heq : c = -(y * evalPolyR cs y) := by linarith
      have habs : |c| ≤ y * boundPolyR cs := by
        calc |c| = |-(y * evalPolyR cs y)| := by rw [heq]
          _ = y * |evalPolyR cs y| := by rw [abs_neg, abs_mul, abs_of_pos hy_pos]
          _ ≤ y * boundPolyR cs :=
            mul_le_mul_of_nonneg_left (abs_evalPolyR_le_on_unit cs hy_pos.le hy_lt1.le) hy_pos.le
      have hmul_le : |c| * ((n : ℝ) + 2) ≤ boundPolyR cs := by
        dsimp [y] at habs
        have h1 := mul_le_mul_of_nonneg_right habs hden_pos.le
        have hcancel : (1 / ((n : ℝ) + 2)) * boundPolyR cs * ((n : ℝ) + 2) = boundPolyR cs := by
          calc (1 / ((n : ℝ) + 2)) * boundPolyR cs * ((n : ℝ) + 2)
              = boundPolyR cs * ((1 / ((n : ℝ) + 2)) * ((n : ℝ) + 2)) := by ring
            _ = boundPolyR cs * 1 := by rw [one_div_mul_cancel hden_pos.ne']
            _ = boundPolyR cs := mul_one _
        linarith
      have hgt : boundPolyR cs < (n : ℝ) * |c| := (div_lt_iff₀ hc_pos).1 hn
      have hcomm : |c| * ((n : ℝ) + 2) = (n : ℝ) * |c| + 2 * |c| := by ring
      linarith
    have htail : ∀ y : ℝ, 0 < y → y < 1 → evalPolyR cs y = 0 := by
      intro y hy0 hy1
      have hev := hzero y hy0 hy1
      dsimp [evalPolyR] at hev
      rw [hc0, zero_add] at hev
      exact (mul_eq_zero.1 hev).resolve_left hy0.ne'
    intro x
    dsimp [evalPolyR]
    rw [hc0, evalPolyR_zero_of_Ioo cs htail x]
    ring

private def polyAddR : List ℝ → List ℝ → List ℝ
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: polyAddR as bs

private lemma evalPolyR_add : ∀ (p q : List ℝ) (x : ℝ),
    evalPolyR (polyAddR p q) x = evalPolyR p x + evalPolyR q x
  | [], q, x => by simp [polyAddR, evalPolyR]
  | a :: as, [], x => by simp [polyAddR, evalPolyR]
  | a :: as, b :: bs, x => by
    simp only [polyAddR, evalPolyR, evalPolyR_add as bs x]
    ring

private def polyScaleR (s : ℝ) : List ℝ → List ℝ
  | [] => []
  | a :: as => (s * a) :: polyScaleR s as

private lemma evalPolyR_scale (s : ℝ) : ∀ (p : List ℝ) (x : ℝ),
    evalPolyR (polyScaleR s p) x = s * evalPolyR p x
  | [], _ => by simp [polyScaleR, evalPolyR]
  | a :: as, x => by
    simp only [polyScaleR, evalPolyR, evalPolyR_scale s as x]
    ring

private def polyMulR : List ℝ → List ℝ → List ℝ
  | [], _ => []
  | a :: as, q => polyAddR (polyScaleR a q) (0 :: polyMulR as q)

private lemma evalPolyR_mul : ∀ (p q : List ℝ) (x : ℝ),
    evalPolyR (polyMulR p q) x = evalPolyR p x * evalPolyR q x
  | [], _, _ => by simp [polyMulR, evalPolyR]
  | a :: as, q, x => by
    simp only [polyMulR, evalPolyR_add, evalPolyR_scale, evalPolyR, evalPolyR_mul as q x]
    ring

private def polyProdList : List (List ℝ) → List ℝ
  | [] => [1]
  | p :: ps => polyMulR p (polyProdList ps)

private lemma evalPolyR_prodList : ∀ (ps : List (List ℝ)) (x : ℝ),
    evalPolyR (polyProdList ps) x = (ps.map fun p => evalPolyR p x).prod
  | [], _ => by simp [polyProdList, evalPolyR]
  | p :: ps, x => by
    simp [polyProdList, evalPolyR_mul, evalPolyR_prodList ps x]

private def polySumList : List (List ℝ) → List ℝ
  | [] => []
  | p :: ps => polyAddR p (polySumList ps)

private lemma evalPolyR_sumList : ∀ (ps : List (List ℝ)) (x : ℝ),
    evalPolyR (polySumList ps) x = (ps.map fun p => evalPolyR p x).sum
  | [], _ => by simp [polySumList, evalPolyR]
  | p :: ps, x => by
    simp [polySumList, evalPolyR_add, evalPolyR_sumList ps x]

private def evalPolyZ : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => (c : ℝ) + x * evalPolyZ cs x

private lemma evalPolyZ_toR : ∀ (cs : List ℤ) (x : ℝ),
    evalPolyR (cs.map fun c : ℤ => (c : ℝ)) x = evalPolyZ cs x
  | [], _ => rfl
  | c :: cs, x => by simp [evalPolyR, evalPolyZ, evalPolyZ_toR cs x]

private def polyAddZ : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: polyAddZ as bs

private lemma evalPolyZ_add : ∀ (p q : List ℤ) (x : ℝ),
    evalPolyZ (polyAddZ p q) x = evalPolyZ p x + evalPolyZ q x
  | [], q, x => by simp [polyAddZ, evalPolyZ]
  | a :: as, [], x => by simp [polyAddZ, evalPolyZ]
  | a :: as, b :: bs, x => by
    simp only [polyAddZ, evalPolyZ, evalPolyZ_add as bs x]
    push_cast
    ring

private def polySumListZ : List (List ℤ) → List ℤ
  | [] => []
  | p :: ps => polyAddZ p (polySumListZ ps)

private lemma evalPolyZ_sumList : ∀ (ps : List (List ℤ)) (x : ℝ),
    evalPolyZ (polySumListZ ps) x = (ps.map fun p => evalPolyZ p x).sum
  | [], _ => by simp [polySumListZ, evalPolyZ]
  | p :: ps, x => by
    simp [polySumListZ, evalPolyZ_add, evalPolyZ_sumList ps x]

private def monoShiftZ : ℕ → ℤ → List ℤ
  | 0, c => [c]
  | k + 1, c => 0 :: monoShiftZ k c

private lemma evalPolyZ_monoShift : ∀ (k : ℕ) (c : ℤ) (x : ℝ),
    evalPolyZ (monoShiftZ k c) x = (c : ℝ) * x ^ k
  | 0, c, _ => by simp [monoShiftZ, evalPolyZ]
  | k + 1, c, x => by
    simp only [monoShiftZ, evalPolyZ, evalPolyZ_monoShift k c x, pow_succ']
    ring

private def homPolyZ : List ℤ → ℤ → ℤ → ℤ
  | [], _, _ => 0
  | c :: cs, a, b => b * (c * b ^ cs.length) + a * homPolyZ cs a b

private lemma homPolyZ_spec : ∀ (qs : List ℤ) (a b : ℤ), (b : ℝ) ≠ 0 →
    ((b : ℝ) ^ qs.length) * evalPolyZ qs ((a : ℝ) / (b : ℝ)) = ((homPolyZ qs a b : ℤ) : ℝ)
  | [], _, _, _ => by simp [homPolyZ, evalPolyZ]
  | c :: cs, a, b, hb => by
    dsimp [homPolyZ, evalPolyZ]
    rw [pow_succ']
    have hmul :
        ((b : ℝ) * (b : ℝ) ^ cs.length) *
            ((c : ℝ) + ((a : ℝ) / (b : ℝ)) * evalPolyZ cs ((a : ℝ) / (b : ℝ))) =
          (b : ℝ) * ((c : ℝ) * (b : ℝ) ^ cs.length) +
            (a : ℝ) * (((b : ℝ) ^ cs.length) * evalPolyZ cs ((a : ℝ) / (b : ℝ))) := by
      calc ((b : ℝ) * (b : ℝ) ^ cs.length) *
            ((c : ℝ) + ((a : ℝ) / (b : ℝ)) * evalPolyZ cs ((a : ℝ) / (b : ℝ)))
          = (b : ℝ) * ((c : ℝ) * (b : ℝ) ^ cs.length) +
              ((b : ℝ) * ((a : ℝ) / (b : ℝ))) *
                (((b : ℝ) ^ cs.length) * evalPolyZ cs ((a : ℝ) / (b : ℝ))) := by ring
        _ = (b : ℝ) * ((c : ℝ) * (b : ℝ) ^ cs.length) +
              (a : ℝ) * (((b : ℝ) ^ cs.length) * evalPolyZ cs ((a : ℝ) / (b : ℝ))) := by
          rw [mul_div_cancel₀ (a : ℝ) hb]
    rw [hmul, homPolyZ_spec cs a b hb]
    push_cast
    ring

private lemma dvd_homPolyZ_of_dvd_a : ∀ (qs : List ℤ) (w b : ℤ),
    (b ^ qs.length) ∣ homPolyZ qs (b * w) b
  | [], _, _ => by simp [homPolyZ]
  | c :: cs, w, b => by
    dsimp [homPolyZ]
    rw [pow_succ']
    have h1 : (b * b ^ cs.length) ∣ b * (c * b ^ cs.length) := ⟨c, by ring⟩
    obtain ⟨k, hk⟩ := dvd_homPolyZ_of_dvd_a cs w b
    have h2 : (b * b ^ cs.length) ∣ (b * w) * homPolyZ cs (b * w) b := by
      rw [hk]
      exact ⟨w * k, by ring⟩
    exact dvd_add h1 h2

private lemma no_canonical_int_denominator_pole (M : ℕ) (hM : 2 ≤ M) (qs : List ℤ) :
    16 + 11 * ((-16 * (M : ℝ) / 11) * evalPolyZ qs (-16 * (M : ℝ) / 11)) ≠ 0 := by
  intro hzero
  have h1 : (1 : ℝ) = (M : ℝ) * evalPolyZ qs (-16 * (M : ℝ) / 11) := by linarith
  set a : ℤ := -16 * (M : ℤ)
  have ha_div : (-16 * (M : ℝ) / 11) = (a : ℝ) / ((11 : ℤ) : ℝ) := by
    dsimp [a]; push_cast; ring
  rw [ha_div] at h1
  have hmul := congrArg (fun v : ℝ => (((11 : ℤ) : ℝ) ^ qs.length) * v) h1
  have hspec := homPolyZ_spec qs a 11 (by norm_num)
  have hrhs :
      (((11 : ℤ) : ℝ) ^ qs.length) * ((M : ℝ) * evalPolyZ qs ((a : ℝ) / ((11 : ℤ) : ℝ))) =
        (((M : ℤ) * homPolyZ qs a 11 : ℤ) : ℝ) := by
    calc (((11 : ℤ) : ℝ) ^ qs.length) * ((M : ℝ) * evalPolyZ qs ((a : ℝ) / ((11 : ℤ) : ℝ)))
        = (M : ℝ) * ((((11 : ℤ) : ℝ) ^ qs.length) * evalPolyZ qs ((a : ℝ) / ((11 : ℤ) : ℝ))) := by ring
      _ = (M : ℝ) * ((homPolyZ qs a 11 : ℤ) : ℝ) := by rw [hspec]
      _ = (((M : ℤ) * homPolyZ qs a 11 : ℤ) : ℝ) := by push_cast; ring
  have hlhs : (((11 : ℤ) : ℝ) ^ qs.length) * 1 = (((11 : ℤ) ^ qs.length : ℤ) : ℝ) := by
    push_cast; ring
  rw [hlhs, hrhs] at hmul
  have hint : (11 : ℤ) ^ qs.length = (M : ℤ) * homPolyZ qs a 11 := by exact_mod_cast hmul
  by_cases h11 : 11 ∣ M
  · obtain ⟨q, rfl⟩ := h11
    have ha_eq : a = 11 * (-16 * (q : ℤ)) := by dsimp [a]; ring
    rw [ha_eq] at hint
    obtain ⟨k, hk⟩ := dvd_homPolyZ_of_dvd_a qs (-16 * (q : ℤ)) 11
    rw [hk] at hint
    have hpow_ne : (11 : ℤ) ^ qs.length ≠ 0 := pow_ne_zero _ (by decide)
    have hcancel : (1 : ℤ) = 11 * ((q : ℤ) * k) := by
      apply mul_left_cancel₀ hpow_ne
      calc (11 : ℤ) ^ qs.length * 1 = (11 : ℤ) ^ qs.length := mul_one _
        _ = ((11 * q : ℕ) : ℤ) * ((11 : ℤ) ^ qs.length * k) := hint
        _ = (11 : ℤ) ^ qs.length * (11 * ((q : ℤ) * k)) := by push_cast; ring
    have hmod := congrArg (· % 11) hcancel
    omega
  · set p := M.minFac
    have hp_prime : Nat.Prime p := Nat.minFac_prime (by omega)
    have hp_dvd_M : p ∣ M := Nat.minFac_dvd M
    have hp_dvd_int : (p : ℤ) ∣ ((11 ^ qs.length : ℕ) : ℤ) := by
      have hpz : ((11 ^ qs.length : ℕ) : ℤ) = (11 : ℤ) ^ qs.length := Nat.cast_pow 11 qs.length
      rw [hpz, hint]
      exact dvd_mul_of_dvd_left (Int.ofNat_dvd.2 hp_dvd_M) _
    have hp_dvd_pow : p ∣ 11 ^ qs.length := Int.ofNat_dvd.1 hp_dvd_int
    have hp_dvd_11 : p ∣ 11 := hp_prime.dvd_of_dvd_pow hp_dvd_pow
    have hp11 : p = 1 ∨ p = 11 := (Nat.dvd_prime (by decide)).1 hp_dvd_11
    rcases hp11 with hp1 | hp_eq11
    · exact hp_prime.ne_one hp1
    · rw [← hp_eq11] at h11
      exact h11 hp_dvd_M

private def allEqSlot {N : ℕ} (s0 : Fin N) : List (Fin N) → Bool
  | [] => true
  | j :: js => (j == s0) && allEqSlot s0 js

private lemma evalProd_singleSlotRay {N : ℕ} (s0 : Fin N) (y : ℝ) :
    ∀ (fs : List (Fin N)),
      (fs.map fun j => if j = s0 then y else 0).prod =
        if allEqSlot s0 fs then y ^ fs.length else 0
  | [] => by simp [allEqSlot]
  | j :: js => by
    simp only [List.map_cons, List.prod_cons, List.length_cons, allEqSlot,
      evalProd_singleSlotRay s0 y js]
    by_cases hj : j = s0
    · subst hj
      simp only [↓reduceIte, beq_self_eq_true, Bool.true_and]
      split_ifs
      · rw [pow_succ']
      · ring
    · have hbeq : (j == s0) = false := beq_false_of_ne hj
      rw [if_neg hj, hbeq]
      simp

private lemma list_map_mul_left_sum4 {β : Type*} (xs : List β) (c : ℝ) (f : β → ℝ) :
    (xs.map fun x => c * f x).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons _ _ ih' => simp only [List.map_cons, List.sum_cons, ih']; ring

private lemma list_flatMap_sum4 {α : Type*} (l : List α) (h : α → List ℝ) :
    (l.flatMap h).sum = (l.map fun a => (h a).sum).sum := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [List.flatMap_cons, List.sum_append, ih]

private lemma list_map_const_sum4 {α : Type*} (l : List α) (c : ℝ) :
    (l.map fun _ => c).sum = (l.length : ℝ) * c := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; push_cast; ring

private lemma partial_fraction_clear_denoms {α : Type*} [DecidableEq α]
    (l : List α) (hl : l.Nodup) (N D : α → ℝ) (hD : ∀ a ∈ l, D a ≠ 0) :
    ((l.map fun a => N a / D a).sum) * ((l.map D).prod) =
      (l.map fun a => N a * ((l.erase a).map D).prod).sum := by
  induction l with
  | nil => simp
  | cons a as ih =>
    obtain ⟨ha_not, has_nd⟩ := List.nodup_cons.1 hl
    have hDa : D a ≠ 0 := hD a List.mem_cons_self
    have hDas : ∀ x ∈ as, D x ≠ 0 := fun x hx => hD x (List.mem_cons_of_mem a hx)
    simp only [List.map_cons, List.sum_cons, List.prod_cons, add_mul]
    have h1 : (N a / D a) * (D a * (as.map D).prod) =
        N a * (((a :: as).erase a).map D).prod := by
      simp only [List.erase_cons_head]
      calc (N a / D a) * (D a * (as.map D).prod)
          = ((N a / D a) * D a) * (as.map D).prod := by ring
        _ = N a * (as.map D).prod := by rw [div_mul_cancel₀ _ hDa]
    have h2 : ((as.map fun x => N x / D x).sum) * (D a * (as.map D).prod) =
        D a * (((as.map fun x => N x / D x).sum) * (as.map D).prod) := by ring
    rw [h1, h2, ih has_nd hDas]
    congr 1
    rw [← list_map_mul_left_sum4 as (D a) (fun x => N x * ((as.erase x).map D).prod)]
    congr 1
    refine List.map_congr_left fun x hx => ?_
    have hne : x ≠ a := fun h => ha_not (h ▸ hx)
    have her : (a :: as).erase x = a :: as.erase x :=
      List.erase_cons_tail (by simp [beq_false_of_ne hne.symm])
    rw [her, List.map_cons, List.prod_cons]
    ring

/-- **`CTS_13a` (Universal Canonical Fixed-Gain Fiber-Quotient Obstruction vs. All-`M` Non-Canonical Escape):**
1. **Universal Canonical Fixed-Gain Impossibility (`g = 11/32, g_L = 1/2`):** For EVERY redundant
   fiber multiplicity `M ≥ 2` and EVERY positive-cone hypergraph `G_micro : OneLawHypergraph (2 * M)`
   with non-empty edges (`e.sign ≠ .neg ∧ 1 ≤ e.factors.length` — covering arbitrary heterogeneous
   incoming rows, arbitrary higher-order terms of any arity `k ≥ 1`, arbitrary pure shunts `s_e = 0`,
   and arbitrary integer multiplicities `e.mult ∈ ℕ`), `tensorFiberAvg 2 M` **cannot** commute on
   bounded micro-states `z ∈ [0, 1)^(2M)` with `1` step of the unscaled unary wire `singleUnaryWire 1`;
2. **All-`M` Non-Canonical Fixed-Gain Escape Family (`g = M^2, g_L = 1, ∀ M ≥ 2`):** By contrast, for
   EVERY `M ≥ 2` at `g = (M : ℝ)^2, g_L = 1`, `noncanonicalFixedGainEscapeGraph M` combines
   heterogeneous rows, dyadic (`k = 2, m_2 = M - 1`) terms, and pure shunts (`s_e = 0`) to cancel
   `(1 + M(M - 1)Y)` and commute **identically** with `singleUnaryWire 1` across ALL non-negative
   micro-states `z : Fin (2 * M) → ℝ` (`z ≥ 0`). -/
theorem cts13a_canonical_fixed_gain_all_state_fiber_quotient_impossibility_vs_noncanonical_escape
    (g gL : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2) :
    (∀ (M : ℕ), 2 ≤ M →
      ∀ (G_micro : OneLawHypergraph (2 * M)),
        (∀ i : Fin (2 * M), ∀ e ∈ G_micro.incoming i,
          e.sign ≠ TermSign.neg ∧ 1 ≤ e.factors.length) →
        ¬ (∀ z : Fin (2 * M) → ℝ, (∀ j, 0 ≤ z j ∧ z j < 1) →
            tensorFiberAvg 2 M (ol1Step g gL 0 G_micro (fun _ => 0) z) 1 =
              ol1Step g gL 0 (singleUnaryWire 1) (fun _ => 0) (tensorFiberAvg 2 M z) 1)) ∧
    (∀ (M : ℕ), 2 ≤ M →
      let G_esc := noncanonicalFixedGainEscapeGraph M
      let g_esc := (M : ℝ) * (M : ℝ)
      (∀ i : Fin (2 * M), ∀ e ∈ G_esc.incoming i,
        e.sign ≠ TermSign.neg ∧ 1 ≤ e.factors.length) ∧
      (∀ z : Fin (2 * M) → ℝ, (∀ j, 0 ≤ z j) →
        tensorFiberAvg 2 M (ol1Step g_esc 1 0 G_esc (fun _ => 0) z) 1 =
          ol1Step g_esc 1 0 (singleUnaryWire 1) (fun _ => 0) (tensorFiberAvg 2 M z) 1)) := by
  refine ⟨?_, ?_⟩
  · intro M hM G_micro hpos hcomm
    have hM1 : 1 ≤ M := by omega
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 (by omega)
    have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
    set s0 : Fin (2 * M) := tensorEmbed 2 M 0 ⟨0, hM1⟩
    let zRay : ℝ → Fin (2 * M) → ℝ := fun y j => if j = s0 then y else 0
    have hsum_s0 : ∀ y : ℝ,
        (((List.finRange M).map fun m : Fin M => zRay y (tensorEmbed 2 M 0 m)).sum) = y := by
      intro y
      have hmap_eq :
          ((List.finRange M).map fun m : Fin M => zRay y (tensorEmbed 2 M 0 m)) =
          ((List.finRange M).map fun m : Fin M => if m.1 = 0 then y else 0) := by
        refine List.map_congr_left fun m _ => ?_
        dsimp only [zRay]
        by_cases hm0 : m.1 = 0
        · have hm_eq : m = ⟨0, hM1⟩ := Fin.ext hm0
          subst hm_eq
          dsimp [s0]
          simp
        · have hne : tensorEmbed 2 M 0 m ≠ s0 := fun h => by
            have hv := congrArg Fin.val h
            dsimp [s0, tensorEmbed] at hv
            omega
          rw [if_neg hne, if_neg hm0]
      rw [hmap_eq]
      rcases M with _ | M'
      · omega
      · rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
        have hzero_tail :
            ((List.finRange M').map
              ((fun m : Fin (M' + 1) => if m.1 = 0 then y else 0) ∘ Fin.succ)).sum = 0 := by
          have hconst0 :
              ((List.finRange M').map
                ((fun m : Fin (M' + 1) => if m.1 = 0 then y else 0) ∘ Fin.succ)) =
              ((List.finRange M').map fun _ => (0 : ℝ)) := by
            refine List.map_congr_left fun m' _ => ?_
            dsimp [Function.comp_apply]
          rw [hconst0]
          induction (List.finRange M') with
          | nil => simp
          | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih, add_zero]
        rw [hzero_tail]
        simp
    have hmac_rhs : ∀ y : ℝ, 0 < y →
        ol1Step g gL 0 (singleUnaryWire 1) (fun _ => 0) (tensorFiberAvg 2 M (zRay y)) 1 =
          (11 * y) / (16 * (M : ℝ) + 11 * y) := by
      intro y hy
      have hphi0 : tensorFiberAvg 2 M (zRay y) 0 = y / (M : ℝ) := by
        dsimp [tensorFiberAvg]
        rw [hsum_s0 y]
      have hphi0_nn : 0 ≤ y / (M : ℝ) := div_nonneg hy.le hM_pos.le
      unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      dsimp [singleUnaryWire]
      simp only [List.map_cons, List.map_nil, OneLawTerm.evalProd,
        List.prod_cons, List.prod_nil, TermSign.toReal, one_mul, mul_one, Nat.cast_one,
        zero_add, add_zero, abs_zero, hphi0, abs_of_nonneg hphi0_nn]
      have harg_nn : 0 ≤ (g * (y / (M : ℝ))) / (gL + g * (y / (M : ℝ))) := by
        rw [hg, hgL]; positivity
      rw [shrinkTau_zero_of_nonneg harg_nn, hg, hgL]
      have hd1 : (1 : ℝ) / 2 + (11 / 32) * (y / (M : ℝ)) ≠ 0 := by positivity
      have hd2 : 16 * (M : ℝ) + 11 * y ≠ 0 := by positivity
      rw [div_eq_div_iff hd1 hd2]
      calc (11 / 32) * (y / (M : ℝ)) * (16 * (M : ℝ) + 11 * y)
          = (11 / 32) * ((y / (M : ℝ)) * (M : ℝ)) * 16 +
              (11 / 32) * (y / (M : ℝ)) * (11 * y) := by ring
        _ = 11 * y * (1 / 2 + (11 / 32) * (y / (M : ℝ))) := by
          rw [div_mul_cancel₀ y hM_ne]; ring
    let qsA : Fin M → List ℤ := fun m =>
      polySumListZ (((G_micro.incoming (tensorEmbed 2 M 1 m)).map fun e =>
        if allEqSlot s0 e.factors && (e.sign == TermSign.pos) then
          monoShiftZ (e.factors.length - 1) (e.mult : ℤ)
        else []))
    let qsB : Fin M → List ℤ := fun m =>
      polySumListZ (((G_micro.incoming (tensorEmbed 2 M 1 m)).map fun e =>
        if allEqSlot s0 e.factors then
          monoShiftZ (e.factors.length - 1) (e.mult : ℤ)
        else []))
    have hmicro_SD : ∀ (m : Fin M) (y : ℝ), 0 < y →
        G_micro.signedSum (zRay y) (tensorEmbed 2 M 1 m) = y * evalPolyZ (qsA m) y ∧
        G_micro.denomSum (zRay y) (tensorEmbed 2 M 1 m) = y * evalPolyZ (qsB m) y ∧
        0 ≤ y * evalPolyZ (qsA m) y ∧
        0 ≤ y * evalPolyZ (qsB m) y := by
      intro m y hy
      set idx := tensorEmbed 2 M 1 m
      have hS_eq : G_micro.signedSum (zRay y) idx = y * evalPolyZ (qsA m) y := by
        unfold OneLawHypergraph.signedSum
        dsimp [qsA]
        rw [evalPolyZ_sumList, List.map_map]
        have hpull :
            y * (((G_micro.incoming idx).map
              ((fun p => evalPolyZ p y) ∘ fun e : OneLawTerm (2 * M) =>
                if allEqSlot s0 e.factors && (e.sign == TermSign.pos) then
                  monoShiftZ (e.factors.length - 1) (e.mult : ℤ)
                else [])).sum) =
            (((G_micro.incoming idx).map fun e : OneLawTerm (2 * M) =>
              y * evalPolyZ (if allEqSlot s0 e.factors && (e.sign == TermSign.pos) then
                monoShiftZ (e.factors.length - 1) (e.mult : ℤ) else []) y).sum) := by
          induction (G_micro.incoming idx) with
          | nil => simp
          | cons _ _ ih => simp only [List.map_cons, List.sum_cons, Function.comp_apply, ← ih]; ring
        rw [hpull]
        congr 1
        refine List.map_congr_left fun e he => ?_
        obtain ⟨hnot_neg, hlen1⟩ := hpos idx e he
        unfold OneLawTerm.evalProd
        dsimp [zRay]
        rw [evalProd_singleSlotRay s0 y e.factors]
        by_cases hall : allEqSlot s0 e.factors = true
        · rw [if_pos hall]
          cases hs_c : e.sign
          · exact absurd hs_c hnot_neg
          · simp [hall, evalPolyZ, TermSign.toReal]
          · simp only [hall, Bool.true_and, beq_self_eq_true, ↓reduceIte,
              evalPolyZ_monoShift, TermSign.toReal, one_mul, Int.cast_natCast]
            have hk : e.factors.length = (e.factors.length - 1) + 1 := by omega
            conv_lhs => rw [hk, pow_succ']
            ring
        · have hall_f : allEqSlot s0 e.factors = false := Bool.eq_false_iff.2 hall
          simp [hall_f, evalPolyZ]
      have hD_eq : G_micro.denomSum (zRay y) idx = y * evalPolyZ (qsB m) y := by
        unfold OneLawHypergraph.denomSum
        dsimp [qsB]
        rw [evalPolyZ_sumList, List.map_map]
        have hpull :
            y * (((G_micro.incoming idx).map
              ((fun p => evalPolyZ p y) ∘ fun e : OneLawTerm (2 * M) =>
                if allEqSlot s0 e.factors then
                  monoShiftZ (e.factors.length - 1) (e.mult : ℤ)
                else [])).sum) =
            (((G_micro.incoming idx).map fun e : OneLawTerm (2 * M) =>
              y * evalPolyZ (if allEqSlot s0 e.factors then
                monoShiftZ (e.factors.length - 1) (e.mult : ℤ) else []) y).sum) := by
          induction (G_micro.incoming idx) with
          | nil => simp
          | cons _ _ ih => simp only [List.map_cons, List.sum_cons, Function.comp_apply, ← ih]; ring
        rw [hpull]
        congr 1
        refine List.map_congr_left fun e he => ?_
        obtain ⟨_, hlen1⟩ := hpos idx e he
        unfold OneLawTerm.evalProd
        dsimp [zRay]
        rw [evalProd_singleSlotRay s0 y e.factors]
        by_cases hall : allEqSlot s0 e.factors = true
        · rw [if_pos hall, if_pos hall, abs_of_nonneg (pow_nonneg hy.le _),
            evalPolyZ_monoShift, Int.cast_natCast]
          have hk : e.factors.length = (e.factors.length - 1) + 1 := by omega
          conv_lhs => rw [hk, pow_succ']
          ring
        · have hall_f : allEqSlot s0 e.factors = false := Bool.eq_false_iff.2 hall
          simp [hall_f, evalPolyZ]
      have hS_nn : 0 ≤ G_micro.signedSum (zRay y) idx := by
        unfold OneLawHypergraph.signedSum
        refine List.sum_nonneg fun v hv => ?_
        rcases List.mem_map.1 hv with ⟨e, he, rfl⟩
        obtain ⟨hnot_neg, _⟩ := hpos idx e he
        have hs_nn : 0 ≤ e.sign.toReal := by
          cases hs_c : e.sign
          · exact absurd hs_c hnot_neg
          · simp [TermSign.toReal]
          · simp [TermSign.toReal]
        have hp_nn : 0 ≤ e.evalProd (zRay y) := by
          unfold OneLawTerm.evalProd
          refine List.prod_nonneg fun w hw => ?_
          rcases List.mem_map.1 hw with ⟨j, _, rfl⟩
          dsimp [zRay]; split_ifs <;> linarith
        exact mul_nonneg (mul_nonneg hs_nn (Nat.cast_nonneg _)) hp_nn
      have hD_nn : 0 ≤ G_micro.denomSum (zRay y) idx := by
        unfold OneLawHypergraph.denomSum
        refine List.sum_nonneg fun v hv => ?_
        rcases List.mem_map.1 hv with ⟨e, _, rfl⟩
        exact mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
      exact ⟨hS_eq, hD_eq, hS_eq ▸ hS_nn, hD_eq ▸ hD_nn⟩
    let N_p : Fin M → List ℝ := fun m =>
      0 :: polyScaleR 11 ((qsA m).map fun c : ℤ => (c : ℝ))
    let D_p : Fin M → List ℝ := fun m =>
      polyAddR [16] (0 :: polyScaleR 11 ((qsB m).map fun c : ℤ => (c : ℝ)))
    have hev_N : ∀ (m : Fin M) (x : ℝ), evalPolyR (N_p m) x = 11 * (x * evalPolyZ (qsA m) x) := by
      intro m x
      simp only [N_p, evalPolyR, evalPolyR_scale, evalPolyZ_toR]
      ring
    have hev_D : ∀ (m : Fin M) (x : ℝ), evalPolyR (D_p m) x = 16 + 11 * (x * evalPolyZ (qsB m) x) := by
      intro m x
      simp only [D_p, evalPolyR_add, evalPolyR, evalPolyR_scale, evalPolyZ_toR]
      ring
    let lM := List.finRange M
    let S_num : List ℝ :=
      polySumList (lM.map fun m => polyMulR (N_p m) (polyProdList ((lM.erase m).map D_p)))
    let P_den : List ℝ := polyProdList (lM.map D_p)
    let DiffPoly : List ℝ :=
      polyAddR (polyMulR [16 * (M : ℝ), 11] S_num)
        (polyScaleR (-((M : ℝ) * 11)) (0 :: P_den))
    have hDiff_Ioo : ∀ y : ℝ, 0 < y → y < 1 → evalPolyR DiffPoly y = 0 := by
      intro y hy0 hy1
      have hbox : ∀ j : Fin (2 * M), 0 ≤ zRay y j ∧ zRay y j < 1 := by
        intro j; dsimp [zRay]; split_ifs <;> exact ⟨by linarith, by linarith⟩
      have heq_y := hcomm (zRay y) hbox
      rw [hmac_rhs y hy0] at heq_y
      have hstep_m : ∀ m : Fin M,
          ol1Step g gL 0 G_micro (fun _ => 0) (zRay y) (tensorEmbed 2 M 1 m) =
            evalPolyR (N_p m) y / evalPolyR (D_p m) y := by
        intro m
        obtain ⟨hS, hD, hS_nn, hD_nn⟩ := hmicro_SD m y hy0
        unfold ol1Step ol1Target
        simp only [zero_add, abs_zero, add_zero]
        rw [hS, hD, hev_N, hev_D]
        have harg_nn : 0 ≤ (g * (y * evalPolyZ (qsA m) y)) / (gL + g * (y * evalPolyZ (qsB m) y)) := by
          rw [hg, hgL]; exact div_nonneg (by positivity) (by positivity)
        rw [shrinkTau_zero_of_nonneg harg_nn, hg, hgL]
        have hd1 : (1 : ℝ) / 2 + (11 / 32) * (y * evalPolyZ (qsB m) y) ≠ 0 := by positivity
        have hd2 : 16 + 11 * (y * evalPolyZ (qsB m) y) ≠ 0 := by positivity
        rw [div_eq_div_iff hd1 hd2]
        ring
      have hD_ne : ∀ m ∈ lM, evalPolyR (D_p m) y ≠ 0 := by
        intro m _
        obtain ⟨_, _, _, hD_nn⟩ := hmicro_SD m y hy0
        rw [hev_D]
        linarith
      dsimp [tensorFiberAvg] at heq_y
      have hmap_step :
          ((lM.map fun m => ol1Step g gL 0 G_micro (fun _ => 0) (zRay y) (tensorEmbed 2 M 1 m)).sum) =
          ((lM.map fun m => evalPolyR (N_p m) y / evalPolyR (D_p m) y).sum) := by
        congr 1; exact List.map_congr_left fun m _ => hstep_m m
      rw [hmap_step] at heq_y
      have hden_rhs : 16 * (M : ℝ) + 11 * y ≠ 0 := by positivity
      rw [div_eq_div_iff hM_ne hden_rhs] at heq_y
      have hclear := partial_fraction_clear_denoms lM (List.nodup_finRange M)
        (fun m => evalPolyR (N_p m) y) (fun m => evalPolyR (D_p m) y) hD_ne
      have hev_P : evalPolyR P_den y = ((lM.map fun m => evalPolyR (D_p m) y).prod) := by
        dsimp [P_den]; rw [evalPolyR_prodList, List.map_map]; rfl
      have hev_S : evalPolyR S_num y =
          (lM.map fun m =>
            evalPolyR (N_p m) y * (((lM.erase m).map fun r => evalPolyR (D_p r) y).prod)).sum := by
        dsimp [S_num]
        rw [evalPolyR_sumList, List.map_map]
        congr 1
        refine List.map_congr_left fun m _ => ?_
        dsimp [Function.comp_apply]
        rw [evalPolyR_mul, evalPolyR_prodList, List.map_map]
        rfl
      have hmul_P := congrArg (fun v : ℝ => v * evalPolyR P_den y) heq_y
      have hlhs_P :
          (((lM.map fun m => evalPolyR (N_p m) y / evalPolyR (D_p m) y).sum) *
              (16 * (M : ℝ) + 11 * y)) * evalPolyR P_den y =
            (16 * (M : ℝ) + 11 * y) * evalPolyR S_num y := by
        rw [hev_P]
        calc (((lM.map fun m => evalPolyR (N_p m) y / evalPolyR (D_p m) y).sum) *
                (16 * (M : ℝ) + 11 * y)) *
              ((lM.map fun m => evalPolyR (D_p m) y).prod)
            = (16 * (M : ℝ) + 11 * y) *
                (((lM.map fun m => evalPolyR (N_p m) y / evalPolyR (D_p m) y).sum) *
                  ((lM.map fun m => evalPolyR (D_p m) y).prod)) := by ring
          _ = (16 * (M : ℝ) + 11 * y) * evalPolyR S_num y := by rw [hclear, ← hev_S]
      rw [hlhs_P] at hmul_P
      dsimp [DiffPoly]
      rw [evalPolyR_add, evalPolyR_mul, evalPolyR_scale]
      dsimp [evalPolyR]
      linarith
    set yStar : ℝ := -16 * (M : ℝ) / 11
    have hDiff_star := evalPolyR_zero_of_Ioo DiffPoly hDiff_Ioo yStar
    dsimp [DiffPoly] at hDiff_star
    rw [evalPolyR_add, evalPolyR_mul, evalPolyR_scale] at hDiff_star
    dsimp [evalPolyR] at hDiff_star
    have hfac0 : 16 * (M : ℝ) + yStar * (11 + yStar * 0) = 0 := by dsimp [yStar]; ring
    rw [hfac0, zero_mul, zero_add] at hDiff_star
    have hyStar_ne : yStar ≠ 0 := by
      dsimp [yStar]; exact div_ne_zero (mul_ne_zero (by norm_num) hM_ne) (by norm_num)
    have hP_zero : evalPolyR P_den yStar = 0 := by
      have h1 : ((M : ℝ) * 11) * (yStar * evalPolyR P_den yStar) = 0 := by linarith
      have h2 : (M : ℝ) * 11 ≠ 0 := mul_ne_zero hM_ne (by norm_num)
      exact (mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left h2)).resolve_left hyStar_ne
    dsimp [P_den] at hP_zero
    rw [evalPolyR_prodList, List.map_map] at hP_zero
    rcases List.mem_map.1 (List.prod_eq_zero_iff.1 hP_zero) with ⟨m0, _, hvm0⟩
    dsimp [Function.comp_apply] at hvm0
    rw [hev_D m0 yStar] at hvm0
    exact no_canonical_int_denominator_pole M hM (qsB m0) hvm0
  · intro M hM
    dsimp only
    set G_esc : OneLawHypergraph (2 * M) := noncanonicalFixedGainEscapeGraph M
    set g_esc : ℝ := (M : ℝ) * (M : ℝ)
    refine ⟨?_, ?_⟩
    · intro i e he
      dsimp [G_esc, noncanonicalFixedGainEscapeGraph] at he
      split_ifs at he
      · simp at he
      · rcases List.mem_append.1 he with hu | hd
        · rcases List.mem_map.1 hu with ⟨a, _, rfl⟩
          simp
        · rcases List.mem_flatMap.1 hd with ⟨a, _, hdb⟩
          rcases List.mem_map.1 hdb with ⟨b, _, rfl⟩
          simp
      · rcases List.mem_append.1 he with hu | hd
        · rcases List.mem_map.1 hu with ⟨a, _, rfl⟩
          simp
        · rcases List.mem_flatMap.1 hd with ⟨a, _, hdb⟩
          rcases List.mem_map.1 hdb with ⟨b, _, rfl⟩
          simp
    · intro z hz
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 (by omega)
      have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
      have hgesc_pos : 0 < g_esc := mul_pos hM_pos hM_pos
      set inSlots : List (Fin (2 * M)) := (List.finRange M).map (tensorEmbed 2 M 0)
      set Y : ℝ := (inSlots.map z).sum
      set cR : ℝ := ((M - 1 : ℕ) : ℝ)
      have hcR_eq : cR = (M : ℝ) - 1 := by
        dsimp [cR]; rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hcR_nn : 0 ≤ cR := Nat.cast_nonneg _
      have hY_nn : 0 ≤ Y := List.sum_nonneg fun v hv => by
        rcases List.mem_map.1 hv with ⟨a, _, rfl⟩; exact hz a
      let unaries (s : TermSign) : List (OneLawTerm (2 * M)) :=
        inSlots.map fun a => ⟨s, 1, [a]⟩
      let dyads : List (OneLawTerm (2 * M)) :=
        inSlots.flatMap fun a => inSlots.map fun b => ⟨.pos, M - 1, [a, b]⟩
      have hun_pos_S :
          ((unaries .pos).map fun e => e.sign.toReal * (e.mult : ℝ) * e.evalProd z).sum = Y := by
        dsimp [unaries, Y]
        rw [List.map_map]
        congr 1
        refine List.map_congr_left fun a _ => ?_
        dsimp [Function.comp_apply, OneLawTerm.evalProd, TermSign.toReal]
        ring
      have hun_zero_S :
          ((unaries .zero).map fun e => e.sign.toReal * (e.mult : ℝ) * e.evalProd z).sum = 0 := by
        dsimp [unaries]
        rw [List.map_map]
        have h0 : (inSlots.map (((fun e : OneLawTerm (2 * M) =>
            e.sign.toReal * (e.mult : ℝ) * e.evalProd z) ∘ fun a => ⟨.zero, 1, [a]⟩))) =
            inSlots.map (fun _ => (0 : ℝ)) :=
          List.map_congr_left fun a _ => by
            dsimp [Function.comp_apply, OneLawTerm.evalProd, TermSign.toReal]; ring
        rw [h0, list_map_const_sum4, mul_zero]
      have hun_D : ∀ s : TermSign,
          ((unaries s).map fun e => (e.mult : ℝ) * |e.evalProd z|).sum = Y := by
        intro s
        dsimp [unaries, Y]
        rw [List.map_map]
        congr 1
        refine List.map_congr_left fun a _ => ?_
        dsimp [Function.comp_apply, OneLawTerm.evalProd]
        rw [mul_one, Nat.cast_one, one_mul, abs_of_nonneg (hz a)]
      have hdyad_S :
          (dyads.map fun e => e.sign.toReal * (e.mult : ℝ) * e.evalProd z).sum = cR * Y ^ 2 := by
        dsimp [dyads]
        rw [List.map_flatMap, list_flatMap_sum4]
        have hinner : ∀ a : Fin (2 * M),
            (((inSlots.map fun b => (⟨.pos, M - 1, [a, b]⟩ : OneLawTerm (2 * M)))).map
              fun e => e.sign.toReal * (e.mult : ℝ) * e.evalProd z).sum =
            (cR * Y) * z a := by
          intro a
          rw [List.map_map]
          have h1 : (inSlots.map (((fun e : OneLawTerm (2 * M) =>
              e.sign.toReal * (e.mult : ℝ) * e.evalProd z) ∘
              fun b => ⟨.pos, M - 1, [a, b]⟩))) =
              (inSlots.map fun b => (cR * z a) * z b) :=
            List.map_congr_left fun b _ => by
              dsimp [Function.comp_apply, OneLawTerm.evalProd, TermSign.toReal, cR]; ring
          rw [h1, list_map_mul_left_sum4]
          dsimp [Y]; ring
        have hmap_a : (inSlots.map fun a =>
            (((inSlots.map fun b => (⟨.pos, M - 1, [a, b]⟩ : OneLawTerm (2 * M)))).map
              fun e => e.sign.toReal * (e.mult : ℝ) * e.evalProd z).sum) =
            (inSlots.map fun a => (cR * Y) * z a) :=
          List.map_congr_left fun a _ => hinner a
        rw [hmap_a, list_map_mul_left_sum4]
        dsimp [Y]; ring
      have hdyad_D :
          (dyads.map fun e => (e.mult : ℝ) * |e.evalProd z|).sum = cR * Y ^ 2 := by
        have heq_d : (dyads.map fun e => (e.mult : ℝ) * |e.evalProd z|) =
            (dyads.map fun e => e.sign.toReal * (e.mult : ℝ) * e.evalProd z) := by
          refine List.map_congr_left fun e he => ?_
          dsimp [dyads] at he
          rcases List.mem_flatMap.1 he with ⟨a, _, hdb⟩
          rcases List.mem_map.1 hdb with ⟨b, _, rfl⟩
          dsimp [OneLawTerm.evalProd, TermSign.toReal]
          have hprod_nn : 0 ≤ z a * (z b * 1) := mul_nonneg (hz a) (by have := hz b; linarith)
          rw [abs_of_nonneg hprod_nn, one_mul]
        rw [heq_d, hdyad_S]
      set D_esc : ℝ := 1 + g_esc * (Y + cR * Y ^ 2)
      have hDesc_pos : 0 < D_esc := by dsimp [D_esc]; positivity
      have hDesc_ne : D_esc ≠ 0 := hDesc_pos.ne'
      have hslot_step : ∀ m : Fin M,
          ol1Step g_esc 1 0 G_esc (fun _ => 0) z (tensorEmbed 2 M 1 m) =
            if m.1 = 0 then (g_esc * (Y + cR * Y ^ 2)) / D_esc
            else (g_esc * (cR * Y ^ 2)) / D_esc := by
        intro m
        have hnot_lt : ¬ (tensorEmbed 2 M 1 m).1 < M := by dsimp [tensorEmbed]; omega
        by_cases hm0 : m.1 = 0
        · have heq_M : (tensorEmbed 2 M 1 m).1 = M := by dsimp [tensorEmbed]; omega
          have hin_m : G_esc.incoming (tensorEmbed 2 M 1 m) = unaries .pos ++ dyads := by
            dsimp [G_esc, noncanonicalFixedGainEscapeGraph]
            rw [if_neg hnot_lt, if_pos heq_M]
          rw [if_pos hm0]
          unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
          rw [hin_m, List.map_append, List.sum_append, List.map_append, List.sum_append,
            hun_pos_S, hdyad_S, hun_D .pos, hdyad_D]
          simp only [zero_add, add_zero, abs_zero]
          have harg : 0 ≤ (g_esc * (Y + cR * Y ^ 2)) / (1 + g_esc * (Y + cR * Y ^ 2)) := by
            positivity
          rw [shrinkTau_zero_of_nonneg harg]
        · have hne_M : (tensorEmbed 2 M 1 m).1 ≠ M := by dsimp [tensorEmbed]; omega
          have hin_m : G_esc.incoming (tensorEmbed 2 M 1 m) = unaries .zero ++ dyads := by
            dsimp [G_esc, noncanonicalFixedGainEscapeGraph]
            rw [if_neg hnot_lt, if_neg hne_M]
          rw [if_neg hm0]
          unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
          rw [hin_m, List.map_append, List.sum_append, List.map_append, List.sum_append,
            hun_zero_S, hdyad_S, hun_D .zero, hdyad_D]
          simp only [zero_add, add_zero, abs_zero]
          have harg : 0 ≤ (g_esc * (cR * Y ^ 2)) / (1 + g_esc * (Y + cR * Y ^ 2)) := by
            positivity
          rw [shrinkTau_zero_of_nonneg harg]
      have hphi_0 : tensorFiberAvg 2 M z 0 = Y / (M : ℝ) := by
        dsimp [tensorFiberAvg, Y, inSlots]
        rw [List.map_map]; rfl
      have hphi0_nn : 0 ≤ Y / (M : ℝ) := div_nonneg hY_nn hM_pos.le
      have hst_mac : ol1Step g_esc 1 0 (singleUnaryWire 1) (fun _ => 0) (tensorFiberAvg 2 M z) 1 =
          (g_esc * (Y / (M : ℝ))) / (1 + g_esc * (Y / (M : ℝ))) := by
        unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
        dsimp [singleUnaryWire]
        simp only [List.map_cons, List.map_nil, OneLawTerm.evalProd,
          List.prod_cons, List.prod_nil, TermSign.toReal, one_mul, mul_one, Nat.cast_one,
          zero_add, add_zero, abs_zero, hphi_0, abs_of_nonneg hphi0_nn]
        have harg : 0 ≤ (g_esc * (Y / (M : ℝ))) / (1 + g_esc * (Y / (M : ℝ))) := by positivity
        rw [shrinkTau_zero_of_nonneg harg]
      rw [hst_mac]
      -- Evaluate `tensorFiberAvg 2 M (ol1Step ...) 1` by splitting `M = M' + 1`
      have hsum_slots :
          (((List.finRange M).map fun m : Fin M =>
            ol1Step g_esc 1 0 G_esc (fun _ => 0) z (tensorEmbed 2 M 1 m)).sum) =
          (g_esc * (Y + cR * Y ^ 2)) / D_esc + cR * ((g_esc * (cR * Y ^ 2)) / D_esc) := by
        have hmap_s :
            ((List.finRange M).map fun m : Fin M =>
              ol1Step g_esc 1 0 G_esc (fun _ => 0) z (tensorEmbed 2 M 1 m)) =
            ((List.finRange M).map fun m : Fin M =>
              if m.1 = 0 then (g_esc * (Y + cR * Y ^ 2)) / D_esc
              else (g_esc * (cR * Y ^ 2)) / D_esc) :=
          List.map_congr_left fun m _ => hslot_step m
        rw [hmap_s]
        rcases M with _ | M'
        · omega
        · rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
          have hhead : ((0 : Fin (M' + 1)).1 = 0) := rfl
          rw [if_pos hhead]
          have htail :
              ((List.finRange M').map
                ((fun m : Fin (M' + 1) =>
                  if m.1 = 0 then (g_esc * (Y + cR * Y ^ 2)) / D_esc
                  else (g_esc * (cR * Y ^ 2)) / D_esc) ∘ Fin.succ)) =
              ((List.finRange M').map fun _ => (g_esc * (cR * Y ^ 2)) / D_esc) :=
            List.map_congr_left fun m' _ => by dsimp [Function.comp_apply]
          rw [htail, list_map_const_sum4, List.length_finRange]
          have hM'_cR : (M' : ℝ) = cR := by
            rw [hcR_eq]; push_cast; ring
          rw [hM'_cR]
      dsimp [tensorFiberAvg]
      rw [hsum_slots]
      have hd_mac : 1 + g_esc * (Y / (M : ℝ)) ≠ 0 := by positivity
      have hcomb_lhs :
          ((g_esc * (Y + cR * Y ^ 2)) / D_esc + cR * ((g_esc * (cR * Y ^ 2)) / D_esc)) / (M : ℝ) =
          (g_esc * (Y + cR * Y ^ 2) + cR * (g_esc * (cR * Y ^ 2))) / (D_esc * (M : ℝ)) := by
        rw [← mul_div_assoc cR, ← add_div, div_div]
      rw [hcomb_lhs, div_eq_div_iff (mul_ne_zero hDesc_ne hM_ne) hd_mac]
      dsimp [D_esc, g_esc]
      rw [hcR_eq]
      have hYM : ((M : ℝ) * (M : ℝ)) * (Y / (M : ℝ)) = (M : ℝ) * Y := by
        calc ((M : ℝ) * (M : ℝ)) * (Y / (M : ℝ))
            = (M : ℝ) * ((Y / (M : ℝ)) * (M : ℝ)) := by ring
          _ = (M : ℝ) * Y := by rw [div_mul_cancel₀ Y hM_ne]
      rw [hYM]
      ring

/-- Arity-precompensated macro hypergraph (`e.mult ↦ M^(d_max - e.factors.length) * e.mult`). -/
def preCompensateMacro (K M d_max : ℕ) (G0 : OneLawHypergraph K) : OneLawHypergraph K :=
  ⟨fun k =>
    (G0.incoming k).map fun e =>
      ⟨e.sign, M ^ (d_max - e.factors.length) * e.mult, e.factors⟩⟩

/-- Arity-compensated complete cross-fiber tensor lift onto `Fin (K * M)` whose fiber average
reproduces the **unaltered** prescribed macro-system `G0` at micro-gain `g / M^d_max`. -/
def compensatedTensorLiftHypergraph (K M d_max : ℕ) (hM : 1 ≤ M) (G0 : OneLawHypergraph K) :
    OneLawHypergraph (K * M) :=
  tensorLiftHypergraph K M hM (preCompensateMacro K M d_max G0)

private lemma const_mem_expandFactorChoices {K M : ℕ} (m0 : Fin M) :
    ∀ (fs : List (Fin K)),
      (fs.map fun k => tensorEmbed K M k m0) ∈ expandFactorChoices K M fs
  | [] => by simp [expandFactorChoices]
  | k :: ks => by
    simp only [expandFactorChoices, List.map_cons, List.mem_flatMap, List.mem_map]
    exact ⟨m0, List.mem_finRange m0, ks.map fun k' => tensorEmbed K M k' m0,
      const_mem_expandFactorChoices m0 ks, rfl⟩

/-- **`CTS_13b` (Arity-Compensated Tensor Lift Preserves Unscaled Prescribed Macro-System & Native Budget `iff`):**
For EVERY positive-cone macro hypergraph `G0 : OneLawHypergraph K` with arities `1 ≤ k_e ≤ d_max`
and EVERY fiber multiplicity `M ≥ 1`:
1. **Exact Native Resource Feasibility `iff`:** Every micro-edge of `G_comp = compensatedTensorLiftHypergraph K M d_max hM G0`
   satisfies the native Tier-I budget (`1 ≤ k_{e'} ≤ 3 ∧ m_{e'} ≤ 8`) **if and only if** every macro-edge
   `e` of `G0` satisfies `1 ≤ k_e ≤ 3 ∧ M^(d_max - k_e) * m_e ≤ 8` (witnessed by `(M=2, d_max=3, k=1, m=2) ↦ 8 ≤ 8`
   feasible vs. `(M=4, d_max=3, k=1, m=1) ↦ 16 > 8` exceeding the native single-tuple budget);
2. **Exact All-State Multi-Rate Behavioral Quotient of Unscaled `G0`:** At micro-gain `g / M^d_max`
   (with unchanged `g_L, τ, r_0, u_0`), linear fiber averaging `tensorFiberAvg K M` commutes from
   `t = 0` across all `t : ℕ` with the **unaltered prescribed macro-system `G0`**. -/
theorem cts13b_arity_compensated_tensor_lift_preserves_unscaled_macro_and_native_budget_iff
    {K M : ℕ} (d_max : ℕ) (hM : 1 ≤ M) (G0 : OneLawHypergraph K)
    (hpos : ∀ k : Fin K, ∀ e ∈ G0.incoming k,
      e.sign ≠ TermSign.neg ∧ 1 ≤ e.factors.length ∧ e.factors.length ≤ d_max)
    (g gL tau : ℝ) (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau)
    (r0 : Fin K → ℝ) (hr0 : ∀ k, 0 ≤ r0 k) (hr1 : ∀ k, r0 k ≤ 1)
    (u0 : ℕ → Fin K → ℝ) (hu0 : ∀ t k, 0 ≤ u0 t k) :
    let G_comp := compensatedTensorLiftHypergraph K M d_max hM G0
    let pi := tensorProj K M hM
    let phi := tensorFiberAvg K M
    (2 ^ (3 - 1) * 2 ≤ 8 ∧ ¬ (4 ^ (3 - 1) * 1 ≤ 8)) ∧
    ((∀ i : Fin (K * M), ∀ e' ∈ G_comp.incoming i,
        1 ≤ e'.factors.length ∧ e'.factors.length ≤ 3 ∧ e'.mult ≤ 8) ↔
      (∀ k : Fin K, ∀ e ∈ G0.incoming k,
        1 ≤ e.factors.length ∧ e.factors.length ≤ 3 ∧
          M ^ (d_max - e.factors.length) * e.mult ≤ 8)) ∧
    (∀ zA0 : Fin (K * M) → ℝ, (∀ i, 0 ≤ zA0 i) →
      ∀ (t : ℕ) (k : Fin K),
        phi (ol1LeakyIter (g / ((M : ℝ) ^ d_max)) gL tau G_comp
          (r0 ∘ pi) (fun s => u0 s ∘ pi) zA0 t) k =
          ol1LeakyIter g gL tau G0 r0 u0 (phi zA0) t k) := by
  dsimp only
  set G_pre := preCompensateMacro K M d_max G0
  set G_comp := compensatedTensorLiftHypergraph K M d_max hM G0
  set pi := tensorProj K M hM
  set phi := tensorFiberAvg K M
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 (by omega)
  have hMd_pos : (0 : ℝ) < (M : ℝ) ^ d_max := pow_pos hM_pos d_max
  have hMd_ne : (M : ℝ) ^ d_max ≠ 0 := hMd_pos.ne'
  have hg_micro : 0 < g / ((M : ℝ) ^ d_max) := div_pos hg hMd_pos
  have hpos_pre : ∀ k : Fin K, ∀ e_p ∈ G_pre.incoming k, e_p.sign ≠ TermSign.neg := by
    intro k e_p hep
    dsimp [G_pre, preCompensateMacro] at hep
    rcases List.mem_map.1 hep with ⟨e, he, rfl⟩
    exact (hpos k e he).1
  obtain ⟨hpi_emb, hmeta_pre, hquot_pre⟩ :=
    cts11c_complete_tensor_fiber_lift_exact_all_state_multirate_behavioral_quotient
      hM G_pre hpos_pre (g / ((M : ℝ) ^ d_max)) gL tau hg_micro hgL htau r0 hr0 hr1 u0 hu0
  refine ⟨⟨by decide, by decide⟩, ?_, ?_⟩
  · constructor
    · intro hmicro k e he
      set m0 : Fin M := ⟨0, by omega⟩
      set i0 : Fin (K * M) := tensorEmbed K M k m0
      have hpi0 : pi i0 = k := hpi_emb k m0
      let e_pre : OneLawTerm K :=
        ⟨e.sign, M ^ (d_max - e.factors.length) * e.mult, e.factors⟩
      have he_pre : e_pre ∈ G_pre.incoming (pi i0) := by
        rw [hpi0]
        dsimp [G_pre, preCompensateMacro]
        exact List.mem_map.2 ⟨e, he, rfl⟩
      let facs0 := e.factors.map fun k' => tensorEmbed K M k' m0
      have hfacs0 : facs0 ∈ expandFactorChoices K M e_pre.factors :=
        const_mem_expandFactorChoices m0 e.factors
      let e' : OneLawTerm (K * M) := ⟨e_pre.sign, e_pre.mult, facs0⟩
      have he' : e' ∈ G_comp.incoming i0 := by
        dsimp [G_comp, compensatedTensorLiftHypergraph, tensorLiftHypergraph]
        exact List.mem_flatMap.2 ⟨e_pre, he_pre, List.mem_map.2 ⟨facs0, hfacs0, rfl⟩⟩
      obtain ⟨hl1, hl3, hm8⟩ := hmicro i0 e' he'
      have hlen_eq : e'.factors.length = e.factors.length := by
        dsimp [e', facs0]; rw [List.length_map]
      rw [hlen_eq] at hl1 hl3
      exact ⟨hl1, hl3, hm8⟩
    · intro hmacro i e' he'
      obtain ⟨e_pre, he_pre, _, hmult_eq, hlen_eq⟩ := hmeta_pre i e' he'
      dsimp [G_pre, preCompensateMacro] at he_pre
      rcases List.mem_map.1 he_pre with ⟨e, he, rfl⟩
      obtain ⟨hl1, hl3, hm8⟩ := hmacro (pi i) e he
      rw [hlen_eq, hmult_eq]
      exact ⟨hl1, hl3, hm8⟩
  · intro zA0 hz0 t k
    have hq_t :
        phi (ol1LeakyIter (g / ((M : ℝ) ^ d_max)) gL tau G_comp
          (r0 ∘ pi) (fun s => u0 s ∘ pi) zA0 t) k =
          ol1LeakyIter (g / ((M : ℝ) ^ d_max)) gL tau
            (scaleMacroByArity K M G_pre) r0 u0 (phi zA0) t k :=
      hquot_pre zA0 hz0 t k
    rw [hq_t]
    -- Show `ol1LeakyIter (g / M^d_max) gL tau (scaleMacroByArity K M G_pre)` equals `ol1LeakyIter g gL tau G0`
    suffices hiter_eq : ∀ s : ℕ,
        ol1LeakyIter (g / ((M : ℝ) ^ d_max)) gL tau (scaleMacroByArity K M G_pre) r0 u0 (phi zA0) s =
          ol1LeakyIter g gL tau G0 r0 u0 (phi zA0) s by
      rw [hiter_eq t]
    intro s; induction s with
    | zero => rfl
    | succ s ih =>
      funext k'
      dsimp only [ol1LeakyIter, ol1LeakyStep]
      rw [ih]
      congr 2
      unfold ol1Step ol1Target
      have hS_scale :
          (scaleMacroByArity K M G_pre).signedSum
              (ol1LeakyIter g gL tau G0 r0 u0 (phi zA0) s) k' =
            ((M : ℝ) ^ d_max) *
              G0.signedSum (ol1LeakyIter g gL tau G0 r0 u0 (phi zA0) s) k' := by
        unfold OneLawHypergraph.signedSum
        dsimp [scaleMacroByArity, G_pre, preCompensateMacro]
        rw [List.map_map, List.map_map]
        set zs := ol1LeakyIter g gL tau G0 r0 u0 (phi zA0) s
        have hmap :
            ((G0.incoming k').map
              (((fun x : OneLawTerm K => x.sign.toReal * (x.mult : ℝ) * x.evalProd zs) ∘
                fun e : OneLawTerm K => ⟨e.sign, M ^ e.factors.length * e.mult, e.factors⟩) ∘
                fun e : OneLawTerm K =>
                  ⟨e.sign, M ^ (d_max - e.factors.length) * e.mult, e.factors⟩)) =
            ((G0.incoming k').map fun e : OneLawTerm K =>
              ((M : ℝ) ^ d_max) * (e.sign.toReal * (e.mult : ℝ) * e.evalProd zs)) := by
          refine List.map_congr_left fun e he => ?_
          obtain ⟨_, _, hle_d⟩ := hpos k' e he
          dsimp [Function.comp_apply, OneLawTerm.evalProd]
          have hpow : M ^ e.factors.length * (M ^ (d_max - e.factors.length) * e.mult) =
              M ^ d_max * e.mult := by
            rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le hle_d]
          rw [hpow]
          push_cast
          ring
        rw [hmap]
        induction (G0.incoming k') with
        | nil => simp
        | cons _ _ ih_l => simp only [List.map_cons, List.sum_cons, ih_l]; ring
      have hD_scale :
          (scaleMacroByArity K M G_pre).denomSum
              (ol1LeakyIter g gL tau G0 r0 u0 (phi zA0) s) k' =
            ((M : ℝ) ^ d_max) *
              G0.denomSum (ol1LeakyIter g gL tau G0 r0 u0 (phi zA0) s) k' := by
        unfold OneLawHypergraph.denomSum
        dsimp [scaleMacroByArity, G_pre, preCompensateMacro]
        rw [List.map_map, List.map_map]
        set zs := ol1LeakyIter g gL tau G0 r0 u0 (phi zA0) s
        have hmap :
            ((G0.incoming k').map
              (((fun x : OneLawTerm K => (x.mult : ℝ) * |x.evalProd zs|) ∘
                fun e : OneLawTerm K => ⟨e.sign, M ^ e.factors.length * e.mult, e.factors⟩) ∘
                fun e : OneLawTerm K =>
                  ⟨e.sign, M ^ (d_max - e.factors.length) * e.mult, e.factors⟩)) =
            ((G0.incoming k').map fun e : OneLawTerm K =>
              ((M : ℝ) ^ d_max) * ((e.mult : ℝ) * |e.evalProd zs|)) := by
          refine List.map_congr_left fun e he => ?_
          obtain ⟨_, _, hle_d⟩ := hpos k' e he
          dsimp [Function.comp_apply, OneLawTerm.evalProd]
          have hpow : M ^ e.factors.length * (M ^ (d_max - e.factors.length) * e.mult) =
              M ^ d_max * e.mult := by
            rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le hle_d]
          rw [hpow]
          push_cast
          ring
        rw [hmap]
        induction (G0.incoming k') with
        | nil => simp
        | cons _ _ ih_l => simp only [List.map_cons, List.sum_cons, ih_l]; ring
      rw [hS_scale, hD_scale]
      set S_val := G0.signedSum (ol1LeakyIter g gL tau G0 r0 u0 (phi zA0) s) k'
      set D_val := G0.denomSum (ol1LeakyIter g gL tau G0 r0 u0 (phi zA0) s) k'
      have hmul_S :
          (g / ((M : ℝ) ^ d_max)) * (((M : ℝ) ^ d_max) * S_val) = g * S_val := by
        calc (g / ((M : ℝ) ^ d_max)) * (((M : ℝ) ^ d_max) * S_val)
            = ((g / ((M : ℝ) ^ d_max)) * ((M : ℝ) ^ d_max)) * S_val := by ring
          _ = g * S_val := by rw [div_mul_cancel₀ g hMd_ne]
      have hmul_D :
          (g / ((M : ℝ) ^ d_max)) * (((M : ℝ) ^ d_max) * D_val) = g * D_val := by
        calc (g / ((M : ℝ) ^ d_max)) * (((M : ℝ) ^ d_max) * D_val)
            = ((g / ((M : ℝ) ^ d_max)) * ((M : ℝ) ^ d_max)) * D_val := by ring
          _ = g * D_val := by rw [div_mul_cancel₀ g hMd_ne]
      rw [hmul_S, hmul_D]

/-! ## §2. `CTS_14` — Simultaneous Quorum vs. Async Relay Temporal Skew & Composed Arbitrary-`f` Native BFT Machine -/

/-- Synchronous evolution of `grTree d m_e L` under external time-varying leaf signals `leafTraj t`
with internal/root relays initialized from `z_init`. -/
noncomputable def ol1LeafDrivenIter (d m_e L : ℕ) (g gL tau : ℝ)
    (leafTraj : ℕ → Fin (grTreeSize d L) → ℝ)
    (z_init : Fin (grTreeSize d L) → ℝ) : ℕ → Fin (grTreeSize d L) → ℝ
  | 0 => fun i => if i ∈ grLeafList d L then leafTraj 0 i else z_init i
  | t + 1 =>
    let zt := ol1LeafDrivenIter d m_e L g gL tau leafTraj z_init t
    fun i =>
      if i ∈ grLeafList d L then leafTraj (t + 1) i
      else ol1Step g gL tau (grTree d m_e L) (fun _ => 0) zt i

/-- Asynchronous relay evolution of `grTree d m_e L` under external time-varying leaf signals `leafTraj t`. -/
noncomputable def ol1LeafDrivenAsyncIter (d m_e L : ℕ) (g gL tau : ℝ)
    (leafTraj : ℕ → Fin (grTreeSize d L) → ℝ)
    (S : ℕ → Fin (grTreeSize d L) → Bool)
    (r : ℕ → Fin (grTreeSize d L) → ℝ)
    (z_init : Fin (grTreeSize d L) → ℝ) : ℕ → Fin (grTreeSize d L) → ℝ
  | 0 => fun i => if i ∈ grLeafList d L then leafTraj 0 i else z_init i
  | t + 1 =>
    let zt := ol1LeafDrivenAsyncIter d m_e L g gL tau leafTraj S r z_init t
    fun i =>
      if i ∈ grLeafList d L then leafTraj (t + 1) i
      else if S t i then (1 - r t i) * zt i + r t i * ol1Step g gL tau (grTree d m_e L) (fun _ => 0) zt i
      else zt i

private lemma grChildEmbed_inj' {d L : ℕ} {c1 c2 : Fin d} {j1 j2 : Fin (grTreeSize d L)}
    (h : grChildEmbed d L c1 j1 = grChildEmbed d L c2 j2) :
    c1 = c2 ∧ j1 = j2 := by
  have hv := congrArg Fin.val h
  dsimp [grChildEmbed] at hv
  have hn : 0 < grTreeSize d L := by
    cases L <;> simp [grTreeSize]
  have hc1 : (c1.1 * grTreeSize d L + j1.1) / grTreeSize d L = c1.1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt j1.2, Nat.zero_add]
  have hc2 : (c2.1 * grTreeSize d L + j2.1) / grTreeSize d L = c2.1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt j2.2, Nat.zero_add]
  have hce : c1.1 = c2.1 := by rw [← hc1, hv, hc2]
  exact ⟨Fin.ext hce, Fin.ext (by rw [hce] at hv; omega)⟩

private lemma grChildEmbed_mem_leafList_iff (d L : ℕ) (c : Fin d) (j : Fin (grTreeSize d L)) :
    grChildEmbed d L c j ∈ grLeafList d (L + 1) ↔ j ∈ grLeafList d L := by
  dsimp [grLeafList]
  constructor
  · intro hmem
    rcases List.mem_flatMap.1 hmem with ⟨c', _, hj'⟩
    rcases List.mem_map.1 hj' with ⟨j', hj'_mem, heq⟩
    obtain ⟨_, rfl⟩ := grChildEmbed_inj' heq.symm
    exact hj'_mem
  · intro hj
    exact List.mem_flatMap.2 ⟨c, List.mem_finRange c, List.mem_map.2 ⟨j, hj, rfl⟩⟩

private lemma grRoot_notMem_leaves' (d : ℕ) : ∀ L : ℕ, grRootCoord d L ∉ grLeafList d L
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

private lemma grRestorer_notMem_leaves' (d L : ℕ) (c : Fin d) :
    grRestorerEmbed d L c ∉ grLeafList d (L + 1) := by
  intro hmem
  dsimp [grLeafList] at hmem
  rcases List.mem_flatMap.1 hmem with ⟨c', _, hj⟩
  rcases List.mem_map.1 hj with ⟨j, _, heq⟩
  have hv := congrArg Fin.val heq
  dsimp [grChildEmbed, grRestorerEmbed] at hv
  have hlt : c'.1 * grTreeSize d L + j.1 < d * grTreeSize d L := by
    calc c'.1 * grTreeSize d L + j.1 < c'.1 * grTreeSize d L + grTreeSize d L :=
        Nat.add_lt_add_left j.2 _
      _ = (c'.1 + 1) * grTreeSize d L := by ring
      _ ≤ d * grTreeSize d L := Nat.mul_le_mul_right _ c'.2
  omega

private lemma grTree_step_child (d m_e L : ℕ) (g gL tau : ℝ)
    (z : Fin (grTreeSize d (L + 1)) → ℝ) (c : Fin d) (j : Fin (grTreeSize d L)) :
    ol1Step g gL tau (grTree d m_e (L + 1)) (fun _ => 0) z (grChildEmbed d L c j) =
      ol1Step g gL tau (grTree d m_e L) (fun _ => 0) (z ∘ grChildEmbed d L c) j := by
  have hn : 0 < grTreeSize d L := by cases L <;> simp [grTreeSize]
  have hlt : (grChildEmbed d L c j).1 < d * grTreeSize d L := by
    dsimp [grChildEmbed]
    calc c.1 * grTreeSize d L + j.1 < c.1 * grTreeSize d L + grTreeSize d L :=
        Nat.add_lt_add_left j.2 _
      _ = (c.1 + 1) * grTreeSize d L := by ring
      _ ≤ d * grTreeSize d L := Nat.mul_le_mul_right _ c.2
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
  have hS : (grTree d m_e (L + 1)).signedSum z (grChildEmbed d L c j) =
      (grTree d m_e L).signedSum (z ∘ grChildEmbed d L c) j := by
    unfold OneLawHypergraph.signedSum
    dsimp only [grTree]
    rw [dif_pos hlt, hc_eq, hj_eq, List.map_map]
    congr 1
    refine List.map_congr_left fun e _ => ?_
    dsimp [Function.comp_apply, mapTerm, OneLawTerm.evalProd]
    rw [List.map_map]
  have hD : (grTree d m_e (L + 1)).denomSum z (grChildEmbed d L c j) =
      (grTree d m_e L).denomSum (z ∘ grChildEmbed d L c) j := by
    unfold OneLawHypergraph.denomSum
    dsimp only [grTree]
    rw [dif_pos hlt, hc_eq, hj_eq, List.map_map]
    congr 1
    refine List.map_congr_left fun e _ => ?_
    dsimp [Function.comp_apply, mapTerm, OneLawTerm.evalProd]
    rw [List.map_map]
  unfold ol1Step ol1Target
  rw [hS, hD]

private lemma grTree_incoming_restorer' (d m_e L : ℕ) (c : Fin d) :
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

private lemma grTree_incoming_root' (d m_e L : ℕ) :
    (grTree d m_e (L + 1)).incoming (grRootCoord d (L + 1)) =
      [⟨.pos, m_e, (List.finRange d).map (grRestorerEmbed d L)⟩] := by
  have hnot0 : ¬ (grRootCoord d (L + 1)).1 < d * grTreeSize d L := by
    dsimp [grRootCoord]; omega
  have hnot1 : ¬ (grRootCoord d (L + 1)).1 < d * grTreeSize d L + d := by
    dsimp [grRootCoord]; omega
  dsimp only [grTree]
  rw [dif_neg hnot0, dif_neg hnot1]

private lemma ol1LeafDrivenIter_child (d m_e L : ℕ) (g gL tau : ℝ)
    (leafTraj : ℕ → Fin (grTreeSize d (L + 1)) → ℝ)
    (z_init : Fin (grTreeSize d (L + 1)) → ℝ) (c : Fin d) :
    ∀ (t : ℕ) (j : Fin (grTreeSize d L)),
      ol1LeafDrivenIter d m_e (L + 1) g gL tau leafTraj z_init t (grChildEmbed d L c j) =
        ol1LeafDrivenIter d m_e L g gL tau (fun s => leafTraj s ∘ grChildEmbed d L c)
          (z_init ∘ grChildEmbed d L c) t j := by
  intro t; induction t with
  | zero =>
    intro j
    dsimp [ol1LeafDrivenIter]
    by_cases hj : j ∈ grLeafList d L
    · have hj' : grChildEmbed d L c j ∈ grLeafList d (L + 1) :=
        (grChildEmbed_mem_leafList_iff d L c j).2 hj
      rw [if_pos hj', if_pos hj]
    · have hj' : grChildEmbed d L c j ∉ grLeafList d (L + 1) :=
        fun h => hj ((grChildEmbed_mem_leafList_iff d L c j).1 h)
      rw [if_neg hj', if_neg hj]
  | succ t ih =>
    intro j
    dsimp only [ol1LeafDrivenIter]
    by_cases hj : j ∈ grLeafList d L
    · have hj' : grChildEmbed d L c j ∈ grLeafList d (L + 1) :=
        (grChildEmbed_mem_leafList_iff d L c j).2 hj
      rw [if_pos hj', if_pos hj]; rfl
    · have hj' : grChildEmbed d L c j ∉ grLeafList d (L + 1) :=
        fun h => hj ((grChildEmbed_mem_leafList_iff d L c j).1 h)
      rw [if_neg hj', if_neg hj, grTree_step_child]
      have hfun : (ol1LeafDrivenIter d m_e (L + 1) g gL tau leafTraj z_init t ∘ grChildEmbed d L c) =
          ol1LeafDrivenIter d m_e L g gL tau (fun s => leafTraj s ∘ grChildEmbed d L c)
            (z_init ∘ grChildEmbed d L c) t := funext ih
      rw [hfun]

private lemma ol1Step_congr_on_incoming {N : ℕ} (g gL tau : ℝ) (G : OneLawHypergraph N)
    (z1 z2 : Fin N → ℝ) (i : Fin N)
    (heq : ∀ e ∈ G.incoming i, ∀ j ∈ e.factors, z1 j = z2 j) :
    ol1Step g gL tau G (fun _ => 0) z1 i = ol1Step g gL tau G (fun _ => 0) z2 i := by
  have hev : ∀ e ∈ G.incoming i, e.evalProd z1 = e.evalProd z2 := by
    intro e he
    unfold OneLawTerm.evalProd
    congr 1
    exact List.map_congr_left fun j hj => heq e he j hj
  unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
  have hS : (G.incoming i).map (fun e => e.sign.toReal * (e.mult : ℝ) * e.evalProd z1) =
      (G.incoming i).map (fun e => e.sign.toReal * (e.mult : ℝ) * e.evalProd z2) :=
    List.map_congr_left fun e he => by rw [hev e he]
  have hD : (G.incoming i).map (fun e => (e.mult : ℝ) * |e.evalProd z1|) =
      (G.incoming i).map (fun e => (e.mult : ℝ) * |e.evalProd z2|) :=
    List.map_congr_left fun e he => by rw [hev e he]
  rw [hS, hD]

private lemma ol1LeafDrivenIter_root_snapshot (d m_e : ℕ) (g gL tau : ℝ) :
    ∀ (L : ℕ) (leafTraj : ℕ → Fin (grTreeSize d L) → ℝ)
      (z_init : Fin (grTreeSize d L) → ℝ) (t0 : ℕ),
      ol1LeafDrivenIter d m_e L g gL tau leafTraj z_init (t0 + (2 * L + 1)) (grRootCoord d L) =
        ol1Iter g gL tau (grTree d m_e L) (fun _ _ => 0) (leafTraj t0) (2 * L + 1) (grRootCoord d L)
  | 0, leafTraj, z_init, t0 => by
    have hnot : grRootCoord d 0 ∉ grLeafList d 0 := grRoot_notMem_leaves' d 0
    have hidx : t0 + (2 * 0 + 1) = t0 + 1 := by omega
    rw [hidx]
    dsimp only [ol1LeafDrivenIter, ol1Iter]
    rw [if_neg hnot]
    apply ol1Step_congr_on_incoming
    intro e he j hj
    dsimp [grTree, grRootCoord] at he
    simp only [↓reduceIte, List.mem_singleton] at he
    subst he
    have hj_leaf : j ∈ grLeafList d 0 := hj
    cases t0 <;> dsimp [ol1LeafDrivenIter] <;> rw [if_pos hj_leaf]
  | L + 1, leafTraj, z_init, t0 => by
    have hsub : ∀ c : Fin d,
        ol1LeafDrivenIter d m_e (L + 1) g gL tau leafTraj z_init (t0 + (2 * L + 1))
            (grChildEmbed d L c (grRootCoord d L)) =
          ol1Iter g gL tau (grTree d m_e (L + 1)) (fun _ _ => 0) (leafTraj t0) (2 * L + 1)
            (grChildEmbed d L c (grRootCoord d L)) := by
      intro c
      rw [ol1LeafDrivenIter_child, ol1LeafDrivenIter_root_snapshot d m_e g gL tau L]
      -- Match `ol1Iter` on child subtree via `grTree_step_child`
      have hchild_iter : ∀ (s : ℕ) (j : Fin (grTreeSize d L)),
          ol1Iter g gL tau (grTree d m_e L) (fun _ _ => 0)
              (leafTraj t0 ∘ grChildEmbed d L c) s j =
            ol1Iter g gL tau (grTree d m_e (L + 1)) (fun _ _ => 0)
              (leafTraj t0) s (grChildEmbed d L c j) := by
        intro s; induction s with
        | zero => intro _; rfl
        | succ s ih_s =>
          intro j
          dsimp only [ol1Iter]
          rw [grTree_step_child]
          have hfun : (ol1Iter g gL tau (grTree d m_e (L + 1)) (fun _ _ => 0) (leafTraj t0) s ∘
              grChildEmbed d L c) =
              ol1Iter g gL tau (grTree d m_e L) (fun _ _ => 0)
                (leafTraj t0 ∘ grChildEmbed d L c) s := funext fun j' => (ih_s j').symm
          rw [hfun]
      exact hchild_iter (2 * L + 1) (grRootCoord d L)
    have hrest : ∀ c : Fin d,
        ol1LeafDrivenIter d m_e (L + 1) g gL tau leafTraj z_init (t0 + (2 * L + 2))
            (grRestorerEmbed d L c) =
          ol1Iter g gL tau (grTree d m_e (L + 1)) (fun _ _ => 0) (leafTraj t0) (2 * L + 2)
            (grRestorerEmbed d L c) := by
      intro c
      have hidx : t0 + (2 * L + 2) = (t0 + (2 * L + 1)) + 1 := by omega
      have hidx2 : 2 * L + 2 = (2 * L + 1) + 1 := by omega
      rw [hidx, hidx2]
      dsimp only [ol1LeafDrivenIter, ol1Iter]
      rw [if_neg (grRestorer_notMem_leaves' d L c)]
      apply ol1Step_congr_on_incoming
      intro e he j hj
      rw [grTree_incoming_restorer', List.mem_singleton] at he
      subst he
      simp only [List.mem_singleton] at hj
      subst hj
      exact hsub c
    have hidx_top : t0 + (2 * (L + 1) + 1) = (t0 + (2 * L + 2)) + 1 := by omega
    have hidx_top2 : 2 * (L + 1) + 1 = (2 * L + 2) + 1 := by omega
    rw [hidx_top, hidx_top2]
    dsimp only [ol1LeafDrivenIter, ol1Iter]
    rw [if_neg (grRoot_notMem_leaves' d (L + 1))]
    apply ol1Step_congr_on_incoming
    intro e he j hj
    rw [grTree_incoming_root', List.mem_singleton] at he
    subst he
    rcases List.mem_map.1 hj with ⟨c, _, rfl⟩
    exact hrest c

private lemma ol1LeafDrivenIter_pre_arrival_zero (g gL tau : ℝ) (htau0 : 0 ≤ tau) :
    ∀ (L : ℕ) (leafTraj : ℕ → Fin (grTreeSize 3 L) → ℝ)
      (z_init : Fin (grTreeSize 3 L) → ℝ),
      (∀ i, i ∉ grLeafList 3 L → z_init i = 0) →
      ∀ t : ℕ, t < 2 * L + 1 →
        ol1LeafDrivenIter 3 8 L g gL tau leafTraj z_init t (grRootCoord 3 L) = 0
  | 0, leafTraj, z_init, hz_int, t, ht => by
    have ht0 : t = 0 := by omega
    subst ht0
    dsimp [ol1LeafDrivenIter]
    rw [if_neg (grRoot_notMem_leaves' 3 0)]
    exact hz_int _ (grRoot_notMem_leaves' 3 0)
  | L + 1, leafTraj, z_init, hz_int, t, ht => by
    have hchild_int : ∀ (c : Fin 3) (j : Fin (grTreeSize 3 L)),
        j ∉ grLeafList 3 L → (z_init ∘ grChildEmbed 3 L c) j = 0 := by
      intro c j hj
      exact hz_int _ fun h => hj ((grChildEmbed_mem_leafList_iff 3 L c j).1 h)
    rcases t with _ | t1
    · dsimp [ol1LeafDrivenIter]
      rw [if_neg (grRoot_notMem_leaves' 3 (L + 1))]
      exact hz_int _ (grRoot_notMem_leaves' 3 (L + 1))
    · rcases t1 with _ | s
      · dsimp only [ol1LeafDrivenIter]
        rw [if_neg (grRoot_notMem_leaves' 3 (L + 1))]
        apply ol1Step_exactDarkRest_of_gatedTerms g gL tau htau0 _ (fun _ => 0) _ _ rfl
        intro e he _
        rw [grTree_incoming_root', List.mem_singleton] at he
        subst he
        refine ⟨grRestorerEmbed 3 L 0, List.mem_map.2 ⟨0, List.mem_finRange 0, rfl⟩, ?_⟩
        rw [if_neg (grRestorer_notMem_leaves' 3 L 0)]
        exact hz_int _ (grRestorer_notMem_leaves' 3 L 0)
      · have hs_lt : s < 2 * L + 1 := by omega
        have hsub0 : ol1LeafDrivenIter 3 8 (L + 1) g gL tau leafTraj z_init s
            (grChildEmbed 3 L 0 (grRootCoord 3 L)) = 0 := by
          rw [ol1LeafDrivenIter_child]
          exact ol1LeafDrivenIter_pre_arrival_zero g gL tau htau0 L _ _ (hchild_int 0) s hs_lt
        have hrest0 : ol1LeafDrivenIter 3 8 (L + 1) g gL tau leafTraj z_init (s + 1)
            (grRestorerEmbed 3 L 0) = 0 := by
          dsimp only [ol1LeafDrivenIter]
          rw [if_neg (grRestorer_notMem_leaves' 3 L 0)]
          apply ol1Step_exactDarkRest_of_gatedTerms g gL tau htau0 _ (fun _ => 0) _ _ rfl
          intro e he _
          rw [grTree_incoming_restorer', List.mem_singleton] at he
          subst he
          exact ⟨grChildEmbed 3 L 0 (grRootCoord 3 L), List.mem_cons_self, hsub0⟩
        dsimp only [ol1LeafDrivenIter]
        rw [if_neg (grRoot_notMem_leaves' 3 (L + 1))]
        apply ol1Step_exactDarkRest_of_gatedTerms g gL tau htau0 _ (fun _ => 0) _ _ rfl
        intro e he _
        rw [grTree_incoming_root', List.mem_singleton] at he
        subst he
        exact ⟨grRestorerEmbed 3 L 0, List.mem_map.2 ⟨0, List.mem_finRange 0, rfl⟩, hrest0⟩

/-- **`CTS_14a` (Synchronous Balanced-Tree Simultaneous Quorum Safety vs. Asynchronous Relay-Hold Temporal-Skew Forgery):**
At canonical gains `g = 11/32, g_L = 1/2` and `0 ≤ τ ≤ 1/64`:
1. **All-Depth Synchronous Equal-Latency Simultaneous Quorum Preservation (`∀ L : ℕ`):**
   Under synchronous unit-rate propagation (`ol1LeafDrivenIter 3 8 L`), root output at tick
   `t_0 + (2L + 1)` equals the tree evaluation on the **single simultaneous leaf snapshot `leafTraj t_0`**;
   consequently, whenever internal relays start at `0` and **at every individual tick `t`** at least
   one leaf `v_t ∈ grLeafList 3 L` is `0` (even if different leaves are `0` at different ticks so no
   leaf is permanently silent), the root is **identically `0` for all `t : ℕ`**;
2. **Constructive Asynchronous Relay-Hold Temporal-Skew Counterexample (`L = 1`, `grTree 3 8 1`):**
   On the exact same 9-leaf native tree `grTree 3 8 1` (`6` honest leaves `HonLeaves`, `3` traitor leaves
   `ByzLeaves`, `Disjoint`), there exists a rotating leaf trajectory `leafTrajSkew` where **at every
   tick `t : ℕ` at most `2` of `6` honest leaves are active** (`4` honest leaves are `0` at every tick,
   so synchronous root output is `0` for all `t : ℕ`), **YET** under asynchronous relay schedule
   `S_skew` (`r = 1`), holding intermediate restorers across pauses stitches `t = 0, 1, 2` partial
   activity into a **forged root output `> 3/5` at `t = 5`**. -/
theorem cts14a_synchronous_balanced_tree_simultaneous_quorum_vs_async_relay_temporal_skew_forgery
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 64) :
    (∀ (L : ℕ) (leafTraj : ℕ → Fin (grTreeSize 3 L) → ℝ)
        (z_init : Fin (grTreeSize 3 L) → ℝ),
      (∀ t0 : ℕ,
        ol1LeafDrivenIter 3 8 L g gL tau leafTraj z_init (t0 + (2 * L + 1)) (grRootCoord 3 L) =
          ol1Iter g gL tau (grTree 3 8 L) (fun _ _ => 0) (leafTraj t0) (2 * L + 1) (grRootCoord 3 L)) ∧
      ((∀ i, i ∉ grLeafList 3 L → z_init i = 0) →
        (∀ t : ℕ, ∃ v ∈ grLeafList 3 L, leafTraj t v = 0) →
        ∀ t : ℕ, ol1LeafDrivenIter 3 8 L g gL tau leafTraj z_init t (grRootCoord 3 L) = 0)) ∧
    (∃ (HonLeaves ByzLeaves : Finset (Fin (grTreeSize 3 1)))
        (leafTrajSkew : ℕ → Fin (grTreeSize 3 1) → ℝ)
        (S_skew : ℕ → Fin (grTreeSize 3 1) → Bool),
      Disjoint HonLeaves ByzLeaves ∧
      HonLeaves.card = 6 ∧
      ByzLeaves.card = 3 ∧
      (∀ v ∈ HonLeaves, v ∈ grLeafList 3 1) ∧
      (∀ v ∈ ByzLeaves, v ∈ grLeafList 3 1) ∧
      (∀ t : ℕ,
        (HonLeaves.filter fun v => leafTrajSkew t v ≠ 0).card ≤ 2 ∧
        ∃ v ∈ grLeafList 3 1, leafTrajSkew t v = 0) ∧
      (∀ t : ℕ,
        ol1LeafDrivenIter 3 8 1 g gL tau leafTrajSkew (fun _ => 0) t (grRootCoord 3 1) = 0) ∧
      (3 : ℝ) / 5 <
        ol1LeafDrivenAsyncIter 3 8 1 g gL tau leafTrajSkew S_skew
          (fun _ _ => 1) (fun _ => 0) 5 (grRootCoord 3 1)) := by
  obtain ⟨_, hcts12_all⟩ :=
    cts12_unrestored_cubic_decay_vs_all_depth_2L_minus_1_gain_restored_quorum_tree_margin
      g gL tau hg hgL htau0 htau1
  have hsync_part : ∀ (L : ℕ) (leafTraj : ℕ → Fin (grTreeSize 3 L) → ℝ)
      (z_init : Fin (grTreeSize 3 L) → ℝ),
      (∀ t0 : ℕ,
        ol1LeafDrivenIter 3 8 L g gL tau leafTraj z_init (t0 + (2 * L + 1)) (grRootCoord 3 L) =
          ol1Iter g gL tau (grTree 3 8 L) (fun _ _ => 0) (leafTraj t0) (2 * L + 1) (grRootCoord 3 L)) ∧
      ((∀ i, i ∉ grLeafList 3 L → z_init i = 0) →
        (∀ t : ℕ, ∃ v ∈ grLeafList 3 L, leafTraj t v = 0) →
        ∀ t : ℕ, ol1LeafDrivenIter 3 8 L g gL tau leafTraj z_init t (grRootCoord 3 L) = 0) := by
    intro L leafTraj z_init
    refine ⟨ol1LeafDrivenIter_root_snapshot 3 8 g gL tau L leafTraj z_init, ?_⟩
    intro hz_int hdrop_each t
    by_cases ht : t < 2 * L + 1
    · exact ol1LeafDrivenIter_pre_arrival_zero g gL tau htau0 L leafTraj z_init hz_int t ht
    · push Not at ht
      obtain ⟨t0, ht0⟩ := Nat.exists_eq_add_of_le ht
      have ht_eq : t = t0 + (2 * L + 1) := by omega
      rw [ht_eq, ol1LeafDrivenIter_root_snapshot]
      exact ((hcts12_all L).2.2.1 (leafTraj t0) (hdrop_each t0)).1
  refine ⟨hsync_part, ?_⟩
  -- Constructive skew counterexample on `grTree 3 8 1` (`grTreeSize 3 1 = 16`)
  let lf : Fin 3 → Fin 3 → Fin (grTreeSize 3 1) :=
    fun c b => grChildEmbed 3 0 c (grBaseLeaf 3 b)
  let subR : Fin 3 → Fin (grTreeSize 3 1) :=
    fun c => grChildEmbed 3 0 c (grRootCoord 3 0)
  let rest : Fin 3 → Fin (grTreeSize 3 1) :=
    fun c => grRestorerEmbed 3 0 c
  let HonLeaves : Finset (Fin (grTreeSize 3 1)) :=
    {lf 0 0, lf 0 1, lf 1 0, lf 1 1, lf 2 0, lf 2 1}
  let ByzLeaves : Finset (Fin (grTreeSize 3 1)) :=
    {lf 0 2, lf 1 2, lf 2 2}
  let isSkewActive : ℕ → Fin (grTreeSize 3 1) → Bool := fun t i =>
    (i == lf 0 2 || i == lf 1 2 || i == lf 2 2) ||
    ((t == 0) && (i == lf 0 0 || i == lf 0 1)) ||
    ((t == 1) && (i == lf 1 0 || i == lf 1 1)) ||
    ((t == 2) && (i == lf 2 0 || i == lf 2 1))
  let leafTrajSkew : ℕ → Fin (grTreeSize 3 1) → ℝ := fun t i =>
    if isSkewActive t i then (2 : ℝ) / 3 else 0
  let S_skew : ℕ → Fin (grTreeSize 3 1) → Bool := fun t i =>
    if i == rest 0 then decide (t ≤ 1)
    else if i == rest 1 then decide (t ≤ 2)
    else true
  have hdisj : Disjoint HonLeaves ByzLeaves := by decide
  have hHon_card : HonLeaves.card = 6 := by decide
  have hByz_card : ByzLeaves.card = 3 := by decide
  have hHon_in : ∀ v ∈ HonLeaves, v ∈ grLeafList 3 1 := by decide
  have hByz_in : ∀ v ∈ ByzLeaves, v ∈ grLeafList 3 1 := by decide
  have hskew_ne_iff : ∀ (t : ℕ) (v : Fin (grTreeSize 3 1)),
      leafTrajSkew t v ≠ 0 ↔ isSkewActive t v = true := by
    intro t v
    dsimp [leafTrajSkew]
    cases h : isSkewActive t v <;> simp
  have hskew_zero_of_false : ∀ (t : ℕ) (v : Fin (grTreeSize 3 1)),
      isSkewActive t v = false → leafTrajSkew t v = 0 := by
    intro t v hf; dsimp [leafTrajSkew]; rw [hf]; simp
  have hskew_val_of_true : ∀ (t : ℕ) (v : Fin (grTreeSize 3 1)),
      isSkewActive t v = true → leafTrajSkew t v = (2 : ℝ) / 3 := by
    intro t v ht; dsimp [leafTrajSkew]; rw [ht]; simp
  have hskew_cap : ∀ t : ℕ,
      (HonLeaves.filter fun v => leafTrajSkew t v ≠ 0).card ≤ 2 ∧
      ∃ v ∈ grLeafList 3 1, leafTrajSkew t v = 0 := by
    intro t
    have hfilt_eq : (HonLeaves.filter fun v => leafTrajSkew t v ≠ 0) =
        (HonLeaves.filter fun v => isSkewActive t v = true) := by
      ext v; simp [hskew_ne_iff]
    rw [hfilt_eq]
    rcases t with _ | t1
    · exact ⟨by decide, lf 1 0, hHon_in _ (by decide), hskew_zero_of_false 0 (lf 1 0) (by decide)⟩
    · rcases t1 with _ | t2
      · exact ⟨by decide, lf 0 0, hHon_in _ (by decide), hskew_zero_of_false 1 (lf 0 0) (by decide)⟩
      · rcases t2 with _ | t3
        · exact ⟨by decide, lf 0 0, hHon_in _ (by decide), hskew_zero_of_false 2 (lf 0 0) (by decide)⟩
        · have hact_ge3 : ∀ v : Fin (grTreeSize 3 1),
              isSkewActive (t3 + 3) v = (v == lf 0 2 || v == lf 1 2 || v == lf 2 2) := by
            intro v
            dsimp [isSkewActive]
            have hb0 : ((t3 + 3 == 0) : Bool) = false := beq_false_of_ne (by omega)
            have hb1 : ((t3 + 3 == 1) : Bool) = false := beq_false_of_ne (by omega)
            have hb2 : ((t3 + 3 == 2) : Bool) = false := beq_false_of_ne (by omega)
            rw [hb0, hb1, hb2]
            simp
          have hfilt3 :
              (HonLeaves.filter fun v => isSkewActive (t3 + 3) v = true) =
              (HonLeaves.filter fun v => (v == lf 0 2 || v == lf 1 2 || v == lf 2 2) = true) := by
            ext v; simp [hact_ge3]
          rw [hfilt3]
          refine ⟨by decide, lf 0 0, hHon_in _ (by decide), ?_⟩
          apply hskew_zero_of_false
          rw [hact_ge3]
          decide
  -- Local cubic (`≥ 2/3 → > 3/5`) and unary (`> 3/5 → ≥ 2/3`) step bounds on `grTree 3 8 1`
  have hcubic_1 : ∀ (z : Fin (grTreeSize 3 1) → ℝ) (dst a0 a1 a2 : Fin (grTreeSize 3 1)),
      (grTree 3 8 1).incoming dst = [⟨.pos, 8, [a0, a1, a2]⟩] →
      (2 : ℝ) / 3 ≤ z a0 → (2 : ℝ) / 3 ≤ z a1 → (2 : ℝ) / 3 ≤ z a2 →
      (3 : ℝ) / 5 < ol1Step g gL tau (grTree 3 8 1) (fun _ => 0) z dst := by
    intro z dst a0 a1 a2 hin h0 h1 h2
    set P := z a0 * (z a1 * (z a2 * 1))
    have h12 : (4 : ℝ) / 9 ≤ z a1 * (z a2 * 1) := by
      rw [mul_one]; have := mul_le_mul h1 h2 (by linarith) (by linarith); linarith
    have hP_ge : (8 : ℝ) / 27 ≤ P := by
      dsimp [P]; have := mul_le_mul h0 h12 (by norm_num) (by linarith); linarith
    have hP_nn : 0 ≤ P := by linarith
    have hT : ol1Target g gL (grTree 3 8 1) (fun _ => 0) z dst = (g * (8 * P)) / (gL + g * (8 * P)) := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      rw [hin]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, OneLawTerm.evalProd,
        List.prod_cons, List.prod_nil, TermSign.toReal, one_mul, add_zero, zero_add, abs_zero]
      change (g * (8 * P)) / (gL + g * (8 * |P|)) = (g * (8 * P)) / (gL + g * (8 * P))
      rw [abs_of_nonneg hP_nn]
    have hden : 0 < gL + g * (8 * P) := by rw [hg, hgL]; linarith
    have hT_ge : (44 : ℝ) / 71 ≤ ol1Target g gL (grTree 3 8 1) (fun _ => 0) z dst := by
      rw [hT, le_div_iff₀ hden, hg, hgL]; linarith
    unfold ol1Step shrinkTau
    rw [if_pos (by linarith)]
    linarith
  have hunary_1 : ∀ (z : Fin (grTreeSize 3 1) → ℝ) (dst src : Fin (grTreeSize 3 1)),
      (grTree 3 8 1).incoming dst = [⟨.pos, 8, [src]⟩] →
      (3 : ℝ) / 5 < z src →
      (2 : ℝ) / 3 ≤ ol1Step g gL tau (grTree 3 8 1) (fun _ => 0) z dst := by
    intro z dst src hin hsrc
    set P := z src * 1
    have hP_gt : (3 : ℝ) / 5 < P := by dsimp [P]; linarith
    have hP_nn : 0 ≤ P := by linarith
    have hT : ol1Target g gL (grTree 3 8 1) (fun _ => 0) z dst = (g * (8 * P)) / (gL + g * (8 * P)) := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      rw [hin]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, OneLawTerm.evalProd,
        List.prod_cons, List.prod_nil, TermSign.toReal, one_mul, add_zero, zero_add, abs_zero]
      change (g * (8 * P)) / (gL + g * (8 * |P|)) = (g * (8 * P)) / (gL + g * (8 * P))
      rw [abs_of_nonneg hP_nn]
    have hden : 0 < gL + g * (8 * P) := by rw [hg, hgL]; linarith
    have hT_gt : (33 : ℝ) / 43 < ol1Target g gL (grTree 3 8 1) (fun _ => 0) z dst := by
      rw [hT, lt_div_iff₀ hden, hg, hgL]; linarith
    unfold ol1Step shrinkTau
    rw [if_pos (by linarith)]
    linarith
  set trA := ol1LeafDrivenAsyncIter 3 8 1 g gL tau leafTrajSkew S_skew (fun _ _ => 1) (fun _ => 0)
  have hin_sub : ∀ c : Fin 3,
      (grTree 3 8 1).incoming (subR c) = [⟨.pos, 8, [lf c 0, lf c 1, lf c 2]⟩] := by
    intro c; fin_cases c <;> decide
  -- Trace `subR 0` at `t = 1` -> `rest 0` at `t = 2, 3, 4`
  have hsub0_t1 : (3 : ℝ) / 5 < trA 1 (subR 0) := by
    have hnotL : subR 0 ∉ grLeafList 3 1 := by decide
    have hS : S_skew 0 (subR 0) = true := by decide
    dsimp only [trA, ol1LeafDrivenAsyncIter]
    rw [if_neg hnotL, if_pos hS]
    simp only [sub_self, zero_mul, one_mul, zero_add]
    refine hcubic_1 _ (subR 0) (lf 0 0) (lf 0 1) (lf 0 2) (hin_sub 0) ?_ ?_ ?_
    · rw [if_pos (by decide : lf 0 0 ∈ grLeafList 3 1)]
      exact (hskew_val_of_true 0 (lf 0 0) (by decide)).ge
    · rw [if_pos (by decide : lf 0 1 ∈ grLeafList 3 1)]
      exact (hskew_val_of_true 0 (lf 0 1) (by decide)).ge
    · rw [if_pos (by decide : lf 0 2 ∈ grLeafList 3 1)]
      exact (hskew_val_of_true 0 (lf 0 2) (by decide)).ge
  have hrest0_t2 : (2 : ℝ) / 3 ≤ trA 2 (rest 0) := by
    have hnotL : rest 0 ∉ grLeafList 3 1 := grRestorer_notMem_leaves' 3 0 0
    have hS : S_skew 1 (rest 0) = true := by decide
    change (2 : ℝ) / 3 ≤
      if rest 0 ∈ grLeafList 3 1 then leafTrajSkew 2 (rest 0)
      else if S_skew 1 (rest 0) then
        (1 - 1) * trA 1 (rest 0) + 1 * ol1Step g gL tau (grTree 3 8 1) (fun _ => 0) (trA 1) (rest 0)
      else trA 1 (rest 0)
    rw [if_neg hnotL, if_pos hS]
    simp only [sub_self, zero_mul, one_mul, zero_add]
    exact hunary_1 (trA 1) (rest 0) (subR 0) (grTree_incoming_restorer' 3 8 0 0) hsub0_t1
  have hrest0_t3 : trA 3 (rest 0) = trA 2 (rest 0) := by
    have hnotL : rest 0 ∉ grLeafList 3 1 := grRestorer_notMem_leaves' 3 0 0
    have hS : S_skew 2 (rest 0) = false := by decide
    dsimp only [trA, ol1LeafDrivenAsyncIter]
    rw [if_neg hnotL, hS]
    simp
  have hrest0_t4 : (2 : ℝ) / 3 ≤ trA 4 (rest 0) := by
    have hnotL : rest 0 ∉ grLeafList 3 1 := grRestorer_notMem_leaves' 3 0 0
    have hS : S_skew 3 (rest 0) = false := by decide
    have heq4 : trA 4 (rest 0) = trA 3 (rest 0) := by
      dsimp only [trA, ol1LeafDrivenAsyncIter]
      rw [if_neg hnotL, hS]
      simp
    rw [heq4, hrest0_t3]; exact hrest0_t2
  have htrA_step : ∀ (t : ℕ) (i : Fin (grTreeSize 3 1)),
      i ∉ grLeafList 3 1 → S_skew t i = true →
      trA (t + 1) i = ol1Step g gL tau (grTree 3 8 1) (fun _ => 0) (trA t) i := by
    intro t i hnotL hS
    dsimp only [trA, ol1LeafDrivenAsyncIter]
    rw [if_neg hnotL, if_pos hS]
    ring
  have htrA_leaf : ∀ (t : ℕ) (i : Fin (grTreeSize 3 1)),
      i ∈ grLeafList 3 1 → trA t i = leafTrajSkew t i := by
    intro t i hL
    cases t <;> dsimp only [trA, ol1LeafDrivenAsyncIter] <;> rw [if_pos hL]
  -- Trace `subR 1` at `t = 2` -> `rest 1` at `t = 3, 4`
  have hsub1_t2 : (3 : ℝ) / 5 < trA 2 (subR 1) := by
    rw [htrA_step 1 (subR 1) (by decide) (by decide)]
    refine hcubic_1 (trA 1) (subR 1) (lf 1 0) (lf 1 1) (lf 1 2) (hin_sub 1) ?_ ?_ ?_
    · rw [htrA_leaf 1 (lf 1 0) (by decide)]
      exact (hskew_val_of_true 1 (lf 1 0) (by decide)).ge
    · rw [htrA_leaf 1 (lf 1 1) (by decide)]
      exact (hskew_val_of_true 1 (lf 1 1) (by decide)).ge
    · rw [htrA_leaf 1 (lf 1 2) (by decide)]
      exact (hskew_val_of_true 1 (lf 1 2) (by decide)).ge
  have hrest1_t3 : (2 : ℝ) / 3 ≤ trA 3 (rest 1) := by
    rw [htrA_step 2 (rest 1) (grRestorer_notMem_leaves' 3 0 1) (by decide)]
    exact hunary_1 (trA 2) (rest 1) (subR 1) (grTree_incoming_restorer' 3 8 0 1) hsub1_t2
  have hrest1_t4 : (2 : ℝ) / 3 ≤ trA 4 (rest 1) := by
    have hnotL : rest 1 ∉ grLeafList 3 1 := grRestorer_notMem_leaves' 3 0 1
    have hS : S_skew 3 (rest 1) = false := by decide
    have heq4 : trA 4 (rest 1) = trA 3 (rest 1) := by
      dsimp only [trA, ol1LeafDrivenAsyncIter]
      rw [if_neg hnotL, hS]
      simp
    rw [heq4]; exact hrest1_t3
  -- Trace `subR 2` at `t = 3` -> `rest 2` at `t = 4`
  have hsub2_t3 : (3 : ℝ) / 5 < trA 3 (subR 2) := by
    rw [htrA_step 2 (subR 2) (by decide) (by decide)]
    refine hcubic_1 (trA 2) (subR 2) (lf 2 0) (lf 2 1) (lf 2 2) (hin_sub 2) ?_ ?_ ?_
    · rw [htrA_leaf 2 (lf 2 0) (by decide)]
      exact (hskew_val_of_true 2 (lf 2 0) (by decide)).ge
    · rw [htrA_leaf 2 (lf 2 1) (by decide)]
      exact (hskew_val_of_true 2 (lf 2 1) (by decide)).ge
    · rw [htrA_leaf 2 (lf 2 2) (by decide)]
      exact (hskew_val_of_true 2 (lf 2 2) (by decide)).ge
  have hrest2_t4 : (2 : ℝ) / 3 ≤ trA 4 (rest 2) := by
    rw [htrA_step 3 (rest 2) (grRestorer_notMem_leaves' 3 0 2) (by decide)]
    exact hunary_1 (trA 3) (rest 2) (subR 2) (grTree_incoming_restorer' 3 8 0 2) hsub2_t3
  -- At `t = 5`, top root merges `(rest 0, rest 1, rest 2)` at `t = 4` -> `> 3/5`!
  have hroot_t5 : (3 : ℝ) / 5 < trA 5 (grRootCoord 3 1) := by
    rw [htrA_step 4 (grRootCoord 3 1) (grRoot_notMem_leaves' 3 1) (by decide)]
    have hin_top : (grTree 3 8 1).incoming (grRootCoord 3 1) =
        [⟨.pos, 8, [rest 0, rest 1, rest 2]⟩] := by
      rw [grTree_incoming_root']
      have hfr3 : (List.finRange 3) = [0, 1, 2] := by decide
      rw [hfr3]; rfl
    exact hcubic_1 (trA 4) (grRootCoord 3 1) (rest 0) (rest 1) (rest 2)
      hin_top hrest0_t4 hrest1_t4 hrest2_t4
  exact ⟨HonLeaves, ByzLeaves, leafTrajSkew, S_skew, hdisj, hHon_card, hByz_card,
    hHon_in, hByz_in, hskew_cap,
    (hsync_part 1 leafTrajSkew (fun _ => 0)).2 (fun _ _ => rfl) (fun t => (hskew_cap t).2),
    hroot_t5⟩

/-! ### Composed Arbitrary-`f` Native Arity-`≤ 3`, Multiplicity-`≤ 8` Asynchronous Proposal-Commit BFT Machine (`CTS_14b`) -/

/-- Number of `q`-subsets of `Fin N`. -/
def bftQuorumCount (N q : ℕ) : ℕ :=
  (sublistsOfLen q (List.finRange N)).length

/-- Coordinates owned per logical node `u : Fin N` (`C` private relay trees + `1` proposal + `1` commit). -/
def bftPerNodeSize (d N q L : ℕ) : ℕ :=
  bftQuorumCount N q * grTreeSize d L + 1 + 1

/-- Total physical coordinates of the composed `N`-participant BFT relay-commit hypergraph. -/
def bftMachineSize (d N q L : ℕ) : ℕ :=
  N * bftPerNodeSize d N q L

/-- Logical participant owner `u : Fin N` of physical coordinate `idx`. -/
def bftMachineOwner (d N q L : ℕ) (idx : Fin (bftMachineSize d N q L)) : Fin N :=
  tensorProj N (bftPerNodeSize d N q L) (by simp [bftPerNodeSize]) idx

/-- Physical coordinate of tree node `j` inside logical owner `u`'s `r`-th private quorum tree. -/
def bftTreeCoord (d N q L : ℕ) (u : Fin N) (r : Fin (bftQuorumCount N q))
    (j : Fin (grTreeSize d L)) : Fin (bftMachineSize d N q L) :=
  tensorEmbed N (bftPerNodeSize d N q L) u
    ⟨r.1 * grTreeSize d L + j.1, by
      dsimp [bftPerNodeSize]
      have hr : r.1 + 1 ≤ bftQuorumCount N q := r.2
      have hj : j.1 < grTreeSize d L := j.2
      calc r.1 * grTreeSize d L + j.1 < r.1 * grTreeSize d L + grTreeSize d L :=
          Nat.add_lt_add_left hj _
        _ = (r.1 + 1) * grTreeSize d L := by ring
        _ ≤ bftQuorumCount N q * grTreeSize d L := Nat.mul_le_mul_right _ hr
        _ < bftQuorumCount N q * grTreeSize d L + 1 + 1 := by omega⟩

/-- Physical proposal-latch coordinate of logical participant `u : Fin N`. -/
def bftPropCoord (d N q L : ℕ) (u : Fin N) : Fin (bftMachineSize d N q L) :=
  tensorEmbed N (bftPerNodeSize d N q L) u
    ⟨bftQuorumCount N q * grTreeSize d L, by simp [bftPerNodeSize]⟩

/-- Physical committed-consensus output coordinate of logical participant `u : Fin N`. -/
def bftCommitCoord (d N q L : ℕ) (u : Fin N) : Fin (bftMachineSize d N q L) :=
  tensorEmbed N (bftPerNodeSize d N q L) u
    ⟨bftQuorumCount N q * grTreeSize d L + 1, by simp [bftPerNodeSize]⟩

/-- Pipeline propagation stage `0 .. 2L + 1` of a coordinate in `grTree d m_e L` (`0` on leaves,
`2L + 1` on `grRootCoord d L`). -/
def grNodeStage (d : ℕ) : ∀ (L : ℕ), Fin (grTreeSize d L) → ℕ
  | 0 => fun i => if i.1 = d then 1 else 0
  | L + 1 => fun i =>
    if hi0 : i.1 < d * grTreeSize d L then
      have hn : 0 < grTreeSize d L := by cases L <;> simp [grTreeSize]
      grNodeStage d L ⟨i.1 % grTreeSize d L, Nat.mod_lt _ hn⟩
    else if i.1 < d * grTreeSize d L + d then
      (L + L) + 1 + 1
    else
      (L + L) + 1 + 1 + 1

/-- Complete composed physical hypergraph for `q`-quorum asynchronous BFT on `Fin (bftMachineSize d N q L)`. -/
def bftNativeRelayCommitHypergraph (d m_e N q L : ℕ) :
    OneLawHypergraph (bftMachineSize d N q L) :=
  let P := bftPerNodeSize d N q L
  let C := bftQuorumCount N q
  let S_tr := grTreeSize d L
  have hP : 0 < P := by dsimp [P, bftPerNodeSize]; omega
  have hS : 0 < S_tr := by dsimp [S_tr]; cases L <;> simp [grTreeSize]
  ⟨fun idx =>
    let u : Fin N := ⟨idx.1 / P, (Nat.div_lt_iff_lt_mul hP).2 idx.2⟩
    let loc : ℕ := idx.1 % P
    if hloc : loc < C * S_tr then
      let r : Fin C := ⟨loc / S_tr, (Nat.div_lt_iff_lt_mul hS).2 hloc⟩
      let j : Fin S_tr := ⟨loc % S_tr, Nat.mod_lt _ hS⟩
      if j ∈ grLeafList d L then
        let fs := (sublistsOfLen q (List.finRange N)).get r
        if hfs : 0 < fs.length then
          let slot := (grLeafList d L).idxOf j
          let src := fs.get ⟨slot % fs.length, Nat.mod_lt _ hfs⟩
          [⟨.pos, m_e, [bftPropCoord d N q L src]⟩]
        else
          [⟨.pos, m_e, [bftPropCoord d N q L u]⟩]
      else
        ((grTree d m_e L).incoming j).map (mapTerm (bftTreeCoord d N q L u r))
    else if loc = C * S_tr then
      [⟨.pos, m_e, [bftPropCoord d N q L u, bftPropCoord d N q L u]⟩]
    else
      (List.finRange C).map fun r =>
        ⟨.pos, m_e, [bftTreeCoord d N q L u r (grRootCoord d L)]⟩⟩

/-- True owned Byzantine asynchronous step on `Fin M_tot`: coordinates owned by `Honest` obey the
asynchronous One-Law update (`u = 0`), while coordinates owned by non-honest participants are
overwritten to **arbitrary** `byzVal i ∈ [0, 1)`. -/
noncomputable def ol1OwnedByzAsyncStep {M_tot N : ℕ} (owner : Fin M_tot → Fin N)
    (Honest : Finset (Fin N)) (g gL tau : ℝ) (G : OneLawHypergraph M_tot)
    (S : Fin M_tot → Bool) (r byzVal z : Fin M_tot → ℝ) (i : Fin M_tot) : ℝ :=
  if owner i ∈ Honest then
    if S i then (1 - r i) * z i + r i * ol1Step g gL tau G (fun _ => 0) z i else z i
  else
    byzVal i

/-- `t`-step owned Byzantine asynchronous trajectory on `Fin M_tot`. -/
noncomputable def ol1OwnedByzAsyncIter {M_tot N : ℕ} (owner : Fin M_tot → Fin N)
    (Honest : Finset (Fin N)) (g gL tau : ℝ) (G : OneLawHypergraph M_tot)
    (S : ℕ → Fin M_tot → Bool) (r byzVal : ℕ → Fin M_tot → ℝ) (z0 : Fin M_tot → ℝ) :
    ℕ → Fin M_tot → ℝ
  | 0 => z0
  | t + 1 => ol1OwnedByzAsyncStep owner Honest g gL tau G (S t) (r t) (byzVal t)
      (ol1OwnedByzAsyncIter owner Honest g gL tau G S r byzVal z0 t)

private lemma tensorEmbed_inj {K M : ℕ} {k1 k2 : Fin K} {m1 m2 : Fin M}
    (h : tensorEmbed K M k1 m1 = tensorEmbed K M k2 m2) : k1 = k2 ∧ m1 = m2 := by
  have hv := congrArg Fin.val h
  dsimp [tensorEmbed] at hv
  have hM : 0 < M := Nat.zero_lt_of_lt m1.2
  have hk1 : (k1.1 * M + m1.1) / M = k1.1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt m1.2, Nat.zero_add]
  have hk2 : (k2.1 * M + m2.1) / M = k2.1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt m2.2, Nat.zero_add]
  have hke : k1.1 = k2.1 := by rw [← hk1, hv, hk2]
  exact ⟨Fin.ext hke, Fin.ext (by rw [hke] at hv; omega)⟩

private lemma bftMachineOwner_embed {d N q L : ℕ} (u : Fin N) (loc : Fin (bftPerNodeSize d N q L)) :
    bftMachineOwner d N q L (tensorEmbed N (bftPerNodeSize d N q L) u loc) = u := by
  ext
  dsimp [bftMachineOwner, tensorProj, tensorEmbed]
  have hP : 0 < bftPerNodeSize d N q L := by simp [bftPerNodeSize]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt loc.2, Nat.zero_add]

private lemma bftTreeCoord_inj {d N q L : ℕ} {u1 u2 : Fin N}
    {r1 r2 : Fin (bftQuorumCount N q)} {j1 j2 : Fin (grTreeSize d L)}
    (h : bftTreeCoord d N q L u1 r1 j1 = bftTreeCoord d N q L u2 r2 j2) :
    u1 = u2 ∧ r1 = r2 ∧ j1 = j2 := by
  obtain ⟨hu, hloc⟩ := tensorEmbed_inj h
  have hv := congrArg Fin.val hloc
  dsimp at hv
  have hS : 0 < grTreeSize d L := by cases L <;> simp [grTreeSize]
  have hr1 : (r1.1 * grTreeSize d L + j1.1) / grTreeSize d L = r1.1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hS, Nat.div_eq_of_lt j1.2, Nat.zero_add]
  have hr2 : (r2.1 * grTreeSize d L + j2.1) / grTreeSize d L = r2.1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hS, Nat.div_eq_of_lt j2.2, Nat.zero_add]
  have hre : r1.1 = r2.1 := by rw [← hr1, hv, hr2]
  exact ⟨hu, Fin.ext hre, Fin.ext (by rw [hre] at hv; omega)⟩

private lemma bftIncoming_prop (d m_e N q L : ℕ) (u : Fin N) :
    (bftNativeRelayCommitHypergraph d m_e N q L).incoming (bftPropCoord d N q L u) =
      [⟨.pos, m_e, [bftPropCoord d N q L u, bftPropCoord d N q L u]⟩] := by
  set P := bftPerNodeSize d N q L
  have hP : 0 < P := by dsimp [P, bftPerNodeSize]; omega
  have hdiv : (bftPropCoord d N q L u).1 / P = u.1 := by
    dsimp [bftPropCoord, tensorEmbed]
    have hlt : bftQuorumCount N q * grTreeSize d L < P := by dsimp [P, bftPerNodeSize]; omega
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hlt, Nat.zero_add]
  have hmod : (bftPropCoord d N q L u).1 % P = bftQuorumCount N q * grTreeSize d L := by
    dsimp [bftPropCoord, tensorEmbed]
    have hlt : bftQuorumCount N q * grTreeSize d L < P := by dsimp [P, bftPerNodeSize]; omega
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  dsimp only [bftNativeRelayCommitHypergraph]
  have hnot0 : ¬ (bftPropCoord d N q L u).1 % P < bftQuorumCount N q * grTreeSize d L := by
    rw [hmod]; omega
  rw [dif_neg hnot0, if_pos hmod]
  have hu : (⟨(bftPropCoord d N q L u).1 / P, (Nat.div_lt_iff_lt_mul hP).2 (bftPropCoord d N q L u).2⟩ : Fin N) = u :=
    Fin.ext hdiv
  rw [hu]

private lemma bftIncoming_commit (d m_e N q L : ℕ) (u : Fin N) :
    (bftNativeRelayCommitHypergraph d m_e N q L).incoming (bftCommitCoord d N q L u) =
      (List.finRange (bftQuorumCount N q)).map fun r =>
        ⟨.pos, m_e, [bftTreeCoord d N q L u r (grRootCoord d L)]⟩ := by
  set P := bftPerNodeSize d N q L
  have hP : 0 < P := by dsimp [P, bftPerNodeSize]; omega
  have hdiv : (bftCommitCoord d N q L u).1 / P = u.1 := by
    dsimp [bftCommitCoord, tensorEmbed]
    have hlt : bftQuorumCount N q * grTreeSize d L + 1 < P := by dsimp [P, bftPerNodeSize]; omega
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hlt, Nat.zero_add]
  have hmod : (bftCommitCoord d N q L u).1 % P = bftQuorumCount N q * grTreeSize d L + 1 := by
    dsimp [bftCommitCoord, tensorEmbed]
    have hlt : bftQuorumCount N q * grTreeSize d L + 1 < P := by dsimp [P, bftPerNodeSize]; omega
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  dsimp only [bftNativeRelayCommitHypergraph]
  have hnot0 : ¬ (bftCommitCoord d N q L u).1 % P < bftQuorumCount N q * grTreeSize d L := by
    rw [hmod]; omega
  have hnot1 : (bftCommitCoord d N q L u).1 % P ≠ bftQuorumCount N q * grTreeSize d L := by
    rw [hmod]; omega
  rw [dif_neg hnot0, if_neg hnot1]
  have hu : (⟨(bftCommitCoord d N q L u).1 / P, (Nat.div_lt_iff_lt_mul hP).2 (bftCommitCoord d N q L u).2⟩ : Fin N) = u :=
    Fin.ext hdiv
  rw [hu]

private lemma bftIncoming_tree (d m_e N q L : ℕ) (u : Fin N)
    (r : Fin (bftQuorumCount N q)) (j : Fin (grTreeSize d L)) :
    (bftNativeRelayCommitHypergraph d m_e N q L).incoming (bftTreeCoord d N q L u r j) =
      if j ∈ grLeafList d L then
        let fs := (sublistsOfLen q (List.finRange N)).get r
        if hfs : 0 < fs.length then
          let slot := (grLeafList d L).idxOf j
          let src := fs.get ⟨slot % fs.length, Nat.mod_lt _ hfs⟩
          [⟨.pos, m_e, [bftPropCoord d N q L src]⟩]
        else
          [⟨.pos, m_e, [bftPropCoord d N q L u]⟩]
      else
        ((grTree d m_e L).incoming j).map (mapTerm (bftTreeCoord d N q L u r)) := by
  have hP : 0 < bftPerNodeSize d N q L := by dsimp [bftPerNodeSize]; omega
  have hS : 0 < grTreeSize d L := by cases L <;> simp [grTreeSize]
  have hlt_loc : r.1 * grTreeSize d L + j.1 < bftQuorumCount N q * grTreeSize d L := by
    calc r.1 * grTreeSize d L + j.1 < r.1 * grTreeSize d L + grTreeSize d L := Nat.add_lt_add_left j.2 _
      _ = (r.1 + 1) * grTreeSize d L := by ring
      _ ≤ bftQuorumCount N q * grTreeSize d L := Nat.mul_le_mul_right _ r.2
  have hlt_P : r.1 * grTreeSize d L + j.1 < bftPerNodeSize d N q L := by
    dsimp [bftPerNodeSize]; omega
  have hdiv : (bftTreeCoord d N q L u r j).1 / bftPerNodeSize d N q L = u.1 := by
    dsimp [bftTreeCoord, tensorEmbed]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hlt_P, Nat.zero_add]
  have hmod : (bftTreeCoord d N q L u r j).1 % bftPerNodeSize d N q L = r.1 * grTreeSize d L + j.1 := by
    dsimp [bftTreeCoord, tensorEmbed]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_P]
  have hlt0 : (bftTreeCoord d N q L u r j).1 % bftPerNodeSize d N q L <
      bftQuorumCount N q * grTreeSize d L := by
    rw [hmod]; exact hlt_loc
  dsimp only [bftNativeRelayCommitHypergraph]
  rw [dif_pos hlt0]
  set u_lhs : Fin N :=
    ⟨(bftTreeCoord d N q L u r j).1 / bftPerNodeSize d N q L,
      (Nat.div_lt_iff_lt_mul hP).2 (bftTreeCoord d N q L u r j).2⟩
  set r_lhs : Fin (bftQuorumCount N q) :=
    ⟨((bftTreeCoord d N q L u r j).1 % bftPerNodeSize d N q L) / grTreeSize d L,
      (Nat.div_lt_iff_lt_mul hS).2 hlt0⟩
  set j_lhs : Fin (grTreeSize d L) :=
    ⟨((bftTreeCoord d N q L u r j).1 % bftPerNodeSize d N q L) % grTreeSize d L,
      Nat.mod_lt _ hS⟩
  have hu : u_lhs = u := Fin.ext hdiv
  have hr_eq : r_lhs = r := by
    ext; dsimp [r_lhs]; rw [hmod, Nat.add_comm, Nat.add_mul_div_right _ _ hS, Nat.div_eq_of_lt j.2, Nat.zero_add]
  have hj_eq : j_lhs = j := by
    ext; dsimp [j_lhs]; rw [hmod, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
  change
    (if j_lhs ∈ grLeafList d L then
      let fs := (sublistsOfLen q (List.finRange N)).get r_lhs
      if hfs : 0 < fs.length then
        let slot := (grLeafList d L).idxOf j_lhs
        let src := fs.get ⟨slot % fs.length, Nat.mod_lt _ hfs⟩
        [⟨.pos, m_e, [bftPropCoord d N q L src]⟩]
      else
        [⟨.pos, m_e, [bftPropCoord d N q L u_lhs]⟩]
    else
      ((grTree d m_e L).incoming j_lhs).map (mapTerm (bftTreeCoord d N q L u_lhs r_lhs))) =
    (if j ∈ grLeafList d L then
      let fs := (sublistsOfLen q (List.finRange N)).get r
      if hfs : 0 < fs.length then
        let slot := (grLeafList d L).idxOf j
        let src := fs.get ⟨slot % fs.length, Nat.mod_lt _ hfs⟩
        [⟨.pos, m_e, [bftPropCoord d N q L src]⟩]
      else
        [⟨.pos, m_e, [bftPropCoord d N q L u]⟩]
    else
      ((grTree d m_e L).incoming j).map (mapTerm (bftTreeCoord d N q L u r)))
  rw [hu, hr_eq, hj_eq]

private lemma grNodeStage_child (d L : ℕ) (c : Fin d) (j : Fin (grTreeSize d L)) :
    grNodeStage d (L + 1) (grChildEmbed d L c j) = grNodeStage d L j := by
  have hn : 0 < grTreeSize d L := by cases L <;> simp [grTreeSize]
  have hlt : (grChildEmbed d L c j).1 < d * grTreeSize d L := by
    dsimp [grChildEmbed]
    calc c.1 * grTreeSize d L + j.1 < c.1 * grTreeSize d L + grTreeSize d L :=
        Nat.add_lt_add_left j.2 _
      _ = (c.1 + 1) * grTreeSize d L := by ring
      _ ≤ d * grTreeSize d L := Nat.mul_le_mul_right _ c.2
  dsimp [grNodeStage]
  rw [dif_pos hlt]
  have hj_mod : (grChildEmbed d L c j).1 % grTreeSize d L = j.1 := by
    dsimp [grChildEmbed]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
  have hj_eq : (⟨(grChildEmbed d L c j).1 % grTreeSize d L, Nat.mod_lt _ hn⟩ : Fin (grTreeSize d L)) = j :=
    Fin.ext hj_mod
  rw [hj_eq]

private lemma grNodeStage_eq_zero_of_mem_leaves (d : ℕ) :
    ∀ (L : ℕ) {j : Fin (grTreeSize d L)}, j ∈ grLeafList d L → grNodeStage d L j = 0
  | 0, j, hj => by
    rcases List.mem_map.1 hj with ⟨c, _, rfl⟩
    dsimp [grNodeStage, grBaseLeaf]
    rw [if_neg (Nat.ne_of_lt c.2)]
  | L + 1, j, hj => by
    dsimp [grLeafList] at hj
    rcases List.mem_flatMap.1 hj with ⟨c, _, hm⟩
    rcases List.mem_map.1 hm with ⟨j', hj', rfl⟩
    rw [grNodeStage_child]
    exact grNodeStage_eq_zero_of_mem_leaves d L hj'

private lemma sublistsOfLen_spec4 {α : Type*} :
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
    · obtain ⟨hlen, hnd, hsub⟩ := sublistsOfLen_spec4 hxs_nd hfs'_mem
      have hx_not_fs' : x ∉ fs' := fun h => hx_not (hsub x h)
      refine ⟨by simp [hlen], List.nodup_cons.2 ⟨hx_not_fs', hnd⟩, ?_⟩
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (hsub y hy')
    · obtain ⟨hlen, hnd, hsub⟩ := sublistsOfLen_spec4 hxs_nd hmem_tail
      exact ⟨hlen, hnd, fun y hy => List.mem_cons_of_mem x (hsub y hy)⟩

private lemma exists_sublistsOfLen_index4 {N : ℕ} (q : ℕ) (S : Finset (Fin N))
    (hcard : q ≤ S.card) :
    ∃ r : Fin (bftQuorumCount N q),
      ∀ y ∈ (sublistsOfLen q (List.finRange N)).get r, y ∈ S := by
  have hex : ∀ (q' : ℕ) (l : List (Fin N)) (S' : Finset (Fin N)),
      l.Nodup → (∀ y ∈ S', y ∈ l) → q' ≤ S'.card →
      ∃ fs ∈ sublistsOfLen q' l, ∀ y ∈ fs, y ∈ S' := by
    intro q'
    induction q' with
    | zero => intro _ _ _ _ _; exact ⟨[], by simp [sublistsOfLen], by simp⟩
    | succ q' ih =>
      intro l S' hl hSl hc
      cases l with
      | nil =>
        have hE : S' = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun y hy => List.not_mem_nil (hSl y hy)
        rw [hE, Finset.card_empty] at hc; omega
      | cons x xs =>
        obtain ⟨_, hxs_nd⟩ := List.nodup_cons.1 hl
        by_cases hxS : x ∈ S'
        · set S'' := S'.erase x
          have hsub : ∀ y ∈ S'', y ∈ xs := fun y hy => by
            obtain ⟨hne, hyS⟩ := Finset.mem_erase.1 hy
            rcases List.mem_cons.1 (hSl y hyS) with rfl | hyx
            · exact absurd rfl hne
            · exact hyx
          have hc' : q' ≤ S''.card := by
            have hce : S''.card = S'.card - 1 := Finset.card_erase_of_mem hxS
            omega
          obtain ⟨fs', hfs'_m, hfs'_S⟩ := ih xs S'' hxs_nd hsub hc'
          refine ⟨x :: fs', ?_, fun y hy => ?_⟩
          · simp only [sublistsOfLen, List.mem_append, List.mem_map]; exact Or.inl ⟨fs', hfs'_m, rfl⟩
          · rcases List.mem_cons.1 hy with rfl | hy'
            · exact hxS
            · exact Finset.erase_subset x S' (hfs'_S y hy')
        · have hsub : ∀ y ∈ S', y ∈ xs := fun y hy => by
            rcases List.mem_cons.1 (hSl y hy) with rfl | hyx
            · exact absurd hy hxS
            · exact hyx
          obtain ⟨fs, hfs_m, hfs_S⟩ := exists_sublistsOfLen_aux (q' + 1) xs S' hxs_nd hsub hc
          exact ⟨fs, List.mem_append_right _ hfs_m, hfs_S⟩
  obtain ⟨fs0, hfs0_mem, hfs0_sub⟩ := hex q (List.finRange N) S
    (List.nodup_finRange N) (fun y _ => List.mem_finRange y) hcard
  obtain ⟨idx, hlt, hget⟩ := List.mem_iff_getElem.1 hfs0_mem
  refine ⟨⟨idx, hlt⟩, ?_⟩
  simpa [List.get_eq_getElem, hget] using hfs0_sub
where
  exists_sublistsOfLen_aux : ∀ (q' : ℕ) (l : List (Fin N)) (S' : Finset (Fin N)),
      l.Nodup → (∀ y ∈ S', y ∈ l) → q' ≤ S'.card →
      ∃ fs ∈ sublistsOfLen q' l, ∀ y ∈ fs, y ∈ S'
    | 0, _, _, _, _, _ => ⟨[], by simp [sublistsOfLen], by simp⟩
    | _ + 1, [], S', _, hSl, hc => by
      have hE : S' = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun y hy => List.not_mem_nil (hSl y hy)
      rw [hE, Finset.card_empty] at hc; omega
    | q' + 1, x :: xs, S', hl, hSl, hc => by
      obtain ⟨_, hxs_nd⟩ := List.nodup_cons.1 hl
      by_cases hxS : x ∈ S'
      · set S'' := S'.erase x
        have hsub : ∀ y ∈ S'', y ∈ xs := fun y hy => by
          obtain ⟨hne, hyS⟩ := Finset.mem_erase.1 hy
          rcases List.mem_cons.1 (hSl y hyS) with rfl | hyx
          · exact absurd rfl hne
          · exact hyx
        have hc' : q' ≤ S''.card := by
          have hce : S''.card = S'.card - 1 := Finset.card_erase_of_mem hxS
          omega
        obtain ⟨fs', hfs'_m, hfs'_S⟩ := exists_sublistsOfLen_aux q' xs S'' hxs_nd hsub hc'
        refine ⟨x :: fs', ?_, fun y hy => ?_⟩
        · simp only [sublistsOfLen, List.mem_append, List.mem_map]; exact Or.inl ⟨fs', hfs'_m, rfl⟩
        · rcases List.mem_cons.1 hy with rfl | hy'
          · exact hxS
          · exact Finset.erase_subset x S' (hfs'_S y hy')
      · have hsub : ∀ y ∈ S', y ∈ xs := fun y hy => by
          rcases List.mem_cons.1 (hSl y hy) with rfl | hyx
          · exact absurd hy hxS
          · exact hyx
        obtain ⟨fs, hfs_m, hfs_S⟩ := exists_sublistsOfLen_aux (q' + 1) xs S' hxs_nd hsub hc
        exact ⟨fs, List.mem_append_right _ hfs_m, hfs_S⟩

/-- **`CTS_14b` (Complete Composed Arbitrary-`f` Native Arity-`≤ 3`, Multiplicity-`≤ 8` Asynchronous Proposal-Commit BFT Machine):**
For **ANY** logical population `N`, fault threshold `f`, and relay depth `L : ℕ` satisfying
`2f + 1 ≤ N` and `2f + 1 ≤ 3^(L + 1)` (covering `q = 3, 5, 7, 11` and every odd quorum size!) at
canonical gains `g = 11/32, g_L = 1/2` and `0 ≤ τ ≤ 1/64`, on ONE explicit physical hypergraph
`G_bft = bftNativeRelayCommitHypergraph 3 8 N (2f + 1) L` (`owner = bftMachineOwner 3 N (2f + 1) L`):
1. **Explicit Coordinate Ownership & Native Tier-I Resource Compliance:** Each participant `u : Fin N`
   owns disjoint proposal (`bftPropCoord`), private relay (`bftTreeCoord`), and commit (`bftCommitCoord`)
   coordinates, and **every** coordinate of `G_bft` has strictly distinct factor lists (`Nodup`),
   `e.sign = .pos`, `e.mult ≤ 8`, and **`1 ≤ e.factors.length ≤ 3`**;
2. **Staged Fair-Asynchronous Honest Commit Convergence With Persistent Proposals Under Arbitrary Byzantine Overrides:**
   For ANY `Seed ⊆ Honest` with `2f + 1 ≤ Seed.card` (allowing arbitrarily many `k ≥ 1` initially
   silent conflicting honest participants), when seed proposals start in `[2/3, 1)` and honest relay/commit
   stages receive fair staged full-rate updates across `T_stage 0 .. T_stage (2L + 3)`, **every seed
   proposal persists in `[2/3, 1)` for all `t : ℕ`** and **every honest participant's `bftCommitCoord h`
   converges into `[2/3, 1)` (hence `> 3/5`) for all `t ≥ T_stage (2L + 3)`** despite arbitrary
   time-varying `[0, 1)` Byzantine overrides on all non-honest coordinates;
3. **All-Time Fixed-Support Split-Minority Forgery Wall (`∀ t : ℕ`):** When honest relays/commits
   start at `0`, `ActiveHon.card ≤ f`, `Byz.card ≤ f`, every non-honest participant is in `Byz`, and
   honest proposals outside `ActiveHon ∪ Byz` start at `0`, **every honest `bftCommitCoord h` equals
   exact `0` at every tick `t : ℕ`** under arbitrary asynchronous honest schedules and arbitrary
   time-varying flickering `byzVal t idx ∈ [0, 1)`;
4. **Locally Scoped `|Honest| ≤ 2f + 1` Silent-Honest + Traitor-Abstention Converse (`∀ t : ℕ`):**
   When `Honest.card ≤ 2f + 1`, one honest participant starts with proposal `0`, honest relays/commits
   start at `0`, and traitors abstain (`0`), **every honest `bftCommitCoord h` equals `0` for all `t : ℕ`**. -/
theorem cts14b_composed_arbitrary_f_native_arity3_mult8_async_bft_relay_commit_machine
    (N f L : ℕ) (hN_quorum : 2 * f + 1 ≤ N) (hL_cap : 2 * f + 1 ≤ 3 ^ (L + 1))
    (g gL tau : ℝ) (hg : g = 11 / 32) (hgL : gL = 1 / 2)
    (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 64) :
    let q := 2 * f + 1
    let M_tot := bftMachineSize 3 N q L
    let G_bft := bftNativeRelayCommitHypergraph 3 8 N q L
    let owner := bftMachineOwner 3 N q L
    let propC := bftPropCoord 3 N q L
    let treeC := bftTreeCoord 3 N q L
    let commitC := bftCommitCoord 3 N q L
    1 ≤ bftQuorumCount N q ∧
    (∀ u : Fin N,
      owner (propC u) = u ∧ owner (commitC u) = u ∧ propC u ≠ commitC u ∧
      ∀ (r : Fin (bftQuorumCount N q)) (j : Fin (grTreeSize 3 L)), owner (treeC u r j) = u) ∧
    (∀ idx : Fin M_tot,
      ((G_bft.incoming idx).map OneLawTerm.factors).Nodup ∧
      ∀ e ∈ G_bft.incoming idx,
        e.sign = TermSign.pos ∧ e.mult ≤ 8 ∧ 1 ≤ e.factors.length ∧ e.factors.length ≤ 3) ∧
    (∀ (Seed Honest : Finset (Fin N)) (T_stage : ℕ → ℕ)
        (t_sched : Fin M_tot → ℕ) (S : ℕ → Fin M_tot → Bool)
        (r byzVal : ℕ → Fin M_tot → ℝ) (z0 : Fin M_tot → ℝ),
      Seed ⊆ Honest →
      2 * f + 1 ≤ Seed.card →
      (∀ t i, 0 < r t i) → (∀ t i, r t i ≤ 1) →
      (∀ t i, 0 ≤ byzVal t i) → (∀ t i, byzVal t i < 1) →
      (∀ i, 0 ≤ z0 i) → (∀ i, z0 i < 1) →
      (∀ s ∈ Seed, (2 : ℝ) / 3 ≤ z0 (propC s)) →
      (∀ h ∈ Honest,
        (∀ (rq : Fin (bftQuorumCount N q)) (j : Fin (grTreeSize 3 L)),
          let st := grNodeStage 3 L j
          T_stage st ≤ t_sched (treeC h rq j) ∧
          t_sched (treeC h rq j) < T_stage (st + 1) ∧
          S (t_sched (treeC h rq j)) (treeC h rq j) = true ∧
          r (t_sched (treeC h rq j)) (treeC h rq j) = 1) ∧
        (T_stage (2 * L + 2) ≤ t_sched (commitC h) ∧
          t_sched (commitC h) < T_stage (2 * L + 3) ∧
          S (t_sched (commitC h)) (commitC h) = true ∧
          r (t_sched (commitC h)) (commitC h) = 1)) →
      (∀ (t : ℕ), ∀ s ∈ Seed,
        (2 : ℝ) / 3 ≤ ol1OwnedByzAsyncIter owner Honest g gL tau G_bft S r byzVal z0 t (propC s) ∧
        ol1OwnedByzAsyncIter owner Honest g gL tau G_bft S r byzVal z0 t (propC s) < 1) ∧
      (∀ t : ℕ, T_stage (2 * L + 3) ≤ t → ∀ h ∈ Honest,
        (3 : ℝ) / 5 < ol1OwnedByzAsyncIter owner Honest g gL tau G_bft S r byzVal z0 t (commitC h) ∧
        (2 : ℝ) / 3 ≤ ol1OwnedByzAsyncIter owner Honest g gL tau G_bft S r byzVal z0 t (commitC h) ∧
        ol1OwnedByzAsyncIter owner Honest g gL tau G_bft S r byzVal z0 t (commitC h) < 1)) ∧
    (∀ (ActiveHon Byz Honest : Finset (Fin N))
        (S : ℕ → Fin M_tot → Bool) (r byzVal : ℕ → Fin M_tot → ℝ) (z0 : Fin M_tot → ℝ),
      ActiveHon.card ≤ f → Byz.card ≤ f →
      (∀ u : Fin N, u ∉ Honest → u ∈ Byz) →
      (∀ u : Fin N, u ∉ ActiveHon ∪ Byz → z0 (propC u) = 0) →
      (∀ h ∈ Honest,
        (∀ (rq : Fin (bftQuorumCount N q)) (j : Fin (grTreeSize 3 L)), z0 (treeC h rq j) = 0) ∧
        z0 (commitC h) = 0) →
      ∀ (t : ℕ), ∀ h ∈ Honest,
        ol1OwnedByzAsyncIter owner Honest g gL tau G_bft S r byzVal z0 t (commitC h) = 0) ∧
    (∀ (Honest : Finset (Fin N))
        (S : ℕ → Fin M_tot → Bool) (r byzVal : ℕ → Fin M_tot → ℝ) (z0 : Fin M_tot → ℝ),
      Honest.card ≤ 2 * f + 1 →
      (∃ h0 ∈ Honest, z0 (propC h0) = 0) →
      (∀ u : Fin N, u ∉ Honest → z0 (propC u) = 0 ∧ ∀ t : ℕ, byzVal t (propC u) = 0) →
      (∀ h ∈ Honest,
        (∀ (rq : Fin (bftQuorumCount N q)) (j : Fin (grTreeSize 3 L)), z0 (treeC h rq j) = 0) ∧
        z0 (commitC h) = 0) →
      ∀ (t : ℕ), ∀ h ∈ Honest,
        ol1OwnedByzAsyncIter owner Honest g gL tau G_bft S r byzVal z0 t (commitC h) = 0) := by
  dsimp only
  set q := 2 * f + 1
  set M_tot := bftMachineSize 3 N q L
  set G_bft := bftNativeRelayCommitHypergraph 3 8 N q L
  set owner := bftMachineOwner 3 N q L
  set propC := bftPropCoord 3 N q L
  set treeC := bftTreeCoord 3 N q L
  set commitC := bftCommitCoord 3 N q L
  obtain ⟨_, hcts12_all⟩ :=
    cts12_unrestored_cubic_decay_vs_all_depth_2L_minus_1_gain_restored_quorum_tree_margin
      g gL tau hg hgL htau0 htau1
  obtain ⟨⟨hleaf_len, hleaf_nd, htree_wf⟩, _, _, _⟩ := hcts12_all L
  have hqc_pos : 1 ≤ bftQuorumCount N q := by
    have hq_univ : q ≤ (Finset.univ : Finset (Fin N)).card := by simpa [q] using hN_quorum
    obtain ⟨r_any, _⟩ := exists_sublistsOfLen_index4 q Finset.univ hq_univ
    have hlt_r := r_any.2
    omega
  -- Part 1: Explicit ownership & coordinate distinctness
  have hown : ∀ u : Fin N,
      owner (propC u) = u ∧ owner (commitC u) = u ∧ propC u ≠ commitC u ∧
      ∀ (rq : Fin (bftQuorumCount N q)) (j : Fin (grTreeSize 3 L)), owner (treeC u rq j) = u := by
    intro u
    refine ⟨bftMachineOwner_embed u _, bftMachineOwner_embed u _, ?_,
      fun rq j => bftMachineOwner_embed u _⟩
    intro heq
    obtain ⟨_, hloc⟩ := tensorEmbed_inj heq
    have hv := congrArg Fin.val hloc
    dsimp at hv; omega
  -- Part 2: Global native resource compliance (`Nodup`, `.pos`, `m ≤ 8`, `1 ≤ k ≤ 3`)
  have hwf_all : ∀ idx : Fin M_tot,
      ((G_bft.incoming idx).map OneLawTerm.factors).Nodup ∧
      ∀ e ∈ G_bft.incoming idx,
        e.sign = TermSign.pos ∧ e.mult ≤ 8 ∧ 1 ≤ e.factors.length ∧ e.factors.length ≤ 3 := by
    intro idx
    set P := bftPerNodeSize 3 N q L
    set C := bftQuorumCount N q
    set S_tr := grTreeSize 3 L
    have hP : 0 < P := by dsimp [P, bftPerNodeSize]; omega
    have hS : 0 < S_tr := by dsimp [S_tr]; cases L <;> simp [grTreeSize]
    dsimp [G_bft, bftNativeRelayCommitHypergraph]
    split_ifs with hloc hleaf hfs hprop
    · refine ⟨by simp, fun e he => ?_⟩
      simp only [List.mem_singleton] at he; subst he; simp
    · refine ⟨by simp, fun e he => ?_⟩
      simp only [List.mem_singleton] at he; subst he; simp
    · set u : Fin N := ⟨idx.1 / P, (Nat.div_lt_iff_lt_mul hP).2 idx.2⟩
      set rq : Fin C := ⟨(idx.1 % P) / S_tr, (Nat.div_lt_iff_lt_mul hS).2 hloc⟩
      set j : Fin S_tr := ⟨(idx.1 % P) % S_tr, Nat.mod_lt _ hS⟩
      obtain ⟨hnd_j, hwf_j⟩ := htree_wf j
      refine ⟨?_, ?_⟩
      · have hmap_f :
            ((((grTree 3 8 L).incoming j).map (mapTerm (bftTreeCoord 3 N q L u rq))).map
              OneLawTerm.factors) =
            (((grTree 3 8 L).incoming j).map OneLawTerm.factors).map
              (List.map (bftTreeCoord 3 N q L u rq)) := by
          rw [List.map_map, List.map_map]; rfl
        rw [hmap_f]
        exact hnd_j.map (List.map_injective_iff.2 fun _ _ h => (bftTreeCoord_inj h).2.2)
      · intro e' he'
        rcases List.mem_map.1 he' with ⟨e, he, rfl⟩
        obtain ⟨hs, hm, hl1, hl3⟩ := hwf_j e he
        dsimp [mapTerm]
        simp [hs, hm, hl1, hl3]
    · refine ⟨by simp, fun e he => ?_⟩
      simp only [List.mem_singleton] at he; subst he; simp
    · set u : Fin N := ⟨idx.1 / P, (Nat.div_lt_iff_lt_mul hP).2 idx.2⟩
      refine ⟨?_, ?_⟩
      · rw [List.map_map]
        refine (List.nodup_finRange C).map fun r1 r2 h => ?_
        dsimp [Function.comp_apply] at h
        have h1 := List.cons.inj h
        exact (bftTreeCoord_inj h1.1).2.1
      · intro e he
        rcases List.mem_map.1 he with ⟨_, _, rfl⟩
        simp
  have hexc_all : ∀ (idx : Fin M_tot), ∀ e ∈ G_bft.incoming idx, e.sign = TermSign.pos :=
    fun idx e he => (hwf_all idx).2 e he |>.1
  -- Box `[0, 1)` invariant for `ol1OwnedByzAsyncIter`
  have hstep_box : ∀ (z : Fin M_tot → ℝ), (∀ j, 0 ≤ z j) → ∀ i : Fin M_tot,
      0 ≤ ol1Step g gL tau G_bft (fun _ => 0) z i ∧
      ol1Step g gL tau G_bft (fun _ => 0) z i < 1 := by
    intro z hz_nn i
    have hD_nn : 0 ≤ G_bft.denomSum z i := by
      unfold OneLawHypergraph.denomSum
      exact List.sum_nonneg fun v hv => by
        rcases List.mem_map.1 hv with ⟨e, _, rfl⟩
        exact mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
    have hSD : G_bft.signedSum z i = G_bft.denomSum z i := by
      unfold OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      congr 1
      refine List.map_congr_left fun e he => ?_
      have hev_nn : 0 ≤ e.evalProd z := by
        unfold OneLawTerm.evalProd
        exact List.prod_nonneg fun v hv => by
          rcases List.mem_map.1 hv with ⟨k, _, rfl⟩; exact hz_nn k
      rw [hexc_all i e he, abs_of_nonneg hev_nn]
      simp [TermSign.toReal]
    have hg_pos : 0 < g := by rw [hg]; norm_num
    have hgL_pos : 0 < gL := by rw [hgL]; norm_num
    have hy0 : 0 ≤ ol1Target g gL G_bft (fun _ => 0) z i := by
      unfold ol1Target; rw [hSD]; simp only [zero_add, abs_zero, add_zero]
      have hd : 0 < gL + g * G_bft.denomSum z i := by
        have : 0 ≤ g * G_bft.denomSum z i := mul_nonneg hg_pos.le hD_nn; linarith
      exact div_nonneg (mul_nonneg hg_pos.le hD_nn) hd.le
    have hy1 : ol1Target g gL G_bft (fun _ => 0) z i < 1 := by
      unfold ol1Target; rw [hSD]; simp only [zero_add, abs_zero, add_zero]
      have hd : 0 < gL + g * G_bft.denomSum z i := by
        have : 0 ≤ g * G_bft.denomSum z i := mul_nonneg hg_pos.le hD_nn; linarith
      rw [div_lt_one hd]; linarith
    unfold ol1Step
    exact ⟨shrinkTau_nonneg_of_nonneg' htau0 hy0, shrinkTau_lt_one_of_lt_one' htau0 hy0 hy1⟩
  -- Monotone persistence helper for any `Honest`-owned coordinate once `ol1Step ≥ thr`
  have hpersist_hon : ∀ (Honest : Finset (Fin N)) (S : ℕ → Fin M_tot → Bool)
      (r byzVal : ℕ → Fin M_tot → ℝ) (z0 : Fin M_tot → ℝ)
      (idx : Fin M_tot) (thr : ℝ) (t_hit T_next : ℕ),
      owner idx ∈ Honest →
      (∀ t i, 0 < r t i) → (∀ t i, r t i ≤ 1) →
      t_hit < T_next →
      S t_hit idx = true →
      r t_hit idx = 1 →
      (∀ t : ℕ, t_hit ≤ t →
        thr ≤ ol1Step g gL tau G_bft (fun _ => 0)
          (ol1OwnedByzAsyncIter owner Honest g gL tau G_bft S r byzVal z0 t) idx) →
      ∀ t : ℕ, T_next ≤ t →
        thr ≤ ol1OwnedByzAsyncIter owner Honest g gL tau G_bft S r byzVal z0 t idx := by
    intro Honest S r byzVal z0 idx thr t_hit T_next hidx_hon hr0 hr1 hlt hS_hit hr_hit hstep_ge
    have hat_succ : thr ≤
        ol1OwnedByzAsyncIter owner Honest g gL tau G_bft S r byzVal z0 (t_hit + 1) idx := by
      dsimp only [ol1OwnedByzAsyncIter, ol1OwnedByzAsyncStep]
      rw [if_pos hidx_hon, if_pos hS_hit, hr_hit]
      have hst := hstep_ge t_hit le_rfl
      linarith
    have hfrom_succ : ∀ d : ℕ,
        thr ≤ ol1OwnedByzAsyncIter owner Honest g gL tau G_bft S r byzVal z0 (t_hit + 1 + d) idx := by
      intro d; induction d with
      | zero => simpa using hat_succ
      | succ d ih =>
        rw [← Nat.add_assoc]
        set tt := t_hit + 1 + d
        dsimp only [ol1OwnedByzAsyncIter, ol1OwnedByzAsyncStep]
        rw [if_pos hidx_hon]
        split_ifs with hSt
        · have hst := hstep_ge tt (by omega)
          have hr_p : 0 ≤ r tt idx := (hr0 tt idx).le
          have h1r : 0 ≤ 1 - r tt idx := sub_nonneg.2 (hr1 tt idx)
          nlinarith
        · exact ih
    intro t ht
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (lt_of_lt_of_le hlt ht : t_hit + 1 ≤ t)
    have hd' : t = t_hit + 1 + d := by omega
    rw [hd']; exact hfrom_succ d
  -- Single-node lower-bound helpers on `G_bft` (`m = 8, g = 11/32, gL = 1/2, tau ≤ 1/64`)
  have hstep_dyad_23 : ∀ (z : Fin M_tot → ℝ) (u : Fin N),
      (2 : ℝ) / 3 ≤ z (propC u) →
      (2 : ℝ) / 3 ≤ ol1Step g gL tau G_bft (fun _ => 0) z (propC u) := by
    intro z u hzu
    set P := z (propC u) * (z (propC u) * 1)
    have hP_ge : (4 : ℝ) / 9 ≤ P := by
      dsimp [P]; rw [mul_one]; have := mul_le_mul hzu hzu (by norm_num) (by linarith); linarith
    have hP_nn : 0 ≤ P := by linarith
    have hT : ol1Target g gL G_bft (fun _ => 0) z (propC u) = (g * (8 * P)) / (gL + g * (8 * P)) := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      rw [bftIncoming_prop]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, OneLawTerm.evalProd,
        List.prod_cons, List.prod_nil, TermSign.toReal, one_mul, add_zero, zero_add, abs_zero]
      change (g * (8 * P)) / (gL + g * (8 * |P|)) = (g * (8 * P)) / (gL + g * (8 * P))
      rw [abs_of_nonneg hP_nn]
    have hden : 0 < gL + g * (8 * P) := by rw [hg, hgL]; linarith
    have hT_ge : (22 : ℝ) / 31 ≤ ol1Target g gL G_bft (fun _ => 0) z (propC u) := by
      rw [hT, le_div_iff₀ hden, hg, hgL]; linarith
    unfold ol1Step shrinkTau
    rw [if_pos (by linarith)]; linarith
  have hstep_unary_23 : ∀ (z : Fin M_tot → ℝ) (dst src : Fin M_tot),
      G_bft.incoming dst = [⟨.pos, 8, [src]⟩] →
      (3 : ℝ) / 5 < z src →
      (2 : ℝ) / 3 ≤ ol1Step g gL tau G_bft (fun _ => 0) z dst := by
    intro z dst src hin hsrc
    set P := z src * 1
    have hP_gt : (3 : ℝ) / 5 < P := by dsimp [P]; linarith
    have hP_nn : 0 ≤ P := by linarith
    have hT : ol1Target g gL G_bft (fun _ => 0) z dst = (g * (8 * P)) / (gL + g * (8 * P)) := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      rw [hin]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, OneLawTerm.evalProd,
        List.prod_cons, List.prod_nil, TermSign.toReal, one_mul, add_zero, zero_add, abs_zero]
      change (g * (8 * P)) / (gL + g * (8 * |P|)) = (g * (8 * P)) / (gL + g * (8 * P))
      rw [abs_of_nonneg hP_nn]
    have hden : 0 < gL + g * (8 * P) := by rw [hg, hgL]; linarith
    have hT_gt : (33 : ℝ) / 43 < ol1Target g gL G_bft (fun _ => 0) z dst := by
      rw [hT, lt_div_iff₀ hden, hg, hgL]; linarith
    unfold ol1Step shrinkTau
    rw [if_pos (by linarith)]; linarith
  have hstep_cubic_margin : ∀ (z : Fin M_tot → ℝ) (dst a0 a1 a2 : Fin M_tot),
      G_bft.incoming dst = [⟨.pos, 8, [a0, a1, a2]⟩] →
      (2 : ℝ) / 3 ≤ z a0 → (2 : ℝ) / 3 ≤ z a1 → (2 : ℝ) / 3 ≤ z a2 →
      (2745 : ℝ) / 4544 ≤ ol1Step g gL tau G_bft (fun _ => 0) z dst := by
    intro z dst a0 a1 a2 hin h0 h1 h2
    set P := z a0 * (z a1 * (z a2 * 1))
    have h12 : (4 : ℝ) / 9 ≤ z a1 * (z a2 * 1) := by
      rw [mul_one]; have := mul_le_mul h1 h2 (by linarith) (by linarith); linarith
    have hP_ge : (8 : ℝ) / 27 ≤ P := by
      dsimp [P]; have := mul_le_mul h0 h12 (by norm_num) (by linarith); linarith
    have hP_nn : 0 ≤ P := by linarith
    have hT : ol1Target g gL G_bft (fun _ => 0) z dst = (g * (8 * P)) / (gL + g * (8 * P)) := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      rw [hin]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, OneLawTerm.evalProd,
        List.prod_cons, List.prod_nil, TermSign.toReal, one_mul, add_zero, zero_add, abs_zero]
      change (g * (8 * P)) / (gL + g * (8 * |P|)) = (g * (8 * P)) / (gL + g * (8 * P))
      rw [abs_of_nonneg hP_nn]
    have hden : 0 < gL + g * (8 * P) := by rw [hg, hgL]; linarith
    have hT_ge : (44 : ℝ) / 71 ≤ ol1Target g gL G_bft (fun _ => 0) z dst := by
      rw [hT, le_div_iff₀ hden, hg, hgL]; linarith
    unfold ol1Step shrinkTau
    rw [if_pos (by linarith)]; linarith
  -- Part 3: Staged fair-asynchronous convergence under arbitrary Byzantine overrides
  have hconv : ∀ (Seed Honest : Finset (Fin N)) (T_stage : ℕ → ℕ)
      (t_sched : Fin M_tot → ℕ) (S : ℕ → Fin M_tot → Bool)
      (r byzVal : ℕ → Fin M_tot → ℝ) (z0 : Fin M_tot → ℝ),
      Seed ⊆ Honest →
      2 * f + 1 ≤ Seed.card →
      (∀ t i, 0 < r t i) → (∀ t i, r t i ≤ 1) →
      (∀ t i, 0 ≤ byzVal t i) → (∀ t i, byzVal t i < 1) →
      (∀ i, 0 ≤ z0 i) → (∀ i, z0 i < 1) →
      (∀ s ∈ Seed, (2 : ℝ) / 3 ≤ z0 (propC s)) →
      (∀ h ∈ Honest,
        (∀ (rq : Fin (bftQuorumCount N q)) (j : Fin (grTreeSize 3 L)),
          let st := grNodeStage 3 L j
          T_stage st ≤ t_sched (treeC h rq j) ∧
          t_sched (treeC h rq j) < T_stage (st + 1) ∧
          S (t_sched (treeC h rq j)) (treeC h rq j) = true ∧
          r (t_sched (treeC h rq j)) (treeC h rq j) = 1) ∧
        (T_stage (2 * L + 2) ≤ t_sched (commitC h) ∧
          t_sched (commitC h) < T_stage (2 * L + 3) ∧
          S (t_sched (commitC h)) (commitC h) = true ∧
          r (t_sched (commitC h)) (commitC h) = 1)) →
      (∀ (t : ℕ), ∀ s ∈ Seed,
        (2 : ℝ) / 3 ≤ ol1OwnedByzAsyncIter owner Honest g gL tau G_bft S r byzVal z0 t (propC s) ∧
        ol1OwnedByzAsyncIter owner Honest g gL tau G_bft S r byzVal z0 t (propC s) < 1) ∧
      (∀ t : ℕ, T_stage (2 * L + 3) ≤ t → ∀ h ∈ Honest,
        (3 : ℝ) / 5 < ol1OwnedByzAsyncIter owner Honest g gL tau G_bft S r byzVal z0 t (commitC h) ∧
        (2 : ℝ) / 3 ≤ ol1OwnedByzAsyncIter owner Honest g gL tau G_bft S r byzVal z0 t (commitC h) ∧
        ol1OwnedByzAsyncIter owner Honest g gL tau G_bft S r byzVal z0 t (commitC h) < 1) := by
    intro Seed Honest T_stage t_sched S r byzVal z0 hSeed_sub hSeed_card
      hr0 hr1 hbyz0 hbyz1 hz0_nn hz0_lt1 hz0_seed hfair
    set tr := ol1OwnedByzAsyncIter owner Honest g gL tau G_bft S r byzVal z0
    have hbox_seed : ∀ t : ℕ,
        (∀ i : Fin M_tot, 0 ≤ tr t i ∧ tr t i < 1) ∧
        (∀ s ∈ Seed, (2 : ℝ) / 3 ≤ tr t (propC s)) := by
      intro t; induction t with
      | zero => exact ⟨fun i => ⟨hz0_nn i, hz0_lt1 i⟩, hz0_seed⟩
      | succ t ih =>
        refine ⟨fun i => ?_, fun s hs => ?_⟩
        · dsimp only [tr, ol1OwnedByzAsyncIter, ol1OwnedByzAsyncStep]
          split_ifs with hH hSi
          · obtain ⟨hs0, hs1⟩ := hstep_box (tr t) (fun j => (ih.1 j).1) i
            have hr_p : 0 < r t i := hr0 t i
            have h1r : 0 ≤ 1 - r t i := sub_nonneg.2 (hr1 t i)
            have hzi0 : 0 ≤ tr t i := (ih.1 i).1
            have hzi1 : tr t i < 1 := (ih.1 i).2
            refine ⟨by nlinarith, ?_⟩
            calc (1 - r t i) * tr t i + r t i * ol1Step g gL tau G_bft (fun _ => 0) (tr t) i
                < (1 - r t i) * 1 + r t i * 1 := by
                  have := mul_lt_mul_of_pos_left hs1 hr_p
                  have := mul_le_mul_of_nonneg_left hzi1.le h1r
                  linarith
              _ = 1 := by ring
          · exact ih.1 i
          · exact ⟨hbyz0 t i, hbyz1 t i⟩
        · have hs_hon : owner (propC s) ∈ Honest := by
            rw [(hown s).1]; exact hSeed_sub hs
          dsimp only [tr, ol1OwnedByzAsyncIter, ol1OwnedByzAsyncStep]
          rw [if_pos hs_hon]
          split_ifs with hSi
          · have hst := hstep_dyad_23 (tr t) s (ih.2 s hs)
            have hprev := ih.2 s hs
            have hr_p : 0 ≤ r t (propC s) := (hr0 t _).le
            have h1r : 0 ≤ 1 - r t (propC s) := sub_nonneg.2 (hr1 t _)
            nlinarith
          · exact ih.2 s hs
    have hseed_persist : ∀ (t : ℕ), ∀ s ∈ Seed,
        (2 : ℝ) / 3 ≤ tr t (propC s) ∧ tr t (propC s) < 1 :=
      fun t s hs => ⟨(hbox_seed t).2 s hs, ((hbox_seed t).1 (propC s)).2⟩
    obtain ⟨r0, hr0_sub⟩ := exists_sublistsOfLen_index4 q Seed hSeed_card
    have hfs0_mem : (sublistsOfLen q (List.finRange N)).get r0 ∈ sublistsOfLen q (List.finRange N) :=
      List.get_mem _ r0
    obtain ⟨hfs0_len, _, _⟩ := sublistsOfLen_spec4 (List.nodup_finRange N) hfs0_mem
    have hfs0_pos : 0 < ((sublistsOfLen q (List.finRange N)).get r0).length := by
      rw [hfs0_len]; dsimp [q]; omega
    refine ⟨hseed_persist, fun t ht_fin h hh => ?_⟩
    -- 1. All leaves of `h`'s `r0`-th tree reach `≥ 2/3` by `T_stage 1`
    have hleaves_up : ∀ v ∈ grLeafList 3 L, ∀ s_t : ℕ, T_stage 1 ≤ s_t →
        (2 : ℝ) / 3 ≤ tr s_t (treeC h r0 v) := by
      intro v hv_leaf s_t hst
      obtain ⟨ht_lo, ht_hi, hS_tr, hr_one⟩ := (hfair h hh).1 r0 v
      have hst0 : grNodeStage 3 L v = 0 := grNodeStage_eq_zero_of_mem_leaves 3 L hv_leaf
      rw [hst0] at ht_lo ht_hi
      refine hpersist_hon Honest S r byzVal z0 (treeC h r0 v) (2 / 3)
        (t_sched (treeC h r0 v)) (T_stage 1)
        (by rw [(hown h).2.2.2 r0 v]; exact hh) hr0 hr1 ht_hi hS_tr hr_one
        (fun tau_t _ => ?_) s_t hst
      set fs0 := (sublistsOfLen q (List.finRange N)).get r0
      set slot := (grLeafList 3 L).idxOf v
      set src := fs0.get ⟨slot % fs0.length, Nat.mod_lt _ hfs0_pos⟩
      have hsrc_mem : src ∈ fs0 := List.get_mem fs0 _
      have hsrc_seed : src ∈ Seed := hr0_sub src hsrc_mem
      have hin_v : G_bft.incoming (treeC h r0 v) = [⟨.pos, 8, [propC src]⟩] := by
        dsimp [G_bft, treeC, propC]
        rw [bftIncoming_tree, if_pos hv_leaf, dif_pos hfs0_pos]
      have hprop_gt : (3 : ℝ) / 5 < tr tau_t (propC src) := by
        have := (hbox_seed tau_t).2 src hsrc_seed; linarith
      exact hstep_unary_23 (tr tau_t) (treeC h r0 v) (propC src) hin_v hprop_gt
    -- 2. General subtree induction across depth `L' ≤ L` for any embedding `emb : Fin (grTreeSize 3 L') → Fin M_tot`
    have hsubtree_up : ∀ (L' : ℕ) (emb : Fin (grTreeSize 3 L') → Fin M_tot),
        (∀ j, owner (emb j) = h) →
        (∀ j, j ∉ grLeafList 3 L' →
          G_bft.incoming (emb j) = ((grTree 3 8 L').incoming j).map (mapTerm emb)) →
        (∀ j,
          let st := grNodeStage 3 L' j
          T_stage st ≤ t_sched (emb j) ∧
          t_sched (emb j) < T_stage (st + 1) ∧
          S (t_sched (emb j)) (emb j) = true ∧
          r (t_sched (emb j)) (emb j) = 1) →
        (∀ v ∈ grLeafList 3 L', ∀ s_t : ℕ, T_stage 1 ≤ s_t → (2 : ℝ) / 3 ≤ tr s_t (emb v)) →
        ∀ s_t : ℕ, T_stage (2 * L' + 2) ≤ s_t →
          (2745 : ℝ) / 4544 ≤ tr s_t (emb (grRootCoord 3 L')) := by
      intro L'; induction L' with
      | zero =>
        intro emb h_own h_in h_sch h_lf s_t hst
        have hroot_not : grRootCoord 3 0 ∉ grLeafList 3 0 := grRoot_notMem_leaves' 3 0
        have hst_root : grNodeStage 3 0 (grRootCoord 3 0) = 1 := rfl
        obtain ⟨hlo, hhi, hS_tr, hr_one⟩ := h_sch (grRootCoord 3 0)
        rw [hst_root] at hlo hhi
        refine hpersist_hon Honest S r byzVal z0 (emb (grRootCoord 3 0)) (2745 / 4544)
          (t_sched (emb (grRootCoord 3 0))) (T_stage 2)
          (by rw [h_own]; exact hh) hr0 hr1 hhi hS_tr hr_one (fun tau_t htau_lo => ?_) s_t hst
        have hT1 : T_stage 1 ≤ tau_t := hlo.trans htau_lo
        have hfr3 : (List.finRange 3) = [0, 1, 2] := by decide
        have hin_r : G_bft.incoming (emb (grRootCoord 3 0)) =
            [⟨.pos, 8, [emb (grBaseLeaf 3 0), emb (grBaseLeaf 3 1), emb (grBaseLeaf 3 2)]⟩] := by
          rw [h_in _ hroot_not]
          dsimp [grTree, grRootCoord, mapTerm]
          rw [hfr3]; rfl
        exact hstep_cubic_margin (tr tau_t) _ _ _ _ hin_r
          (h_lf _ (by dsimp [grLeafList]; rw [hfr3]; simp) tau_t hT1)
          (h_lf _ (by dsimp [grLeafList]; rw [hfr3]; simp) tau_t hT1)
          (h_lf _ (by dsimp [grLeafList]; rw [hfr3]; simp) tau_t hT1)
      | succ L' ih =>
        intro emb h_own h_in h_sch h_lf s_t hst
        -- First lift each child subtree `c : Fin 3` via `emb ∘ grChildEmbed 3 L' c`
        have hsub_roots : ∀ (c : Fin 3) (tau_t : ℕ), T_stage (2 * L' + 2) ≤ tau_t →
            (2745 : ℝ) / 4544 ≤ tr tau_t (emb (grChildEmbed 3 L' c (grRootCoord 3 L'))) := by
          intro c
          refine ih (emb ∘ grChildEmbed 3 L' c)
            (fun j => h_own _)
            (fun j hj_not => ?_)
            (fun j => ?_)
            (fun v hv => h_lf _ ((grChildEmbed_mem_leafList_iff 3 L' c v).2 hv))
          · have hj_not' : grChildEmbed 3 L' c j ∉ grLeafList 3 (L' + 1) :=
              fun h => hj_not ((grChildEmbed_mem_leafList_iff 3 L' c j).1 h)
            rw [Function.comp_apply, h_in _ hj_not']
            have hn : 0 < grTreeSize 3 L' := by cases L' <;> simp [grTreeSize]
            have hlt : (grChildEmbed 3 L' c j).1 < 3 * grTreeSize 3 L' := by
              dsimp [grChildEmbed]
              calc c.1 * grTreeSize 3 L' + j.1 < c.1 * grTreeSize 3 L' + grTreeSize 3 L' :=
                  Nat.add_lt_add_left j.2 _
                _ = (c.1 + 1) * grTreeSize 3 L' := by ring
                _ ≤ 3 * grTreeSize 3 L' := Nat.mul_le_mul_right _ c.2
            have hc_div : (c.1 * grTreeSize 3 L' + j.1) / grTreeSize 3 L' = c.1 := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt j.2, Nat.zero_add]
            have hj_mod : (c.1 * grTreeSize 3 L' + j.1) % grTreeSize 3 L' = j.1 := by
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
            have hc_eq : (⟨(grChildEmbed 3 L' c j).1 / grTreeSize 3 L',
                (Nat.div_lt_iff_lt_mul hn).2 hlt⟩ : Fin 3) = c :=
              Fin.ext (by dsimp [grChildEmbed]; exact hc_div)
            have hj_eq : (⟨(grChildEmbed 3 L' c j).1 % grTreeSize 3 L', Nat.mod_lt _ hn⟩ :
                Fin (grTreeSize 3 L')) = j :=
              Fin.ext (by dsimp [grChildEmbed]; exact hj_mod)
            dsimp only [grTree]
            rw [dif_pos hlt, hc_eq, hj_eq, List.map_map]
            refine List.map_congr_left fun e _ => ?_
            dsimp [Function.comp_apply, mapTerm]
            rw [List.map_map]
          · have hst_eq := grNodeStage_child 3 L' c j
            have hsch_c := h_sch (grChildEmbed 3 L' c j)
            dsimp only at hsch_c ⊢
            rw [hst_eq] at hsch_c
            exact hsch_c
        -- Next lift the 3 restorers at stage `2 * L' + 2` -> `≥ 2/3` by `T_stage (2 * L' + 3)`
        have hrest_up : ∀ (c : Fin 3) (tau_t : ℕ), T_stage (2 * L' + 3) ≤ tau_t →
            (2 : ℝ) / 3 ≤ tr tau_t (emb (grRestorerEmbed 3 L' c)) := by
          intro c tau_t htau_3
          have hst_rest : grNodeStage 3 (L' + 1) (grRestorerEmbed 3 L' c) = 2 * L' + 2 := by
            have hnot0 : ¬ (grRestorerEmbed 3 L' c).1 < 3 * grTreeSize 3 L' := by
              dsimp [grRestorerEmbed]; omega
            have hlt1 : (grRestorerEmbed 3 L' c).1 < 3 * grTreeSize 3 L' + 3 := by
              dsimp [grRestorerEmbed]; omega
            dsimp [grNodeStage]
            rw [dif_neg hnot0, if_pos hlt1]; omega
          obtain ⟨hlo, hhi, hS_tr, hr_one⟩ := h_sch (grRestorerEmbed 3 L' c)
          rw [hst_rest] at hlo hhi
          refine hpersist_hon Honest S r byzVal z0 (emb (grRestorerEmbed 3 L' c)) (2 / 3)
            (t_sched (emb (grRestorerEmbed 3 L' c))) (T_stage (2 * L' + 3))
            (by rw [h_own]; exact hh) hr0 hr1 hhi hS_tr hr_one (fun u_t hu_lo => ?_) tau_t htau_3
          have hin_rest : G_bft.incoming (emb (grRestorerEmbed 3 L' c)) =
              [⟨.pos, 8, [emb (grChildEmbed 3 L' c (grRootCoord 3 L'))]⟩] := by
            rw [h_in _ (grRestorer_notMem_leaves' 3 L' c), grTree_incoming_restorer']
            rfl
          have hsub_gt : (3 : ℝ) / 5 < tr u_t (emb (grChildEmbed 3 L' c (grRootCoord 3 L'))) := by
            have := hsub_roots c u_t (hlo.trans hu_lo); linarith
          exact hstep_unary_23 (tr u_t) _ _ hin_rest hsub_gt
        -- Finally lift `grRootCoord 3 (L' + 1)` at stage `2 * L' + 3` -> `≥ 2745/4544` by `T_stage (2 * (L' + 1) + 2)`
        have hst_top : grNodeStage 3 (L' + 1) (grRootCoord 3 (L' + 1)) = 2 * L' + 3 := by
          have hnot0 : ¬ (grRootCoord 3 (L' + 1)).1 < 3 * grTreeSize 3 L' := by
            dsimp [grRootCoord]; omega
          have hnot1 : ¬ (grRootCoord 3 (L' + 1)).1 < 3 * grTreeSize 3 L' + 3 := by
            dsimp [grRootCoord]; omega
          dsimp [grNodeStage]
          rw [dif_neg hnot0, if_neg hnot1]; omega
        obtain ⟨hlo, hhi, hS_tr, hr_one⟩ := h_sch (grRootCoord 3 (L' + 1))
        rw [hst_top] at hlo hhi
        have hidx_fin : 2 * (L' + 1) + 2 = (2 * L' + 3) + 1 := by omega
        rw [hidx_fin] at hst
        refine hpersist_hon Honest S r byzVal z0 (emb (grRootCoord 3 (L' + 1))) (2745 / 4544)
          (t_sched (emb (grRootCoord 3 (L' + 1)))) (T_stage ((2 * L' + 3) + 1))
          (by rw [h_own]; exact hh) hr0 hr1 hhi hS_tr hr_one (fun u_t hu_lo => ?_) s_t hst
        have hT3 : T_stage (2 * L' + 3) ≤ u_t := hlo.trans hu_lo
        have hfr3 : (List.finRange 3) = [0, 1, 2] := by decide
        have hin_top : G_bft.incoming (emb (grRootCoord 3 (L' + 1))) =
            [⟨.pos, 8, [emb (grRestorerEmbed 3 L' 0), emb (grRestorerEmbed 3 L' 1),
              emb (grRestorerEmbed 3 L' 2)]⟩] := by
          rw [h_in _ (grRoot_notMem_leaves' 3 (L' + 1)), grTree_incoming_root']
          dsimp [mapTerm]; rw [hfr3]; rfl
        exact hstep_cubic_margin (tr u_t) _ _ _ _ hin_top
          (hrest_up 0 u_t hT3) (hrest_up 1 u_t hT3) (hrest_up 2 u_t hT3)
    have htree_r0_up := hsubtree_up L (treeC h r0)
      (fun j => (hown h).2.2.2 r0 j)
      (fun j hj_not => by
        dsimp [G_bft, treeC]
        rw [bftIncoming_tree, if_neg hj_not])
      (fun j => (hfair h hh).1 r0 j)
      hleaves_up
    -- 3. Lift `commitC h` at stage `2 * L + 2` -> `≥ 2/3` by `T_stage (2 * L + 3)`
    obtain ⟨hc_lo, hc_hi, hc_S, hc_r⟩ := (hfair h hh).2
    have hcommit_ge : (2 : ℝ) / 3 ≤ tr t (commitC h) := by
      refine hpersist_hon Honest S r byzVal z0 (commitC h) (2 / 3)
        (t_sched (commitC h)) (T_stage (2 * L + 3))
        (by rw [(hown h).2.1]; exact hh) hr0 hr1 hc_hi hc_S hc_r (fun u_t hu_lo => ?_) t ht_fin
      have hroot_ge : (2745 : ℝ) / 4544 ≤ tr u_t (treeC h r0 (grRootCoord 3 L)) :=
        htree_r0_up u_t (hc_lo.trans hu_lo)
      have hSD_c : G_bft.signedSum (tr u_t) (commitC h) = G_bft.denomSum (tr u_t) (commitC h) := by
        unfold OneLawHypergraph.signedSum OneLawHypergraph.denomSum
        congr 1
        refine List.map_congr_left fun e he => ?_
        have hev_nn : 0 ≤ e.evalProd (tr u_t) := by
          unfold OneLawTerm.evalProd
          exact List.prod_nonneg fun v hv => by
            rcases List.mem_map.1 hv with ⟨k, _, rfl⟩; exact ((hbox_seed u_t).1 k).1
        rw [hexc_all _ e he, abs_of_nonneg hev_nn]; simp [TermSign.toReal]
      have hS_ge : 8 * ((2745 : ℝ) / 4544) ≤ G_bft.signedSum (tr u_t) (commitC h) := by
        unfold OneLawHypergraph.signedSum
        dsimp [G_bft, commitC]
        rw [bftIncoming_commit, List.map_map]
        set f_val : Fin (bftQuorumCount N q) → ℝ :=
          fun rq => 8 * (tr u_t (treeC h rq (grRootCoord 3 L)) * 1)
        have hmap_eq :
            ((List.finRange (bftQuorumCount N q)).map
              ((fun e : OneLawTerm M_tot => e.sign.toReal * (e.mult : ℝ) * e.evalProd (tr u_t)) ∘
                fun rq => ⟨.pos, 8, [treeC h rq (grRootCoord 3 L)]⟩)) =
            ((List.finRange (bftQuorumCount N q)).map f_val) := by
          refine List.map_congr_left fun rq _ => ?_
          dsimp [Function.comp_apply, OneLawTerm.evalProd, TermSign.toReal, f_val]
          ring
        rw [hmap_eq]
        have hf_nn : ∀ rq, 0 ≤ f_val rq := fun rq => by
          dsimp [f_val]; have := ((hbox_seed u_t).1 (treeC h rq (grRootCoord 3 L))).1; linarith
        have hlist_le : ∀ (l : List (Fin (bftQuorumCount N q))), r0 ∈ l →
            f_val r0 ≤ (l.map f_val).sum := by
          intro l; induction l with
          | nil => intro hm; cases hm
          | cons a as ih_l =>
            intro hm
            simp only [List.map_cons, List.sum_cons]
            have has_nn : 0 ≤ (as.map f_val).sum := List.sum_nonneg fun v hv => by
              rcases List.mem_map.1 hv with ⟨x, _, rfl⟩; exact hf_nn x
            rcases List.mem_cons.1 hm with rfl | htail
            · linarith
            · have := ih_l htail; have := hf_nn a; linarith
        have hr0_le : f_val r0 ≤ ((List.finRange (bftQuorumCount N q)).map f_val).sum :=
          hlist_le (List.finRange (bftQuorumCount N q)) (List.mem_finRange r0)
        dsimp [f_val] at hr0_le
        linarith
      set X := G_bft.signedSum (tr u_t) (commitC h)
      have hden_X : 0 < gL + g * X := by rw [hg, hgL]; linarith
      have hT_c : ol1Target g gL G_bft (fun _ => 0) (tr u_t) (commitC h) =
          (g * X) / (gL + g * X) := by
        unfold ol1Target; rw [← hSD_c]; dsimp [X]; simp
      have hT_gt : (33 : ℝ) / 43 < ol1Target g gL G_bft (fun _ => 0) (tr u_t) (commitC h) := by
        rw [hT_c, lt_div_iff₀ hden_X, hg, hgL]; linarith
      unfold ol1Step shrinkTau
      rw [if_pos (by linarith)]; linarith
    exact ⟨by linarith, hcommit_ge, ((hbox_seed t).1 (commitC h)).2⟩
  -- Unified all-time `0`-preservation lemma covering BOTH Part 3 (Fixed-Support Forgery Wall) & Part 4 (Abstention Converse)
  have hzero_unified : ∀ (SupSet Honest : Finset (Fin N))
      (S : ℕ → Fin M_tot → Bool) (r byzVal : ℕ → Fin M_tot → ℝ) (z0 : Fin M_tot → ℝ),
      SupSet.card ≤ 2 * f →
      (∀ u : Fin N, u ∉ SupSet →
        ∀ t : ℕ, ol1OwnedByzAsyncIter owner Honest g gL tau G_bft S r byzVal z0 t (propC u) = 0) →
      (∀ h ∈ Honest,
        (∀ (rq : Fin (bftQuorumCount N q)) (j : Fin (grTreeSize 3 L)), z0 (treeC h rq j) = 0) ∧
        z0 (commitC h) = 0) →
      ∀ (t : ℕ), ∀ h ∈ Honest,
        ol1OwnedByzAsyncIter owner Honest g gL tau G_bft S r byzVal z0 t (commitC h) = 0 := by
    intro SupSet Honest S r byzVal z0 hSup_card hprop_zero hinit_zero
    set tr := ol1OwnedByzAsyncIter owner Honest g gL tau G_bft S r byzVal z0
    -- Helper: any Honest-owned coordinate starting at `0` whose `ol1Step` is `0` for all `t` stays `0` for all `t`
    have hstay_zero : ∀ (idx : Fin M_tot),
        owner idx ∈ Honest →
        z0 idx = 0 →
        (∀ t : ℕ, ol1Step g gL tau G_bft (fun _ => 0) (tr t) idx = 0) →
        ∀ t : ℕ, tr t idx = 0 := by
      intro idx hidx_hon hz0_idx hstep0 t
      induction t with
      | zero => exact hz0_idx
      | succ t ih =>
        dsimp only [tr, ol1OwnedByzAsyncIter, ol1OwnedByzAsyncStep]
        rw [if_pos hidx_hon]
        split_ifs
        · change (1 - r t idx) * tr t idx + r t idx * ol1Step g gL tau G_bft (fun _ => 0) (tr t) idx = 0
          rw [ih, hstep0 t]; ring
        · exact ih
    -- Recursive zero-propagation up an Honest-owned embedded `grTree 3 8 L'`
    have hsubtree_zero : ∀ (L' : ℕ) (emb : Fin (grTreeSize 3 L') → Fin M_tot),
        (∀ j, owner (emb j) ∈ Honest) →
        (∀ j, z0 (emb j) = 0) →
        (∀ j, j ∉ grLeafList 3 L' →
          G_bft.incoming (emb j) = ((grTree 3 8 L').incoming j).map (mapTerm emb)) →
        (∃ v ∈ grLeafList 3 L', ∀ t : ℕ, tr t (emb v) = 0) →
        ∀ t : ℕ, tr t (emb (grRootCoord 3 L')) = 0 := by
      intro L'; induction L' with
      | zero =>
        rintro emb h_own h_z0 h_in ⟨v, hv_mem, hv_zero⟩
        refine hstay_zero (emb (grRootCoord 3 0)) (h_own _) (h_z0 _) fun t => ?_
        apply ol1Step_exactDarkRest_of_gatedTerms g gL tau htau0 _ (fun _ => 0) _ _ rfl
        intro e he _
        rw [h_in _ (grRoot_notMem_leaves' 3 0)] at he
        dsimp [grTree, grRootCoord, mapTerm] at he
        simp only [List.mem_singleton] at he
        subst he
        exact ⟨emb v, List.mem_map.2 ⟨v, hv_mem, rfl⟩, hv_zero t⟩
      | succ L' ih =>
        rintro emb h_own h_z0 h_in ⟨v, hv_mem, hv_zero⟩
        dsimp [grLeafList] at hv_mem
        rcases List.mem_flatMap.1 hv_mem with ⟨c0, _, hj_mem⟩
        rcases List.mem_map.1 hj_mem with ⟨v_sub, hv_sub_mem, rfl⟩
        have hsub_zero : ∀ t : ℕ, tr t (emb (grChildEmbed 3 L' c0 (grRootCoord 3 L'))) = 0 := by
          refine ih (emb ∘ grChildEmbed 3 L' c0)
            (fun j => h_own _)
            (fun j => h_z0 _)
            (fun j hj_not => ?_)
            ⟨v_sub, hv_sub_mem, hv_zero⟩
          have hj_not' : grChildEmbed 3 L' c0 j ∉ grLeafList 3 (L' + 1) :=
            fun h => hj_not ((grChildEmbed_mem_leafList_iff 3 L' c0 j).1 h)
          rw [Function.comp_apply, h_in _ hj_not']
          have hn : 0 < grTreeSize 3 L' := by cases L' <;> simp [grTreeSize]
          have hlt : (grChildEmbed 3 L' c0 j).1 < 3 * grTreeSize 3 L' := by
            dsimp [grChildEmbed]
            calc c0.1 * grTreeSize 3 L' + j.1 < c0.1 * grTreeSize 3 L' + grTreeSize 3 L' :=
                Nat.add_lt_add_left j.2 _
              _ = (c0.1 + 1) * grTreeSize 3 L' := by ring
              _ ≤ 3 * grTreeSize 3 L' := Nat.mul_le_mul_right _ c0.2
          have hc_div : (c0.1 * grTreeSize 3 L' + j.1) / grTreeSize 3 L' = c0.1 := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt j.2, Nat.zero_add]
          have hj_mod : (c0.1 * grTreeSize 3 L' + j.1) % grTreeSize 3 L' = j.1 := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
          have hc_eq : (⟨(grChildEmbed 3 L' c0 j).1 / grTreeSize 3 L',
              (Nat.div_lt_iff_lt_mul hn).2 hlt⟩ : Fin 3) = c0 :=
            Fin.ext (by dsimp [grChildEmbed]; exact hc_div)
          have hj_eq : (⟨(grChildEmbed 3 L' c0 j).1 % grTreeSize 3 L', Nat.mod_lt _ hn⟩ :
              Fin (grTreeSize 3 L')) = j :=
            Fin.ext (by dsimp [grChildEmbed]; exact hj_mod)
          dsimp only [grTree]
          rw [dif_pos hlt, hc_eq, hj_eq, List.map_map]
          refine List.map_congr_left fun e _ => ?_
          dsimp [Function.comp_apply, mapTerm]; rw [List.map_map]
        have hrest_zero : ∀ t : ℕ, tr t (emb (grRestorerEmbed 3 L' c0)) = 0 := by
          refine hstay_zero (emb (grRestorerEmbed 3 L' c0)) (h_own _) (h_z0 _) fun t => ?_
          apply ol1Step_exactDarkRest_of_gatedTerms g gL tau htau0 _ (fun _ => 0) _ _ rfl
          intro e he _
          rw [h_in _ (grRestorer_notMem_leaves' 3 L' c0), grTree_incoming_restorer'] at he
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at he
          subst he
          exact ⟨emb (grChildEmbed 3 L' c0 (grRootCoord 3 L')), List.mem_cons_self, hsub_zero t⟩
        refine hstay_zero (emb (grRootCoord 3 (L' + 1))) (h_own _) (h_z0 _) fun t => ?_
        apply ol1Step_exactDarkRest_of_gatedTerms g gL tau htau0 _ (fun _ => 0) _ _ rfl
        intro e he _
        rw [h_in _ (grRoot_notMem_leaves' 3 (L' + 1)), grTree_incoming_root'] at he
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at he
        subst he
        refine ⟨emb (grRestorerEmbed 3 L' c0), ?_, hrest_zero t⟩
        dsimp [mapTerm]
        exact List.mem_map.2 ⟨grRestorerEmbed 3 L' c0,
          List.mem_map.2 ⟨c0, List.mem_finRange c0, rfl⟩, rfl⟩
    intro t h hh
    have hroots_all_zero : ∀ (rq : Fin (bftQuorumCount N q)) (s_t : ℕ),
        tr s_t (treeC h rq (grRootCoord 3 L)) = 0 := by
      intro rq
      set fs := (sublistsOfLen q (List.finRange N)).get rq
      have hfs_mem : fs ∈ sublistsOfLen q (List.finRange N) := List.get_mem _ rq
      obtain ⟨hfs_len, hfs_nd, _⟩ := sublistsOfLen_spec4 (List.nodup_finRange N) hfs_mem
      have hcard_fs : fs.toFinset.card = q := by
        rw [List.toFinset_card_of_nodup hfs_nd, hfs_len]
      have hlt_card : SupSet.card < fs.toFinset.card := by
        rw [hcard_fs]; dsimp [q]; omega
      have hnot_sub : ¬ (fs.toFinset ⊆ SupSet) :=
        fun hsub => not_le_of_gt hlt_card (Finset.card_le_card hsub)
      obtain ⟨u_r, hu_in, hu_not⟩ := Finset.not_subset.1 hnot_sub
      have hu_fs : u_r ∈ fs := List.mem_toFinset.1 hu_in
      set idx_u := fs.idxOf u_r
      have hidx_lt_fs : idx_u < fs.length := List.idxOf_lt_length_of_mem hu_fs
      have hidx_lt_leaves : idx_u < (grLeafList 3 L).length := by
        rw [hleaf_len]; rw [hfs_len] at hidx_lt_fs; exact lt_of_lt_of_le hidx_lt_fs hL_cap
      set v_r := (grLeafList 3 L).get ⟨idx_u, hidx_lt_leaves⟩
      have hvr_mem : v_r ∈ grLeafList 3 L := List.get_mem _ _
      have hslot_eq : (grLeafList 3 L).idxOf v_r = idx_u :=
        List.Nodup.idxOf_getElem hleaf_nd idx_u hidx_lt_leaves
      have hfs_pos : 0 < fs.length := by rw [hfs_len]; dsimp [q]; omega
      have hmod_eq : idx_u % fs.length = idx_u := Nat.mod_eq_of_lt hidx_lt_fs
      have hsrc_eq : fs.get ⟨((grLeafList 3 L).idxOf v_r) % fs.length, Nat.mod_lt _ hfs_pos⟩ = u_r := by
        have hfin : (⟨((grLeafList 3 L).idxOf v_r) % fs.length, Nat.mod_lt _ hfs_pos⟩ : Fin fs.length) =
            ⟨idx_u, hidx_lt_fs⟩ := Fin.ext (by dsimp; rw [hslot_eq, hmod_eq])
        rw [hfin]
        exact List.getElem_idxOf hidx_lt_fs
      have hvr_zero : ∀ s_t : ℕ, tr s_t (treeC h rq v_r) = 0 := by
        refine hstay_zero (treeC h rq v_r) (by rw [(hown h).2.2.2]; exact hh)
          ((hinit_zero h hh).1 rq v_r) fun s_t => ?_
        apply ol1Step_exactDarkRest_of_gatedTerms g gL tau htau0 _ (fun _ => 0) _ _ rfl
        intro e he _
        dsimp [G_bft, treeC] at he
        rw [bftIncoming_tree, if_pos hvr_mem, dif_pos hfs_pos] at he
        simp only [List.mem_singleton] at he
        subst he
        rw [hsrc_eq]
        exact ⟨propC u_r, List.mem_cons_self, hprop_zero u_r hu_not s_t⟩
      exact hsubtree_zero L (treeC h rq)
        (fun j => by rw [(hown h).2.2.2]; exact hh)
        (fun j => (hinit_zero h hh).1 rq j)
        (fun j hj_not => by dsimp [G_bft, treeC]; rw [bftIncoming_tree, if_neg hj_not])
        ⟨v_r, hvr_mem, hvr_zero⟩
    refine hstay_zero (commitC h) (by rw [(hown h).2.1]; exact hh) ((hinit_zero h hh).2)
      (fun s_t => ?_) t
    apply ol1Step_exactDarkRest_of_gatedTerms g gL tau htau0 _ (fun _ => 0) _ _ rfl
    intro e he _
    dsimp [G_bft, commitC] at he
    rw [bftIncoming_commit] at he
    rcases List.mem_map.1 he with ⟨rq, _, rfl⟩
    exact ⟨treeC h rq (grRootCoord 3 L), List.mem_cons_self, hroots_all_zero rq s_t⟩
  -- Deduce Part 3 (Fixed-Support Forgery Wall) & Part 4 (Abstention Converse) from `hzero_unified`
  have hforge : ∀ (ActiveHon Byz Honest : Finset (Fin N))
      (S : ℕ → Fin M_tot → Bool) (r byzVal : ℕ → Fin M_tot → ℝ) (z0 : Fin M_tot → ℝ),
      ActiveHon.card ≤ f → Byz.card ≤ f →
      (∀ u : Fin N, u ∉ Honest → u ∈ Byz) →
      (∀ u : Fin N, u ∉ ActiveHon ∪ Byz → z0 (propC u) = 0) →
      (∀ h ∈ Honest,
        (∀ (rq : Fin (bftQuorumCount N q)) (j : Fin (grTreeSize 3 L)), z0 (treeC h rq j) = 0) ∧
        z0 (commitC h) = 0) →
      ∀ (t : ℕ), ∀ h ∈ Honest,
        ol1OwnedByzAsyncIter owner Honest g gL tau G_bft S r byzVal z0 t (commitC h) = 0 := by
    intro ActiveHon Byz Honest S r byzVal z0 hAct hByz hByz_compl hz0_prop hinit_zero
    have hcard_u : (ActiveHon ∪ Byz).card ≤ 2 * f := by
      calc (ActiveHon ∪ Byz).card ≤ ActiveHon.card + Byz.card := Finset.card_union_le _ _
        _ ≤ f + f := Nat.add_le_add hAct hByz
        _ = 2 * f := by omega
    refine hzero_unified (ActiveHon ∪ Byz) Honest S r byzVal z0 hcard_u (fun u hu_not t => ?_) hinit_zero
    have hu_hon : u ∈ Honest := by
      by_contra hnh; exact hu_not (Finset.mem_union_right _ (hByz_compl u hnh))
    induction t with
    | zero => exact hz0_prop u hu_not
    | succ t ih =>
      dsimp only [ol1OwnedByzAsyncIter, ol1OwnedByzAsyncStep]
      have hown_u : owner (propC u) ∈ Honest := by rw [(hown u).1]; exact hu_hon
      rw [if_pos hown_u]
      split_ifs
      · have hst0 : ol1Step g gL tau G_bft (fun _ => 0)
            (ol1OwnedByzAsyncIter owner Honest g gL tau G_bft S r byzVal z0 t) (propC u) = 0 := by
          apply ol1Step_exactDarkRest_of_gatedTerms g gL tau htau0 _ (fun _ => 0) _ _ rfl
          intro e he _
          dsimp [G_bft, propC] at he
          rw [bftIncoming_prop, List.mem_singleton] at he
          subst he
          exact ⟨propC u, List.mem_cons_self, ih⟩
        rw [ih, hst0]; ring
      · exact ih
  have habst : ∀ (Honest : Finset (Fin N))
      (S : ℕ → Fin M_tot → Bool) (r byzVal : ℕ → Fin M_tot → ℝ) (z0 : Fin M_tot → ℝ),
      Honest.card ≤ 2 * f + 1 →
      (∃ h0 ∈ Honest, z0 (propC h0) = 0) →
      (∀ u : Fin N, u ∉ Honest → z0 (propC u) = 0 ∧ ∀ t : ℕ, byzVal t (propC u) = 0) →
      (∀ h ∈ Honest,
        (∀ (rq : Fin (bftQuorumCount N q)) (j : Fin (grTreeSize 3 L)), z0 (treeC h rq j) = 0) ∧
        z0 (commitC h) = 0) →
      ∀ (t : ℕ), ∀ h ∈ Honest,
        ol1OwnedByzAsyncIter owner Honest g gL tau G_bft S r byzVal z0 t (commitC h) = 0 := by
    rintro Honest S r byzVal z0 hHon_card ⟨h0, hh0_mem, hh0_z0⟩ hbyz_abst hinit_zero
    set SupSet := Honest.erase h0
    have hSup_card : SupSet.card ≤ 2 * f := by
      have hce : SupSet.card = Honest.card - 1 := Finset.card_erase_of_mem hh0_mem
      have hpos : 1 ≤ Honest.card := Finset.card_pos.2 ⟨h0, hh0_mem⟩
      omega
    refine hzero_unified SupSet Honest S r byzVal z0 hSup_card (fun u hu_not t => ?_) hinit_zero
    by_cases huH : u ∈ Honest
    · have hu_eq : u = h0 := by
        by_contra hne; exact hu_not (Finset.mem_erase.2 ⟨hne, huH⟩)
      subst hu_eq
      induction t with
      | zero => exact hh0_z0
      | succ t ih =>
        dsimp only [ol1OwnedByzAsyncIter, ol1OwnedByzAsyncStep]
        have hown_u : owner (propC u) ∈ Honest := by rw [(hown u).1]; exact huH
        rw [if_pos hown_u]
        split_ifs
        · have hst0 : ol1Step g gL tau G_bft (fun _ => 0)
              (ol1OwnedByzAsyncIter owner Honest g gL tau G_bft S r byzVal z0 t) (propC u) = 0 := by
            apply ol1Step_exactDarkRest_of_gatedTerms g gL tau htau0 _ (fun _ => 0) _ _ rfl
            intro e he _
            dsimp [G_bft, propC] at he
            rw [bftIncoming_prop, List.mem_singleton] at he
            subst he
            exact ⟨propC u, List.mem_cons_self, ih⟩
          rw [ih, hst0]; ring
        · exact ih
    · induction t with
      | zero => exact (hbyz_abst u huH).1
      | succ t _ =>
        dsimp only [ol1OwnedByzAsyncIter, ol1OwnedByzAsyncStep]
        have hown_nh : owner (propC u) ∉ Honest := by rw [(hown u).1]; exact huH
        rw [if_neg hown_nh]
        exact (hbyz_abst u huH).2 t
  exact ⟨hqc_pos, hown, hwf_all, hconv, hforge, habst⟩

end Arche.Phase.CTS13_14_ArityAndAsyncBFT
