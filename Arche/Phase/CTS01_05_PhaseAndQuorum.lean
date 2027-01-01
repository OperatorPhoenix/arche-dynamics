import Mathlib
import Arche.Core
import Arche.Calculus.CausalEmergenceAndReadout
import Arche.Core.Async
import Arche.Core.CEGAR
import Arche.Calculus.SteeringFoundations3

/-!
# Canonical Positive-Shrinkage Phase Diagrams, Quorum Margin Walls, Broken-Symmetry Convergence & Multi-Rate Semiconjugacy Spans

Machine-checked (`0 sorry`, `[Classical.choice, Quot.sound, propext]` only, `100%` `clean_law: true`
`NO DATA` / `law` extent) formal closure of five foundational dynamical and structural questions for
the canonical saturating multilinear hypergraph equation with positive deadzone shrinkage `τ` and
heterogeneous relaxation rates `r_i ∈ (0, 1]`:

1. **`CTS_01` (§1 — Exact Positive-Shrinkage `Δ(τ) = 1 + 8τ` Saddle-Node Phase Diagram & Rate Invariance):**
   - Closed-form saddle-node tangency state `zStar(τ) = (1 - 4τ + √(1 + 8τ)) / 4 ∈ (0, 1 - τ)` and
     critical load `cStar(m_s, τ) = m_s * zStar(τ)² * (1 - τ - zStar(τ)) / (zStar(τ) + τ)`.
   - Derivative-free polynomial factorization proving `cCurve(m_s, τ, z) ≤ cStar(m_s, τ)` for ALL `z > 0`
     (with equality iff `z = zStar(τ)`), exact `τ = 0` continuity (`zStar(0) = 1/2`, `cStar(m_s, 0) = m_s / 4`),
     strict `cStar(m_s, τ) < m_s / 4` shift for `τ > 0`, rate-invariant positive fixed-point `iff`
     across all `r ∈ (0, 1]`, all-time `[zStar(τ), 1)` survival for `c ≤ cStar(m_s, τ)`, and
     uniform finite-step collapse to exact `0` for `c > cStar(m_s, τ)` (`τ > 0`).
2. **`CTS_02` (§2 — Excitable Bistable Oscillators Under `τ > 0`):**
   - Quiet-origin micro-noise attraction (`|ol1Target| ≤ τ ⟹ z_i' = (1 - r_i) z_i`) coexisting
     bistably with all-time non-decaying finite-amplitude travelling waves on arbitrary-length
     `M`-phase positive-cone rings (`M ≥ 2`).
3. **`CTS_03` (§3 — Universal 1-Hop Quorum Margin Ceiling `≤ (d / (K - d)) τ` & Multi-Hop `⌈log_d K⌉` Depth Wall):**
   - Double-counting theorem over arbitrary non-negative input amplitudes proving that EVERY 1-hop
     arity-`≤ d` (`d < K`) positive-cone `OneLawHypergraph` keeping `(K - 1)`-subsets silent after
     `shrinkTau` has full-`K` output universally capped at `≤ (d / (K - d)) * τ` regardless of
     edge count, multiplicities `m_e`, or pure-denominator shunts.
   - Inductive active-cone theorem proving that at `τ = 0`, any depth-`L` arity-`≤ d` positive-cone
     hypergraph (including arbitrary recurrent loops and pure shunts) with `d ^ L < K` keeping
     `(K - 1)`-subsets at `0` outputs `0` on `z_all` (`K ≤ d ^ L`).
4. **`CTS_04` (§4 — Broken-Symmetry TDMA Slot Crystallization & Conflicting-Honest Async BFT Convergence):**
   - On one `S_M`-symmetric `M`-oscillator shared-bus hypergraph, identical amplitudes lock all
     oscillators into permanent clone equality, whereas concurrent contended starts with broken
     amplitude symmetry extinguish all `M - 1` weaker contenders in 1 tick and converge into an
     eternal, collision-free, period-`M` round-robin TDMA cycle across all `t ≥ 1`.
   - Fair asynchronous convergence from **conflicting honest initial states** (`Seed` at `≥ zhi`,
     `Honest \ Seed` at `0` or mixed values) into unanimous `[zhi, 1)` agreement despite arbitrary
     equivocating traitor surges, paired with the sharp `2f < 2f + 1` split-honest forgery wall.
5. **`CTS_05` (§5 — Multi-Rate Cross-Domain Semiconjugacy Spans (`N_A ≠ N_B`) & Summary Collision vs. `CEGAR`):**
   - Exact all-time trajectory alignment `iterA t iA = iterB t iB` across unequal system sizes
     `N_A ≠ N_B` and heterogeneous rates `r_0 ∘ π` whenever `(G_A, π_A)` and `(G_B, π_B)` form an
     equitable span over `(G_0, r_0)`.
   - Constructive `G_chain` vs. `G_fork` collision pair (`N ≥ 4`) sharing identical node/edge/sign/
     arity/multiplicity/self-loop counts and `t = 0, 1` latch readouts yet suffering opposite `t = 2`
     survival vs. collapse, separated in one step by `cegarRefineStep`.
-/

set_option autoImplicit false

namespace Arche.Phase.CTS01_05_PhaseAndQuorum

open Real Finset
open scoped BigOperators
open Arche.Core
open Arche.Calculus.CausalEmergenceAndReadout
open Arche.Core.Async
open Arche.Core.CEGAR

/-! ## §1. `CTS_01` — Exact Positive-Shrinkage (`Δ(τ) = 1 + 8τ`) & Multi-Rate Saddle-Node Phase Diagram -/

/-- Exact positive-shrinkage saddle-node tangency state `z*(τ) = (1 - 4τ + √(1 + 8τ)) / 4`. -/
noncomputable def zStar (tau : ℝ) : ℝ :=
  (1 - 4 * tau + Real.sqrt (1 + 8 * tau)) / 4

/-- Load curve `c(z) = m_s * z² * (1 - τ - z) / (z + τ)` for positive fixed points `z + τ = m_s z² / (c + m_s z²)`. -/
noncomputable def cCurve (m_s tau z : ℝ) : ℝ :=
  m_s * (z ^ 2 * (1 - tau - z)) / (z + tau)

/-- Exact positive-shrinkage critical load ceiling `c*(m_s, τ) = cCurve(m_s, τ, z*(τ))`. -/
noncomputable def cStar (m_s tau : ℝ) : ℝ :=
  cCurve m_s tau (zStar tau)

/-- Multi-rate leaky step of a positive-cone quadratic latch with normalized load `c = g_L / g + D_ext`. -/
noncomputable def latchLeakyStep (m_s c tau r z : ℝ) : ℝ :=
  (1 - r) * z + r * shrinkTau tau ((m_s * z ^ 2) / (c + m_s * z ^ 2))

private lemma zStar_quad_and_bounds {tau : ℝ} (htau0 : 0 ≤ tau) (htau1 : tau < 1) :
    let s := zStar tau
    0 < s ∧ s < 1 - tau ∧ 2 * s ^ 2 - (1 - 4 * tau) * s - 2 * tau * (1 - tau) = 0 := by
  dsimp only
  set sq := Real.sqrt (1 + 8 * tau)
  have hrad_pos : 0 < 1 + 8 * tau := by linarith
  have hsq_sq : sq ^ 2 = 1 + 8 * tau := Real.sq_sqrt hrad_pos.le
  have hsq_gt : 4 * tau - 1 < sq := by
    by_cases h4 : 4 * tau - 1 ≤ 0
    · exact lt_of_le_of_lt h4 (Real.sqrt_pos.2 hrad_pos)
    · push Not at h4
      have hlt : (4 * tau - 1) ^ 2 < 1 + 8 * tau := by
        have : (4 * tau - 1) ^ 2 - (1 + 8 * tau) = 16 * tau * (tau - 1) := by ring
        nlinarith
      calc 4 * tau - 1 = Real.sqrt ((4 * tau - 1) ^ 2) := (Real.sqrt_sq h4.le).symm
        _ < Real.sqrt (1 + 8 * tau) := Real.sqrt_lt_sqrt (sq_nonneg _) hlt
  have hsq_lt3 : sq < 3 := by
    have hlt9 : 1 + 8 * tau < 3 ^ 2 := by linarith
    calc Real.sqrt (1 + 8 * tau) < Real.sqrt (3 ^ 2) := Real.sqrt_lt_sqrt hrad_pos.le hlt9
      _ = 3 := Real.sqrt_sq (by norm_num)
  have hs_def : zStar tau = (1 - 4 * tau + sq) / 4 := rfl
  refine ⟨by rw [hs_def]; linarith, by rw [hs_def]; linarith, ?_⟩
  rw [hs_def]
  nlinarith [hsq_sq]

private lemma cCurve_le_cStar_and_eq_iff {m_s tau z : ℝ}
    (hms : 0 < m_s) (htau0 : 0 ≤ tau) (htau1 : tau < 1) (hz : 0 < z) :
    cCurve m_s tau z ≤ cStar m_s tau ∧ (cCurve m_s tau z = cStar m_s tau ↔ z = zStar tau) := by
  obtain ⟨hs_pos, hs_ub, hs_quad⟩ := zStar_quad_and_bounds htau0 htau1
  set s := zStar tau
  have hden_z : 0 < z + tau := by linarith
  have hden_s : 0 < s + tau := by linarith
  have hQ_pos : 0 < (s + tau) * z + tau * (1 - tau - s) := by
    have h1 : 0 < (s + tau) * z := mul_pos hden_s hz
    have h2 : 0 ≤ tau * (1 - tau - s) := mul_nonneg htau0 (by linarith)
    linarith
  have hpoly :
      s ^ 2 * (1 - tau - s) * (z + tau) - z ^ 2 * (1 - tau - z) * (s + tau) =
        (z - s) ^ 2 * ((s + tau) * z + tau * (1 - tau - s)) := by
    have hid :
        s ^ 2 * (1 - tau - s) * (z + tau) - z ^ 2 * (1 - tau - z) * (s + tau) -
          (z - s) ^ 2 * ((s + tau) * z + tau * (1 - tau - s)) =
        (z ^ 2 - s * z) * (2 * s ^ 2 - (1 - 4 * tau) * s - 2 * tau * (1 - tau)) := by ring
    rw [hs_quad, mul_zero, sub_eq_zero] at hid
    exact hid
  unfold cStar cCurve
  have hle : m_s * (z ^ 2 * (1 - tau - z)) / (z + tau) ≤
      m_s * (s ^ 2 * (1 - tau - s)) / (s + tau) := by
    rw [div_le_div_iff₀ hden_z hden_s]
    have hdiff :
        m_s * (s ^ 2 * (1 - tau - s)) * (z + tau) - m_s * (z ^ 2 * (1 - tau - z)) * (s + tau) =
          m_s * ((z - s) ^ 2 * ((s + tau) * z + tau * (1 - tau - s))) := by
      rw [← hpoly]; ring
    have hnn : 0 ≤ m_s * ((z - s) ^ 2 * ((s + tau) * z + tau * (1 - tau - s))) :=
      mul_nonneg hms.le (mul_nonneg (sq_nonneg _) hQ_pos.le)
    linarith
  refine ⟨hle, ⟨fun heq => ?_, fun hzeq => by rw [hzeq]⟩⟩
  rw [div_eq_div_iff hden_z.ne' hden_s.ne'] at heq
  have hzero : m_s * ((z - s) ^ 2 * ((s + tau) * z + tau * (1 - tau - s))) = 0 := by
    have hdiff :
        m_s * (s ^ 2 * (1 - tau - s)) * (z + tau) - m_s * (z ^ 2 * (1 - tau - z)) * (s + tau) =
          m_s * ((z - s) ^ 2 * ((s + tau) * z + tau * (1 - tau - s))) := by
      rw [← hpoly]; ring
    linarith
  have hsq0 : (z - s) ^ 2 = 0 := by
    rcases mul_eq_zero.1 hzero with hm0 | hrest
    · exfalso; exact hms.ne' hm0
    · rcases mul_eq_zero.1 hrest with hs0 | hq0
      · exact hs0
      · exfalso; exact hQ_pos.ne' hq0
  linarith [sq_eq_zero_iff.1 hsq0]

/-- **`CTS_01a` (Exact Closed-Form Positive-Shrinkage & Multi-Rate Saddle-Node Phase Diagram):**
For ALL `m_s > 0`, `c > 0`, `τ ∈ [0, 1)`, and ALL relaxation rates `r ∈ (0, 1]`:
1. `0 < z*(τ) < 1 - τ`, with zero-shrinkage limit `z*(0) = 1/2` and `c*(m_s, 0) = m_s / 4`,
   and strict downward shift `c*(m_s, τ) < m_s / 4` whenever `τ > 0`;
2. **Rate-Invariant Positive Fixed-Point `iff`:** `(∃ z > 0, latchLeakyStep m_s c τ r z = z) ↔ c ≤ c*(m_s, τ)`;
3. **All-Time Multi-Rate Survival (`c ≤ c*(m_s, τ)`):** Every trajectory starting in `[z*(τ), 1)`
   remains in `[z*(τ), 1)` across ALL `t : ℕ` and ALL `r ∈ (0, 1]`;
4. **Strict Collapse (`c > c*(m_s, τ)`):** `latchLeakyStep m_s c τ r z < z` for EVERY `z > 0`. -/
theorem cts01a_positive_tau_multirate_saddle_node_phase_diagram
    (m_s c tau r : ℝ) (hms : 0 < m_s) (hc : 0 < c)
    (htau0 : 0 ≤ tau) (htau1 : tau < 1) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (0 < zStar tau ∧ zStar tau < 1 - tau ∧ zStar 0 = 1 / 2 ∧ cStar m_s 0 = m_s / 4 ∧
      (0 < tau → cStar m_s tau < m_s / 4)) ∧
    ((∃ z : ℝ, 0 < z ∧ latchLeakyStep m_s c tau r z = z) ↔ c ≤ cStar m_s tau) ∧
    (c ≤ cStar m_s tau →
      ∀ (z0 : ℝ), zStar tau ≤ z0 → z0 < 1 →
        ∀ t : ℕ, zStar tau ≤ ((latchLeakyStep m_s c tau r)^[t]) z0 ∧
          ((latchLeakyStep m_s c tau r)^[t]) z0 < 1) ∧
    (cStar m_s tau < c → ∀ z : ℝ, 0 < z → latchLeakyStep m_s c tau r z < z) := by
  obtain ⟨hs_pos, hs_ub, _⟩ := zStar_quad_and_bounds htau0 htau1
  have hz0_eq : zStar 0 = 1 / 2 := by
    unfold zStar; norm_num
  have hc0_eq : cStar m_s 0 = m_s / 4 := by
    unfold cStar cCurve; rw [hz0_eq]; ring
  have hc_lt_quarter : 0 < tau → cStar m_s tau < m_s / 4 := by
    intro htp
    unfold cStar cCurve
    set s := zStar tau
    have hden_s : 0 < s + tau := by linarith
    rw [div_lt_div_iff₀ hden_s (by norm_num : (0 : ℝ) < 4)]
    have h1 : s * (1 - tau - s) ≤ (1 - tau) ^ 2 / 4 := by
      have : 0 ≤ (2 * s - (1 - tau)) ^ 2 := sq_nonneg _
      linarith
    have h2 : s ^ 2 * (1 - tau - s) ≤ s * ((1 - tau) ^ 2 / 4) := by
      have := mul_le_mul_of_nonneg_left h1 hs_pos.le
      linarith
    have h3 : s * ((1 - tau) ^ 2 / 4) < (s + tau) / 4 := by
      have ha : (1 - tau) ^ 2 < 1 := by nlinarith
      have hb : s * (1 - tau) ^ 2 < s := by nlinarith
      linarith
    nlinarith
  have hstep_ge_zStar : c ≤ cStar m_s tau →
      ∀ z : ℝ, zStar tau ≤ z → zStar tau ≤ latchLeakyStep m_s c tau r z := by
    intro hcle z hsz
    set s := zStar tau
    have hz_pos : 0 < z := hs_pos.trans_le hsz
    have hden_s : 0 < s + tau := by linarith
    have hcs_def : cStar m_s tau * (s + tau) = m_s * (s ^ 2 * (1 - tau - s)) := by
      unfold cStar cCurve
      exact div_mul_cancel₀ _ hden_s.ne'
    have hden_cs : 0 < c + m_s * s ^ 2 := by positivity
    have hden_cz : 0 < c + m_s * z ^ 2 := by positivity
    have hbase : s + tau ≤ (m_s * s ^ 2) / (c + m_s * s ^ 2) := by
      rw [le_div_iff₀ hden_cs]
      have hmul : c * (s + tau) ≤ cStar m_s tau * (s + tau) :=
        mul_le_mul_of_nonneg_right hcle hden_s.le
      linarith
    have hmono : (m_s * s ^ 2) / (c + m_s * s ^ 2) ≤ (m_s * z ^ 2) / (c + m_s * z ^ 2) := by
      rw [div_le_div_iff₀ hden_cs hden_cz]
      have hsq : s ^ 2 ≤ z ^ 2 := by nlinarith
      have hdiff : m_s * z ^ 2 * (c + m_s * s ^ 2) - m_s * s ^ 2 * (c + m_s * z ^ 2) =
          (m_s * c) * (z ^ 2 - s ^ 2) := by ring
      have hmc : 0 ≤ m_s * c := by positivity
      nlinarith
    have htarg : s + tau ≤ (m_s * z ^ 2) / (c + m_s * z ^ 2) := hbase.trans hmono
    have hsh : s ≤ shrinkTau tau ((m_s * z ^ 2) / (c + m_s * z ^ 2)) := by
      unfold shrinkTau
      rw [if_pos (by linarith)]
      linarith
    unfold latchLeakyStep
    have h1mr : 0 ≤ 1 - r := by linarith
    nlinarith
  have hstep_lt_one : ∀ z : ℝ, 0 ≤ z → z < 1 → latchLeakyStep m_s c tau r z < 1 := by
    intro z hz0 hz1
    have hden : 0 < c + m_s * z ^ 2 := by positivity
    have hy_nn : 0 ≤ (m_s * z ^ 2) / (c + m_s * z ^ 2) := div_nonneg (by positivity) hden.le
    have hy_lt1 : (m_s * z ^ 2) / (c + m_s * z ^ 2) < 1 := (div_lt_one hden).2 (by linarith)
    have hsh_lt1 : shrinkTau tau ((m_s * z ^ 2) / (c + m_s * z ^ 2)) < 1 := by
      unfold shrinkTau
      split_ifs <;> linarith
    unfold latchLeakyStep
    have h1mr : 0 ≤ 1 - r := by linarith
    nlinarith
  have hiff : (∃ z : ℝ, 0 < z ∧ latchLeakyStep m_s c tau r z = z) ↔ c ≤ cStar m_s tau := by
    constructor
    · rintro ⟨z, hz_pos, hfp⟩
      unfold latchLeakyStep at hfp
      have hsh_eq : shrinkTau tau ((m_s * z ^ 2) / (c + m_s * z ^ 2)) = z := by
        have : r * (shrinkTau tau ((m_s * z ^ 2) / (c + m_s * z ^ 2)) - z) = 0 := by linarith
        rcases mul_eq_zero.1 this with hr_z | hsub
        · exfalso; exact hr0.ne' hr_z
        · linarith
      set y := (m_s * z ^ 2) / (c + m_s * z ^ 2)
      have hden : 0 < c + m_s * z ^ 2 := by positivity
      have hy_gt_tau : tau < y := by
        by_contra hle
        push Not at hle
        have hy_nn : 0 ≤ y := div_nonneg (by positivity) hden.le
        have h0 : shrinkTau tau y = 0 := by
          unfold shrinkTau
          rw [if_neg (not_lt.2 hle), if_neg (by linarith)]
        linarith
      have hy_eq : y = z + tau := by
        unfold shrinkTau at hsh_eq
        rw [if_pos hy_gt_tau] at hsh_eq
        linarith
      have hc_eq : c = cCurve m_s tau z := by
        dsimp [y] at hy_eq
        have hmul := (div_eq_iff hden.ne').1 hy_eq
        unfold cCurve
        have hzt : z + tau ≠ 0 := by linarith
        rw [eq_div_iff hzt]
        linarith
      rw [hc_eq]
      exact (cCurve_le_cStar_and_eq_iff hms htau0 htau1 hz_pos).1
    · intro hcle
      set s := zStar tau
      set g1 : ℝ → ℝ := fun z => shrinkTau tau ((m_s * z ^ 2) / (c + m_s * z ^ 2)) - z
      have hg_s : 0 ≤ g1 s := by
        have h1 := hstep_ge_zStar hcle s le_rfl
        unfold latchLeakyStep at h1
        have hsh : s ≤ shrinkTau tau ((m_s * s ^ 2) / (c + m_s * s ^ 2)) := by
          have : 0 ≤ r * (shrinkTau tau ((m_s * s ^ 2) / (c + m_s * s ^ 2)) - s) := by linarith
          exact sub_nonneg.1 (nonneg_of_mul_nonneg_right this hr0)
        dsimp [g1]; linarith
      have hg_1 : g1 1 ≤ 0 := by
        have hden1 : 0 < c + m_s * 1 ^ 2 := by positivity
        have hy1 : (m_s * 1 ^ 2) / (c + m_s * 1 ^ 2) < 1 := (div_lt_one hden1).2 (by linarith)
        have hsh1 : shrinkTau tau ((m_s * 1 ^ 2) / (c + m_s * 1 ^ 2)) < 1 := by
          unfold shrinkTau; split_ifs <;> linarith
        dsimp [g1]; linarith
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
      have hcont_rat : ContinuousOn (fun z : ℝ => (m_s * z ^ 2) / (c + m_s * z ^ 2)) (Set.Icc s 1) := by
        refine ContinuousOn.div ?_ ?_ (fun z _ => by positivity)
        · exact (continuous_const.mul (continuous_pow 2)).continuousOn
        · exact (continuous_const.add (continuous_const.mul (continuous_pow 2))).continuousOn
      have hcont_g1 : ContinuousOn g1 (Set.Icc s 1) :=
        (hcont_sh.comp_continuousOn hcont_rat).sub continuousOn_id
      have hs_le_1 : s ≤ 1 := by linarith
      have h0_mem : (0 : ℝ) ∈ Set.Icc (g1 1) (g1 s) := ⟨hg_1, hg_s⟩
      obtain ⟨z_fp, hz_mem, hz_zero⟩ := intermediate_value_Icc' hs_le_1 hcont_g1 h0_mem
      refine ⟨z_fp, lt_of_lt_of_le hs_pos hz_mem.1, ?_⟩
      unfold latchLeakyStep
      have hsh_fp : shrinkTau tau ((m_s * z_fp ^ 2) / (c + m_s * z_fp ^ 2)) = z_fp := by
        dsimp [g1] at hz_zero; linarith
      rw [hsh_fp]; ring
  have hcollapse : cStar m_s tau < c → ∀ z : ℝ, 0 < z → latchLeakyStep m_s c tau r z < z := by
    intro hc_gt z hz_pos
    have hden : 0 < c + m_s * z ^ 2 := by positivity
    set y := (m_s * z ^ 2) / (c + m_s * z ^ 2)
    have hsh_lt : shrinkTau tau y < z := by
      unfold shrinkTau
      split_ifs with h1 h2
      · by_cases hzub : 1 - tau ≤ z
        · have hy_lt1 : y < 1 := (div_lt_one hden).2 (by linarith)
          linarith
        · push Not at hzub
          have hc_le : cCurve m_s tau z ≤ cStar m_s tau :=
            (cCurve_le_cStar_and_eq_iff hms htau0 htau1 hz_pos).1
          have hc_gt_curve : cCurve m_s tau z < c := lt_of_le_of_lt hc_le hc_gt
          unfold cCurve at hc_gt_curve
          have hzt : 0 < z + tau := by linarith
          have hmul : m_s * (z ^ 2 * (1 - tau - z)) < c * (z + tau) :=
            (div_lt_iff₀ hzt).1 hc_gt_curve
          have hy_lt : y < z + tau := by
            dsimp [y]
            rw [div_lt_iff₀ hden]
            linarith
          linarith
      · have hy_nn : 0 ≤ y := div_nonneg (by positivity) hden.le
        linarith
      · exact hz_pos
    unfold latchLeakyStep
    nlinarith [mul_lt_mul_of_pos_left hsh_lt hr0]
  refine ⟨⟨hs_pos, hs_ub, hz0_eq, hc0_eq, hc_lt_quarter⟩, hiff, ?_, hcollapse⟩
  intro hcle z0 hz0_lo hz0_hi t
  induction t with
  | zero => exact ⟨hz0_lo, hz0_hi⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨hstep_ge_zStar hcle _ ih.1,
      hstep_lt_one _ (hs_pos.le.trans ih.1) ih.2⟩

/-- **`CTS_01b` (Subcritical Positive-Shrinkage Uniform Drop & Finite-Step Extinction to Exact `0`):**
Whenever `τ > 0` and `c > c*(m_s, τ)`, single-rate (`r = 1`) trajectories suffer a uniform
strictly positive per-step drop above the deadzone and reach exact `0` in finite steps. -/
theorem cts01b_positive_tau_subcritical_finite_time_zero_extinction
    (m_s c tau z0 : ℝ) (hms : 0 < m_s) (hc : 0 < c)
    (htau0 : 0 < tau) (htau1 : tau < 1) (hc_gt : cStar m_s tau < c)
    (hz0_nn : 0 ≤ z0) (hz0_ub : z0 ≤ 1) :
    ∃ N_steps : ℕ, ((latchLeakyStep m_s c tau 1)^[N_steps]) z0 = 0 := by
  set z_tiny : ℝ := min (tau / 2) (Real.sqrt (tau * c / m_s))
  have hzt_pos : 0 < z_tiny := lt_min (by linarith) (Real.sqrt_pos.2 (by positivity))
  by_cases hhi : z_tiny ≤ 1
  · set gap : ℝ → ℝ := fun z => z - latchLeakyStep m_s c tau 1 z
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
    have hcont_gap : ContinuousOn gap (Set.Icc z_tiny 1) := by
      refine continuousOn_id.sub ?_
      have h_eq : latchLeakyStep m_s c tau 1 =
          fun z => shrinkTau tau ((m_s * z ^ 2) / (c + m_s * z ^ 2)) := by
        ext z; unfold latchLeakyStep; ring
      rw [h_eq]
      refine hcont_sh.comp_continuousOn (ContinuousOn.div ?_ ?_ (fun z _ => by positivity))
      · exact (continuous_const.mul (continuous_pow 2)).continuousOn
      · exact (continuous_const.add (continuous_const.mul (continuous_pow 2))).continuousOn
    have hne : (Set.Icc z_tiny 1).Nonempty := Set.nonempty_Icc.2 hhi
    obtain ⟨z_min, hz_mem, hz_min⟩ := isCompact_Icc.exists_isMinOn hne hcont_gap
    set delta := gap z_min
    have hdelta_pos : 0 < delta := by
      dsimp [delta, gap]
      have hlt := (cts01a_positive_tau_multirate_saddle_node_phase_diagram
        m_s c tau 1 hms hc htau0.le htau1 zero_lt_one le_rfl).2.2.2 hc_gt z_min
        (lt_of_lt_of_le hzt_pos hz_mem.1)
      linarith
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / delta)
    refine ⟨K + 1, ?_⟩
    set seq : ℕ → ℝ := fun t => ((latchLeakyStep m_s c tau 1)^[t]) z0
    have hseq_succ : ∀ t, seq (t + 1) = latchLeakyStep m_s c tau 1 (seq t) :=
      fun t => Function.iterate_succ_apply' _ t z0
    have hseq_nn : ∀ t, 0 ≤ seq t := by
      intro t; induction t with
      | zero => exact hz0_nn
      | succ t ih =>
        rw [hseq_succ t]
        unfold latchLeakyStep shrinkTau
        have hd : 0 < c + m_s * (seq t) ^ 2 := by positivity
        have hy : 0 ≤ (m_s * (seq t) ^ 2) / (c + m_s * (seq t) ^ 2) :=
          div_nonneg (by positivity) hd.le
        split_ifs <;> linarith
    have hseq_ub : ∀ t, seq t ≤ 1 := by
      intro t; induction t with
      | zero => exact hz0_ub
      | succ t ih =>
        rw [hseq_succ t]
        unfold latchLeakyStep shrinkTau
        have hd : 0 < c + m_s * (seq t) ^ 2 := by positivity
        have hy : (m_s * (seq t) ^ 2) / (c + m_s * (seq t) ^ 2) < 1 :=
          (div_lt_one hd).2 (by linarith)
        split_ifs <;> linarith
    have htiny_zero : ∀ z : ℝ, 0 ≤ z → z ≤ z_tiny → latchLeakyStep m_s c tau 1 z = 0 := by
      intro z hz_nn hzt
      have hz_sq : z ^ 2 ≤ tau * c / m_s := by
        have hle_sq : z ≤ Real.sqrt (tau * c / m_s) := hzt.trans (min_le_right _ _)
        calc z ^ 2 ≤ (Real.sqrt (tau * c / m_s)) ^ 2 :=
            pow_le_pow_left₀ hz_nn hle_sq 2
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
    have hex_small : ∃ t ≤ K, seq t ≤ z_tiny := by
      by_contra h_all_big
      push Not at h_all_big
      have hdrop : ∀ t ≤ K, seq t ≤ z0 - (t : ℝ) * delta := by
        intro t
        induction t with
        | zero => intro _; simp [seq]
        | succ t ih =>
          intro htK
          have ht_le : t ≤ K := Nat.le_of_succ_le htK
          have hbig : z_tiny < seq t := h_all_big t ht_le
          have hmem : seq t ∈ Set.Icc z_tiny 1 := ⟨hbig.le, hseq_ub t⟩
          have hgap_ge : delta ≤ gap (seq t) := isMinOn_iff.1 hz_min (seq t) hmem
          have hnext : seq (t + 1) = latchLeakyStep m_s c tau 1 (seq t) := hseq_succ t
          dsimp [gap] at hgap_ge
          have hih := ih ht_le
          push_cast
          linarith
      have hK_le := hdrop K le_rfl
      have hKd_gt : 1 < (K : ℝ) * delta := (div_lt_iff₀ hdelta_pos).1 hK
      have hseqK_nn := hseq_nn K
      linarith
    obtain ⟨t0, ht0K, ht0_tiny⟩ := hex_small
    have hzero_at_succ : seq (t0 + 1) = 0 := by
      rw [hseq_succ t0]
      exact htiny_zero (seq t0) (hseq_nn t0) ht0_tiny
    have hstay0 : ∀ d : ℕ, seq (t0 + 1 + d) = 0 := by
      intro d; induction d with
      | zero => simpa using hzero_at_succ
      | succ d ih =>
        rw [← Nat.add_assoc, hseq_succ (t0 + 1 + d), ih]
        exact htiny_zero 0 le_rfl hzt_pos.le
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_succ ht0K)
    have hd' : K + 1 = t0 + 1 + d := by omega
    change seq (K + 1) = 0
    rw [hd']
    exact hstay0 d
  · push Not at hhi
    refine ⟨1, ?_⟩
    simp only [Function.iterate_one]
    have hz_le_sq : z0 ≤ Real.sqrt (tau * c / m_s) :=
      hz0_ub.trans (hhi.le.trans (min_le_right _ _))
    have hz_sq : z0 ^ 2 ≤ tau * c / m_s := by
      calc z0 ^ 2 ≤ (Real.sqrt (tau * c / m_s)) ^ 2 := pow_le_pow_left₀ hz0_nn hz_le_sq 2
        _ = tau * c / m_s := Real.sq_sqrt (by positivity)
    have hm_sq : m_s * z0 ^ 2 ≤ tau * c := by
      have := mul_le_mul_of_nonneg_left hz_sq hms.le
      rwa [mul_div_cancel₀ _ hms.ne'] at this
    have hden : 0 < c + m_s * z0 ^ 2 := by positivity
    have hy_le : (m_s * z0 ^ 2) / (c + m_s * z0 ^ 2) ≤ tau := by
      rw [div_le_iff₀ hden]
      have : 0 ≤ tau * (m_s * z0 ^ 2) := by positivity
      linarith
    have hy_nn : 0 ≤ (m_s * z0 ^ 2) / (c + m_s * z0 ^ 2) := div_nonneg (by positivity) hden.le
    unfold latchLeakyStep shrinkTau
    rw [if_neg (not_lt.2 hy_le), if_neg (by linarith)]
    ring

/-! ## §2. `CTS_02` — Excitable Bistable Oscillators Under Positive Deadzone `τ > 0` -/

/-- Multi-rate leaky step on an arbitrary `OneLawHypergraph N`. -/
noncomputable def ol1LeakyStep {N : ℕ} (g gL tau : ℝ) (G : OneLawHypergraph N)
    (r u z : Fin N → ℝ) (i : Fin N) : ℝ :=
  (1 - r i) * z i + r i * ol1Step g gL tau G u z i

/-- Multi-rate `t`-step trajectory on `OneLawHypergraph N`. -/
noncomputable def ol1LeakyIter {N : ℕ} (g gL tau : ℝ) (G : OneLawHypergraph N)
    (r : Fin N → ℝ) (u : ℕ → Fin N → ℝ) (z0 : Fin N → ℝ) : ℕ → Fin N → ℝ
  | 0 => z0
  | t + 1 => ol1LeakyStep g gL tau G r (u t) (ol1LeakyIter g gL tau G r u z0 t)

/-- Cyclic predecessor `(i + M - 1) % M` on `Fin M` (`1 ≤ M`). -/
def ringPrev {M : ℕ} (hM : 1 ≤ M) (i : Fin M) : Fin M :=
  ⟨(i.1 + M - 1) % M, Nat.mod_lt _ (by omega)⟩

/-- Positive-cone `M`-phase quadratic relay ring (`i` excited quadratically by `ringPrev i`). -/
def excitableRingGraph (M : ℕ) (hM : 1 ≤ M) (m_exc : ℕ) : OneLawHypergraph M :=
  ⟨fun i => [⟨.pos, m_exc, [ringPrev hM i, ringPrev hM i]⟩]⟩

private lemma ringPrev_succ_mod {M : ℕ} (hM : 2 ≤ M) (t : ℕ) :
    let hM1 : 1 ≤ M := by omega
    ringPrev hM1 ⟨(t + 1) % M, Nat.mod_lt _ (by omega)⟩ =
      ⟨t % M, Nat.mod_lt t (by omega)⟩ := by
  intro hM1
  ext
  dsimp [ringPrev]
  have hM_pos : 0 < M := by omega
  have hlt : t % M < M := Nat.mod_lt t hM_pos
  by_cases hwrap : t % M + 1 = M
  · have hmod1 : (t + 1) % M = 0 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < M), hwrap, Nat.mod_self]
    rw [hmod1]
    simp only [zero_add]
    rw [Nat.mod_eq_of_lt (by omega : M - 1 < M)]
    omega
  · have hlt2 : t % M + 1 < M := by omega
    have hmod1 : (t + 1) % M = t % M + 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < M), Nat.mod_eq_of_lt hlt2]
    rw [hmod1]
    have hcalc : t % M + 1 + M - 1 = t % M + M := by omega
    rw [hcalc, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]

private lemma ringPrev_ne_of_ne_succ_mod {M : ℕ} (hM : 2 ≤ M) (t : ℕ) (k : Fin M)
    (hk_ne : k.1 ≠ (t + 1) % M) :
    let hM1 : 1 ≤ M := by omega
    (ringPrev hM1 k).1 ≠ t % M := by
  intro hM1 heq
  apply hk_ne
  dsimp [ringPrev] at heq
  have hk_lt : k.1 < M := k.2
  by_cases hk0 : k.1 = 0
  · rw [hk0] at heq ⊢
    simp only [zero_add] at heq
    rw [Nat.mod_eq_of_lt (by omega : M - 1 < M)] at heq
    have hwrap : (t + 1) % M = 0 := by
      rw [Nat.add_mod, ← heq, Nat.mod_eq_of_lt (by omega : 1 < M)]
      have : M - 1 + 1 = M := by omega
      rw [this, Nat.mod_self]
    exact hwrap.symm
  · have hcalc : k.1 + M - 1 = (k.1 - 1) + M := by omega
    rw [hcalc, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k.1 - 1 < M)] at heq
    have hmod1 : (t + 1) % M = k.1 := by
      rw [Nat.add_mod, ← heq, Nat.mod_eq_of_lt (by omega : 1 < M)]
      have hk1 : k.1 - 1 + 1 = k.1 := by omega
      rw [hk1, Nat.mod_eq_of_lt hk_lt]
    exact hmod1.symm

/-- **`CTS_02` (Excitable Bistable Oscillator Theorem Under Positive Deadzone `τ > 0`):**
Under positive deadzone `τ > 0`:
1. **Quiet-Origin Micro-Noise Contraction:** On any `OneLawHypergraph N` and state `z` whose
   pre-shrinkage drive satisfies `|ol1Target g gL G u z i| ≤ τ`, the leaky update reduces identically
   to `(1 - r_i) z_i` (zero linear Hopf escape from sub-threshold background noise);
2. **Coexisting Finite-Amplitude `M`-Phase Travelling Limit Cycle (`M ≥ 2`):** On `excitableRingGraph M`,
   any sub-threshold ring state (`g * m_exc * (z j)^2 ≤ τ * gL`) collapses to exact `0` in one step,
   WHEREAS whenever `z_hi > 0` clears `z_hi + τ ≤ (g * m_exc * z_hi^2) / (gL + g * m_exc * z_hi^2)`,
   a single super-threshold phase token at slot `0` propagates around `Fin M` forever (`∀ t : ℕ`,
   slot `t % M` holds `≥ z_hi` while every other slot `k ≠ t % M` equals exact `0`). -/
theorem cts02_positive_tau_excitable_ring_bistability
    {N M : ℕ} (hM : 2 ≤ M) (G_any : OneLawHypergraph N)
    (m_exc : ℕ) (g gL tau z_hi : ℝ)
    (r_any u_any z_any : Fin N → ℝ) (z_sub z0 : Fin M → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 < tau) (hzhi : 0 < z_hi)
    (hsub_any : ∀ i : Fin N, |ol1Target g gL G_any u_any z_any i| ≤ tau)
    (hsub_ring : ∀ j : Fin M, 0 ≤ z_sub j ∧ g * ((m_exc : ℝ) * (z_sub j) ^ 2) ≤ tau * gL)
    (hhold : z_hi + tau ≤ (g * ((m_exc : ℝ) * z_hi ^ 2)) / (gL + g * ((m_exc : ℝ) * z_hi ^ 2)))
    (hz0_0 : z_hi ≤ z0 ⟨0, by omega⟩)
    (hz0_rest : ∀ k : Fin M, k.1 ≠ 0 → z0 k = 0) :
    let hM1 : 1 ≤ M := by omega
    let Gr := excitableRingGraph M hM1 m_exc
    (∀ i : Fin N, ol1LeakyStep g gL tau G_any r_any u_any z_any i = (1 - r_any i) * z_any i) ∧
    (∀ j : Fin M, ol1Step g gL tau Gr (fun _ => 0) z_sub j = 0) ∧
    (∀ t : ℕ,
      z_hi ≤ ol1Iter g gL tau Gr (fun _ _ => 0) z0 t ⟨t % M, Nat.mod_lt t (by omega)⟩ ∧
      ∀ k : Fin M, k.1 ≠ t % M → ol1Iter g gL tau Gr (fun _ _ => 0) z0 t k = 0) := by
  dsimp only
  have hM1 : 1 ≤ M := by omega
  set Gr := excitableRingGraph M hM1 m_exc
  have h1 : ∀ i : Fin N, ol1LeakyStep g gL tau G_any r_any u_any z_any i = (1 - r_any i) * z_any i := by
    intro i
    unfold ol1LeakyStep ol1Step shrinkTau
    have habs := abs_le.1 (hsub_any i)
    rw [if_neg (not_lt.2 habs.2), if_neg (not_lt.2 habs.1)]
    ring
  have h2 : ∀ j : Fin M, ol1Step g gL tau Gr (fun _ => 0) z_sub j = 0 := by
    intro j
    set p := ringPrev hM1 j
    have hp_nn : 0 ≤ z_sub p := (hsub_ring p).1
    have hp_bd : g * ((m_exc : ℝ) * (z_sub p) ^ 2) ≤ tau * gL := (hsub_ring p).2
    have hT : ol1Target g gL Gr (fun _ => 0) z_sub j =
        (g * ((m_exc : ℝ) * (z_sub p) ^ 2)) / (gL + g * ((m_exc : ℝ) * (z_sub p) ^ 2)) := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
      have _ := hp_nn
      simp [Gr, excitableRingGraph, TermSign.toReal, sq]
      ring
    have hden : 0 < gL + g * ((m_exc : ℝ) * (z_sub p) ^ 2) := by positivity
    have hT_nn : 0 ≤ ol1Target g gL Gr (fun _ => 0) z_sub j := by
      rw [hT]; exact div_nonneg (by positivity) hden.le
    have hT_le : ol1Target g gL Gr (fun _ => 0) z_sub j ≤ tau := by
      rw [hT, div_le_iff₀ hden]
      have : 0 ≤ tau * (g * ((m_exc : ℝ) * (z_sub p) ^ 2)) := by positivity
      linarith
    unfold ol1Step shrinkTau
    rw [if_neg (not_lt.2 hT_le), if_neg (by linarith)]
  refine ⟨h1, h2, ?_⟩
  intro t
  induction t with
  | zero =>
    simp only [Nat.zero_mod]
    exact ⟨hz0_0, hz0_rest⟩
  | succ t ih =>
    set zt := ol1Iter g gL tau Gr (fun _ _ => 0) z0 t
    have hM_pos : 0 < M := by omega
    have hprev_act : ringPrev hM1 ⟨(t + 1) % M, Nat.mod_lt _ hM_pos⟩ =
        ⟨t % M, Nat.mod_lt t hM_pos⟩ := ringPrev_succ_mod hM t
    refine ⟨?_, ?_⟩
    · dsimp only [ol1Iter]
      set cur : Fin M := ⟨(t + 1) % M, Nat.mod_lt _ hM_pos⟩
      have hzp : z_hi ≤ zt (ringPrev hM1 cur) := by rw [hprev_act]; exact ih.1
      have hzp_nn : 0 ≤ zt (ringPrev hM1 cur) := hzhi.le.trans hzp
      have hT : ol1Target g gL Gr (fun _ => 0) zt cur =
          (g * ((m_exc : ℝ) * (zt (ringPrev hM1 cur)) ^ 2)) /
            (gL + g * ((m_exc : ℝ) * (zt (ringPrev hM1 cur)) ^ 2)) := by
        unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum OneLawTerm.evalProd
        have _ := hzp_nn
        simp [Gr, excitableRingGraph, TermSign.toReal, sq]
      have hd1 : 0 < gL + g * ((m_exc : ℝ) * z_hi ^ 2) := by positivity
      have hd2 : 0 < gL + g * ((m_exc : ℝ) * (zt (ringPrev hM1 cur)) ^ 2) := by positivity
      have hmono :
          (g * ((m_exc : ℝ) * z_hi ^ 2)) / (gL + g * ((m_exc : ℝ) * z_hi ^ 2)) ≤
            ol1Target g gL Gr (fun _ => 0) zt cur := by
        rw [hT, div_le_div_iff₀ hd1 hd2]
        have hsq : z_hi ^ 2 ≤ (zt (ringPrev hM1 cur)) ^ 2 := by nlinarith
        have hdiff :
            g * ((m_exc : ℝ) * (zt (ringPrev hM1 cur)) ^ 2) * (gL + g * ((m_exc : ℝ) * z_hi ^ 2)) -
              g * ((m_exc : ℝ) * z_hi ^ 2) * (gL + g * ((m_exc : ℝ) * (zt (ringPrev hM1 cur)) ^ 2)) =
            (g * gL * (m_exc : ℝ)) * ((zt (ringPrev hM1 cur)) ^ 2 - z_hi ^ 2) := by ring
        have hgg : 0 ≤ g * gL * (m_exc : ℝ) := by positivity
        nlinarith
      have hge : z_hi + tau ≤ ol1Target g gL Gr (fun _ => 0) zt cur := hhold.trans hmono
      unfold ol1Step shrinkTau
      rw [if_pos (by linarith)]
      linarith
    · intro k hk_ne
      dsimp only [ol1Iter]
      have hprev_ne : (ringPrev hM1 k).1 ≠ t % M := ringPrev_ne_of_ne_succ_mod hM t k hk_ne
      have hzero_p : zt (ringPrev hM1 k) = 0 := ih.2 (ringPrev hM1 k) hprev_ne
      apply ol1Step_exactDarkRest_of_gatedTerms g gL tau htau.le Gr (fun _ => 0) zt k rfl
      intro e he _
      simp only [Gr, excitableRingGraph, List.mem_cons, List.not_mem_nil, or_false] at he
      subst he
      exact ⟨ringPrev hM1 k, by simp, hzero_p⟩

/-! ## §3. `CTS_03` — Universal 1-Hop Quorum Margin Ceiling `≤ (d / (K - d)) τ` & Multi-Hop `⌈log_d K⌉` Depth Wall -/

private lemma evalProd_nonneg_and_mono {N : ℕ} (e : OneLawTerm N) {z1 z2 : Fin N → ℝ}
    (hz1 : ∀ i, 0 ≤ z1 i) (h12 : ∀ i, z1 i ≤ z2 i) :
    0 ≤ e.evalProd z1 ∧ e.evalProd z1 ≤ e.evalProd z2 := by
  unfold OneLawTerm.evalProd
  induction e.factors with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons, List.prod_cons]
    exact ⟨mul_nonneg (hz1 j) ih.1,
      mul_le_mul (h12 j) ih.2 ih.1 ((hz1 j).trans (h12 j))⟩

private lemma evalProd_pos_iff_all_pos {N : ℕ} (e : OneLawTerm N) {z : Fin N → ℝ}
    (hz : ∀ i, 0 ≤ z i) :
    0 < e.evalProd z ↔ ∀ j ∈ e.factors, 0 < z j := by
  unfold OneLawTerm.evalProd
  induction e.factors with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons, List.prod_cons, List.mem_cons, forall_eq_or_imp]
    have hprod_nn : 0 ≤ (js.map z).prod :=
      List.prod_nonneg fun x hx => by rcases List.mem_map.1 hx with ⟨k, _, rfl⟩; exact hz k
    constructor
    · intro hpos
      have hj_pos : 0 < z j := by
        by_contra hle; push Not at hle
        have hj0 : z j = 0 := le_antisymm hle (hz j)
        rw [hj0, zero_mul] at hpos; exact lt_irrefl 0 hpos
      have hjs_pos : 0 < (js.map z).prod := pos_of_mul_pos_right hpos (hz j)
      exact ⟨hj_pos, ih.1 hjs_pos⟩
    · rintro ⟨hj_pos, hrest⟩
      exact mul_pos hj_pos (ih.2 hrest)

/-- **`CTS_03a` (Universal 1-Hop Arity-`≤ d` Positive-Cone Quorum Margin Ceiling `≤ (d / (K - d)) τ`):**
Across EVERY positive-cone `OneLawHypergraph N` whose excitatory incoming hyperedges at `out` touch
at most `d < K = Q.card` distinct coordinates of quorum `Q : Finset (Fin N)` (with arbitrary edge
count, arbitrary multiplicities `m_e`, arbitrary pure-denominator shunts, and arbitrary non-negative
amplitudes `z_all`), if every single-drop vector `z_{-q}` stays silent (`ol1Step ... z_{-q} out = 0`),
then `ol1Step g gL tau G 0 z_all out ≤ (d / (K - d)) * tau`! -/
theorem cts03a_universal_one_hop_quorum_margin_ceiling
    {N : ℕ} (G : OneLawHypergraph N) (Q : Finset (Fin N)) (out : Fin N) (d : ℕ)
    (g gL tau : ℝ) (z_all : Fin N → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hdK : d < Q.card)
    (hz_nn : ∀ i : Fin N, 0 ≤ z_all i)
    (hpos : ∀ e ∈ G.incoming out, e.sign ≠ TermSign.neg)
    (harity : ∀ e ∈ G.incoming out, e.sign = TermSign.pos → (e.factors.toFinset ∩ Q).card ≤ d)
    (hquiet : ∀ q ∈ Q,
      ol1Step g gL tau G (fun _ => 0) (fun i => if i = q then 0 else z_all i) out = 0) :
    ol1Step g gL tau G (fun _ => 0) z_all out ≤ ((d : ℝ) / ((Q.card - d : ℕ) : ℝ)) * tau := by
  set zDrop : Fin N → Fin N → ℝ := fun q i => if i = q then 0 else z_all i
  have hzD_nn : ∀ q i, 0 ≤ zDrop q i := fun q i => by
    dsimp [zDrop]; split_ifs <;> [exact le_rfl; exact hz_nn i]
  have hzD_le : ∀ q i, zDrop q i ≤ z_all i := fun q i => by
    dsimp [zDrop]; split_ifs <;> [exact hz_nn i; exact le_rfl]
  have hden_le : ∀ q ∈ Q, G.denomSum (zDrop q) out ≤ G.denomSum z_all out := by
    intro q _
    unfold OneLawHypergraph.denomSum
    have hlist : ∀ l : List (OneLawTerm N),
        (l.map fun e => (e.mult : ℝ) * |e.evalProd (zDrop q)|).sum ≤
          (l.map fun e => (e.mult : ℝ) * |e.evalProd z_all|).sum := by
      intro l; induction l with
      | nil => simp
      | cons e es ih =>
        simp only [List.map_cons, List.sum_cons]
        obtain ⟨h1, h2⟩ := evalProd_nonneg_and_mono e (hzD_nn q) (hzD_le q)
        rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]
        exact add_le_add (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)) ih
    exact hlist (G.incoming out)
  have hterm_sum : ∀ e ∈ G.incoming out,
      ((Q.card - d : ℕ) : ℝ) * (e.sign.toReal * (e.mult : ℝ) * e.evalProd z_all) ≤
        ∑ q ∈ Q, (e.sign.toReal * (e.mult : ℝ) * e.evalProd (zDrop q)) := by
    intro e he
    cases hs : e.sign with
    | neg => exact absurd hs (hpos e he)
    | zero => simp [TermSign.toReal]
    | pos =>
      simp only [TermSign.toReal, one_mul]
      have hcard_int : (e.factors.toFinset ∩ Q).card ≤ d := harity e he hs
      have hsdiff_card : Q.card - d ≤ (Q \ e.factors.toFinset).card := by
        have h1 : (Q \ e.factors.toFinset).card + (Q ∩ e.factors.toFinset).card = Q.card :=
          Finset.card_sdiff_add_card_inter Q e.factors.toFinset
        rw [Finset.inter_comm] at h1
        omega
      have heval_all_nn : 0 ≤ (e.mult : ℝ) * e.evalProd z_all :=
        mul_nonneg (Nat.cast_nonneg _) (evalProd_nonneg_and_mono e hz_nn (fun _ => le_rfl)).1
      have hsub_sum :
          ∑ q ∈ Q \ e.factors.toFinset, ((e.mult : ℝ) * e.evalProd (zDrop q)) ≤
            ∑ q ∈ Q, ((e.mult : ℝ) * e.evalProd (zDrop q)) :=
        Finset.sum_le_sum_of_subset_of_nonneg sdiff_subset (fun q _ _ =>
          mul_nonneg (Nat.cast_nonneg _) (evalProd_nonneg_and_mono e (hzD_nn q) (hzD_le q)).1)
      have heq_on_sdiff : ∀ q ∈ Q \ e.factors.toFinset, e.evalProd (zDrop q) = e.evalProd z_all := by
        intro q hq
        have hq_not : q ∉ e.factors := fun hmem => (Finset.mem_sdiff.1 hq).2 (List.mem_toFinset.2 hmem)
        refine e.evalProd_congr fun j hj => ?_
        have hj_ne : j ≠ q := fun hjeq => hq_not (hjeq ▸ hj)
        simp [zDrop, hj_ne]
      have hsdiff_val :
          ∑ q ∈ Q \ e.factors.toFinset, ((e.mult : ℝ) * e.evalProd (zDrop q)) =
            ((Q \ e.factors.toFinset).card : ℝ) * ((e.mult : ℝ) * e.evalProd z_all) := by
        rw [Finset.sum_congr rfl (fun q hq => by rw [heq_on_sdiff q hq]), Finset.sum_const, nsmul_eq_mul]
      calc ((Q.card - d : ℕ) : ℝ) * ((e.mult : ℝ) * e.evalProd z_all)
          ≤ ((Q \ e.factors.toFinset).card : ℝ) * ((e.mult : ℝ) * e.evalProd z_all) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.2 hsdiff_card) heval_all_nn
        _ = ∑ q ∈ Q \ e.factors.toFinset, ((e.mult : ℝ) * e.evalProd (zDrop q)) := hsdiff_val.symm
        _ ≤ ∑ q ∈ Q, ((e.mult : ℝ) * e.evalProd (zDrop q)) := hsub_sum
  have hS_sum :
      ((Q.card - d : ℕ) : ℝ) * G.signedSum z_all out ≤ ∑ q ∈ Q, G.signedSum (zDrop q) out := by
    unfold OneLawHypergraph.signedSum
    have hgen : ∀ (l : List (OneLawTerm N)),
        (∀ e ∈ l, ((Q.card - d : ℕ) : ℝ) * (e.sign.toReal * (e.mult : ℝ) * e.evalProd z_all) ≤
          ∑ q ∈ Q, (e.sign.toReal * (e.mult : ℝ) * e.evalProd (zDrop q))) →
        ((Q.card - d : ℕ) : ℝ) * (l.map fun e => e.sign.toReal * (e.mult : ℝ) * e.evalProd z_all).sum ≤
          ∑ q ∈ Q, (l.map fun e => e.sign.toReal * (e.mult : ℝ) * e.evalProd (zDrop q)).sum := by
      intro l; induction l with
      | nil => intro _; simp
      | cons e es ih =>
        intro hl
        simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
        exact add_le_add (hl e (by simp)) (ih fun e' he' => hl e' (by simp [he']))
    exact hgen (G.incoming out) hterm_sum
  set DenAll : ℝ := gL + g * G.denomSum z_all out
  have hDenAll_pos : 0 < DenAll := by
    have : 0 ≤ G.denomSum z_all out :=
      List.sum_nonneg fun x hx => by
        rcases List.mem_map.1 hx with ⟨e, _, rfl⟩
        exact mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
    dsimp [DenAll]; nlinarith
  have hq_bound : ∀ q ∈ Q, g * G.signedSum (zDrop q) out ≤ tau * DenAll := by
    intro q hq
    have h0 := hquiet q hq
    unfold ol1Step at h0
    set Tq := ol1Target g gL G (fun _ => 0) (zDrop q) out
    have hDenQ_pos : 0 < gL + g * G.denomSum (zDrop q) out := by
      have : 0 ≤ G.denomSum (zDrop q) out :=
        List.sum_nonneg fun x hx => by
          rcases List.mem_map.1 hx with ⟨e, _, rfl⟩
          exact mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
      nlinarith
    have hTq_eq : Tq = (g * G.signedSum (zDrop q) out) / (gL + g * G.denomSum (zDrop q) out) := by
      dsimp [Tq]; unfold ol1Target; simp
    have hTq_le : Tq ≤ tau := by
      by_contra hgt; push Not at hgt
      unfold shrinkTau at h0
      rw [if_pos hgt] at h0
      linarith
    rw [hTq_eq, div_le_iff₀ hDenQ_pos] at hTq_le
    have hden_cmp : gL + g * G.denomSum (zDrop q) out ≤ DenAll := by
      dsimp [DenAll]; linarith [mul_le_mul_of_nonneg_left (hden_le q hq) hg.le]
    exact hTq_le.trans (mul_le_mul_of_nonneg_left hden_cmp htau)
  have hsum_upper :
      ((Q.card - d : ℕ) : ℝ) * (g * G.signedSum z_all out) ≤ (Q.card : ℝ) * (tau * DenAll) := by
    calc ((Q.card - d : ℕ) : ℝ) * (g * G.signedSum z_all out)
        = g * (((Q.card - d : ℕ) : ℝ) * G.signedSum z_all out) := by ring
      _ ≤ g * (∑ q ∈ Q, G.signedSum (zDrop q) out) := mul_le_mul_of_nonneg_left hS_sum hg.le
      _ = ∑ q ∈ Q, (g * G.signedSum (zDrop q) out) := Finset.mul_sum _ _ _
      _ ≤ ∑ _q ∈ Q, (tau * DenAll) := Finset.sum_le_sum hq_bound
      _ = (Q.card : ℝ) * (tau * DenAll) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hKd_pos : (0 : ℝ) < ((Q.card - d : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hTall_eq : ol1Target g gL G (fun _ => 0) z_all out = (g * G.signedSum z_all out) / DenAll := by
    unfold ol1Target; dsimp [DenAll]; simp
  have hTall_le : ol1Target g gL G (fun _ => 0) z_all out ≤ ((Q.card : ℝ) / ((Q.card - d : ℕ) : ℝ)) * tau := by
    rw [hTall_eq, div_le_iff₀ hDenAll_pos]
    have h1 := (le_div_iff₀ hKd_pos).2 (by linarith [hsum_upper] :
      (g * G.signedSum z_all out) * ((Q.card - d : ℕ) : ℝ) ≤ (Q.card : ℝ) * tau * DenAll)
    linarith [show (Q.card : ℝ) * tau * DenAll / ((Q.card - d : ℕ) : ℝ) =
      ((Q.card : ℝ) / ((Q.card - d : ℕ) : ℝ)) * tau * DenAll by ring]
  have hsub_cast : (Q.card : ℝ) - ((Q.card - d : ℕ) : ℝ) = (d : ℝ) := by
    rw [Nat.cast_sub hdK.le]; ring
  have hratio_sub : ((Q.card : ℝ) / ((Q.card - d : ℕ) : ℝ)) * tau - tau =
      ((d : ℝ) / ((Q.card - d : ℕ) : ℝ)) * tau := by
    field_simp [hKd_pos.ne']
    rw [← hsub_cast]
  have hnonneg_rhs : 0 ≤ ((d : ℝ) / ((Q.card - d : ℕ) : ℝ)) * tau := by positivity
  have hSall_nn : 0 ≤ G.signedSum z_all out := by
    unfold OneLawHypergraph.signedSum
    refine List.sum_nonneg fun x hx => ?_
    rcases List.mem_map.1 hx with ⟨e, he, rfl⟩
    have hev := (evalProd_nonneg_and_mono e hz_nn (fun _ => le_rfl)).1
    cases hs : e.sign with
    | neg => exact absurd hs (hpos e he)
    | zero => simp [TermSign.toReal]
    | pos => simp only [TermSign.toReal, one_mul]; exact mul_nonneg (Nat.cast_nonneg _) hev
  have hTall_nn : 0 ≤ ol1Target g gL G (fun _ => 0) z_all out := by
    rw [hTall_eq]; exact div_nonneg (mul_nonneg hg.le hSall_nn) hDenAll_pos.le
  unfold ol1Step shrinkTau
  split_ifs with hgt hlt
  · linarith
  · linarith
  · exact hnonneg_rhs

private lemma ol1Iter_nonneg_at_tau_zero {N : ℕ} (G : OneLawHypergraph N) (g gL : ℝ)
    (hg : 0 < g) (hgL : 0 < gL)
    (hpos : ∀ i : Fin N, ∀ e ∈ G.incoming i, e.sign ≠ TermSign.neg)
    (L : ℕ) {z : Fin N → ℝ} (hz : ∀ j, 0 ≤ z j) :
    ∀ i : Fin N, 0 ≤ ol1Iter g gL 0 G (fun _ _ => 0) z L i := by
  induction L with
  | zero => exact hz
  | succ L ih =>
    intro i
    dsimp only [ol1Iter]
    exact (Arche.Calculus.SteeringFoundations3.r12_compiled_positive_cone_nonneg_invariance
      G g gL 0 (fun _ => 0) _ hg.le hgL le_rfl (fun _ => le_rfl) ih hpos i).1

private lemma ol1Step_pos_iff_at_tau_zero {N : ℕ} (G : OneLawHypergraph N) (g gL : ℝ)
    (z : Fin N → ℝ) (i : Fin N)
    (hg : 0 < g) (hgL : 0 < gL) (hz : ∀ j, 0 ≤ z j)
    (hpos : ∀ e ∈ G.incoming i, e.sign ≠ TermSign.neg) :
    0 < ol1Step g gL 0 G (fun _ => 0) z i ↔
      ∃ e ∈ G.incoming i, e.sign = TermSign.pos ∧ 0 < e.mult ∧ ∀ j ∈ e.factors, 0 < z j := by
  have hden_pos : 0 < gL + g * G.denomSum z i := by
    have : 0 ≤ G.denomSum z i :=
      List.sum_nonneg fun x hx => by
        rcases List.mem_map.1 hx with ⟨e, _, rfl⟩
        exact mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
    nlinarith
  have hterm_nn : ∀ e ∈ G.incoming i, 0 ≤ e.sign.toReal * (e.mult : ℝ) * e.evalProd z := by
    intro e he
    have hev := (evalProd_nonneg_and_mono e hz (fun _ => le_rfl)).1
    cases hs : e.sign with
    | neg => exact absurd hs (hpos e he)
    | zero => simp [TermSign.toReal]
    | pos => simp only [TermSign.toReal, one_mul]; exact mul_nonneg (Nat.cast_nonneg _) hev
  have hS_nn : 0 ≤ G.signedSum z i :=
    List.sum_nonneg fun x hx => by rcases List.mem_map.1 hx with ⟨e, he, rfl⟩; exact hterm_nn e he
  have hstep_eq : ol1Step g gL 0 G (fun _ => 0) z i =
      (g * G.signedSum z i) / (gL + g * G.denomSum z i) := by
    unfold ol1Step shrinkTau ol1Target
    simp only [zero_add, add_zero, abs_zero]
    have ht_nn : 0 ≤ (g * G.signedSum z i) / (gL + g * G.denomSum z i) :=
      div_nonneg (mul_nonneg hg.le hS_nn) hden_pos.le
    split_ifs with h1 h2
    · ring
    · linarith
    · exact (le_antisymm (not_lt.1 h1) ht_nn).symm
  rw [hstep_eq, div_pos_iff_of_pos_right hden_pos, mul_pos_iff_of_pos_left hg]
  unfold OneLawHypergraph.signedSum
  have hlist : ∀ (l : List (OneLawTerm N)),
      (∀ e ∈ l, e.sign ≠ TermSign.neg) →
      (0 < (l.map fun e => e.sign.toReal * (e.mult : ℝ) * e.evalProd z).sum ↔
        ∃ e ∈ l, e.sign = TermSign.pos ∧ 0 < e.mult ∧ ∀ j ∈ e.factors, 0 < z j) := by
    intro l; induction l with
    | nil => intro _; simp
    | cons e es ih =>
      intro hl
      have he_nn : 0 ≤ e.sign.toReal * (e.mult : ℝ) * e.evalProd z := by
        have hev := (evalProd_nonneg_and_mono e hz (fun _ => le_rfl)).1
        cases hs : e.sign with
        | neg => exact absurd hs (hl e (by simp))
        | zero => simp [TermSign.toReal]
        | pos => simp only [TermSign.toReal, one_mul]; exact mul_nonneg (Nat.cast_nonneg _) hev
      have hes_nn : 0 ≤ (es.map fun e' => e'.sign.toReal * (e'.mult : ℝ) * e'.evalProd z).sum :=
        List.sum_nonneg fun x hx => by
          rcases List.mem_map.1 hx with ⟨e', he', rfl⟩
          have hev := (evalProd_nonneg_and_mono e' hz (fun _ => le_rfl)).1
          cases hs : e'.sign with
          | neg => exact absurd hs (hl e' (by simp [he']))
          | zero => simp [TermSign.toReal]
          | pos => simp only [TermSign.toReal, one_mul]; exact mul_nonneg (Nat.cast_nonneg _) hev
      simp only [List.map_cons, List.sum_cons]
      have he_iff : 0 < e.sign.toReal * (e.mult : ℝ) * e.evalProd z ↔
          e.sign = TermSign.pos ∧ 0 < e.mult ∧ ∀ j ∈ e.factors, 0 < z j := by
        cases hs : e.sign with
        | neg => exact absurd hs (hl e (by simp))
        | zero => simp [TermSign.toReal]
        | pos =>
          simp only [TermSign.toReal, one_mul, true_and]
          have hev_nn := (evalProd_nonneg_and_mono e hz (fun _ => le_rfl)).1
          constructor
          · intro hp
            have hm_pos : 0 < (e.mult : ℝ) := pos_of_mul_pos_left hp hev_nn
            have hev_pos : 0 < e.evalProd z := pos_of_mul_pos_right hp (Nat.cast_nonneg _)
            exact ⟨Nat.cast_pos.1 hm_pos, (evalProd_pos_iff_all_pos e hz).1 hev_pos⟩
          · rintro ⟨hm_pos, hj_pos⟩
            exact mul_pos (Nat.cast_pos.2 hm_pos) ((evalProd_pos_iff_all_pos e hz).2 hj_pos)
      simp only [List.mem_cons, exists_eq_or_imp]
      rw [← ih (fun e' he' => hl e' (by simp [he'])), ← he_iff]
      constructor
      · intro hsum
        by_cases h1 : 0 < e.sign.toReal * (e.mult : ℝ) * e.evalProd z
        · exact Or.inl h1
        · right; linarith
      · rintro (h1 | h2) <;> linarith
  exact hlist (G.incoming i) hpos

private lemma active_support_cone_card_le_pow {N : ℕ} (G : OneLawHypergraph N) (d : ℕ) (g gL : ℝ)
    (hg : 0 < g) (hgL : 0 < gL)
    (hpos : ∀ i : Fin N, ∀ e ∈ G.incoming i, e.sign ≠ TermSign.neg)
    (harity : ∀ i : Fin N, ∀ e ∈ G.incoming i, e.sign = TermSign.pos → e.factors.toFinset.card ≤ d) :
    ∀ (L : ℕ) (z : Fin N → ℝ), (∀ j, 0 ≤ z j) → ∀ i : Fin N,
      0 < ol1Iter g gL 0 G (fun _ _ => 0) z L i →
      ∃ S : Finset (Fin N), S.card ≤ d ^ L ∧ (∀ j ∈ S, 0 < z j) ∧
        ∀ z' : Fin N → ℝ, (∀ j, 0 ≤ z' j) → (∀ j ∈ S, 0 < z' j) →
          0 < ol1Iter g gL 0 G (fun _ _ => 0) z' L i
  | 0, z, _, i, hpos0 => by
    refine ⟨{i}, by simp, ?_, ?_⟩
    · intro j hj; rw [Finset.mem_singleton.1 hj]; exact hpos0
    · intro z' _ hz'; exact hz' i (Finset.mem_singleton_self i)
  | L + 1, z, hz, i, hposL1 => by
    have hzL_nn := ol1Iter_nonneg_at_tau_zero G g gL hg hgL hpos L hz
    dsimp only [ol1Iter] at hposL1
    obtain ⟨e, he_in, he_pos, he_mult, he_all⟩ :=
      (ol1Step_pos_iff_at_tau_zero G g gL _ i hg hgL hzL_nn (hpos i)).1 hposL1
    have hex_sub : ∀ j : Fin N, ∃ Sj : Finset (Fin N),
        (j ∈ e.factors.toFinset →
          Sj.card ≤ d ^ L ∧ (∀ k ∈ Sj, 0 < z k) ∧
          ∀ z' : Fin N → ℝ, (∀ k, 0 ≤ z' k) → (∀ k ∈ Sj, 0 < z' k) →
            0 < ol1Iter g gL 0 G (fun _ _ => 0) z' L j) := by
      intro j
      by_cases hj : j ∈ e.factors.toFinset
      · obtain ⟨Sj, h1, h2, h3⟩ := active_support_cone_card_le_pow G d g gL hg hgL hpos harity
          L z hz j (he_all j (List.mem_toFinset.1 hj))
        exact ⟨Sj, fun _ => ⟨h1, h2, h3⟩⟩
      · exact ⟨∅, fun h => absurd h hj⟩
    choose Sf hSf using hex_sub
    set S : Finset (Fin N) := e.factors.toFinset.biUnion Sf
    have hcard : S.card ≤ d ^ (L + 1) := by
      calc S.card ≤ ∑ j ∈ e.factors.toFinset, (Sf j).card := Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ e.factors.toFinset, d ^ L := Finset.sum_le_sum fun j hj => (hSf j hj).1
        _ = e.factors.toFinset.card * d ^ L := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ d * d ^ L := Nat.mul_le_mul_right (d ^ L) (harity i e he_in he_pos)
        _ = d ^ (L + 1) := by rw [pow_succ']
    refine ⟨S, hcard, ?_, ?_⟩
    · intro k hk
      rcases Finset.mem_biUnion.1 hk with ⟨j, hj, hkj⟩
      exact (hSf j hj).2.1 k hkj
    · intro z' hz'_nn hz'_S
      dsimp only [ol1Iter]
      have hz'L_nn := ol1Iter_nonneg_at_tau_zero G g gL hg hgL hpos L hz'_nn
      rw [ol1Step_pos_iff_at_tau_zero G g gL _ i hg hgL hz'L_nn (hpos i)]
      refine ⟨e, he_in, he_pos, he_mult, fun j hj => ?_⟩
      have hj_fin : j ∈ e.factors.toFinset := List.mem_toFinset.2 hj
      exact (hSf j hj_fin).2.2 z' hz'_nn fun k hk =>
        hz'_S k (Finset.mem_biUnion.2 ⟨j, hj_fin, hk⟩)

/-- **`CTS_03b` (Multi-Hop Zero-Leak `⌈log_d K⌉` Quorum Depth Lower Bound Across Arbitrary Positive-Cone Hypergraphs):**
At `τ = 0`, on ANY positive-cone `OneLawHypergraph N` (allowing arbitrary recurrent loops, arbitrary
fan-in, and arbitrary pure-denominator shunts) whose excitatory edges touch at most `d` coordinates,
if `d ^ L < Q.card` and every single-drop vector `z_{-q}` outputs `0` at depth `L`, then `z_all`
also outputs `0` at depth `L` (`Q.card ≤ d ^ L`, i.e. `L ≥ ⌈log_d K⌉`, is strictly required). -/
theorem cts03b_multihop_zero_leak_quorum_depth_lower_bound
    {N : ℕ} (G : OneLawHypergraph N) (Q : Finset (Fin N)) (out : Fin N) (d L : ℕ)
    (g gL : ℝ) (z_all : Fin N → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (hdL : d ^ L < Q.card)
    (hz_nn : ∀ i : Fin N, 0 ≤ z_all i)
    (hpos : ∀ i : Fin N, ∀ e ∈ G.incoming i, e.sign ≠ TermSign.neg)
    (harity : ∀ i : Fin N, ∀ e ∈ G.incoming i, e.sign = TermSign.pos → e.factors.toFinset.card ≤ d)
    (hquiet : ∀ q ∈ Q,
      ol1Iter g gL 0 G (fun _ _ => 0) (fun i => if i = q then 0 else z_all i) L out = 0) :
    ol1Iter g gL 0 G (fun _ _ => 0) z_all L out = 0 := by
  have hout_nn := ol1Iter_nonneg_at_tau_zero G g gL hg hgL hpos L hz_nn out
  by_contra hne
  have hout_pos : 0 < ol1Iter g gL 0 G (fun _ _ => 0) z_all L out :=
    lt_of_le_of_ne hout_nn (Ne.symm hne)
  obtain ⟨S, hScard, hS_pos, hS_fire⟩ :=
    active_support_cone_card_le_pow G d g gL hg hgL hpos harity L z_all hz_nn out hout_pos
  have hnot_sub : ¬ (Q ⊆ S) := fun hsub => not_le_of_gt hdL ((Finset.card_le_card hsub).trans hScard)
  obtain ⟨q, hqQ, hq_notS⟩ := Finset.not_subset.1 hnot_sub
  set zDrop : Fin N → ℝ := fun i => if i = q then 0 else z_all i
  have hzD_nn : ∀ i, 0 ≤ zDrop i := fun i => by dsimp [zDrop]; split_ifs <;> [exact le_rfl; exact hz_nn i]
  have hzD_S : ∀ j ∈ S, 0 < zDrop j := fun j hj => by
    have hj_ne : j ≠ q := fun heq => hq_notS (heq ▸ hj)
    simp [zDrop, hj_ne, hS_pos j hj]
  have hfire := hS_fire zDrop hzD_nn hzD_S
  rw [hquiet q hqQ] at hfire
  exact lt_irrefl 0 hfire

/-! ## §4. `CTS_04` — Broken-Symmetry TDMA Slot Crystallization & Conflicting-Honest Async BFT Convergence -/

/-- `S_M`-symmetric `M`-oscillator shared-bus TDMA contention hypergraph (`i` excited quadratically
by `ringPrev i` and shunted quadratically via `s = 0` by all other bus contenders `(finRange M).erase (ringPrev i)`). -/
def tdmaContentionRing (M : ℕ) (hM : 1 ≤ M) (m_exc m_sh : ℕ) : OneLawHypergraph M :=
  ⟨fun i =>
    ⟨.pos, m_exc, [ringPrev hM i, ringPrev hM i]⟩ ::
      ((List.finRange M).erase (ringPrev hM i)).map fun k => ⟨.zero, m_sh, [k, k]⟩⟩

private lemma shunt_list_signedSum_zero {M : ℕ} (l : List (Fin M)) (m_sh : ℕ) (z : Fin M → ℝ) :
    ((l.map fun k => (⟨.zero, m_sh, [k, k]⟩ : OneLawTerm M)).map
      fun e => e.sign.toReal * (e.mult : ℝ) * e.evalProd z).sum = 0 := by
  induction l with
  | nil => simp
  | cons k ks ih =>
    simp only [List.map_cons, List.sum_cons, TermSign.toReal, zero_mul, zero_add]
    exact ih

private lemma shunt_list_denom_le {M : ℕ} (l : List (Fin M)) (m_sh : ℕ) (z : Fin M → ℝ)
    (b : ℝ) (hub : ∀ k ∈ l, 0 ≤ z k ∧ z k ≤ b) :
    ((l.map fun k => (⟨.zero, m_sh, [k, k]⟩ : OneLawTerm M)).map
      fun e => (e.mult : ℝ) * |e.evalProd z|).sum ≤ (l.length : ℝ) * ((m_sh : ℝ) * b ^ 2) := by
  induction l with
  | nil => simp
  | cons k ks ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    obtain ⟨hk0, hkb⟩ := hub k (by simp)
    have hev : (⟨.zero, m_sh, [k, k]⟩ : OneLawTerm M).evalProd z = (z k) ^ 2 := by
      simp [OneLawTerm.evalProd, sq]
    rw [hev, abs_of_nonneg (sq_nonneg _)]
    have hsq : (z k) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hk0 hkb 2
    have hih := ih fun k' hk' => hub k' (by simp [hk'])
    nlinarith [Nat.cast_nonneg (α := ℝ) m_sh, mul_nonneg (Nat.cast_nonneg (α := ℝ) m_sh) (sq_nonneg b)]

private lemma shunt_list_denom_const {M : ℕ} (l : List (Fin M)) (m_sh : ℕ) (c : ℝ) :
    ((l.map fun k => (⟨.zero, m_sh, [k, k]⟩ : OneLawTerm M)).map
      fun e => (e.mult : ℝ) * |e.evalProd (fun _ => c)|).sum =
        (l.length : ℝ) * ((m_sh : ℝ) * |c * (c * 1)|) := by
  induction l with
  | nil => simp
  | cons k ks ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [ih]
    dsimp [OneLawTerm.evalProd]
    ring

private lemma shunt_list_denom_ge_mem {M : ℕ} (l : List (Fin M)) (m_sh : ℕ) (z : Fin M → ℝ)
    {w : Fin M} (hw : w ∈ l) :
    (m_sh : ℝ) * (z w) ^ 2 ≤
      ((l.map fun k => (⟨.zero, m_sh, [k, k]⟩ : OneLawTerm M)).map
        fun e => (e.mult : ℝ) * |e.evalProd z|).sum := by
  induction l with
  | nil => cases hw
  | cons k ks ih =>
    simp only [List.map_cons, List.sum_cons, List.mem_cons] at hw ⊢
    have hterm_nn : 0 ≤ (m_sh : ℝ) * |(⟨.zero, m_sh, [k, k]⟩ : OneLawTerm M).evalProd z| :=
      mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
    have hrest_nn : 0 ≤ ((ks.map fun k' => (⟨.zero, m_sh, [k', k']⟩ : OneLawTerm M)).map
        fun e => (e.mult : ℝ) * |e.evalProd z|).sum :=
      List.sum_nonneg fun x hx => by
        rcases List.mem_map.1 hx with ⟨e, _, rfl⟩
        exact mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
    rcases hw with rfl | hmem
    · have hev : (⟨.zero, m_sh, [w, w]⟩ : OneLawTerm M).evalProd z = (z w) ^ 2 := by
        simp [OneLawTerm.evalProd, sq]
      rw [hev, abs_of_nonneg (sq_nonneg _)]
      linarith
    · have := ih hmem
      linarith

/-- **`CTS_04a` (Symmetry-Obstruction vs. Broken-Symmetry Finite-Step TDMA Slot Crystallization):**
On the rotationally symmetric `M`-oscillator shared-bus `tdmaContentionRing M` (`M ≥ 2`):
1. **Exact Symmetry Obstruction:** From any uniform initial amplitude `z_unif`, all `M` oscillators
   remain identically equal (`z_t i = z_t j`) across ALL `t : ℕ` (impossible to select distinct slots);
2. **Broken-Symmetry Contention Convergence into Eternal Collision-Free Period-`M` TDMA:** From ANY
   concurrent contended start (`z0 0 = z_win`, `0 ≤ z0 k ≤ z_lose` for `k ≠ 0`) where `z_win` clears
   rival bus contention onto slot `1` while quenching all `M - 1` weaker contenders into `[0, τ]`,
   contended rivalry resolves in **1 tick** into an all-time (`∀ t ≥ 1`) collision-free, period-`M`
   round-robin TDMA cycle (`z_t (t % M) ≥ z_hi` and `z_t k = 0` for all `k ≠ t % M`). -/
theorem cts04a_tdma_symmetry_obstruction_vs_broken_symmetry_convergence
    {M : ℕ} (hM : 2 ≤ M) (m_exc m_sh : ℕ)
    (g gL tau z_unif z_win z_lose z_hi : ℝ) (z0 : Fin M → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 < tau)
    (hzhi : 0 < z_hi)
    (hz0_win : z0 ⟨0, by omega⟩ = z_win)
    (hz0_lose : ∀ k : Fin M, k.1 ≠ 0 → 0 ≤ z0 k ∧ z0 k ≤ z_lose)
    (hwin_step1 : z_hi + tau ≤
      (g * ((m_exc : ℝ) * z_win ^ 2)) /
        (gL + g * ((m_exc : ℝ) * z_win ^ 2 + ((M - 1 : ℕ) : ℝ) * ((m_sh : ℝ) * z_lose ^ 2))))
    (hquench_step1 : g * ((m_exc : ℝ) * z_lose ^ 2) ≤ tau * (gL + g * ((m_sh : ℝ) * z_win ^ 2)))
    (hhold_free : z_hi + tau ≤ (g * ((m_exc : ℝ) * z_hi ^ 2)) / (gL + g * ((m_exc : ℝ) * z_hi ^ 2))) :
    let hM1 : 1 ≤ M := by omega
    let Gt := tdmaContentionRing M hM1 m_exc m_sh
    (∀ t : ℕ, ∀ i j : Fin M,
      ol1Iter g gL tau Gt (fun _ _ => 0) (fun _ => z_unif) t i =
        ol1Iter g gL tau Gt (fun _ _ => 0) (fun _ => z_unif) t j) ∧
    (∀ t : ℕ, 1 ≤ t →
      z_hi ≤ ol1Iter g gL tau Gt (fun _ _ => 0) z0 t ⟨t % M, Nat.mod_lt t (by omega)⟩ ∧
      ∀ k : Fin M, k.1 ≠ t % M → ol1Iter g gL tau Gt (fun _ _ => 0) z0 t k = 0) := by
  dsimp only
  have hM1 : 1 ≤ M := by omega
  have hM_pos : 0 < M := by omega
  set Gt := tdmaContentionRing M hM1 m_exc m_sh
  have hriv_len : ∀ p : Fin M, ((List.finRange M).erase p).length = M - 1 := fun p => by
    rw [List.length_erase_of_mem (List.mem_finRange p), List.length_finRange]
  -- Part 1: Uniform amplitude stays uniform across all `t : ℕ`
  have hunif_const : ∀ t : ℕ, ∃ c : ℝ,
      ol1Iter g gL tau Gt (fun _ _ => 0) (fun _ => z_unif) t = fun _ => c := by
    intro t; induction t with
    | zero => exact ⟨z_unif, rfl⟩
    | succ t ih =>
      obtain ⟨c, hc⟩ := ih
      set val : ℝ := shrinkTau tau ((g * ((m_exc : ℝ) * (c * (c * 1)))) /
        (gL + g * ((m_exc : ℝ) * |c * (c * 1)| + ((M - 1 : ℕ) : ℝ) * ((m_sh : ℝ) * |c * (c * 1)|))))
      refine ⟨val, funext fun i => ?_⟩
      dsimp only [ol1Iter]
      rw [hc]
      unfold ol1Step ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      dsimp only [Gt, tdmaContentionRing]
      simp only [List.map_cons, List.sum_cons, zero_add, abs_zero]
      rw [shunt_list_signedSum_zero, add_zero, shunt_list_denom_const, hriv_len]
      simp [TermSign.toReal, OneLawTerm.evalProd, val]
  have hpart1 : ∀ t : ℕ, ∀ i j : Fin M,
      ol1Iter g gL tau Gt (fun _ _ => 0) (fun _ => z_unif) t i =
        ol1Iter g gL tau Gt (fun _ _ => 0) (fun _ => z_unif) t j := by
    intro t i j
    obtain ⟨c, hc⟩ := hunif_const t
    rw [hc]
  -- Part 2: Step 1 resolves multi-oscillator contention onto slot `1 = 1 % M`, then rotates forever!
  have hstep1 :
      z_hi ≤ ol1Iter g gL tau Gt (fun _ _ => 0) z0 1 ⟨1 % M, Nat.mod_lt 1 hM_pos⟩ ∧
      ∀ k : Fin M, k.1 ≠ 1 % M → ol1Iter g gL tau Gt (fun _ _ => 0) z0 1 k = 0 := by
    have h1_mod : 1 % M = 1 := Nat.mod_eq_of_lt (by omega)
    set slot1 : Fin M := ⟨1 % M, Nat.mod_lt 1 hM_pos⟩
    set slot0 : Fin M := ⟨0, hM_pos⟩
    have hprev1 : ringPrev hM1 slot1 = slot0 := by
      have := ringPrev_succ_mod hM 0
      simpa using this
    refine ⟨?_, ?_⟩
    · dsimp only [ol1Iter]
      set l_riv := (List.finRange M).erase (ringPrev hM1 slot1)
      have hS1 : Gt.signedSum z0 slot1 = (m_exc : ℝ) * z_win ^ 2 := by
        unfold OneLawHypergraph.signedSum
        dsimp only [Gt, tdmaContentionRing]
        simp only [List.map_cons, List.sum_cons, shunt_list_signedSum_zero, add_zero]
        rw [hprev1]
        simp [TermSign.toReal, OneLawTerm.evalProd, hz0_win, sq]
      have hub_riv : ∀ k ∈ l_riv, 0 ≤ z0 k ∧ z0 k ≤ z_lose := by
        intro k hk
        have hkne : k ≠ slot0 := by
          rw [← hprev1]
          intro heq; subst heq
          exact (List.nodup_finRange M).not_mem_erase hk
        exact hz0_lose k fun hval => hkne (Fin.ext hval)
      have hD1_le : Gt.denomSum z0 slot1 ≤
          (m_exc : ℝ) * z_win ^ 2 + ((M - 1 : ℕ) : ℝ) * ((m_sh : ℝ) * z_lose ^ 2) := by
        unfold OneLawHypergraph.denomSum
        simp only [Gt, tdmaContentionRing, List.map_cons, List.sum_cons]
        have hsh_bd := shunt_list_denom_le l_riv m_sh z0 z_lose hub_riv
        rw [hriv_len] at hsh_bd
        dsimp only [l_riv] at hsh_bd
        rw [hprev1] at hsh_bd ⊢
        have hev : (⟨.pos, m_exc, [slot0, slot0]⟩ : OneLawTerm M).evalProd z0 = z_win ^ 2 := by
          simp [OneLawTerm.evalProd, hz0_win, sq]
        rw [hev, abs_of_nonneg (sq_nonneg _)]
        linarith
      have hD1_nn : 0 ≤ Gt.denomSum z0 slot1 :=
        List.sum_nonneg fun x hx => by
          rcases List.mem_map.1 hx with ⟨e, _, rfl⟩
          exact mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
      have hT1 : ol1Target g gL Gt (fun _ => 0) z0 slot1 =
          (g * ((m_exc : ℝ) * z_win ^ 2)) / (gL + g * Gt.denomSum z0 slot1) := by
        unfold ol1Target; rw [hS1]; simp
      have hd_act : 0 < gL + g * Gt.denomSum z0 slot1 := by nlinarith
      have hd_ub : gL + g * Gt.denomSum z0 slot1 ≤
          gL + g * ((m_exc : ℝ) * z_win ^ 2 + ((M - 1 : ℕ) : ℝ) * ((m_sh : ℝ) * z_lose ^ 2)) := by
        linarith [mul_le_mul_of_nonneg_left hD1_le hg.le]
      have hnum_nn : 0 ≤ g * ((m_exc : ℝ) * z_win ^ 2) := by positivity
      have hT1_ge :
          (g * ((m_exc : ℝ) * z_win ^ 2)) /
              (gL + g * ((m_exc : ℝ) * z_win ^ 2 + ((M - 1 : ℕ) : ℝ) * ((m_sh : ℝ) * z_lose ^ 2))) ≤
            ol1Target g gL Gt (fun _ => 0) z0 slot1 := by
        rw [hT1]
        exact div_le_div_of_nonneg_left hnum_nn hd_act hd_ub
      have hge : z_hi + tau ≤ ol1Target g gL Gt (fun _ => 0) z0 slot1 := hwin_step1.trans hT1_ge
      unfold ol1Step shrinkTau
      rw [if_pos (by linarith)]
      linarith
    · intro k hk_ne
      dsimp only [ol1Iter]
      have hprev_ne0 : (ringPrev hM1 k).1 ≠ 0 := by
        have := ringPrev_ne_of_ne_succ_mod hM 0 k hk_ne
        simpa using this
      obtain ⟨hp_nn, hp_le⟩ := hz0_lose (ringPrev hM1 k) hprev_ne0
      have h0_ne_prev : slot0 ≠ ringPrev hM1 k := fun heq => hprev_ne0 (congrArg Fin.val heq.symm)
      have h0_mem : slot0 ∈ (List.finRange M).erase (ringPrev hM1 k) :=
        (List.mem_erase_of_ne h0_ne_prev).2 (List.mem_finRange slot0)
      have hSk_le : Gt.signedSum z0 k ≤ (m_exc : ℝ) * z_lose ^ 2 := by
        unfold OneLawHypergraph.signedSum
        simp only [Gt, tdmaContentionRing, List.map_cons, List.sum_cons,
          shunt_list_signedSum_zero, add_zero]
        simp only [TermSign.toReal, one_mul, OneLawTerm.evalProd,
          List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        have hsq : (z0 (ringPrev hM1 k)) ^ 2 ≤ z_lose ^ 2 := pow_le_pow_left₀ hp_nn hp_le 2
        nlinarith [Nat.cast_nonneg (α := ℝ) m_exc]
      have hSk_nn : 0 ≤ Gt.signedSum z0 k := by
        unfold OneLawHypergraph.signedSum
        simp only [Gt, tdmaContentionRing, List.map_cons, List.sum_cons,
          shunt_list_signedSum_zero, add_zero]
        simp only [TermSign.toReal, one_mul, OneLawTerm.evalProd,
          List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
        exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hp_nn hp_nn)
      have hDk_ge : (m_sh : ℝ) * z_win ^ 2 ≤ Gt.denomSum z0 k := by
        unfold OneLawHypergraph.denomSum
        dsimp only [Gt, tdmaContentionRing]
        simp only [List.map_cons, List.sum_cons]
        have hexc_nn : 0 ≤ (m_exc : ℝ) * |(⟨.pos, m_exc, [ringPrev hM1 k, ringPrev hM1 k]⟩ : OneLawTerm M).evalProd z0| :=
          mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
        have hsh_ge := shunt_list_denom_ge_mem ((List.finRange M).erase (ringPrev hM1 k)) m_sh z0 h0_mem
        rw [hz0_win] at hsh_ge
        linarith
      have hden_k : 0 < gL + g * Gt.denomSum z0 k := by
        have : 0 ≤ Gt.denomSum z0 k := le_trans (by positivity) hDk_ge
        nlinarith
      have hTk_eq : ol1Target g gL Gt (fun _ => 0) z0 k =
          (g * Gt.signedSum z0 k) / (gL + g * Gt.denomSum z0 k) := by
        unfold ol1Target; simp
      have hTk_nn : 0 ≤ ol1Target g gL Gt (fun _ => 0) z0 k := by
        rw [hTk_eq]; exact div_nonneg (mul_nonneg hg.le hSk_nn) hden_k.le
      have hTk_le : ol1Target g gL Gt (fun _ => 0) z0 k ≤ tau := by
        rw [hTk_eq, div_le_iff₀ hden_k]
        have h1 : g * Gt.signedSum z0 k ≤ g * ((m_exc : ℝ) * z_lose ^ 2) :=
          mul_le_mul_of_nonneg_left hSk_le hg.le
        have h2 : tau * (gL + g * ((m_sh : ℝ) * z_win ^ 2)) ≤ tau * (gL + g * Gt.denomSum z0 k) :=
          mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left hDk_ge hg.le]) htau.le
        linarith
      unfold ol1Step shrinkTau
      rw [if_neg (not_lt.2 hTk_le), if_neg (by linarith)]
  -- Now induction for all `t = 1 + d` (`d : ℕ`)!
  refine ⟨hpart1, ?_⟩
  have hfrom1 : ∀ d : ℕ,
      z_hi ≤ ol1Iter g gL tau Gt (fun _ _ => 0) z0 (1 + d) ⟨(1 + d) % M, Nat.mod_lt _ hM_pos⟩ ∧
      ∀ k : Fin M, k.1 ≠ (1 + d) % M → ol1Iter g gL tau Gt (fun _ _ => 0) z0 (1 + d) k = 0 := by
    intro d; induction d with
    | zero => simpa using hstep1
    | succ d ih =>
      rw [← Nat.add_assoc]
      set t := 1 + d
      set zt := ol1Iter g gL tau Gt (fun _ _ => 0) z0 t
      have hprev_act : ringPrev hM1 ⟨(t + 1) % M, Nat.mod_lt _ hM_pos⟩ =
          ⟨t % M, Nat.mod_lt t hM_pos⟩ := ringPrev_succ_mod hM t
      refine ⟨?_, ?_⟩
      · dsimp only [ol1Iter]
        set cur : Fin M := ⟨(t + 1) % M, Nat.mod_lt _ hM_pos⟩
        have hzp : z_hi ≤ zt (ringPrev hM1 cur) := by rw [hprev_act]; exact ih.1
        have hzp_nn : 0 ≤ zt (ringPrev hM1 cur) := hzhi.le.trans hzp
        have hriv_zero : ∀ k ∈ (List.finRange M).erase (ringPrev hM1 cur), zt k = 0 := by
          intro k hk
          have hkne : k ≠ ringPrev hM1 cur := fun heq => by
            subst heq; exact (List.nodup_finRange M).not_mem_erase hk
          rw [hprev_act] at hkne
          exact ih.2 k fun hv => hkne (Fin.ext hv)
        have hsh_D0 : (((List.finRange M).erase (ringPrev hM1 cur)).map
            (fun k => (⟨.zero, m_sh, [k, k]⟩ : OneLawTerm M)) |>.map
            (fun e => (e.mult : ℝ) * |e.evalProd zt|)).sum = 0 := by
          have hbd := shunt_list_denom_le _ m_sh zt 0 fun k hk =>
            ⟨by rw [hriv_zero k hk], by rw [hriv_zero k hk]⟩
          have hnn : 0 ≤ (((List.finRange M).erase (ringPrev hM1 cur)).map
              (fun k => (⟨.zero, m_sh, [k, k]⟩ : OneLawTerm M)) |>.map
              (fun e => (e.mult : ℝ) * |e.evalProd zt|)).sum :=
            List.sum_nonneg fun x hx => by
              rcases List.mem_map.1 hx with ⟨e, _, rfl⟩
              exact mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
          have h0 : (((List.finRange M).erase (ringPrev hM1 cur)).length : ℝ) * ((m_sh : ℝ) * (0 : ℝ) ^ 2) = 0 := by ring
          linarith
        have hT : ol1Target g gL Gt (fun _ => 0) zt cur =
            (g * ((m_exc : ℝ) * (zt (ringPrev hM1 cur)) ^ 2)) /
              (gL + g * ((m_exc : ℝ) * (zt (ringPrev hM1 cur)) ^ 2)) := by
          unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
          have _ := hzp_nn
          simp only [Gt, tdmaContentionRing, List.map_cons, List.sum_cons, zero_add, abs_zero,
            shunt_list_signedSum_zero, hsh_D0, add_zero]
          simp [TermSign.toReal, OneLawTerm.evalProd, sq]
        have hd1 : 0 < gL + g * ((m_exc : ℝ) * z_hi ^ 2) := by positivity
        have hd2 : 0 < gL + g * ((m_exc : ℝ) * (zt (ringPrev hM1 cur)) ^ 2) := by positivity
        have hmono :
            (g * ((m_exc : ℝ) * z_hi ^ 2)) / (gL + g * ((m_exc : ℝ) * z_hi ^ 2)) ≤
              ol1Target g gL Gt (fun _ => 0) zt cur := by
          rw [hT, div_le_div_iff₀ hd1 hd2]
          have hsq : z_hi ^ 2 ≤ (zt (ringPrev hM1 cur)) ^ 2 := by nlinarith
          have hdiff :
              g * ((m_exc : ℝ) * (zt (ringPrev hM1 cur)) ^ 2) * (gL + g * ((m_exc : ℝ) * z_hi ^ 2)) -
                g * ((m_exc : ℝ) * z_hi ^ 2) * (gL + g * ((m_exc : ℝ) * (zt (ringPrev hM1 cur)) ^ 2)) =
              (g * gL * (m_exc : ℝ)) * ((zt (ringPrev hM1 cur)) ^ 2 - z_hi ^ 2) := by ring
          have hgg : 0 ≤ g * gL * (m_exc : ℝ) := by positivity
          nlinarith
        have hge : z_hi + tau ≤ ol1Target g gL Gt (fun _ => 0) zt cur := hhold_free.trans hmono
        unfold ol1Step shrinkTau
        rw [if_pos (by linarith)]
        linarith
      · intro k hk_ne
        dsimp only [ol1Iter]
        have hprev_ne : (ringPrev hM1 k).1 ≠ t % M := ringPrev_ne_of_ne_succ_mod hM t k hk_ne
        have hzero_p : zt (ringPrev hM1 k) = 0 := ih.2 (ringPrev hM1 k) hprev_ne
        apply ol1Step_exactDarkRest_of_gatedTerms g gL tau htau.le Gt (fun _ => 0) zt k rfl
        intro e he hs
        dsimp only [Gt, tdmaContentionRing] at he
        simp only [List.mem_cons] at he
        rcases he with rfl | hmem
        · exact ⟨ringPrev hM1 k, by simp, hzero_p⟩
        · rcases List.mem_map.1 hmem with ⟨k', _, rfl⟩
          exact absurd rfl hs
  intro t ht1
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht1
  exact hfrom1 d

/-- **`CTS_04b` (Asynchronous BFT Convergence From Conflicting Honest States & `2f < 2f + 1` Split-Honest Forgery Wall):**
1. **Asynchronous Multi-Hop Convergence From Conflicting Honest Initial States:** When honest nodes
   start in conflicting states (`Seed ⊆ Honest` at `≥ zhi`, while `Honest \ Seed` may start at `0`
   or arbitrary mixed values in `[0, 1)`), if `Seed` self-sustains and drives every `h ∈ Honest`
   above `zhi`, then under arbitrary equivocating traitor surges `u ≥ 0` and arbitrary async
   schedules where each honest node takes at least one full step `S (t_sched h) h = true, r = 1`
   before horizon `T`, **all honest nodes converge into unanimous `[zhi, 1)` agreement for all `t ≥ T`**!
2. **Split-Honest `2f < 2f + 1` Forgery Wall Converse:** Conversely, when honest nodes are split with
   at most `f` active honest nodes (`ActiveHon`) and at most `f` traitors (`Byz`) against `q`-quorum
   edges (`2 * f + 1 ≤ q`), even maximal traitor collusion cannot forge a positive honest step (`= 0`). -/
theorem cts04b_bft_conflicting_honest_async_convergence_and_split_forgery_wall
    {N : ℕ} (G G_q : OneLawHypergraph N)
    (Seed Honest ActiveHon Byz : Finset (Fin N)) (f q T : ℕ)
    (t_sched : Fin N → ℕ)
    (g gL tau zhi : ℝ)
    (S : ℕ → Fin N → Bool) (r u : ℕ → Fin N → ℝ) (z0 z_split : Fin N → ℝ)
    (hg : 0 < g) (hgL : 0 < gL) (htau : 0 ≤ tau) (hzhi : 0 ≤ zhi)
    (hexc : ∀ i : Fin N, ∀ e ∈ G.incoming i, e.sign = TermSign.pos)
    (hSeed_sub : Seed ⊆ Honest)
    (hHon_pull : ∀ h ∈ Honest,
      zhi ≤ ol1Step g gL tau G (fun _ => 0) (fun j => if j ∈ Seed then zhi else 0) h)
    (hr0 : ∀ t i, 0 < r t i) (hr1 : ∀ t i, r t i ≤ 1)
    (hu : ∀ t i, 0 ≤ u t i)
    (hz0_nn : ∀ i, 0 ≤ z0 i) (hz0_lt1 : ∀ i, z0 i < 1)
    (hz0_seed : ∀ s : Fin N, s ∈ Seed → zhi ≤ z0 s)
    (hfair : ∀ h ∈ Honest, t_sched h < T ∧ S (t_sched h) h = true ∧ r (t_sched h) h = 1)
    (hAct_card : ActiveHon.card ≤ f) (hByz_card : Byz.card ≤ f) (hq_wall : 2 * f + 1 ≤ q)
    (hquorum_q : ∀ h ∈ Honest, ∀ e ∈ G_q.incoming h, e.sign ≠ TermSign.zero →
      q ≤ e.factors.toFinset.card)
    (hsplit_zero : ∀ j : Fin N, j ∉ ActiveHon ∪ Byz → z_split j = 0) :
    (∀ t : ℕ, T ≤ t → ∀ h ∈ Honest,
      zhi ≤ ol1AsyncIter g gL tau G S r u z0 t h ∧ ol1AsyncIter g gL tau G S r u z0 t h < 1) ∧
    (∀ h ∈ Honest, ol1Step g gL tau G_q (fun _ => 0) z_split h = 0) := by
  have hSeed_hold : ∀ s : Fin N, s ∈ Seed →
      zhi ≤ ol1Step g gL tau G (fun _ => 0) (fun j => if j ∈ Seed then zhi else 0) s :=
    fun s hs => hHon_pull s (hSeed_sub hs)
  have hSeed_all : ∀ t : ℕ,
      (∀ i : Fin N, 0 ≤ ol1AsyncIter g gL tau G S r u z0 t i ∧
        ol1AsyncIter g gL tau G S r u z0 t i < 1) ∧
      (∀ s : Fin N, s ∈ Seed → zhi ≤ ol1AsyncIter g gL tau G S r u z0 t s) :=
    r37_bft_quorum_all_time_async_one_consensus_under_arbitrary_byzantine_churn
      G (fun j => j ∈ Seed) g gL tau zhi hg hgL htau hzhi hexc hSeed_hold
      S r u z0 hr0 hr1 hu hz0_nn hz0_lt1 hz0_seed
  set zSeed : Fin N → ℝ := fun j => if j ∈ Seed then zhi else 0
  have hzSeed_nn : ∀ j, 0 ≤ zSeed j := fun j => by dsimp [zSeed]; split_ifs <;> linarith
  have hpull_any : ∀ (t : ℕ) (h : Fin N), h ∈ Honest →
      zhi ≤ ol1Step g gL tau G (u t) (ol1AsyncIter g gL tau G S r u z0 t) h := by
    intro t h hh
    have hzSeed_le : ∀ j, zSeed j ≤ ol1AsyncIter g gL tau G S r u z0 t j := by
      intro j; dsimp [zSeed]
      split_ifs with hj
      · exact (hSeed_all t).2 j hj
      · exact ((hSeed_all t).1 j).1
    have hmono := (r37_bft_pure_excitatory_hypergraph_global_state_monotonicity
      G g gL tau hg.le hgL htau (fun _ => 0) (u t) zSeed
      (ol1AsyncIter g gL tau G S r u z0 t) h (hexc h) le_rfl (hu t h) hzSeed_nn hzSeed_le).2
    exact (hHon_pull h hh).trans hmono
  refine ⟨?_, ?_⟩
  · intro t htT h hh
    obtain ⟨ht_lt, hS_tr, hr_one⟩ := hfair h hh
    have hat_succ : zhi ≤ ol1AsyncIter g gL tau G S r u z0 (t_sched h + 1) h := by
      simp only [ol1AsyncIter, ol1AsyncStep, hS_tr, ↓reduceIte, hr_one]
      have hst := hpull_any (t_sched h) h hh
      linarith
    have hpersist : ∀ d : ℕ, zhi ≤ ol1AsyncIter g gL tau G S r u z0 (t_sched h + 1 + d) h := by
      intro d; induction d with
      | zero => simpa using hat_succ
      | succ d ih =>
        rw [← Nat.add_assoc]
        set tau_t := t_sched h + 1 + d
        simp only [ol1AsyncIter, ol1AsyncStep]
        split_ifs with hSt
        · have hst := hpull_any tau_t h hh
          have hr_p : 0 ≤ r tau_t h := (hr0 tau_t h).le
          have h1r_p : 0 ≤ 1 - r tau_t h := sub_nonneg.2 (hr1 tau_t h)
          nlinarith
        · exact ih
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (lt_of_lt_of_le ht_lt htT : t_sched h + 1 ≤ t)
    rw [hd]
    exact ⟨hpersist d, ((hSeed_all (t_sched h + 1 + d)).1 h).2⟩
  · intro h hh
    apply ol1Step_exactDarkRest_of_gatedTerms g gL tau htau G_q (fun _ => 0) z_split h rfl
    intro e he hs
    have hcard_u : (ActiveHon ∪ Byz).card < e.factors.toFinset.card := by
      have hu_le : (ActiveHon ∪ Byz).card ≤ 2 * f := by
        calc (ActiveHon ∪ Byz).card ≤ ActiveHon.card + Byz.card := Finset.card_union_le _ _
          _ ≤ f + f := Nat.add_le_add hAct_card hByz_card
          _ = 2 * f := by omega
      have hq_e := hquorum_q h hh e he hs
      omega
    have hnot_sub : ¬ (e.factors.toFinset ⊆ ActiveHon ∪ Byz) :=
      fun hsub => not_le_of_gt hcard_u (Finset.card_le_card hsub)
    obtain ⟨j, hj_mem, hj_not⟩ := Finset.not_subset.1 hnot_sub
    exact ⟨j, List.mem_toFinset.1 hj_mem, hsplit_zero j hj_not⟩

/-! ## §5. `CTS_05` — Multi-Rate Cross-Domain Semiconjugacy Spans (`N_A ≠ N_B`) & Summary Collision vs. `CEGAR` -/

/-- **`CTS_05a` (Multi-Rate Cross-Domain Dynamical Semiconjugacy Span Across Unequal System Sizes `N_A ≠ N_B`):**
Whenever two systems `(G_A, N_A)` and `(G_B, N_B)` of arbitrary (potentially unequal) dimensions
project equitably onto a common macro-core `(G_0, K)` via `π_A : Fin N_A → Fin K` and
`π_B : Fin N_B → Fin K`, their multi-rate leaky trajectories under rate pullbacks `r_0 ∘ π_A` and
`r_0 ∘ π_B` agree identically with `(G_0, r_0)` and with each other (`0.0` drift across all `t : ℕ`,
all `τ ≥ 0`, and all `r_0`). -/
theorem cts05a_multirate_cross_domain_semiconjugacy_span
    {NA NB K : ℕ} (g gL tau : ℝ)
    (GA : OneLawHypergraph NA) (GB : OneLawHypergraph NB) (G0 : OneLawHypergraph K)
    (πA : Fin NA → Fin K) (πB : Fin NB → Fin K)
    (hSA : ∀ (zm : Fin K → ℝ) (i : Fin NA), GA.signedSum (zm ∘ πA) i = G0.signedSum zm (πA i))
    (hDA : ∀ (zm : Fin K → ℝ) (i : Fin NA), GA.denomSum (zm ∘ πA) i = G0.denomSum zm (πA i))
    (hSB : ∀ (zm : Fin K → ℝ) (i : Fin NB), GB.signedSum (zm ∘ πB) i = G0.signedSum zm (πB i))
    (hDB : ∀ (zm : Fin K → ℝ) (i : Fin NB), GB.denomSum (zm ∘ πB) i = G0.denomSum zm (πB i))
    (r0 : Fin K → ℝ) (u0 : ℕ → Fin K → ℝ) (z0 : Fin K → ℝ) :
    (∀ (t : ℕ) (iA : Fin NA),
      ol1LeakyIter g gL tau GA (r0 ∘ πA) (fun s => u0 s ∘ πA) (z0 ∘ πA) t iA =
        ol1LeakyIter g gL tau G0 r0 u0 z0 t (πA iA)) ∧
    (∀ (t : ℕ) (iB : Fin NB),
      ol1LeakyIter g gL tau GB (r0 ∘ πB) (fun s => u0 s ∘ πB) (z0 ∘ πB) t iB =
        ol1LeakyIter g gL tau G0 r0 u0 z0 t (πB iB)) ∧
    (∀ (t : ℕ) (iA : Fin NA) (iB : Fin NB), πA iA = πB iB →
      ol1LeakyIter g gL tau GA (r0 ∘ πA) (fun s => u0 s ∘ πA) (z0 ∘ πA) t iA =
        ol1LeakyIter g gL tau GB (r0 ∘ πB) (fun s => u0 s ∘ πB) (z0 ∘ πB) t iB) := by
  have hproj : ∀ {M : ℕ} (GM : OneLawHypergraph M) (piM : Fin M → Fin K),
      (∀ (zm : Fin K → ℝ) (i : Fin M), GM.signedSum (zm ∘ piM) i = G0.signedSum zm (piM i)) →
      (∀ (zm : Fin K → ℝ) (i : Fin M), GM.denomSum (zm ∘ piM) i = G0.denomSum zm (piM i)) →
      ∀ (t : ℕ) (i : Fin M),
        ol1LeakyIter g gL tau GM (r0 ∘ piM) (fun s => u0 s ∘ piM) (z0 ∘ piM) t i =
          ol1LeakyIter g gL tau G0 r0 u0 z0 t (piM i) := by
    intro M GM piM hS hD t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro i
      have hfun : ol1LeakyIter g gL tau GM (r0 ∘ piM) (fun s => u0 s ∘ piM) (z0 ∘ piM) t =
          (ol1LeakyIter g gL tau G0 r0 u0 z0 t) ∘ piM := funext ih
      dsimp only [ol1LeakyIter, ol1LeakyStep]
      rw [hfun]
      have hst := theia_equitableQuotient_stepSemiconjugacy g gL tau GM G0 piM ⟨hS, hD⟩
        (u0 t) (ol1LeakyIter g gL tau G0 r0 u0 z0 t) i
      simp only [Function.comp_apply, hst]
  have hA := hproj GA πA hSA hDA
  have hB := hproj GB πB hSB hDB
  refine ⟨hA, hB, fun t iA iB hEq => ?_⟩
  rw [hA t iA, hB t iB, hEq]

/-- Delayed 2-hop shunt chain `0 → 1 → 2 ⊣ 3 ↺` in ambient dimension `N ≥ 4`. -/
def summaryCollisionChain (N : ℕ) (hN : 4 ≤ N) (m_w : ℕ) : OneLawHypergraph N :=
  let n0 : Fin N := ⟨0, by omega⟩
  let n1 : Fin N := ⟨1, by omega⟩
  let n2 : Fin N := ⟨2, by omega⟩
  let n3 : Fin N := ⟨3, by omega⟩
  ⟨fun i =>
    if i = n1 then [⟨.pos, m_w, [n0]⟩]
    else if i = n2 then [⟨.pos, m_w, [n1]⟩]
    else if i = n3 then [⟨.pos, m_w, [n3, n3]⟩, ⟨.zero, m_w, [n2]⟩]
    else []⟩

/-- Parallel 1-hop fork `1 ← 0 → 2` with immediate shunt `1 ⊣ 3 ↺` in ambient dimension `N ≥ 4`. -/
def summaryCollisionFork (N : ℕ) (hN : 4 ≤ N) (m_w : ℕ) : OneLawHypergraph N :=
  let n0 : Fin N := ⟨0, by omega⟩
  let n1 : Fin N := ⟨1, by omega⟩
  let n2 : Fin N := ⟨2, by omega⟩
  let n3 : Fin N := ⟨3, by omega⟩
  ⟨fun i =>
    if i = n1 then [⟨.pos, m_w, [n0]⟩]
    else if i = n2 then [⟨.pos, m_w, [n0]⟩]
    else if i = n3 then [⟨.pos, m_w, [n3, n3]⟩, ⟨.zero, m_w, [n1]⟩]
    else []⟩

/-- **`CTS_05b` (Summary-Fingerprint & 1-Step Readout Collision vs. `t = 2` Rupture Divergence & `CEGAR` Separation):**
For EVERY ambient dimension `N ≥ 4`, `summaryCollisionChain N` and `summaryCollisionFork N` (`m_w = 8`,
`g = 11/32, gL = 1/2, 0 ≤ τ ≤ 1/100`) have **identical per-node incoming edge counts, identical total
excitatory/shunt/arity/multiplicity histograms, and identical `t = 0` and `t = 1` latch states on
node `3`**, YET diverge oppositely at `t = 2` (`G_chain` holds latch `3` healthy `> 3/5`, while
`G_fork` ruptures latch `3` below `< 1/2`), and `cegarRefineStep` splits their `t = 1` states under
coarse latch observation `q(z) = z(3)` in a single refinement step! -/
theorem cts05b_summary_fingerprint_collision_vs_cegar_separation
    {N : ℕ} (hN : 4 ≤ N) (g gL tau : ℝ)
    (hg : g = 11 / 32) (hgL : gL = 1 / 2) (htau0 : 0 ≤ tau) (htau1 : tau ≤ 1 / 100) :
    let n0 : Fin N := ⟨0, by omega⟩
    let n3 : Fin N := ⟨3, by omega⟩
    let Gc := summaryCollisionChain N hN 8
    let Gf := summaryCollisionFork N hN 8
    let z_init : Fin N → ℝ := fun i => if i = n0 then 4 / 5 else if i = n3 then 3 / 4 else 0
    let q_latch : (Fin N → ℝ) → ℝ := fun z => z n3
    let z1_c := ol1Iter g gL tau Gc (fun _ _ => 0) z_init 1
    let z1_f := ol1Iter g gL tau Gf (fun _ _ => 0) z_init 1
    (∀ i : Fin N, (Gc.incoming i).length = (Gf.incoming i).length) ∧
    q_latch z1_c = q_latch z1_f ∧
    3 / 5 < ol1Iter g gL tau Gc (fun _ _ => 0) z_init 2 n3 ∧
    ol1Iter g gL tau Gf (fun _ _ => 0) z_init 2 n3 < 1 / 2 ∧
    cegarRefineStep [ol1Step g gL tau Gc (fun _ => 0)] q_latch z1_c ≠
      cegarRefineStep [ol1Step g gL tau Gc (fun _ => 0)] q_latch z1_f := by
  dsimp only
  set n0 : Fin N := ⟨0, by omega⟩
  set n1 : Fin N := ⟨1, by omega⟩
  set n2 : Fin N := ⟨2, by omega⟩
  set n3 : Fin N := ⟨3, by omega⟩
  set Gc := summaryCollisionChain N hN 8
  set Gf := summaryCollisionFork N hN 8
  set z_init : Fin N → ℝ := fun i => if i = n0 then 4 / 5 else if i = n3 then 3 / 4 else 0
  set q_latch : (Fin N → ℝ) → ℝ := fun z => z n3
  have hne10 : n1 ≠ n0 := fun h => by have := congrArg Fin.val h; dsimp [n1, n0] at this; omega
  have hne13 : n1 ≠ n3 := fun h => by have := congrArg Fin.val h; dsimp [n1, n3] at this; omega
  have hne20 : n2 ≠ n0 := fun h => by have := congrArg Fin.val h; dsimp [n2, n0] at this; omega
  have hne23 : n2 ≠ n3 := fun h => by have := congrArg Fin.val h; dsimp [n2, n3] at this; omega
  have hne30 : n3 ≠ n0 := fun h => by have := congrArg Fin.val h; dsimp [n3, n0] at this; omega
  -- 1. Equal incoming degree at every node
  have hdeg : ∀ i : Fin N, (Gc.incoming i).length = (Gf.incoming i).length := by
    intro i
    simp only [Gc, Gf, summaryCollisionChain, summaryCollisionFork]
    split_ifs <;> rfl
  have hGc_in2 : Gc.incoming n2 = [⟨.pos, 8, [n1]⟩] := by
    dsimp only [Gc, summaryCollisionChain]
    rw [if_neg (by simp [n2, Fin.ext_iff]), if_pos (Fin.ext rfl)]
  have hGc_in3 : Gc.incoming n3 = [⟨.pos, 8, [n3, n3]⟩, ⟨.zero, 8, [n2]⟩] := by
    dsimp only [Gc, summaryCollisionChain]
    rw [if_neg (by simp [n3, Fin.ext_iff]), if_neg (by simp [n3, Fin.ext_iff]),
      if_pos (Fin.ext rfl)]
  have hGf_in1 : Gf.incoming n1 = [⟨.pos, 8, [n0]⟩] := by
    dsimp only [Gf, summaryCollisionFork]
    rw [if_pos (Fin.ext rfl)]
  have hGf_in2 : Gf.incoming n2 = [⟨.pos, 8, [n0]⟩] := by
    dsimp only [Gf, summaryCollisionFork]
    rw [if_neg (by simp [n2, Fin.ext_iff]), if_pos (Fin.ext rfl)]
  have hGf_in3 : Gf.incoming n3 = [⟨.pos, 8, [n3, n3]⟩, ⟨.zero, 8, [n1]⟩] := by
    dsimp only [Gf, summaryCollisionFork]
    rw [if_neg (by simp [n3, Fin.ext_iff]), if_neg (by simp [n3, Fin.ext_iff]),
      if_pos (Fin.ext rfl)]
  -- Evaluate `t = 1` states cleanly
  have hz_init_0 : z_init n0 = 4 / 5 := by simp [z_init]
  have hz_init_1 : z_init n1 = 0 := by simp [z_init, hne10, hne13]
  have hz_init_2 : z_init n2 = 0 := by simp [z_init, hne20, hne23]
  have hz_init_3 : z_init n3 = 3 / 4 := by simp [z_init, hne30]
  have hT1_c3 : ol1Target g gL Gc (fun _ => 0) z_init n3 = 99 / 131 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    rw [hGc_in3]
    norm_num [OneLawTerm.evalProd, TermSign.toReal, hz_init_3, hz_init_2, hg, hgL]
  have hT1_f3 : ol1Target g gL Gf (fun _ => 0) z_init n3 = 99 / 131 := by
    unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
    rw [hGf_in3]
    norm_num [OneLawTerm.evalProd, TermSign.toReal, hz_init_3, hz_init_1, hg, hgL]
  have hz1_3_eq : ol1Iter g gL tau Gc (fun _ _ => 0) z_init 1 n3 =
      ol1Iter g gL tau Gf (fun _ _ => 0) z_init 1 n3 := by
    dsimp only [ol1Iter, ol1Step]
    rw [hT1_c3, hT1_f3]
  have hz1_c3_val : ol1Iter g gL tau Gc (fun _ _ => 0) z_init 1 n3 = 99 / 131 - tau := by
    dsimp only [ol1Iter, ol1Step]
    rw [hT1_c3]
    unfold shrinkTau
    rw [if_pos (by linarith)]
  have hz1_c2_zero : ol1Iter g gL tau Gc (fun _ _ => 0) z_init 1 n2 = 0 := by
    dsimp only [ol1Iter]
    apply ol1Step_exactDarkRest_of_gatedTerms g gL tau htau0 Gc (fun _ => 0) z_init n2 rfl
    intro e he _
    rw [hGc_in2, List.mem_singleton] at he
    subst he
    exact ⟨n1, by simp, hz_init_1⟩
  have hz1_f1_val : ol1Iter g gL tau Gf (fun _ _ => 0) z_init 1 n1 = 22 / 27 - tau := by
    dsimp only [ol1Iter, ol1Step]
    have hT : ol1Target g gL Gf (fun _ => 0) z_init n1 = 22 / 27 := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      rw [hGf_in1]
      norm_num [OneLawTerm.evalProd, TermSign.toReal, hz_init_0, hg, hgL]
    rw [hT]; unfold shrinkTau; rw [if_pos (by linarith)]
  have hz1_f2_val : ol1Iter g gL tau Gf (fun _ _ => 0) z_init 1 n2 = 22 / 27 - tau := by
    dsimp only [ol1Iter, ol1Step]
    have hT : ol1Target g gL Gf (fun _ => 0) z_init n2 = 22 / 27 := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      rw [hGf_in2]
      norm_num [OneLawTerm.evalProd, TermSign.toReal, hz_init_0, hg, hgL]
    rw [hT]; unfold shrinkTau; rw [if_pos (by linarith)]
  -- 2. At `t = 2`, `Gc` holds `n3 > 3/5`, whereas `Gf` ruptures `n3 < 1/2`!
  set z1c := ol1Iter g gL tau Gc (fun _ _ => 0) z_init 1
  set z1f := ol1Iter g gL tau Gf (fun _ _ => 0) z_init 1
  have hz1c3_ge : 7 / 10 ≤ z1c n3 := by rw [hz1_c3_val]; linarith
  have hz2_c3_gt : 3 / 5 < ol1Iter g gL tau Gc (fun _ _ => 0) z_init 2 n3 := by
    change 3 / 5 < shrinkTau tau (ol1Target g gL Gc (fun _ => 0) z1c n3)
    set T2c := ol1Target g gL Gc (fun _ => 0) z1c n3
    have hT2c : T2c = (g * (8 * (z1c n3) ^ 2)) / (gL + g * (8 * (z1c n3) ^ 2)) := by
      dsimp only [T2c]
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      rw [hGc_in3]
      have hz2_0 : z1c n2 = 0 := hz1_c2_zero
      have hsq_nn : 0 ≤ z1c n3 * (z1c n3 * 1) := by nlinarith
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        OneLawTerm.evalProd, List.prod_cons, List.prod_nil,
        hz2_0, abs_zero, add_zero, zero_add, TermSign.toReal, abs_of_nonneg hsq_nn]
      ring
    have hden2c : 0 < gL + g * (8 * (z1c n3) ^ 2) := by rw [hg, hgL]; nlinarith
    have hsq_ge : (49 : ℝ) / 100 ≤ (z1c n3) ^ 2 := by nlinarith
    have hT2c_ge : 65 / 100 ≤ T2c := by
      rw [hT2c, le_div_iff₀ hden2c, hg, hgL]
      nlinarith
    change 3 / 5 < if tau < T2c then T2c - tau else if T2c < -tau then T2c + tau else 0
    rw [if_pos (by linarith)]
    linarith
  have hz1f3_ub : z1f n3 ≤ 99 / 131 := by
    have : z1f n3 = 99 / 131 - tau := by rw [← hz1_3_eq, hz1_c3_val]
    linarith
  have hz1f3_nn : 0 ≤ z1f n3 := by
    have : z1f n3 = 99 / 131 - tau := by rw [← hz1_3_eq, hz1_c3_val]
    linarith
  have hz1f1_ge : 80 / 100 ≤ z1f n1 := by rw [hz1_f1_val]; linarith
  have hz2_f3_lt : ol1Iter g gL tau Gf (fun _ _ => 0) z_init 2 n3 < 1 / 2 := by
    change shrinkTau tau (ol1Target g gL Gf (fun _ => 0) z1f n3) < 1 / 2
    set T2f := ol1Target g gL Gf (fun _ => 0) z1f n3
    have hT2f : T2f = (g * (8 * (z1f n3) ^ 2)) / (gL + g * (8 * (z1f n3) ^ 2 + 8 * (z1f n1))) := by
      dsimp only [T2f]
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      rw [hGf_in3]
      have hsq_nn : 0 ≤ z1f n3 * (z1f n3 * 1) := by nlinarith
      have h1_nn : 0 ≤ z1f n1 * 1 := by linarith
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        OneLawTerm.evalProd, List.prod_cons, List.prod_nil,
        add_zero, zero_add, abs_zero, TermSign.toReal,
        abs_of_nonneg hsq_nn, abs_of_nonneg h1_nn]
      ring
    have hden2f : 0 < gL + g * (8 * (z1f n3) ^ 2 + 8 * (z1f n1)) := by rw [hg, hgL]; nlinarith
    have hsq_ub : (z1f n3) ^ 2 ≤ (99 / 131) ^ 2 := pow_le_pow_left₀ hz1f3_nn hz1f3_ub 2
    have hT2f_lt : T2f < 1 / 2 := by
      rw [hT2f, div_lt_iff₀ hden2f, hg, hgL]
      nlinarith
    have hT2f_nn : 0 ≤ T2f := by
      rw [hT2f, hg, hgL]
      exact div_nonneg (by nlinarith) (by rw [← hg, ← hgL]; exact hden2f.le)
    change (if tau < T2f then T2f - tau else if T2f < -tau then T2f + tau else 0) < 1 / 2
    split_ifs <;> linarith
  -- 3. `cegarRefineStep` splits `z1c` vs `z1f` under `[ol1Step g gL tau Gc 0]` in 1 step!
  have hGc_z1f : ol1Step g gL tau Gc (fun _ => 0) z1f n3 =
      ol1Step g gL tau Gf (fun _ => 0) z1f n3 := by
    have hT_eq : ol1Target g gL Gc (fun _ => 0) z1f n3 =
        ol1Target g gL Gf (fun _ => 0) z1f n3 := by
      unfold ol1Target OneLawHypergraph.signedSum OneLawHypergraph.denomSum
      rw [hGc_in3, hGf_in3]
      have hf2 : z1f n2 = 22 / 27 - tau := hz1_f2_val
      have hf1 : z1f n1 = 22 / 27 - tau := hz1_f1_val
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        OneLawTerm.evalProd, List.prod_cons, List.prod_nil, hf2, hf1]
    exact congrArg (shrinkTau tau) hT_eq
  have hsplit : q_latch (ol1Step g gL tau Gc (fun _ => 0) z1c) ≠
      q_latch (ol1Step g gL tau Gc (fun _ => 0) z1f) := by
    dsimp only [q_latch]
    rw [hGc_z1f]
    have hc : ol1Step g gL tau Gc (fun _ => 0) z1c n3 =
        ol1Iter g gL tau Gc (fun _ _ => 0) z_init 2 n3 := rfl
    have hf : ol1Step g gL tau Gf (fun _ => 0) z1f n3 =
        ol1Iter g gL tau Gf (fun _ _ => 0) z_init 2 n3 := rfl
    rw [hc, hf]
    linarith [hz2_c3_gt, hz2_f3_lt]
  refine ⟨hdeg, hz1_3_eq, hz2_c3_gt, hz2_f3_lt, ?_⟩
  exact cegar_refine_strictly_splits_leakage
    [ol1Step g gL tau Gc (fun _ => 0)] q_latch z1c z1f
    (ol1Step g gL tau Gc (fun _ => 0)) (by simp) hsplit

end Arche.Phase.CTS01_05_PhaseAndQuorum
