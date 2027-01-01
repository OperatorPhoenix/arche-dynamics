"""Comprehensive unittest regressions for all CTS_01..14 witnesses, obstructions & counterexamples."""
from __future__ import annotations

from fractions import Fraction
import unittest

import arche_dynamics as arche

# Explicit epistemic category registry for all 9 §2.4 CTS regression coverage groups
EPISTEMIC_CATEGORIES = frozenset(
    {
        "exact_mathematical_guarantee",
        "numerical_demonstration",
        "counterexample",
        "open_boundary",
    }
)

CTS_REGRESSION_COVERAGE_GROUPS: dict[str, dict[str, object]] = {
    "group_1_cts01_06_positive_tau_and_rate_extinction": {
        "theorems": ["CTS_01a", "CTS_01b", "CTS_06"],
        "epistemic_category": "exact_mathematical_guarantee",
        "counterexample_paired": True,
        "test_method": "test_cts01_and_06_positive_tau_shift_and_rate_extinction_dichotomy",
    },
    "group_2_cts02_excitable_ring_bistability": {
        "theorems": ["CTS_02"],
        "epistemic_category": "exact_mathematical_guarantee",
        "counterexample_paired": False,
        "test_method": "test_cts02_positive_tau_excitable_ring_bistability",
    },
    "group_3_cts03_one_hop_quorum_margin_wall": {
        "theorems": ["CTS_03a", "CTS_03b"],
        "epistemic_category": "counterexample",
        "counterexample_paired": True,
        "test_method": "test_cts03_one_hop_quorum_margin_ceiling_counterexample",
    },
    "group_4_cts04_07_tdma_symmetry_and_bft_forgery_wall": {
        "theorems": ["CTS_04a", "CTS_04b", "CTS_07"],
        "epistemic_category": "counterexample",
        "counterexample_paired": True,
        "test_method": "test_cts04_tdma_clone_symmetry_obstruction_vs_broken_symmetry",
    },
    "group_5_cts05_08_equitable_span_collision_and_off_diagonal": {
        "theorems": ["CTS_05a", "CTS_05b", "CTS_08a", "CTS_08b"],
        "epistemic_category": "counterexample",
        "counterexample_paired": True,
        "test_method": "test_cts05a_and_05b_equitable_span_and_summary_collision_vs_cegar",
    },
    "group_6_cts09_physical_arity2_minsky_compiler": {
        "theorems": ["CTS_09"],
        "epistemic_category": "exact_mathematical_guarantee",
        "counterexample_paired": False,
        "test_method": "test_cts09_end_to_end_physical_arity2_minsky_compiler",
    },
    "group_7_cts10_cubic_impossibility_vs_two_copy_nodup": {
        "theorems": ["CTS_10a", "CTS_10b"],
        "epistemic_category": "counterexample",
        "counterexample_paired": True,
        "test_method": "test_cts10a_cubic_impossibility_vs_cts10b_two_copy_nodup_bft",
    },
    "group_8_cts11_12_leader_nonquotient_and_2L_minus_1_quorum": {
        "theorems": ["CTS_11a", "CTS_11b", "CTS_11c", "CTS_12"],
        "epistemic_category": "counterexample",
        "counterexample_paired": True,
        "test_method": "test_cts11a_leader_counterexample_vs_cts11bc_tensor_quotient",
    },
    "group_9_cts13_14_arity_compensation_and_async_bft_skew": {
        "theorems": ["CTS_13a", "CTS_13b", "CTS_14a", "CTS_14b"],
        "epistemic_category": "open_boundary",
        "counterexample_paired": True,
        "test_method": "test_cts14a_async_temporal_skew_forgery_vs_cts14b_sync_and_composed_bft",
    },
}


class TestCTSWitnessesAndCounterexamples(unittest.TestCase):
    """Behavioral verification of every CTS_01..14 theorem, sharpness wall, and counterexample."""

    def test_epistemic_category_metadata_complete(self) -> None:
        self.assertEqual(len(CTS_REGRESSION_COVERAGE_GROUPS), 9)
        for gid, meta in CTS_REGRESSION_COVERAGE_GROUPS.items():
            self.assertIn(meta["epistemic_category"], EPISTEMIC_CATEGORIES, f"Bad category on {gid}")
            self.assertTrue(hasattr(self, str(meta["test_method"])), f"Missing test method for {gid}")

    def test_cts01_and_06_positive_tau_shift_and_rate_extinction_dichotomy(self) -> None:
        # Exact rational square: tau = 5/32 -> Delta(tau) = 1 + 8*(5/32) = 9/4 = (3/2)^2
        tau_q = Fraction(5, 32)
        m_s = Fraction(8, 1)
        b_exact = arche.saddle_node_phase_boundary_exact(
            m_s,
            tau_q,
            probe_z_grid=[Fraction(1, 8), Fraction(1, 4), Fraction(15, 32), Fraction(5, 8)],
        )
        self.assertEqual(b_exact["discriminant"], Fraction(9, 4))
        self.assertEqual(b_exact["z_star"], Fraction(15, 32))
        self.assertEqual(b_exact["quadratic_residual"], Fraction(0, 1))
        self.assertEqual(b_exact["max_factorization_residual"], Fraction(0, 1))
        self.assertLess(b_exact["c_star"], b_exact["c_star_tau0"])
        self.assertEqual(arche.critical_load_c_star(m_s, tau_q), b_exact["c_star"])

        # Supercritical survival at c <= c*(m_s, tau) for both r=1 and fractional r=1/2
        c_surv = b_exact["c_star"]
        for r_val in (Fraction(1, 1), Fraction(1, 2)):
            traj = arche.rollout_multirate_latch_exact(m_s, c_surv, tau_q, r_val, b_exact["z_star"], 8)
            self.assertTrue(all(z >= b_exact["z_star"] for z in traj))

        # Subcritical dichotomy above c*(m_s, tau):
        # CTS_01b: r = 1 hits exact 0 in finite steps
        c_sub = b_exact["c_star"] + Fraction(1, 2)
        ext_r1 = arche.audit_subcritical_rate_extinction_exact(
            m_s, c_sub, tau_q, Fraction(1, 1), Fraction(3, 4), 10, require_exact_zero=True
        )
        self.assertTrue(ext_r1["hit_exact_zero"])

        # CTS_06: 0 < r < 1 NEVER hits exact 0 in finite steps ((1-r)^t z_0 > 0) and enters geometric tail
        ext_frac = arche.audit_subcritical_rate_extinction_exact(
            m_s, c_sub, tau_q, Fraction(1, 2), Fraction(3, 4), 10, require_exact_zero=False
        )
        self.assertFalse(ext_frac["hit_exact_zero"])
        self.assertIsNotNone(ext_frac["first_deadzone_tick"])
        self.assertEqual(ext_frac["max_tail_residual"], Fraction(0, 1))
        self.assertGreater(ext_frac["final_z"], Fraction(0, 1))

    def test_cts02_positive_tau_excitable_ring_bistability(self) -> None:
        m_phases = 3
        incoming, _csr = arche.build_excitable_ring(m_phases=m_phases, m_exc=8)
        r_vec = [Fraction(1, 1)] * m_phases
        tau_q = Fraction(1, 32)
        # Sub-threshold micro-noise decays monotonically to 0
        small_traj = arche.rollout_leaky_exact(
            incoming, [Fraction(1, 1000), Fraction(0, 1), Fraction(0, 1)], r_vec, 4, tau=tau_q
        )
        self.assertEqual(small_traj[-1], [Fraction(0, 1)] * m_phases)
        # Super-threshold pulse sustains all-time travelling wave
        wave_traj = arche.rollout_leaky_exact(
            incoming, [Fraction(3, 4), Fraction(0, 1), Fraction(0, 1)], r_vec, 6, tau=tau_q
        )
        for step_vec in wave_traj:
            self.assertGreater(max(step_vec), Fraction(1, 2))

    def test_cts03_one_hop_quorum_margin_ceiling_counterexample(self) -> None:
        # Unary (d = 1) positive-cone 4-way quorum (K = 4): universal ceiling <= (1 / 3) * tau
        tau_q = Fraction(1, 16)
        ceiling = arche.one_hop_quorum_margin_ceiling(d_arity=1, k_quorum=4, tau=tau_q)
        self.assertEqual(ceiling, Fraction(1, 48))

        # 5-node unary 4-input coincidence attempt (coords 0..3 -> out coord 4)
        incoming = [
            [],
            [],
            [],
            [],
            [arche.HyperedgeTerm(+1, 8, (j,)) for j in range(4)],
        ]
        # Exact drop boundary tau = 33/49: every 3-of-4 subset is exact 0, all-4 is strictly > 0 yet <= (d/(K-d))*tau!
        res_hi_tau = arche.audit_one_hop_quorum_margin_exact(
            incoming,
            quorum_indices=[0, 1, 2, 3],
            out_idx=4,
            d_arity=1,
            z_all=[Fraction(1, 8), Fraction(1, 8), Fraction(1, 8), Fraction(1, 8), Fraction(0, 1)],
            tau=Fraction(33, 49),
        )
        self.assertTrue(res_hi_tau["all_drops_zero"])
        self.assertGreater(res_hi_tau["full_output"], Fraction(0, 1))
        self.assertLessEqual(res_hi_tau["full_output"], res_hi_tau["ceiling"])

    def test_cts04_tdma_clone_symmetry_obstruction_vs_broken_symmetry(self) -> None:
        ring, _csr = arche.build_tdma_contention_ring(m_phases=3, m_exc=8, m_sh=8)
        r_vec = [Fraction(1, 1)] * 3
        # Exact clone symmetry obstruction: uniform start stays permanently identical
        sym_traj = arche.rollout_leaky_exact(ring, [Fraction(1, 2)] * 3, r_vec, 4)
        for st in sym_traj:
            self.assertEqual(st[0], st[1])
            self.assertEqual(st[1], st[2])
        # Broken-symmetry contention: strongest phase clears rival shunts and crystallizes
        asym_traj = arche.rollout_leaky_exact(
            ring, [Fraction(7, 8), Fraction(1, 32), Fraction(1, 32)], r_vec, 5, tau=Fraction(1, 8)
        )
        for t in range(1, 5):
            nz = [i for i, v in enumerate(asym_traj[t]) if v > 0]
            self.assertEqual(len(nz), 1)
            self.assertEqual(nz[0], t % 3)

    def test_cts05a_and_05b_equitable_span_and_summary_collision_vs_cegar(self) -> None:
        # CTS_05a: Unequal-size (N_A=2 != N_B=3) equitable span over 1-node macro latch
        macro = [[arche.HyperedgeTerm(+1, 8, (0, 0))]]
        inc_a = [
            [arche.HyperedgeTerm(+1, 4, (0, 0)), arche.HyperedgeTerm(+1, 4, (1, 1))],
            [arche.HyperedgeTerm(+1, 4, (0, 0)), arche.HyperedgeTerm(+1, 4, (1, 1))],
        ]
        inc_b = [
            [arche.HyperedgeTerm(+1, 4, (0, 1)), arche.HyperedgeTerm(+1, 4, (2, 2))],
            [arche.HyperedgeTerm(+1, 4, (1, 2)), arche.HyperedgeTerm(+1, 4, (0, 0))],
            [arche.HyperedgeTerm(+1, 4, (2, 0)), arche.HyperedgeTerm(+1, 4, (1, 1))],
        ]
        span = arche.verify_multirate_equitable_span_exact(
            inc_a, [0, 0], inc_b, [0, 0, 0], macro, [Fraction(1, 2)], [Fraction(3, 4)], ticks=4
        )
        self.assertEqual(span["max_drift_a"], Fraction(0, 1))
        self.assertEqual(span["max_drift_b"], Fraction(0, 1))
        self.assertEqual(span["max_cross_drift"], Fraction(0, 1))

        # CTS_05b: Summary histogram collision vs t=2 divergence & 1-step CEGAR split
        inc_chain, inc_fork, _c1, _c2 = arche.build_summary_collision_chain_and_fork(n_coords=4, m_w=8)
        self.assertEqual(
            arche.summary_histogram_fingerprint(inc_chain),
            arche.summary_histogram_fingerprint(inc_fork),
        )

        r_vec = [Fraction(1, 1)] * 4
        z0 = [Fraction(3, 4), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)]
        t_chain = arche.rollout_leaky_exact(inc_chain, z0, r_vec, 2)
        t_fork = arche.rollout_leaky_exact(inc_fork, z0, r_vec, 2)
        self.assertEqual(t_chain[1][0], t_fork[1][0])
        self.assertNotEqual(t_chain[2], t_fork[2])

        # 1-step CEGAR refinement splits the colliding states
        ops = [lambda s: "chain_next" if s == "chain" else "fork_next"]
        q_obs = lambda s: "same" if s in ("chain", "fork") else s
        self.assertEqual(q_obs("chain"), q_obs("fork"))
        self.assertNotEqual(
            arche.cegar_refine_step(ops, q_obs, "chain"),
            arche.cegar_refine_step(ops, q_obs, "fork"),
        )

    def test_cts07_single_graph_bft_quorum_and_forgery_wall(self) -> None:
        # N = 4, f = 1 -> quorum 2f + 1 = 3
        incoming, _csr = arche.build_single_graph_bft_quorum(n_nodes=4, f_byz=1, m_q=8)
        # Split-minority forgery wall: 1 honest + 1 traitor active (<= f + <= f = 2 < 3) => 0
        z_split = [Fraction(7, 8), Fraction(7, 8), Fraction(0, 1), Fraction(0, 1)]
        step_split = arche.recon_step_exact(incoming, z_split)
        self.assertEqual(step_split["z_recon"], [Fraction(0, 1)] * 4)

        # Honest quorum (>= 3 active): strictly positive pull-up
        z_honest = [Fraction(7, 8), Fraction(7, 8), Fraction(7, 8), Fraction(0, 1)]
        step_hon = arche.recon_step_exact(incoming, z_honest)
        self.assertTrue(all(v > 0 for v in step_hon["z_recon"]))

    def test_cts08a_and_08b_shared_wiring_contraction_vs_decoupled_split(self) -> None:
        # CTS_08b: Decoupled equitable fibers keep off-diagonal (z_hi, 0) permanently split
        inc_twin, _inc_mac = arche.build_decoupled_twin_and_macro_latch(m_s=8)
        traj = arche.rollout_leaky_exact(
            inc_twin, [Fraction(3, 4), Fraction(0, 1)], [Fraction(1, 1), Fraction(1, 1)], 5
        )
        self.assertGreater(traj[-1][0], Fraction(1, 2))
        self.assertEqual(traj[-1][1], Fraction(0, 1))
        self.assertGreater(traj[-1][0] - traj[-1][1], Fraction(1, 2))

        # CTS_08a: Shared incoming wiring contracts off-diagonal difference by (1 - r)^t
        macro = [[arche.HyperedgeTerm(+1, 8, (0, 0))]]
        shared = [
            [arche.HyperedgeTerm(+1, 8, (0, 1))],
            [arche.HyperedgeTerm(+1, 8, (0, 1))],
        ]
        sync = arche.verify_shared_wiring_off_diagonal_sync_exact(
            shared, [0, 0], macro, [Fraction(1, 2)], [Fraction(3, 4), Fraction(1, 4)], ticks=5
        )
        self.assertEqual(sync["max_transverse_residual"], Fraction(0, 1))

    def test_cts09_end_to_end_physical_arity2_minsky_compiler(self) -> None:
        # Program: inc reg 0 -> inc reg 0 -> dec_jz reg 0 (loop to 2 else halt 3) -> halt
        prog = [
            arche.MinskyInstr("inc", 0, 1, 1),
            arche.MinskyInstr("inc", 0, 2, 2),
            arche.MinskyInstr("dec_jz", 0, 2, 3),
            arche.MinskyInstr("halt", 0, 3, 3),
        ]
        cap_d = 3
        incoming, _csr = arche.compile_minsky_hypergraph(cap_d, prog, m_w=4)
        for row in incoming:
            for t in row:
                self.assertEqual(t.sign, +1)
                self.assertEqual(len(t.factors), 2)
                self.assertLessEqual(t.mult, 8)
        # Exact rational fixed point z_fp = 1/2 at g=1, g_l=1, m_w=4, tau=0 (4*(1/2)^2 / (1 + 4*(1/2)^2) = 1/2)
        z_fp = Fraction(1, 2)
        cfg = (0, 0, 0)
        z = arche.encode_minsky_exact(len(prog), cap_d, z_fp, cfg)
        for _ in range(6):
            self.assertEqual(arche.decode_minsky_state(len(prog), cap_d, z), cfg)
            z = arche.recon_step_exact(
                incoming, z, g=Fraction(1, 1), g_l=Fraction(1, 1), tau=Fraction(0, 1)
            )["z_recon"]
            cfg = arche.minsky_step_reference(prog, cfg)
        self.assertEqual(arche.decode_minsky_state(len(prog), cap_d, z), cfg)
        self.assertEqual(cfg, (3, 0, 0))

    def test_cts10a_cubic_impossibility_vs_cts10b_two_copy_nodup_bft(self) -> None:
        # CTS_10a: Single cubic tuple at m = 8 (< 108/11) decays strictly toward 0
        single_cubic = [[arche.HyperedgeTerm(+1, 8, (0, 0, 0))]]
        z = [Fraction(9, 10)]
        for _ in range(4):
            z_next = arche.recon_step_exact(single_cubic, z, tau=Fraction(0, 1))["z_recon"]
            self.assertLess(z_next[0], z[0])
            z = z_next
        # Algebraic identity witness: 4/27 - z^2(1-z) = (z + 1/3)(z - 2/3)^2 >= 0
        for zq in (Fraction(0, 1), Fraction(1, 3), Fraction(2, 3), Fraction(9, 10)):
            lhs = Fraction(4, 27) - zq * zq * (Fraction(1, 1) - zq)
            rhs = (zq + Fraction(1, 3)) * (zq - Fraction(2, 3)) ** 2
            self.assertEqual(lhs, rhs)
            self.assertGreaterEqual(lhs, Fraction(0, 1))

        # CTS_10b: 2-copy distinct-tuple BFT (Nodup, m_unit = 2 <= 8) persists under Byzantine overrides
        incoming2, csr2 = arche.build_two_copy_distinct_tuple_bft_quorum(n_logical=4, f_byz=1, m_unit=2)
        self.assertIsNotNone(csr2)
        nodup_cert = arche.verify_ol2_nodup(csr2, max_mult=8, max_arity=3, positive_cone=True)
        self.assertTrue(nodup_cert["nodup_verified"])

        # Honest logical nodes {0,1,2} initialized high, Byzantine logical node 3 adversarial = 0
        # Copy layout: copy 0 is 0..3, copy 1 is 4..7 -> honest coords are {0,1,2,4,5,6}, byz are {3,7}
        honest_set = {0, 1, 2}
        z0 = [Fraction(7, 8) if (i % 4) in honest_set else Fraction(0, 1) for i in range(8)]
        sched = [[True] * 8 for _ in range(3)]
        rates = [[Fraction(1, 1)] * 8 for _ in range(3)]
        byz_ov = [[Fraction(0, 1)] * 8 for _ in range(3)]
        traj = arche.simulate_true_byzantine_async_override_exact(
            honest_logical=honest_set,
            n_logical=4,
            incoming=incoming2,
            z0=z0,
            schedule_active=sched,
            schedule_rates=rates,
            byz_state_overrides=byz_ov,
            tau=Fraction(1, 32),
        )
        final_honest = [traj[-1][i] for i in (0, 1, 2, 4, 5, 6)]
        self.assertTrue(all(v > Fraction(3, 4) for v in final_honest))

    def test_cts11a_leader_counterexample_vs_cts11bc_tensor_quotient(self) -> None:
        # CTS_11a: Shared incoming wiring sampling leader coord 0 breaks fiber-mean quotient at all rates
        leader_inc, _csr = arche.build_leader_shared_fiber_latch(n_fiber=2, m_s=8)
        r_vec = [Fraction(1, 2), Fraction(1, 2)]
        z_a = [Fraction(3, 4), Fraction(0, 1)]
        z_b = [Fraction(0, 1), Fraction(3, 4)]
        self.assertEqual((z_a[0] + z_a[1]) / 2, (z_b[0] + z_b[1]) / 2)
        t_a = arche.rollout_leaky_exact(leader_inc, z_a, r_vec, 3)
        t_b = arche.rollout_leaky_exact(leader_inc, z_b, r_vec, 3)
        mean_a = (t_a[1][0] + t_a[1][1]) / 2
        mean_b = (t_b[1][0] + t_b[1][1]) / 2
        self.assertNotEqual(mean_a, mean_b)
        self.assertGreater(mean_a - mean_b, Fraction(0, 1))

        # CTS_11b/c: Complete tensor fiber lift IS an exact all-state behavioral quotient (0 residual)
        macro = [[arche.HyperedgeTerm(+1, 2, (0,))]]
        res = arche.verify_complete_tensor_behavioral_quotient_exact(
            m_fiber=2,
            incoming_0=macro,
            r0=[Fraction(1, 2)],
            z_a0_unsynced=[Fraction(3, 4), Fraction(0, 1)],
            ticks=4,
        )
        self.assertEqual(res["max_quotient_residual"], Fraction(0, 1))

    def test_cts12_unrestored_cubic_decay_vs_gain_restored_2L_minus_1_quorum_tree(self) -> None:
        unrest = arche.build_gain_restored_ternary_quorum_tree(merge_depth=2, restore_gain=False, m_e=8)
        rest = arche.build_gain_restored_ternary_quorum_tree(merge_depth=2, restore_gain=True, m_e=8)
        self.assertEqual(rest["n_leaves"], 9)
        self.assertEqual(rest["latency"], 3)
        self.assertEqual(arche.quorum_tree_latency(9), 3)  # T = 2L - 1 = 2*2 - 1 = 3

        # Gain-restored tree: stays 0 before arrival tick T = 3, exceeds 3/5 at arrival tick T = 3
        leaf_traj = [[Fraction(3, 4)] * 9 for _ in range(5)]
        sim_all = arche.simulate_leaf_driven_quorum_tree_exact(
            merge_depth=2, leaf_traj=leaf_traj, schedule_active=None
        )
        self.assertEqual(sim_all["root_trajectory"][0], Fraction(0, 1))
        self.assertEqual(sim_all["root_trajectory"][1], Fraction(0, 1))
        self.assertEqual(sim_all["root_trajectory"][2], Fraction(0, 1))
        self.assertGreater(sim_all["root_trajectory"][3], Fraction(3, 5))

        # Any single leaf drop forces root output == 0 at all ticks
        drop_traj = [[Fraction(0, 1)] + [Fraction(3, 4)] * 8 for _ in range(5)]
        sim_drop = arche.simulate_leaf_driven_quorum_tree_exact(
            merge_depth=2, leaf_traj=drop_traj, schedule_active=None
        )
        self.assertTrue(all(v == Fraction(0, 1) for v in sim_drop["root_trajectory"]))

        # Un-restored cubic tree output is strictly weaker than gain-restored
        z_un = [Fraction(3, 4) if i < 9 else Fraction(0, 1) for i in range(unrest["n_coords"])]
        for _ in range(3):
            z_un = arche.recon_step_exact(unrest["incoming"], z_un, tau=Fraction(0, 1))["z_recon"]
            for lf in range(9):
                z_un[lf] = Fraction(3, 4)
        self.assertLess(z_un[unrest["root_idx"]], sim_all["root_trajectory"][3])

    def test_cts13a_escape_and_budget_overflow_vs_cts13b_compensated_lift(self) -> None:
        # CTS_13a: Noncanonical g = M^2, g_L = 1 pole-canceling escape graph commutes on unsynced states
        m_fiber = 2
        inc_esc, _csr_esc = arche.build_noncanonical_fixed_gain_escape_graph(m_fiber=m_fiber)
        g_esc = Fraction(m_fiber * m_fiber, 1)
        gl_esc = Fraction(1, 1)
        z_unsync = [Fraction(1, 5), Fraction(3, 5), Fraction(0, 1), Fraction(0, 1)]
        step_esc = arche.recon_step_exact(
            inc_esc, z_unsync, g=g_esc, g_l=gl_esc, tau=Fraction(0, 1)
        )["z_recon"]
        macro_y = (Fraction(1, 5) + Fraction(3, 5)) / 2
        macro_next = (g_esc * macro_y) / (gl_esc + g_esc * macro_y)
        avg_out = (step_esc[2] + step_esc[3]) / 2
        self.assertEqual(avg_out, macro_next)

        # CTS_13b budget overflow refusal when M^(d_max - k_e) * m_e > 8 (M=4, d_max=3, k=1, m=1 => 16 > 8)
        macro_unary = [[arche.HyperedgeTerm(+1, 1, (0,))]]
        with self.assertRaises(arche.ArcheRefusal):
            arche.build_arity_compensated_tensor_fiber_lift(
                m_fiber=4, incoming_0=macro_unary, d_max=3, enforce_native_budget=True
            )

        # CTS_13b legal native lift (M=2, d_max=3, k=1, m=2 => 2^2 * 2 = 8 <= 8) preserves unaltered G0
        macro_legal = [[arche.HyperedgeTerm(+1, 2, (0,))]]
        res = arche.verify_arity_compensated_unscaled_macro_quotient_exact(
            m_fiber=2,
            incoming_0=macro_legal,
            r0=[Fraction(1, 2)],
            z_a0_unsynced=[Fraction(1, 5), Fraction(4, 5)],
            d_max=3,
            ticks=4,
        )
        self.assertEqual(res["max_unscaled_residual"], Fraction(0, 1))

    def test_cts14a_async_temporal_skew_forgery_vs_cts14b_sync_and_composed_bft(self) -> None:
        # CTS_14a: Rotating leaf trajectory on 9-leaf grTree(merge_depth=2):
        # At every tick only 1 of the 3 child triples fires (at least 6 leaves are 0 at every tick).
        rest = arche.build_gain_restored_ternary_quorum_tree(merge_depth=2, restore_gain=True, m_e=8)
        n_coords = rest["n_coords"]
        root_idx = rest["root_idx"]
        rot_traj = []
        for t in range(6):
            active_grp = t % 3
            snap = [
                Fraction(7, 8) if (idx // 3) == active_grp else Fraction(0, 1)
                for idx in range(9)
            ]
            rot_traj.append(snap)

        # Synchronous execution: simultaneous-snapshot safety holds (root == 0 at all ticks)
        sync_sim = arche.simulate_leaf_driven_quorum_tree_exact(
            merge_depth=2, leaf_traj=rot_traj, schedule_active=None
        )
        self.assertTrue(all(v == Fraction(0, 1) for v in sync_sim["root_trajectory"]))

        # Asynchronous relay-hold schedule stitches partial activity across ticks 0, 1, 2 into forged root > 3/5!
        # Layout of build_gain_restored_ternary_quorum_tree(2):
        #   leaves: 0..8; stage-0 merges: 9, 10, 11; stage-0 gain-restores: 12, 13, 14; root: 15
        def _mask(active_indices: list[int]) -> list[bool]:
            s = set(active_indices)
            return [i in s for i in range(n_coords)]

        async_sched = [
            _mask([9]),        # t=0: group 0 leaves active -> latch merge 9
            _mask([12, 10]),   # t=1: restore 12 from 9; group 1 leaves active -> latch merge 10
            _mask([13, 11]),   # t=2: restore 13 from 10; group 2 leaves active -> latch merge 11
            _mask([14]),       # t=3: restore 14 from 11 (12, 13 held frozen!)
            _mask([root_idx]), # t=4: root sees all three held restores (12, 13, 14) simultaneously!
        ]
        async_sim = arche.simulate_leaf_driven_quorum_tree_exact(
            merge_depth=2, leaf_traj=rot_traj, schedule_active=async_sched
        )
        self.assertGreater(max(async_sim["root_trajectory"]), Fraction(3, 5))

        # CTS_14b: Composed arbitrary-f native arity<=3, mult<=8, Nodup BFT relay-commit machine (f=1, N=4)
        mach = arche.build_composed_native_bft_relay_commit_machine(n_logical=4, f_byz=1, m_e=8)
        nodup_m = arche.verify_ol2_nodup(mach["csr"], max_mult=8, max_arity=3, positive_cone=True)
        self.assertTrue(nodup_m["nodup_verified"])
        m_tot = mach["m_tot"]
        honest_set = {0, 1, 2}

        # Fixed-support split-minority forgery resistance: <= f honest + <= f traitor => commit == 0
        z_zero = [Fraction(0, 1)] * m_tot
        z_zero[mach["prop_coords"][0]] = Fraction(7, 8)
        ov_high = [[Fraction(7, 8)] * m_tot for _ in range(5)]
        traj_forgery = arche.simulate_owned_byzantine_async_exact(
            mach,
            honest_logical=honest_set,
            z0=z_zero,
            schedule_active=[[True] * m_tot for _ in range(5)],
            schedule_rates=[[Fraction(1, 1)] * m_tot for _ in range(5)],
            byz_state_overrides=ov_high,
        )
        for st in traj_forgery:
            for h_idx in honest_set:
                self.assertEqual(st[mach["commit_coords"][h_idx]], Fraction(0, 1))

        # Honest quorum (>= 2f+1 = 3 honest proposals) commits > 3/5 despite Byzantine traitor = 0
        z_hon = [Fraction(0, 1)] * m_tot
        for h_idx in honest_set:
            z_hon[mach["prop_coords"][h_idx]] = Fraction(7, 8)
        ov_zero = [[Fraction(0, 1)] * m_tot for _ in range(5)]
        traj_commit = arche.simulate_owned_byzantine_async_exact(
            mach,
            honest_logical=honest_set,
            z0=z_hon,
            schedule_active=[[True] * m_tot for _ in range(5)],
            schedule_rates=[[Fraction(1, 1)] * m_tot for _ in range(5)],
            byz_state_overrides=ov_zero,
        )
        final_commits = [traj_commit[-1][mach["commit_coords"][h]] for h in honest_set]
        self.assertTrue(all(v > Fraction(3, 5) for v in final_commits))


if __name__ == "__main__":
    unittest.main()
