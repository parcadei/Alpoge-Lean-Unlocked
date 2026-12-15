import P.IsIntegralOfPrimeLocalTests_M62199
import P.IsIntegralOfPrimeLocalTests_M04370

namespace ProjectiveVarieties_1.centralizes_rational_vector
open Filter Topology Complex MeasureTheory
open scoped ContDiff

theorem finset_measure_differential : DifferentialHypotheses → top_form_eigenvalue_and_norm_identity := by
  intro C n V _ _ _ G Z K Ω h_mem_2487
  have ev : ∀ c : AnalyticLocalSection n Z.M, differentiable_chart_transitions c → ∀ y ∈ c.target, G.rep (fun x => Ω x • G.top) c =ᶠ[𝓝 y] fun z => local_section_value_1 Ω c z • G.top :=
    fun c h y m => (c.open_target.eventually_mem m).mono fun z q => ((C.number_field_extension_property n V G Z).2.2.1 c h z q).2.2.2.2.2.2.2.2 Ω
  have cont_diff_at_smul_fderiv_apply : locally_smooth_in_sections (G.rep fun x => Ω x • G.top) := (C.D2 n V G Z).2.1 _ fun x => by
    obtain ⟨c, h, m, a⟩ := h_mem_2487 x
    obtain ⟨O, hO, h_loc_24446, h_iff_61⟩ := eventually_nhds_iff.1 a
    exact ⟨c, ((C.D1 n Z).1 c h).1, m, DifferentiableMaps_2.smooth_transition_chain_rule ((C.exists_preimage_of_mem_degree_zero _ _ _ O h_loc_24446 fun z q => (hO z q).differentiableWithinAt).contDiffAt (h_loc_24446.mem_nhds h_iff_61))
      (ev c h _ (c.map_source m))⟩
  have op := C.ContinuousDifferentiation n V G Z K
  have e1 : K.ι (K.top Ω) = fun x => Ω x • G.top := op.2.2.1 _ cont_diff_at_smul_fderiv_apply
  have loc : ∀ x : Z.M, G.transform_function_at (G.rep (fun x => Ω x • G.top) (chartAt (E n) x)) (chartAt (E n) x x) = 0 ∧
      G.extend_finsupp_equiv (G.rep (fun x => Ω x • G.top) (chartAt (E n) x)) (chartAt (E n) x x) = 0 := fun x => by
    have h := ((C.ContinuousDifferential_1 n Z _ _ x (Z.integral_of_derivation_valuation_bounds x) (Z.integral_of_derivation_valuation_bounds x) (mem_chart_source _ x) (mem_chart_source _ x)).2.2.1 Ω h_mem_2487).self_of_nhds
    have e := ev _ (Z.integral_of_derivation_valuation_bounds x) _ (mem_chart_target _ x)
    refine ⟨Finset.sum_eq_zero fun j _ => ?_, Finset.sum_eq_zero fun j _ => ?_⟩
    · rw [dependent_pair_germ_bound, DifferentiableMaps_2.fderiv_block_component h e, DifferentiableMaps_2.fderiv_block_component h e, smul_smul, ← sub_smul, smul_smul, map_smul, ((C.assemble_complex_blocks n V G).2.2.2.2.2.2.2.2.2.2.1 j).1, smul_zero]
    · rw [exists_simple_lie_algebra_realization, DifferentiableMaps_2.siegel_lattice_integrality h e, smul_zero, map_zero]
  have aeval_sum_eq_zero_iff := fun x => (C.level_subgroup n V G _ (Z.pos x)).2.2.2.2.2.2.1
  refine ⟨e1, K.inj ?_, K.inj ?_, K.inj (funext fun x => ?_), DifferentiableMaps_2.isi_100 ((K.inner _ _).trans (integral_congr_ae (.of_forall fun x => ?_)))⟩
  · rw [K.d_eq, e1, map_zero]
    exact funext fun x => (congrArg₂ (· + ·) (loc x).1 (loc x).2).trans (add_zero _)
  · rw [map_zero]
    refine funext fun x => ((C.D2 n V G Z).1 _ x).1.symm.trans ((op.2.2.2.2.2.2.2.2 _ _ (Z.integral_of_derivation_valuation_bounds x) _ (mem_chart_target _ x)).1.trans ?_)
    rw [e1]
    exact (loc x).2
  · refine (op.2.2.2.2.2.1 _ x).trans ?_
    rw [map_smul K.ι, e1]
    exact (map_smul _ _ _).trans ((congrArg (Ω x • ·) (aeval_sum_eq_zero_iff x)).trans (smul_comm _ _ _))
  · obtain ⟨ρ, hρ⟩ := DifferentiableMaps_2.lie_representation_of_adjoint_generation V
    have s := ((C.A1 _ n (G.T (Z.g x))).2.2.2 V ρ 0 G.top (Nat.zero_le _) (by rw [hρ, aeval_sum_eq_zero_iff x]; simp [prime_ideal_extension_step])).2
    rw [hρ, pow_zero, one_smul] at s
    have s' : G.σ (Z.g x) (Ω x • G.top) = Ω x • G.top := (map_smul _ _ _).trans (congrArg (Ω x • ·) s)
    rw [e1]
    exact (congrArg₂ (fun a b => G.q (Ω x • G.top) a / b) s' ((C.period_function_space n).2.1 _ (Z.pos x)).2.1).trans (DifferentiableMaps_2.sq_le_sum_norm_pow_sq G.q G.q_top_top _ _)

end ProjectiveVarieties_1.centralizes_rational_vector
