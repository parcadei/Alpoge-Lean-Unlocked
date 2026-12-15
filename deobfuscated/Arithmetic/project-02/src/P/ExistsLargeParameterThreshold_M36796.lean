module

public import P.ConfigurationMeasureData_M64361
import P.ExistsUniformTraceBound_M09407

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
set_option warn.classDefReducibility false
set_option linter.unusedSectionVars false
universe u

namespace NormalizedMeasureModel
variable (m : NormalizedMeasureModel prime_measure_index)
theorem exists_integral_projective_family_1 : ∃ (J : prime_measure_space_type prime_measure_index) (Δ : ℕ → prime_measure_space_type prime_measure_index), m.normalized_measure_condition J ∧ IntegralProjectiveFamily configuration_space.EventualResidueModel J Δ :=
  ⟨_, _, fun _ _ => (FiniteMatrixIndex.theta_residue_convergence m).tendsto, FiniteMatrixIndex.configuration_measure_limit m (𝒰 := (hyperfilter ℕ).map Nat.cast)
    (tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop)⟩

private def exists_large_parameter_threshold (f : prime_measure_space_type prime_measure_index) (x x' : configuration_space prime_measure_index) (ϑ : ℝ) : ℝ :=
  (f (DerivationEmbeddingInvariance.exi_114 x x' ϑ) - ϑ) + (f (DerivationEmbeddingInvariance.exi_114 x' x ϑ) - ϑ)

private theorem dist_add_sq_of_disjoint {I I' : Finset prime_measure_index} {x y x' y' : configuration_space prime_measure_index} (complex_of_rooted_direction_system : x.ProjectiveKobayashiChain) (exists_residue_unit_generator : y.ProjectiveKobayashiChain)
    (h_loc_3463 : x'.ProjectiveKobayashiChain) (h_arg_6340 : y'.ProjectiveKobayashiChain) (hx : x.FiniteLeftContinuousFiltration I) (hy : y.FiniteLeftContinuousFiltration I) (hx' : x'.FiniteLeftContinuousFiltration I') (hy' : y'.FiniteLeftContinuousFiltration I')
    (hd : Disjoint I I') :
    dist (m.F (x.add x')) (m.F (y.add y')) ^ 2 = dist (m.F x) (m.F y) ^ 2 + dist (m.F x') (m.F y') ^ 2 := by
  have mean := fun {z : configuration_space prime_measure_index} (hz : z.ProjectiveKobayashiChain) => (m.rep.projection_coloring_eq configuration_chain_closed m.is_model_iff_integral_projective_family hz).1
  rw [m.add I I' x x' complex_of_rooted_direction_system h_loc_3463 hx hx' hd, m.add I I' y y' exists_residue_unit_generator h_arg_6340 hy hy' hd]
  exact Fin_101.Indep.dist_orthogonal_sum_sq (m.prod.alg_100 hd) (int_102.generated_sublattice_closed _) (int_102.generated_sublattice_closed _) m.mass
    (fun a => .gen ⟨x, a, complex_of_rooted_direction_system, hx, rfl⟩) (fun a => .gen ⟨x', a, h_loc_3463, hx', rfl⟩) (fun a => .gen ⟨y, a, exists_residue_unit_generator, hy, rfl⟩)
    (fun a => .gen ⟨y', a, h_arg_6340, hy', rfl⟩) ((mean complex_of_rooted_direction_system).trans (mean exists_residue_unit_generator).symm)

private theorem lifted_configuration_measure {I : Finset prime_measure_index} {x x' : configuration_space prime_measure_index} {h_loc_3802 ϱ : ℝ}
    (h : FiniteMatrixIndex.StableLiftFamily h_loc_3802 I fun b : Bool => if b then x' else x) (h_loc_1054 : h_loc_3802 ≤ ϱ) (ϑ : ℝ) :
    configuration_measure m.F (DerivationEmbeddingInvariance.exi_114 (x.lift ϱ I) (x'.lift ϱ I) ϑ) - ϑ ∈
      Set.Icc 0 (configuration_measure m.F (DerivationEmbeddingInvariance.exi_114 (x.lift h_loc_3802 I) (x'.lift h_loc_3802 I) ϑ) - ϑ) := by
  have low := m.is_model_iff_integral_projective_family.exists_bihomogeneous_coordinates.normalized_gap_basis_sum _ (fun _ => true)
    (FiniteMatrixIndex.normalized_gap_basis_of_mem (h.chain ϱ h_loc_1054 false) (h.chain ϱ h_loc_1054 true) ϑ) fun _ _ => rfl
  have h_loc_13151 := FiniteMatrixIndex.configuration_measure_antitone_on m (s := DerivationEmbeddingInvariance.exi_114 x x' ϑ) h (fun _ => ⟨true, fun _ => rfl⟩)
    Set.self_mem_Ici h_loc_1054 h_loc_1054
  simp only [FiniteMatrixIndex.lift_preserves_trace_bound] at h_loc_13151
  exact ⟨sub_nonneg.2 (by simpa [DerivationEmbeddingInvariance.exi_114] using low), sub_le_sub_right h_loc_13151 ϑ⟩

variable {m} {J : prime_measure_space_type prime_measure_index} {Δ : ℕ → prime_measure_space_type prime_measure_index} (blo_104 : m.normalized_measure_condition J) (h : IntegralProjectiveFamily configuration_space.EventualResidueModel J Δ)
  {M : Fin_101.{0} ℚ} {F : configuration_space prime_measure_index → M.F} (r : SubmoduleLimitModel configuration_space.EventualResidueModel J M F)

include blo_104 in
private theorem normalized_measure_condition.tendsto_theta_lift {I : Finset prime_measure_index} {x x' : configuration_space prime_measure_index} (hx : x.FiniteLeftContinuousFiltration I) (hx' : x'.FiniteLeftContinuousFiltration I)
    (ϑ : ℝ) : Tendsto (fun ϱ : ℝ => configuration_measure m.F (DerivationEmbeddingInvariance.exi_114 (x.lift ϱ I) (x'.lift ϱ I) ϑ)) atTop
      (𝓝 (J (DerivationEmbeddingInvariance.exi_114 x x' ϑ))) := by
  simpa only [FiniteMatrixIndex.lift_preserves_trace_bound] using blo_104 _ I (FiniteMatrixIndex.normalized_gap_basis_of_mem ⟨I, hx⟩ ⟨I, hx'⟩ ϑ) (FiniteMatrixIndex.kernel_evaluation_conditions hx hx' ϑ)

include blo_104 h r
theorem normalized_measure_condition.tendsto_dist_lift {I : Finset prime_measure_index} {x x' : configuration_space prime_measure_index} (hx : x.FiniteLeftContinuousFiltration I) (hx' : x'.FiniteLeftContinuousFiltration I) :
    Tendsto (fun ϱ : ℝ => dist (m.F (x.lift ϱ I)) (m.F (x'.lift ϱ I))) atTop (𝓝 (dist (F x) (F x'))) := by
  obtain ⟨h_loc_3802, start⟩ := FiniteMatrixIndex.exists_stable_lift_family (x := fun b : Bool => if b then x' else x) (by rintro (_ | _) <;> assumption)
  have start' : FiniteMatrixIndex.StableLiftFamily h_loc_3802 I fun b : Bool => if b then x else x' :=
    ⟨start.nonneg, by rintro (_ | _) <;> assumption, fun ϱ h_loc_1054 => by
      rintro (_ | _)
      exacts [start.chain ϱ h_loc_1054 true, start.chain ϱ h_loc_1054 false]⟩
  have formula := fun ϱ h_loc_1054 =>
    m.rep.dist_sq_eq_symm_integral configuration_chain_closed m.is_model_iff_integral_projective_family (start.chain ϱ h_loc_1054 false) (start.chain ϱ h_loc_1054 true)
  have lim : Tendsto (fun ϱ : ℝ => ∫ ϑ in Set.Ioi 0, exists_large_parameter_threshold (configuration_measure m.F) (x.lift ϱ I) (x'.lift ϱ I) ϑ) atTop
      (𝓝 (∫ ϑ in Set.Ioi 0, exists_large_parameter_threshold J x x' ϑ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (exists_large_parameter_threshold (configuration_measure m.F) (x.lift h_loc_3802 I) (x'.lift h_loc_3802 I))
      ((eventually_ge_atTop h_loc_3802).mono fun ϱ h_loc_1054 => (formula ϱ h_loc_1054).1.aestronglyMeasurable)
      ((eventually_ge_atTop h_loc_3802).mono fun ϱ h_loc_1054 => .of_forall fun ϑ => ?_) (formula h_loc_3802 le_rfl).1
      (.of_forall fun ϑ => ((blo_104.tendsto_theta_lift hx hx' ϑ).sub_const ϑ).add ((blo_104.tendsto_theta_lift hx' hx ϑ).sub_const ϑ))
    have left := m.lifted_configuration_measure start h_loc_1054 ϑ
    have right := m.lifted_configuration_measure start' h_loc_1054 ϑ
    exact (Real.norm_of_nonneg (add_nonneg left.1 right.1)).trans_le (add_le_add left.2 right.2)
  have limit : √(2 * ∫ ϑ in Set.Ioi 0, exists_large_parameter_threshold J x x' ϑ) = dist (F x) (F x') :=
    (congrArg _ (r.dist_sq_eq_symm_integral eventual_residue_model_closure h ⟨I, hx⟩ ⟨I, hx'⟩).2.symm).trans (Real.sqrt_sq dist_nonneg)
  refine limit ▸ (lim.const_mul 2).sqrt.congr' ((eventually_ge_atTop h_loc_3802).mono fun ϱ h_loc_1054 => ?_)
  exact (congrArg _ (formula ϱ h_loc_1054).2.symm).trans (Real.sqrt_sq dist_nonneg)
theorem normalized_measure_condition.dist_lift_eq (ϱ : ℝ≥0) (I : Finset prime_measure_index) (x x' : configuration_space prime_measure_index) (hx : x.FiniteLeftContinuousFiltration I) (hx' : x'.FiniteLeftContinuousFiltration I) :
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x') := by
  have lim := blo_104.tendsto_dist_lift h r (hx.lift ϱ.coe_nonneg) (hx'.lift ϱ.coe_nonneg)
  simp only [hx.lift_lift_1, hx'.lift_lift_1] at lim
  exact tendsto_nhds_unique lim ((blo_104.tendsto_dist_lift h r hx hx').comp (tendsto_atTop_add_const_left _ _ tendsto_id))

private theorem normalized_measure_condition.dist_add_sq_of_disjoint {I I' : Finset prime_measure_index} {x y x' y' : configuration_space prime_measure_index} (hx : x.FiniteLeftContinuousFiltration I) (hy : y.FiniteLeftContinuousFiltration I)
    (hx' : x'.FiniteLeftContinuousFiltration I') (hy' : y'.FiniteLeftContinuousFiltration I') (hd : Disjoint I I') :
    dist (F (x.add x')) (F (y.add y')) ^ 2 = dist (F x) (F y) ^ 2 + dist (F x') (F y') ^ 2 := by
  refine tendsto_nhds_unique (((blo_104.tendsto_dist_lift h r (hx.add hx' hd) (hy.add hy' hd)).pow 2).congr' ?_)
    (((blo_104.tendsto_dist_lift h r hx hy).pow 2).add ((blo_104.tendsto_dist_lift h r hx' hy').pow 2))
  filter_upwards [hx.eventually_lift_projective_chain, hy.eventually_lift_projective_chain, hx'.eventually_lift_projective_chain,
    hy'.eventually_lift_projective_chain, eventually_ge_atTop 0] with ϱ complex_of_rooted_direction_system exists_residue_unit_generator h_loc_3463 h_arg_6340 h_loc_1054
  rw [configuration_space.lift_add_union hx hx' hd h_loc_1054, configuration_space.lift_add_union hy hy' hd h_loc_1054]
  exact m.dist_add_sq_of_disjoint complex_of_rooted_direction_system exists_residue_unit_generator h_loc_3463 h_arg_6340 (hx.lift h_loc_1054) (hy.lift h_loc_1054) (hx'.lift h_loc_1054) (hy'.lift h_loc_1054) hd

private theorem normalized_measure_condition.dist_add_double_of_disjoint {I I' : Finset prime_measure_index} {x x' : configuration_space prime_measure_index} (hx : x.FiniteLeftContinuousFiltration I) (hx' : x'.FiniteLeftContinuousFiltration I')
    (hd : Disjoint I I') : dist (F (x.add x')) ((2 : ℝ≥0) • F x) = dist (F x) (F x') := by
  have double := blo_104.dist_add_sq_of_disjoint h r hx (hx.eval_weighted_homogeneous_scale (ξ := (2 : ℝ≥0)) (by norm_num)) hx' configuration_space.empty_configuration_filtration hd
  have exists_uniform_weight_relation := blo_104.dist_add_sq_of_disjoint h r hx configuration_space.empty_configuration_filtration configuration_space.empty_configuration_filtration hx' hd
  have difference_eq_sum_self_pairings : dist (F x) ((2 : ℝ≥0) • F x) = dist (F x) 0 := by
    simpa [show (1 : ℝ) - 2 = -1 by norm_num] using MetricCone.measure_lower_bound 1 2 (F x)
  rw [configuration_space.add_zero_and_zero_add, r.weighted_scale_eval eventual_residue_model_closure h ⟨I, hx⟩ two_ne_zero, difference_eq_sum_self_pairings, r.zero] at double
  rw [configuration_space.add_zero_and_zero_add, configuration_space.add_comm', configuration_space.add_zero_and_zero_add, r.zero, dist_comm 0] at exists_uniform_weight_relation
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (double.trans exists_uniform_weight_relation.symm)

theorem normalized_measure_condition.add (I I' : Finset prime_measure_index) (x x' : configuration_space prime_measure_index) (hx : x.FiniteLeftContinuousFiltration I) (hx' : x'.FiniteLeftContinuousFiltration I')
    (hd : Disjoint I I') : F (x.add x') = F x ⊞₂ F x' :=
  cone_sum_unique (blo_104.dist_add_double_of_disjoint h r hx hx' hd)
    (by rw [configuration_space.add_comm', blo_104.dist_add_double_of_disjoint h r hx' hx hd.symm, dist_comm])

omit blo_104 in
private theorem bilinear_form_eq_configuration_pairing {I : Finset prime_measure_index} {x x' : configuration_space prime_measure_index} (hc : configuration_space.agree_on_finset I x x') :
    matrix_family_bilinear_form (F x) (F x') = configuration_space.pairing_eq_weighted_sum I x x' := by
  rw [matrix_family_bilinear_form, (r.projection_coloring_eq eventual_residue_model_closure h ⟨I, hc.1⟩).2, (r.projection_coloring_eq eventual_residue_model_closure h ⟨I, hc.2.1⟩).2,
    r.dist_eq_configuration_dist eventual_residue_model_closure h ⟨I, hc.1⟩ ⟨I, hc.2.1⟩ hc, configuration_space.dist_sq_eq_pairing_1 hc.1 hc.2.1, hc.1.norm_sq_eq_self_pairing, hc.2.1.norm_sq_eq_self_pairing]
  ring

theorem normalized_measure_condition.lift (ϱ : ℝ≥0) (I : Finset prime_measure_index) (x : configuration_space prime_measure_index) (hx : x.FiniteLeftContinuousFiltration I) :
    F (x.lift ϱ I) = (ϱ • F (configuration_space.F (exists_integral_tuple_of_valuation_bound I))) ⊞₂ F x := by
  have top : (configuration_space.F (exists_integral_tuple_of_valuation_bound I)).FiniteLeftContinuousFiltration I := configuration_space.filtration_of_evaluation_condition le_rfl
  have up : (x.lift ϱ I).FiniteLeftContinuousFiltration I := hx.lift ϱ.coe_nonneg
  have sq : ∀ {z : configuration_space prime_measure_index}, z.FiniteLeftContinuousFiltration I → isi_100 (F z) ^ 2 = configuration_space.pairing_eq_weighted_sum I z z := fun hz => by
    rw [(r.projection_coloring_eq eventual_residue_model_closure h ⟨I, hz⟩).2, hz.norm_sq_eq_self_pairing]
  have up_top := bilinear_form_eq_configuration_pairing h r (hx.exists_agreeing_integral_tuple ϱ.coe_nonneg le_rfl).2.1
  have h_loc_4364 := bilinear_form_eq_configuration_pairing h r (hx.exists_agreeing_integral_tuple ϱ.coe_nonneg le_rfl).1
  have h_loc_21329 := bilinear_form_eq_configuration_pairing h r (hx.exists_agreeing_integral_tuple le_rfl le_rfl).2.1
  rw [hx.local_test_iff_exists_nearby_root] at h_loc_4364 h_loc_21329
  have expand := fun {z : configuration_space prime_measure_index} (hz : z.FiniteLeftContinuousFiltration I) => configuration_space.translated_configuration_pairing hx hz ϱ.coe_nonneg
  have self : isi_100 (F (x.lift ϱ I)) ^ 2 =
      matrix_family_bilinear_form (F (x.lift ϱ I)) (ϱ • F (configuration_space.F (exists_integral_tuple_of_valuation_bound I))) + matrix_family_bilinear_form (F (x.lift ϱ I)) (F x) := by
    rw [sq up, expand up, matrix_family_bilinear_form_smul_right, up_top, h_loc_4364, configuration_space.weighted_pairing_comm_1 I _ (x.lift ϱ I),
      configuration_space.weighted_pairing_comm_1 I x]
  have box : isi_100 (ϱ • F (configuration_space.F (exists_integral_tuple_of_valuation_bound I)) ⊞₂ F x) ^ 2 = isi_100 (F (x.lift ϱ I)) ^ 2 := by
    rw [self, norm_add_sq_1, gauss_valuation_smul, mul_pow, sq top, sq hx, bilinear_form_smul_left, matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm _ (F x), h_loc_21329, up_top,
      h_loc_4364, expand top, expand hx, configuration_space.weighted_pairing_comm_1 I x (configuration_space.F _)]
    ring
  exact add_of_eventual_residue_model ((sq_eq_sq₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _)).1 box).ge (box.trans self).le
end NormalizedMeasureModel

end Ari_102
