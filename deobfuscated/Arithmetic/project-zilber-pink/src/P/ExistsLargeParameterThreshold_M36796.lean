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
theorem exists_integral_projective_family_1 : ∃ (J : prime_measure_space_type prime_measure_index) (Δ : ℕ → prime_measure_space_type prime_measure_index), m.normalized_measure_condition J ∧ IntegralProjectiveFamily configuration_space.EventualResidueModel J Δ := by
  refine ⟨_, _, ?_, FiniteMatrixIndex.configuration_measure_limit m (Ultrafilter.of_le (atTop : Filter ℝ))⟩
  exact fun _ _ hs on => (FiniteMatrixIndex.theta_residue_convergence m).tendsto hs on

private theorem eq_add_of_pairing_eq {X : Type*} [MetricSpace X] [MetricCone X] [Had_100 X] {w a b : X}
    (hn : isi_100 w ^ 2 = isi_100 (a ⊞₂ b) ^ 2) (hi : matrix_family_bilinear_form w a + matrix_family_bilinear_form w b = isi_100 (a ⊞₂ b) ^ 2) : w = a ⊞₂ b :=
  add_of_eventual_residue_model ((pow_le_pow_iff_left₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _) two_ne_zero).1 hn.le) hi.ge

private theorem lifted_configuration_measure {I : Finset prime_measure_index} {x x' : configuration_space prime_measure_index} {h_loc_3802 ϱ : ℝ} (h0 : 0 ≤ h_loc_3802)
    (hx : x.FiniteLeftContinuousFiltration I) (hx' : x'.FiniteLeftContinuousFiltration I) (hc : ∀ ϱ, h_loc_3802 ≤ ϱ → (x.lift ϱ I).ProjectiveKobayashiChain ∧ (x'.lift ϱ I).ProjectiveKobayashiChain)
    (h_loc_1054 : h_loc_3802 ≤ ϱ) (ϑ : ℝ) :
    configuration_measure m.F (DerivationEmbeddingInvariance.exi_114 (x.lift ϱ I) (x'.lift ϱ I) ϑ) - ϑ ∈
      Set.Icc 0 (configuration_measure m.F (DerivationEmbeddingInvariance.exi_114 (x.lift h_loc_3802 I) (x'.lift h_loc_3802 I) ϑ) - ϑ) := by
  have hf : FiniteMatrixIndex.StableLiftFamily h_loc_3802 I (DerivationEmbeddingInvariance.exi_114 x x' ϑ).x :=
    ⟨h0, fun b => by cases b <;> simpa [DerivationEmbeddingInvariance.exi_114],
      fun t ht b => by cases b <;> simp [DerivationEmbeddingInvariance.exi_114, hc t ht]⟩
  have wed_100 : integer_matrix_condition_4 (DerivationEmbeddingInvariance.exi_114 x x' ϑ).v := fun _ => ⟨true, fun _ => by simp [DerivationEmbeddingInvariance.exi_114]⟩
  have le := FiniteMatrixIndex.configuration_measure_antitone_on m hf wed_100 (Set.mem_Ici.2 le_rfl) h_loc_1054 h_loc_1054
  simp only [FiniteMatrixIndex.lift_preserves_trace_bound] at le
  refine ⟨?_, by linarith⟩
  rw [m.rep.dyadic_valuation_eq configuration_chain_closed m.is_model_iff_integral_projective_family (hc ϱ h_loc_1054).1 (hc ϱ h_loc_1054).2, add_sub_cancel_left]
  exact integral_nonneg fun _ => le_max_right _ _

private theorem finite_filtration_configuration_comparison {I I' : Finset prime_measure_index} {x y x' y' : configuration_space prime_measure_index} (complex_of_rooted_direction_system : x.ProjectiveKobayashiChain) (exists_residue_unit_generator : y.ProjectiveKobayashiChain)
    (h_loc_3463 : x'.ProjectiveKobayashiChain) (h_arg_6340 : y'.ProjectiveKobayashiChain) (hx : x.FiniteLeftContinuousFiltration I) (hy : y.FiniteLeftContinuousFiltration I) (hx' : x'.FiniteLeftContinuousFiltration I') (hy' : y'.FiniteLeftContinuousFiltration I')
    (hd : Disjoint I I') :
    dist (m.F (x.add x')) (m.F (y.add y')) ^ 2 = dist (m.F x) (m.F y) ^ 2 + dist (m.F x') (m.F y') ^ 2 := by
  have w : ∀ {z : configuration_space prime_measure_index} {K : Finset prime_measure_index}, z.ProjectiveKobayashiChain → z.FiniteLeftContinuousFiltration K →
      ∀ a, (m.F z).step a ∈ {S | int_102.GeneratedSublattice (configuration_subspaces configuration_space.ProjectiveKobayashiChain m.F K) Unit S} :=
    fun c o a => int_102.GeneratedSublattice.gen ⟨_, a, c, o, rfl⟩
  have mean : ∀ {z : configuration_space prime_measure_index}, z.ProjectiveKobayashiChain → (m.F z).mul_volume_ball_le_lintegral_of_circle_average = 0 :=
    fun c => (m.rep.projection_coloring_eq configuration_chain_closed m.is_model_iff_integral_projective_family c).1
  rw [m.add I I' x x' complex_of_rooted_direction_system h_loc_3463 hx hx' hd, m.add I I' y y' exists_residue_unit_generator h_arg_6340 hy hy' hd]
  exact Fin_101.Indep.dist_orthogonal_sum_sq (m.prod.alg_100 hd) (int_102.generated_sublattice_closed _) (int_102.generated_sublattice_closed _) m.mass
    (w complex_of_rooted_direction_system hx) (w h_loc_3463 hx')
    (w exists_residue_unit_generator hy) (w h_arg_6340 hy') ((mean complex_of_rooted_direction_system).trans (mean exists_residue_unit_generator).symm)

variable {m} {J : prime_measure_space_type prime_measure_index} {Δ : ℕ → prime_measure_space_type prime_measure_index} (blo_104 : m.normalized_measure_condition J) (h : IntegralProjectiveFamily configuration_space.EventualResidueModel J Δ)
  {M : Fin_101.{0} ℚ} {F : configuration_space prime_measure_index → M.F} (r : SubmoduleLimitModel configuration_space.EventualResidueModel J M F)

include blo_104 h r
theorem normalized_measure_condition.tendsto_dist_lift {I : Finset prime_measure_index} {x x' : configuration_space prime_measure_index} (hx : x.FiniteLeftContinuousFiltration I) (hx' : x'.FiniteLeftContinuousFiltration I) :
    Tendsto (fun ϱ : ℝ => dist (m.F (x.lift ϱ I)) (m.F (x'.lift ϱ I))) atTop (𝓝 (dist (F x) (F x'))) := by
  obtain ⟨h_loc_3802, h_arg_14460⟩ := eventually_atTop.1
    ((hx.eventually_lift_projective_chain.and hx'.eventually_lift_projective_chain).and (eventually_ge_atTop (0 : ℝ)))
  have hc : ∀ ϱ, h_loc_3802 ≤ ϱ → (x.lift ϱ I).ProjectiveKobayashiChain ∧ (x'.lift ϱ I).ProjectiveKobayashiChain := fun ϱ h_loc_1054 => (h_arg_14460 ϱ h_loc_1054).1
  have h0 : 0 ≤ h_loc_3802 := (h_arg_14460 h_loc_3802 le_rfl).2
  have sq_le_sum_coeff_mul_sum_norm := fun ϱ (h_loc_1054 : h_loc_3802 ≤ ϱ) =>
    m.rep.dist_sq_eq_symm_integral configuration_chain_closed m.is_model_iff_integral_projective_family (hc ϱ h_loc_1054).1 (hc ϱ h_loc_1054).2
  have lim : ∀ {y y' : configuration_space prime_measure_index}, y.FiniteLeftContinuousFiltration I → y'.FiniteLeftContinuousFiltration I → ∀ ϑ : ℝ,
      Tendsto (fun ϱ : ℝ => configuration_measure m.F (DerivationEmbeddingInvariance.exi_114 (y.lift ϱ I) (y'.lift ϱ I) ϑ)) atTop
        (𝓝 (J (DerivationEmbeddingInvariance.exi_114 y y' ϑ))) :=
    fun hy hy' ϑ => (blo_104 (DerivationEmbeddingInvariance.exi_114 _ _ ϑ) I (FiniteMatrixIndex.normalized_gap_basis_of_mem ⟨I, hy⟩ ⟨I, hy'⟩ ϑ)
      (FiniteMatrixIndex.kernel_evaluation_conditions hy hy' ϑ)).congr fun ϱ => by rw [← FiniteMatrixIndex.lift_preserves_trace_bound]
  have hsq : Tendsto (fun ϱ : ℝ => dist (m.F (x.lift ϱ I)) (m.F (x'.lift ϱ I)) ^ 2) atTop
      (𝓝 (dist (F x) (F x') ^ 2)) := by
    have hint : Tendsto (fun ϱ : ℝ => ∫ ϑ in Set.Ioi 0,
        (configuration_measure m.F (DerivationEmbeddingInvariance.exi_114 (x.lift ϱ I) (x'.lift ϱ I) ϑ) - ϑ +
          (configuration_measure m.F (DerivationEmbeddingInvariance.exi_114 (x'.lift ϱ I) (x.lift ϱ I) ϑ) - ϑ))) atTop
        (𝓝 (∫ ϑ in Set.Ioi 0, (J (DerivationEmbeddingInvariance.exi_114 x x' ϑ) - ϑ + (J (DerivationEmbeddingInvariance.exi_114 x' x ϑ) - ϑ)))) := by
      refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ (sq_le_sum_coeff_mul_sum_norm h_loc_3802 le_rfl).1 ?_
      · filter_upwards [eventually_ge_atTop h_loc_3802] with ϱ h_loc_1054 using (sq_le_sum_coeff_mul_sum_norm ϱ h_loc_1054).1.aestronglyMeasurable
      · filter_upwards [eventually_ge_atTop h_loc_3802] with ϱ h_loc_1054
        refine Eventually.of_forall fun ϑ => ?_
        have a := lifted_configuration_measure m h0 hx hx' hc h_loc_1054 ϑ
        have b := lifted_configuration_measure m h0 hx' hx (fun t ht => (hc t ht).symm) h_loc_1054 ϑ
        rw [Real.norm_of_nonneg (by linarith [a.1, b.1])]
        linarith [a.2, b.2]
      · exact Eventually.of_forall fun ϑ =>
          ((lim hx hx' ϑ).sub_const ϑ).add ((lim hx' hx ϑ).sub_const ϑ)
    rw [(r.dist_sq_eq_symm_integral eventual_residue_model_closure h ⟨I, hx⟩ ⟨I, hx'⟩).2]
    refine (hint.const_mul 2).congr' ?_
    filter_upwards [eventually_ge_atTop h_loc_3802] with ϱ h_loc_1054 using (sq_le_sum_coeff_mul_sum_norm ϱ h_loc_1054).2.symm
  simpa only [Real.sqrt_sq dist_nonneg] using hsq.sqrt

theorem normalized_measure_condition.dist_lift_eq (ϱ : ℝ≥0) (I : Finset prime_measure_index) (x x' : configuration_space prime_measure_index) (hx : x.FiniteLeftContinuousFiltration I) (hx' : x'.FiniteLeftContinuousFiltration I) :
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x') := by
  have shift := (blo_104.tendsto_dist_lift h r hx hx').comp
    (tendsto_atTop_add_const_left atTop (ϱ : ℝ) tendsto_id)
  refine tendsto_nhds_unique (blo_104.tendsto_dist_lift h r (hx.lift ϱ.coe_nonneg) (hx'.lift ϱ.coe_nonneg)) ?_
  exact shift.congr fun t => by simp only [Function.comp, id, hx.lift_lift_1, hx'.lift_lift_1]

omit blo_104 in
private theorem bilinear_form_eq_configuration_pairing {I : Finset prime_measure_index} {x x' : configuration_space prime_measure_index} (hc : configuration_space.agree_on_finset I x x') :
    matrix_family_bilinear_form (F x) (F x') = configuration_space.pairing_eq_weighted_sum I x x' := by
  have n : ∀ {z : configuration_space prime_measure_index}, z.FiniteLeftContinuousFiltration I → isi_100 (F z) ^ 2 = configuration_space.pairing_eq_weighted_sum I z z := fun hz => by
    rw [(r.projection_coloring_eq eventual_residue_model_closure h ⟨I, hz⟩).2, hz.norm_sq_eq_self_pairing]
  have e := dist_sq_eq_symm_integral (F x) (F x')
  rw [n hc.1, n hc.2.1, r.dist_eq_configuration_dist eventual_residue_model_closure h ⟨I, hc.1⟩ ⟨I, hc.2.1⟩ hc,
    configuration_space.dist_sq_eq_pairing_1 hc.1 hc.2.1] at e
  linarith

private theorem normalized_measure_condition.dist_add_sq_of_disjoint {I I' : Finset prime_measure_index} {x y x' y' : configuration_space prime_measure_index} (hx : x.FiniteLeftContinuousFiltration I)
    (hy : y.FiniteLeftContinuousFiltration I) (hx' : x'.FiniteLeftContinuousFiltration I') (hy' : y'.FiniteLeftContinuousFiltration I') (hd : Disjoint I I') :
    dist (F (x.add x')) (F (y.add y')) ^ 2 = dist (F x) (F y) ^ 2 + dist (F x') (F y') ^ 2 := by
  refine tendsto_nhds_unique
    (((blo_104.tendsto_dist_lift h r (hx.add hx' hd) (hy.add hy' hd)).pow 2).congr' ?_)
    (((blo_104.tendsto_dist_lift h r hx hy).pow 2).add ((blo_104.tendsto_dist_lift h r hx' hy').pow 2))
  filter_upwards [eventually_ge_atTop 0, hx.eventually_lift_projective_chain, hy.eventually_lift_projective_chain,
    hx'.eventually_lift_projective_chain, hy'.eventually_lift_projective_chain] with ϱ h0 c c' d d'
  rw [configuration_space.lift_add_union hx hx' hd h0, configuration_space.lift_add_union hy hy' hd h0]
  exact finite_filtration_configuration_comparison m c c' d d' (hx.lift h0) (hy.lift h0) (hx'.lift h0) (hy'.lift h0) hd

theorem normalized_measure_condition.add (I I' : Finset prime_measure_index) (x x' : configuration_space prime_measure_index) (hx : x.FiniteLeftContinuousFiltration I) (hx' : x'.FiniteLeftContinuousFiltration I')
    (hd : Disjoint I I') : F (x.add x') = F x ⊞₂ F x' := by
  have z : (configuration_space.exists_bounded_local_ideal_expansion : configuration_space prime_measure_index).FiniteLeftContinuousFiltration I := configuration_space.empty_configuration_filtration
  have z' : (configuration_space.exists_bounded_local_ideal_expansion : configuration_space prime_measure_index).FiniteLeftContinuousFiltration I' := configuration_space.empty_configuration_filtration
  have sq := fun {y y' : configuration_space prime_measure_index} (hy : y.FiniteLeftContinuousFiltration I) (hy' : y'.FiniteLeftContinuousFiltration I') =>
    blo_104.dist_add_sq_of_disjoint h r hx hy hx' hy' hd
  have d0 := sq z z'
  have d1 := sq hx z'
  have d2 := sq z hx'
  have d3 := blo_104.dist_add_sq_of_disjoint h r hx z z' hx' hd
  have smul_mixed_monomial_inl : configuration_space.exists_bounded_local_ideal_expansion.add x' = x' := by rw [configuration_space.add_comm', configuration_space.add_zero_and_zero_add]
  simp only [configuration_space.add_zero_and_zero_add, smul_mixed_monomial_inl, r.zero, dist_self, ← isi_100.eq_1, dist_comm (0 : M.F)] at d0 d1 d2 d3
  have e1 := dist_sq_eq_symm_integral (F (x.add x')) (F x)
  have e2 := dist_sq_eq_symm_integral (F (x.add x')) (F x')
  have spe_100 := dist_sq_eq_symm_integral (F x) (F x')
  refine eq_add_of_pairing_eq ?_ ?_ <;> rw [norm_add_sq_1] <;> linarith

theorem normalized_measure_condition.lift (ϱ : ℝ≥0) (I : Finset prime_measure_index) (x : configuration_space prime_measure_index) (hx : x.FiniteLeftContinuousFiltration I) :
    F (x.lift ϱ I) = (ϱ • F (configuration_space.F (exists_integral_tuple_of_valuation_bound I))) ⊞₂ F x := by
  have hL : (x.lift ϱ I).FiniteLeftContinuousFiltration I := hx.lift ϱ.coe_nonneg
  have extension_set_of_finset := hx.exists_agreeing_integral_tuple ϱ.coe_nonneg ϱ.coe_nonneg
  have c0 := hx.exists_agreeing_integral_tuple ϱ.coe_nonneg le_rfl
  have c1 := hx.exists_agreeing_integral_tuple le_rfl le_rfl
  rw [hx.local_test_iff_exists_nearby_root] at c0 c1
  have hT : (configuration_space.F (exists_integral_tuple_of_valuation_bound I)).FiniteLeftContinuousFiltration I := extension_set_of_finset.2.1.2.1
  have n : ∀ {z : configuration_space prime_measure_index}, z.FiniteLeftContinuousFiltration I → isi_100 (F z) ^ 2 = configuration_space.pairing_eq_weighted_sum I z z := fun hz => by
    rw [(r.projection_coloring_eq eventual_residue_model_closure h ⟨I, hz⟩).2, hz.norm_sq_eq_self_pairing]
  have n1 := n hL
  have power_growth_estimate_of_le_pow := n hT
  have polynomial_bound_by_sixth_power := n hx
  have ite_101 := bilinear_form_eq_configuration_pairing h r extension_set_of_finset.2.1
  have ite_102 := bilinear_form_eq_configuration_pairing h r c0.1
  have iterate_five_apply := bilinear_form_eq_configuration_pairing h r c1.2.1.symm
  have l1 := configuration_space.translated_configuration_pairing hx hL ϱ.coe_nonneg
  have exists_square_decomposition_of_quartic := configuration_space.translated_configuration_pairing hx hT ϱ.coe_nonneg
  have exi_119 := configuration_space.translated_configuration_pairing hx hx ϱ.coe_nonneg
  have shifted_commutator_sandwich_eq_zero := configuration_space.weighted_pairing_comm_1 I (configuration_space.F (exists_integral_tuple_of_valuation_bound I)) (x.lift ϱ I)
  have mul_106 := configuration_space.weighted_pairing_comm_1 I x (x.lift ϱ I)
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := configuration_space.weighted_pairing_comm_1 I x (configuration_space.F (exists_integral_tuple_of_valuation_bound I))
  refine eq_add_of_pairing_eq ?_ ?_ <;>
    rw [norm_add_sq_1, gauss_valuation_smul, bilinear_form_smul_left] <;> try rw [matrix_family_bilinear_form_smul_right]
  · linear_combination n1 + l1 + (ϱ : ℝ) * shifted_commutator_sandwich_eq_zero + mul_106 + (ϱ : ℝ) * exists_square_decomposition_of_quartic + exi_119 + (ϱ : ℝ) * ad_mul_vec_eq_inclusion_mul_ad_mul_projection
      - (ϱ : ℝ) ^ 2 * power_growth_estimate_of_le_pow - polynomial_bound_by_sixth_power - 2 * (ϱ : ℝ) * iterate_five_apply
  · linear_combination (ϱ : ℝ) * ite_101 + ite_102 + (ϱ : ℝ) * exists_square_decomposition_of_quartic + exi_119 + (ϱ : ℝ) * ad_mul_vec_eq_inclusion_mul_ad_mul_projection
      - (ϱ : ℝ) ^ 2 * power_growth_estimate_of_le_pow - polynomial_bound_by_sixth_power - 2 * (ϱ : ℝ) * iterate_five_apply
end NormalizedMeasureModel

end Ari_102
