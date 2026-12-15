module

public import P.DistLeOfRareResidueError_M97387
import P.PrimeProjectionErrorBound_M17862
import P.BoundedParameterSetOfLoc_M68071

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.EquivariantResidueModel
open Ari_102 MetricCone Had_100 PrimeLocalAnalysis com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : MaskedCoefficientBounds L} {c : LocallyPermutationInducedMap h.toExt} {p : PadicComplexValuation L}
  (S : EquivariantResidueModel h c p)

theorem compatible_valuation_smul (g : configuration_permutation_subgroup prime_measure_index) (y : h.W.M.F) : S.dist_le_of_rare_residue_error (g • y) = g • S.dist_le_of_rare_residue_error y := by
  apply Mri_100.ext; funext a
  show (S.res.map_105 (h.W.aeval_preserves_congruence g y)).step a = (S.siegel_transform_1.adjoint_sub_eq_smul_imaginary_unit g (S.res.map_105 y)).step a
  simp only [GradedCoefficientSystem.map_105, Mri_100.map_filtration_step, NormalizedMeasureAction.action_step, Fin_101.AdmissibleSubobjectAction.step_eq_1]
  exact S.specialize_action g _

theorem ordered_iso_filtration_mem (g : configuration_permutation_subgroup prime_measure_index) (y : h.W.M.F) (hy : (Set.range y.step).Finite) :
    S.exists_alg_closed_valuation_extension.filtration_point (h.W.aeval_preserves_congruence g y) = S.exists_universal_polynomial_system.ordered_iso_apply_mem g (S.exists_alg_closed_valuation_extension.filtration_point y) := by
  have h_cont_63 : (Set.range (h.W.aeval_preserves_congruence g y).step).Finite := by
    have e : Set.range (h.W.aeval_preserves_congruence g y).step = (fun U => (h.W.act.hom g).app Unit U) '' Set.range y.step := by
      ext U; simp [h.W.action_step]
    rw [e]; exact hy.image _
  have hu := S.exists_alg_closed_valuation_extension.finite_range_condition y hy
  have hw := S.exists_alg_closed_valuation_extension.finite_range_condition _ h_cont_63
  have h_loc_10686 : ∀ (U : h.W.M.Sub Unit) (β : ℝ), S.eval_sum_elim_eq_algebra_map_mul.T.exists_uniform_valuation_bound_of_is_algebraic β (S.eval_sum_elim_eq_algebra_map_mul.disjoint_average_norm_dist_bounds U) ∈ S.eval_sum_elim_eq_algebra_map_mul.T.C Unit :=
    fun U β => S.eval_sum_elim_eq_algebra_map_mul.T.iterate_mem_ratio_closure β _ (S.eval_sum_elim_eq_algebra_map_mul.prime_congruence_1 U).1.1
  have key : ∀ β : ℝ, S.eval_sum_elim_eq_algebra_map_mul.T.exists_uniform_valuation_bound_of_is_algebraic (-β) (S.eval_sum_elim_eq_algebra_map_mul.disjoint_average_norm_dist_bounds ((h.W.aeval_preserves_congruence g y).step β)) =
      S.exists_universal_polynomial_system.app g (S.eval_sum_elim_eq_algebra_map_mul.T.exists_uniform_valuation_bound_of_is_algebraic (-β) (S.eval_sum_elim_eq_algebra_map_mul.disjoint_average_norm_dist_bounds (y.step β))) := by
    intro β
    rw [h.W.action_step, ← S.average_equivariant g]
    exact (S.exists_universal_polynomial_system.exists_uniform_valuation_bound_of_is_algebraic g (-β) _ (S.eval_sum_elim_eq_algebra_map_mul.prime_congruence_1 _).1.1).symm
  set u := (S.exists_alg_closed_valuation_extension.filtration_point y).pt.1 with h_arg_6372
  set w := (S.exists_alg_closed_valuation_extension.filtration_point (h.W.aeval_preserves_congruence g y)).pt.1 with h_arg_482
  have theta_coefficient_1 : u ∈ S.eval_sum_elim_eq_algebra_map_mul.T.C Unit := S.eval_sum_elim_eq_algebra_map_mul.T.matrix_card_le Unit (S.exists_alg_closed_valuation_extension.filtration_point y).pt.2
  have lifted_complex_coordinate : w ∈ S.eval_sum_elim_eq_algebra_map_mul.T.C Unit := S.eval_sum_elim_eq_algebra_map_mul.T.matrix_card_le Unit (S.exists_alg_closed_valuation_extension.filtration_point (h.W.aeval_preserves_congruence g y)).pt.2
  have h_le_3549 : w ≤ S.exists_universal_polynomial_system.app g u := by
    refine hw.2 ?_
    rintro _ ⟨β, rfl⟩
    show S.eval_sum_elim_eq_algebra_map_mul.T.exists_uniform_valuation_bound_of_is_algebraic (-β) (S.eval_sum_elim_eq_algebra_map_mul.disjoint_average_norm_dist_bounds ((h.W.aeval_preserves_congruence g y).step β)) ≤ _
    rw [key, S.exists_universal_polynomial_system.valuation_le_iff_inv_mul_mem_comap g (h_loc_10686 _ _) theta_coefficient_1]
    exact hu.1 ⟨β, rfl⟩
  have h_mem_2251 : S.exists_universal_polynomial_system.app g⁻¹ w ∈ S.eval_sum_elim_eq_algebra_map_mul.T.C Unit := S.exists_universal_polynomial_system.mem g⁻¹ _ lifted_complex_coordinate
  have h_loc_10168 : S.exists_universal_polynomial_system.app g u ≤ w := by
    have e := S.exists_universal_polynomial_system.action_inv_cancel g lifted_complex_coordinate
    have : u ≤ S.exists_universal_polynomial_system.app g⁻¹ w := by
      refine hu.2 ?_
      rintro _ ⟨β, rfl⟩
      show S.eval_sum_elim_eq_algebra_map_mul.T.exists_uniform_valuation_bound_of_is_algebraic (-β) (S.eval_sum_elim_eq_algebra_map_mul.disjoint_average_norm_dist_bounds (y.step β)) ≤ _
      rw [← S.exists_universal_polynomial_system.valuation_le_iff_inv_mul_mem_comap g (h_loc_10686 _ _) h_mem_2251, e, ← key]
      exact hw.1 ⟨β, rfl⟩
    rw [← e]
    exact (S.exists_universal_polynomial_system.valuation_le_iff_inv_mul_mem_comap g theta_coefficient_1 h_mem_2251).2 this
  exact ProjectiveKobayashiChain.ext (Subtype.ext (le_antisymm h_le_3549 h_loc_10168))

theorem pairing_action_perm (g : configuration_permutation_subgroup prime_measure_index) (y : h.W.M.F) (n : S.X) :
    S.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent (h.W.aeval_preserves_congruence g y) = S.exists_universal_polynomial_system.ordered_iso_apply_mem g (S.exists_alg_closed_valuation_extension.exists_fixed_tripotent_of_idempotent y) ∧
      S.exists_alg_closed_valuation_extension.b (h.W.aeval_preserves_congruence g y) (S.exists_universal_polynomial_system.ordered_iso_apply_mem g n) = S.exists_alg_closed_valuation_extension.b y n := by
  refine S.exists_alg_closed_valuation_extension.filtration_transport_of_isometry (S.exists_universal_polynomial_system.ordered_iso_apply_mem g) (S.exists_universal_polynomial_system.isometry_action g) (h.W.aeval_preserves_congruence g)
    (h.W.isometry_configuration_permutation g).continuous (fun ξ y => h.W.permutation_smul g ξ y) (fun y => ?_)
    (fun y hy => ordered_iso_filtration_mem S g y hy) y n
  show h.W.aeval_preserves_congruence g (y.represents_ultralimit_scalar_action (-y.mul_volume_ball_le_lintegral_of_circle_average)) = (h.W.aeval_preserves_congruence g y).represents_ultralimit_scalar_action (-(h.W.aeval_preserves_congruence g y).mul_volume_ball_le_lintegral_of_circle_average)
  rw [h.W.permutation_scalar_action, h.W.projection_coloring_invariant]

theorem equivariant_permutation (g : configuration_permutation_subgroup prime_measure_index) (y : h.W.M.F) : S.exists_fixed_tripotent_of_idempotent (g • y) = g • S.exists_fixed_tripotent_of_idempotent y :=
  (pairing_action_perm S g y ProjectiveKobayashiChain.o).1

theorem pairing_action_invariant (g : configuration_permutation_subgroup prime_measure_index) (y : h.W.M.F) (n : S.X) : S.b (g • y) (g • n) = S.b y n :=
  (pairing_action_perm S g y n).2

theorem projection_norm_double (y z : h.W.M.F) (s : ℝ≥0) :
    S.b y (S.exists_fixed_tripotent_of_idempotent (s • z)) ≤ s * matrix_family_bilinear_form (S.dist_le_of_rare_residue_error y).exists_maximal_ideal_of_valuation (S.dist_le_of_rare_residue_error z).exists_maximal_ideal_of_valuation + 2 * isi_100 y.exists_maximal_ideal_of_valuation :=
  com_125.Field.PrimeIdealModel.prime_projection_error_bound S.res y z s

theorem controlled_fiber_map_reindex {Γ : Type} (g : configuration_permutation_subgroup prime_measure_index) {Z : characteristic_locus → Γ} (int_109 : Loc Z) : S.ControlledFiberMap (prime_power_lift_condition_reindex g Z) = g • S.ControlledFiberMap Z := by
  show S.dist_le_of_rare_residue_error (witt_lift_matrix_condition h.W (prime_power_lift_condition_reindex g Z)) = g • S.dist_le_of_rare_residue_error (witt_lift_matrix_condition h.W Z)
  rw [← smul_local_observable g int_109, compatible_valuation_smul]

theorem _root_.ExtendedRiemannHypothesis_1.Indep.mono {𝒢 𝒢' : Set (h.W.M.F × h.W.M.F)} {A : ℝ≥0} {ρ γ γ' : ℝ} (hS : Indep S 𝒢 A ρ γ)
    (h𝒢 : 𝒢' ⊆ 𝒢) (hγ : γ ≤ γ') : Indep S 𝒢' A ρ γ' := by
  have hA : (A : ℝ) * γ ≤ A * γ' := mul_le_mul_of_nonneg_left hγ A.2
  refine ⟨fun y u hm => hS.size y u (h𝒢 hm), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y u hm z hz hap m hm0 h_le_3771
    linarith [hS.sup y u (h𝒢 hm) z hz hap m hm0 h_le_3771]
  · intro y u hm z hz hap o ho hR
    linarith [hS.ske_100 y u (h𝒢 hm) z hz hap o ho hR]
  · intro y u hm z w hz hw hap
    exact (hS.uniform_test_estimate y u (h𝒢 hm) z w hz hw hap).trans hA
  · intro y u hm z w hz hw hap
    exact (hS.drop y u (h𝒢 hm) z w hz hw hap).trans hA
  · intro y u hm z w hz hw hap
    linarith [hS.sub y u (h𝒢 hm) z w hz hw hap]
  · intro y u hm z w hz hw hap o ho hR
    linarith [hS.strip y u (h𝒢 hm) z w hz hw hap o ho hR]

end ExtendedRiemannHypothesis_1.EquivariantResidueModel
