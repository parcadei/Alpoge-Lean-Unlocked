import P.ReindexInvReindex_M00260
import P.ExistsAnalyticInverseAdd_M15258

noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Had_100 prime_midpoint_lower_bound
open Ari_102.PrimeLocalAnalysis (exi_114 fin_110)
open Ari_102.PrimeLocalAnalysis.FiniteMeasureModels (observable_relation_prime_power_zero_one coordinate_pair_relation random_variable_relation_refl)

theorem finite_residue_estimate_3 : residue_finset_condition := by
  intro exchange K _ W Γ E I₀ x δ ind fix eventually_transfer_to_alg_closed_fields
  classical
  have loc := ind.1
  have sta_101 : ∀ a b : configuration_permutation_subgroup, weighted_witt_matrix_condition I₀ a → weighted_witt_matrix_condition I₀ b → prime_power_lift_condition_reindex a E = prime_power_lift_condition_reindex b E → a • x = b • x := fun a b mem_level_three_of_related analytic_growth_bound_of_local_estimates e => by
    have := fix (b⁻¹ * a) (analytic_growth_bound_of_local_estimates.exi_104.mul mem_level_three_of_related) ((congrArg (prime_power_lift_condition_reindex b⁻¹) e).trans (reindex_inv_reindex_1 b E))
    rwa [mul_smul, inv_smul_eq_iff] at this
  have exists_uniform_weight_relation : ∀ a b : configuration_permutation_subgroup, weighted_witt_matrix_condition I₀ a → weighted_witt_matrix_condition I₀ b → Indep (prime_power_lift_condition_reindex a E) (exi_114 (prime_power_lift_condition_reindex b E) (fin_110 I₀)) →
      dist (b • x) (a • x) ≤ δ := fun a b mem_level_three_of_related analytic_growth_bound_of_local_estimates h => by
    have h' : Indep (prime_power_lift_condition_reindex (b⁻¹ * a) E) (exi_114 (prime_power_lift_condition_reindex b⁻¹ (prime_power_lift_condition_reindex b E)) (prime_power_lift_condition_reindex b⁻¹ (fin_110 I₀))) := h.prime_power_lift_condition_reindex b⁻¹
    rw [reindex_inv_reindex_1, analytic_growth_bound_of_local_estimates.exi_104] at h'
    have := eventually_transfer_to_alg_closed_fields (b⁻¹ * a) (analytic_growth_bound_of_local_estimates.exi_104.mul mem_level_three_of_related) h'
    rwa [← _root_.dist_smul b, mul_smul, smul_inv_smul] at this
  refine ⟨fun h linear_approximation_filter => ?_, fun g g' group_preserves_bilinear_form h_arg_11574 h₂₁ h => ?_⟩
  · obtain ⟨I, hE, hh⟩ := PrimeLocalAnalysis.FiniteMeasureModels.exists_common_finite_support_1 loc (loc.prime_power_lift_condition_reindex h)
    obtain ⟨g, I', disjoint_span_image_1, exists_coordinate_basis_extension⟩ := PrimeLocalAnalysis.exists_disjoint_translate (I \ I₀) I₀
    rw [Finset.disjoint_union_right] at disjoint_span_image_1
    have sub : (I : Set prime_measure_index) ⊆ (I₀ ∪ I \ I₀ : Finset prime_measure_index) :=
      Finset.coe_subset.2 fun n hn => by
        rw [Finset.union_sdiff_self_eq_union]
        exact Finset.mem_union_right _ hn
    obtain ⟨group_preserves_bilinear_form, free⟩ := exchange E I₀ _ I' g (Finset.disjoint_union_right.2 ⟨Finset.disjoint_sdiff, disjoint_span_image_1.2.symm⟩) disjoint_span_image_1.1
      (hE.mono sub) exists_coordinate_basis_extension ind
    have copy : ∀ E' : characteristic_locus → Γ, DependsOn E' (I : Set prime_measure_index) → Indep (prime_power_lift_condition_reindex g E) (exi_114 E' (fin_110 I₀)) := fun E' d =>
      free.mono (random_variable_relation_refl _) fun _ _ e => Prod.ext (trace_bound_observable_of_projection (d.mono sub) _ _ e) (trace_bound_observable_of_projection
        ((PrimeLocalAnalysis.FiniteMeasureModels.finite_coordinate_projection_depends_on I₀).mono (Finset.coe_subset.2 Finset.subset_union_left)) _ _ e)
    exact (dist_triangle_right _ _ _).trans
      ((add_le_add (eventually_transfer_to_alg_closed_fields g group_preserves_bilinear_form (copy E hE)) (exists_uniform_weight_relation g h group_preserves_bilinear_form linear_approximation_filter (copy _ hh))).trans_eq (two_mul δ).symm)
  · have h' : Indep (exi_114 (prime_power_lift_condition_reindex (g' * g) E) (prime_power_lift_condition_reindex g' E)) (exi_114 (exi_114 (prime_power_lift_condition_reindex g E) E) (fin_110 I₀)) := h
    have h_le_251 : dist x (g' • x) ≤ δ := eventually_transfer_to_alg_closed_fields g' h_arg_11574 (h'.mono (coordinate_pair_relation _ _) fun _ _ e =>
      Prod.ext (congrArg (·.1.2) e :) (congrArg (·.2) e :))
    have h_le_6434 : dist (g • x) ((g' * g) • x) ≤ δ := exists_uniform_weight_relation _ g (h_arg_11574.mul group_preserves_bilinear_form) group_preserves_bilinear_form (h'.mono (observable_relation_prime_power_zero_one _ _) fun _ _ e =>
      Prod.ext (congrArg (·.1.1) e :) (congrArg (·.2) e :))
    have two : Indep (prime_power_lift_condition_reindex g E) E := h₂₁.mono (random_variable_relation_refl _) (observable_relation_prime_power_zero_one _ _)
    have four := (h'.indep_pair_reassoc (h₂₁.indep_pair_reassoc ind).1).1
    have fourth_power_mul_eq : Indep (exi_114 (exi_114 (prime_power_lift_condition_reindex (g' * g) E) E) (exi_114 (prime_power_lift_condition_reindex g E) (prime_power_lift_condition_reindex g' E))) (fin_110 I₀) :=
      four.mono (fun _ _ e => Prod.ext (Prod.ext (congrArg (·.1.1) e) (congrArg (·.2.2) e))
        (Prod.ext (congrArg (·.2.1) e) (congrArg (·.1.2) e))) (random_variable_relation_refl _)
    obtain ⟨γ, hγ⟩ := PrimeLocalAnalysis.conj' (four.1.exi_114 four.2.1) (fourth_power_mul_eq.1.exi_114 fourth_power_mul_eq.2.1)
      (PrimeLocalAnalysis.FiniteMeasureModels.joint_law_eq_of_uniform_indep four fourth_power_mul_eq (independence_of_paired_differences (h'.mono (random_variable_relation_refl _) (observable_relation_prime_power_zero_one _ _)) (two.prime_power_lift_condition_reindex g')
        two (PrimeLocalAnalysis.FiniteMeasureModels.residue_compatible_of_local loc g')) fun _ => rfl)
    have h_loc_20169 : weighted_witt_matrix_condition I₀ γ := funext fun ω => congrArg (·.2) (congrFun hγ ω)
    have e₄ : γ • (g' * g) • x = (g' * g) • x := (mul_smul γ _ x).symm.trans
      (sta_101 _ _ (h_loc_20169.mul (h_arg_11574.mul group_preserves_bilinear_form)) (h_arg_11574.mul group_preserves_bilinear_form) (funext fun ω => congrArg (·.1.1.1) (congrFun hγ ω)))
    have e₃ : γ • g' • x = x :=
      (mul_smul γ _ x).symm.trans (fix _ (h_loc_20169.mul h_arg_11574) (funext fun ω => congrArg (·.1.1.2) (congrFun hγ ω)))
    have e₂ : γ • g • x = g • x :=
      (mul_smul γ _ x).symm.trans (sta_101 _ _ (h_loc_20169.mul group_preserves_bilinear_form) group_preserves_bilinear_form (funext fun ω => congrArg (·.1.2.1) (congrFun hγ ω)))
    have e₁ : γ • x = g' • x := sta_101 _ _ h_loc_20169 h_arg_11574 (funext fun ω => congrArg (·.1.2.2) (congrFun hγ ω))
    have box : ∀ (a : configuration_permutation_subgroup) (y z : W.M.F), a • (y ⊞₂ z) = a • y ⊞₂ a • z := W.action_map_add
    have diag : dist (g' • x ⊞₂ g • x) (x ⊞₂ (g' * g) • x) = dist (x ⊞₂ g • x) (g' • x ⊞₂ (g' * g) • x) := by
      rw [← _root_.dist_smul γ (x ⊞₂ g • x), box, box, e₁, e₂, e₃, e₄]
    have left : ∀ z : W.M.F, dist (x ⊞₂ z) (g' • x ⊞₂ z) ≤ δ := fun z =>
      (dist_translate_scaled_sum _ _ _ _).trans (by rwa [dist_self, add_zero])
    have right : ∀ y : W.M.F, dist (y ⊞₂ g • x) (y ⊞₂ (g' * g) • x) ^ 2 ≤ δ ^ 2 := fun y =>
      pow_le_pow_left₀ dist_nonneg ((dist_translate_scaled_sum _ _ _ _).trans (by rwa [dist_self, zero_add])) 2
    have δ0 : 0 ≤ δ := dist_nonneg.trans h_le_251
    have q := exists_hermitian_quadratic_potential (x ⊞₂ g • x) (g' • x ⊞₂ g • x) (x ⊞₂ (g' * g) • x) (g' • x ⊞₂ (g' * g) • x)
    have prod := mul_le_mul (left (g • x)) (left ((g' * g) • x)) dist_nonneg δ0
    rw [box, ← mul_smul]
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    rw [diag] at q
    linarith [right x, right (g' • x)]

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets
