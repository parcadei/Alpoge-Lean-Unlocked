import P.AnalyticLocalSection_M94713
import P.MapAevalEqZeroOfKerLe_M90966

set_option autoImplicit false
namespace ProjectiveVarieties_1
open MvPolynomial SmoothHypersurfaces_1

theorem submodule_condition_of_polynomial : SmoothHypersurfaces_1.substitution_and_coefficient_derivation_laws → analytic_polynomial_condition_14 → polynomial_system_jacobian_and_base_change → analytic_section_coordinate_condition → polynomial_analytic_condition_1 → integral_projective_family_move_1 → polynomial_bounds_under_linear_change → analytic_evaluation_property := by
  intro exists_subst_hom_preserving_constant uniform_bound_self_adjoint_integral_matrix gb fb mv com_124 cont_diff_at_smul_fderiv_apply N n d a b K J _ _ G ⟨pro_100, frobenius_semilinear_generation, lin, top⟩
  refine ⟨fun L _ φ => ?_, fun G' g e => ?_⟩
  · let _ := φ.toAlgebra
    obtain ⟨e1, -, -, finite_prime_condition_of_max_valuation_diff⟩ := (gb N K J G).2.2.2 L φ
    have e2 : exists_nsmul_mem_lattice_span (gen (eval_eq_zero_of_aeval_eq_zero_of_indep φ G)) = (exists_nsmul_mem_lattice_span (gen G)).map (map (algebraMap K L)) := (congrArg exists_nsmul_mem_lattice_span e1).trans (fb N K L (gen G)).2.1
    have map_ring_bifiltration_exp_mul_exp := (fb N K L (exists_nsmul_mem_lattice_span (gen G))).2.2
    refine ⟨finite_prime_condition_of_max_valuation_diff n d a b pro_100, ?_, ?_, ?_⟩
    · rw [e1]
      exact ((uniform_bound_self_adjoint_integral_matrix N K (gen G)).2.2.2.2.2.2 L φ).2.2.2.1 frobenius_semilinear_generation
    · rw [e2]
      exact HomogeneousBasis.homogeneous_gluing_base_change map_ring_bifiltration_exp_mul_exp lin
    · rw [e2]
      exact HomogeneousBasis.map_aeval_eq_zero_of_ker_le map_ring_bifiltration_exp_mul_exp top
  · obtain ⟨-, -, -, number_field_polynomial_data_2, core_condition_22, -, -, number_field_eq, -⟩ := mv N K (gen G) g
    obtain ⟨-, dot_product_singleton_words, -, -, -, -, -, -, algebra_identity_eq_1⟩ := mv N K (exists_nsmul_mem_lattice_span (gen G)) g
    have e1 : gen G' = move g (gen G) := by
      rw [← core_condition_22 J G]
      exact (Submodule.span_span_of_tower K (is_polynomial_map N K) _).symm.trans
        ((congrArg (fun S : Submodule K (is_polynomial_map N K) => Submodule.span (is_polynomial_map N K) (S : Set (is_polynomial_map N K))) e).trans (Submodule.span_span_of_tower K (is_polynomial_map N K) _))
    have h : ∀ j, (G' j).IsHomogeneous d := fun j => by
      have l : Submodule.span K (Set.range fun j => subst g.val (G j)) ≤ homogeneousSubmodule (Fin N) K d :=
        Submodule.span_le.2 (Set.range_subset_iff.2 fun j => (exists_subst_hom_preserving_constant N K (G j)).2.2.1 g.val d (pro_100.1 j))
      exact l (e.le (Submodule.subset_span ⟨j, rfl⟩))
    obtain ⟨e₀, γ, c⟩ := pro_100.2.2
    obtain ⟨e', γ', c', -⟩ := (com_124 N n a b K (gen G) g).1 e₀ γ c
    refine ⟨⟨h, (cont_diff_at_smul_fderiv_apply N _ K J J G G' g e1).2 pro_100.2.1, e', γ', ?_⟩, ?_, ?_, ?_⟩
    · rw [e1]
      exact c'
    · rw [e1]
      exact number_field_eq frobenius_semilinear_generation
    · rw [e1, number_field_polynomial_data_2]
      exact algebra_identity_eq_1 (uniform_bound_self_adjoint_integral_matrix N K (gen G)).2.1 lin
    · rw [e1, number_field_polynomial_data_2, e]
      intro f m q
      have e2 : subst g.val (subst (g⁻¹).val f) = f := by rw [(exists_subst_hom_preserving_constant N K f).2.1, Units.inv_mul, (exists_subst_hom_preserving_constant N K f).1]
      have r := top _ ((dot_product_singleton_words _).1 (e2.symm ▸ m)) ((exists_subst_hom_preserving_constant N K f).2.2.1 (g⁻¹).val d q)
      have s := Submodule.mem_map_of_mem (f := (aeval (fun i => ∑ j, C (g.val i j) * X j) : is_polynomial_map N K →ₐ[K] is_polynomial_map N K).toLinearMap) r
      rw [Submodule.map_span, ← Set.range_comp] at s
      rw [← e2]
      exact s

end ProjectiveVarieties_1
