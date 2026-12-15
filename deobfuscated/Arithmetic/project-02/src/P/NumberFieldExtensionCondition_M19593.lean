import P.CombineIterateBounds_M76610
import P.ClosedSetPolynomialCondition_M90573

namespace AbelianSetting_1

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial Corollaries_1.LogCotangent_1
  w_arith.V.EffectiveForm_1

open arithmetic_geometry_condition_11 intermediate_number_field_bound_1 generating_point_field_extension_condition basic_condition_1 ArithmeticGeometry_3 in
theorem number_field_extension_condition_146 : base_condition_14 := by
  intro uniform_basis_bound cut presentation geometric_polynomial_criterion symmetric_index_compatibility filtration_transport_of_isometry G G' blo_104 resize height_bound_of_log_estimate g K _ θ A r c hc n' σ e hn' hσ h_loc_10511
    W hW h_loc_11551 h_cont_42
  obtain ⟨n, ρ, ω, G₁, f, _, _, _, _, _, hρ, span, closed, hΛ, hlo_122, _, _, hf⟩ :=
    exists_homogeneous_chart_system uniform_basis_bound presentation geometric_polynomial_criterion resize hc
  have hirr := coordinate_criterion_of_compatibility geometric_polynomial_criterion hρ hΛ hf
  obtain ⟨CyclotomicBaseField, _, _, o, ξ, h_loc_23709, h_arg_1709, hadj, hξ⟩ := exists_generic_evaluation (E := Algebraic_1) hρ hirr
  have h_mem_584 : ∀ (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ), q.IsHomogeneous m →
      (aeval ξ q = 0 ↔ ∀ y : Fin (r + 1) → Algebraic_1, polynomial_system_at_point ρ y → aeval y q = 0) :=
    fun q m hq => homogeneous_point_criterion hρ hirr h_loc_23709 hξ hq
  have hgen := cyclotomic_coordinate_criterion (ω := ω) hρ hΛ h_loc_23709 h_arg_1709 hadj h_mem_584
  have co_mul_vec_eq_map_of_real_mul_vec := exists_point_iff_polynomial_system hρ hΛ hf
  have h_le_7544 : Homogeneous_1 σ := fun i => ⟨e, hσ i⟩
  have h_loc_19902 : ∃ i, aeval ξ (σ i) ≠ 0 := by
    by_contra hno
    push_neg at hno
    have h_le_4685 : Set.univ ⊆ W := (geometric_polynomial_criterion K A r c).2 _ W isClosed_univ hW fun P _ => by
      obtain ⟨y, hy⟩ := exists_factorial_coordinates hf P
      exact h_loc_11551 P y hy fun i => (h_mem_584 (σ i) e (hσ i)).1 (hno i) y ((co_mul_vec_eq_map_of_real_mul_vec y).1 ⟨P, hy⟩)
    obtain ⟨Y', -, -, hY', -⟩ := h_cont_42 Set.univ h_le_4685 isClosed_univ (irreducible_univ_abelian_variety A)
    exact hY'.2 (Set.subset_univ _)
  have h_loc_3212 := symmetric_index_compatibility K r (Fin n) ρ hρ ω G₁ span closed CyclotomicBaseField o ξ hgen hΛ (Fin n') σ h_le_7544 h_loc_19902
  have h_loc_19717 : ω.faltings_coset_condition CyclotomicBaseField σ := fun L _ _ b x hx h_loc_17434 =>
    homogeneous_coefficient_system_bound_1 (E := Algebraic_1) hρ hirr h_arg_1709 hξ h_mem_584 σ h_le_7544
      (fun S hS h_le_6181 h_loc_17533 => closed_set_polynomial_condition cut geometric_polynomial_criterion hρ hΛ hf σ hW h_loc_11551 h_cont_42 S hS h_le_6181 h_loc_17533) L b x hx.2.1 hx.2.2 h_loc_17434
  have h_loc_13063 := filtration_transport_of_isometry K r (Fin n) ρ hρ ω G₁ span closed CyclotomicBaseField o ξ hgen hΛ
  have hcard : Fintype.card (Fin n') ≤ G g := by
    rw [Fintype.card_fin]
    exact hn'.trans (blo_104.1.weight_lt_of_boundary_bound g).le
  obtain ⟨q, m, h_mem_1460, hq, h_loc_10213, h⟩ := height_bound_of_log_estimate (G g) K θ r (Fin n) ρ hρ ω G₁ span closed hlo_122 CyclotomicBaseField o ξ hgen h_loc_13063 (Fin n')
    σ e hσ hcard (fun i => sized_mono (blo_104.1.weight_lt_of_boundary_bound g).le (h_loc_10511 i)) h_loc_19717 h_loc_3212
  refine ⟨q, m, sized_mono (auxiliary_index_card_le blo_104 g) h_mem_1460, hq, ?_, fun F _ h_loc_8778 P z hz => ?_⟩
  · by_contra hno
    push_neg at hno
    exact h_loc_10213 ((h_mem_584 q m hq).2 fun y hy => by obtain ⟨P, hP⟩ := (co_mul_vec_eq_map_of_real_mul_vec y).2 hy; exact hno P y hP)
  letI : Algebra K F := (IntermediateField.inclusion h_loc_8778).toRingHom.toAlgebra
  haveI : IsScalarTower K F Algebraic_1 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsAlgClosure F Algebraic_1 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  rcases h F Algebraic_1 z (f (.ofMul P)) ((hf P _).2 hz) with ⟨H, hH, hb⟩ | hz'
  · refine .inl ⟨torus_approximation_of_linear_maps f H, ?_, fun b hb' y hy => ?_⟩
    · exact Infinite.of_injective (β := H) (fun h => ⟨(f.symm h.1).toMul, by simp [mem_boundary_preimage_iff, h.2]⟩)
        fun h h' e => Subtype.ext (f.symm.injective (by simpa using congrArg (fun x => Additive.ofMul x.1) e))
    · have hPb := hb _ ((mem_boundary_preimage_iff f H b).1 hb')
      rw [← map_add, ← ofMul_mul] at hPb
      exact (homogeneous_aeval_eq_zero_iff ((hf _ _).2 hy) hq).1 (hPb ())
  · rw [coordinate_height_eq_zero hΛ, mul_zero, add_zero] at hz'
    exact .inr (combine_iterate_bounds blo_104 (logHeight_nonneg z) (one_le_one_add_log_abs_discr F) hz')

end AbelianSetting_1
