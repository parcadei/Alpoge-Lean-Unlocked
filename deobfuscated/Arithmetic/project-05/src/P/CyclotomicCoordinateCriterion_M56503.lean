import P.ExistsFactorialCoordinates_M67900
import P.AevalSmulOfIsHomogeneous_M11774
import P.VanishingOfCommonZeros_M18070
import P.AevalSmulOfIsHomogeneous_M14823

namespace AbelianSetting_1

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial Corollaries_1.LogCotangent_1

namespace intermediate_number_field_bound_1

variable {K : Ground_1} {A : AbelianVariety_1 K} {r n : ℕ} {c : A.AffineRatioCover (r + 1)}
  {ρ : Fin n → MvPolynomial (Fin (r + 1)) K} {ω : HomogeneousCoefficientSystem ρ} {G : ω.CompleteProjectiveAdditionLaws}
  {f : Additive (A.FieldValuedPoint (algebraMap K Algebraic_1)) ≃+ G.FieldValuedPoint Algebraic_1}

theorem cyclotomic_coordinate_criterion (hρ : Homogeneous_1 ρ) (hΛ : ∀ b, ω.Λ b = ∅) {CyclotomicBaseField : Type} [Field CyclotomicBaseField] [Algebra K CyclotomicBaseField]
    {o : Fin (r + 1)} {ξ : Fin (r + 1) → CyclotomicBaseField} (h_loc_23709 : ξ o = 1) (h_arg_1709 : ∀ i, aeval ξ (ρ i) = 0)
    (hadj : IntermediateField.adjoin K (Set.range ξ) = ⊤)
    (h_mem_584 : ∀ (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ), q.IsHomogeneous m →
      (aeval ξ q = 0 ↔ ∀ y : Fin (r + 1) → Algebraic_1, polynomial_system_at_point ρ y → aeval y q = 0)) :
    ω.normalized_at o ξ := by
  refine ⟨⟨hΛ o, h_loc_23709, h_arg_1709⟩, hadj, fun L _ _ P q m hq h0 => ?_⟩
  obtain ⟨o', x, hx, hPx⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.exists_compatible_coordinates hρ P
  have hxq : aeval x q = 0 := by
    refine vanishing_of_common_zeros (E := Algebraic_1) (Set.range ρ ∪ {X o' - 1}) x ?_ q fun y hy => ?_
    · rintro _ (⟨i, rfl⟩ | h)
      · exact hx.2.2 i
      · rw [Set.mem_singleton_iff.1 h, map_sub, aeval_X, hx.2.1, map_one, sub_self]
    · have hyo : y o' = 1 := by
        have := hy (X o' - 1) (.inr rfl)
        rwa [map_sub, aeval_X, map_one, sub_eq_zero] at this
      refine (h_mem_584 q m hq).1 h0 y ⟨fun h => ?_, fun i => hy _ (.inl ⟨i, rfl⟩)⟩
      simp [h] at hyo
  obtain ⟨u, -, hu⟩ := hPx.exists_nonzero_smul_of_common_image (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep P)
  rw [hu, aeval_smul_of_is_homogeneous hq, hxq, mul_zero]

end intermediate_number_field_bound_1

open arithmetic_geometry_condition_11 intermediate_number_field_bound_1 in
theorem intermediate_number_field_bound_holds : intermediate_number_field_bound_1 := by
  intro uniform_basis_bound presentation geometric_polynomial_criterion symmetric_index_compatibility height_bound_of_log_estimate K _ A r c s e hs eva_108 h_loc_10644 ε hε
  obtain ⟨n, ρ, ω, G, f, hρ, span, closed, hΛ, hf⟩ := homogeneous_empty_support_case uniform_basis_bound presentation c
  have hirr := coordinate_criterion_of_compatibility geometric_polynomial_criterion hρ hΛ hf
  obtain ⟨CyclotomicBaseField, _, _, o, ξ, h_loc_23709, h_arg_1709, hadj, hξ⟩ := exists_generic_evaluation (E := Algebraic_1) hρ hirr
  have h_mem_584 : ∀ (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ), q.IsHomogeneous m →
      (aeval ξ q = 0 ↔ ∀ y : Fin (r + 1) → Algebraic_1, polynomial_system_at_point ρ y → aeval y q = 0) :=
    fun q m hq => homogeneous_point_criterion hρ hirr h_loc_23709 hξ hq
  have hgen := cyclotomic_coordinate_criterion (ω := ω) hρ hΛ h_loc_23709 h_arg_1709 hadj h_mem_584
  have co_mul_vec_eq_map_of_real_mul_vec := exists_point_iff_polynomial_system hρ hΛ hf
  have h_ne_zero_865 : aeval ξ s ≠ 0 := by
    obtain ⟨P, y, hy, hsy⟩ := eva_108
    exact fun h => hsy ((h_mem_584 s e hs).1 h y ((co_mul_vec_eq_map_of_real_mul_vec y).1 ⟨P, hy⟩))
  have h_loc_6057 : ω.Med_100 ξ s := fun b _ hb => normalized_eval_zero_iff hρ (hξ b hb) hs fun g m hg hgs j => by
    obtain ⟨t, ht⟩ := h_loc_10644 g m hg (fun P y hy hsy => hgs y ((co_mul_vec_eq_map_of_real_mul_vec y).1 ⟨P, hy⟩) hsy) j
    exact ⟨t, fun y hy h_loc_23498 => by obtain ⟨P, hP⟩ := (co_mul_vec_eq_map_of_real_mul_vec y).2 hy; exact ht P y hP h_loc_23498⟩
  have h_loc_3212 := symmetric_index_compatibility K r (Fin n) ρ hρ ω G span closed CyclotomicBaseField o ξ hgen hΛ Unit (fun _ => s) (fun _ => ⟨e, hs⟩)
    ⟨(), h_ne_zero_865⟩
  obtain ⟨q, m, A₀, B₀, hq, h_loc_10213, h⟩ := height_bound_of_log_estimate K r (Fin n) ρ hρ ω G span closed CyclotomicBaseField o ξ hgen s e hs h_loc_6057 h_loc_3212 ε hε
  obtain ⟨Z, int_109, h_loc_23255⟩ := (geometric_polynomial_criterion K A r c).1 q m hq
  refine ⟨Z, B₀, int_109, fun h_loc_8499 => h_loc_10213 ((h_mem_584 q m hq).2 fun y hy => ?_), fun F _ h_loc_8778 P z hz => ?_⟩
  · obtain ⟨P, hP⟩ := (co_mul_vec_eq_map_of_real_mul_vec y).2 hy
    exact (h_loc_23255 P y hP).1 (h_loc_8499 ▸ Set.subset_univ _)
  letI : Algebra K F := (IntermediateField.inclusion h_loc_8778).toRingHom.toAlgebra
  haveI : IsScalarTower K F Algebraic_1 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsAlgClosure F Algebraic_1 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  rcases h F Algebraic_1 z (f (.ofMul P)) ((hf P _).2 hz) with ⟨H, hH, hb⟩ | hz'
  · refine .inl ⟨torus_approximation_of_linear_maps f H, ?_, fun b hb' => ?_⟩
    · exact Infinite.of_injective (β := H) (fun h => ⟨(f.symm h.1).toMul, by simp [mem_boundary_preimage_iff, h.2]⟩)
        fun h h' e => Subtype.ext (f.symm.injective (by simpa using congrArg (fun x => Additive.ofMul x.1) e))
    · have hPb := hb _ ((mem_boundary_preimage_iff f H b).1 hb')
      rw [← map_add, ← ofMul_mul] at hPb
      exact (h_loc_23255 _ _ ((hf _ _).1 (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep _))).2 (hPb ())
  · rw [coordinate_height_eq_zero hΛ, mul_zero, add_zero] at hz'
    exact .inr hz'

end AbelianSetting_1
