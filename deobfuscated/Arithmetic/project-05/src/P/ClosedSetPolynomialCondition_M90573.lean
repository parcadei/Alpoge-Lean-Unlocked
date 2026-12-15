import P.CyclotomicCoordinateCriterion_M56503
import P.MemChartVanishingIdealIff_M89065

namespace AbelianSetting_1

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial Corollaries_1.LogCotangent_1

namespace generating_point_field_extension_condition

open intermediate_number_field_bound_1

variable {K : Ground_1} {A : AbelianVariety_1 K} {r n : ℕ} {c : A.AffineRatioCover (r + 1)}
  {ρ : Fin n → MvPolynomial (Fin (r + 1)) K} {ω : HomogeneousCoefficientSystem ρ} {G : ω.CompleteProjectiveAdditionLaws}
  {f : Additive (A.FieldValuedPoint (algebraMap K Algebraic_1)) ≃+ G.FieldValuedPoint Algebraic_1}

theorem irreducible_range_field_point (P : A.FieldValuedPoint (algebraMap K Algebraic_1)) : IsIrreducible (Set.range P.left) := by
  rw [← Set.image_univ]
  have h : IsIrreducible (Set.univ : Set (Spec (.of Algebraic_1))) := IrreducibleSpace.isIrreducible_univ _
  exact h.image _ P.left.continuous.continuousOn

noncomputable def affine_ratio_polynomial_locus (geometric_polynomial_criterion : analytic_derivative_bound) (c : A.AffineRatioCover (r + 1)) (p : MvPolynomial (Fin (r + 1)) K) :
    Set A.X.left :=
  open Classical in
  if h : ∃ m, p.IsHomogeneous m then Classical.choose ((geometric_polynomial_criterion K A r c).1 p _ (Classical.choose_spec h)) else ∅

theorem is_closed_affine_ratio_locus (geometric_polynomial_criterion : analytic_derivative_bound) (c : A.AffineRatioCover (r + 1)) (p : MvPolynomial (Fin (r + 1)) K) :
    IsClosed (affine_ratio_polynomial_locus geometric_polynomial_criterion c p) := by
  unfold affine_ratio_polynomial_locus
  split_ifs with h
  · exact (Classical.choose_spec ((geometric_polynomial_criterion K A r c).1 p _ (Classical.choose_spec h))).1
  · exact isClosed_empty

theorem range_subset_ratio_locus_iff_eval_zero (geometric_polynomial_criterion : analytic_derivative_bound) {p : MvPolynomial (Fin (r + 1)) K} (hp : ∃ m, p.IsHomogeneous m)
    {P : A.FieldValuedPoint (algebraMap K Algebraic_1)} {y} (hy : c.affine_ratio_cover_point_coordinates P y) :
    Set.range P.left ⊆ affine_ratio_polynomial_locus geometric_polynomial_criterion c p ↔ aeval y p = 0 := by
  unfold affine_ratio_polynomial_locus
  rw [dif_pos hp]
  exact (Classical.choose_spec ((geometric_polynomial_criterion K A r c).1 p _ (Classical.choose_spec hp))).2 P y hy

theorem closed_set_polynomial_condition (cut : projective_equation_criterion) (geometric_polynomial_criterion : analytic_derivative_bound) (hρ : Homogeneous_1 ρ) (hΛ : ∀ b, ω.Λ b = ∅)
    (hf : ∀ P x, (f (.ofMul P)).BaseChangeCompatibility x ↔ c.affine_ratio_cover_point_coordinates P x) {n' : ℕ} (σ : Fin n' → MvPolynomial (Fin (r + 1)) K)
    {W : Set A.X.left} (hW : IsClosed W) (h_loc_11551 : ∀ P y, c.affine_ratio_cover_point_coordinates P y → (∀ i, aeval y (σ i) = 0) → Set.range P.left ⊆ W)
    (h_cont_42 : ∀ Y ⊆ W, IsClosed Y → IsIrreducible Y → ∃ Y', IsClosed Y' ∧ IsIrreducible Y' ∧ Y ⊂ Y' ∧ Y' ≠ Set.univ)
    (S : Set (MvPolynomial (Fin (r + 1)) K)) (hS : ∀ p ∈ S, ∃ m, p.IsHomogeneous m) (h_le_6181 : polynomial_system_realizability ρ S Algebraic_1)
    (h_loc_17533 : ∀ y : Fin (r + 1) → Algebraic_1, poly_point_condition ρ S y → ∀ i, aeval y (σ i) = 0) :
    ∃ S' : Set (MvPolynomial (Fin (r + 1)) K), (∀ p ∈ S', ∃ m, p.IsHomogeneous m) ∧ polynomial_system_realizability ρ S' Algebraic_1 ∧
      (∀ y : Fin (r + 1) → Algebraic_1, poly_point_condition ρ S y → poly_point_condition ρ S' y) ∧
      (∃ y : Fin (r + 1) → Algebraic_1, poly_point_condition ρ S' y ∧ ¬ poly_point_condition ρ S y) ∧
      ∃ y : Fin (r + 1) → Algebraic_1, polynomial_system_at_point ρ y ∧ ¬ poly_point_condition ρ S' y := by
  have h_loc_17519 := (geometric_polynomial_criterion K A r c).2
  have co_mul_vec_eq_map_of_real_mul_vec := exists_point_iff_polynomial_system hρ hΛ hf
  set Y := ⋂ p ∈ S, affine_ratio_polynomial_locus geometric_polynomial_criterion c p with h_loc_21456
  have h_exists_169 : IsClosed Y := isClosed_biInter fun p _ => is_closed_affine_ratio_locus geometric_polynomial_criterion c p
  have h_mem_152 : ∀ P y, c.affine_ratio_cover_point_coordinates P y → (Set.range P.left ⊆ Y ↔ ∀ p ∈ S, aeval y p = 0) := by
    intro P y hy
    simp only [h_loc_21456, Set.subset_iInter_iff]
    exact forall₂_congr fun p hp => range_subset_ratio_locus_iff_eval_zero geometric_polynomial_criterion (hS p hp) hy
  have hon : ∀ P y, c.affine_ratio_cover_point_coordinates P y → Set.range P.left ⊆ Y → poly_point_condition ρ S y := fun P y hy h_loc_19448 =>
    ⟨(co_mul_vec_eq_map_of_real_mul_vec y).1 ⟨P, hy⟩, (h_mem_152 P y hy).1 h_loc_19448⟩
  have hYW : Y ⊆ W := h_loc_17519 Y W h_exists_169 hW fun P h_loc_19448 => by
    obtain ⟨y, hy⟩ := exists_factorial_coordinates hf P
    exact h_loc_11551 P y hy (h_loc_17533 y (hon P y hy h_loc_19448))
  have h_le_3682 : IsIrreducible Y := by
    refine ⟨?_, isPreirreducible_iff_isClosed_union_isClosed.2 fun C₁ C₂ hC₁ hC₂ hsub => ?_⟩
    · obtain ⟨y, hy⟩ := h_le_6181.1
      obtain ⟨P, hP⟩ := (co_mul_vec_eq_map_of_real_mul_vec y).2 hy.1
      obtain ⟨x, hx⟩ := (irreducible_range_field_point P).nonempty
      exact ⟨x, (h_mem_152 P y hP).2 hy.2 hx⟩
    obtain ⟨a₁, τ₁, hτ₁, h₁⟩ := cut K A r c C₁ hC₁
    obtain ⟨a₂, τ₂, hτ₂, h₂⟩ := cut K A r c C₂ hC₂
    have height_bound_prod : ∀ j l, ∀ y : Fin (r + 1) → Algebraic_1, poly_point_condition ρ S y → aeval y (τ₁ j * τ₂ l) = 0 := by
      intro j l y hy
      obtain ⟨P, hP⟩ := (co_mul_vec_eq_map_of_real_mul_vec y).2 hy.1
      rcases isPreirreducible_iff_isClosed_union_isClosed.1 (irreducible_range_field_point P).isPreirreducible C₁ C₂ hC₁ hC₂
        (((h_mem_152 P y hP).2 hy.2).trans hsub) with h | h
      · rw [map_mul, (h₁ P y hP).1 h j, zero_mul]
      · rw [map_mul, (h₂ P y hP).1 h l, mul_zero]
    have key : (∀ j, ∀ y : Fin (r + 1) → Algebraic_1, poly_point_condition ρ S y → aeval y (τ₁ j) = 0) ∨
        ∀ l, ∀ y : Fin (r + 1) → Algebraic_1, poly_point_condition ρ S y → aeval y (τ₂ l) = 0 := by
      by_contra hno
      push_neg at hno
      obtain ⟨⟨j, y, hy, hj⟩, ⟨l, y', hy', hl⟩⟩ := hno
      obtain ⟨d₁, hd₁⟩ := hτ₁ j
      obtain ⟨d₂, hd₂⟩ := hτ₂ l
      rcases h_le_6181.2 _ _ _ _ hd₁ hd₂ (height_bound_prod j l) with h | h
      · exact hj (h y hy)
      · exact hl (h y' hy')
    rcases key with h | h
    · refine .inl (h_loc_17519 Y C₁ h_exists_169 hC₁ fun P h_loc_19448 => ?_)
      obtain ⟨y, hy⟩ := exists_factorial_coordinates hf P
      exact (h₁ P y hy).2 fun j => h j y (hon P y hy h_loc_19448)
    · refine .inr (h_loc_17519 Y C₂ h_exists_169 hC₂ fun P h_loc_19448 => ?_)
      obtain ⟨y, hy⟩ := exists_factorial_coordinates hf P
      exact (h₂ P y hy).2 fun l => h l y (hon P y hy h_loc_19448)
  obtain ⟨Y', h_arg_7709, h_arg_574, h_loc_9504, h_arg_5743⟩ := h_cont_42 Y hYW h_exists_169 h_le_3682
  obtain ⟨a, τ, hτ, hY'⟩ := cut K A r c Y' h_arg_7709
  have h_iff_59 : ∀ P y, c.affine_ratio_cover_point_coordinates P y → (Set.range P.left ⊆ Y' ↔ ∀ p ∈ Set.range τ, aeval y p = 0) :=
    fun P y hy => (hY' P y hy).trans (Set.forall_mem_range (p := fun p => aeval y p = 0)).symm
  refine ⟨Set.range τ, (Set.forall_mem_range (p := fun p : MvPolynomial (Fin (r + 1)) K => ∃ m, p.IsHomogeneous m)).2 fun i => hτ i, geometric_criterion_of_analytic_criterion geometric_polynomial_criterion hρ hΛ hf h_arg_7709 h_arg_574 _ h_iff_59,
    fun y hy => ?_, ?_, ?_⟩
  · obtain ⟨P, hP⟩ := (co_mul_vec_eq_map_of_real_mul_vec y).2 hy.1
    exact ⟨hy.1, (h_iff_59 P y hP).1 (((h_mem_152 P y hP).2 hy.2).trans h_loc_9504.1)⟩
  · by_contra hno
    push_neg at hno
    refine h_loc_9504.2 (h_loc_17519 Y' Y h_arg_7709 h_exists_169 fun P hP => ?_)
    obtain ⟨y, hy⟩ := exists_factorial_coordinates hf P
    exact (h_mem_152 P y hy).2 (hno y ⟨(co_mul_vec_eq_map_of_real_mul_vec y).1 ⟨P, hy⟩, (h_iff_59 P y hy).1 hP⟩).2
  · by_contra hno
    push_neg at hno
    refine h_arg_5743 (Set.eq_univ_of_univ_subset (h_loc_17519 _ Y' isClosed_univ h_arg_7709 fun P _ => ?_))
    obtain ⟨y, hy⟩ := exists_factorial_coordinates hf P
    exact (h_iff_59 P y hy).2 (hno y ((co_mul_vec_eq_map_of_real_mul_vec y).1 ⟨P, hy⟩)).2

end generating_point_field_extension_condition

open arithmetic_geometry_condition_11 intermediate_number_field_bound_1 generating_point_field_extension_condition in
theorem number_field_extension_condition_holds_6 : generating_point_field_extension_condition := by
  intro uniform_basis_bound cut presentation geometric_polynomial_criterion symmetric_index_compatibility height_bound_of_log_estimate K _ A r c n' σ e hσ W hW h_loc_11551 h_cont_42 ε hε
  obtain ⟨n, ρ, ω, G, f, hρ, span, closed, hΛ, hf⟩ := homogeneous_empty_support_case uniform_basis_bound presentation c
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
  have h_loc_3212 := symmetric_index_compatibility K r (Fin n) ρ hρ ω G span closed CyclotomicBaseField o ξ hgen hΛ (Fin n') σ h_le_7544 h_loc_19902
  have h_loc_19717 : ω.faltings_coset_condition CyclotomicBaseField σ := fun L _ _ b x hx h_loc_17434 =>
    homogeneous_coefficient_system_bound_1 (E := Algebraic_1) hρ hirr h_arg_1709 hξ h_mem_584 σ h_le_7544
      (fun S hS h_le_6181 h_loc_17533 => closed_set_polynomial_condition cut geometric_polynomial_criterion hρ hΛ hf σ hW h_loc_11551 h_cont_42 S hS h_le_6181 h_loc_17533) L b x hx.2.1 hx.2.2 h_loc_17434
  obtain ⟨q, m, A₀, B₀, hq, h_loc_10213, h⟩ :=
    height_bound_of_log_estimate K r (Fin n) ρ hρ ω G span closed CyclotomicBaseField o ξ hgen (Fin n') σ e hσ h_loc_19717 h_loc_3212 ε hε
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
