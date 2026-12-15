import P.ExistsCoeffNormIffBranchedFiber_M68509
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace UniformPoints_1.RecursivePolynomials
open MvPolynomial estimate_le_of_index_le.ConvexCoordinateChart SmoothHypersurfaces_1.EffectiveForm_1.PolynomialSpecialization_22
open SmoothHypersurfaces_1.EffectiveForm_1 (bounded_family_relation NaturalScalarFamilyCondition IndependentTriple LocalPeriodChart AuxiliaryPolynomialBounds exists_section_derivative_matrix exi_138)

section differential_membership_iff
variable {ι : Type} [Fintype ι] {s r : ℕ} (n : ℕ) (y : ι → ℂ) (η : Fin s ⊕ Fin r → ℂ) (m : ℕ) (f : ℂ) (a : Fin n → ℂ) (η' q : Option (Fin r) → ℂ)
def finite_place_chordal_distance_properties (A B : MvPolynomial (Option (Fin r)) ℂ) (i : Fin r) (v : Fin r → Fin r → ℂ) : Prop := q (some i) = 0 ∧
  (∀ j, ∃ v', LocalPeriodChart n (Sum.elim a (η' ∘ some)) (η (.inr j)) (Sum.elim v' (v · j))) ∧ eval η' B = η' (some i) * eval η' A * f * (Matrix.of v).det ^ m
def BinaryPolynomial_1 : Prop := (∀ l, NaturalScalarFamilyCondition n y (a l)) ∧ (∀ o, NaturalScalarFamilyCondition n y (q o)) ∧ (∀ o, bounded_family_relation n (Sum.elim a η) (η' o)) ∧ (∀ o, bounded_family_relation n (Sum.elim a η') (η o)) ∧
  (∃ χ, ChainMatrixConditions n y χ ∧ Irreducible χ ∧ eval η' χ = 0 ∧ eval q χ = 0 ∧ eval q (pderiv none χ) ≠ 0) ∧
  ∃ A, ChainMatrixConditions n y A ∧ ∃ B, ChainMatrixConditions n y B ∧ eval q B ≠ 0 ∧ ∃ i v, finite_place_chordal_distance_properties n η m f a η' q A B i v
theorem exists_binary_polynomial_iff : (∃ a η' q, BinaryPolynomial_1 n y η m f a η' q) ↔ Int_100 n y η m f :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    ⟨fun ⟨h1, h2, h3, h4, ⟨χ, c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, curve_point_bound_of_auxiliary_bounds⟩, A, isa_101, B, coordinate_transform, h5, i, v, abv_100⟩ => ⟨χ, A, B, i, v, h1, fun o => ⟨h2 o, h3 o⟩, h4, c1, isa_101, coordinate_transform, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, curve_point_bound_of_auxiliary_bounds, h5, abv_100⟩,
      fun ⟨χ, A, B, i, v, h1, h2, h4, c1, isa_101, coordinate_transform, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, curve_point_bound_of_auxiliary_bounds, h5, abv_100⟩ =>
        ⟨h1, fun o => (h2 o).1, fun o => (h2 o).2, h4, ⟨χ, c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, curve_point_bound_of_auxiliary_bounds⟩, A, isa_101, B, coordinate_transform, h5, i, v, abv_100⟩⟩
end differential_membership_iff

structure Gen_100 (Γ : BoundedCoefficientFamily) (n m s r : Γ.α → ℕ) (η : ∀ a, Fin (s a) ⊕ Fin (r a) → ℂ) (f : Γ.α → ℂ) (c : ∀ a, Fin (n a) → ℂ) (η' q : ∀ a, Option (Fin (r a)) → ℂ) : Prop where
  hn : GeometricallyPrimeLinearPresentation Γ n
  hm : GeometricallyPrimeLinearPresentation Γ m
  hs : GeometricallyPrimeLinearPresentation Γ s
  hr : GeometricallyPrimeLinearPresentation Γ r
  hη : complex_coordinate_condition Γ η
  hf : IsTerm Γ f
  hc : complex_coordinate_condition Γ c
  complex_coordinates : complex_coordinate_condition Γ η'
  hq : complex_coordinate_condition Γ q

variable {Γ : BoundedCoefficientFamily} {ι κ : Γ.α → Type} [∀ a, period_endomorphism_algebra (ι a)] [∀ a, period_endomorphism_algebra (κ a)] [∀ a, Fintype (ι a)] [∀ a, Fintype (κ a)] {n m s r : Γ.α → ℕ} {y : ∀ a, ι a → ℂ}
  {η : ∀ a, Fin (s a) ⊕ Fin (r a) → ℂ} {f : Γ.α → ℂ} {c : ∀ a, Fin (n a) → ℂ} {η' q : ∀ a, Option (Fin (r a)) → ℂ} (K : estimate_le_of_index_le.ConvexCoordinateChart.NormalLevelSubgroup)
include K
theorem definable_formula_substitution (t : SelfAdjointLieProjection Γ ι) (t' : SelfAdjointLieProjection Γ κ) (hn : GeometricallyPrimeLinearPresentation Γ n) (hy : complex_coordinate_condition Γ y) {Φ : ∀ a, MvPolynomial (κ a) ℂ → Prop}
    (h : ∀ Δ σ, DifferentialLieComparison Γ Δ σ → ∀ P : ∀ z, MvPolynomial (κ (σ z)) ℂ, complex_coordinate_families_condition Δ P → DefinableFormula Δ fun z => Φ (σ z) (P z)) : DefinableFormula Γ fun a => ∃ P, ChainMatrixConditions (n a) (y a) P ∧ Φ a P := by
  have w := self_adjoint_projection_pi K (self_adjoint_projection_option K t') hn
  refine symplectic_similitude_restriction (mem_of_determinant_product_equations K w (Φ := fun a x => (∀ l, NaturalScalarFamilyCondition (n a) (y a) (x l)) ∧ Φ a (coefficient_ratio_formula x)) fun Δ σ μ x hx => ?_)
    fun _ => ⟨fun ⟨x, h1, h2⟩ => ⟨_, ⟨x, h1, rfl⟩, h2⟩, fun ⟨_, ⟨x, h1, e⟩, h2⟩ => ⟨x, h1, e ▸ h2⟩⟩
  have t₁ := lie_projection_bound_mono K μ t
  have t₂ := lie_projection_bound_mono K μ t'
  have w₁ := lie_projection_bound_mono K μ w
  have n₁ := mul_le_small_rpow K μ hn
  have y₁ := valuation_nat_eq_one_of_comap_eq K μ hy
  have a1 := dependent_add_iterate K t₁ w₁ n₁ y₁ hx
  have p := coefficient_ratio_field_condition K t₂ n₁ hx
  have a2 := h Δ σ μ _ p
  exact (ana_103 K a1 a2 :)

variable (D : Gen_100 Γ n m s r η f c η' q)
include D
theorem coordinate_family_reindex {Δ : BoundedCoefficientFamily} {σ : Δ.α → Γ.α} (μ : DifferentialLieComparison Γ Δ σ) : Gen_100 Δ (fun z => n (σ z)) (fun z => m (σ z)) (fun z => s (σ z)) (fun z => r (σ z)) (fun z => η (σ z))
    (fun z => f (σ z)) (fun z => c (σ z)) (fun z => η' (σ z)) fun z => q (σ z) :=
  ⟨(mul_le_small_rpow K μ D.hn :), (mul_le_small_rpow K μ D.hm :), (mul_le_small_rpow K μ D.hs :), (mul_le_small_rpow K μ D.hr :), (valuation_nat_eq_one_of_comap_eq K μ D.hη :), (coordinate_field_condition_matrix K μ D.hf :), (valuation_nat_eq_one_of_comap_eq K μ D.hc :), (valuation_nat_eq_one_of_comap_eq K μ D.complex_coordinates :), (valuation_nat_eq_one_of_comap_eq K μ D.hq :)⟩
theorem definable_chordal_condition {A B : ∀ a, MvPolynomial (Option (Fin (r a))) ℂ} (hA : complex_coordinate_families_condition Γ A) (hB : complex_coordinate_families_condition Γ B) {i : ∀ a, Fin (r a)} (hi : IsHypersurfacePresentation Γ i) {v : ∀ a, Fin (r a) → Fin (r a) → ℂ} (wed_100 : InvolutionPreservingRepresentation Γ v) :
    DefinableFormula Γ fun a => finite_place_chordal_distance_properties (n a) (η a) (m a) (f a) (c a) (η' a) (q a) (A a) (B a) (i a) (v a) := by
  have yr := self_adjoint_of_geometrically_prime K D.hr
  have projection_bound_of_split_quotient := self_adjoint_of_geometrically_prime K D.hn
  have yo := self_adjoint_projection_option K yr
  have distinguished_filtration := cont_diff_at_smul_fderiv_apply K projection_bound_of_split_quotient yr
  have is_term_sum := hypersurface_presentation_some K hi
  have a1 := tendsto_padic_of_pow_dvd_sub K (is_term_apply K D.hq is_term_sum)
  have z := bounded_aeval_of_common_denominator K projection_bound_of_split_quotient D.hc (complex_coordinates_some K D.complex_coordinates)
  have e := exists_bounded_monomial_representation K D.hη
  have hv' : complex_coordinate_condition Γ fun a (p : Fin (r a) × Fin (r a)) => v a p.1 p.2 := wed_100
  have a2 : DefinableFormula Γ fun a => ∀ j, ∃ v', LocalPeriodChart (n a) (Sum.elim (c a) (η' a ∘ some)) (η a (.inr j)) (Sum.elim v' (v a · j)) :=
    definable_forall_of_hypersurface_presentations K yr (Φ := fun a j => ∃ v', LocalPeriodChart (n a) (Sum.elim (c a) (η' a ∘ some)) (η a (.inr j)) (Sum.elim v' (v a · j))) fun Δ σ μ j hj => by
      have n₁ := lie_projection_bound_mono K μ projection_bound_of_split_quotient
      refine mem_of_determinant_product_equations K n₁ (Φ := fun w v' => LocalPeriodChart (n (σ w)) (Sum.elim (c (σ w)) (η' (σ w) ∘ some)) (η (σ w) (.inr (j w))) (Sum.elim v' (v (σ w) · (j w)))) fun Θ θ μ' v' hx => ?_
      have M := exists_computable_bound K μ μ'
      have s₂ := lie_projection_bound_mono K M distinguished_filtration
      have y₂ := lie_projection_bound_mono K M projection_bound_of_split_quotient
      have n₂ := mul_le_small_rpow K M D.hn
      have z₂ := valuation_nat_eq_one_of_comap_eq K M z
      have j₂ := hypersurface_presentation_reindex K μ' hj
      have e₂ := is_term_of_hypersurface K M e j₂
      have v₂ := valuation_nat_eq_one_of_comap_eq K M hv'
      have v₃ := complex_coordinate_column K v₂ j₂
      have h_loc_2331 := bounded_aeval_of_common_denominator K y₂ hx v₃
      have a := definable_local_period_chart K s₂ n₂ z₂ e₂ h_loc_2331
      exact a
  have d := (SmoothHypersurfaces_1.EffectiveForm_1.arithmetic_geometry_of_subgroup K).2.2.2 Γ r (fun a p => v a p.1 p.2) D.hr hv'
  have a3 := definable_formula_eq K (is_term_eval K yo hB D.complex_coordinates) (is_term_mul K (is_term_mul K (is_term_mul K (is_term_apply K D.complex_coordinates is_term_sum) (is_term_eval K yo hA D.complex_coordinates)) D.hf) (is_term_pow K d D.hm))
  have a := ana_103 K a1 (ana_103 K a2 a3)
  exact a
theorem definable_chordal_family {A B : ∀ a, MvPolynomial (Option (Fin (r a))) ℂ} (hA : complex_coordinate_families_condition Γ A) (hB : complex_coordinate_families_condition Γ B) :
    DefinableFormula Γ fun a => ∃ i v, finite_place_chordal_distance_properties (n a) (η a) (m a) (f a) (c a) (η' a) (q a) (A a) (B a) i v := by
  have yr := self_adjoint_of_geometrically_prime K D.hr
  refine definable_exists K yr fun Δ σ μ i hi => ?_
  have y₁ := lie_projection_bound_mono K μ yr
  refine definable_exists_3 K y₁ y₁ fun Θ θ μ' v wed_100 => ?_
  have M := exists_computable_bound K μ μ'
  have D' := coordinate_family_reindex K D M
  have A' := filtered_coefficient_height_estimate K M hA
  have B' := filtered_coefficient_height_estimate K M hB
  have i' := hypersurface_presentation_reindex K μ' hi
  have a := definable_chordal_condition K D' A' B' i' wed_100
  exact a
theorem definable_binary_polynomial (t : SelfAdjointLieProjection Γ ι) (hy : complex_coordinate_condition Γ y) : DefinableFormula Γ fun a => BinaryPolynomial_1 (n a) (y a) (η a) (m a) (f a) (c a) (η' a) (q a) := by
  have yr := self_adjoint_of_geometrically_prime K D.hr
  have projection_bound_of_split_quotient := self_adjoint_of_geometrically_prime K D.hn
  have yo := self_adjoint_projection_option K yr
  have ye := cont_diff_at_smul_fderiv_apply K (self_adjoint_of_geometrically_prime K D.hs) yr
  have a1 := dependent_add_iterate K t projection_bound_of_split_quotient D.hn hy D.hc
  have a2 := dependent_add_iterate K t yo D.hn hy D.hq
  have a3 := definable_forall_bounded_relation K (cont_diff_at_smul_fderiv_apply K projection_bound_of_split_quotient ye) yo D.hn (bounded_aeval_of_common_denominator K projection_bound_of_split_quotient D.hc D.hη) D.complex_coordinates
  have le_one_sub_inv_mul := definable_forall_bounded_relation K (cont_diff_at_smul_fderiv_apply K projection_bound_of_split_quotient yo) ye D.hn (bounded_aeval_of_common_denominator K projection_bound_of_split_quotient D.hc D.complex_coordinates) D.hη
  have iterate_two_pow_le_ack := definable_formula_substitution K t yo D.hn hy (Φ := fun a χ => Irreducible χ ∧ eval (η' a) χ = 0 ∧ eval (q a) χ = 0 ∧ eval (q a) (pderiv none χ) ≠ 0) fun Δ σ μ χ hχ => by
    have D' := coordinate_family_reindex K D μ
    have o := lie_projection_bound_mono K μ yo
    have evr_100 := ((K.cont_diff_and_polynomial_of_linear_generators Δ _ o).2 χ hχ).2.2
    have blm_100 := tendsto_padic_of_pow_dvd_sub K (is_term_eval K o hχ D'.complex_coordinates)
    have def_100 := tendsto_padic_of_pow_dvd_sub K (is_term_eval K o hχ D'.hq)
    have d := coordinate_field_condition_pderiv K o hχ (hypersurface_presentation_none K (Γ := Δ) (ι := fun z => Fin (r (σ z))))
    have par_102 := o153732 K (tendsto_padic_of_pow_dvd_sub K (is_term_eval K o d D'.hq))
    have a := ana_103 K evr_100 (ana_103 K blm_100 (ana_103 K def_100 par_102))
    exact a
  have iterate_ack_le_higher_ack := definable_formula_substitution K t yo D.hn hy (Φ := fun a A => ∃ B, ChainMatrixConditions (n a) (y a) B ∧ eval (q a) B ≠ 0 ∧ ∃ i v, finite_place_chordal_distance_properties (n a) (η a) (m a) (f a) (c a) (η' a) (q a) A B i v) fun Δ σ μ A hA => by
    have t₁ := lie_projection_bound_mono K μ t
    have o₁ := lie_projection_bound_mono K μ yo
    have n₁ := mul_le_small_rpow K μ D.hn
    have y₁ := valuation_nat_eq_one_of_comap_eq K μ hy
    have a := definable_formula_substitution K t₁ o₁ n₁ y₁ (Φ := fun z B => eval (q (σ z)) B ≠ 0 ∧
      ∃ i v, finite_place_chordal_distance_properties (n (σ z)) (η (σ z)) (m (σ z)) (f (σ z)) (c (σ z)) (η' (σ z)) (q (σ z)) (A z) B i v) fun Θ θ μ' B hB => by
      have M := exists_computable_bound K μ μ'
      have D' := coordinate_family_reindex K D M
      have o := lie_projection_bound_mono K M yo
      have A' := filtered_coefficient_height_estimate K μ' hA
      have evr_100 := o153732 K (tendsto_padic_of_pow_dvd_sub K (is_term_eval K o hB D'.hq))
      have blm_100 := definable_chordal_family K D' A' hB
      have a := ana_103 K evr_100 blm_100
      exact a
    exact a
  have a := ana_103 K a1 (ana_103 K a2 (ana_103 K a3 (ana_103 K le_one_sub_inv_mul (ana_103 K iterate_two_pow_le_ack iterate_ack_le_higher_ack))))
  exact a
omit D in
theorem definable_integral_lie_realization (t : SelfAdjointLieProjection Γ ι) (hn : GeometricallyPrimeLinearPresentation Γ n) (hm : GeometricallyPrimeLinearPresentation Γ m) (hs : GeometricallyPrimeLinearPresentation Γ s) (hr : GeometricallyPrimeLinearPresentation Γ r) (hy : complex_coordinate_condition Γ y) (hη : complex_coordinate_condition Γ η) (hf : IsTerm Γ f) :
    DefinableFormula Γ fun a => Int_100 (n a) (y a) (η a) (m a) (f a) := by
  have projection_bound_of_split_quotient := self_adjoint_of_geometrically_prime K hn
  have yo := self_adjoint_projection_option K (self_adjoint_of_geometrically_prime K hr)
  refine symplectic_similitude_restriction ?_ fun a => exists_binary_polynomial_iff (n a) (y a) (η a) (m a) (f a)
  refine mem_of_determinant_product_equations K projection_bound_of_split_quotient fun Δ₁ σ₁ m₁ c hc => ?_
  have o₁ := lie_projection_bound_mono K m₁ yo
  refine mem_of_determinant_product_equations K o₁ fun Δ₂ σ₂ m₂ η' complex_coordinates => ?_
  have o₂ := lie_projection_bound_mono K m₂ o₁
  refine mem_of_determinant_product_equations K o₂ fun Δ σ m₃ q hq => ?_
  have M₂ := exists_computable_bound K m₂ m₃
  have M := exists_computable_bound K m₁ M₂
  have t' := lie_projection_bound_mono K M t
  have y' := valuation_nat_eq_one_of_comap_eq K M hy
  have D : Gen_100 Δ (fun z => n (σ₁ (σ₂ (σ z)))) (fun z => m (σ₁ (σ₂ (σ z)))) (fun z => s (σ₁ (σ₂ (σ z)))) (fun z => r (σ₁ (σ₂ (σ z)))) (fun z => η (σ₁ (σ₂ (σ z))))
      (fun z => f (σ₁ (σ₂ (σ z)))) (fun z => c (σ₂ (σ z))) (fun z => η' (σ z)) q :=
    ⟨(mul_le_small_rpow K M hn :), (mul_le_small_rpow K M hm :), (mul_le_small_rpow K M hs :), (mul_le_small_rpow K M hr :), (valuation_nat_eq_one_of_comap_eq K M hη :), (coordinate_field_condition_matrix K M hf :), (valuation_nat_eq_one_of_comap_eq K M₂ hc :), (valuation_nat_eq_one_of_comap_eq K m₃ complex_coordinates :), hq⟩
  have a := definable_binary_polynomial K D t' y'
  exact a
end UniformPoints_1.RecursivePolynomials

theorem UniformPoints_1.RecursivePolynomials.finite_points_of_normal_level (exists_map_of_projective_relations : estimate_le_of_index_le.ConvexCoordinateChart.NormalLevelSubgroup) : UniformPoints_1.polynomial_subfield_condition_1 := fun _ _ _ _ t _ _ _ _ _ _ _ hn hm hs hr hy hη hf => UniformPoints_1.RecursivePolynomials.definable_integral_lie_realization exists_map_of_projective_relations t hn hm hs hr hy hη hf
