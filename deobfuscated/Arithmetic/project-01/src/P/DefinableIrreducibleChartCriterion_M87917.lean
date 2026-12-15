import P.BinaryPolynomial_M91307
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace UniformPoints_1.RecursivePolynomials
open MvPolynomial estimate_le_of_index_le.ConvexCoordinateChart SmoothHypersurfaces_1.EffectiveForm_1.PolynomialSpecialization_22
open SmoothHypersurfaces_1.EffectiveForm_1 (bounded_family_relation NaturalScalarFamilyCondition IndependentTriple LocalPeriodChart AuxiliaryPolynomialBounds exists_section_derivative_matrix exi_138)

theorem lattice_condition_mul_vec_iff {σ : Type} (A : MvPolynomial σ ℂ) : (¬ ∀ x, eval x A = 0) ↔ A ≠ 0 :=
  not_congr ⟨fun h => MvPolynomial.funext fun x => (h x).trans (map_zero _).symm, fun h x => by rw [h, map_zero]⟩

variable {Γ : BoundedCoefficientFamily} {n m C N s r u : Γ.α → ℕ} {κ : ∀ a, Fin (C a) → ℂ} {e : Γ.α → ℕ → ℂ} {ξ : ∀ a, Fin (N a) → ℂ} {η : ∀ a, Fin (s a) ⊕ Fin (r a) → ℂ}
  {f : ∀ a, Option (Fin (r a)) → ℂ} (K : estimate_le_of_index_le.ConvexCoordinateChart.NormalLevelSubgroup)
include K
theorem prime_presentation_pair (h : GeometricallyPrimeLinearPresentation Γ n) (h' : GeometricallyPrimeLinearPresentation Γ u) : GeometricallyPrimeLinearPresentation Γ fun a => (n a).pair (u a) := (K.num.1 Γ n u h h').1 Nat.pair Primrec₂.natPair
theorem definable_bounded_forall_1 (hn : GeometricallyPrimeLinearPresentation Γ n) {Φ : Γ.α → ℕ → Prop} (h : ∀ Δ σ, DifferentialLieComparison Γ Δ σ → ∀ i, GeometricallyPrimeLinearPresentation Δ i → DefinableFormula Δ fun z => Φ (σ z) (i z)) : DefinableFormula Γ fun a => ∀ i < n a, Φ a i := by
  refine symplectic_similitude_restriction (o153732 K (exists_scale_matrix_representation K hn (Φ := fun a i => i + 1 ≤ n a ∧ ¬ Φ a i) fun Δ σ μ i hi => ?_))
    fun _ => ⟨fun H i l => by_contra fun z => H ⟨i, l.le, l, z⟩, fun H ⟨i, _, l, z⟩ => z (H i l)⟩
  have n₁ := mul_le_small_rpow K μ hn
  have a1 := le K (succ_le_mul_of_two_le hi) n₁
  have a2 := o153732 K (h Δ σ μ i hi)
  exact (ana_103 K a1 a2 :)
theorem complex_coordinate_precompose (he : complex_coordinate_condition Γ e) : complex_coordinate_condition Γ fun a => pre (e a) (n a) :=
  coordinate_condition_of_terms K (x := fun a => pre (e a) (n a)) fun Δ σ μ i hi => by
    have i' : GeometricallyPrimeLinearPresentation Δ fun z => (i z).1 := (presentation_iff_geometry_fst K (n := fun z => n (σ z))).1 hi
    have a := is_term_of_hypersurface K (ι := fun _ => ℕ) μ he i'
    exact a
theorem definable_ratio_coordinates (hC : GeometricallyPrimeLinearPresentation Γ C) (hκ : complex_coordinate_condition Γ κ) (he : complex_coordinate_condition Γ e) (hu : GeometricallyPrimeLinearPresentation Γ u) : complex_coordinate_condition Γ fun a => field_range_le_of_ratios_generate (N a) (κ a) (e a) (u a) := by
  have y := self_adjoint_of_geometrically_prime K hC
  refine coordinate_condition_of_terms K (x := fun a => field_range_le_of_ratios_generate (N a) (κ a) (e a) (u a)) fun Δ σ μ j hj => ?_
  have y₁ := lie_projection_bound_mono K μ y
  have j' : GeometricallyPrimeLinearPresentation Δ fun z => (j z).1 := (presentation_iff_geometry_fst K (n := fun z => N (σ z))).1 hj
  have u₁ := mul_le_small_rpow K μ hu
  have w := prime_presentation_pair K u₁ j'
  refine is_term_finite_sum K y₁ (Φ := fun z l => κ (σ z) l * e (σ z) (((u (σ z)).pair (j z)).pair l)) fun Θ θ μ' l hl => ?_
  have M := exists_computable_bound K μ μ'
  have l' : GeometricallyPrimeLinearPresentation Θ fun z => (l z).1 := (presentation_iff_geometry_fst K (n := fun z => C (σ (θ z)))).1 hl
  have w₂ := mul_le_small_rpow K μ' w
  have w₃ := prime_presentation_pair K w₂ l'
  have evr_100 := is_term_of_hypersurface K M hκ hl
  have blm_100 := is_term_of_hypersurface K (ι := fun _ => ℕ) M he w₃
  exact (is_term_mul K evr_100 blm_100 :)
theorem definable_irreducible_chart_criterion (hm : GeometricallyPrimeLinearPresentation Γ m) (hC : GeometricallyPrimeLinearPresentation Γ C) (hN : GeometricallyPrimeLinearPresentation Γ N) (hs : GeometricallyPrimeLinearPresentation Γ s) (hr : GeometricallyPrimeLinearPresentation Γ r) (hκ : complex_coordinate_condition Γ κ) (hξ : complex_coordinate_condition Γ ξ) (hη : complex_coordinate_condition Γ η) (hf : complex_coordinate_condition Γ f) :
    DefinableFormula Γ fun a => IrreducibleChartCriterion (m a) (κ a) (ξ a) (η a) (f a) := by
  have y_eq_b_and_c := self_adjoint_of_geometrically_prime K hC
  have computable_growth_bound := self_adjoint_of_geometrically_prime K hN
  have yr := self_adjoint_of_geometrically_prime K hr
  have ye := cont_diff_at_smul_fderiv_apply K (self_adjoint_of_geometrically_prime K hs) yr
  have a1 := o153732 K (tendsto_padic_of_pow_dvd_sub K (is_term_apply K hf (hypersurface_presentation_none K (Γ := Γ) (ι := fun a => Fin (r a)))))
  have a2 := dependent_add_iterate K (cont_diff_at_smul_fderiv_apply K y_eq_b_and_c yr) ye hC (bounded_aeval_of_common_denominator K y_eq_b_and_c hκ (exists_bounded_monomial_representation K hη)) hη
  have a3 := definable_forall_bounded_relation K (cont_diff_at_smul_fderiv_apply K y_eq_b_and_c computable_growth_bound) ye hC (bounded_aeval_of_common_denominator K y_eq_b_and_c hκ hξ) hη
  have le_one_sub_inv_mul := definable_forall_bounded_relation K (cont_diff_at_smul_fderiv_apply K y_eq_b_and_c ye) (self_adjoint_projection_option K yr) hC (bounded_aeval_of_common_denominator K y_eq_b_and_c hκ hη) hf
  have iterate_two_pow_le_ack := symplectic_similitude_restriction (ana_103 K a2 a3) fun _ => forall_and.symm
  have a := ana_103 K (definable_positive K hr) (ana_103 K (definable_positive K hm) (ana_103 K a1 (ana_103 K iterate_two_pow_le_ack le_one_sub_inv_mul)))
  exact a
theorem definable_branched_fiber {R : ℕ → ℕ → ℕ} (hR : Primrec₂ R) (hn : GeometricallyPrimeLinearPresentation Γ n) (he : complex_coordinate_condition Γ e) : DefinableFormula Γ fun a => ∃ b ≤ n a, R (n a) b ≠ 0 ∧ BranchedFiberData (R (n a) b - 1) b (n a) (pre (e a) (n a)) := by
  have y := self_adjoint_of_geometrically_prime K hn
  have p := complex_coordinate_precompose K (n := n) he
  refine exists_scale_matrix_representation K hn fun Δ σ μ b hb => ?_
  have y₁ := lie_projection_bound_mono K μ y
  have n₁ := mul_le_small_rpow K μ hn
  have p₁ := valuation_nat_eq_one_of_comap_eq K μ p
  have v : GeometricallyPrimeLinearPresentation Δ fun z => R (n (σ z)) (b z) := (K.num.1 Δ _ _ n₁ hb).1 R hR
  have w : GeometricallyPrimeLinearPresentation Δ fun z => R (n (σ z)) (b z) - 1 := (K.num.1 Δ _ _ v (algebraic_relation_of_cofinite_specializations 1)).1 _ Primrec.nat_sub
  have a1 := o153732 K (definable_hypersurface_equality K (ι := fun _ => ℕ) v (algebraic_relation_of_cofinite_specializations 0))
  have a2 := definable_branched_fiber_data K y₁ w hb n₁ p₁
  exact (ana_103 K a1 a2 :)
section
variable {ι : Γ.α → Type} [∀ a, period_endomorphism_algebra (ι a)] [∀ a, Fintype (ι a)] (t : SelfAdjointLieProjection Γ ι) (hn : GeometricallyPrimeLinearPresentation Γ n) {y : ∀ a, ι a → ℂ} (hy : complex_coordinate_condition Γ y)
include t hn hy
theorem exists_vanishing_chart_polynomial (hr : GeometricallyPrimeLinearPresentation Γ r) (hf : complex_coordinate_condition Γ f) : DefinableFormula Γ fun a => ∃ A ≠ 0, ChainMatrixConditions (n a) (y a) A ∧ eval (fun i => f a (some i) / f a none) A = 0 := by
  have yr := self_adjoint_of_geometrically_prime K hr
  have d := is_term_apply K hf (hypersurface_presentation_none K (Γ := Γ) (ι := fun a => Fin (r a)))
  have v : complex_coordinate_condition Γ fun a (i : Fin (r a)) => f a (some i) / f a none :=
    coordinate_condition_of_terms K (x := fun a (i : Fin (r a)) => f a (some i) / f a none) fun Δ σ μ i hi => by
      have j := hypersurface_presentation_some K hi
      have evr_100 := is_term_of_hypersurface K μ hf j
      have blm_100 := coordinate_field_condition_matrix K μ d
      exact (is_term_div K evr_100 blm_100 :)
  refine symplectic_similitude_restriction (definable_formula_substitution K t yr hn hy (Φ := fun a A => (¬ ∀ x, eval x A = 0) ∧ eval (fun i => f a (some i) / f a none) A = 0) fun Δ σ μ A hA => ?_)
    fun _ => exists_congr fun A => ⟨fun h => ⟨(lattice_condition_mul_vec_iff A).1 h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, (lattice_condition_mul_vec_iff A).2 h.1, h.2.2⟩⟩
  have y₁ := lie_projection_bound_mono K μ yr
  have v₁ := valuation_nat_eq_one_of_comap_eq K μ v
  have a1 : DefinableFormula Δ fun z => ∀ x, eval x (A z) = 0 :=
    definable_forall_complex_coordinates K y₁ (Φ := fun z x => eval x (A z) = 0) fun Θ θ μ' x hx => by
      have y₂ := lie_projection_bound_mono K μ' y₁
      have A₂ := filtered_coefficient_height_estimate K μ' hA
      have b := is_term_eval K y₂ A₂ hx
      exact (tendsto_padic_of_pow_dvd_sub K b :)
  have a2 := tendsto_padic_of_pow_dvd_sub K (is_term_eval K y₁ hA v₁)
  exact (ana_103 K (o153732 K a1) a2 :)
theorem exists_integral_lie_realization (hm : GeometricallyPrimeLinearPresentation Γ m) (hs : GeometricallyPrimeLinearPresentation Γ s) (hr : GeometricallyPrimeLinearPresentation Γ r) (hη : complex_coordinate_condition Γ η) (hf : complex_coordinate_condition Γ f) : DefinableFormula Γ fun a => ∃ o, Int_100 (n a) (y a) (η a) (m a) (f a o) := by
  have yo := self_adjoint_projection_option K (self_adjoint_of_geometrically_prime K hr)
  refine definable_exists K yo (Φ := fun a o => Int_100 (n a) (y a) (η a) (m a) (f a o)) fun Δ σ μ o ho => ?_
  have t₁ := lie_projection_bound_mono K μ t
  have n₁ := mul_le_small_rpow K μ hn
  have m₁ := mul_le_small_rpow K μ hm
  have s₁ := mul_le_small_rpow K μ hs
  have r₁ := mul_le_small_rpow K μ hr
  have y₁ := valuation_nat_eq_one_of_comap_eq K μ hy
  have η₁ := valuation_nat_eq_one_of_comap_eq K μ hη
  have f₁ := is_term_of_hypersurface K μ hf ho
  have a := definable_integral_lie_realization K t₁ n₁ m₁ s₁ r₁ y₁ η₁ f₁
  exact a
theorem definable_polynomial_nonvanishing (hC : GeometricallyPrimeLinearPresentation Γ C) (hN : GeometricallyPrimeLinearPresentation Γ N) (hκ : complex_coordinate_condition Γ κ) (he : complex_coordinate_condition Γ e) (hξ : complex_coordinate_condition Γ ξ) : DefinableFormula Γ fun a => ∃ P, ChainMatrixConditions (n a) (y a) P ∧
    ((eval (ξ a) P = 0 ∧ ∃ i ≤ n a, eval (field_range_le_of_ratios_generate (N a) (κ a) (e a) i) P ≠ 0) ∨ eval (ξ a) P ≠ 0 ∧ ∀ i < (N a + 2) ^ (n a + 1), eval (field_range_le_of_ratios_generate (N a) (κ a) (e a) i) P = 0) := by
  have computable_growth_bound := self_adjoint_of_geometrically_prime K hN
  have b : GeometricallyPrimeLinearPresentation Γ fun a => (N a + 2) ^ (n a + 1) := (pow_mem_of_dvd_pow K (prime_presentation_add K hN (algebraic_relation_of_cofinite_specializations 2)) (succ_le_mul_of_two_le hn) :)
  refine definable_formula_substitution K t computable_growth_bound hn hy fun Δ σ μ P hP => ?_
  have y₁ := lie_projection_bound_mono K μ computable_growth_bound
  have n₁ := mul_le_small_rpow K μ hn
  have b₁ := mul_le_small_rpow K μ b
  have ξ₁ := valuation_nat_eq_one_of_comap_eq K μ hξ
  have a1 := tendsto_padic_of_pow_dvd_sub K (is_term_eval K y₁ hP ξ₁)
  have w : ∀ Θ θ, DifferentialLieComparison Δ Θ θ → ∀ i, GeometricallyPrimeLinearPresentation Θ i → DefinableFormula Θ fun z => eval (field_range_le_of_ratios_generate (N (σ (θ z))) (κ (σ (θ z))) (e (σ (θ z))) (i z)) (P (θ z)) = 0 := fun Θ θ μ' i hi => by
    have M := exists_computable_bound K μ μ'
    have y₂ := lie_projection_bound_mono K M computable_growth_bound
    have C₂ := mul_le_small_rpow K M hC
    have κ₂ := valuation_nat_eq_one_of_comap_eq K M hκ
    have e₂ := valuation_nat_eq_one_of_comap_eq K (ι := fun _ => ℕ) M he
    have P₂ := filtered_coefficient_height_estimate K μ' hP
    have x := definable_ratio_coordinates K (N := fun z => N (σ (θ z))) C₂ κ₂ e₂ hi
    have v := is_term_eval K y₂ P₂ x
    exact (tendsto_padic_of_pow_dvd_sub K v :)
  have a2 := exists_scale_matrix_representation K n₁ (Φ := fun z i => eval (field_range_le_of_ratios_generate (N (σ z)) (κ (σ z)) (e (σ z)) i) (P z) ≠ 0) fun Θ θ μ' i hi => o153732 K (w Θ θ μ' i hi)
  have a3 := definable_bounded_forall_1 K b₁ (Φ := fun z i => eval (field_range_le_of_ratios_generate (N (σ z)) (κ (σ z)) (e (σ z)) i) (P z) = 0) w
  have a := definable_formula_or K (ana_103 K a1 a2) (ana_103 K (o153732 K a1) a3)
  exact a
end
end UniformPoints_1.RecursivePolynomials

open SmoothHypersurfaces_1.EffectiveForm_1.PolynomialSpecialization_22 UniformPoints_1.RecursivePolynomials in
theorem UniformPoints_1.RecursivePolynomials.uniform_points_of_normal_level (exists_map_of_projective_relations : estimate_le_of_index_le.ConvexCoordinateChart.NormalLevelSubgroup) : UniformPoints_1.lattice_spanning_of_definable_chart := by
  intro Γ R n m C N s r κ e ξ η f hR hn hm hC hN hs hr hκ he hξ hη hf
  have y_eq_b_and_c := self_adjoint_of_geometrically_prime exists_map_of_projective_relations hC
  have t := cont_diff_at_smul_fderiv_apply exists_map_of_projective_relations y_eq_b_and_c (self_adjoint_of_geometrically_prime exists_map_of_projective_relations hn)
  have y := bounded_aeval_of_common_denominator exists_map_of_projective_relations y_eq_b_and_c hκ (complex_coordinate_precompose exists_map_of_projective_relations (n := n) he)
  have a0 := definable_irreducible_chart_criterion exists_map_of_projective_relations hm hC hN hs hr hκ hξ hη hf
  have a1 := exists_vanishing_chart_polynomial exists_map_of_projective_relations t hn y hr hf
  have a2 := exists_integral_lie_realization exists_map_of_projective_relations t hn y hm hs hr hη hf
  have a3 := definable_polynomial_nonvanishing exists_map_of_projective_relations t hn y hC hN hκ he hξ
  have le_one_sub_inv_mul := definable_branched_fiber exists_map_of_projective_relations hR hn he
  have a := res_100 exists_map_of_projective_relations a0 (definable_formula_or exists_map_of_projective_relations a1 (definable_formula_or exists_map_of_projective_relations a2 (definable_formula_or exists_map_of_projective_relations a3 le_one_sub_inv_mul)))
  exact a
