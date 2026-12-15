import P.LeExpandedBoundOfLevelLe_M09462
import P.ArithmeticValuationConditionHolds_M06449
import P.FieldRangeLeOfRatiosGenerate_M63766
import P.ExistsUniformValuationBoundOfIsAlgebra_M02019
import P.NormKroneckerEqMul_M76228

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PolynomialMethods.analytic_germ_over
open MvPolynomial NumberFieldPolynomials_5 K K.ValuedSubfields_1
open AckermannBounds_1 (is_dependent_over_set_mono_1 dependent_sum_of_card_le_1 dependent_finset_prod_1 dependent_mul)
open scoped Classical
variable {R : ℕ} (b : ContainsSpecialLinear_1 R)
include b
theorem exists_bounded_integer_scaled_trace {E : Type} [Field E] [NumberField E] (p : PowerBasis ℚ E) (d : Module.finrank ℚ E ≤ R) (g : is_dependent_over_set R p.gen) {a : E} (h : is_dependent_over_set R a) (i) :
    ∃ y : ℤ, |y| ≤ A 5 R ∧ (y : ℂ) = (A 3 R).factorial * Algebra.trace ℚ E (a * p.basis i) := by
  have is_term_of_coordinate_selection : ∀ j, AckermannBounds_1.exists_uniform_valuation_bound_of_is_algebraic^[4] (A j R) ≤ A (j + 1) R := fun j => (AckermannBounds_1.special_linear_small_rank (exi_138 b)).trans_eq iterate_bound_succ.symm
  have a1 := dependent_finset_prod_1 (s := .range i) (f := fun _ => p.gen) ((Finset.card_range _).trans_le (i.2.le.trans (p.finrank.ge.trans d))) fun _ _ => g
  rw [Finset.prod_const, Finset.card_range, ← p.basis_eq_pow] at a1
  have a2 : is_dependent_over_set (A 2 R) (a * p.basis i) := is_dependent_over_set_mono_1 (dependent_mul (is_dependent_over_set_mono_1 h (polynomial_sum_range_bound le_rfl)) (is_dependent_over_set_mono_1 a1 (is_term_of_coordinate_selection 0)) (algebraic_relation_of_cofinite_specializations b (by norm_num))) (is_term_of_coordinate_selection 1)
  have a3 : is_dependent_over_set (A 3 R) (∑ ι : E →ₐ[ℚ] ℂ, ι (a * p.basis i)) :=
    is_dependent_over_set_mono_1 (dependent_sum_of_card_le_1 (polynomial_sum_range_bound ((AlgHom.card ℚ E ℂ).trans_le d)) fun (ι : E →ₐ[ℚ] ℂ) _ => dependent_map ι.toRingHom a2) (is_term_of_coordinate_selection 2)
  obtain ⟨u, v⟩ := (arithmetic_valuation_condition_holds _ _ a3).2.2.2.2.2.2 (Algebra.trace ℚ E (a * p.basis i)) (trace_eq_sum_embeddings (K := ℚ) ℂ (x := a * p.basis i)).symm
  generalize Algebra.trace ℚ E (a * p.basis i) = x at u v
  obtain ⟨w, r⟩ := Nat.dvd_factorial x.pos u
  refine ⟨w * x.num, ?_, by rw [r, Int.cast_mul, ← Rat.cast_intCast x.num, ← Rat.den_mul_eq_num]; push_cast; ring⟩
  rw [abs_mul, Nat.abs_cast]
  exact (mul_le_mul_of_nonneg_left v w.cast_nonneg).trans ((Nat.cast_mul _ _).ge.trans (Int.ofNat_le.2
    (exists_bounded_conjugate_cocharacter b ((Nat.le_of_dvd (Nat.factorial_pos _) (Dvd.intro_left _ r.symm)).trans (trace_mul_nilpotent_eq_zero b le_rfl)) (up le_rfl))))
theorem gen (id : minimal_prime_count_and_generator_bounds) (fl : power_series_valuation_hypothesis) {σ B L : Type} [Fintype σ] [CommRing B] [IsDomain B] [CharZero B] {ρ : σ → B} (n : Fintype.card σ ≤ R)
    (s : Subring.closure (Set.range ρ) = ⊤) (d : bounded_automorphy_condition R fun ξ : σ → ℂ => ∃ x : B →+* ℂ, ξ = x ∘ ρ) [CommRing L] [Algebra ℂ L] (ξ : σ → L)
    (h : ∀ P ∈ {P : MvPolynomial σ ℤ | PolynomialExpressionBound (A 15 R) P ∧ aeval ρ P = 0}, aeval ξ P = 0) :
    ∃ x : B →+* L, ∀ P : MvPolynomial σ ℤ, x (aeval ρ P) = aeval ξ P := by
  have e := ((id Unit σ R (fun a => ∃ x : B →+* ℂ, a.2 = x ∘ ρ) () b (Nat.zero_le R) n fun _ _ _ _ q => d _ _ _ _ (AckermannBounds_1.equiv_snd_1 q)).2 _
    (.inl rfl)).2 fun j => j.elim
  refine (field_range_le_of_ratios_generate s).2 ξ fun P z => (aeval_map_algebraMap ℂ ξ P).symm.trans ((e.le.trans ((Ideal.span_le (I := RingHom.ker (aeval (R := ℂ) ξ))).2 ?_))
    (show map (algebraMap ℤ ℂ) P ∈ _ by rintro _ ⟨x, rfl⟩; rw [aeval_map_algebraMap, measure_estimate_of_continuous_graph, z, map_zero]))
  rintro g ⟨g1, g2⟩
  obtain ⟨-, -, ζ, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le, -, four_tuple_coordinates⟩ := fl _ {z | is_dependent_over_set (A 9 R) z} (exi_138 b) fun _ h => h
  have m : ∀ a, g.coeff a ∈ IntermediateField.adjoin ℚ {ζ} := fun a => unit_equation_ratio_height_le.ge (IntermediateField.subset_adjoin ℚ _ (g2.2 a))
  rw [← unit_equation_ratio_height_le] at four_tuple_coordinates
  let p := IntermediateField.adjoin.powerBasis (determinant_product_equations_of_fintype.tower_top (A := ℚ))
  haveI := p.finite
  haveI : NumberField (IntermediateField.adjoin ℚ {ζ}) := {}
  choose y mixed_anticommutator_eq_scaled_delta y2 using fun i a => exists_bounded_integer_scaled_trace (exi_138 (exi_138 b)) p four_tuple_coordinates.1 (dependent_of_injective_map (algebraMap _ ℂ) map_zeta_ratio_inv_action) (a := ⟨_, m a⟩)
    (dependent_of_injective_map (algebraMap _ ℂ) (is_dependent_over_set_mono_1 (g2.2 a) (polynomial_sum_range_bound le_rfl))) i
  have frame_residual : ∀ i a, (∑ a ∈ g.support, monomial a (y i a)).coeff a = y i a := fun i a => by
    simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq']
    split_ifs with c
    exacts [rfl, Int.cast_injective (α := ℂ) (by
      rw [y2, show (⟨_, m a⟩ : IntermediateField.adjoin ℚ {ζ}) = 0 from Subtype.ext (notMem_support_iff.1 c)]; simp)]
  obtain ⟨t1, t2⟩ := fraction_field_evaluation s p.basis m (fun x => g1 _ ⟨x, rfl⟩) (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) fun i a =>
    (congrArg _ (frame_residual i a)).trans (y2 i a)
  refine Set.mem_of_eq_of_mem t2 (sum_mem fun i _ => (map_smul _ _ _).trans (smul_eq_zero_of_right _ ((aeval_map_algebraMap ℂ ξ _).trans
    (h _ ⟨⟨totalDegree_finsetSum_le fun a c => (totalDegree_monomial_le _ _).trans ((le_totalDegree c).trans (up g2.1)), fun a => ?_⟩, t1 i⟩))))
  rw [frame_residual, show A 15 R = A 5 (A 1 (A 9 R)) by rw [iterate_bound_add, iterate_bound_add]]
  exact mixed_anticommutator_eq_scaled_delta i a

end PolynomialMethods.analytic_germ_over
