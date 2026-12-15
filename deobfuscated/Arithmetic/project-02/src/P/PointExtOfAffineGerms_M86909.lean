import P.ModelLiftingPrinciples_M45104
import P.InterpolationOfCodimension_M09759
import P.ExistsBihomogeneousCoordinates_M70605

noncomputable section

open Set Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.PolynomialSpecialization_7
open Genus_1 (FixedPairDecomposition)
open ArithmeticProducts (ProperFlatModel shift relative_characters)

private def pair_component {g : ℕ} (C : FixedPairDecomposition ℂ g) (j : ℕ) : C.ring := ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩

private theorem rank_quotient_equalizer {A : Type} [CommRing A] [Algebra ℂ A] {x x' : A →ₐ[ℂ] ℂ}
    (h : x ≠ x') : Module.rank ℂ (A ⧸ Subalgebra.toSubmodule (AlgHom.equalizer x x')) = (1 : ℕ) := by
  have exists_det_difference_representation : Subalgebra.toSubmodule (AlgHom.equalizer x x') =
      LinearMap.ker (x.toLinearMap - x'.toLinearMap) := by
    ext y
    simp [sub_eq_zero]
  have eva_108 : x.toLinearMap - x'.toLinearMap ≠ 0 := fun e =>
    h (AlgHom.toLinearMap_injective (sub_eq_zero.1 e))
  rw [exists_det_difference_representation, (LinearMap.quotKerEquivOfSurjective _ (LinearMap.surjective eva_108)).rank_eq]
  simp

private theorem point_ext_of_affine_germs (cl : ArithmeticProducts.Bou_101) (admissible_polynomial_family_estimate : ArithmeticProducts.differential_field_hypothesis) {g k : ℕ} {C : FixedPairDecomposition ℂ g}
    (hC : C.theta_value_entry_nonvanishing) (hk : 2 * g + 2 ≤ k) {x x' : C.ring →ₐ[ℂ] ℂ}
    (h : ∀ j : Fin k, x (pair_component C j) = x' (pair_component C j)) : x = x' := by
  by_contra eva_108
  refine eva_108 (AlgHom.ext fun y => ?_)
  obtain ⟨y', hy', a, e⟩ := ArithmeticProducts.interpolation_of_codimension cl admissible_polynomial_family_estimate hC _ (rank_quotient_equalizer eva_108) (k := k)
    (by omega) (by omega) y
  have e' : y = y' + ∑ j, a j • pair_component C j := Subtype.ext (by
    simpa only [Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, ArithmeticProducts.coe_smul_1, pair_component] using e)
  simp only [e', map_add, map_sum, map_smul, h, (AlgHom.mem_equalizer _ _ _).1 hy']

private def pair_difference_polynomial {g : ℕ} (C : FixedPairDecomposition ℂ g) (k : ℕ) (x x' : C.ring →ₐ[ℂ] ℂ) : MvPolynomial (Fin k) ℂ :=
  MvPolynomial.C (x (pair_component C k) - x' (pair_component C k)) +
    ∑ j : Fin k, MvPolynomial.C (x (pair_component C j) - x' (pair_component C j)) * MvPolynomial.X j

private theorem shift_difference_expansion {g k : ℕ} {C : FixedPairDecomposition ℂ g} (x x' : C.ring →ₐ[ℂ] ℂ) (a : Fin k → ℂ) :
    MvPolynomial.eval a (pair_difference_polynomial C k x x') = x (pair_component C k) - x' (pair_component C k) +
      ∑ j : Fin k, (x (pair_component C j) - x' (pair_component C j)) * a j := by
  simp only [pair_difference_polynomial, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]

private theorem gap_basis_separates_points (cl : ArithmeticProducts.Bou_101) (admissible_polynomial_family_estimate : ArithmeticProducts.differential_field_hypothesis) {g k : ℕ} {C : FixedPairDecomposition ℂ g}
    (hC : C.theta_value_entry_nonvanishing) (hk : 2 * g + 2 ≤ k) {x x' : C.ring →ₐ[ℂ] ℂ} (h : x ≠ x') :
    pair_difference_polynomial C k x x' ≠ 0 := fun e =>
  h (point_ext_of_affine_germs cl admissible_polynomial_family_estimate hC hk fun j => by
    have h0 := shift_difference_expansion x x' (0 : Fin k → ℂ)
    have h1 := shift_difference_expansion x x' (Pi.single j 1 : Fin k → ℂ)
    rw [e, map_zero] at h0 h1
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h0
    exact sub_eq_zero.1 (Eq.symm (by simpa [← h0, Pi.single_apply] using h1)))

theorem exists_separating_transcendental : intermediate_field_derivation_condition_3 := by
  classical
  intro e g k C hC hk
  refine ⟨fun x x' h => point_ext_of_affine_germs e.bounded_height_interpolation e.field_differential_condition hC hk fun j => h j _ rfl, fun B Z hB int_109 => ?_⟩
  have hfin : (relative_characters C.ring B ∪ Z).Finite :=
    (ArithmeticProducts.finite_relative_characters e.field_differential_condition e.finite_coordinate_condition_8 e.differential_condition_2 (e.field_differential_condition.1 g C hC) hB).union int_109
  refine ⟨∏ p ∈ hfin.toFinset.offDiag, pair_difference_polynomial C k p.1 p.2, Finset.prod_ne_zero_iff.2 fun p hp =>
    gap_basis_separates_points e.bounded_height_interpolation e.field_differential_condition hC hk (Finset.mem_offDiag.1 hp).2.2,
    fun a φ hQ hφ x hx x' hx' hxx => ?_⟩
  by_contra eva_108
  rw [map_prod] at hQ
  refine Finset.prod_ne_zero_iff.1 hQ (x, x')
    (Finset.mem_offDiag.2 ⟨hfin.mem_toFinset.2 hx, hfin.mem_toFinset.2 hx', eva_108⟩) ?_
  have e' : φ = pair_component C k + ∑ j, a j • pair_component C j := Subtype.ext (by
    simpa only [Subalgebra.coe_add, AddSubmonoidClass.coe_finsetSum, ArithmeticProducts.coe_smul_1, pair_component, shift]
      using hφ)
  simp only [e', map_add, map_sum, map_smul, smul_eq_mul] at hxx
  simp only [shift_difference_expansion, mul_comm _ (a _), mul_sub, Finset.sum_sub_distrib]
  linear_combination hxx

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.PolynomialSpecialization_7
