import Mathlib
import P.WittCoordinateLift_M28223
import P.ValuationPowDegreeLeOfTotalDegreeLe_M62824
import P.IntegralMatrixWitness_M45796
import P.EvalEqZeroOfAevalEqZeroOfIndep_M81519
import P.BoundedCoefficientFamily_M44476
import P.ExistsIntegralAdjointSeparator_M11158
import P.NumberFieldLocalConditionHolds_M68368
import P.ExtendFiveTupleEq_M85954

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.F.WeierstrassArithmetic_2

open residue_matrix_condition_6 residue_matrix_condition_6.F residue_matrix_condition_6.G Polynomial WeierstrassCurve.Affine

theorem field_property_1 : weierstrass_reduction_condition_16 := by
  intro characteristic_locus h_arg_11088 _ _ _ _ _ _ φ l m hm C _
  have hm0 : ∀ P, m P = 0 → P = 0 := by
    intro P hP
    cases P with
    | zero => rfl
    | some x y h =>
      obtain ⟨h', e⟩ := hm x y h
      rw [e] at hP
      exact absurd hP (Point.some_ne_zero _)
  have hinj : Function.Injective m := (injective_iff_map_eq_zero m).2 hm0
  have hxc : ∀ P, definable_exists_of_reindexing (m P) = φ (definable_exists_of_reindexing P) := by
    intro P
    cases P with
    | zero =>
      have : m Point.zero = 0 := map_zero m
      rw [this]
      exact (map_zero φ).symm
    | some x y h =>
      obtain ⟨h', e⟩ := hm x y h
      rw [e]
      rfl
  have h_loc_4613 : marked_points (φ l) (C.map m) = m '' marked_points l C := by
    have h0 : marked_points (φ l) (C.map m) = ((C.map m : AddSubgroup _) : Set _) \ {0} := rfl
    rw [h0, AddSubgroup.coe_map, Set.image_sdiff hinj, Set.image_singleton, map_zero]
  have hfin : (marked_points l C).Finite := (Set.toFinite (C : Set _)).subset Set.sdiff_subset
  have hsum : ∀ (g : characteristic_locus → characteristic_locus) (g' : h_arg_11088 → h_arg_11088), (∀ x, g' (φ x) = φ (g x)) →
      ∑ᶠ T ∈ marked_points (φ l) (C.map m), g' (definable_exists_of_reindexing T) = φ (∑ᶠ T ∈ marked_points l C, g (definable_exists_of_reindexing T)) := by
    intro g g' hg
    rw [h_loc_4613, finsum_mem_image hinj.injOn]
    have := φ.toAddMonoidHom.map_finsum_mem (fun T => g (definable_exists_of_reindexing T)) hfin
    refine Eq.trans ?_ this.symm
    exact finsum_mem_congr rfl (fun T _ => by rw [hxc, hg]; rfl)
  have h_loc_11950 : valuation_pow_degree_le_of_total_degree_le (φ l) (C.map m) = valuation_pow_degree_le_of_total_degree_le l C :=
    Nat.card_congr (C.equivMapOfInjective m hinj).toEquiv.symm
  have h_loc_23202 : ((valuation_pow_degree_le_of_total_degree_le (φ l) (C.map m) : ℕ) : h_arg_11088) = φ (valuation_pow_degree_le_of_total_degree_le l C : characteristic_locus) := by rw [h_loc_11950, map_natCast]
  have hf : f (φ l) = (f l).map φ := by simp [f]
  have hfe : ∀ x, (f (φ l)).eval (φ x) = φ ((f l).eval x) := by
    intro x; rw [hf, eval_map, eval₂_at_apply]
  have hfd : ∀ x, (derivative (f (φ l))).eval (φ x) = φ ((derivative (f l)).eval x) := by
    intro x; rw [hf, derivative_map, eval_map, eval₂_at_apply]
  have polynomial_differentiation : exists_adjoin_generator_smul_sq (φ l) = φ (exists_adjoin_generator_smul_sq l) := by simp [exists_adjoin_generator_smul_sq]
  have hsx : variable_degree_and_coeff_le (φ l) (C.map m) = φ (variable_degree_and_coeff_le l C) := by
    unfold variable_degree_and_coeff_le; exact hsum (fun x => x) (fun x => x) (fun _ => rfl)
  have mem_base_of_mem_dvr_localizations : affine_height_le_of_pullback_vanishes (φ l) (C.map m) = φ (affine_height_le_of_pullback_vanishes l C) := by
    unfold affine_height_le_of_pullback_vanishes
    exact hsum (fun x => (derivative (f l)).eval x) (fun x => (derivative (f (φ l))).eval x) hfd
  have height_pair_one : homogeneous_quotient_span_eq_iff (φ l) (C.map m) = φ (homogeneous_quotient_span_eq_iff l C) := by
    unfold homogeneous_quotient_span_eq_iff
    exact hsum (fun x => 2 * (f l).eval x + x * (derivative (f l)).eval x)
      (fun x => 2 * (f (φ l)).eval x + x * (derivative (f (φ l))).eval x)
      (fun x => by rw [map_add, map_mul, map_mul, hfe, hfd, map_ofNat])
  refine ⟨⟨h_loc_11950, ?_, ?_, ?_⟩, hsx, mem_base_of_mem_dvr_localizations, height_pair_one, by simp [g, mem_base_of_mem_dvr_localizations, height_pair_one, polynomial_differentiation, map_ofNat, Polynomial.map_ofNat]⟩
  · intro i
    fin_cases i
    · simp [has_deriv_at_matrix_subst]
    · simp [has_deriv_at_matrix_subst, a, map_ofNat]
    · simp [has_deriv_at_matrix_subst, P, p, hsx, h_loc_23202, polynomial_differentiation, map_ofNat]
    · simp [has_deriv_at_matrix_subst, Q, mem_base_of_mem_dvr_localizations, h_loc_23202, polynomial_differentiation, map_ofNat]
    · simp [has_deriv_at_matrix_subst, R, mem_base_of_mem_dvr_localizations, height_pair_one, h_loc_23202, polynomial_differentiation, map_ofNat]
  · unfold polynomial_ideal_point_set_condition
    rw [h_loc_4613, finprod_mem_image hinj.injOn]
    have := (Polynomial.mapRingHom φ).toMonoidHom.map_finprod_mem (fun T => X - Polynomial.C (definable_exists_of_reindexing T)) hfin
    refine Eq.trans ?_ this.symm
    exact finprod_mem_congr rfl (fun T _ => by rw [hxc]; simp)
  · unfold V.recursive_weight_bound
    rw [h_loc_4613, finprod_mem_image hinj.injOn, map_mul]
    congr 1
    have := φ.toMonoidHom.map_finprod_mem (fun T => l / definable_exists_of_reindexing T ^ 2) hfin
    refine Eq.trans ?_ this.symm
    exact finprod_mem_congr rfl (fun T _ => by rw [hxc]; simp)


open Polynomial in
theorem weierstrass_number_field_condition_16 : weierstrass_integrality_condition := by
  intro K _ _ W
  have hsplit : ((W.twoTorsionPolynomial.toPoly).map (algebraMap K (AlgebraicClosure K))).Splits :=
    IsAlgClosed.splits _
  have : Fact ((W.twoTorsionPolynomial.toPoly).map (algebraMap K (AlgebraicClosure K))).Splits := ⟨hsplit⟩
  have : (W.twoTorsionPolynomial.toPoly).IsSplittingField K (preserves_product_and_polynomial W) :=
    IntermediateField.adjoin_rootSet_isSplittingField hsplit
  have : Normal K (W.twoTorsionPolynomial.toPoly).SplittingField :=
    Normal.of_isSplittingField (W.twoTorsionPolynomial.toPoly)
  have : IsGalois K (W.twoTorsionPolynomial.toPoly).SplittingField := {}
  have h1 : Nat.card (W.twoTorsionPolynomial.toPoly).Gal =
      Module.finrank K (W.twoTorsionPolynomial.toPoly).SplittingField :=
    IsGalois.card_aut_eq_finrank K _
  have h2 : Module.finrank K (preserves_product_and_polynomial W) = Module.finrank K (W.twoTorsionPolynomial.toPoly).SplittingField :=
    (IsSplittingField.algEquiv (preserves_product_and_polynomial W) (W.twoTorsionPolynomial.toPoly)).toLinearEquiv.finrank_eq
  have h3 : Nat.card (W.twoTorsionPolynomial.toPoly).Gal ≤
      Nat.card (Equiv.Perm ((W.twoTorsionPolynomial.toPoly).rootSet (AlgebraicClosure K))) :=
    Nat.card_le_card_of_injective _ (Gal.galActionHom_injective (W.twoTorsionPolynomial.toPoly) (AlgebraicClosure K))
  have h4 : Nat.card ((W.twoTorsionPolynomial.toPoly).rootSet (AlgebraicClosure K)) ≤ 3 := by
    rw [Nat.card_coe_set_eq]
    refine (Polynomial.ncard_rootSet_le _ _).trans ?_
    exact (Cubic.natDegree_of_a_ne_zero (by simp [WeierstrassCurve.twoTorsionPolynomial])).le
  have h5 : Nat.card (Equiv.Perm ((W.twoTorsionPolynomial.toPoly).rootSet (AlgebraicClosure K))) ≤ 6 := by
    rw [Nat.card_perm]
    exact (Nat.factorial_le h4).trans (by decide)
  have abv_100 : Module.finrank K (preserves_product_and_polynomial W) ≤ 6 := by omega
  have h7 : Module.finrank ℚ K * Module.finrank K (preserves_product_and_polynomial W) = Module.finrank ℚ (preserves_product_and_polynomial W) :=
    Module.finrank_mul_finrank ℚ K (preserves_product_and_polynomial W)
  rw [← h7]
  nlinarith



end residue_matrix_condition_6.F.WeierstrassArithmetic_2

namespace residue_matrix_condition_6.F

theorem weierstrass_field_condition_holds_2 : weierstrass_reduction_condition_16 := WeierstrassArithmetic_2.field_property_1

theorem field_reduction : weierstrass_integral_condition_1 := fun characteristic_locus h_arg_11088 _ _ _ _ _ _ φ l m hm C _ =>
  (weierstrass_field_condition_holds_2 characteristic_locus h_arg_11088 φ l m hm C).1

theorem weierstrass_field_property_holds : weierstrass_integrality_condition := WeierstrassArithmetic_2.weierstrass_number_field_condition_16

end residue_matrix_condition_6.F
