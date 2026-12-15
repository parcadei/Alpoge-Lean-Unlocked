import P.FourthPowerBound_M42110
import P.FlatBoundOfSurjectiveTests_M78070
import P.ComputablePolynomialDegreeEstimate_M90615
import P.BlockSizeSpec_M62478

namespace w_arith.Variants_1.ExplicitInequalities_1.NaturalArithmetic_1.CommonFormallyEtaleHypersurfaceChart
open w_arith.ridout_form_condition

namespace prime_ideal_bound_of_uniform_cardinality

private lemma quadratic_le_block_size (k : ℕ) : 32 * (k + 1) ^ 2 ≤ blockSize_1 k := by
  unfold blockSize_1
  have h : 0 < primitiveElementConstant_1 k := by unfold primitiveElementConstant_1; positivity
  calc 32 * (k + 1) ^ 2 = 32 * (k + 1) ^ 2 * 1 := (mul_one _).symm
    _ ≤ 32 * (k + 1) ^ 2 * (packing_polynomial_degree_bound_1 k k + normFormConstant_1 k + primitiveElementConstant_1 k) := Nat.mul_le_mul_left _ (by omega)

private lemma block_index_le_block_size {c d m k : ℕ} (hc : c ≤ k) (hd : d + 1 ≤ k) (hm : m + 1 ≤ k) :
    c * (d + 1) + m + 1 ≤ blockSize_1 k := by
  have h1 : c * (d + 1) ≤ k * k := Nat.mul_le_mul hc hd
  have h2 := quadratic_le_block_size k
  nlinarith

end prime_ideal_bound_of_uniform_cardinality

open prime_ideal_bound_of_uniform_cardinality in
theorem finite_type_arithmetic_condition : prime_ideal_bound_of_uniform_cardinality := by
  intro B hB d q t hq
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact prime_ideal_bound_zero _ _ _
  obtain ⟨-, h2, -, h4, h5, -, -, -, -⟩ :=
    exists_algebraic_point (ValuationOperatorBounds.polynomial_size_bound_add_three q) (degree_growth_bound_5 q t) (degree_growth_parameter_bound q t) d q t hd hq
  have hcard : Fintype.card (ridout_form_condition.SevenIndexConstraint (marked_ideal_order q t)) = marked_ideal_order q t ^ 2 + 10 := by simp; ring
  change Fintype.card (ridout_form_condition.SevenIndexConstraint (marked_ideal_order q t)) ≤ polynomial_complexity_bound_of_functions d q t at h2
  change d + 1 ≤ polynomial_complexity_bound_of_functions d q t at h4
  change degree_growth_bound_5 q t + 1 ≤ polynomial_complexity_bound_of_functions d q t at h5
  have ha : degree_parameter_bound d q t ≤ blockSize_1 (polynomial_complexity_bound_of_functions d q t) := block_index_le_block_size (hcard ▸ h2) h4 h5
  have hda : ∀ c : ℕ, c ≤ marked_ideal_order q t ^ 2 + 10 → c * d ≤ degree_parameter_bound d q t := fun c hc => by
    unfold degree_parameter_bound; nlinarith
  refine flat_bound_of_surjective_tests combined_polynomial_bound_1 ideal_complexity_field_bound NaturalScalarFamilyCondition.prime_matrix_condition_of_aux witt_linear_factorization (ValuationOperatorBounds.polynomial_size_bound_add_three q) (degree_growth_bound_5 q t) (degree_growth_parameter_bound q t) d q t
    _ _ hd hq (ValuationOperatorBounds.computable_polynomial_degree_estimate q _) ?_
  change uniform_parameter_bounds d (ridout_form_condition.SevenIndexConstraint (marked_ideal_order q t)) (Fin 5) (degree_growth_bound_5 q t + 1) (d + 1) (polynomial_complexity_bound_of_functions d q t)
    (B (degree_parameter_bound d q t) (blockSize_1 (polynomial_complexity_bound_of_functions d q t)))
    ((B (degree_parameter_bound d q t) (blockSize_1 (polynomial_complexity_bound_of_functions d q t)) + 1) * blockSize_1 (polynomial_complexity_bound_of_functions d q t))
  exact block_size_spec.2 d _ _ _ _ _ _ _ h2 (by rw [Fintype.card_fin]; omega) (by omega) (Nat.succ_pos _) h5 h4
    (hB _ _ _ _ _ _ _
      (by rw [Fintype.card_prod, Fintype.card_fin, hcard]; exact hda _ le_rfl)
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact hda 5 (by omega))
      (by rw [Fintype.card_unit]; unfold degree_parameter_bound; omega) (Nat.succ_pos _)
      (by unfold degree_parameter_bound; omega) (by unfold degree_parameter_bound; nlinarith) ha)

end w_arith.Variants_1.ExplicitInequalities_1.NaturalArithmetic_1.CommonFormallyEtaleHypersurfaceChart
