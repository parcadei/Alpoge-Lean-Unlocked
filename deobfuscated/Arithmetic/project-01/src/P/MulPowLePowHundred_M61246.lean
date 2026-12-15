import P.BihomogeneousComplexityBounds_M40798
import P.GrowthDuality_M77097
import P.IdealEstimateLinearIndependence_M28107
import P.NumberFieldIndependenceConditionHolds_M24622
import P.LinearIndependenceHolds_M32013
import P.HouseLeOfForallLe_M05213
import P.ExistsLargeParameterThreshold_M47152
import P.IntegralPolynomialExtensionLemma_M54771
import P.FinitePlaceEvalBound_M06184
import P.ExistsRealizationWithPrescribedBasis_M90115
import P.EvalWittEqAevalFrobenius_M33986
import P.IntegerInvariantNonneg_M47717
import P.PrimePowerWindowAuxBounds_M85059
import P.BaseConditionOfPolynomialRelation_M39659

noncomputable section
namespace w_arith.RelativeForm_1
open w_arith.V.CoprimeSumHypotheses w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.height_bound_with_error

namespace growth_bound_lift_1

theorem mul_pow_le_pow_hundred {y c i j : ℕ} (hy : 2 ≤ y) (hc : c ≤ 2 ^ j) (hij : i + j ≤ 100) :
    c * y ^ i ≤ y ^ 100 :=
  calc c * y ^ i ≤ y ^ j * y ^ i := Nat.mul_le_mul_right _ (hc.trans (Nat.pow_le_pow_left hy j))
    _ = y ^ (j + i) := (pow_add y j i).symm
    _ ≤ y ^ 100 := Nat.pow_le_pow_right (by omega) (by omega)

theorem pow_hundred_le_siegel_step {a : ℕ} {G G' : ℕ → ℕ} (hs : SiegelGeneratorStep a G G') (b : ℕ) : (b + 2) ^ 100 ≤ G' b := by
  obtain ⟨⟨hmono, h_le_3110⟩, h_loc_11490⟩ := hs
  have local_valuation_transfer_of_variable_family : id ≤ G := fun x => by
    have h1 : x + 2 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
      (by omega : x + 2 ≤ a + x + 2).trans (Nat.le_self_pow (by positivity) _)
    have h2 := h_le_3110 x
    unfold power_growth_bound at h2
    show x ≤ G x
    omega
  have hfb : (b + 2) ^ 100 ≤ G b := by
    have h2 := h_le_3110 b
    unfold power_growth_bound at h2
    have h3 : 100 ≤ (a + 10) ^ 2 := (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2).trans' (by norm_num)
    calc (b + 2) ^ 100 ≤ (a + b + 2) ^ 100 := Nat.pow_le_pow_left (by omega) 100
      _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h3
      _ ≤ G b := h2
  calc (b + 2) ^ 100 ≤ G b := hfb
    _ ≤ G^[8] (G b) := Function.id_le_iterate_of_id_le local_valuation_transfer_of_variable_family 8 (G b)
    _ = G^[9] b := (Function.iterate_succ_apply G 8 b).symm
    _ ≤ G' b := h_loc_11490 b

theorem quartic_le_siegel_step {a : ℕ} {G G' : ℕ → ℕ} (hs : SiegelGeneratorStep a G G') (b : ℕ) : 16 * (b + 4) ^ 4 ≤ G' b := by
  have h1 : (b + 4) ^ 4 ≤ (2 * (b + 2)) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h2 : 16 * (2 * (b + 2)) ^ 4 = 256 * (b + 2) ^ 4 := by ring
  have h3 : 256 * (b + 2) ^ 4 ≤ (b + 2) ^ 100 := mul_pow_le_pow_hundred (j := 8) (by omega) (by norm_num) (by norm_num)
  have h4 := pow_hundred_le_siegel_step hs b
  have h5 : 16 * (b + 4) ^ 4 ≤ 16 * (2 * (b + 2)) ^ 4 := Nat.mul_le_mul_left 16 h1
  omega

theorem quartic_le_siegel_generator_step {a : ℕ} {G G' : ℕ → ℕ} (hs : SiegelGeneratorStep a G G') (b : ℕ) : 100 * (b + 2) ^ 4 ≤ G' b :=
  (mul_pow_le_pow_hundred (j := 7) (by omega) (by norm_num) (by norm_num)).trans (pow_hundred_le_siegel_step hs b)

theorem linear_le_effective_lift {a : ℕ} {G G' : ℕ → ℕ} (hs : SiegelGeneratorStep a G G') (b : ℕ) : 20 * (b + 1) ≤ G' b := by
  have h1 : 32 * (b + 2) ^ 1 ≤ (b + 2) ^ 100 := mul_pow_le_pow_hundred (j := 5) (by omega) (by norm_num) (by norm_num)
  have h2 := pow_hundred_le_siegel_step hs b
  have h3 : 20 * (b + 1) ≤ 32 * (b + 2) ^ 1 := by rw [pow_one]; omega
  omega

end growth_bound_lift_1

open growth_bound_lift_1 Variants_1.number_field_valuation_comparison_condition_1 Variants_1.number_field_valuation_comparison_condition_1.arithmetic_hypothesis_3 Variants_1.number_field_valuation_comparison_condition_1.base_condition in
theorem growth_bound_lift : growth_bound_lift_1 := by
  have short := polynomial_bound_lift_holds (field_bound_from_ideal_bound ideal_estimate_linear_independence) linear_independence_holds
  have model_lifting_principles_1 := polynomial_degree_condition_holds_1 V.growth_duality
  have merge := arithmetic_polynomial_relation_holds (finite_family_of_ideal_bound ideal_estimate_linear_independence) (extension_number_field_polynomial_condition number_field_independence_condition_holds)
    (finite_bound_from_ideal_bounds number_field_independence_condition_holds ideal_estimate_linear_independence)
  refine ⟨fun a G G' hs => ?_, fun a G G' hs => ?_, fun a G G' hs => ?_⟩
  · intro μ _ _
    refine ⟨20 * ((Fintype.card μ : ℝ) + 1), ?_, short μ⟩
    exact_mod_cast linear_le_effective_lift hs (Fintype.card μ)
  · intro N n k a' a'' κ E hn
    refine ⟨(E + 1) * (N + 1) * (κ + 1) * (a'' + 1) + a' + k,
      (prime_power_window_aux_bounds N k a' a'' κ E _ (by omega)).trans (quartic_le_siegel_step hs _),
      fun Γ k' hk' => model_lifting_principles_1 N n k a' a'' κ E hn Γ k' ?_⟩
    exact (pole_degree_le_of_mem N k a' a'' κ E Γ _ (by omega)).trans ((quartic_le_siegel_step hs _).trans hk')
  · intro ζ φ _ _ A g C hcard hC
    exact ⟨polynomial_family_size_bound ζ φ A C, (polynomial_family_size_le_quartic ζ φ A g C hcard hC).trans (quartic_le_siegel_generator_step hs g),
      merge ζ φ A C⟩

end w_arith.RelativeForm_1
