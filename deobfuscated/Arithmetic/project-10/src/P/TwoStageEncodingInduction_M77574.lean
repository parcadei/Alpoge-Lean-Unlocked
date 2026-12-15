module

public import P.TraceSquareRealLe_M49497
import P.LevelCorrespondenceLiftingOfReindex_M45687
import P.TorsionActionOfLiftingCoefficients_M25109
import P.AnalyticBoundOfCoeffVanishing_M23871

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open FiniteModularCombinatorics (modular_matrix_space)
open W (F)
open Comp (depends_on_one_coordinate integral_field_realization_norm_of_coords valuation_nat_cast_eq_one_of_ne_zero decode_encode_of_lt_two_pow binary_encoding_lt_two_pow binary_encoding_injective binary_encoding_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]

abbrev augmented_index_sum (J PrimeAdicLiftingHypotheses : Type) (x w : ℕ) := J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ BranchedFiberData x w) ⊕ Bool × J × BranchedFiberData x w

def two_stage_encoding_bound (D i : ℕ) (p : MonomialParameters) (x w s C : ℕ) : Prop := ∀ (J PrimeAdicLiftingHypotheses : Type) [Fintype J] [Fintype PrimeAdicLiftingHypotheses] (N k τ : ℕ),
  card J ≤ N → N ≤ 2 ^ k → card PrimeAdicLiftingHypotheses ≤ τ → 2 * k ≤ τ → C * (τ + 1) ≤ w →
  ∃ (A₁ A₂ J' BoundedLieFiltration NormalizedWeightCoordinates : Type) (_ : Fintype A₁) (_ : Fintype A₂) (_ : Fintype J') (_ : Fintype BoundedLieFiltration) (_ : Fintype NormalizedWeightCoordinates)
    (F₁ : (augmented_index_sum J PrimeAdicLiftingHypotheses x w → F) → (A₁ → F) → DifferentialHeightData) (CompatibleTorsionAction : ((augmented_index_sum J PrimeAdicLiftingHypotheses x w ⊕ A₁) ⊕ A₂ → F) → DifferentialHeightData)
    (r : ((augmented_index_sum J PrimeAdicLiftingHypotheses x w ⊕ A₁) ⊕ A₂ → F) → J' × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w) → F)
    (f₁ : Bool → BoundedLieFiltration → A₁) (f₂ : Bool → BoundedLieFiltration → A₂) (nm : ((augmented_index_sum J PrimeAdicLiftingHypotheses x w ⊕ A₁) ⊕ A₂ → F) → NormalizedWeightCoordinates → F),
    card A₁ + card A₂ ≤ C * N * w ∧ card J' ≤ 100 * (x + 2) ^ 2 * N ∧ card BoundedLieFiltration ≤ C * N ∧ card NormalizedWeightCoordinates ≤ C * N * (τ + 1) ∧
    joint_weight_filtration (C * N * (s + w)) CompatibleTorsionAction ∧ (∀ z, LieSupportProjector i (i + 2) (CompatibleTorsionAction z) ∧ isi_100 D (CompatibleTorsionAction z) ≤ 2 ^ (C * N * (s + w))) ∧
    (∀ j, depends_on_one_coordinate (r · j)) ∧
    finite_family_count_condition D i p N (C * N * w) (fun z : augmented_index_sum J PrimeAdicLiftingHypotheses x w → F => IntegralFieldRealization (fun j => z (.inl j)) *
      algebraic_independent_of_adjoin_eq_top (∀ j, z (.inr (false, j)) = z (.inr (true, j)))) F₁ (fun _ a c => wt fun j => a (f₁ c j)) ∧
    finite_family_count_condition D (i + 1) p (C * N) (C * N * (s + w)) (fun z : (augmented_index_sum J PrimeAdicLiftingHypotheses x w → F) × (A₁ → F) => F₁ z.1 z.2)
      (fun z a => CompatibleTorsionAction (Sum.elim (Sum.elim z.1 z.2) a) * IntegralFieldRealization (r (Sum.elim (Sum.elim z.1 z.2) a)))
      (fun _ a c => wt fun j => a (f₂ c j)) ∧
    (∀ z z', nm z = nm z' → (∀ j, r z (j, .inl (.inl true)) = r z' (j, .inl (.inl true))) ∧
      ∀ c j, z (.inl (.inr (f₁ c j))) = z' (.inl (.inr (f₁ c j))) ∧ z (.inr (f₂ c j)) = z' (.inr (f₂ c j))) ∧
    ∀ ν, ∃ b : Bool → ℝ, (∀ h, CutOutInWeight_1 (Sum.elim (fun _ => false) fun q : Bool × J × BranchedFiberData x w => q.1 == h) (b h)
        fun z : augmented_index_sum J PrimeAdicLiftingHypotheses x w → F => ∑ a₁, ∑ a₂, algebraic_independent_of_adjoin_eq_top (nm (Sum.elim (Sum.elim z a₁) a₂) = ν) *
          (CompatibleTorsionAction (Sum.elim (Sum.elim z a₁) a₂) * IntegralFieldRealization (r (Sum.elim (Sum.elim z a₁) a₂)))) ∧
      ∀ z, nm z = ν → CompatibleTorsionAction z * IntegralFieldRealization (r z) ≠ 0 → b false + b true ≤ 2 * (card J * (x * w)) + 9 * N * w -
        wt (fun j => r z (j, .inl (.inl true))) * w / 4 + 2 * (x + 2) * w *
          ∑ c, (wt (fun j => z (.inl (.inr (f₁ c j)))) + wt fun j => z (.inr (f₂ c j)) : ℕ)

open FiniteIncidence in
theorem two_stage_encoding_induction (x C₁ : ℕ) : ∃ C, ∀ (V : Val) (D i : ℕ) (p : MonomialParameters) (w s : ℕ), monomial_parameter_condition_2 D i p x w s →
    (∀ x' ≤ x + 1, monomial_parameter_count_condition D (i + 1) p (x + 1) x' w s (2 * (x + 2)) C₁) → two_stage_encoding_bound D i p x w s C := by
  refine ⟨2000 * (x + 2) ^ 2 * (C₁ + 1),
    fun V D i p w s ⟨A, r1, r2, add_le_mul_add_div, mul_pow_add_sq_le, polynomial_comparison, diff_integral_of_matrix_bounds⟩ tr J PrimeAdicLiftingHypotheses _ _ N k τ blo_104 hN hT hk hw => ?_⟩
  have q := add_two_le_sq (x := x)
  have c1 : 3 * x + 8 + C₁ ≤ 2000 * (x + 2) ^ 2 * (C₁ + 1) := by nlinarith [Nat.mul_le_mul_right C₁ q]
  have c2 : 100 * (x + 2) ^ 2 ≤ 2000 * (x + 2) ^ 2 * (C₁ + 1) := by nlinarith [Nat.zero_le ((x + 2) ^ 2 * C₁)]
  have n1 := auxiliary_index_card_le (C₁ := C₁) (s := s) (x := x) (w := w) blo_104
  have power_growth_estimate_of_le_pow := analytic_bound_of_coeff_vanishing (C₁ := C₁) (s := s) (x := x) (w := w) blo_104
  generalize 2000 * (x + 2) ^ 2 * (C₁ + 1) = C at *
  have tez_100 : C + τ ≤ w := by nlinarith [Nat.mul_le_mul_right τ (show 1 ≤ C by omega)]
  choose CompatibleTorsionAction t1 t2 matrix_submodule_bound_combined using fun c : Fin (x + 2) => tr c (Nat.le_of_lt_succ c.2) J PrimeAdicLiftingHypotheses N k τ blo_104 hN hT hk
    ((Nat.mul_le_mul_right _ (by omega)).trans hw)
  obtain ⟨exists_unique_adic_variable_lift⟩ := Function.Embedding.nonempty_of_card_le (α := PrimeAdicLiftingHypotheses) (β := Fin (τ + C₁)) (by simp; omega)
  obtain ⟨em⟩ := Function.Embedding.nonempty_of_card_le (α := CompatibleLevelCorrespondences x) (β := Fin w) (by simp; omega)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := (Option (arithmetic_compatibility_of_three_comparisons x) ⊕ PrimitiveIdempotentData x) ⊕ Fin (τ + C₁))
    (β := Fin (τ + C)) (by simp; omega)
  have scaled_matrix_product_expansion : branched_fiber_weight_cutout CompatibleTorsionAction (N * w / (2 * (x + 2))) := fun κ c v α => ((matrix_submodule_bound_combined κ c v).2.2.2 α).mono (le_of_eq (by
    simp only [local_exponent_sum_sub_correction]; push_cast; ring))
  refine ⟨uniform_lie_comparison J x w, binary_lie_comparison_property J (Fin (τ + C₁)) x w, theta_pair_condition J x, BoundedLieFiltration J x, NormalizedWeightCoordinates J PrimeAdicLiftingHypotheses x, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, assemble_coefficient_data A, galois_double_theta_translate A CompatibleTorsionAction, commute_or_bounded_common_multiple exists_unique_adic_variable_lift em e, fun c j => .inr (c, j), fun c j => .inr (c, j),
    fun z q => z (orbit_function_of_coordinates q), (card_lie_comparison_le blo_104 (by omega) (by omega)).trans (by gcongr), card_theta_pairs_le blo_104,
    (card_bounded_lie_filtration_le blo_104).trans (Nat.mul_le_mul_right _ (by omega)), (card_normalized_coordinates_le blo_104 hT).trans (by gcongr),
    growth_le_of_power_bound (joint_filtration_family_bound r1 t1) (n1 (by omega)), fun z => (support_projector_successor_pair r2 t2 z).imp_right fun h =>
      h.trans (pow_le_pow_right₀ one_le_two power_growth_estimate_of_le_pow.1), row_entry_depends_on_one_coordinate exists_unique_adic_variable_lift em e, (assembled_diagonal_condition add_le_mul_add_div mul_pow_add_sq_le polynomial_comparison).mono blo_104 (Nat.zero_le _),
    (primitive_idempotent_card_bound CompatibleTorsionAction exists_unique_adic_variable_lift em e mul_pow_add_sq_le r2 fun κ c v => (matrix_submodule_bound_combined κ c v).1).mono ?_ power_growth_estimate_of_le_pow.2, lifted_coordinate_compatibility exists_unique_adic_variable_lift em e, fun ν =>
    ⟨_, branched_fiber_indicator_sum CompatibleTorsionAction exists_unique_adic_variable_lift em e add_le_mul_add_div mul_pow_add_sq_le diff_integral_of_matrix_bounds scaled_matrix_product_expansion (fun κ c v => (matrix_submodule_bound_combined κ c v).2.2.1) ν, fun z hz h => ?_⟩⟩
  · rw [card_primitive_idempotent_data, ← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  · subst hz
    have := adic_lift_weight_bound exists_unique_adic_variable_lift em e mul_pow_add_sq_le (fun κ c v => (matrix_submodule_bound_combined κ c v).2.1) blo_104 h
    rw [Fintype.sum_bool, add_comm] at this
    exact this

end
end Ari_102.PolynomialEliminationData
