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

def two_stage_encoding_bound (D i : ℕ) (p : MonomialParameters) (x w s C : ℕ) : Prop :=
  ∀ (J PrimeAdicLiftingHypotheses : Type) [Fintype J] [Fintype PrimeAdicLiftingHypotheses] (N k τ : ℕ),
  card J ≤ N → N ≤ 2 ^ k → card PrimeAdicLiftingHypotheses ≤ τ → 2 * k ≤ τ → C * (τ + 1) ≤ w →
  ∃ (A₁ A₂ J' BoundedLieFiltration NormalizedWeightCoordinates : Type) (_ : Fintype A₁) (_ : Fintype A₂) (_ : Fintype J') (_ : Fintype BoundedLieFiltration)
    (_ : Fintype NormalizedWeightCoordinates)
    (F₁ : (augmented_index_sum J PrimeAdicLiftingHypotheses x w → F) → (A₁ → F) → DifferentialHeightData) (CompatibleTorsionAction : ((augmented_index_sum J PrimeAdicLiftingHypotheses x w ⊕ A₁) ⊕ A₂ → F) → DifferentialHeightData)
    (r : ((augmented_index_sum J PrimeAdicLiftingHypotheses x w ⊕ A₁) ⊕ A₂ → F) → J' × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w) → F)
    (f₁ : Bool → BoundedLieFiltration → A₁) (f₂ : Bool → BoundedLieFiltration → A₂) (nm : ((augmented_index_sum J PrimeAdicLiftingHypotheses x w ⊕ A₁) ⊕ A₂ → F) → NormalizedWeightCoordinates → F),
    card A₁ + card A₂ ≤ C * N * w ∧ card J' ≤ 100 * (x + 2) ^ 2 * N ∧
    card BoundedLieFiltration ≤ C * N ∧ card NormalizedWeightCoordinates ≤ C * N * (τ + 1) ∧
    joint_weight_filtration (C * N * (s + w)) CompatibleTorsionAction ∧ (∀ z, LieSupportProjector i (i + 2) (CompatibleTorsionAction z) ∧ isi_100 D (CompatibleTorsionAction z) ≤ 2 ^ (C * N * (s + w))) ∧
    (∀ j, depends_on_one_coordinate (r · j)) ∧
    finite_family_count_condition D i p N (C * N * w) (fun z : augmented_index_sum J PrimeAdicLiftingHypotheses x w → F => IntegralFieldRealization (fun j => z (.inl j)) *
      algebraic_independent_of_adjoin_eq_top (∀ j, z (.inr (false, j)) = z (.inr (true, j)))) F₁
      (fun _ a c => wt fun j => a (f₁ c j)) ∧
    finite_family_count_condition D (i + 1) p (C * N) (C * N * (s + w)) (fun z : (augmented_index_sum J PrimeAdicLiftingHypotheses x w → F) × (A₁ → F) => F₁ z.1 z.2)
      (fun z a => CompatibleTorsionAction (Sum.elim (Sum.elim z.1 z.2) a) * IntegralFieldRealization (r (Sum.elim (Sum.elim z.1 z.2) a)))
      (fun _ a c => wt fun j => a (f₂ c j)) ∧
    (∀ z z', nm z = nm z' → (∀ j, r z (j, .inl (.inl true)) = r z' (j, .inl (.inl true))) ∧
      ∀ c j, z (.inl (.inr (f₁ c j))) = z' (.inl (.inr (f₁ c j))) ∧
        z (.inr (f₂ c j)) = z' (.inr (f₂ c j))) ∧
    ∀ ν, ∃ b : Bool → ℝ, (∀ h, CutOutInWeight_1 (Sum.elim (fun _ => false) fun q : Bool × J × BranchedFiberData x w => q.1 == h)
        (b h)
        fun z : augmented_index_sum J PrimeAdicLiftingHypotheses x w → F => ∑ a₁, ∑ a₂, algebraic_independent_of_adjoin_eq_top (nm (Sum.elim (Sum.elim z a₁) a₂) = ν) *
          (CompatibleTorsionAction (Sum.elim (Sum.elim z a₁) a₂) * IntegralFieldRealization (r (Sum.elim (Sum.elim z a₁) a₂)))) ∧
      ∀ z, nm z = ν → CompatibleTorsionAction z * IntegralFieldRealization (r z) ≠ 0 → b false + b true ≤ 2 * (card J * (x * w)) + 9 * N * w -
        wt (fun j => r z (j, .inl (.inl true))) * w / 4 + 2 * (x + 2) * w *
          ∑ c, (wt (fun j => z (.inl (.inr (f₁ c j)))) + wt fun j => z (.inr (f₂ c j)) : ℕ)

open FiniteIncidence in
theorem two_stage_encoding_induction (x C₁ : ℕ) : ∃ C, ∀ (V : Val) (D i : ℕ) (p : MonomialParameters) (w s : ℕ), monomial_parameter_condition_2 D i p x w s →
    (∀ x' ≤ x + 1, monomial_parameter_count_condition D (i + 1) p (x + 1) x' w s (2 * (x + 2)) C₁) → two_stage_encoding_bound D i p x w s C := by
  refine ⟨2000 * (x + 2) ^ 2 * (C₁ + 1),
    fun V D i p w s hR hT J PrimeAdicLiftingHypotheses _ _ N k τ blo_104 h_loc_15795 h_le_1872 h_ne_zero_831 hw => ?_⟩
  have integral_finset : 3 * x + 8 + C₁ ≤ 2000 * (x + 2) ^ 2 * (C₁ + 1) := by
    nlinarith [Nat.zero_le (x ^ 2 * C₁), Nat.zero_le (x * C₁)]
  have finite_group_eq : 100 * (x + 2) ^ 2 ≤ 2000 * (x + 2) ^ 2 * (C₁ + 1) := by
    nlinarith [Nat.zero_le ((x + 2) ^ 2 * C₁)]
  set C := 2000 * (x + 2) ^ 2 * (C₁ + 1)
  have matrix_geometry_identity : 5 * (x + 2) ≤ C := by nlinarith [add_two_le_sq (x := x)]
  have exists_norm_reduction : C + τ ≤ w := by nlinarith [Nat.le_mul_of_pos_left τ (show 0 < C by omega)]
  have h_loc_3245 : 3 * x + 7 ≤ w := by omega
  obtain ⟨A, h_loc_13446, hA, h0, h1, h2, h3⟩ := hR
  choose CompatibleTorsionAction hpc log_height_le_of_size_bound hc using fun κ : Fin (x + 2) => hT κ (Nat.le_of_lt_succ κ.2) J PrimeAdicLiftingHypotheses N k τ blo_104 h_loc_15795
    h_le_1872 h_ne_zero_831 ((Nat.mul_le_mul_right (τ + 1) (by omega : C₁ ≤ C)).trans hw)
  have h_loc_2340 : branched_fiber_weight_cutout CompatibleTorsionAction (N * w / (2 * (x + 2)) : ℝ) := fun κ c v α =>
    ((hc κ c v).2.2.2 α).mono (by push_cast [local_exponent_sum_sub_correction]; linarith)
  obtain ⟨exists_unique_adic_variable_lift⟩ : Nonempty (PrimeAdicLiftingHypotheses ↪ Fin (τ + C₁)) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  obtain ⟨em⟩ : Nonempty (CompatibleLevelCorrespondences x ↪ Fin w) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  obtain ⟨e⟩ : Nonempty ((Option (arithmetic_compatibility_of_three_comparisons x) ⊕ PrimitiveIdempotentData x) ⊕ Fin (τ + C₁) ↪ Fin (τ + C)) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  refine ⟨uniform_lie_comparison J x w, binary_lie_comparison_property J _ x w, theta_pair_condition J x, BoundedLieFiltration J x, NormalizedWeightCoordinates J PrimeAdicLiftingHypotheses x, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, assemble_coefficient_data A, galois_double_theta_translate A CompatibleTorsionAction, commute_or_bounded_common_multiple exists_unique_adic_variable_lift em e, (.inr <| Prod.mk · ·),
    (.inr <| Prod.mk · ·), fun z q => z (orbit_function_of_coordinates q), (card_lie_comparison_le blo_104 h_loc_3245 (by omega)).trans (by gcongr),
    card_theta_pairs_le blo_104, (card_bounded_lie_filtration_le blo_104).trans (by gcongr), (card_normalized_coordinates_le blo_104 h_le_1872).trans (by gcongr),
    growth_le_of_power_bound (joint_filtration_family_bound h_loc_13446 hpc) (auxiliary_index_card_le blo_104 h_loc_3245), fun z => (support_projector_successor_pair hA log_height_le_of_size_bound z).imp_right
      (·.trans (pow_le_pow_right₀ one_le_two (analytic_bound_of_coeff_vanishing blo_104).1)),
    row_entry_depends_on_one_coordinate exists_unique_adic_variable_lift em e, (assembled_diagonal_condition h0 h1 h2).mono blo_104 (Nat.zero_le _), (primitive_idempotent_card_bound CompatibleTorsionAction exists_unique_adic_variable_lift em e h1 hA
      fun κ c v => (hc κ c v).1).mono (by rw [card_primitive_idempotent_data]; nlinarith) (analytic_bound_of_coeff_vanishing blo_104).2,
    lifted_coordinate_compatibility exists_unique_adic_variable_lift em e, fun ν => ⟨_,
      fun h => branched_fiber_indicator_sum CompatibleTorsionAction exists_unique_adic_variable_lift em e h0 h1 h3 h_loc_2340 (fun κ c v => (hc κ c v).2.2.1) ν h,
      fun z hz eva_108 => ?_⟩⟩
  subst hz
  have hb := adic_lift_weight_bound exists_unique_adic_variable_lift em e h1 (fun κ c v => (hc κ c v).2.1) blo_104 eva_108
  rw [Fintype.sum_bool] at hb
  exact (add_comm _ _).trans_le hb

end
end Ari_102.PolynomialEliminationData
