module

public import P.FermionicVacuumRelations_M55193
import P.Deduction_M86632
import P.PowerBasisDifferentBound_M09849
import P.LogTermsLeFractionalPowers_M26444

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

open dedekind_bound_1

def indexed_frame_height_condition (P : IndexedFrame) (k σ₁ nR : ℕ) (nhds_within_eq_of_generation_bounds sz : Bool → ℕ) {X differential_family_bound : Type} [Fintype X] [Fintype differential_family_bound] (E : (differential_family_bound → F) → DifferentialHeightData)
    (f : (X → F) → DifferentialHeightData) : Prop :=
  ∃ (R : Type) (_ : Fintype R) (scaled_pair_sum : R → Option (ℕ × Bool)) (V : (R → F) → (X → F) → DifferentialHeightData), finite_matrix_family_condition P k f scaled_pair_sum V ∧
    card R ≤ nR ∧ ∀ exi_138, ∃ GradedDomain : ((R ⊕ X) ⊕ Fin (nhds_within_eq_of_generation_bounds exi_138) × differential_family_bound → F) → DifferentialHeightData, differential_data_joint_weight_filtration (sz exi_138) GradedDomain ∧ (∀ x, is_admissible_scalar (GradedDomain x)) ∧
      ∀ κ, exi_138 = true ∨ Num_100 σ₁ scaled_pair_sum κ → ∀ x,
        V κ x = ∑ w, GradedDomain (Sum.elim (Sum.elim κ x) w) * ∏ j, E fun i => w (j, i)

theorem indexed_frame_reindex {P : IndexedFrame} {k σ₁ nR coordinate_not_mem G q₀ u l Λ : ℕ} {linear_independence_field_intersection : Bool → ℕ} {X RationalMatrixFamilyBounds iterated_ratio_closure EvenHeightInequalities : Type} [Fintype X] [Fintype RationalMatrixFamilyBounds]
    [Fintype iterated_ratio_closure] [Fintype EvenHeightInequalities] (e : X ≃ RationalMatrixFamilyBounds × modular_matrix_space l) {E : (iterated_ratio_closure ⊕ EvenHeightInequalities × modular_matrix_space l → F) → DifferentialHeightData} {f : (X → F) → DifferentialHeightData}
    (h : finite_lattice_configuration P k σ₁ nR coordinate_not_mem G q₀ u linear_independence_field_intersection E fun w => f fun i => w (e i).1 (e i).2)
    (h1 : ∀ b, 2 * (linear_independence_field_intersection b * (u + card (iterated_ratio_closure ⊕ EvenHeightInequalities × modular_matrix_space l)) + card X + 1) ≤ 2 ^ Λ) (h2 : nR < 2 ^ Λ) (h3 : q₀ ≤ 2 ^ Λ) :
    indexed_frame_height_condition P k σ₁ nR linear_independence_field_intersection (fun b => 2 * linear_independence_field_intersection b * u * (q₀ + 3 * Λ) ^ 1020 + nR +
      10 ^ 6 * (linear_independence_field_intersection b * card (iterated_ratio_closure ⊕ EvenHeightInequalities × modular_matrix_space l) + card X + 1) * (Λ + l + 1) ^ 3) E f := by
  obtain ⟨R, FiniteComparisonData, _, _, scaled_pair_sum, V, h_loc_15886, hR, h_le_1198, H⟩ := h
  have hX : card X = card (RationalMatrixFamilyBounds × modular_matrix_space l) := Fintype.card_congr e
  let ε : (X → F) ≃ (RationalMatrixFamilyBounds → BoundedLatticePairs l) := (e.arrowCongr (.refl F)).trans (Equiv.curry ..)
  refine ⟨R, ‹_›, scaled_pair_sum, fun κ x => V κ (ε x), ?_, hR, fun exi_138 => ?_⟩
  · simpa [ε] using h_loc_15886.option_equiv_marked_label ε
  have h1 := h1 exi_138
  rw [mul_add (linear_independence_field_intersection exi_138)] at h1
  have h_loc_21703 : card RationalMatrixFamilyBounds ≤ card X := by
    rw [hX, Fintype.card_prod]
    exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  obtain ⟨extension_set_of_finset, h0⟩ := exists_option_function_embedding (A := RationalMatrixFamilyBounds) (K := Fin Λ) (by rw [Fintype.card_fin]; omega)
  obtain ⟨bounded_weighted_family_estimate, h_loc_23187⟩ := exists_option_function_embedding (A := FiniteComparisonData) (K := Fin Λ) (by rw [Fintype.card_fin]; omega)
  obtain ⟨separating_coordinates_smul, tg, hF, -, h_loc_852⟩ := H exi_138 (Fin (linear_independence_field_intersection exi_138)) (Fin Λ) (Fin Λ) extension_set_of_finset bounded_weighted_family_estimate (linear_independence_field_intersection exi_138 * u) (q₀ + 3 * Λ) Λ h0 h_loc_23187
    (by simp) (by simp) (by simp only [Fintype.card_fin]; omega) (by omega) h3
  have hΛ := FiniteEnumeration_5.card_modular_matrix_bound (RationalMatrixFamilyBounds := RationalMatrixFamilyBounds) (fin_200 := Fin (linear_independence_field_intersection exi_138)) (iterated_ratio_closure := iterated_ratio_closure) (EvenHeightInequalities := EvenHeightInequalities) (l := l)
  have h_exists_73 := FiniteEnumeration_5.operator_family_lipschitz_bound e h0 h_loc_23187 hF (hΛ.trans (by rw [Fintype.card_fin]; omega))
  rw [Fintype.card_fin, ← hX] at h_exists_73
  refine ⟨_, @growth_le_of_power_bound .aeval_zero_of_universal_vanishing _ _ _ _ h_exists_73 ?_, fun _ => is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _, fun κ hκ x => FiniteEnumeration_5.finite_comparison_selector (h_loc_852 κ hκ) (ε x)⟩
  simp only [mul_assoc]
  omega

theorem valued_frame_estimate [Val] {P : IndexedFrame} {k σ₁ nR T OrbitChartFamily x : ℕ} {nhds_within_eq_of_generation_bounds sz : Bool → ℕ} {X differential_family_bound Q : Type} [Fintype X] [Fintype differential_family_bound]
    [Fintype Q] {E : (differential_family_bound → F) → DifferentialHeightData} {f : (X → F) → DifferentialHeightData} (h : indexed_frame_height_condition P k σ₁ nR nhds_within_eq_of_generation_bounds sz E f) (h0 : E 0 = 1)
    (hT : 10 ^ 8 ≤ T) (h1 : card Q * 2 ^ T ≤ P.Q) (h2 : 2 * k * P.σ ≤ σ₁ * (OrbitChartFamily * 2 ^ T))
    (h3 : (card Q + OrbitChartFamily + 1) * T ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) (h5 : card Q * nR ≤ 2 ^ T) :
    FermionicVacuumRelations P.DifferentialGeneratingSystem P.i₀ P.c ⟨k, 0, 10 ^ 6 * (card Q * (sz false + nhds_within_eq_of_generation_bounds false * card differential_family_bound + nR + (k + 1) * T) +
            OrbitChartFamily * (sz true + nhds_within_eq_of_generation_bounds true * card differential_family_bound + nR + card X) + (k + 1) * T ^ 2) + 2 * x * T ^ 4, x * T ^ 2,
            card Q * (nR + nhds_within_eq_of_generation_bounds false * card differential_family_bound + 3 * T) + OrbitChartFamily * (nR + card X + nhds_within_eq_of_generation_bounds true * card differential_family_bound + 3 * T)⟩
      (indexed_height_data (T := T) (J := Q) f) (both (indexed_differential_height_data (J := Q ⊕ Fin OrbitChartFamily) (PrimeAdicLiftingHypotheses := Fin T ⊕ Fin T) (Kv := Fin nR ⊕ X))
        (indexed_height_data (J := Q × Fin (nhds_within_eq_of_generation_bounds false) ⊕ Fin OrbitChartFamily × Fin (nhds_within_eq_of_generation_bounds true)) E)) :=
  let ⟨_, _, _, _, hV, hR, H⟩ := h
  finite_frame_height_condition hV hR H h0 hT h1 h2 h3 h4 h5

def leading_sign_degree (d : ℕ) (v : Fin (d + 1) → F) : SignType × ℤ := (1, (integral_field_realization_norm_of_coords v : ℤ) - 2 ^ d)

theorem bounded_height_family_estimate [V : Val] {DifferentialGeneratingSystem : Frame} {T i c h D₁ m d k W : ℕ} {J differential_family_bound : Type} [Fintype J] [Fintype differential_family_bound] {E : (differential_family_bound → F) → DifferentialHeightData}
    (hE : ∀ x, isi_100 D₁ (E x) ≤ 2 ^ m ∧ LieSupportProjector 0 i (E x)) (h0 : 0 < D₁) (h1 : D₁ * m + m < 2 ^ d) (h2 : 2 ^ d ≤ DifferentialGeneratingSystem.D)
    (hV : ∀ j ≤ i, V.BaseChangeCompatibility j (leading_sign_degree d)) (h3 : card differential_family_bound + (i + 1) * (d + 1) + 3 ≤ k) (h4 : 2 * card J ≤ W * 2 ^ (2 * k))
    (hF : DifferentialGeneratingSystem.Flat i (i + 1) h) (hc : c + 2 * (card J * k + 1) * 2 ^ T + DifferentialGeneratingSystem.s ≤ h) :
    FermionicVacuumRelations DifferentialGeneratingSystem i c ⟨1, card J * k, 10 * (card J * k + 1), 0, card J * k + 1⟩ (indexed_height_data (T := T) (J := J) E)
      (differential_height_of_family (Q := Fin W) (J := Fin (2 ^ (2 * k))) (PrimeAdicLiftingHypotheses := Fin (k - 2)) (Kv := Fin 2)) :=
  ModularCombinatorics.pre hE h0 h1 h2 hV h3 h4 hF hc

end
end Ari_102.PolynomialEliminationData
