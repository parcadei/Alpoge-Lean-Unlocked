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

def indexed_frame_height_condition (P : IndexedFrame) (k σ₁ nR : ℕ) (nhds_within_eq_of_generation_bounds sz : Bool → ℕ) {X differential_family_bound : Type} [Fintype X] [Fintype differential_family_bound]
    (E : (differential_family_bound → F) → DifferentialHeightData) (f : (X → F) → DifferentialHeightData) : Prop :=
  ∃ (R : Type) (_ : Fintype R) (scaled_pair_sum : R → Option (ℕ × Bool)) (V : (R → F) → (X → F) → DifferentialHeightData),
    finite_matrix_family_condition P k f scaled_pair_sum V ∧
    card R ≤ nR ∧ ∀ exi_138, ∃ GradedDomain : ((R ⊕ X) ⊕ Fin (nhds_within_eq_of_generation_bounds exi_138) × differential_family_bound → F) → DifferentialHeightData,
      differential_data_joint_weight_filtration (sz exi_138) GradedDomain ∧ (∀ x, is_admissible_scalar (GradedDomain x)) ∧
      ∀ κ, exi_138 = true ∨ Num_100 σ₁ scaled_pair_sum κ → ∀ x,
        V κ x = ∑ w, GradedDomain (Sum.elim (Sum.elim κ x) w) * ∏ j, E fun i => w (j, i)

theorem indexed_frame_reindex {P : IndexedFrame} {k σ₁ nR coordinate_not_mem G q₀ u l Λ : ℕ} {linear_independence_field_intersection : Bool → ℕ} {X RationalMatrixFamilyBounds iterated_ratio_closure EvenHeightInequalities : Type}
    [Fintype X] [Fintype RationalMatrixFamilyBounds] [Fintype iterated_ratio_closure] [Fintype EvenHeightInequalities] (e : X ≃ RationalMatrixFamilyBounds × modular_matrix_space l)
    {E : (iterated_ratio_closure ⊕ EvenHeightInequalities × modular_matrix_space l → F) → DifferentialHeightData} {f : (X → F) → DifferentialHeightData}
    (h : finite_lattice_configuration P k σ₁ nR coordinate_not_mem G q₀ u linear_independence_field_intersection E fun w => f fun i => w (e i).1 (e i).2)
    (h1 : ∀ b, 2 * (linear_independence_field_intersection b * (u + card (iterated_ratio_closure ⊕ EvenHeightInequalities × modular_matrix_space l)) + card X + 1) ≤ 2 ^ Λ)
    (h2 : nR < 2 ^ Λ) (h3 : q₀ ≤ 2 ^ Λ) :
    indexed_frame_height_condition P k σ₁ nR linear_independence_field_intersection (fun b => 2 * linear_independence_field_intersection b * u * (q₀ + 3 * Λ) ^ 1020 + nR +
      10 ^ 6 * (linear_independence_field_intersection b * card (iterated_ratio_closure ⊕ EvenHeightInequalities × modular_matrix_space l) + card X + 1) * (Λ + l + 1) ^ 3) E f := by
  obtain ⟨R, FiniteComparisonData, _, _, scaled_pair_sum, V, hV, hR, h_le_1198, hS⟩ := h
  let ε : (X → F) ≃ (RationalMatrixFamilyBounds → BoundedLatticePairs l) := (e.arrowCongr (Equiv.refl F)).trans (Equiv.curry _ _ _)
  have hX : card X = card (RationalMatrixFamilyBounds × modular_matrix_space l) := Fintype.card_congr e
  have h_loc_21703 : card RationalMatrixFamilyBounds ≤ card X := by
    rw [hX, Fintype.card_prod]; exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  refine ⟨R, inferInstance, scaled_pair_sum, fun κ x => V κ (ε x), ?_, hR, fun exi_138 => ?_⟩
  · convert hV.option_equiv_marked_label ε using 1
    funext x
    simp [ε]
  have hb := h1 exi_138
  obtain ⟨extension_set_of_finset, hL⟩ := exists_option_function_embedding (A := RationalMatrixFamilyBounds) (K := Fin Λ) (by simp only [Fintype.card_fin]; omega)
  obtain ⟨bounded_weighted_family_estimate, hw⟩ := exists_option_function_embedding (A := FiniteComparisonData) (K := Fin Λ) (by simpa using h_le_1198.trans_lt h2)
  obtain ⟨separating_coordinates_smul, tg, hF, -, h_loc_852⟩ := hS exi_138 (Fin (linear_independence_field_intersection exi_138)) (Fin Λ) (Fin Λ) extension_set_of_finset bounded_weighted_family_estimate
    (linear_independence_field_intersection exi_138 * u) (q₀ + 3 * Λ) Λ hL hw (by simp) (by simp) (by simp only [Fintype.card_fin]; omega)
    (by linarith [Nat.zero_le (linear_independence_field_intersection exi_138 * card (iterated_ratio_closure ⊕ EvenHeightInequalities × modular_matrix_space l))]) h3
  have hI : card (FiniteEnumeration_5.ValuedLinearData (Fin (linear_independence_field_intersection exi_138) × EvenHeightInequalities) RationalMatrixFamilyBounds l) ≤ 2 ^ Λ := by
    refine (FiniteEnumeration_5.card_modular_matrix_bound (RationalMatrixFamilyBounds := RationalMatrixFamilyBounds) (fin_200 := Fin (linear_independence_field_intersection exi_138)) (iterated_ratio_closure := iterated_ratio_closure) (EvenHeightInequalities := EvenHeightInequalities)
      (l := l)).trans ?_
    rw [Fintype.card_fin, ← hX]
    linarith [Nat.zero_le (linear_independence_field_intersection exi_138 * u)]
  have hA : linear_independence_field_intersection exi_138 * u * (q₀ + 3 * Λ) ^ 1020 ≤ 2 * linear_independence_field_intersection exi_138 * u * (q₀ + 3 * Λ) ^ 1020 := by
    rw [mul_assoc 2, mul_assoc 2]
    exact Nat.le_mul_of_pos_left _ two_pos
  let := Val.aeval_zero_of_universal_vanishing
  refine ⟨_, growth_le_of_power_bound (FiniteEnumeration_5.operator_family_lipschitz_bound e hL hw hF hI) ?_, fun x => is_admissible_scalar.algebraic_independent_of_adjoin_eq_top _, fun κ hκ x => ?_⟩
  · refine (Nat.add_le_add_right hA _).trans ?_
    rw [Fintype.card_fin, ← hX]
    exact Nat.add_le_add_right (Nat.le_add_right _ _) _
  · exact FiniteEnumeration_5.finite_comparison_selector (h_loc_852 κ hκ) (ε x)

theorem valued_frame_estimate [Val] {P : IndexedFrame} {k σ₁ nR T OrbitChartFamily x : ℕ} {nhds_within_eq_of_generation_bounds sz : Bool → ℕ} {X differential_family_bound Q : Type}
    [Fintype X] [Fintype differential_family_bound] [Fintype Q] {E : (differential_family_bound → F) → DifferentialHeightData} {f : (X → F) → DifferentialHeightData}
    (h : indexed_frame_height_condition P k σ₁ nR nhds_within_eq_of_generation_bounds sz E f) (h0 : E 0 = 1)
    (hT : 10 ^ 8 ≤ T) (h1 : card Q * 2 ^ T ≤ P.Q) (h2 : 2 * k * P.σ ≤ σ₁ * (OrbitChartFamily * 2 ^ T))
    (h3 : (card Q + OrbitChartFamily + 1) * T ^ 5 ≤ x) (h4 : x ≤ 2 ^ T) (h5 : card Q * nR ≤ 2 ^ T) :
    FermionicVacuumRelations P.DifferentialGeneratingSystem P.i₀ P.c ⟨k, 0, 10 ^ 6 * (card Q * (sz false + nhds_within_eq_of_generation_bounds false * card differential_family_bound + nR + (k + 1) * T) +
            OrbitChartFamily * (sz true + nhds_within_eq_of_generation_bounds true * card differential_family_bound + nR + card X) + (k + 1) * T ^ 2) + 2 * x * T ^ 4,
            x * T ^ 2,
            card Q * (nR + nhds_within_eq_of_generation_bounds false * card differential_family_bound + 3 * T) + OrbitChartFamily * (nR + card X + nhds_within_eq_of_generation_bounds true * card differential_family_bound + 3 * T)⟩
      (indexed_height_data (T := T) (J := Q) f)
      (both (indexed_differential_height_data (J := Q ⊕ Fin OrbitChartFamily) (PrimeAdicLiftingHypotheses := Fin T ⊕ Fin T) (Kv := Fin nR ⊕ X))
        (indexed_height_data (J := Q × Fin (nhds_within_eq_of_generation_bounds false) ⊕ Fin OrbitChartFamily × Fin (nhds_within_eq_of_generation_bounds true)) E)) := by
  obtain ⟨R, _, scaled_pair_sum, V, hV, hR, h⟩ := h
  obtain ⟨R₀, n₀, s₀, v₀⟩ := h false
  obtain ⟨R₁, n₁, s₁, v₁⟩ := h true
  obtain ⟨e⟩ : Nonempty (R ↪ Fin nR) := Function.Embedding.nonempty_of_card_le (by simpa using hR)
  have hQ := Nat.mul_le_mul_left (card Q) hR
  have hB := Nat.mul_le_mul_left OrbitChartFamily hR
  have valuation_det_le_of_span : card (modular_matrix_space T × Fin OrbitChartFamily) = OrbitChartFamily * 2 ^ T := by simp [mul_comm]
  have hW : OrbitChartFamily ≤ 2 ^ T := by
    have := Nat.le_mul_of_pos_right OrbitChartFamily (pow_pos (by omega : 0 < T) 5)
    nlinarith [Nat.zero_le (card Q * T ^ 5)]
  open FiniteElimination in
  refine ⟨WittAuxiliaryPolynomial Q (Fin OrbitChartFamily) R X (Fin T ⊕ Fin T) (Fin (nhds_within_eq_of_generation_bounds false)) (Fin (nhds_within_eq_of_generation_bounds true)) differential_family_bound, inferInstance,
    relation_height_data (exists_bounded_projection_code finSumFinEquiv) scaled_pair_sum P.σ σ₁ R₀ R₁, differential_elimination_bound e, ?_,
    (adic_lifting_card_bound hV.1 finSumFinEquiv n₀ n₁ hT rfl (hQ.trans h5) (by simpa using h3) h4).mono ?_ le_rfl
      fun _ _ => rfl,
    fun z => ⟨by simpa using (admissible_relation_height s₀ s₁ z).exists_uniform_weight_power_bound, (admissible_relation_height s₀ s₁ z).f670928⟩,
    differential_elimination_formula e, fun h => ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul_left (card Q) (by omega : 2 ≤ T),
      Nat.mul_le_mul_left OrbitChartFamily (by omega : 2 ≤ T)]
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have a1 : 2 * k * (T + 1) ^ 2 ≤ 10 * ((k + 1) * T ^ 2) := by
      nlinarith [Nat.mul_le_mul_left k (by nlinarith : (T + 1) ^ 2 ≤ 4 * T ^ 2)]
    have a2 : card Q * ((k + 1) * (T + 1 + 1)) ≤ card Q * (2 * ((k + 1) * T)) :=
      Nat.mul_le_mul_left _ (by nlinarith [Nat.mul_le_mul_left (k + 1) (by omega : 2 ≤ T)])
    generalize (k + 1) * (T + 1 + 1) = a, (k + 1) * T = b, (k + 1) * T ^ 2 = c,
      2 * k * (T + 1) ^ 2 = d,
      nhds_within_eq_of_generation_bounds false * card differential_family_bound = u, nhds_within_eq_of_generation_bounds true * card differential_family_bound = v at *
    simp only [mul_add, mul_left_comm (card Q), mul_left_comm OrbitChartFamily, mul_assoc 2] at *
    omega
  · refine (hV.rw (h := h) (c := P.c) (m := 0) (Y := Unit) (Q := modular_matrix_space T × Q)
      (by simpa [mul_comm] using h1)
      (fun (_ : modular_matrix_space T → Q × X → F) (_ _ : Unit) _ => 1) (fun z _ _ _ q i => z q.1 (q.2, i))
      (fun _ _ _ _ => is_admissible_scalar.tendsto_of_flat_valuation_transfer.f670928) (by simp) le_rfl).congr (fun z _ _ => ?_) fun z _ _ => ?_
    · simp [indexed_height_data, Fintype.prod_prod_type]
    · open FiniteElimination in
      rw [differential_bound_of_injective hV.1 (valuation_det_le_of_span ▸ h2)
        (binary_encoding_inj_on _ (by rw [valuation_det_le_of_span, pow_add]; exact Nat.mul_le_mul_right _ hW)) e h0
        (fun κ a => v₀ κ (.inr a)) fun κ => v₁ κ (.inl rfl)]
      simp

def leading_sign_degree (d : ℕ) (v : Fin (d + 1) → F) : SignType × ℤ := (1, (integral_field_realization_norm_of_coords v : ℤ) - 2 ^ d)

theorem bounded_height_family_estimate [V : Val] {DifferentialGeneratingSystem : Frame} {T i c h D₁ m d k W : ℕ} {J differential_family_bound : Type} [Fintype J] [Fintype differential_family_bound]
    {E : (differential_family_bound → F) → DifferentialHeightData}
    (hE : ∀ x, isi_100 D₁ (E x) ≤ 2 ^ m ∧ LieSupportProjector 0 i (E x)) (h0 : 0 < D₁) (h1 : D₁ * m + m < 2 ^ d)
    (h2 : 2 ^ d ≤ DifferentialGeneratingSystem.D)
    (hV : ∀ j ≤ i, V.BaseChangeCompatibility j (leading_sign_degree d)) (h3 : card differential_family_bound + (i + 1) * (d + 1) + 3 ≤ k)
    (h4 : 2 * card J ≤ W * 2 ^ (2 * k))
    (hF : DifferentialGeneratingSystem.Flat i (i + 1) h) (hc : c + 2 * (card J * k + 1) * 2 ^ T + DifferentialGeneratingSystem.s ≤ h) :
    FermionicVacuumRelations DifferentialGeneratingSystem i c ⟨1, card J * k, 10 * (card J * k + 1), 0, card J * k + 1⟩ (indexed_height_data (T := T) (J := J) E)
      (differential_height_of_family (Q := Fin W) (J := Fin (2 ^ (2 * k))) (PrimeAdicLiftingHypotheses := Fin (k - 2)) (Kv := Fin 2)) := by
  exact ModularCombinatorics.pre hE h0 h1 h2 hV h3 h4 hF hc

end
end Ari_102.PolynomialEliminationData
