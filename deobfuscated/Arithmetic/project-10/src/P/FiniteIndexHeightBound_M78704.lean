module

public import P.GenericPointDegreeComparison_M58773
public import P.ExistsCombinedThetaData_M77173
import P.ReindexWitnessFunction_M72843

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
attribute [local instance] Val.aeval_zero_of_universal_vanishing
open FiniteFamilies_6

theorem finite_index_height_bound (T k : ℕ) (Q J PrimeAdicLiftingHypotheses Kv : Type) [Fintype Q] [Fintype J] [Fintype PrimeAdicLiftingHypotheses] [Fintype Kv] (blo_104 : card J ≤ 2 ^ k) :
    joint_complexity_bound (card Q * card J * (card Kv + 2 * k + 3)) 0 (card Q * card J * (card Kv + 2 * k + 2))
      (modular_differential_height (T := T) (Q := Q) (J := J) (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses) (Kv := Kv))
      (differential_height_of_family (Q := Q) (J := J) (PrimeAdicLiftingHypotheses := Unit ⊕ PrimeAdicLiftingHypotheses) (Kv := Kv ⊕ Bool × Fin (k + 1))) := by
  obtain ⟨A, _, L, r, h1, h2, h3, h4⟩ := exists_bounded_joint_filtration (J := J) (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses) (Kv := Kv) blo_104
  have H : height_comparison _ _ IntegralFieldRealization Deduction_1 := ⟨A, _, L, fun x i => x (r i), h1, h2, h3, fun _ => .exists_complex_lattice_realization _, h4⟩
  rw [mul_assoc, mul_assoc]
  exact (H.witt_filtration_finset_prod Q).product_joint_complexity_bound T

private lemma combined_degree_estimate {G β L n d b τ₁ τ₂ : ℕ} (period_function_space : 0 < G) (h_ne_zero_720 : 0 < β) (n0 : 0 < n) (h_loc_19327 : 0 < L * d)
    (hb : L * d ≤ b) :
    1 + (10 ^ 7 * (G * n * β * b) + L * (G * (n * β * (5 * (d + τ₁) + 3)) + G * n * (5 * (d + τ₂) + 3))) ≤
      10 ^ 8 * (L + 1) * (G * n * β) * (b + τ₁ + τ₂) ∧
    1 + L * (2 * (G * n * β * b) + (G * (n * β * τ₁) + G * n * τ₂)) ≤ 10 * L * (G * n * β) * (b + τ₁ + τ₂) := by
  have L1 : 0 < L := Nat.pos_of_mul_pos_right h_loc_19327
  have d1 : d ≤ b := (Nat.le_mul_of_pos_left d L1).trans hb
  have evr_100 : 0 < b := by omega
  have v1 : G * n ≤ G * n * β := Nat.le_mul_of_pos_right _ h_ne_zero_720
  have v0 : 0 < G * n * β := by positivity
  have e : ∀ t, G * (n * β * t) = G * n * β * t := fun t => by ring
  rw [e, e]
  generalize G * n * β = V at *
  generalize G * n = U at *
  obtain ⟨w, hw⟩ : ∃ w, w = b + τ₁ + τ₂ := ⟨_, rfl⟩
  have com_109 : 1 ≤ V * w := Nat.mul_pos v0 (by omega)
  have shifted_commutator_sandwich_eq_zero : V * b ≤ V * w := by gcongr; omega
  have mul_106 : V * (5 * (d + τ₁) + 3) ≤ V * (8 * w) := by gcongr; omega
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : U * (5 * (d + τ₂) + 3) ≤ V * (8 * w) := by gcongr; omega
  have scaled_product_le_scaled_sq : V * τ₁ ≤ V * w := by gcongr; omega
  have connected_invariant_open_comparison : U * τ₂ ≤ V * w := by gcongr; omega
  have card_orthogonal_set_le : V * w ≤ L * (V * w) := Nat.le_mul_of_pos_left _ L1
  have differential_generating_system_seven := Nat.mul_le_mul_left L (show V * (5 * (d + τ₁) + 3) + U * (5 * (d + τ₂) + 3) ≤ 16 * (V * w) by linarith)
  have differential_generating_system_2 := Nat.mul_le_mul_left L (show 2 * (V * b) + (V * τ₁ + U * τ₂) ≤ 4 * (V * w) by linarith)
  rw [← hw]
  exact ⟨by linarith, by linarith⟩

theorem cardinality_parameter_estimate {T G β L B n d b τ₁ τ₂ : ℕ} (Q J PrimeAdicLiftingHypotheses Kv : Type) [Fintype Q] [Fintype J] [Fintype PrimeAdicLiftingHypotheses] [Fintype Kv]
    (period_function_space : 0 < G) (h_ne_zero_720 : 0 < β) (constantZero_1 : 0 < B) (blo_104 : card J ≤ G * B * β) (wed_100 : card PrimeAdicLiftingHypotheses + card Kv + 1 ≤ L * d)
    (hb : L * d + card PrimeAdicLiftingHypotheses + card Kv + 1 ≤ b) (hn : B + L * 2 ^ d ≤ n) (h1 : n * β ≤ 2 ^ τ₁) (h2 : G * n ≤ 2 ^ τ₂) :
    joint_complexity_bound (10 ^ 8 * (L + 1) * card Q * (G * n * β) * (b + τ₁ + τ₂)) 0
      (10 * L * card Q * (G * n * β) * (b + τ₁ + τ₂)) (differential_height_of_family (T := T) (Q := Q) (J := J) (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses) (Kv := Kv))
      (both (modular_differential_height (Q := Q × Fin L × Fin G) (J := Fin (2 * (n * β))) (PrimeAdicLiftingHypotheses := Fin τ₁) (Kv := Fin b))
        (modular_differential_height (Q := Q × Fin L) (J := Fin (2 * (G * n))) (PrimeAdicLiftingHypotheses := Fin τ₂) (Kv := Fin (β * b)))) := by
  obtain ⟨G, rfl⟩ := Nat.exists_eq_add_one.2 period_function_space
  obtain ⟨β, rfl⟩ := Nat.exists_eq_add_one.2 h_ne_zero_720
  obtain ⟨B, rfl⟩ := Nat.exists_eq_add_one.2 constantZero_1
  have H := (combine_block_bounds (J := J) (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses) (Kv := Kv) (integral_field_realization_bounds b d h1) (integral_field_realization_bounds ((β + 1) * b) d h2) blo_104 (by omega)
    (by omega) hn).witt_filtration_finset_prod Q
  have H' := H.target (g' := exi_114 (exists_uniform_card_bound Q (exists_uniform_card_bound (Fin L) (exists_uniform_card_bound (Fin (G + 1)) IntegralFieldRealization))) (exists_uniform_card_bound Q (exists_uniform_card_bound (Fin L) IntegralFieldRealization)))
    (fun y k => y (k.elim (fun k => (k.1, k.2.1, .inl k.2.2)) fun k => (k.1, k.2.1, .inr k.2.2))) (fun _ => .exists_complex_lattice_realization _)
    fun y => by simp only [exi_114, exists_uniform_card_bound, prod_mul_distrib, Sum.elim_inl, Sum.elim_inr]
  have H'' := H'.target (g' := exi_114 (exists_uniform_card_bound (Q × Fin L × Fin (G + 1)) IntegralFieldRealization) (exists_uniform_card_bound (Q × Fin L) IntegralFieldRealization))
    (fun y k => y (k.map (fun k => (k.1.1, k.1.2.1, k.1.2.2, k.2)) fun k => (k.1.1, k.1.2, k.2))) (fun _ => .exists_complex_lattice_realization _)
    fun y => by simp only [exi_114, exists_uniform_card_bound, Fintype.prod_prod_type, Sum.map_inl, Sum.map_inr]
  obtain ⟨c1, c2⟩ := combined_degree_estimate (τ₁ := τ₁) (τ₂ := τ₂) period_function_space h_ne_zero_720 (show 0 < n by omega)
    (show 0 < L * d by omega) (show L * d ≤ b by omega)
  have C := (H''.mono (Nat.mul_le_mul_left _ c1) (Nat.mul_le_mul_left _ c2)).product_joint_complexity_bound T
  simp only [exi_114, prod_mul_distrib] at C
  exact C.mono (le_of_eq (by ring)) le_rfl (le_of_eq (by ring))

end
end Ari_102.PolynomialEliminationData
