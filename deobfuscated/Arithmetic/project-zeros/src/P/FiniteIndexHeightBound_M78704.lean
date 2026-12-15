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

theorem finite_index_height_bound (T k : ℕ) (Q J PrimeAdicLiftingHypotheses Kv : Type) [Fintype Q] [Fintype J] [Fintype PrimeAdicLiftingHypotheses] [Fintype Kv]
    (blo_104 : card J ≤ 2 ^ k) :
    joint_complexity_bound (card Q * card J * (card Kv + 2 * k + 3)) 0
      (card Q * card J * (card Kv + 2 * k + 2))
      (modular_differential_height (T := T) (Q := Q) (J := J) (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses) (Kv := Kv))
      (differential_height_of_family (Q := Q) (J := J) (PrimeAdicLiftingHypotheses := Unit ⊕ PrimeAdicLiftingHypotheses) (Kv := Kv ⊕ Bool × Fin (k + 1))) := by
  obtain ⟨A, _, L, r, hA, hL, hs, e⟩ := exists_bounded_joint_filtration (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses) (Kv := Kv) blo_104
  exact ((height_comparison.witt_filtration_finset_prod Q ⟨A, _, L, fun z i => z (r i), hA, hL, hs, fun i => Comp.depends_on_one_coordinate.exists_complex_lattice_realization _, e⟩).product_joint_complexity_bound
    T).mono (mul_assoc ..).ge le_rfl (mul_assoc ..).ge

private lemma combined_degree_estimate {G β L n d b τ₁ τ₂ : ℕ} (period_function_space : 0 < G) (h_ne_zero_720 : 0 < β) (n0 : 0 < n)
    (h_loc_19327 : 0 < L * d) (hb : L * d ≤ b) :
    1 + (10 ^ 7 * (G * n * β * b) +
        L * (G * (n * β * (5 * (d + τ₁) + 3)) + G * n * (5 * (d + τ₂) + 3))) ≤
      10 ^ 8 * (L + 1) * (G * n * β) * (b + τ₁ + τ₂) ∧
    1 + L * (2 * (G * n * β * b) + (G * (n * β * τ₁) + G * n * τ₂)) ≤
      10 * L * (G * n * β) * (b + τ₁ + τ₂) := by
  have hL : 0 < L := Nat.pos_of_ne_zero (by rintro rfl; simp at h_loc_19327)
  have hd := (Nat.le_mul_of_pos_left d hL).trans hb
  have hU : G * n ≤ G * n * β := Nat.le_mul_of_pos_right _ h_ne_zero_720
  simp only [show ∀ x, G * (n * β * x) = G * n * β * x from fun x => by ring]
  generalize hw : b + τ₁ + τ₂ = w
  have P : 0 < G * n * β * w := Nat.mul_pos (by positivity) (by omega)
  generalize G * n * β = V at hU P ⊢
  have shifted_commutator_sandwich_eq_zero : V * (5 * (d + τ₁) + 3) ≤ V * (8 * w) := Nat.mul_le_mul_left _ (by omega)
  have mul_106 : G * n * (5 * (d + τ₂) + 3) ≤ V * (8 * w) := Nat.mul_le_mul hU (by omega)
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : V * (2 * b + τ₁) ≤ V * (3 * w) := Nat.mul_le_mul_left _ (by omega)
  have scaled_product_le_scaled_sq : G * n * τ₂ ≤ V * w := Nat.mul_le_mul hU (by omega)
  constructor <;> nlinarith [Nat.mul_le_mul_left L (add_le_add shifted_commutator_sandwich_eq_zero mul_106),
    Nat.mul_le_mul_left L (add_le_add ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq), Nat.mul_le_mul_left L P]

theorem cardinality_parameter_estimate {T G β L B n d b τ₁ τ₂ : ℕ} (Q J PrimeAdicLiftingHypotheses Kv : Type) [Fintype Q] [Fintype J]
    [Fintype PrimeAdicLiftingHypotheses] [Fintype Kv] (period_function_space : 0 < G) (h_ne_zero_720 : 0 < β) (constantZero_1 : 0 < B) (blo_104 : card J ≤ G * B * β)
    (wed_100 : card PrimeAdicLiftingHypotheses + card Kv + 1 ≤ L * d) (hb : L * d + card PrimeAdicLiftingHypotheses + card Kv + 1 ≤ b)
    (hn : B + L * 2 ^ d ≤ n) (h1 : n * β ≤ 2 ^ τ₁) (h2 : G * n ≤ 2 ^ τ₂) :
    joint_complexity_bound (10 ^ 8 * (L + 1) * card Q * (G * n * β) * (b + τ₁ + τ₂)) 0
      (10 * L * card Q * (G * n * β) * (b + τ₁ + τ₂))
      (differential_height_of_family (T := T) (Q := Q) (J := J) (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses) (Kv := Kv))
      (both
        (modular_differential_height (Q := Q × Fin L × Fin G) (J := Fin (2 * (n * β))) (PrimeAdicLiftingHypotheses := Fin τ₁) (Kv := Fin b))
        (modular_differential_height (Q := Q × Fin L) (J := Fin (2 * (G * n))) (PrimeAdicLiftingHypotheses := Fin τ₂) (Kv := Fin (β * b)))) := by
  obtain _ | G := G; · omega
  obtain _ | β := β; · omega
  obtain _ | B := B; · omega
  have bilinear_operation_bound := combined_degree_estimate (L := L) (n := n) (b := b) (d := d) (τ₁ := τ₁) (τ₂ := τ₂) period_function_space h_ne_zero_720
    (by omega) (by omega) (by omega)
  have H := ((combine_block_bounds (J := J) (PrimeAdicLiftingHypotheses := PrimeAdicLiftingHypotheses) (Kv := Kv) (L := L) (B := B) (integral_field_realization_bounds b d h1)
    (integral_field_realization_bounds ((β + 1) * b) d h2) blo_104 (by omega) (by omega) hn).witt_filtration_finset_prod Q).target
    (fun y k => y (Sum.elim (fun p => (p.1.1, p.1.2.1, .inl (p.1.2.2, p.2)))
      (fun p => (p.1.1, p.1.2, .inr p.2)) k)) (fun _ => Comp.depends_on_one_coordinate.exists_complex_lattice_realization _)
    (g' := exi_114
      (exists_uniform_card_bound (Q × Fin L × Fin (G + 1))
        (IntegralFieldRealization (J := Fin (2 * (n * (β + 1)))) (PrimeAdicLiftingHypotheses := Fin τ₁) (Kv := Fin b)))
      (exists_uniform_card_bound (Q × Fin L)
        (IntegralFieldRealization (J := Fin (2 * ((G + 1) * n))) (PrimeAdicLiftingHypotheses := Fin τ₂) (Kv := Fin ((β + 1) * b)))))
    fun y => by simp [exists_uniform_card_bound, exi_114, prod_mul_distrib, Fintype.prod_prod_type]
  refine joint_complexity_bound.mono ?_ ((Nat.mul_le_mul_left (card Q) bilinear_operation_bound.1).trans_eq (by ring)) le_rfl
    ((Nat.mul_le_mul_left (card Q) bilinear_operation_bound.2).trans_eq (by ring))
  obtain ⟨A, _, L', r, hA, hL, hs, hr, e⟩ := H.product_joint_complexity_bound T
  exact ⟨A, _, L', r, hA, hL, hs, hr, fun x =>
    (e x).trans (by simp only [both, modular_differential_height, exi_114, exists_uniform_card_bound, prod_mul_distrib])⟩

end
end Ari_102.PolynomialEliminationData
