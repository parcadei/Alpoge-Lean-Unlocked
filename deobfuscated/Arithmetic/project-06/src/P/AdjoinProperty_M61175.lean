import P.NormKroneckerEqMul_M89961
import P.WeightMapDomain_M22378

noncomputable section
namespace w_arith.IntegralPoints_1
open Polynomial Ari_102.Pri_101.PolynomialElimination_2
open D (block_matrix_data triple_sub_one_mul_eq_zero not_independent_of_single_generator witt_constant_coeff_1 scalar_tower_polynomial_comparison block_polynomial_hom witt_coordinate_array three_to_five_index)

namespace intermediate_field_embeds_complex

section exists_surjective_witt_lift
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem block_hom_siegel_family_eq_coeff (a N : ℕ) (G : (WittVector p K)[X][X]) (m0 : WittVector p K) (i : ℕ) :
    block_polynomial_hom K (siegel_family_bound p K a N G i) = (witt_coordinate_pair_2 p K a N G m0 0).coeff i := by
  have h : block_polynomial_hom K (siegel_family_bound p K a N G i) = (WittVector.map (block_polynomial_hom K).toRingHom
      (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (triple_sub_one_mul_eq_zero p K) (ternary_polynomial_lift a N G))).coeff i := by
    rw [WittVector.map_coeff]
    rfl
  have hu : WittVector.map (block_polynomial_hom K).toRingHom ∘ triple_sub_one_mul_eq_zero p K = exists_universal_support_polynomial p not_independent_of_single_generator K ∘ three_to_five_index :=
    funext fun j => D.universal_polynomial_three_to_five j
  rw [h, MvPolynomial.eval₂_comp_left, D.witt_map_constant_comp, hu, witt_coordinate_pair_2, ← MvPolynomial.eval₂_rename]
  rfl

theorem cross_product_identity (a N : ℕ) (G : (WittVector p K)[X][X]) (m0 : WittVector p K) :
    (witt_coordinate_pair_2 p K a N G m0 1).coeff 0 = MvPolynomial.C (witt_constant_coeff_1 m0) -
      (MvPolynomial.X (scalar_tower_polynomial_comparison 3 0) * MvPolynomial.X (scalar_tower_polynomial_comparison 0 0) + MvPolynomial.X (scalar_tower_polynomial_comparison 4 0) * MvPolynomial.X (scalar_tower_polynomial_comparison 2 0)) := by
  have hc : ∀ x : WittVector p (Pol_101 K not_independent_of_single_generator), x.coeff 0 = WittVector.constantCoeff x := fun _ => rfl
  have hr : lie_representation_of_adjoint_generation a N G m0 1 = MvPolynomial.C m0 - MvPolynomial.X 3 * MvPolynomial.X 0 -
      MvPolynomial.X 4 * MvPolynomial.X 2 := rfl
  rw [witt_coordinate_pair_2, hr]
  simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X]
  rw [hc]
  simp only [map_sub, map_mul]
  simp only [← hc, WittVector.map_coeff]
  rw [sub_sub]
  rfl

theorem eval_siegel_family_eq_zero (a N : ℕ) (G : (WittVector p K)[X][X]) (m0 : WittVector p K)
    (ζ : Fin 5 → WittVector p K) (hζ : MvPolynomial.eval ζ (lie_representation_of_adjoint_generation a N G m0 0) = 0) (i : ℕ) (hi : i < 2) :
    MvPolynomial.eval (witt_coordinate_array ζ) (siegel_family_bound p K a N G i) = 0 := by
  have h1 : (WittVector.map (MvPolynomial.eval (witt_coordinate_array ζ))).comp (WittVector.map (MvPolynomial.C : K →+* block_matrix_data K)) =
      RingHom.id (WittVector p K) := by
    refine RingHom.ext fun x => WittVector.ext fun n => ?_
    simp [WittVector.map_coeff]
  have e1 : MvPolynomial.eval (witt_coordinate_array ζ) (siegel_family_bound p K a N G i) = (MvPolynomial.eval
      (fun j => WittVector.map (MvPolynomial.eval (witt_coordinate_array ζ)) (triple_sub_one_mul_eq_zero p K j)) (ternary_polynomial_lift a N G)).coeff i := by
    rw [siegel_family_bound, ← WittVector.map_coeff, MvPolynomial.eval₂_comp_left, h1]
    rfl
  have e2 : MvPolynomial.eval (ζ ∘ three_to_five_index) (ternary_polynomial_lift a N G) = 0 := by
    rw [← MvPolynomial.eval_rename]
    exact hζ
  have spe_100 := D.truncate_eval_eq 2 (ternary_polynomial_lift a N G)
    (fun j => WittVector.map (MvPolynomial.eval (witt_coordinate_array ζ)) (triple_sub_one_mul_eq_zero p K j)) (ζ ∘ three_to_five_index) fun j => by
      refine TruncatedWittVector.ext fun k => ?_
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
      fin_cases k <;> simp [D.triple_sub_one_mul_eq_zero, witt_coordinate_array]
  rw [e1, ← WittVector.coeff_truncate _ ⟨i, hi⟩, spe_100, e2, WittVector.coeff_truncate]
  exact WittVector.zero_coeff _ _ _
end exists_surjective_witt_lift

theorem exponent_table_block_estimate {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (ω : Fin 5 → ℝ) (w : Fin 3 × Fin 2 → ℕ) (c : ℝ)
    (hω : ∀ v : Fin 3 × Fin 2, ω (three_to_five_index v.1) * exists_monic_division_degree_bound p (scalar_tower_polynomial_comparison (three_to_five_index v.1) v.2) ≤ (w v : ℝ) / c)
    {e : ℕ} {P : block_matrix_data K} (hP : P.IsWeightedHomogeneous w e) :
    block_polynomial_hom K P ∈ weight_filtration_1 p not_independent_of_single_generator K ω ((e : ℝ) / c) := by
  rw [weight_filtration_1, MvPolynomial.mem_restrictSupport_iff]
  intro m hm
  have hm' : (MvPolynomial.rename (fun v : Fin 3 × Fin 2 => scalar_tower_polynomial_comparison (three_to_five_index v.1) v.2) P).coeff m ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hm
  obtain ⟨u, rfl, hu⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ hm'
  rw [Set.mem_ofPred_eq, finrank_adjoin_le_card_of_galois_labels, D.weight_map_domain_2, ← hP hu]
  simp only [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, smul_eq_mul, Nat.cast_mul, nsmul_eq_mul,
    Finset.sum_div, Function.comp_apply]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hω v) (Nat.cast_nonneg _)

theorem normalized_exponent_eq_ratio (a N p : ℕ) (hp : (p : ℝ) ≠ 0) (hN : (N : ℝ) ≠ 0) (v : Fin 3 × Fin 2) :
    wt a N (three_to_five_index v.1) * exists_monic_division_degree_bound p (scalar_tower_polynomial_comparison (three_to_five_index v.1) v.2) = (norm_kronecker_eq_mul (exponent_triple a N) p v : ℝ) / (p * (2 * N)) := by
  obtain ⟨j, l⟩ := v
  fin_cases j <;> fin_cases l <;> simp [wt, exponent_triple, norm_kronecker_eq_mul, three_to_five_index, scalar_tower_polynomial_comparison, exists_monic_division_degree_bound] <;> (try field_simp) <;> (try ring_nf) <;> (try simp)

theorem norm_transformed_le_div_prime (a N p : ℕ) (hp : (p : ℝ) ≠ 0) (ha : 1 ≤ a) (hN : 1 ≤ N) (v : Fin 3 × Fin 2) :
    (1 : Fin 5 → ℝ) (three_to_five_index v.1) * exists_monic_division_degree_bound p (scalar_tower_polynomial_comparison (three_to_five_index v.1) v.2) ≤ (norm_kronecker_eq_mul (exponent_triple a N) p v : ℝ) / p := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : (0 : ℝ) < p := lt_of_le_of_ne (Nat.cast_nonneg p) (Ne.symm hp)
  have h0 : ∀ l, exists_monic_division_degree_bound p (scalar_tower_polynomial_comparison l 0) = 1 / p := fun l => by
    simp only [exists_monic_division_degree_bound, scalar_tower_polynomial_comparison, D.not_independent_of_single_generator, Fin.val_zero, zero_add, pow_one]; field_simp
  have h1 : ∀ l, exists_monic_division_degree_bound p (scalar_tower_polynomial_comparison l 1) = 1 := fun l => by
    simp only [exists_monic_division_degree_bound, scalar_tower_polynomial_comparison, D.not_independent_of_single_generator, Fin.val_one]; field_simp
  obtain ⟨j, l⟩ := v
  fin_cases j <;> fin_cases l <;> simp [exponent_triple, norm_kronecker_eq_mul, three_to_five_index, h0, h1] <;>
    first | done | (rw [div_le_div_iff_of_pos_right hpos]; nlinarith) | nlinarith |
      (rw [le_div_iff₀ hpos]; nlinarith) | (rw [h_arg_7678 hpos]; nlinarith) |
      (field_simp; nlinarith)

end intermediate_field_embeds_complex

open intermediate_field_embeds_complex in
theorem adjoin_property : intermediate_field_embeds_complex := by
  intro p _ K _ a N G m0 ζ
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine ⟨fun i _ => block_hom_siegel_family_eq_coeff a N G m0 i, cross_product_identity a N G m0, D.eval_block_polynomial ζ,
    fun h i hi => eval_siegel_family_eq_zero a N G m0 ζ h i hi, fun ha hN e P hP => ⟨?_, ?_⟩, D.block_generator_eq_pow⟩
  · have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    exact exponent_table_block_estimate _ _ _ (fun      v => (normalized_exponent_eq_ratio a N p hp hN' v).le) hP
  · exact exponent_table_block_estimate _ _ _ (norm_transformed_le_div_prime a N p hp ha hN) hP

end w_arith.IntegralPoints_1
