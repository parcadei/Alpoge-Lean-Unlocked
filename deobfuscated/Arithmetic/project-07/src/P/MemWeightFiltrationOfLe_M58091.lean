import P.PrimeSubmoduleBound_M80970

noncomputable section
namespace w_arith.A
open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm
open Ari_102.Pri_101.PrimeSupport_2 (ex)

namespace PolynomialRenaming

section deg
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

omit [Fact p.Prime] in
theorem weighted_rank_congr {ω ω' : ι → ℝ} {a : Mat_100 dep} (h : ∀ v ∈ a.support, ω v.1.1 = ω' v.1.1) :
    finrank_adjoin_le_card_of_galois_labels p ω a = finrank_adjoin_le_card_of_galois_labels p ω' a := by
  simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply]
  exact Finsupp.sum_congr fun v wed_100 => by rw [h v wed_100]

omit [Fact p.Prime] in
theorem adjoint_weight_zero (a : Mat_100 dep) : finrank_adjoin_le_card_of_galois_labels p (0 : ι → ℝ) a = 0 := by
  simp [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum]

theorem monomial_one_mem_weight_filtration {K : Type} [Field K] (ω : ι → ℝ) (a : Mat_100 dep) {γ : ℝ} (h : finrank_adjoin_le_card_of_galois_labels p ω a ≤ γ) :
    (monomial a (1 : K) : Pol_101 K dep) ∈ weight_filtration_1 p dep K ω γ :=
  mem_iff_support_weight_le.2 fun b hb => by rw [Finset.mem_singleton.1 (support_monomial_subset hb)]; exact h

theorem mem_weight_filtration_of_le_6 {K : Type} [Field K] {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : Pol_101 K dep}
    (hQ : Q ∈ weight_filtration_1 p dep K ω γ) : Q ∈ weight_filtration_1 p dep K ω γ' :=
  mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hQ a ha).trans h
end deg

def reindex_block_relation {r m : ℕ} (w : RelationTerm (block_index r m)) : RelationTerm (fun _ : Fin 7 => m + 1) :=
  ⟨(if w.1.1 = IntegralLieBracketBasis.exi_122 then 1 else 0, w.1.2), w.2⟩

theorem rational_block_span_bound (p : ℕ) {r m : ℕ} (A : Mat_100 (block_index r m)) :
    finrank_adjoin_le_card_of_galois_labels p (1 : Fin 7 → ℝ) (Finsupp.mapDomain reindex_block_relation A) = finrank_adjoin_le_card_of_galois_labels p (1 : IntegralLieBracketBasis r → ℝ) A := by
  simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index]
  · rfl
  · intro b; simp
  · intro b m1 dot_product_singleton_words; exact add_smul _ _ _

def decode_assignment (p r m : ℕ) : Mat_100 (block_index r m) :=
  ∑ v : Fin 3, ∑ j : Fin (r ^ 2 + 1), Finsupp.single (block_relation_term_1 (IntegralLieBracketBasis.u v j)) ((ex r j - 1) * p ^ m)

theorem assignment_index_eq_iff {r m : ℕ} {v v' : Fin 3} {j j' : Fin (r ^ 2 + 1)} :
    (block_relation_term_1 (m := m) (IntegralLieBracketBasis.u v' j') : RelationTerm (block_index r m)) = block_relation_term_1 (IntegralLieBracketBasis.u v j) ↔ v' = v ∧ j' = j := by
  constructor
  · intro h
    have := congrArg (fun w : RelationTerm (block_index r m) => w.1.1) h
    simpa [block_relation_term_1] using this
  · rintro ⟨rfl, rfl⟩; rfl

theorem decode_assignment_at_encoded_index (p : ℕ) {r m : ℕ} (v : Fin 3) (j : Fin (r ^ 2 + 1)) :
    decode_assignment p r m (block_relation_term_1 (IntegralLieBracketBasis.u v j)) = (ex r j - 1) * p ^ m := by
  simp [decode_assignment, Finsupp.finsetSum_apply, Finsupp.single_apply, assignment_index_eq_iff, ite_and]

theorem decode_assignment_eq_zero_of_not_encoded (p : ℕ) {r m : ℕ} (w : RelationTerm (block_index r m)) (hw : ∀ v j, block_relation_term_1 (IntegralLieBracketBasis.u v j) ≠ w) :
    decode_assignment p r m w = 0 := by
  simp [decode_assignment, Finsupp.finsetSum_apply, Finsupp.single_apply, hw]

theorem mapped_weight_monomial (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) :
    disjoint_average_norm_dist_bounds p (block_index r m) K (map (Int.castRingHom K) (local_exponent_sum_sub_correction r)) = monomial (decode_assignment p r m) 1 := by
  simp only [decode_assignment, monomial_sum_one, ← X_pow_eq_monomial, local_exponent_sum_sub_correction, map_prod, map_pow, map_X]
  refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun j _ => ?_
  simp only [disjoint_average_norm_dist_bounds, aeval_X, exists_universal_support_polynomial, WittVector.coeff_mk, block_index, Nat.add_sub_cancel, dif_pos (Nat.succ_pos m)]
  rw [← pow_mul, mul_comm]
  rfl

end PolynomialRenaming

open PolynomialRenaming in
theorem prime_submodule_criterion_1 : equivariant_polynomial_condition := by
  intro hR h_loc_24376 p _ r s l m k Q hr hl hk h_loc_3705 h_loc_14095 int_109
  obtain ⟨h1, h2, h3, h4, h5⟩ := h_loc_24376 p r m hr
  set D1 : ℝ := ((2 * cross_ratios_in_subfield m * (l + s) : ℕ) : ℝ) with hD1
  set period_function_space : ℕ := cross_ratios_in_subfield m * (l - (2 * s + 1)) with h_arg_2368
  have rea_104 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have he0 : (r : ℝ) + 2 ≤ 6 * (r : ℝ) ^ 4 := by
    have h_loc_24669 : (1 : ℝ) ≤ (r : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    have h_loc_2751 : (r : ℝ) ^ 4 = r * r ^ 3 := by ring
    nlinarith
  have hD0 : (0 : ℝ) ≤ D1 := Nat.cast_nonneg _
  have hne_106 : (period_function_space : ℝ) ≤ D1 := by
    rw [hD1]
    exact_mod_cast (show period_function_space ≤ 2 * cross_ratios_in_subfield m * (l + s) by
      calc period_function_space ≤ cross_ratios_in_subfield m * (2 * (l + s)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * cross_ratios_in_subfield m * (l + s) := by ring)
  have h_le_8571 : ((cross_ratio_block_bound r s l m : ℕ) : ℝ) = 3 * (6 * (r : ℝ) ^ 4) * D1 := by
    rw [hD1]; simp only [cross_ratio_block_bound]; push_cast; ring
  have h_le_515 : ((cross_ratio_block_bound r s l m : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
  have hx : ((((r + 1) * (2 * cross_ratios_in_subfield m * (l + s)) : ℕ) : ℝ)) = ((r : ℝ) + 1) * D1 := by
    rw [hD1]; push_cast; ring
  have val_151 : 1 ≤ k := by
    refine le_trans ?_ hk
    unfold cross_ratio_block_bound
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.mul_pos (by norm_num) (pow_pos (by omega) 4)))
      (Nat.mul_pos (Nat.mul_pos (by norm_num) (by unfold cross_ratios_in_subfield; positivity)) (by omega))
  have scaled_corrections_mem_valuation_subring : ((r : ℝ) + 2) * D1 ≤ 6 * (r : ℝ) ^ 4 * D1 := mul_le_mul_of_nonneg_right he0 hD0
  have h_loc_7313 : 0 ≤ (r : ℝ) * D1 := mul_nonneg (Nat.cast_nonneg _) hD0
  have bounded_field_representation_one : ∀ l' : IntegralLieBracketBasis r, (0 : ℝ) ≤ (1 : IntegralLieBracketBasis r → ℝ) l' := fun _ => by simp
  have hfix : ∀ b : Mat_100 (block_index r m), (∀ w ∈ b.support, w.1.1 ∉ ({IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122} : Finset (IntegralLieBracketBasis r))) →
      triangular_coordinate_shear p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m (monomial b 1) = monomial b 1 := by
    intro b hb
    rw [aeval_unique (triangular_coordinate_shear p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m), aeval_monomial, monomial_eq, map_one, C_1, one_mul,
      one_mul]
    refine Finsupp.prod_congr fun w hw => ?_
    have hy := hb _ hw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    exact congrArg (· ^ b w) (h3 w.1.1 w.1.2 w.2 hy.1 hy.2)
  have hab : (IntegralLieBracketBasis.exists_polynomial_circuit_coefficients : IntegralLieBracketBasis r) ≠ IntegralLieBracketBasis.exi_122 := by simp [IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122]
  have key : ∀ a ∈ (vector_covector_operator p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m Q).support,
      triangular_coordinate_shear p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m (monomial a 1) ∈
        (Submodule.span (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) {idempotent_block_polynomial p _ r m IntegralLieBracketBasis.exists_bounded_degree_map ^ period_function_space} ⊔
          witt_relation_span p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m k) * weight_filtration_1 p (block_index r m) _ 1 (cross_ratio_block_bound r s l m) := by
    intro a ha
    obtain ⟨hs1, det_eq_weight_two_minor⟩ := h5 _ _ Q hD0 h_loc_3705 h_loc_14095
    have h_loc_23138 := mem_iff_support_weight_le.1 hs1 a ha
    have h_loc_14802 := mem_iff_support_weight_le.1 det_eq_weight_two_minor a ha
    rw [hx] at h_loc_23138
    obtain ⟨A, hA⟩ : ∃ A, A = a.filter (fun w => w.1.1 ∈ ({IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122} : Finset (IntegralLieBracketBasis r))) := ⟨_, rfl⟩
    obtain ⟨R, h_loc_18331⟩ : ∃ R, R = a.filter (fun w => ¬ w.1.1 ∈ ({IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122} : Finset (IntegralLieBracketBasis r))) := ⟨_, rfl⟩
    have h_loc_9918 : A + R = a := by rw [hA, h_loc_18331]; exact Finsupp.filter_pos_add_filter_neg a _
    have h_mem_1159 : ∀ w ∈ A.support, w.1.1 ∈ ({IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122} : Finset (IntegralLieBracketBasis r)) := by
      intro w hw; rw [hA, Finsupp.support_filter, Finset.mem_filter] at hw; exact hw.2
    have h_mem_1131 : ∀ w ∈ R.support, w.1.1 ∉ ({IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122} : Finset (IntegralLieBracketBasis r)) := by
      intro w hw; rw [h_loc_18331, Finsupp.support_filter, Finset.mem_filter] at hw; exact hw.2
    have h_loc_624 : finrank_adjoin_le_card_of_galois_labels p 1 A = finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, IntegralLieBracketBasis.exi_122}) a := by
      rw [← h_loc_9918, support_partial_degree_add, weighted_rank_congr (ω' := 0) (a := R) (fun w hw => by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, h_mem_1131 w hw]),
        adjoint_weight_zero, add_zero]
      exact weighted_rank_congr fun w hw => by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, h_mem_1159 w hw]
    have deriv_eq_sum_of_weighted_sum : finrank_adjoin_le_card_of_galois_labels p 1 a = finrank_adjoin_le_card_of_galois_labels p 1 A + finrank_adjoin_le_card_of_galois_labels p 1 R := by rw [← h_loc_9918, support_partial_degree_add]
    have h_le_2680 : 0 ≤ finrank_adjoin_le_card_of_galois_labels p 1 A := degree_nonneg_of_effective bounded_field_representation_one A
    have h_le_6463 : 0 ≤ finrank_adjoin_le_card_of_galois_labels p 1 R := degree_nonneg_of_effective bounded_field_representation_one R
    have h_le_1245 : finrank_adjoin_le_card_of_galois_labels p 1 A ≤ D1 := h_loc_624 ▸ h_loc_14802
    have hsplit : triangular_coordinate_shear p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m (monomial a 1) =
        triangular_coordinate_shear p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m (monomial A 1) * monomial R 1 := by
      have : (monomial a (1 : Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) : Pol_101 (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (block_index r m)) =
          monomial A 1 * monomial R 1 := by rw [monomial_mul, one_mul, h_loc_9918]
      rw [this, map_mul, hfix R h_mem_1131]
    have h_loc_5107 : triangular_coordinate_shear p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m (monomial A 1) ∈
        weight_filtration_1 p (block_index r m) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (6 * r ^ 4 * finrank_adjoin_le_card_of_galois_labels p 1 A) :=
      h4 _ _ h_le_2680 (monomial_one_mem_weight_filtration _ _ le_rfl)
    have h_loc_10077 : ev (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : Fin 7 => m + 1) (witt_lift_of_constraints p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m)
        (monomial (Finsupp.mapDomain reindex_block_relation A) 1) = triangular_coordinate_shear p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m (monomial A 1) := by
      rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod_mapDomain_index,
        aeval_unique (triangular_coordinate_shear p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m), aeval_monomial, map_one, one_mul]
      · refine Finsupp.prod_congr fun w hw => ?_
        have hy := h_mem_1159 _ hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        show ((witt_lift_of_constraints p _ r m (reindex_block_relation w).1.1).coeff w.1.2) ^ A w = triangular_coordinate_shear p _ r m (X w) ^ A w
        rcases hy with hy | hy
        · have exists_norm_reduction : w = (⟨(IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, w.1.2), w.2⟩ : RelationTerm (block_index r m)) := Subtype.ext (Prod.ext hy rfl)
          have e := (h2 w.1.2 w.2).1
          rw [← exists_norm_reduction] at e
          rw [e]
          simp only [reindex_block_relation, hy, if_neg hab]
        · have exists_norm_reduction : w = (⟨(IntegralLieBracketBasis.exi_122, w.1.2), w.2⟩ : RelationTerm (block_index r m)) := Subtype.ext (Prod.ext hy rfl)
          have e := (h2 w.1.2 w.2).2
          rw [← exists_norm_reduction] at e
          rw [e]
          simp only [reindex_block_relation, hy, if_true]
      · intro b; simp
      · intro b m1 dot_product_singleton_words; exact pow_add _ _ _

    rcases int_109 a ha with hz | hz
    ·
      have hmem : triangular_coordinate_shear p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m (monomial A 1) ∈ witt_relation_span p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m k := by
        rw [← h_loc_10077]
        unfold witt_relation_span associated_submodule_2
        refine Submodule.mem_map.2 ⟨monomial (Finsupp.mapDomain reindex_block_relation A) 1, Submodule.mem_inf.2 ⟨?_, ?_⟩, rfl⟩
        · exact mem_filtration_iff_support.2 fun b hb => by
            rw [Finset.mem_singleton.1 (support_monomial_subset hb), rational_block_span_bound, h_loc_624]; exact hz
        · refine monomial_one_mem_weight_filtration _ _ ?_
          rw [rational_block_span_bound]
          linarith
      rw [hsplit]
      refine Submodule.mul_mem_mul (Submodule.mem_sup_right hmem) (monomial_one_mem_weight_filtration _ _ ?_)
      linarith
    ·
      obtain ⟨g, h_arg_11927⟩ : ∃ g, g = disjoint_average_norm_dist_bounds p (block_index r m) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (map (Int.castRingHom _) (local_exponent_sum_sub_correction r)) :=
        ⟨_, rfl⟩
      have hle : period_function_space • decode_assignment p r m ≤ R := by
        refine Finsupp.le_def.2 fun w => ?_
        rw [Finsupp.smul_apply, smul_eq_mul]
        by_cases hw : ∃ v j, block_relation_term_1 (IntegralLieBracketBasis.u v j) = w
        · obtain ⟨v, j, rfl⟩ := hw
          rw [decode_assignment_at_encoded_index, h_loc_18331, Finsupp.filter_apply, if_pos (by simp [block_relation_term_1])]
          by_cases he : 2 ≤ ex r j
          · calc period_function_space * ((ex r j - 1) * p ^ m) = (ex r j - 1) * period_function_space * p ^ m := by ring
              _ ≤ _ := hz v j he
          · have : ex r j - 1 = 0 := by omega
            simp [this]
        · push_neg at hw
          rw [decode_assignment_eq_zero_of_not_encoded p w hw, mul_zero]
          exact Nat.zero_le _
      obtain ⟨R', hR'⟩ : ∃ R', R' = R - period_function_space • decode_assignment p r m := ⟨_, rfl⟩
      have h_loc_12254 : period_function_space • decode_assignment p r m + R' = R := by rw [hR']; exact add_tsub_cancel_of_le hle
      have h_loc_9625 : (monomial R (1 : Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) : Pol_101 (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (block_index r m)) =
          g ^ period_function_space * monomial R' 1 := by
        rw [h_arg_11927, mapped_weight_monomial, monomial_pow, one_pow, monomial_mul, one_mul, h_loc_12254]
      have hypersurface_presentation_inr : finrank_adjoin_le_card_of_galois_labels p 1 R = period_function_space * finrank_adjoin_le_card_of_galois_labels p 1 (decode_assignment p r m) + finrank_adjoin_le_card_of_galois_labels p 1 R' := by
        rw [← h_loc_12254, support_partial_degree_add]
        simp only [finrank_adjoin_le_card_of_galois_labels, map_nsmul, nsmul_eq_mul]
      have h_le_1964 : 0 ≤ finrank_adjoin_le_card_of_galois_labels p 1 (decode_assignment p r m) := degree_nonneg_of_effective bounded_field_representation_one _
      have h_le_1500 : 0 ≤ finrank_adjoin_le_card_of_galois_labels p 1 R' := degree_nonneg_of_effective bounded_field_representation_one _
      have h_loc_1544 : idempotent_block_polynomial p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m IntegralLieBracketBasis.exists_bounded_degree_map ∈ weight_filtration_1 p (block_index r m) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) 1 1 := by
        have := homogeneous_transform_mem (p := p) (dep := block_index r m) (K := Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ => Nat.le_add_left 1 m)
          (isHomogeneous_X (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (IntegralLieBracketBasis.exists_bounded_degree_map : IntegralLieBracketBasis r))
        exact mem_iff_support_weight_le.2 fun b hb => by rw [mem_weighted_polynomial_subspace_iff.1 this b hb]; simp
      have hg : g ∈ weight_filtration_1 p (block_index r m) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (finrank_adjoin_le_card_of_galois_labels p 1 (decode_assignment p r m)) := by
        rw [h_arg_11927, mapped_weight_monomial]; exact monomial_one_mem_weight_filtration _ _ le_rfl
      obtain ⟨S, hS⟩ : ∃ S, S = ∑ i ∈ Finset.range period_function_space, idempotent_block_polynomial p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m IntegralLieBracketBasis.exists_bounded_degree_map ^ i * g ^ (period_function_space - 1 - i) :=
        ⟨_, rfl⟩
      have h_loc_24468 : S * (idempotent_block_polynomial p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m IntegralLieBracketBasis.exists_bounded_degree_map - g) = idempotent_block_polynomial p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m IntegralLieBracketBasis.exists_bounded_degree_map ^ period_function_space - g ^ period_function_space := by
        rw [hS]; exact geom_sum₂_mul _ _ _
      have h_mem_2329 : S ∈ weight_filtration_1 p (block_index r m) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (period_function_space + period_function_space * finrank_adjoin_le_card_of_galois_labels p 1 (decode_assignment p r m)) := by
        rw [hS]
        refine Submodule.sum_mem _ fun i enlarged_index_coordinate_polynomial => ?_
        have hi' : i < period_function_space := Finset.mem_range.1 enlarged_index_coordinate_polynomial
        refine mem_weight_filtration_of_le_6 ?_ (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 h_loc_1544 i) (pow_mem_weight_filtration_4 hg (period_function_space - 1 - i)))
        have e1 : (i : ℝ) ≤ period_function_space := by exact_mod_cast hi'.le
        have e2 : ((period_function_space - 1 - i : ℕ) : ℝ) ≤ period_function_space := by exact_mod_cast (Nat.sub_le _ _).trans (Nat.sub_le _ _)
        have spe_100 := mul_le_mul_of_nonneg_right e2 h_le_1964
        linarith
      have hrel : idempotent_block_polynomial p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m IntegralLieBracketBasis.exists_bounded_degree_map - g ∈ witt_relation_span p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m k := by
        have := hR p r m k 6 val_151
        have eval_zero_combination_eq_sq : rel r 6 = X IntegralLieBracketBasis.exists_bounded_degree_map - local_exponent_sum_sub_correction r := rfl
        rw [eval_zero_combination_eq_sq] at this
        simp only [map_sub, map_X] at this
        rw [h_arg_11927]
        exact this
      have hc : triangular_coordinate_shear p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m (monomial A 1) * monomial R' 1 ∈
          weight_filtration_1 p (block_index r m) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (6 * r ^ 4 * finrank_adjoin_le_card_of_galois_labels p 1 A + finrank_adjoin_le_card_of_galois_labels p 1 R') :=
        mul_mem_weight_filtration_add_2 h_loc_5107 (monomial_one_mem_weight_filtration _ _ le_rfl)
      have heq : triangular_coordinate_shear p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m (monomial a 1) =
          idempotent_block_polynomial p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m IntegralLieBracketBasis.exists_bounded_degree_map ^ period_function_space * (triangular_coordinate_shear p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m (monomial A 1) * monomial R' 1) -
          (idempotent_block_polynomial p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m IntegralLieBracketBasis.exists_bounded_degree_map - g) *
            (S * (triangular_coordinate_shear p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m (monomial A 1) * monomial R' 1)) := by
        rw [hsplit, h_loc_9625]
        linear_combination (triangular_coordinate_shear p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m (monomial A 1) * monomial R' 1) * h_loc_24468
      have has_maximal_galois_displacement : 6 * (r : ℝ) ^ 4 * finrank_adjoin_le_card_of_galois_labels p 1 A ≤ 6 * (r : ℝ) ^ 4 * D1 :=
        mul_le_mul_of_nonneg_left h_le_1245 (by positivity)
      have weighted_value_condition : (6 * (r : ℝ) ^ 4 - 1) * finrank_adjoin_le_card_of_galois_labels p 1 A ≤ (6 * (r : ℝ) ^ 4 - 1) * D1 :=
        mul_le_mul_of_nonneg_left h_le_1245 (by linarith)
      have galois_extension_condition_3 : 0 ≤ (period_function_space : ℝ) * finrank_adjoin_le_card_of_galois_labels p 1 (decode_assignment p r m) := mul_nonneg (Nat.cast_nonneg _) h_le_1964
      rw [heq]
      refine Submodule.sub_mem _
        (Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) (mem_weight_filtration_of_le_6 ?_ hc))
        (Submodule.mul_mem_mul (Submodule.mem_sup_right hrel) (mem_weight_filtration_of_le_6 ?_ (mul_mem_weight_filtration_add_2 h_mem_2329 hc)))
      · rw [h_le_8571]; nlinarith
      · rw [h_le_8571]; nlinarith
  rw [← h1 Q, (vector_covector_operator p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m Q).as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have h_monic_17 : (monomial a ((vector_covector_operator p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m Q).coeff a) : Pol_101 (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (block_index r m)) =
      (vector_covector_operator p (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) r m Q).coeff a • monomial a 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h_monic_17, map_smul]
  exact Submodule.smul_mem _ _ (key a ha)

end w_arith.A
