import P.IntermediateFieldIntegrality_M98974
import P.HomogeneousEliminationData_M34780

section

open MvPolynomial
open scoped ENNReal BigOperators
noncomputable section
namespace w_arith.E.ValuationOperatorBounds.InseparableResidueComparison
open w_arith.E.ValuationOperatorBounds
open MultivariatePolynomial_2 MultivariatePolynomial_2.Count_1

theorem height_bound_succ_pow_genus_succ : intermediate_field_integrality_27 := by
  intro n q b c' hb hc' l p hp T hT
  classical
  have h1 : l + b ≤ 2 * ((l + b + 1) / 2) := by omega
  have h2 : 2 * ((l + b + 1) / 2) ≤ l + b + 1 := by omega
  unfold mul_pair_indexed_matrix_apply at hT ⊢
  generalize (l + b + 1) / 2 = h at h1 h2 hT ⊢
  set m := 4 ^ h - 1 with hm
  have h4 : m + 1 = 4 ^ h := by have := Nat.one_le_pow h 4 (by norm_num); omega
  have h_loc_2751 : (4 : ℕ) ^ h = 2 ^ (2 * h) := by rw [pow_mul]; norm_num
  have adj_101 : 0 < T := lt_of_lt_of_le
    (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (pow_pos hp _)) hT
  set z : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ ((1 : ℝ) / ((2 * T : ℕ) : ℝ)) with h_arg_1171
  have hz : z ^ (2 * T) = 2⁻¹ := by
    rw [h_arg_1171, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    have : (1 : ℝ) / ((2 * T : ℕ) : ℝ) * ((2 * T : ℕ) : ℝ) = 1 := by
      rw [div_mul_cancel₀]; exact_mod_cast (by omega : 2 * T ≠ 0)
    rw [this, ENNReal.rpow_one]
  have h_loc_8439 : 0 < z := ENNReal.rpow_pos (by simp) (by simp)
  have coordinate_height_bound_one : z < 1 := ENNReal.rpow_lt_one (ENNReal.inv_lt_one.2 (by norm_num))
    (div_pos one_pos (by exact_mod_cast (by omega : 0 < 2 * T)))
  have hx0 : 0 < z ^ 2 := pos_iff_ne_zero.2 (pow_ne_zero 2 h_loc_8439.ne')
  have hx1 : z ^ 2 < 1 := pow_lt_one₀ (by positivity) coordinate_height_bound_one two_ne_zero
  have h_loc_6446 : (z ^ 2) ^ T = 2⁻¹ := by rw [← pow_mul]; exact hz
  obtain ⟨hF0, h_loc_6618⟩ := paired_integral_identity_1 (n := n) (m := m) hp hx1
  set F := paired_integrals_eq_diagonal (n := n) (m := m) (z ^ 2) (vector_weight p) (fun _ => True) with h_loc_13165
  refine ⟨z ^ 2, hx0, hx1, ?_⟩
  have t1 : ∀ i : Fin n, 2 ^ b * paired_integrals_eq_diagonal (m := m) (z ^ 2) (vector_weight p)
      (fun a => a.wt (coordinate_order p i) < l * T) ≤ 2 * F := by
    intro i
    have hl := paired_integral_coordinate_bound (l := l) hp h_loc_6446 hT i
    apply presentation_support_restriction l
    have hc : (2 : ℝ≥0∞) ^ (l + b) ≤ ((m + 2 : ℕ) : ℝ≥0∞) := by
      have : 2 ^ (l + b) ≤ m + 2 := by
        calc 2 ^ (l + b) ≤ 2 ^ (2 * h) := Nat.pow_le_pow_right (by norm_num) h1
          _ = m + 1 := by rw [h4, h_loc_2751]
          _ ≤ m + 2 := by omega
      exact_mod_cast this
    calc 2 ^ l * (2 ^ b * paired_integrals_eq_diagonal (m := m) (z ^ 2) (vector_weight p) (fun a => a.wt (coordinate_order p i) < l * T))
        = 2 ^ (l + b) * paired_integrals_eq_diagonal (m := m) (z ^ 2) (vector_weight p) (fun a => a.wt (coordinate_order p i) < l * T) := by
          rw [pow_add, mul_assoc]
      _ ≤ ((m + 2 : ℕ) : ℝ≥0∞) * paired_integrals_eq_diagonal (m := m) (z ^ 2) (vector_weight p)
          (fun a => a.wt (coordinate_order p i) < l * T) := by gcongr
      _ ≤ 2 * 2 ^ l * F := hl
      _ = 2 ^ l * (2 * F) := by ring
  have t2 : ∀ i : Fin n, 2 ^ c' * paired_integrals_eq_diagonal (m := m) (z ^ 2) (vector_weight p)
      (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (coordinate_order p i)) ≤ 2 * F := by
    intro i
    have hu := bilinear_form_residue_invariant (u := h + c') hp hz h4.le i
    apply presentation_support_restriction h
    have hmono := weighted_integral_mono (m := m) (z ^ 2) (vector_weight p)
      (A := fun a => (l + (b + 1 + 2 * c')) * T < a.wt (coordinate_order p i))
      (B := fun a => 2 * (h + c') * T < a.wt (coordinate_order p i)) (fun a ha => lt_of_le_of_lt (by
        calc 2 * (h + c') * T = 2 * h * T + 2 * c' * T := by ring
          _ ≤ (l + b + 1) * T + 2 * c' * T := by gcongr
          _ = (l + (b + 1 + 2 * c')) * T := by ring) ha)
    calc 2 ^ h * (2 ^ c' * paired_integrals_eq_diagonal (m := m) (z ^ 2) (vector_weight p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (coordinate_order p i)))
        = 2 ^ (h + c') * paired_integrals_eq_diagonal (m := m) (z ^ 2) (vector_weight p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (coordinate_order p i)) := by rw [pow_add, mul_assoc]
      _ ≤ 2 ^ (h + c') * paired_integrals_eq_diagonal (m := m) (z ^ 2) (vector_weight p)
          (fun a => 2 * (h + c') * T < a.wt (coordinate_order p i)) := by gcongr
      _ ≤ 2 * 2 ^ h * F := hu
      _ = 2 ^ h * (2 * F) := by ring
  have hcast : ((m + 1 : ℕ) : ℝ≥0∞) ^ n ≤ 2 ^ (l * n) * 2 ^ ((b + 1) * n) := by
    have : (m + 1) ^ n ≤ 2 ^ (l * n) * 2 ^ ((b + 1) * n) := by
      rw [h4, h_loc_2751, ← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num)
        (le_of_le_of_eq (Nat.mul_le_mul_right n h2) (by ring))
    exact_mod_cast this
  have matrix_submodule_bound_combined : ∀ (e : Fin n → ℕ) (i0 : Fin n), 2 ^ c' * paired_integrals_eq_diagonal (m := m) (z ^ 2) (prime_order p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (coordinate_exponent_2 p i0))
      ≤ (2⁻¹) ^ (∑ i, e i) * (2 * 2 ^ ((b + 1) * n) * F) := by
    intro e i0
    set E := ∑ i, e i with hE
    have hu := scaled_paired_integral_bound (u := h + c' + E) (l := l) hp hz h4.le i0
    have hmono := weighted_integral_mono (m := m) (z ^ 2) (prime_order p)
      (A := fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * E < a.wt (coordinate_exponent_2 p i0))
      (B := fun a => (∀ i, l * T ≤ a (i, 0)) ∧ 2 * (h + c' + E) * T < a.wt (coordinate_exponent_2 p i0))
      (fun a ha => ⟨ha.1, lt_of_le_of_lt (by
        calc 2 * (h + c' + E) * T = 2 * h * T + (2 * c' * T + 2 * T * E) := by ring
          _ ≤ (l + b + 1) * T + (2 * c' * T + 2 * T * E) := by gcongr
          _ = (l + (b + 1 + 2 * c')) * T + 2 * T * E := by ring) ha.2⟩)
    set S := paired_integrals_eq_diagonal (m := m) (z ^ 2) (prime_order p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * E < a.wt (coordinate_exponent_2 p i0)) with hS
    have double_block_equiv_1 : 2 ^ E * (2 ^ c' * S) ≤ 2 * 2 ^ ((b + 1) * n) * F := by
      apply presentation_support_restriction (h + l * n)
      calc 2 ^ (h + l * n) * (2 ^ E * (2 ^ c' * S)) = 2 ^ (h + c' + E) * 2 ^ (l * n) * S := by ring
        _ ≤ 2 ^ (h + c' + E) * 2 ^ (l * n) * paired_integrals_eq_diagonal (m := m) (z ^ 2) (prime_order p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ 2 * (h + c' + E) * T < a.wt (coordinate_exponent_2 p i0)) := by
          gcongr
        _ ≤ 2 * 2 ^ h * ((m + 1 : ℕ) : ℝ≥0∞) ^ n * F := hu
        _ ≤ 2 * 2 ^ h * (2 ^ (l * n) * 2 ^ ((b + 1) * n)) * F := by gcongr
        _ = 2 ^ (h + l * n) * (2 * 2 ^ ((b + 1) * n) * F) := by ring
    calc 2 ^ c' * S = (2⁻¹) ^ E * (2 ^ E * (2 ^ c' * S)) := by
          rw [← mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
            one_pow, one_mul]
      _ ≤ _ := by gcongr
  have s1 : 4 * ((q : ℝ≥0∞) * ∑ i : Fin n, paired_integrals_eq_diagonal (m := m) (z ^ 2) (vector_weight p)
      (fun a => a.wt (coordinate_order p i) < l * T)) ≤ F := by
    apply presentation_support_restriction b
    calc 2 ^ b * (4 * ((q : ℝ≥0∞) * ∑ i : Fin n, paired_integrals_eq_diagonal (m := m) (z ^ 2) (vector_weight p)
          (fun a => a.wt (coordinate_order p i) < l * T)))
        = 4 * q * ∑ i : Fin n, 2 ^ b * paired_integrals_eq_diagonal (m := m) (z ^ 2) (vector_weight p)
          (fun a => a.wt (coordinate_order p i) < l * T) := by rw [← Finset.mul_sum]; ring
      _ ≤ 4 * q * ∑ i : Fin n, 2 * F := by
          gcongr 4 * q * ?_; exact Finset.sum_le_sum fun i _ => t1 i
      _ = ((8 * q * n : ℕ) : ℝ≥0∞) * F := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 ^ b * F := by gcongr; exact_mod_cast hb
  have s2 : 4 * ((q : ℝ≥0∞) * ∑ i : Fin n, paired_integrals_eq_diagonal (m := m) (z ^ 2) (vector_weight p)
      (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (coordinate_order p i))) ≤ F := by
    apply presentation_support_restriction c'
    calc 2 ^ c' * (4 * ((q : ℝ≥0∞) * ∑ i : Fin n, paired_integrals_eq_diagonal (m := m) (z ^ 2) (vector_weight p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (coordinate_order p i))))
        = 4 * q * ∑ i : Fin n, 2 ^ c' * paired_integrals_eq_diagonal (m := m) (z ^ 2) (vector_weight p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (coordinate_order p i)) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ 4 * q * ∑ i : Fin n, 2 * F := by
          gcongr 4 * q * ?_; exact Finset.sum_le_sum fun i _ => t2 i
      _ = ((8 * q * n : ℕ) : ℝ≥0∞) * F := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 ^ c' * F := by
          gcongr
          exact_mod_cast le_trans (le_trans (Nat.le_mul_of_pos_right _ (by positivity))
            (Nat.le_mul_of_pos_right _ (by positivity))) hc'
  have mul_vec_eq_zero_of_det_ne_zero : 4 * ((q : ℝ≥0∞) * ∑' e : Fin n → ℕ, ∑ i0 : Fin n, paired_integrals_eq_diagonal (m := m) (z ^ 2) (prime_order p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (coordinate_exponent_2 p i0))) ≤ F := by
    apply presentation_support_restriction c'
    calc 2 ^ c' * (4 * ((q : ℝ≥0∞) * ∑' e : Fin n → ℕ, ∑ i0 : Fin n, paired_integrals_eq_diagonal (m := m) (z ^ 2)
          (prime_order p) (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
            (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (coordinate_exponent_2 p i0))))
        = 4 * q * ∑' e : Fin n → ℕ, ∑ i0 : Fin n, 2 ^ c' * paired_integrals_eq_diagonal (m := m) (z ^ 2)
          (prime_order p) (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
            (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (coordinate_exponent_2 p i0)) := by
          simp_rw [← Finset.mul_sum]; rw [ENNReal.tsum_mul_left]; ring
      _ ≤ 4 * q * ∑' e : Fin n → ℕ, ∑ i0 : Fin n,
          (2⁻¹) ^ (∑ i, e i) * (2 * 2 ^ ((b + 1) * n) * F) := by
          gcongr 4 * q * ?_
          exact ENNReal.tsum_le_tsum fun e => Finset.sum_le_sum fun i0 _ => matrix_submodule_bound_combined e i0
      _ = 4 * q * (n * (2 * 2 ^ ((b + 1) * n) * F) *
          ∑' e : Fin n → ℕ, (2⁻¹ : ℝ≥0∞) ^ (∑ i, e i)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          congr 1
          rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun e => by ring
      _ = ((8 * q * n * 2 ^ n * 2 ^ ((b + 1) * n) : ℕ) : ℝ≥0∞) * F := by
          rw [tsum_half_pow_degree]; push_cast; ring
      _ ≤ 2 ^ c' * F := by gcongr; exact_mod_cast hc'
  have key := add_le_add (add_le_add s1 s2) mul_vec_eq_zero_of_det_ne_zero
  have neg_three_quarters_lt_im : 3 * F < 4 * F := by
    rw [mul_comm 3, mul_comm 4]; exact ENNReal.mul_lt_mul_right hF0 h_loc_6618 (by norm_num)
  by_contra eva_108
  push Not at eva_108
  have : 4 * F ≤ 3 * F := by
    calc 4 * F ≤ 4 * ((q : ℝ≥0∞) * (∑ i : Fin n, paired_integrals_eq_diagonal (m := m) (z ^ 2) (vector_weight p)
          (fun a => a.wt (coordinate_order p i) < l * T)
        + ∑ i : Fin n, paired_integrals_eq_diagonal (m := m) (z ^ 2) (vector_weight p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (coordinate_order p i))
        + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, paired_integrals_eq_diagonal (m := m) (z ^ 2) (prime_order p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
              (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (coordinate_exponent_2 p i0)))) := by
          gcongr
      _ = _ := by ring
      _ ≤ F + F + F := key
      _ = 3 * F := by ring
  exact absurd neg_three_quarters_lt_im (not_lt.2 this)

end w_arith.E.ValuationOperatorBounds.InseparableResidueComparison

end

end

section

open MvPolynomial
open scoped ENNReal BigOperators
noncomputable section
namespace w_arith.E.ValuationOperatorBounds.InseparableResidueComparison
open w_arith.E.ValuationOperatorBounds

open MultivariatePolynomial_2 MultivariatePolynomial_2.RationalSpecialization in
theorem polynomial_degree_condition_holds_5 : witt_auxiliary_polynomial_of_elimination := by
  classical
  intro n q c m l hm p _ T hT k _ _ B'
  obtain ⟨x, hx0, hx1, hx⟩ := hm p (Fact.out : p.Prime).pos T hT
  obtain ⟨u, hu0, hu⟩ := exists_nonzero_relation_of_card_lt (A := Mat_100 n m) (C := Option (Fin q) × valuation_sequence_condition_2 p n m l c T)
    (k := k) (fun a => a.wt (vector_weight p)) (fun cc => norm_kronecker_eq_mul p n m l c T cc.2) hx0 hx1
    (by rw [kronecker_norm_eq_diagonal_sum]; simpa [paired_integrals_eq_diagonal] using hx)
    (fun cc a' => exists_invertible_matrix_of_embeddings p n m l c T (cc.1.elim 1 B') cc.2 a')
    (fun cc a' h => kronecker_norm_le_vector_weight _ cc.2 a' h)
  have hnone : ∀ cc, (u.sum fun a t => t * exists_invertible_matrix_of_embeddings p n m l c T (1 : Matrix (Fin n) (Fin n)
      (WittVector p k)) cc a) = 0 := fun cc => hu (none, cc)
  have hsome : ∀ b cc, (u.sum fun a t => t * exists_invertible_matrix_of_embeddings p n m l c T (B' b) cc a) = 0 :=
    fun b cc => hu (some b, cc)
  refine ⟨map_pow_and_aeval_of_map_mul_right u, polynomial_solution_ne_zero hu0, solution_mem_supported u, ?_, fun b i => padic_subfield_transport (hsome b) i,
    fun b e i0 i => weighted_degree_of_evaluated_action (B' b) e i0 i (filtration_chain_estimate (hsome b) i),
    fun b e i0 => chart_relation_of_vanishing_sum (hsome b) e i0⟩
  intro d hd
  obtain ⟨a, rfl⟩ := exists_initial_term_of_mem_support (solution_mem_supported u) hd
  have height_linear_forms_le : ∀ i, a.wt (coordinate_order p i) ≤ (l + c) * T := fun i => by
    have := padic_subfield_transport hnone i (exists_map_of_aeval_eq_zero_iff a) (by rwa [one_matrix_action, eval_elimination_coordinate])
    rwa [weight_initial_term] at this
  rw [weight_initial_term, vector_weight_eq_sum_coordinate_orders]
  calc ∑ i, a.wt (coordinate_order p i) ≤ ∑ _i : Fin n, (l + c) * T := Finset.sum_le_sum fun i _ => height_linear_forms_le i
    _ = n * ((l + c) * T) := by simp

open Ari_102.Pri_101.PolynomialElimination_2 in
theorem polynomial_coefficient_condition_holds_5 : parameter_shift_of_witt_auxiliary_polynomial := by
  intro c m l hm p _ K _ _ _ r T hr hT
  obtain ⟨P, hP⟩ := hm p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K
      (PolynomialIdentities_1.matrix_triple (WittVector p K))
  obtain ⟨Q, rfl⟩ := PolynomialIdentities_1.scaled_pair_sum_move_iff hP.supp
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have adj_101 : (0 : ℝ) ≤ T * (p : ℝ) ^ m := by positivity
  refine ⟨Q, fun h => hP.ne (by rw [h, map_zero]), mem_joint_weight_filtration_iff.2 ⟨fun i => mem_iff_support_weight_le.2 fun a ha => ?_, ?_⟩⟩
  · have height_linear_forms_le := hP.up 0 i
    rw [show PolynomialIdentities_1.matrix_triple (WittVector p K) 0 = 1 from rfl, MultivariatePolynomial_2.one_matrix_action, MultivariatePolynomial_2.eval_elimination_coordinate] at height_linear_forms_le
    have hinj : Function.Injective fun v : RelationTerm (exponent_vector 2 (m + 1)) => v.1 := Subtype.val_injective
    have h := height_linear_forms_le _ (by rw [support_rename_of_injective hinj]; exact Finset.mem_image_of_mem _ ha)
    rw [PolynomialIdentities_1.weighted_exponent_sum, div_le_iff₀ hq]
    refine (Nat.cast_le.2 h).trans ?_
    push_cast
    nlinarith
  · intro v e he torsion_points_modular_matrix_property
    refine mem_iff_derivative_eval_bounds.2 fun I a ha => ?_
    have h := PolynomialIdentities_1.ternary_coeff_of_prime_not_dvd hP v (Nat.not_dvd_of_pos_of_lt he (torsion_points_modular_matrix_property.trans_lt hr)) I ha
    rw [tsub_le_iff_right, tsub_le_iff_right] at h
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    have hce : (0 : ℝ) ≤ T * (p : ℝ) ^ m * (c * (e - 1)) :=
      mul_nonneg adj_101 (mul_nonneg (Nat.cast_nonneg c) (sub_nonneg.2 (Nat.one_le_cast.2 he)))
    change (_ : ℝ) ≤ _
    rw [PolynomialIdentities_1.weight_eq_head_add_sum, le_div_iff₀ hq, sub_mul, mul_assoc _ (_ / _),
        div_mul_cancel₀ _ hq.ne']
    push_cast
    nlinarith

end w_arith.E.ValuationOperatorBounds.InseparableResidueComparison

end

end
