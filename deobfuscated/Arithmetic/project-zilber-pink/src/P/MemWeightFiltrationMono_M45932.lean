import P.MvPolynomialSystemCondition_M49028

noncomputable section
namespace w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

namespace polynomial_ideal_product_bound

section degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

omit [Fact p.Prime] in
theorem local_degree_scaling {v : RelationTerm dep} {k : ℕ} {a : Mat_100 dep} (ha : a ∈ ((X v ^ k : Pol_101 K dep)).support) :
    finrank_adjoin_le_card_of_galois_labels p 1 a = k * exists_monic_division_degree_bound p v := by
  classical
  rw [X_pow_eq_monomial] at ha
  have := support_monomial_subset ha
  rw [Finset.mem_singleton] at this
  subst this
  simp [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem mem_weight_filtration_mono_2 {γ γ' : ℝ} (h : γ ≤ γ') {Q : Pol_101 K dep} (hQ : Q ∈ weight_filtration_1 p dep K 1 γ) : Q ∈ weight_filtration_1 p dep K 1 γ' :=
  mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hQ a ha).trans h

def constant_arity_term {n : ℕ} (hn : 0 < n) (l : ι) : RelationTerm fun _ : ι => n := ⟨(l, 0), hn⟩

theorem local_degree_normalization {n : ℕ} (hn : 0 < n) (l : ι) :
    ((p ^ (n - 1) : ℕ) : ℝ) * exists_monic_division_degree_bound p (constant_arity_term hn l) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by
    rw [← pow_succ]; congr 1; omega
  simp only [exists_monic_division_degree_bound, constant_arity_term, Nat.cast_pow, hpn, zero_add, pow_one]
  field_simp

theorem support_index_recovery {n : ℕ} (hn : 0 < n) (l : ι) (t : ℕ) {a : Mat_100 fun _ : ι => n}
    (ha : a ∈ ((X (constant_arity_term hn l) ^ (p ^ (n - 1) * t) : Pol_101 K fun _ : ι => n)).support) : finrank_adjoin_le_card_of_galois_labels p 1 a = t := by
  rw [local_degree_scaling ha, Nat.cast_mul, mul_comm ((p ^ (n - 1) : ℕ) : ℝ), mul_assoc, local_degree_normalization, mul_one]

theorem universal_coordinate_mem_weight_filtration {n : ℕ} (hn : 0 < n) (l : ι) :
    (X (constant_arity_term hn l) ^ p ^ (n - 1) : Pol_101 K fun _ : ι => n) ∈ weight_filtration_1 p (fun _ : ι => n) K 1 1 := by
  refine mem_iff_support_weight_le.2 fun a ha => ?_
  rw [← mul_one (p ^ (n - 1))] at ha
  rw [support_index_recovery hn l 1 ha, Nat.cast_one]
end degrees

variable {p : ℕ} [Fact p.Prime] {ν κ : Type} {n : ℕ}

theorem transform_variable (hn : 0 < n) (l : ν) :
    disjoint_average_norm_dist_bounds p (fun _ : ν => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) (X l) = X (constant_arity_term hn l) ^ p ^ (n - 1) := by
  simp [disjoint_average_norm_dist_bounds, exists_universal_support_polynomial, constant_arity_term, hn]

theorem eval_witt_coordinate_minor (hn : 0 < n) (m : witt_vector_ring p) (a b c : ν) :
    (eval₂ (WittVector.map C) (exists_universal_support_polynomial p (fun _ : ν => n) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (C m * X a - X b * X c)).coeff 0 =
      C (m.coeff 0) * X (constant_arity_term hn a) - X (constant_arity_term hn b) * X (constant_arity_term hn c) := by
  change WittVector.constantCoeff _ = _
  simp only [eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, map_sub, map_mul]
  simp [WittVector.map_coeff, exists_universal_support_polynomial, constant_arity_term, hn]

theorem nat_cast_mul_mem_weight_filtration {γ : ℝ} (N : ℕ) {Q : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ν => n}
    (hQ : Q ∈ weight_filtration_1 p (fun _ : ν => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 γ) :
    (N : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ν => n) * Q ∈ weight_filtration_1 p (fun _ : ν => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 γ := by
  rw [← nsmul_eq_mul]
  exact nsmul_mem hQ N

theorem associated_submodule_change_index (hn : 0 < n) (r : WittCoordinateLift p κ (Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : ν => n)) (i : κ) {t k' : ℕ}
    (ht : 1 ≤ t) (exists_spanning_coordinates : t ≤ k') : ((r i).coeff 0 ^ p ^ (n - 1)) ^ t ∈ associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k' r := by
  rw [← pow_mul, associated_submodule_2]
  refine ⟨X (constant_arity_term hn i) ^ (p ^ (n - 1) * t), ⟨mem_filtration_iff_support.2 fun a ha => ?_, mem_iff_support_weight_le.2 fun a ha => ?_⟩, ?_⟩
  · rw [support_index_recovery hn i t ha]; exact_mod_cast ht
  · rw [support_index_recovery hn i t ha]; exact_mod_cast exists_spanning_coordinates
  · change ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : κ => n) r (X (constant_arity_term hn i) ^ _) = _
    rw [map_pow, ev, aeval_X]
    rfl

end polynomial_ideal_product_bound

open polynomial_ideal_product_bound in
theorem polynomial_ideal_product_estimate : polynomial_ideal_product_bound := by
  intro p _ ν κ n k k' g r i m a b c hn hm hgk hk hr
  rw [transform_variable hn a, transform_variable hn b]
  have hR : (r i).coeff 0 = C (m.coeff 0) * X (constant_arity_term hn a) - X (constant_arity_term hn b) * X (constant_arity_term hn c) := by
    rw [hr, eval_witt_coordinate_minor hn]
  have hm0 : m.coeff 0 ≠ 0 := (hm.map WittVector.constantCoeff).ne_zero
  have hc0 : m.coeff 0 ^ p ^ (n - 1) ≠ 0 := pow_ne_zero _ hm0
  have h_loc_15541 : (r i).coeff 0 ^ p ^ (n - 1) = C (m.coeff 0 ^ p ^ (n - 1)) * X (constant_arity_term hn a) ^ p ^ (n - 1) -
      X (constant_arity_term hn b) ^ p ^ (n - 1) * X (constant_arity_term hn c) ^ p ^ (n - 1) := by
    rw [hR, sub_pow_char_pow, mul_pow, mul_pow, map_pow]
  have hA : X (constant_arity_term hn a) ^ p ^ (n - 1) = C (m.coeff 0 ^ p ^ (n - 1))⁻¹ *
      ((r i).coeff 0 ^ p ^ (n - 1) + X (constant_arity_term hn b) ^ p ^ (n - 1) * X (constant_arity_term hn c) ^ p ^ (n - 1)) := by
    rw [h_loc_15541, sub_add_cancel, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc0, C_1, one_mul]
  rw [Submodule.mul_le]
  intro x hx y hy
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hx
  rw [smul_mul_assoc]
  refine Submodule.smul_mem _ s ?_
  rw [hA, mul_pow, ← map_pow, mul_assoc, ← smul_eq_C_mul, add_pow, Finset.sum_mul]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun t ht => ?_)
  have polynomial_growth_of_matrix_bounds : t ≤ g := Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)
  have hb := universal_coordinate_mem_weight_filtration (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) hn b
  have hc := universal_coordinate_mem_weight_filtration (p := p) (K := PrimeLocalAnalysis.padic_matrix_set_transform p) hn c
  rcases Nat.eq_zero_or_pos t with rfl | exc_101
  · rw [pow_zero, one_mul, Nat.sub_zero, mul_pow, show ∀ u v w z : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ν => n),
      u * v * w * z = u * (w * v * z) from fun u v w z => by ring]
    refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) ?_
    refine mem_weight_filtration_mono_2 ?_ (mul_mem_weight_filtration_add_2 (nat_cast_mul_mem_weight_filtration _ (pow_mem_weight_filtration_4 hc g)) hy)
    have : g + k ≤ k' := by omega
    have : ((g + k : ℕ) : ℝ) ≤ k' := by exact_mod_cast this
    push_cast at this
    linarith
  · rw [show ∀ u v w z : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ν => n),
      u * v * w * z = u * (w * v * z) from fun u v w z => by ring]
    refine Submodule.mul_mem_mul (Submodule.mem_sup_right (associated_submodule_change_index hn r i exc_101 (k' := k') (by omega))) ?_
    refine mem_weight_filtration_mono_2 ?_ (mul_mem_weight_filtration_add_2 (nat_cast_mul_mem_weight_filtration _ (pow_mem_weight_filtration_4 (mul_mem_weight_filtration_add_2 hb hc) (g - t))) hy)
    have : (g - t) * 2 + k ≤ k' := by omega
    have : (((g - t) * 2 + k : ℕ) : ℝ) ≤ k' := by exact_mod_cast this
    push_cast [Nat.cast_sub polynomial_growth_of_matrix_bounds] at this ⊢
    linarith
end w_arith.AllDegreesForm_1.finsupp_integer_weight_compatibility.number_ring_condition
