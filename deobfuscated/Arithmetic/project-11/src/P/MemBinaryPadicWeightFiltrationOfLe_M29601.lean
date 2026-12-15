import P.FiveVariableRelationTerm_M31156
import P.BinaryWeightEqSum_M98036

noncomputable section
namespace ExplicitBounds_1.Curves_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2

section degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem mem_binary_padic_weight_filtration_of_le {ω : ι → ℝ} {x y : ℝ} {Q : Pol_101 K dep} (h : Q ∈ weight_filtration_1 p dep K ω x)
    (hxy : x ≤ y) : Q ∈ weight_filtration_1 p dep K ω y :=
  mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 h a ha).trans hxy

private theorem constant_mem_unit_weight_filtration (ω : ι → ℝ) (c : K) : (C c : Pol_101 K dep) ∈ weight_filtration_1 p dep K ω 0 := by
  classical
  refine mem_iff_support_weight_le.2 fun a ha => ?_
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · simp [← h, finrank_adjoin_le_card_of_galois_labels]
  · exact absurd rfl ha

private theorem monic_division_bound (v : RelationTerm dep) (e : ℕ) :
    (X v ^ e : Pol_101 K dep) ∈ weighted_polynomial_subspace p dep K 1 (e * exists_monic_division_degree_bound p v) := by
  refine mem_weighted_polynomial_subspace_iff.2 fun a ha => ?_
  rw [X_pow_eq_monomial] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), finrank_adjoin_le_card_of_galois_labels,
    Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply, one_mul]

private theorem aeval_mem_weight_filtration_1 {σ : Type} (f : σ → Pol_101 K dep) {γ : ℝ}
    (hf : ∀ i, f i ∈ weight_filtration_1 p dep K 1 γ) {F : MvPolynomial σ K} {d : ℕ} (hF : F.IsHomogeneous d) :
    aeval f F ∈ weight_filtration_1 p dep K 1 (d * γ) := by
  classical
  rw [F.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  refine Submodule.smul_mem _ _ ?_
  have hd : (d : ℝ) = ∑ i ∈ s.support, (s i : ℝ) := by
    rw [← hF (mem_support_iff.1 hs)]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [Finsupp.prod, hd, Finset.sum_mul]
  induction s.support using Finset.induction_on with
  | empty => simpa using constant_mem_unit_weight_filtration (p := p) (dep := dep) 1 (1 : K)
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (hf i) _) ih

end degrees

section exists_nonsingular_derivative_matrix
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem indexed_variable_mem_filtration (l : Fin 5) :
    (X (five_variable_relation_term l 0) : Pol_101 K five_variable_exponents) ∈ weight_filtration_1 p five_variable_exponents K 1 (1 / p) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h := monic_division_bound (p := p) (K := K) (five_variable_relation_term l 0) 1
  refine mem_iff_support_weight_le.2 fun a ha => (mem_weighted_polynomial_subspace_iff.1 (by simpa using h) a ha).le.trans_eq ?_
  simp only [exists_monic_division_degree_bound, five_variable_relation_term, five_variable_exponents, Fin.val_zero, zero_add, pow_one]
  field_simp

private theorem cast_prime_mul_reciprocal (x : ℕ) : ((p * x : ℕ) : ℝ) * (1 / p) = x := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  push_cast
  field_simp

omit [Fact p.Prime] in
private theorem norm_variable_zero :
    disjoint_average_norm_dist_bounds p five_variable_exponents K (X 0) = X (five_variable_relation_term 0 0) ^ p := by
  simp [disjoint_average_norm_dist_bounds, exists_universal_support_polynomial, five_variable_relation_term, WittVector.coeff_mk]

private theorem first_coeffs_mem_associated_submodule (r : Fin 2 → WittVector p (Pol_101 K five_variable_exponents)) {k : ℕ} (hk : 1 ≤ k)
    (q : Fin 2) :
    (r q).coeff 0 ^ p ∈ w_arith.associated_submodule_2 p K 2 k r ∧ (r q).coeff 1 ∈ w_arith.associated_submodule_2 p K 2 k r :=
        by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have key : ∀ (v : RelationTerm (fun _ : Fin 2 => 2)) (e : ℕ), (e : ℝ) * exists_monic_division_degree_bound p v = 1 →
      (r v.1.1).coeff v.1.2 ^ e ∈ w_arith.associated_submodule_2 p K 2 k r := by
    intro v e he
    have h := monic_division_bound (p := p) (K := K) v e
    rw [he] at h
    rw [w_arith.associated_submodule_2, Submodule.mem_map]
    refine ⟨X v ^ e, Submodule.mem_inf.2 ⟨mem_filtration_iff_support.2 fun a ha => (mem_weighted_polynomial_subspace_iff.1 h a ha).ge,
      mem_iff_support_weight_le.2 fun a ha => (mem_weighted_polynomial_subspace_iff.1 h a ha).trans_le (by exact_mod_cast hk)⟩, ?_⟩
    simp [ev]
  refine ⟨key ⟨(q, 0), by norm_num⟩ p ?_, ?_⟩
  · simp only [exists_monic_division_degree_bound, zero_add, pow_one]
    field_simp
  · simpa using key ⟨(q, 1), by norm_num⟩ 1 (by simp [exists_monic_division_degree_bound, hp0])

private theorem exists_monomial_decomposition {Δ : MvPolynomial (Fin 2) K} {δ T n : ℕ}
    (hΔ : Δ.IsHomogeneous δ) (hei_103 : eval ![0, 1] Δ ≠ 0) {i j : ℕ}
    (hij : i + j = p * (T * δ + n + 1)) :
    ∃ a b : Pol_101 K five_variable_exponents, X (five_variable_relation_term 0 0) ^ i * X (five_variable_relation_term 2 0) ^ j =
      a * aeval ![X (five_variable_relation_term 0 0), X (five_variable_relation_term 2 0)] Δ ^ (p * T) +
        b * disjoint_average_norm_dist_bounds p five_variable_exponents K (X 0) ^ (n + 1) ∧
      a ∈ weight_filtration_1 p five_variable_exponents K 1 ((n + 1 : ℕ) : ℝ) ∧ b ∈ weight_filtration_1 p five_variable_exponents K 1 ((T * δ : ℕ) : ℝ) := by
  have h1 : 1 ≤ p * (n + 1) := Nat.mul_pos (Fact.out : p.Prime).pos n.succ_pos
  have hF : (X 0 ^ i * X 1 ^ j : MvPolynomial (Fin 2) K).IsHomogeneous (p * (T * δ + n + 1)) :=
    hij ▸ (isHomogeneous_X_pow 0 i).mul (isHomogeneous_X_pow 1 j)
  obtain ⟨A, B, hAB, hA, hB⟩ := ExplicitBounds_1.exists_homogeneous_decomposition_1 (T := p * T)
    (n := p * (n + 1) - 1) hΔ hei_103 ((Nat.add_le_add_left (Nat.sub_le _ 1) _).trans_eq (by ring)) hF
  rw [Nat.sub_add_cancel h1] at hAB hB
  have eA : p * (T * δ + n + 1) - p * T * δ = p * (n + 1) := Nat.sub_eq_of_eq_add (by ring)
  have eB : p * (T * δ + n + 1) - p * (n + 1) = p * (T * δ) := Nat.sub_eq_of_eq_add (by ring)
  rw [eA] at hA
  rw [eB] at hB
  have hf : ∀ l, (![X (five_variable_relation_term 0 0), X (five_variable_relation_term 2 0)] : Fin 2 → Pol_101 K five_variable_exponents) l ∈
      weight_filtration_1 p five_variable_exponents K 1 (1 / p) := by
    intro l
    fin_cases l <;> exact indexed_variable_mem_filtration _
  refine ⟨aeval ![X (five_variable_relation_term 0 0), X (five_variable_relation_term 2 0)] A,
    aeval ![X (five_variable_relation_term 0 0), X (five_variable_relation_term 2 0)] B, ?_, ?_, ?_⟩
  · have := congrArg (aeval ![X (five_variable_relation_term 0 0), X (five_variable_relation_term 2 0)] :
      MvPolynomial (Fin 2) K →ₐ[K] Pol_101 K five_variable_exponents) hAB
    simp only [map_mul, map_pow, map_add, aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one] at this
    rw [this, norm_variable_zero, ← pow_mul]
  · exact cast_prime_mul_reciprocal (p := p) (n + 1) ▸ aeval_mem_weight_filtration_1 _ hf hA
  · exact cast_prime_mul_reciprocal (p := p) (T * δ) ▸ aeval_mem_weight_filtration_1 _ hf hB

private theorem exists_variable_power_decomposition {Δ : MvPolynomial (Fin 2) K} {δ T n : ℕ}
    (hΔ : Δ.IsHomogeneous δ) (hei_103 : eval ![0, 1] Δ ≠ 0) :
    ∃ a b : Pol_101 K five_variable_exponents, (X (five_variable_relation_term 3 0) * X (five_variable_relation_term 0 0) +
        X (five_variable_relation_term 4 0) * X (five_variable_relation_term 2 0)) ^ (p * (T * δ + n + 1)) =
      a * aeval ![X (five_variable_relation_term 0 0), X (five_variable_relation_term 2 0)] Δ ^ (p * T) +
        b * disjoint_average_norm_dist_bounds p five_variable_exponents K (X 0) ^ (n + 1) ∧
      a ∈ weight_filtration_1 p five_variable_exponents K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) ∧
      b ∈ weight_filtration_1 p five_variable_exponents K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((T * δ : ℕ) : ℝ)) := by
  rw [add_pow]
  refine Finset.sum_induction _ (fun y => ∃ a b : Pol_101 K five_variable_exponents,
      y = a * aeval ![X (five_variable_relation_term 0 0), X (five_variable_relation_term 2 0)] Δ ^ (p * T) +
        b * disjoint_average_norm_dist_bounds p five_variable_exponents K (X 0) ^ (n + 1) ∧
      a ∈ weight_filtration_1 p five_variable_exponents K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) ∧
      b ∈ weight_filtration_1 p five_variable_exponents K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((T * δ : ℕ) : ℝ))) ?_ ?_ ?_
  · rintro _ _ ⟨a, b, rfl, ha, hb⟩ ⟨a', b', rfl, ha', hb'⟩
    exact ⟨a + a', b + b', by ring, add_mem ha ha', add_mem hb hb'⟩
  · exact ⟨0, 0, by ring, zero_mem _, zero_mem _⟩
  · intro i hi
    have hi' : i ≤ p * (T * δ + n + 1) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    obtain ⟨a, b, hab, ha, hb⟩ := exists_monomial_decomposition (p := p) hΔ hei_103 (Nat.add_sub_of_le hi')
    have hch : (((p * (T * δ + n + 1)).choose i : ℕ) : Pol_101 K five_variable_exponents) ∈ weight_filtration_1 p five_variable_exponents K 1 0 := by
      rw [← map_natCast (C : K →+* Pol_101 K five_variable_exponents)]
      exact constant_mem_unit_weight_filtration 1 _
    have hc := mul_mem_weight_filtration_add_2 (mul_mem_weight_filtration_add_2 hch (pow_mem_weight_filtration_4 (indexed_variable_mem_filtration (p := p) (K := K) 3) i))
      (pow_mem_weight_filtration_4 (indexed_variable_mem_filtration (p := p) (K := K) 4) (p * (T * δ + n + 1) - i))
    rw [zero_add, ← add_mul, ← Nat.cast_add, Nat.add_sub_of_le hi', cast_prime_mul_reciprocal] at hc
    refine ⟨_ * a, _ * b, ?_, mul_mem_weight_filtration_add_2 hc ha, mul_mem_weight_filtration_add_2 hc hb⟩
    linear_combination ((((p * (T * δ + n + 1)).choose i : ℕ) : Pol_101 K five_variable_exponents) *
      X (five_variable_relation_term 3 0) ^ i * X (five_variable_relation_term 4 0) ^ (p * (T * δ + n + 1) - i)) * hab

private theorem relation_pow_mem_weight_filtration (m : K) (L : ℕ) :
    ∑ i ∈ Finset.range L, ((C m : Pol_101 K five_variable_exponents) ^ p) ^ i *
      ((X (five_variable_relation_term 3 0) * X (five_variable_relation_term 0 0) +
        X (five_variable_relation_term 4 0) * X (five_variable_relation_term 2 0)) ^ p) ^ (L - 1 - i) ∈
      weight_filtration_1 p five_variable_exponents K 1 (2 * (L : ℝ)) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hη : (X (five_variable_relation_term 3 0) * X (five_variable_relation_term 0 0) +
      X (five_variable_relation_term 4 0) * X (five_variable_relation_term 2 0) : Pol_101 K five_variable_exponents) ∈
      weight_filtration_1 p five_variable_exponents K 1 (1 / p + 1 / p) :=
    add_mem (mul_mem_weight_filtration_add_2 (indexed_variable_mem_filtration 3) (indexed_variable_mem_filtration 0))
      (mul_mem_weight_filtration_add_2 (indexed_variable_mem_filtration 4) (indexed_variable_mem_filtration 2))
  refine Submodule.sum_mem _ fun i hi => ?_
  have hm : ((C m : Pol_101 K five_variable_exponents) ^ p) ^ i ∈ weight_filtration_1 p five_variable_exponents K 1 0 := by
    rw [← map_pow, ← map_pow]
    exact constant_mem_unit_weight_filtration 1 _
  refine mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 hm (pow_mem_weight_filtration_4 (pow_mem_weight_filtration_4 hη p) (L - 1 - i))) ?_
  have : ((L - 1 - i : ℕ) : ℝ) ≤ L := Nat.cast_le.2 (by omega)
  have h2 : (p : ℝ) * (1 / p + 1 / p) = 2 := by field_simp; ring
  rw [h2]
  linarith

end exists_nonsingular_derivative_matrix

theorem five_variable_relation_estimate {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
    {r : Fin 2 → WittVector p (Pol_101 K five_variable_exponents)} {m : K} {Δ : MvPolynomial (Fin 2) K}
    {P A inverse_matrix_relations decode_assignment : Pol_101 K five_variable_exponents} {δ T n c k : ℕ} (hm : m ≠ 0)
    (hr : (r 1).coeff 0 = MvPolynomial.C m - (MvPolynomial.X (five_variable_relation_term 3 0) *
      MvPolynomial.X (five_variable_relation_term 0 0) + MvPolynomial.X (five_variable_relation_term 4 0) *
        MvPolynomial.X (five_variable_relation_term 2 0)))
    (hΔ : Δ.IsHomogeneous δ) (hei_103 : MvPolynomial.eval ![0, 1] Δ ≠ 0)
    (hP : P ∈ weight_filtration_1 p five_variable_exponents K 1 n) (hA : A ∈ weight_filtration_1 p five_variable_exponents K 1 c)
    (h_loc_1940 : inverse_matrix_relations ∈ weight_filtration_1 p five_variable_exponents K 1 c) (number_field_polynomial_4 : decode_assignment ∈ weight_filtration_1 p five_variable_exponents K 1 c)
    (heq : MvPolynomial.aeval ![MvPolynomial.X (five_variable_relation_term 0 0),
        MvPolynomial.X (five_variable_relation_term 2 0)] Δ ^ (p * T) * P =
      A * disjoint_average_norm_dist_bounds p five_variable_exponents K (MvPolynomial.X 0) ^ (n + 1) + inverse_matrix_relations * (r 0).coeff 0 ^ p +
        decode_assignment * (r 0).coeff 1)
    (hk : 1 ≤ k) (analytic_bound_of_normalizer_reduction : 2 * T * δ + 3 * n + 2 + c ≤ k) :
    P ∈ (Submodule.span K {disjoint_average_norm_dist_bounds p five_variable_exponents K (MvPolynomial.X 0) ^ (n + 1)} ⊔ w_arith.associated_submodule_2 p K 2
        k r) *
      weight_filtration_1 p five_variable_exponents K 1 k := by
  obtain ⟨a, b, hη, ha, hb⟩ := exists_variable_power_decomposition (p := p) (K := K) (T := T) (n := n) hΔ hei_103
  have hg := relation_pow_mem_weight_filtration (p := p) m (T * δ + n + 1)
  set η : Pol_101 K five_variable_exponents := X (five_variable_relation_term 3 0) * X (five_variable_relation_term 0 0) +
    X (five_variable_relation_term 4 0) * X (five_variable_relation_term 2 0)
  set g := ∑ i ∈ Finset.range (T * δ + n + 1), ((C m : Pol_101 K five_variable_exponents) ^ p) ^ i *
    (η ^ p) ^ (T * δ + n + 1 - 1 - i)
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (C m : Pol_101 K five_variable_exponents) ^ (p * (T * δ + n + 1)) =
      η ^ (p * (T * δ + n + 1)) + (r 1).coeff 0 ^ p * g := by
    rw [pow_mul, pow_mul, hr, sub_pow_char]
    linear_combination -geom_sum₂_mul ((C m : Pol_101 K five_variable_exponents) ^ p) (η ^ p) (T * δ + n + 1)
  have local_valuation_transfer_of_variable_family : (C m : Pol_101 K five_variable_exponents) ^ (p * (T * δ + n + 1)) * P =
      disjoint_average_norm_dist_bounds p five_variable_exponents K (X 0) ^ (n + 1) * (a * A + b * P) + (r 0).coeff 0 ^ p * (a * inverse_matrix_relations) +
        (r 0).coeff 1 * (a * decode_assignment) + (r 1).coeff 0 ^ p * (g * P) := by
    linear_combination P * parabolic_lie_automorphism_exp_of_nilpotent_ad + P * hη + a * heq
  have hk' : 2 * ((T * δ : ℕ) : ℝ) + 3 * n + 2 + c ≤ k := by
    rw [mul_assoc] at analytic_bound_of_normalizer_reduction
    exact_mod_cast analytic_bound_of_normalizer_reduction
  have : (0 : ℝ) ≤ ((T * δ : ℕ) : ℝ) := Nat.cast_nonneg _
  push_cast at ha hb hg hk' this
  obtain ⟨hw0, hw1⟩ := first_coeffs_mem_associated_submodule r hk 0
  have hmem : (C m : Pol_101 K five_variable_exponents) ^ (p * (T * δ + n + 1)) * P ∈
      (Submodule.span K {disjoint_average_norm_dist_bounds p five_variable_exponents K (X 0) ^ (n + 1)} ⊔ w_arith.associated_submodule_2 p K 2 k r) *
        weight_filtration_1 p five_variable_exponents K 1 k := by
    rw [local_valuation_transfer_of_variable_family]
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
        (add_mem (mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 ha hA) ?_) (mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 hb hP) ?_)) <;>
      linarith
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right hw0)
        (mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 ha h_loc_1940) (by linarith))
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right hw1)
        (mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 ha number_field_polynomial_4) (by linarith))
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right (first_coeffs_mem_associated_submodule r hk 1).1)
        (mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 hg hP) (by linarith))
  have hu : (m ^ (p * (T * δ + n + 1)))⁻¹ • ((C m : Pol_101 K five_variable_exponents) ^ (p * (T * δ + n + 1)) * P) =
      P := by
    rw [← C_mul', ← mul_assoc, ← map_pow, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hm), map_one,
      one_mul]
  exact hu ▸ Submodule.smul_mem _ _ hmem

end ExplicitBounds_1.Curves_1
