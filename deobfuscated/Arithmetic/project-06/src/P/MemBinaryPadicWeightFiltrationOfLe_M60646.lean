import P.ScalarTowerPolynomialComparison_M47438

noncomputable section
namespace w_arith.D
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2

section degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem mem_binary_padic_weight_filtration_of_le {ω : ι → ℝ} {x y : ℝ} {Q : Pol_101 K dep} (h : Q ∈ weight_filtration_1 p dep K ω x) (hxy : x ≤ y) :
    Q ∈ weight_filtration_1 p dep K ω y :=
  mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 h a ha).trans hxy

theorem constant_mem_unit_weight_filtration (ω : ι → ℝ) (c : K) : (C c : Pol_101 K dep) ∈ weight_filtration_1 p dep K ω 0 := by
  classical
  refine mem_iff_support_weight_le.2 fun a ha => ?_
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · subst h
    simp [Ari_102.Pri_101.PolynomialElimination_2.finrank_adjoin_le_card_of_galois_labels]
  · exact absurd rfl ha

theorem monic_division_bound (v : RelationTerm dep) (e : ℕ) : (X v ^ e : Pol_101 K dep) ∈ weighted_polynomial_subspace p dep K 1 (e * Ari_102.Pri_101.PolynomialElimination_2.exists_monic_division_degree_bound p v) := by
  classical
  refine mem_weighted_polynomial_subspace_iff.2 fun a ha => ?_
  simp only [X_pow_eq_monomial, support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at ha
  subst ha
  rw [Ari_102.Pri_101.PolynomialElimination_2.finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single, nsmul_eq_mul]
  simp

theorem variable_eq_coordinate_polynomial (v : RelationTerm dep) : (X v : Pol_101 K dep) ∈ weight_filtration_1 p dep K 1 (Ari_102.Pri_101.PolynomialElimination_2.exists_monic_division_degree_bound p v) := by
  have h := monic_division_bound (p := p) (K := K) v 1
  rw [pow_one, Nat.cast_one, one_mul] at h
  exact mem_iff_support_weight_le.2 fun a ha => (mem_weighted_polynomial_subspace_iff.1 h a ha).le

theorem prod_pow_mem_weight_filtration_1 {σ : Type} (f : σ → Pol_101 K dep) {γ : ℝ} (hf : ∀ i, f i ∈ weight_filtration_1 p dep K 1 γ)
    (S : Finset σ) (e : σ → ℕ) : ∏ i ∈ S, f i ^ e i ∈ weight_filtration_1 p dep K 1 (∑ i ∈ S, (e i : ℝ) * γ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, ← C_1]
    exact constant_mem_unit_weight_filtration 1 1
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (hf i) _) ih

theorem aeval_mem_weight_filtration_1 {σ : Type} (f : σ → Pol_101 K dep) {γ : ℝ} (hf : ∀ i, f i ∈ weight_filtration_1 p dep K 1 γ)
    {F : MvPolynomial σ K} {d : ℕ} (hF : F.IsHomogeneous d) : aeval f F ∈ weight_filtration_1 p dep K 1 (d * γ) := by
  classical
  rw [F.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  refine Submodule.smul_mem _ _ ?_
  have hd : (d : ℝ) = ∑ i ∈ s.support, (s i : ℝ) := by
    rw [← hF (mem_support_iff.1 hs)]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [Finsupp.prod, hd, Finset.sum_mul]
  exact prod_pow_mem_weight_filtration_1 f hf s.support s

end degrees


section prime_family_compatible_of_local
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem cast_prime_mul_reciprocal (x : ℕ) : ((p * x : ℕ) : ℝ) * (1 / p) = x := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [Nat.cast_mul, mul_comm, ← mul_assoc, one_div_mul_cancel hp0, one_mul]

theorem generator_mem_weight_filtration (l : Fin 5) : (X (scalar_tower_polynomial_comparison l 0) : Pol_101 K not_independent_of_single_generator) ∈ weight_filtration_1 p not_independent_of_single_generator K 1 (1 / p) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h := variable_eq_coordinate_polynomial (p := p) (K := K) (scalar_tower_polynomial_comparison l 0)
  have wed_100 : Ari_102.Pri_101.PolynomialElimination_2.exists_monic_division_degree_bound p (scalar_tower_polynomial_comparison l 0) = 1 / p := by
    simp only [Ari_102.Pri_101.PolynomialElimination_2.exists_monic_division_degree_bound, scalar_tower_polynomial_comparison, not_independent_of_single_generator, Fin.val_zero, zero_add, pow_one]
    rw [div_eq_div_iff (pow_ne_zero 2 hp0) hp0]
    ring
  rwa [wed_100] at h

omit [Fact p.Prime] in
theorem frobenius_var_zero : disjoint_average_norm_dist_bounds p not_independent_of_single_generator K (X 0) = X (scalar_tower_polynomial_comparison 0 0) ^ p := by
  rw [disjoint_average_norm_dist_bounds, aeval_X]
  simp [exists_universal_support_polynomial, scalar_tower_polynomial_comparison, WittVector.coeff_mk]

theorem coeff_pow_mem_associated_submodule (r : Fin 2 → WittVector p (Pol_101 K not_independent_of_single_generator)) {k : ℕ} (hk : 1 ≤ k)
    (v : RelationTerm (fun _ : Fin 2 => 2)) (e : ℕ) (he : (e : ℝ) * Ari_102.Pri_101.PolynomialElimination_2.exists_monic_division_degree_bound p v = 1) :
    (r v.1.1).coeff v.1.2 ^ e ∈ associated_submodule_2 p K 2 k r := by
  have h := monic_division_bound (p := p) (K := K) v e
  rw [he] at h
  rw [associated_submodule_2, Submodule.mem_map]
  refine ⟨X v ^ e, Submodule.mem_inf.2 ⟨mem_filtration_iff_support.2 fun a ha => (mem_weighted_polynomial_subspace_iff.1 h a ha).ge,
    mem_iff_support_weight_le.2 fun a ha => (mem_weighted_polynomial_subspace_iff.1 h a ha).trans_le (by exact_mod_cast hk)⟩, ?_⟩
  simp [ev]

theorem coeff_mem_associated_submodule (r : Fin 2 → WittVector p (Pol_101 K not_independent_of_single_generator)) {k : ℕ} (hk : 1 ≤ k) (q : Fin 2) :
    (r q).coeff 0 ^ p ∈ associated_submodule_2 p K 2 k r ∧ (r q).coeff 1 ∈ associated_submodule_2 p K 2 k r := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine ⟨coeff_pow_mem_associated_submodule r hk ⟨(q, 0), by norm_num⟩ p ?_, ?_⟩
  · simp only [Ari_102.Pri_101.PolynomialElimination_2.exists_monic_division_degree_bound, zero_add, pow_one]
    rw [sq, mul_div_assoc', div_self (mul_ne_zero hp0 hp0)]
  · have := coeff_pow_mem_associated_submodule r hk ⟨(q, 1), by norm_num⟩ 1 (by
      simp only [Ari_102.Pri_101.PolynomialElimination_2.exists_monic_division_degree_bound, Nat.cast_one, one_mul]
      exact div_self (pow_ne_zero _ hp0))
    simpa using this


theorem atlas_variable_power_relation (hS : conjugate_correspondence_condition) {Δ : MvPolynomial (Fin 2) K} {δ T n : ℕ} (hΔ : Δ.IsHomogeneous δ)
    (hei_103 : MvPolynomial.eval ![0, 1] Δ ≠ 0) {i j : ℕ} (hij : i + j = p * (T * δ + n + 1)) :
    ∃ a b : Pol_101 K not_independent_of_single_generator, X (scalar_tower_polynomial_comparison 0 0) ^ i * X (scalar_tower_polynomial_comparison 2 0) ^ j =
      a * aeval ![X (scalar_tower_polynomial_comparison 0 0), X (scalar_tower_polynomial_comparison 2 0)] Δ ^ (p * T) + b * disjoint_average_norm_dist_bounds p not_independent_of_single_generator K (X 0) ^ (n + 1) ∧
      a ∈ weight_filtration_1 p not_independent_of_single_generator K 1 ((n + 1 : ℕ) : ℝ) ∧ b ∈ weight_filtration_1 p not_independent_of_single_generator K 1 ((T * δ : ℕ) : ℝ) := by
  have hp := (Fact.out : p.Prime)
  have h1 : 1 ≤ p * (n + 1) := Nat.mul_pos hp.pos n.succ_pos
  have hle : p * T * δ + (p * (n + 1) - 1) ≤ p * (T * δ + n + 1) :=
    calc p * T * δ + (p * (n + 1) - 1) ≤ p * T * δ + p * (n + 1) := Nat.add_le_add_left (Nat.sub_le _ _) _
      _ = p * (T * δ + n + 1) := by ring
  have hF : (X 0 ^ i * X 1 ^ j : MvPolynomial (Fin 2) K).IsHomogeneous (p * (T * δ + n + 1)) := by
    rw [← hij]
    exact (isHomogeneous_X_pow 0 i).mul (isHomogeneous_X_pow 1 j)
  obtain ⟨A, B, hAB, hA, hB⟩ := hS K Δ δ (p * T) (p * (n + 1) - 1) (p * (T * δ + n + 1)) hΔ hei_103 hle _ hF
  rw [Nat.sub_add_cancel h1] at hAB hB
  have eA : p * (T * δ + n + 1) - p * T * δ = p * (n + 1) := Nat.sub_eq_of_eq_add (by ring)
  have eB : p * (T * δ + n + 1) - p * (n + 1) = p * (T * δ) := Nat.sub_eq_of_eq_add (by ring)
  rw [eA] at hA
  rw [eB] at hB
  have hf : ∀ l, (![X (scalar_tower_polynomial_comparison 0 0), X (scalar_tower_polynomial_comparison 2 0)] : Fin 2 → Pol_101 K not_independent_of_single_generator) l ∈ weight_filtration_1 p not_independent_of_single_generator K 1 (1 / p) := by
    intro l
    fin_cases l
    · simpa using generator_mem_weight_filtration (p := p) (K := K) 0
    · simpa using generator_mem_weight_filtration (p := p) (K := K) 2
  refine ⟨aeval ![X (scalar_tower_polynomial_comparison 0 0), X (scalar_tower_polynomial_comparison 2 0)] A, aeval ![X (scalar_tower_polynomial_comparison 0 0), X (scalar_tower_polynomial_comparison 2 0)] B, ?_, ?_, ?_⟩
  · have := congrArg (aeval ![X (scalar_tower_polynomial_comparison 0 0), X (scalar_tower_polynomial_comparison 2 0)] : MvPolynomial (Fin 2) K →ₐ[K] Pol_101 K not_independent_of_single_generator) hAB
    simp only [map_mul, map_pow, map_add, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    rw [this, frobenius_var_zero, ← pow_mul]
  · have := aeval_mem_weight_filtration_1 _ hf hA
    rwa [cast_prime_mul_reciprocal] at this
  · have := aeval_mem_weight_filtration_1 _ hf hB
    rwa [cast_prime_mul_reciprocal] at this


theorem quadratic_variable_relation (hS : conjugate_correspondence_condition) {Δ : MvPolynomial (Fin 2) K} {δ T n : ℕ} (hΔ : Δ.IsHomogeneous δ)
    (hei_103 : MvPolynomial.eval ![0, 1] Δ ≠ 0) :
    ∃ a b : Pol_101 K not_independent_of_single_generator, (X (scalar_tower_polynomial_comparison 3 0) * X (scalar_tower_polynomial_comparison 0 0) + X (scalar_tower_polynomial_comparison 4 0) * X (scalar_tower_polynomial_comparison 2 0)) ^ (p * (T * δ + n + 1)) =
      a * aeval ![X (scalar_tower_polynomial_comparison 0 0), X (scalar_tower_polynomial_comparison 2 0)] Δ ^ (p * T) + b * disjoint_average_norm_dist_bounds p not_independent_of_single_generator K (X 0) ^ (n + 1) ∧
      a ∈ weight_filtration_1 p not_independent_of_single_generator K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) ∧
      b ∈ weight_filtration_1 p not_independent_of_single_generator K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((T * δ : ℕ) : ℝ)) := by
  rw [add_pow]
  refine Finset.sum_induction _ (fun y => ∃ a b : Pol_101 K not_independent_of_single_generator,
      y = a * aeval ![X (scalar_tower_polynomial_comparison 0 0), X (scalar_tower_polynomial_comparison 2 0)] Δ ^ (p * T) + b * disjoint_average_norm_dist_bounds p not_independent_of_single_generator K (X 0) ^ (n + 1) ∧
      a ∈ weight_filtration_1 p not_independent_of_single_generator K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) ∧
      b ∈ weight_filtration_1 p not_independent_of_single_generator K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((T * δ : ℕ) : ℝ))) ?_ ?_ ?_
  · rintro _ _ ⟨a, b, rfl, ha, hb⟩ ⟨a', b', rfl, ha', hb'⟩
    exact ⟨a + a', b + b', by ring, add_mem ha ha', add_mem hb hb'⟩
  · exact ⟨0, 0, by ring, zero_mem _, zero_mem _⟩
  · intro i hi
    have hi' : i ≤ p * (T * δ + n + 1) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    obtain ⟨a, b, hab, ha, hb⟩ := atlas_variable_power_relation (p := p) hS hΔ hei_103 (Nat.add_sub_of_le hi')
    have hch : (((p * (T * δ + n + 1)).choose i : ℕ) : Pol_101 K not_independent_of_single_generator) ∈ weight_filtration_1 p not_independent_of_single_generator K 1 0 := by
      rw [← map_natCast (C : K →+* Pol_101 K not_independent_of_single_generator)]
      exact constant_mem_unit_weight_filtration 1 _
    have hc := mul_mem_weight_filtration_add_2 (mul_mem_weight_filtration_add_2 hch (pow_mem_weight_filtration_4 (generator_mem_weight_filtration (p := p) (K := K) 3) i))
      (pow_mem_weight_filtration_4 (generator_mem_weight_filtration (p := p) (K := K) 4) (p * (T * δ + n + 1) - i))
    rw [zero_add, ← add_mul, ← Nat.cast_add, Nat.add_sub_of_le hi', cast_prime_mul_reciprocal] at hc
    refine ⟨_ * a, _ * b, ?_, mul_mem_weight_filtration_add_2 hc ha, mul_mem_weight_filtration_add_2 hc hb⟩
    linear_combination ((((p * (T * δ + n + 1)).choose i : ℕ) : Pol_101 K not_independent_of_single_generator) * X (scalar_tower_polynomial_comparison 3 0) ^ i *
      X (scalar_tower_polynomial_comparison 4 0) ^ (p * (T * δ + n + 1) - i)) * hab

theorem monomial_mem_weight_filtration_2 (m : K) (L : ℕ) :
    ∑ i ∈ Finset.range L, ((C m : Pol_101 K not_independent_of_single_generator) ^ p) ^ i *
      ((X (scalar_tower_polynomial_comparison 3 0) * X (scalar_tower_polynomial_comparison 0 0) + X (scalar_tower_polynomial_comparison 4 0) * X (scalar_tower_polynomial_comparison 2 0)) ^ p) ^ (L - 1 - i) ∈
      weight_filtration_1 p not_independent_of_single_generator K 1 (2 * (L : ℝ)) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hη : (X (scalar_tower_polynomial_comparison 3 0) * X (scalar_tower_polynomial_comparison 0 0) + X (scalar_tower_polynomial_comparison 4 0) * X (scalar_tower_polynomial_comparison 2 0) : Pol_101 K not_independent_of_single_generator) ∈
      weight_filtration_1 p not_independent_of_single_generator K 1 (1 / p + 1 / p) :=
    add_mem (mul_mem_weight_filtration_add_2 (generator_mem_weight_filtration 3) (generator_mem_weight_filtration 0))
      (mul_mem_weight_filtration_add_2 (generator_mem_weight_filtration 4) (generator_mem_weight_filtration 2))
  have h2 : (p : ℝ) * (1 / p + 1 / p) = 2 := by
    rw [mul_add, mul_one_div_cancel hp0]
    norm_num
  refine Submodule.sum_mem _ fun i hi => ?_
  have hm : ((C m : Pol_101 K not_independent_of_single_generator) ^ p) ^ i ∈ weight_filtration_1 p not_independent_of_single_generator K 1 0 := by
    rw [← map_pow, ← map_pow]
    exact constant_mem_unit_weight_filtration 1 _
  have h := mul_mem_weight_filtration_add_2 hm (pow_mem_weight_filtration_4 (pow_mem_weight_filtration_4 hη p) (L - 1 - i))
  rw [h2] at h
  refine mem_binary_padic_weight_filtration_of_le h ?_
  have : ((L - 1 - i : ℕ) : ℝ) ≤ L := Nat.cast_le.2 (by omega)
  linarith

theorem mul_eq_linear_combination {R : Type} [CommRing R] {M H P A E₀ E₁ D x w₀ w₁ e g a b : R} (hM : M = H + e * g)
    (hH : H = a * D + b * x) (hP : D * P = A * x + E₀ * w₀ + E₁ * w₁) :
    M * P = x * (a * A + b * P) + w₀ * (a * E₀) + w₁ * (a * E₁) + e * (g * P) := by
  linear_combination P * hM + P * hH + a * hP

end prime_family_compatible_of_local

theorem multivariate_polynomial_comparison : polynomial_specialization_condition_122 := by
  intro p hp K hK h_loc_8746 r m Δ P A inverse_matrix_relations decode_assignment δ T n c k hS hm hr1 hΔ hei_103 hP hA h_loc_1940 number_field_polynomial_4 hrel val_151 hk
  have hL := quadratic_variable_relation (p := p) (K := K) hS hΔ hei_103 (T := T) (n := n)
  obtain ⟨a, b, hη, ha, hb⟩ := hL
  have hg := monomial_mem_weight_filtration_2 (p := p) m (T * δ + n + 1)
  have h1 : (C m : Pol_101 K not_independent_of_single_generator) ^ p - (X (scalar_tower_polynomial_comparison 3 0) * X (scalar_tower_polynomial_comparison 0 0) + X (scalar_tower_polynomial_comparison 4 0) * X (scalar_tower_polynomial_comparison 2 0)) ^ p =
      (r 1).coeff 0 ^ p := by
    rw [hr1, sub_pow_char]
  have h2 := geom_sum₂_mul ((C m : Pol_101 K not_independent_of_single_generator) ^ p)
    ((X (scalar_tower_polynomial_comparison 3 0) * X (scalar_tower_polynomial_comparison 0 0) + X (scalar_tower_polynomial_comparison 4 0) * X (scalar_tower_polynomial_comparison 2 0)) ^ p) (T * δ + n + 1)
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (C m : Pol_101 K not_independent_of_single_generator) ^ (p * (T * δ + n + 1)) =
      (X (scalar_tower_polynomial_comparison 3 0) * X (scalar_tower_polynomial_comparison 0 0) + X (scalar_tower_polynomial_comparison 4 0) * X (scalar_tower_polynomial_comparison 2 0)) ^ (p * (T * δ + n + 1)) +
      (r 1).coeff 0 ^ p * ∑ i ∈ Finset.range (T * δ + n + 1), ((C m : Pol_101 K not_independent_of_single_generator) ^ p) ^ i *
        ((X (scalar_tower_polynomial_comparison 3 0) * X (scalar_tower_polynomial_comparison 0 0) + X (scalar_tower_polynomial_comparison 4 0) * X (scalar_tower_polynomial_comparison 2 0)) ^ p) ^ (T * δ + n + 1 - 1 - i) := by
    rw [pow_mul, pow_mul]
    linear_combination (-1 : Pol_101 K not_independent_of_single_generator) * h2 + (∑ i ∈ Finset.range (T * δ + n + 1), ((C m : Pol_101 K not_independent_of_single_generator) ^ p) ^ i *
      ((X (scalar_tower_polynomial_comparison 3 0) * X (scalar_tower_polynomial_comparison 0 0) + X (scalar_tower_polynomial_comparison 4 0) * X (scalar_tower_polynomial_comparison 2 0)) ^ p) ^ (T * δ + n + 1 - 1 - i)) * h1
  have local_valuation_transfer_of_variable_family := mul_eq_linear_combination parabolic_lie_automorphism_exp_of_nilpotent_ad hη hrel
  have hk' : 2 * ((T * δ : ℕ) : ℝ) + 3 * n + 2 + c ≤ k := by
    have := hk
    rw [mul_assoc] at this
    exact_mod_cast this
  have hLr : ((T * δ + n + 1 : ℕ) : ℝ) = ((T * δ : ℕ) : ℝ) + n + 1 := by push_cast; ring
  have log_size_le : ((n + 1 : ℕ) : ℝ) = n + 1 := by push_cast; ring
  have ht : (0 : ℝ) ≤ ((T * δ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  obtain ⟨hw0, hw1⟩ := coeff_mem_associated_submodule r val_151 0
  have he := (coeff_mem_associated_submodule r val_151 1).1
  have hmem : (C m : Pol_101 K not_independent_of_single_generator) ^ (p * (T * δ + n + 1)) * P ∈
      (Submodule.span K {disjoint_average_norm_dist_bounds p not_independent_of_single_generator K (X 0) ^ (n + 1)} ⊔ associated_submodule_2 p K 2 k r) * weight_filtration_1 p not_independent_of_single_generator K 1 k := by
    rw [local_valuation_transfer_of_variable_family]
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) ?_
      refine add_mem (mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 ha hA) ?_) (mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 hb hP) ?_) <;> linarith
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right hw0) (mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 ha h_loc_1940) (by linarith))
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right hw1) (mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 ha number_field_polynomial_4) (by linarith))
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right he) (mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 hg hP) (by linarith))
  have hu : (m ^ (p * (T * δ + n + 1)))⁻¹ • ((C m : Pol_101 K not_independent_of_single_generator) ^ (p * (T * δ + n + 1)) * P) = P := by
    rw [← C_mul', ← mul_assoc, ← map_pow, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hm), map_one, one_mul]
  rw [← hu]
  exact Submodule.smul_mem _ _ hmem

end w_arith.D
