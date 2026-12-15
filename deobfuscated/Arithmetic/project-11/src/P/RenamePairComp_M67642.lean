import P.FiveVariableRelationTerm_M31156
import P.DerivationTripleMul_M80791
import P.PrimeDerivationEq_M96017
import P.WeightedComponentHomogeneousMul_M36846

noncomputable section
namespace ExplicitBounds_1.Curves_1
open MvPolynomial

section Helpers
variable {K : Type} [Field K]

private theorem rename_pair_comp (Δ : MvPolynomial (Fin 2) K) :
    constant_degree_atlas K (rename ![(0 : Fin 3), 2] Δ) =
      rename (fun i => (![(0 : Fin 3), 2] i, (0 : Fin 2))) Δ := by
  change rename (fun j => (j, (0 : Fin 2))) (rename ![(0 : Fin 3), 2] Δ) = _
  rw [rename_rename]
  rfl

private theorem prime_derivation_rename_eq_zero (p : ℕ) (Δ : MvPolynomial (Fin 2) K) :
    prime_derivation p K (constant_degree_atlas K (rename ![(0 : Fin 3), 2] Δ)) = 0 := by
  classical
  refine derivation_eq_zero_of_forall_mem_vars fun v wed_100 => ?_
  rw [rename_pair_comp] at wed_100
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ _ wed_100)
  fin_cases i <;> simp [prime_derivation_eq, pderiv_X]

private theorem rename_weighted_homogeneous_1 (a p : ℕ) {Δ : MvPolynomial (Fin 2) K}
    {δ : ℕ} (hΔ : Δ.IsHomogeneous δ) :
    (constant_degree_atlas K (rename ![(0 : Fin 3), 2] Δ)).IsWeightedHomogeneous (exponent_table_1 a p) δ := by
  classical
  rw [rename_pair_comp]
  intro d hd
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ _ _ hd
  rw [← hΔ hu, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (h := fun v c => c • exponent_table_1 a p v)
      (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  refine Finsupp.sum_congr fun i _ => ?_
  fin_cases i <;> simp [exponent_table_1, ternary_exponent]

end Helpers

private theorem polynomial_size_product_bound (p a M : ℕ) (ha : 1 ≤ a) :
    p * (bidegree_bound a (M + 1) + 1) ≤
      (prime_power_degree_bound p a (M + 1) + ideal_degree_bound_2 p (M + 1)) *
        polynomial_size_bound_1 a (M + 1) := by
  have hk : p ≤ 4 * (M + 1) * ideal_degree_bound_2 p (M + 1) := by
    have h := Nat.lt_div_mul_add (a := p + 4 * (M + 1) - 1) (show 0 < 4 * (M + 1) by omega)
    rw [ideal_degree_bound_2]
    generalize (p + 4 * (M + 1) - 1) / (4 * (M + 1)) = q at h ⊢
    generalize hs : q * (4 * (M + 1)) = s at h
    rw [mul_comm, hs]
    omega
  simp only [bidegree_bound, prime_power_degree_bound, polynomial_size_bound_1, Nat.add_sub_cancel]
  nlinarith [Nat.mul_le_mul_right (2 * a * (M + 1)) hk]

theorem prime_derivation_gap_identity {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {a N δ : ℕ}
    {wei_121 tez_100 Q : polynomial_algebra K} {Δ : MvPolynomial (Fin 2) K} (ha : 1 ≤ a) (hN : 1 ≤ N)
    (hg : prime_derivation p K wei_121 ≠ 0) (hw1 : prime_derivation p K tez_100 = -(wei_121 ^ (p - 1) * prime_derivation p K wei_121))
    (h_loc_18451 : (prime_derivation p K wei_121).IsWeightedHomogeneous (exponent_table_1 a p) (a * (N - 1)))
    (h_arg_7061 : wei_121.IsWeightedHomogeneous (exponent_table_1 a p) (a * N))
    (h_arg_9909 : tez_100.IsWeightedHomogeneous (exponent_table_1 a p) (p * (a * N)))
    (hQ : Q.IsWeightedHomogeneous (exponent_table_1 a p) (prime_power_degree_bound p a N))
    (hΔ : Δ.IsHomogeneous δ)
    (hmem : constant_degree_atlas K (MvPolynomial.rename ![(0 : Fin 3), 2] Δ) ^ p * Q ∈
      Ideal.span {MvPolynomial.X (0, 0) ^ (prime_power_degree_bound p a N + ideal_degree_bound_2 p N), wei_121,
        tez_100}) :
    ∃ P A inverse_matrix_relations decode_assignment : polynomial_algebra K, P.IsWeightedHomogeneous (exponent_table_1 a p) (p
      * bidegree_bound a N) ∧
      (∀ ξ : Fin 3 × Fin 2 → K, MvPolynomial.eval ξ wei_121 = 0 →
        MvPolynomial.eval ξ P = MvPolynomial.eval ξ (prime_derivation p K wei_121) ^ (2 * p) *
          MvPolynomial.eval ξ Q ^ polynomial_size_bound_1 a N) ∧
      constant_degree_atlas K (MvPolynomial.rename ![(0 : Fin 3), 2] Δ) ^ (p * polynomial_size_bound_1 a N) * P =
        A * MvPolynomial.X (0, 0) ^ (p * (bidegree_bound a N + 1)) + inverse_matrix_relations * wei_121 ^ p + decode_assignment * tez_100 ∧
      A.IsWeightedHomogeneous (exponent_table_1 a p)
        (p * (polynomial_size_bound_1 a N * δ + bidegree_bound a N) - p * (bidegree_bound a N + 1)) ∧
      inverse_matrix_relations.IsWeightedHomogeneous (exponent_table_1 a p)
        (p * (polynomial_size_bound_1 a N * δ + bidegree_bound a N) - p * (a * N)) ∧
      decode_assignment.IsWeightedHomogeneous (exponent_table_1 a p)
        (p * (polynomial_size_bound_1 a N * δ + bidegree_bound a N) - p * (a * N)) := by
  classical
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hL : prime_derivation p K (constant_degree_atlas K (rename ![(0 : Fin 3), 2] Δ) ^
      (p * polynomial_size_bound_1 a (M + 1))) = 0 := by
    rw [Derivation.leibniz_pow, prime_derivation_rename_eq_zero, smul_zero, smul_zero]
  have hX : ∀ k, prime_derivation p K (X ((0 : Fin 3), (0 : Fin 2)) ^ k) = 0 := fun k => by
    simp [Derivation.leibniz_pow, prime_derivation_eq, pderiv_X]
  have h_loc_2631 : (derivation_combination p (prime_derivation p K) (prime_derivation p K wei_121) wei_121
      (Q ^ polynomial_size_bound_1 a (M + 1))).IsWeightedHomogeneous (exponent_table_1 a p)
        (p * bidegree_bound a (M + 1)) := by
    have h_loc_12455 : wei_121.IsWeightedHomogeneous (fun v => (exponent_table_1 a p v : ℤ))
        (((a * (M + 1 - 1) : ℕ) : ℤ) + a) := by
      convert (weighted_homogeneous_int_cast_iff_1 _ _ _).2 h_arg_7061 using 1
      push_cast [Nat.add_sub_cancel]
      ring
    have h := weighted_homogeneous_relation hp a ((weighted_homogeneous_int_cast_iff_1 _ _ _).2 h_loc_18451)
      h_loc_12455 ((weighted_homogeneous_int_cast_iff_1 _ _ _).2 (hQ.pow (polynomial_size_bound_1 a (M + 1))))
    rw [← weighted_homogeneous_int_cast_iff_1]
    convert h using 1
    simp only [bidegree_bound, prime_power_degree_bound, smul_eq_mul, Nat.add_sub_cancel]
    push_cast
    ring
  have exi_115 : ∀ ξ : Fin 3 × Fin 2 → K, eval ξ wei_121 = 0 →
      eval ξ (derivation_combination p (prime_derivation p K) (prime_derivation p K wei_121) wei_121 (Q ^ polynomial_size_bound_1 a (M + 1))) =
        eval ξ (prime_derivation p K wei_121) ^ (2 * p) * eval ξ Q ^ polynomial_size_bound_1 a (M + 1) := by
    intro ξ hξ
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1
      (transform_sub_pow_mul_mem_span (prime_derivation p K) p (prime_derivation p K wei_121) wei_121 (Q ^ polynomial_size_bound_1 a (M + 1)))
    have h := congrArg (eval ξ) hr
    simp only [map_mul, map_sub, map_pow, hξ, mul_zero] at h
    exact sub_eq_zero.1 h.symm
  obtain ⟨α, z, hz, h_loc_8258⟩ := Ideal.mem_span_insert.1 hmem
  have hdiff : (constant_degree_atlas K (rename ![(0 : Fin 3), 2] Δ) ^ p * Q) ^ polynomial_size_bound_1 a (M + 1) -
      (α * X ((0 : Fin 3), (0 : Fin 2)) ^ (prime_power_degree_bound p a (M + 1) +
        ideal_degree_bound_2 p (M + 1))) ^ polynomial_size_bound_1 a (M + 1) ∈ Ideal.span {wei_121, tez_100} :=
    Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow _ _ _) (by rwa [h_loc_8258, add_sub_cancel_left])
  obtain ⟨inverse_matrix_relations, decode_assignment, hE⟩ := Ideal.mem_span_pair.1 hdiff
  have hlo_102 : constant_degree_atlas K (rename ![(0 : Fin 3), 2] Δ) ^ (p * polynomial_size_bound_1 a (M + 1)) *
      derivation_combination p (prime_derivation p K) (prime_derivation p K wei_121) wei_121 (Q ^ polynomial_size_bound_1 a (M + 1)) =
      X ((0 : Fin 3), (0 : Fin 2)) ^ ((prime_power_degree_bound p a (M + 1) +
        ideal_degree_bound_2 p (M + 1)) * polynomial_size_bound_1 a (M + 1)) *
          derivation_combination p (prime_derivation p K) (prime_derivation p K wei_121) wei_121 (α ^ polynomial_size_bound_1 a (M + 1)) +
        (derivation_combination p (prime_derivation p K) (prime_derivation p K wei_121) wei_121 (wei_121 * inverse_matrix_relations) +
          derivation_combination p (prime_derivation p K) (prime_derivation p K wei_121) wei_121 (tez_100 * decode_assignment)) := by
    rw [← weighted_operator_mul_const _ _ _ _ hL, ← weighted_operator_mul_const _ _ _ _ (hX _),
      ← weighted_operator_add_1, ← weighted_operator_add_1]
    congr 1
    rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow]
    linear_combination -hE
  set I := Ideal.span (Set.range
    ![X ((0 : Fin 3), (0 : Fin 2)) ^ (p * (bidegree_bound a (M + 1) + 1)), wei_121 ^ p, tez_100])
  have h0 : X ((0 : Fin 3), (0 : Fin 2)) ^ (p * (bidegree_bound a (M + 1) + 1)) ∈ I :=
    Ideal.subset_span ⟨0, rfl⟩
  have h1 : Ideal.span {wei_121 ^ p, tez_100} ≤ I :=
    Ideal.span_le.2 (Set.insert_subset_iff.2 ⟨Ideal.subset_span ⟨1, rfl⟩,
      Set.singleton_subset_iff.2 (Ideal.subset_span ⟨2, rfl⟩)⟩)
  have h_loc_17787 : constant_degree_atlas K (rename ![(0 : Fin 3), 2] Δ) ^ (p * polynomial_size_bound_1 a (M + 1)) *
      derivation_combination p (prime_derivation p K) (prime_derivation p K wei_121) wei_121 (Q ^ polynomial_size_bound_1 a (M + 1)) ∈ I := by
    rw [hlo_102]
    refine add_mem (Ideal.mul_mem_right _ _ (Ideal.mem_of_dvd _ (pow_dvd_pow _
      (polynomial_size_product_bound p a M ha)) h0)) (add_mem ?_ (h1 ?_))
    · exact h1 (Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
        (transform_mem_span_pow _ p _ wei_121 inverse_matrix_relations rfl))
    · exact transform_mem_pair_span _ p _ wei_121 tez_100 decode_assignment hw1
  have h_mem_1227 : ∀ i, (![X ((0 : Fin 3), (0 : Fin 2)) ^ (p * (bidegree_bound a (M + 1) + 1)),
      wei_121 ^ p, tez_100] i).IsWeightedHomogeneous (exponent_table_1 a p)
        (![p * (bidegree_bound a (M + 1) + 1), p * (a * (M + 1)), p * (a * (M + 1))] i) := by
    intro i
    fin_cases i
    · simpa [exponent_table_1, ternary_exponent] using
        (isWeightedHomogeneous_X K (exponent_table_1 a p) ((0 : Fin 3), (0 : Fin 2))).pow
          (p * (bidegree_bound a (M + 1) + 1))
    · simpa using h_arg_7061.pow p
    · exact h_arg_9909
  have hLP := ((rename_weighted_homogeneous_1 a p hΔ).pow
    (p * polynomial_size_bound_1 a (M + 1))).mul h_loc_2631
  rw [smul_eq_mul, mul_assoc, ← mul_add] at hLP
  obtain ⟨c, hc, h_loc_8932⟩ := exists_weighted_homogeneous_representation _ _ _ h_mem_1227 hLP h_loc_17787
  refine ⟨_, c 0, c 1, c 2, h_loc_2631, exi_115, ?_, (h_loc_8932 0).1, (h_loc_8932 1).1, (h_loc_8932 2).1⟩
  rw [hc, Fin.sum_univ_three]
  rfl

end ExplicitBounds_1.Curves_1
