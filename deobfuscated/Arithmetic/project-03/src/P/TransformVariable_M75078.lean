module
public import P.DyadicScaleBounds_M53251
public import P.MemBinaryWeightFiltrationOfLe_M67784

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section
variable (p : ℕ) [Fact p.Prime]

theorem division_degree_at_zero (i : Fin 2) : exists_monic_division_degree_bound p (commuting_span_involution_bound i 0) = 1 / (p : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  show (p : ℝ) ^ (((0 : Fin 2) : ℕ) + 1) / (p : ℝ) ^ 2 = 1 / p
  rw [Fin.val_zero, zero_add, pow_one, pow_two, div_mul_eq_div_div, div_self hp]

theorem division_degree_at_one (i : Fin 2) : exists_monic_division_degree_bound p (commuting_span_involution_bound i 1) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  show (p : ℝ) ^ (((1 : Fin 2) : ℕ) + 1) / (p : ℝ) ^ 2 = 1
  rw [Fin.val_one]
  exact div_self (pow_ne_zero _ hp)

theorem exponent_pair_scaled_generator (a b : ℕ) (i : Fin 2) (k : ℕ) :
    (X (commuting_span_involution_bound i 0) ^ k : Pol_101 (preserves_product_and_polynomial p) not_independent_of_single_generator) ∈ weighted_polynomial_subspace p not_independent_of_single_generator (preserves_product_and_polynomial p) (real_exponent_pair a b) (k * (real_exponent_pair a b i / p)) := by
  have h := pow_mem_weighted_polynomial_subspace (Alg_101.weighted_coordinate_mem_subspace (p := p) (K := preserves_product_and_polynomial p) (real_exponent_pair a b) (commuting_span_involution_bound i 0)) k
  rw [division_degree_at_zero, mul_one_div] at h
  exact h

theorem exponent_pair_dependence (a b : ℕ) (i : Fin 2) :
    (X (commuting_span_involution_bound i 1) : Pol_101 (preserves_product_and_polynomial p) not_independent_of_single_generator) ∈ weighted_polynomial_subspace p not_independent_of_single_generator (preserves_product_and_polynomial p) (real_exponent_pair a b) (real_exponent_pair a b i) := by
  have h := Alg_101.weighted_coordinate_mem_subspace (p := p) (K := preserves_product_and_polynomial p) (real_exponent_pair a b) (commuting_span_involution_bound i 1)
  rw [division_degree_at_one, mul_one] at h
  exact h

theorem exponent_pair_weight_generator {a b w : ℕ} {f : local_pair_relation p} (hf : f.IsWeightedHomogeneous (w_arith.Roth_1.wt a b) w) :
    lo p f ∈ weighted_polynomial_subspace p not_independent_of_single_generator (preserves_product_and_polynomial p) (real_exponent_pair a b) ((w : ℝ) / p) := by
  classical
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hw : Finsupp.weight (w_arith.Roth_1.wt a b) m = w := hf (mem_support_iff.1 hm)
  have hw' : ((m 0 * a + m 1 * b : ℕ) : ℝ) = w := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
    simp [w_arith.Roth_1.wt]
  have h_monic_17 : lo p (monomial m (f.coeff m)) = f.coeff m • (X (commuting_span_involution_bound 0 0) ^ m 0 * X (commuting_span_involution_bound 1 0) ^ m 1) := by
    rw [smul_eq_C_mul, monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp [lo]
  rw [h_monic_17]
  refine Submodule.smul_mem _ _ ?_
  have h := mul_mem_filtration_add (exponent_pair_scaled_generator p a b 0 (m 0)) (exponent_pair_scaled_generator p a b 1 (m 1))
  have e0 : real_exponent_pair a b 0 = (a : ℝ) := rfl
  have e1 : real_exponent_pair a b 1 = (b : ℝ) := rfl
  have hd : (w : ℝ) / p = (m 0 : ℝ) * (real_exponent_pair a b 0 / p) + (m 1 : ℝ) * (real_exponent_pair a b 1 / p) := by
    rw [← hw', e0, e1]
    push_cast
    ring
  rw [hd]
  exact h

theorem exponent_pair_weight_sum (a b : ℕ) : matrix_pair_compatible_1 p a b ∈ weighted_polynomial_subspace p not_independent_of_single_generator (preserves_product_and_polynomial p) (real_exponent_pair a b) ((a : ℝ) + b) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hx : ∀ i j : Fin 2, (X (commuting_span_involution_bound i 0) ^ p * X (commuting_span_involution_bound j 1) : Pol_101 (preserves_product_and_polynomial p) not_independent_of_single_generator) ∈
      weighted_polynomial_subspace p not_independent_of_single_generator (preserves_product_and_polynomial p) (real_exponent_pair a b) (real_exponent_pair a b i + real_exponent_pair a b j) := by
    intro i j
    have h := mul_mem_filtration_add (exponent_pair_scaled_generator p a b i p) (exponent_pair_dependence p a b j)
    have hd : real_exponent_pair a b i + real_exponent_pair a b j = (p : ℝ) * (real_exponent_pair a b i / p) + real_exponent_pair a b j := by
      rw [mul_div_cancel₀ _ hp]
    rw [hd]
    exact h
  have e : ((a : ℝ) + b) = real_exponent_pair a b 1 + real_exponent_pair a b 0 := by
    show (a : ℝ) + b = b + a
    ring
  have e' : ((a : ℝ) + b) = real_exponent_pair a b 0 + real_exponent_pair a b 1 := rfl
  unfold matrix_pair_compatible_1
  refine Submodule.sub_mem _ ?_ ?_
  · rw [mul_assoc, C_mul', e]
    exact Submodule.smul_mem _ _ (hx 1 0)
  · rw [mul_assoc, C_mul', e']
    exact Submodule.smul_mem _ _ (hx 0 1)

theorem initial_term_const (a b : ℕ) (f : local_pair_relation p) : exists_map_of_aeval_eq_zero_iff p a b (Polynomial.C f) = lo p f := by
  show Polynomial.eval₂ (lo p).toRingHom (matrix_pair_compatible_1 p a b) (Polynomial.C f) = lo p f
  rw [Polynomial.eval₂_C]
  rfl

theorem padic_generator_bound {a b E : ℕ} {Q : auxiliary_coefficient_polynomial p} (hQ : auxiliary_degree_condition p a b E Q) :
    exists_map_of_aeval_eq_zero_iff p a b Q ∈ weighted_polynomial_subspace p not_independent_of_single_generator (preserves_product_and_polynomial p) (real_exponent_pair a b) ((E : ℝ) / p) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  show Polynomial.eval₂ (lo p).toRingHom (matrix_pair_compatible_1 p a b) Q ∈ _
  rw [Polynomial.eval₂_eq_sum_range]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases h0 : Q.coeff i = 0
  · rw [h0, map_zero, zero_mul]
    exact Submodule.zero_mem _
  · have hle : p * (a + b) * i ≤ E := by
      by_contra hlt
      exact h0 ((hQ i).2 (lt_of_not_ge hlt))
    have h1 := mul_mem_filtration_add (exponent_pair_weight_generator p (hQ i).1) (pow_mem_weighted_polynomial_subspace (exponent_pair_weight_sum p a b) i)
    have hd : (E : ℝ) / p = ((E - p * (a + b) * i : ℕ) : ℝ) / p + i * ((a : ℝ) + b) := by
      rw [Nat.cast_sub hle]
      push_cast
      field_simp
      try ring
    rw [hd]
    exact h1

end

theorem weighted_homogeneous_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {w : Fin 2 → ℕ} {n : ℕ}
    {φ : MvPolynomial (Fin 2) R} (h : φ.IsWeightedHomogeneous w n) : (map f φ).IsWeightedHomogeneous w n := by
  intro m hm
  rw [coeff_map] at hm
  exact h fun h0 => hm (by rw [h0, map_zero])

theorem is_weighted_homogeneous_pderiv {R : Type} [CommRing R] {w : Fin 2 → ℕ} {n : ℕ}
    {φ : MvPolynomial (Fin 2) R} (h : φ.IsWeightedHomogeneous w n) (i : Fin 2) :
    (pderiv i φ).IsWeightedHomogeneous w (n - w i) := by
  intro m hm
  rw [coeff_pderiv] at hm
  have h2 := h (left_ne_zero_of_mul hm)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega

private theorem weighted_homogeneous_expand (p : ℕ) {w : Fin 2 → ℕ} {n : ℕ} {φ : MvPolynomial (Fin 2) ℤ}
    (h : φ.IsWeightedHomogeneous w n) : (expand p φ).IsWeightedHomogeneous w (p * n) := by
  classical
  have hmem : expand p φ ∈ weightedHomogeneousSubmodule ℤ w (p * n) := by
    rw [φ.as_sum, map_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    rw [expand_monomial, mem_weightedHomogeneousSubmodule]
    exact isWeightedHomogeneous_monomial _ _ _ (by rw [map_nsmul, h (mem_support_iff.1 hm), smul_eq_mul])
  exact (mem_weightedHomogeneousSubmodule _ _ _ _).1 hmem

private theorem weighted_homogeneous_transform (p : ℕ) {w : Fin 2 → ℕ} {n : ℕ} {φ : MvPolynomial (Fin 2) ℤ}
    (h : φ.IsWeightedHomogeneous w n) : (bivariate_transform p φ).IsWeightedHomogeneous w (p * n) := by
  classical
  have hS : (expand p φ - φ ^ p).IsWeightedHomogeneous w (p * n) := by
    have h1 := weighted_homogeneous_expand p h
    have h2 := h.pow p
    rw [smul_eq_mul] at h2
    have hmem : expand p φ - φ ^ p ∈ weightedHomogeneousSubmodule ℤ w (p * n) :=
      Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule _ _ _ _).2 h1)
        ((mem_weightedHomogeneousSubmodule _ _ _ _).2 h2)
    exact (mem_weightedHomogeneousSubmodule _ _ _ _).1 hmem
  have hmem : bivariate_transform p φ ∈ weightedHomogeneousSubmodule ℤ w (p * n) := by
    unfold bivariate_transform
    refine Submodule.sum_mem _ fun m hm => ?_
    rw [mem_weightedHomogeneousSubmodule]
    exact isWeightedHomogeneous_monomial _ _ _ (hS (mem_support_iff.1 hm))
  exact (mem_weightedHomogeneousSubmodule _ _ _ _).1 hmem

section
variable (p : ℕ) [Fact p.Prime]

theorem exponent_pair_weight_div_prime (h_arg_10062 : constant_coeff_eq_lo_condition) {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ}
    (hΦ : IsWeightedHomogeneous (w_arith.Roth_1.wt a b) Φ δ) :
    (witt_polynomial_lift_3 p Φ).coeff 0 ∈ weighted_polynomial_subspace p not_independent_of_single_generator (preserves_product_and_polynomial p) (real_exponent_pair a b) ((δ : ℝ) / p) := by
  rw [h_arg_10062 p Φ]
  exact exponent_pair_weight_generator p (weighted_homogeneous_map _ hΦ)

theorem exponent_pair_weight (h_arg_1144 : auxiliary_vanishing_condition) {a b δ : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} (ha : a ≤ δ) (hb : b ≤ δ)
    (hΦ : IsWeightedHomogeneous (w_arith.Roth_1.wt a b) Φ δ) :
    (witt_polynomial_lift_3 p Φ).coeff 1 ∈ weighted_polynomial_subspace p not_independent_of_single_generator (preserves_product_and_polynomial p) (real_exponent_pair a b) (δ : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hlo_115 : (local_pair_of_polynomial p Φ).IsWeightedHomogeneous (w_arith.Roth_1.wt a b) δ := weighted_homogeneous_map _ hΦ
  have h_loc_5629 : ∀ i : Fin 2, w_arith.Roth_1.wt a b i ≤ δ →
      lo p (pderiv i (local_pair_of_polynomial p Φ)) ^ p * X (commuting_span_involution_bound i 1) ∈ weighted_polynomial_subspace p not_independent_of_single_generator (preserves_product_and_polynomial p) (real_exponent_pair a b) (δ : ℝ) := by
    intro i hi
    have h := mul_mem_filtration_add (pow_mem_weighted_polynomial_subspace (exponent_pair_weight_generator p (is_weighted_homogeneous_pderiv hlo_115 i)) p)
      (exponent_pair_dependence p a b i)
    have hwi : real_exponent_pair a b i = (w_arith.Roth_1.wt a b i : ℝ) := by
      fin_cases i <;> rfl
    have hd : (δ : ℝ) = (p : ℝ) * (((δ - w_arith.Roth_1.wt a b i : ℕ) : ℝ) / p) + real_exponent_pair a b i := by
      rw [mul_div_cancel₀ _ hp, hwi, Nat.cast_sub hi]
      ring
    rw [hd]
    exact h
  have hc : lo p (local_relation_of_bivariate p Φ) ∈ weighted_polynomial_subspace p not_independent_of_single_generator (preserves_product_and_polynomial p) (real_exponent_pair a b) (δ : ℝ) := by
    have h := exponent_pair_weight_generator p (weighted_homogeneous_map (Int.castRingHom (preserves_product_and_polynomial p)) (weighted_homogeneous_transform p hΦ))
    have hd : (δ : ℝ) = ((p * δ : ℕ) : ℝ) / p := by
      push_cast
      field_simp
      try ring
    rw [hd]
    exact h
  rw [h_arg_1144 p Φ]
  exact Submodule.add_mem _ (Submodule.add_mem _ (h_loc_5629 0 ha) (h_loc_5629 1 hb)) hc

theorem pair_relation_affine_frobenius (a b : ℕ) (l m : ZMod p) (Ψ : MvPolynomial (Fin 2) ℤ) :
    ∃ v : local_pair_relation p, residue_auxiliary_polynomial_1 p a b l m Ψ = Polynomial.C (polynomial_pair_relation p l m Ψ ^ p) * Polynomial.X + Polynomial.C v := by
  haveI : CharP (preserves_product_and_polynomial p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (preserves_product_and_polynomial p)).injective p
  haveI : CharP (local_pair_relation p) p := charP_of_injective_algebraMap (MvPolynomial.C_injective (Fin 2) (preserves_product_and_polynomial p)) p
  refine ⟨C (algebraMap (ZMod p) (preserves_product_and_polynomial p) l) * (C (b : preserves_product_and_polynomial p) * X 1 ^ p * local_relation_of_bivariate p Ψ) -
    C (algebraMap (ZMod p) (preserves_product_and_polynomial p) m) * (C (a : preserves_product_and_polynomial p) * X 0 ^ p * local_relation_of_bivariate p Ψ), ?_⟩
  have hc : ∀ c : ZMod p, (C (algebraMap (ZMod p) (preserves_product_and_polynomial p) c) : local_pair_relation p) ^ p = C (algebraMap (ZMod p) (preserves_product_and_polynomial p) c) := by
    intro c
    rw [← map_pow, ← map_pow, ZMod.pow_card]
  have hfr : polynomial_pair_relation p l m Ψ ^ p = C (algebraMap (ZMod p) (preserves_product_and_polynomial p) l) * pderiv 0 (local_pair_of_polynomial p Ψ) ^ p +
      C (algebraMap (ZMod p) (preserves_product_and_polynomial p) m) * pderiv 1 (local_pair_of_polynomial p Ψ) ^ p := by
    unfold polynomial_pair_relation
    rw [add_pow_char, mul_pow, mul_pow, hc, hc]
  rw [hfr]
  simp only [residue_auxiliary_polynomial_1, auxiliary_coeff_poly, auxiliary_polynomial_coefficient, map_add, map_sub, map_mul, map_neg]
  ring

theorem transform_variable (i : Fin 2) : disjoint_average_norm_dist_bounds p not_independent_of_single_generator (preserves_product_and_polynomial p) (X i) = X (commuting_span_involution_bound i 0) ^ p := by
  rw [disjoint_average_norm_dist_bounds, aeval_X]
  show (exists_universal_support_polynomial p not_independent_of_single_generator (preserves_product_and_polynomial p) i).coeff 0 ^ p ^ 1 = X (commuting_span_involution_bound i 0) ^ p
  rw [pow_one]
  rfl

private theorem lo_variable (i : Fin 2) : lo p (X i) = X (commuting_span_involution_bound i 0) := rename_X _ _

theorem weighted_homogeneous_specialization (h_arg_11179 : auxiliary_support_condition) (h_arg_12151 : auxiliary_transform_condition) (h_arg_11663 : dyadic_multivariate_degree_condition) (h_arg_6159 : auxiliary_polynomial_condition)
    (h_arg_10062 : constant_coeff_eq_lo_condition) {a b δ ν T : ℕ} {Φ : MvPolynomial (Fin 2) ℤ} {Q : auxiliary_coefficient_polynomial p} (l m : ZMod p)
    (hΦ : IsWeightedHomogeneous (w_arith.Roth_1.wt a b) Φ δ) (hT : Q.natDegree ≤ T)
    (hr : IsRelPrime (polynomial_pair_relation p l m Φ) (local_pair_of_polynomial p Φ)) (hI : auxiliary_polynomial_relation p a b (local_pair_of_polynomial p Φ) (residue_auxiliary_polynomial_1 p a b l m Φ) (p * ν) Q) :
    ∃ A' : ℕ → Pol_101 (preserves_product_and_polynomial p) not_independent_of_single_generator, lo p ((polynomial_pair_relation p l m Φ ^ p) ^ T) * exists_map_of_aeval_eq_zero_iff p a b Q =
      ∑ j ∈ Finset.range (ν + 1), ((witt_polynomial_lift_3 p Φ).coeff 0 ^ p) ^ (ν - j) * (witt_polynomial_lift_3 p Φ).coeff 1 ^ j * A' j := by
  obtain ⟨v, wed_100⟩ := pair_relation_affine_frobenius p a b l m Φ
  rw [wed_100] at hI
  obtain ⟨c, hc, -⟩ := h_arg_11179 p a b 0 T 0 (polynomial_pair_relation p l m Φ ^ p) v Q hT
  have height_ratio_le := h_arg_12151 p a b (p * ν) T (local_pair_of_polynomial p Φ) (polynomial_pair_relation p l m Φ ^ p) v c Q (hr.pow_left) hI hT hc
  have hex : ∀ j, ∃ e : local_pair_relation p, j ≤ T → c j = local_pair_of_polynomial p Φ ^ (p * ν - p * j) * e := by
    intro j
    by_cases hj : j ≤ T
    · obtain ⟨e, he⟩ := height_ratio_le j hj
      exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose e he using hex
  obtain ⟨hX, hY⟩ := h_arg_6159 p a b δ Φ hΦ
  have hom : exists_map_of_aeval_eq_zero_iff p a b (Polynomial.C (polynomial_pair_relation p l m Φ ^ p) * Polynomial.X + Polynomial.C v) =
      (C (algebraMap (ZMod p) (preserves_product_and_polynomial p) l) * C (b : preserves_product_and_polynomial p) * X (commuting_span_involution_bound 1 0) ^ p -
          C (algebraMap (ZMod p) (preserves_product_and_polynomial p) m) * C (a : preserves_product_and_polynomial p) * X (commuting_span_involution_bound 0 0) ^ p) * (witt_polynomial_lift_3 p Φ).coeff 1 +
        (C (algebraMap (ZMod p) (preserves_product_and_polynomial p) m) * C (δ : preserves_product_and_polynomial p) * X (commuting_span_involution_bound 0 1) -
          C (algebraMap (ZMod p) (preserves_product_and_polynomial p) l) * C (δ : preserves_product_and_polynomial p) * X (commuting_span_involution_bound 1 1)) * (witt_polynomial_lift_3 p Φ).coeff 0 ^ p := by
    rw [← wed_100, residue_auxiliary_polynomial_1, map_sub, map_mul, map_mul, hX, hY, initial_term_const, initial_term_const]
    simp only [lo, rename_C]
    ring
  obtain ⟨A', hA'⟩ := h_arg_11663 (Pol_101 (preserves_product_and_polynomial p) not_independent_of_single_generator) ((witt_polynomial_lift_3 p Φ).coeff 0 ^ p) ((witt_polynomial_lift_3 p Φ).coeff 1)
    (C (algebraMap (ZMod p) (preserves_product_and_polynomial p) l) * C (b : preserves_product_and_polynomial p) * X (commuting_span_involution_bound 1 0) ^ p -
      C (algebraMap (ZMod p) (preserves_product_and_polynomial p) m) * C (a : preserves_product_and_polynomial p) * X (commuting_span_involution_bound 0 0) ^ p)
    (C (algebraMap (ZMod p) (preserves_product_and_polynomial p) m) * C (δ : preserves_product_and_polynomial p) * X (commuting_span_involution_bound 0 1) -
      C (algebraMap (ZMod p) (preserves_product_and_polynomial p) l) * C (δ : preserves_product_and_polynomial p) * X (commuting_span_involution_bound 1 1)) ν T (fun j => lo p (e j))
  refine ⟨A', ?_⟩
  rw [← hA', ← initial_term_const p a b ((polynomial_pair_relation p l m Φ ^ p) ^ T), ← map_mul (exists_map_of_aeval_eq_zero_iff p a b), hc, map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h_loc_10535 : j ≤ T := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hcj : lo p (c j) = ((witt_polynomial_lift_3 p Φ).coeff 0 ^ p) ^ (ν - j) * lo p (e j) := by
    rw [he j h_loc_10535, map_mul, map_pow, ← h_arg_10062 p Φ, ← pow_mul, mul_tsub]
  rw [map_mul, map_pow, initial_term_const, hom, hcj]

end

theorem polynomial_bound_of_finite_primes (h_arg_13538 : binary_polynomial_condition_1) (h_arg_11179 : auxiliary_support_condition) (h_arg_12151 : auxiliary_transform_condition) (h_arg_11663 : dyadic_multivariate_degree_condition) (h_arg_350 : determinant_mod_image_ideal_condition) (h_arg_7586 : mvpoly_height_condition) (h_arg_6159 : auxiliary_polynomial_condition) (h_arg_10062 : constant_coeff_eq_lo_condition) (h_arg_1144 : auxiliary_vanishing_condition) (h_arg_2721 : auxiliary_polynomial_condition_7) (h_arg_5132 : mvpoly_vanishing_condition) (h_arg_12420 : local_pair_condition_of_weighted_homogeneous) : mvpoly_independence_condition := by
  intro p _ a b δ ν E T Φ Q hΦ hlo_168 hν h_arg_11725 hT hle_123 hiso hind i
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h_mem_1783 : δ + 2 < p := by
    have h1 : δ + ν + 2 ≤ (δ + ν + 2) ^ 5 := Nat.le_self_pow (by norm_num) _
    omega
  have ha := hΦ.pos
  have hab := hΦ.le
  have h_loc_15676 := hΦ.exi_138
  obtain ⟨l₁, m₁, l₂, m₂, w₁, w₂, hw₁, hw₂, hr₁, hd₁, hG₁, hr₂, hd₂, hG₂, hr₁₂⟩ :=
    h_arg_7586 p a b δ Φ hΦ hlo_168 h_mem_1783
  obtain ⟨A₁, h₁⟩ := weighted_homogeneous_specialization p h_arg_11179 h_arg_12151 h_arg_11663 h_arg_6159 h_arg_10062 l₁ m₁ hΦ.iso hT hr₁ (hind l₁ m₁ hr₁ hd₁)
  obtain ⟨A₂, h₂⟩ := weighted_homogeneous_specialization p h_arg_11179 h_arg_12151 h_arg_11663 h_arg_6159 h_arg_10062 l₂ m₂ hΦ.iso hT hr₂ (hind l₂ m₂ hr₂ hd₂)
  have hwi : 1 ≤ w_arith.Roth_1.wt a b i := by
    fin_cases i
    · show 1 ≤ a
      omega
    · show 1 ≤ b
      omega
  have hf₁ := (hG₁.pow p).pow T
  have hf₂ := (hG₂.pow p).pow T
  have hlt : T • p • w₁ + T • p • w₂ < w_arith.Roth_1.wt a b i * (p * (2 * δ * T)) + a + b := by
    simp only [smul_eq_mul]
    have e1 : T * (p * w₁) ≤ T * (p * δ) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hw₁.le)
    have e2 : T * (p * w₂) ≤ T * (p * δ) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hw₂.le)
    have spe_100 : p * (2 * δ * T) ≤ w_arith.Roth_1.wt a b i * (p * (2 * δ * T)) := Nat.le_mul_of_pos_left _ hwi
    have finite_prime_condition_of_max_valuation_diff : p * (2 * δ * T) = T * (p * δ) + T * (p * δ) := by ring
    omega
  obtain ⟨A, B, hAB⟩ := h_arg_350 p a b _ _ (p * (2 * δ * T)) _ _ i ha (by omega) hΦ.eventually_distance_bound_of_rationality hf₁ hf₂
    hr₁₂.pow_left.pow_left.pow_right.pow_right hlt
  have hF : disjoint_average_norm_dist_bounds p not_independent_of_single_generator (preserves_product_and_polynomial p) (X i) ^ (2 * δ * T) * exists_map_of_aeval_eq_zero_iff p a b Q = ∑ j ∈ Finset.range (ν + 1),
      ((witt_polynomial_lift_3 p Φ).coeff 0 ^ (p * (ν - j)) * (witt_polynomial_lift_3 p Φ).coeff 1 ^ j) * (lo p A * A₁ j + lo p B * A₂ j) := by
    rw [transform_variable, ← pow_mul, ← lo_variable p i, ← map_pow, hAB, map_add, map_mul, map_mul, add_mul, mul_assoc,
      mul_assoc, h₁, h₂, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_mul]
    ring
  have h_loc_3015 := exponent_pair_weight_div_prime p h_arg_10062 hΦ.iso
  have h_le_1160 := exponent_pair_weight p h_arg_1144 (by omega : a ≤ δ) (by omega : b ≤ δ) hΦ.iso
  have h_diff_80 : disjoint_average_norm_dist_bounds p not_independent_of_single_generator (preserves_product_and_polynomial p) (X i) ^ (2 * δ * T) * exists_map_of_aeval_eq_zero_iff p a b Q ∈
      weighted_polynomial_subspace p not_independent_of_single_generator (preserves_product_and_polynomial p) (real_exponent_pair a b) (((2 * δ * T : ℕ) : ℝ) * real_exponent_pair a b i + (E : ℝ) / p) := by
    refine mul_mem_filtration_add ?_ (padic_generator_bound p hiso)
    rw [transform_variable, ← pow_mul]
    have h := exponent_pair_scaled_generator p a b i (p * (2 * δ * T))
    have hd : ((2 * δ * T : ℕ) : ℝ) * real_exponent_pair a b i = ((p * (2 * δ * T) : ℕ) : ℝ) * (real_exponent_pair a b i / p) := by
      push_cast
      field_simp
      try ring
    rw [hd]
    exact h
  have hG : ∀ j, (witt_polynomial_lift_3 p Φ).coeff 0 ^ (p * (ν - j)) * (witt_polynomial_lift_3 p Φ).coeff 1 ^ j ∈
      weighted_polynomial_subspace p not_independent_of_single_generator (preserves_product_and_polynomial p) (real_exponent_pair a b) (((p * (ν - j) : ℕ) : ℝ) * ((δ : ℝ) / p) + (j : ℝ) * δ) :=
    fun j => mul_mem_filtration_add (pow_mem_weighted_polynomial_subspace h_loc_3015 _) (pow_mem_weighted_polynomial_subspace h_le_1160 _)
  obtain ⟨A', h_arg_4830, hA'⟩ := h_arg_2721 p (real_exponent_pair a b) ν _
    (fun j => (witt_polynomial_lift_3 p Φ).coeff 0 ^ (p * (ν - j)) * (witt_polynomial_lift_3 p Φ).coeff 1 ^ j)
    (fun j => lo p A * A₁ j + lo p B * A₂ j) (((2 * δ * T : ℕ) : ℝ) * real_exponent_pair a b i + (E : ℝ) / p)
    (fun j => ((p * (ν - j) : ℕ) : ℝ) * ((δ : ℝ) / p) + (j : ℝ) * δ) h_diff_80 hG hF
  refine ⟨2 * δ * T, A', hle_123, fun j => ?_, hA'⟩
  refine Alg_101.meb_100 (fun _ => le_rfl) ?_ (h_arg_4830 j)
  show ((2 * δ * T : ℕ) : ℝ) * real_exponent_pair a b i + (E : ℝ) / p - (((p * (ν - j) : ℕ) : ℝ) * ((δ : ℝ) / p) + (j : ℝ) * δ) ≤
    (E : ℝ) / p + real_exponent_pair a b i * ((2 * δ * T : ℕ) : ℝ) - δ * ν
  have h1 : ((p * (ν - j) : ℕ) : ℝ) * ((δ : ℝ) / p) = ((ν - j : ℕ) : ℝ) * δ := by
    rw [Nat.cast_mul]
    field_simp
    try ring
  have h2 : (ν : ℝ) ≤ ((ν - j : ℕ) : ℝ) + j := by exact_mod_cast (by omega : ν ≤ ν - j + j)
  have h4 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg δ : (0 : ℝ) ≤ δ)
  rw [h1]
  nlinarith [h4]

end w_arith.Roth_1.NaturalScalarFamilyCondition
