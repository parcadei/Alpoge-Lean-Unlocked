import P.FgAdjoinAndIsTranscendenceBasis_M51297

noncomputable section
namespace ExplicitBounds_1.Curves_1
open Polynomial

private theorem exists_coeffwise_division {K : Type} [Field K] (u : K[X][X]) (h : K[X]) :
    ∃ m ρ : K[X][X], u = C h * m + ρ ∧ ∀ i, ρ.coeff i = u.coeff i % h := by
  refine ⟨∑ i ∈ u.support, monomial i (u.coeff i / h),
    ∑ i ∈ u.support, monomial i (u.coeff i % h), ?_, fun j => ?_⟩
  · ext1 j
    rw [coeff_add, coeff_C_mul, finsetSum_coeff, finsetSum_coeff]
    simp only [coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with hj
    · exact (EuclideanDomain.div_add_mod _ _).symm
    · rw [notMem_support_iff.1 hj]; simp
  · rw [finsetSum_coeff]
    simp only [coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with hj
    · rfl
    · rw [notMem_support_iff.1 hj, EuclideanDomain.zero_mod]

private theorem polynomial_ideal_pow {K : Type} [Field K] {a : ℕ} {n : ℤ} {x : K[X][X]}
    (hx : iterated_polynomial_condition_1 a n x) (k : ℕ) : iterated_polynomial_condition_1 a (k * n) (x ^ k) := by
  induction k with
  | zero => simpa using iterated_polynomial_condition_1.abs_monomial_le_sup_pow (K := K) (a := a) 0 0
  | succ k ih => simpa [pow_succ, add_mul] using ih.mul hx

theorem prime_cutoff_chart_condition {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime]
    [CharP K p] {a N : ℕ} {G b c : K[X][X]} {Δ : K[X]} (hA : MonicDegreeHypotheses p a N G b c Δ)
    (hp : 12 * a * N ^ 2 < p) {q qs definable_chart_fiber_condition R R' : K[X][X]}
    (h : prime_cutoff_bound p G b c Δ q qs definable_chart_fiber_condition R R') (hR : polynomial_congruence_condition_2 p a N 0 R R') :
    ∃ q' h_arg_14021 h_arg_8318 : K[X][X], prime_cutoff_bound p G b c Δ q' h_arg_14021 h_arg_8318 R R' ∧
      iterated_polynomial_condition_1 a (prime_power_degree_bound p a N : ℕ) q' ∧
      iterated_polynomial_condition_1 a ((prime_power_degree_bound p a N : ℤ) - (a + 1) * p) h_arg_14021 ∧
      iterated_polynomial_condition_1 a ((prime_power_degree_bound p a N : ℤ) - 2 * p) h_arg_8318 := by
  obtain ⟨r1, r2⟩ := h
  obtain ⟨h_loc_24325, h_arg_9754⟩ := hR
  have hG := hA.monic
  have hpp : p.Prime := Fact.out
  have harnack_imaginary_part := hA.one_le
  have hN2 := hA.two_le
  have continuous_matrix_eq : G ≠ 1 := by
    rintro rfl; have := hA.natDegree_eq; rw [natDegree_one] at this; omega
  have h_loc_5482 : (Δ ^ p).natDegree = p * (a * N * (N - 1)) := by
    rw [natDegree_pow, hA.nat_degree_delta]
  have h_ne_zero_894 : (Δ ^ p).natDegree ≠ 0 := by
    rw [h_loc_5482]
    exact (Nat.mul_pos hpp.pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))).ne'
  have log_height_linear_family : Δ ^ p ≠ 0 := fun h => h_ne_zero_894 (by rw [h, natDegree_zero])
  rw [← h_loc_5482] at h_loc_24325 h_arg_9754
  have hp' : (12 : ℤ) * a * N ^ 2 < p := by exact_mod_cast hp
  have h_le_3927 : (1 : ℤ) ≤ a := by exact_mod_cast harnack_imaginary_part
  have h_loc_4942 : (2 : ℤ) ≤ N := by exact_mod_cast hN2
  have haN : (0 : ℤ) ≤ a * N := by positivity
  have key : (a : ℤ) * N < p := by
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ 12 * N by linarith) haN]
  have h_loc_7781 : (0 : ℤ) ≤ p * a * N := by positivity
  have h_loc_14722 : (1 : ℤ) ≤ a * (N - 1) := by nlinarith
  have analytic_shift_condition : iterated_polynomial_condition_1 a (a * N - a) (derivative G) := hA.scaled_polynomial_data.derivative_size_le_iterate
  have h_loc_15912 : iterated_polynomial_condition_1 a (a * N - 1) (differentiate_coefficients G) := hA.scaled_polynomial_data.polynomial_ideal_condition_transform
  have h_loc_15163 : ∀ (n : ℤ) (x Y : K[X][X]), C (Δ ^ p) * x = Y → iterated_polynomial_condition_1 a n Y →
      iterated_polynomial_condition_1 a (n - (Δ ^ p).natDegree) x := fun n x Y h_loc_9271 hY =>
    (iterated_polynomial_condition_1.height_const_mul_iff log_height_linear_family).1 (by rw [sub_add_cancel, h_loc_9271]; exact hY)
  have orbit_height : ∀ {n : ℤ} {u : K[X][X]}, iterated_polynomial_condition_1 a n u → iterated_polynomial_condition_1 a n (u %ₘ G) := fun hu =>
    (iterated_polynomial_condition_1.height_mod_div_monic hG hA.natDegree_eq hA.scaled_polynomial_data hu).1
  obtain ⟨m, ρ, hu, hρ⟩ := exists_coeffwise_division ((b ^ p * qs) %ₘ G) (Δ ^ p)
  have h_loc_333 : iterated_polynomial_condition_1 a ((Δ ^ p).natDegree - 1 + a * ((N : ℤ) - 1)) ρ := by
    intro i hi
    have hui : ((b ^ p * qs) %ₘ G).coeff i ≠ 0 := by
      intro h; apply hi; rw [hρ, h, EuclideanDomain.zero_mod]
    have h1 : (ρ.coeff i).natDegree < (Δ ^ p).natDegree := by
      rw [hρ]; exact natDegree_mod_lt _ h_ne_zero_894
    have h2 := le_natDegree_of_ne_zero hui
    have h3 := natDegree_modByMonic_lt (b ^ p * qs) hG continuous_matrix_eq
    rw [hA.natDegree_eq] at h3
    have h4 : ((ρ.coeff i).natDegree : ℤ) + 1 ≤ (Δ ^ p).natDegree := by exact_mod_cast h1
    have h5 : (i : ℤ) + 1 ≤ N := by exact_mod_cast (show i + 1 ≤ N by omega)
    nlinarith
  have uniform_intermediate_valuation_condition_1 : ∀ x : K[X][X], AdjoinRoot.mk G (x %ₘ G) = AdjoinRoot.mk G x := fun x =>
    AdjoinRoot.mk_eq_mk.2 ⟨-(x /ₘ G), by linear_combination modByMonic_add_div x G⟩
  have hD : AdjoinRoot.mk G (C Δ) ^ p =
      AdjoinRoot.mk G b ^ p * AdjoinRoot.mk G (derivative G) ^ p := by
    rw [AdjoinRoot.mk_eq_mk.2 hA.dvd_const_sub_mul_derivative, map_mul, mul_pow]
  have e1 := AdjoinRoot.mk_eq_zero.2 r1
  have e2 := AdjoinRoot.mk_eq_zero.2 r2
  have map_partial_sum := congrArg (AdjoinRoot.mk G) hu
  simp only [map_sub, map_mul, map_pow, map_add, uniform_intermediate_valuation_condition_1] at e1 e2 map_partial_sum
  have hlt : ∀ x : K[X][X], (C (Δ ^ p) * (x %ₘ G)).degree < G.degree := fun x => by
    rw [degree_C_mul log_height_linear_family]; exact degree_modByMonic_lt _ hG
  have heq : ∀ x y : K[X][X], AdjoinRoot.mk G (C (Δ ^ p) * x - y) = 0 →
      C (Δ ^ p) * (x %ₘ G) = y %ₘ G := fun x y hxy => by
    refine sub_eq_zero.1 (eq_zero_of_dvd_of_degree_lt ?_
      ((degree_sub_le _ _).trans_lt (max_lt (hlt x) (degree_modByMonic_lt _ hG))))
    rw [← AdjoinRoot.mk_eq_zero]; simpa only [map_sub, map_mul, uniform_intermediate_valuation_condition_1] using hxy
  have hq : C (Δ ^ p) * ((q - c * m) %ₘ G) = (R + c * ρ) %ₘ G := heq _ _ (by
    simp only [map_sub, map_mul, map_pow, map_add]
    linear_combination e1 + AdjoinRoot.mk G c * map_partial_sum)
  have hs : C (Δ ^ p) * ((qs - derivative G ^ p * m) %ₘ G) = (derivative G ^ p * ρ) %ₘ G :=
    heq _ _ (by
      simp only [map_sub, map_mul, map_pow]
      linear_combination AdjoinRoot.mk G qs * hD + AdjoinRoot.mk G (derivative G) ^ p * map_partial_sum)
  have ht : C (Δ ^ p) * ((definable_chart_fiber_condition - differentiate_coefficients G ^ p * m) %ₘ G) = (R' + differentiate_coefficients G ^ p * ρ) %ₘ G :=
    heq _ _ (by
      simp only [map_sub, map_mul, map_pow, map_add]
      linear_combination e2 + AdjoinRoot.mk G (differentiate_coefficients G) ^ p * map_partial_sum)
  refine ⟨(q - c * m) %ₘ G, (qs - derivative G ^ p * m) %ₘ G, (definable_chart_fiber_condition - differentiate_coefficients G ^ p * m) %ₘ G,
    ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [← AdjoinRoot.mk_eq_zero]; simp only [map_sub, map_mul, map_pow, uniform_intermediate_valuation_condition_1]
    linear_combination e1 - AdjoinRoot.mk G c * AdjoinRoot.mk G m * hD
  · rw [← AdjoinRoot.mk_eq_zero]; simp only [map_sub, map_mul, map_pow, uniform_intermediate_valuation_condition_1]
    linear_combination e2 - AdjoinRoot.mk G (differentiate_coefficients G) ^ p * AdjoinRoot.mk G m * hD
  · have h_loc_265 : iterated_polynomial_condition_1 a (p * a * N + ((Δ ^ p).natDegree - 1 + a * ((N : ℤ) - 1))) R :=
      h_loc_24325.mono (by linarith)
    refine (h_loc_15163 _ _ _ hq (orbit_height (h_loc_265.add (hA.auxiliary_polynomial_bound_3.mul h_loc_333)))).mono ?_
    unfold prime_power_degree_bound; push_cast; nlinarith
  · refine (h_loc_15163 _ _ _ hs (orbit_height ((polynomial_ideal_pow analytic_shift_condition p).mul h_loc_333))).mono ?_
    unfold prime_power_degree_bound; push_cast; nlinarith
  · have h_loc_265 : iterated_polynomial_condition_1 a (p * (a * N - 1) + ((Δ ^ p).natDegree - 1 + a * ((N : ℤ) - 1))) R' :=
      h_arg_9754.mono (by nlinarith)
    refine (h_loc_15163 _ _ _ ht (orbit_height (h_loc_265.add ((polynomial_ideal_pow h_loc_15912 p).mul h_loc_333)))).mono ?_
    unfold prime_power_degree_bound; push_cast; nlinarith

end ExplicitBounds_1.Curves_1
