import P.ValuationBoundOfFourTermRelation_M65069

noncomputable section
namespace w_arith.IntegralPoints_1
open w_arith.D hiding MonicPlanePolynomialData WeightedIrreducibilityBounds shifted_commutator_sandwich_eq_zero canonical_transform commutator_polynomial_prime_condition prime_polynomial_reduction_1 root_translation_condition section_polynomial_ideal_condition polynomial_ideal_condition polynomial_ideal_condition_3
open Polynomial

private theorem exists_coeffwise_division {K : Type} [Field K] (u : K[X][X]) (h : K[X]) :
    ∃ m ρ : K[X][X], u = C h * m + ρ ∧ ∀ i, ρ.coeff i = u.coeff i % h := by
  refine ⟨∑ i ∈ u.support, monomial i (u.coeff i / h), ∑ i ∈ u.support, monomial i (u.coeff i % h), ?_,
    fun j => ?_⟩
  · ext1 j
    rw [coeff_add, coeff_C_mul, finset_sum_coeff, finset_sum_coeff]
    simp only [coeff_monomial, Finset.sum_ite_eq, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with hj
    · exact (EuclideanDomain.div_add_mod _ _).symm
    · rw [notMem_support_iff.1 hj]; simp
  · rw [finset_sum_coeff]
    simp only [coeff_monomial, Finset.sum_ite_eq, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with hj
    · rfl
    · rw [notMem_support_iff.1 hj, EuclideanDomain.zero_mod]

private theorem eq_of_dvd_sub_of_degree_lt {K : Type} [Field K] {G x y : K[X][X]} (h : G ∣ x - y)
    (hx : x.degree < G.degree) (hy : y.degree < G.degree) : x = y :=
  sub_eq_zero.1 (eq_zero_of_dvd_of_degree_lt h ((degree_sub_le x y).trans_lt (max_lt hx hy)))

theorem prime_field_condition_of_number_field (h0 : number_field_polynomial_hypothesis_1) : prime_polynomial_degree_condition_2 := by
  unfold prime_polynomial_degree_condition_2
  intro K _ _ p _ _ a N G b c Δ hA hp q qs definable_chart_fiber_condition R R' hrep eval2_smul_of_is_homogeneous
  unfold number_field_polynomial_hypothesis_1 at h0
  obtain ⟨hmul, log_height_add_le_of_finrank_le, hmono, hdt, has_deriv_at_radial_eval, orbit_height, h_loc_4614, h_monic_17⟩ := h0 K a
  obtain ⟨r1, r2⟩ := hrep
  obtain ⟨h_loc_24325, h_arg_9754⟩ := eval2_smul_of_is_homogeneous
  have hG := hA.monic
  have hpp : p.Prime := Fact.out
  have continuous_matrix_eq : G ≠ 1 := by
    intro h; have h1 := hA.deg; rw [h, natDegree_one] at h1; have := hA.N2; omega
  have h_loc_5482 : (Δ ^ p).natDegree = p * Δ.natDegree := natDegree_pow _ _
  have h_ne_zero_894 : (Δ ^ p).natDegree ≠ 0 := by
    have := hA.degree_lt_discriminant_degree
    have : 0 < p * Δ.natDegree := Nat.mul_pos hpp.pos (by omega)
    omega
  have log_height_linear_family : Δ ^ p ≠ 0 := fun h => h_ne_zero_894 (by rw [h, natDegree_zero])
  rw [← h_loc_5482] at h_loc_24325 h_arg_9754
  have hp' : (30 : ℤ) * a * N ^ 2 < p := by exact_mod_cast hp
  have harnack_imaginary_part : (1 : ℤ) ≤ a := by exact_mod_cast hA.a1
  have hN2 : (2 : ℤ) ≤ N := by exact_mod_cast hA.N2
  have haN : (0 : ℤ) ≤ a * N := by positivity
  have key : (a : ℤ) * N < p := by
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ 30 * N by linarith) haN]
  have h_loc_7781 : (0 : ℤ) ≤ p * a * N := by positivity
  have h_loc_14722 : (1 : ℤ) ≤ a * (N - 1) := by nlinarith
  have h_loc_968 : (0 : ℤ) ≤ exists_integral_adjoint_separator p N := Nat.cast_nonneg _
  have singleton_height_bound_iff : DifferentialHeightData a 0 (1 : K[X][X]) := by simpa using h_monic_17 0 0
  have h_loc_4431 : ∀ (k : ℕ) (n : ℤ) (x : K[X][X]), DifferentialHeightData a n x → DifferentialHeightData a (k * n) (x ^ k) := by
    intro k n x hx
    induction k with
    | zero => simpa using singleton_height_bound_iff
    | succ k ih =>
      rw [pow_succ, show ((k + 1 : ℕ) : ℤ) * n = k * n + n by push_cast; ring]
      exact hmul _ _ _ _ ih hx
  have analytic_shift_condition : DifferentialHeightData a (a * N - a) (derivative G) := has_deriv_at_radial_eval _ _ hA.witt_polynomial_component
  have h_loc_15912 : DifferentialHeightData a (a * N - 1) (det_eq_vandermonde_sum G) := hdt _ _ hA.witt_polynomial_component
  have h_loc_15163 : ∀ (n : ℤ) (x Y : K[X][X]), C (Δ ^ p) * x = Y → DifferentialHeightData a n Y →
      DifferentialHeightData a (n - (Δ ^ p).natDegree) x := fun n x Y h_loc_9271 hY =>
    (h_loc_4614 (n - (Δ ^ p).natDegree) (Δ ^ p) x log_height_linear_family).1 (by rw [sub_add_cancel, h_loc_9271]; exact hY)
  obtain ⟨m, ρ, hu, hρ⟩ := exists_coeffwise_division ((b ^ p * qs) %ₘ G) (Δ ^ p)
  have h_loc_333 : DifferentialHeightData a ((Δ ^ p).natDegree - 1 + a * ((N : ℤ) - 1)) ρ := by
    intro i hi
    have hui : ((b ^ p * qs) %ₘ G).coeff i ≠ 0 := by
      intro h; apply hi; rw [hρ, h, EuclideanDomain.zero_mod]
    have h1 : (ρ.coeff i).natDegree < (Δ ^ p).natDegree := by
      rw [hρ]; exact natDegree_mod_lt _ h_ne_zero_894
    have h2 := le_natDegree_of_ne_zero hui
    have h3 := natDegree_modByMonic_lt (b ^ p * qs) hG continuous_matrix_eq
    rw [hA.deg] at h3
    have h4 : ((ρ.coeff i).natDegree : ℤ) + 1 ≤ (Δ ^ p).natDegree := by exact_mod_cast h1
    have h5 : (i : ℤ) + 1 ≤ N := by exact_mod_cast (show i + 1 ≤ N by omega)
    nlinarith
  have uniform_intermediate_valuation_condition_1 : ∀ x : K[X][X], AdjoinRoot.mk G (x %ₘ G) = AdjoinRoot.mk G x := fun x =>
    AdjoinRoot.mk_eq_mk.2 ⟨-(x /ₘ G), by linear_combination modByMonic_add_div x G⟩
  have hD : AdjoinRoot.mk G (C Δ) ^ p = AdjoinRoot.mk G b ^ p * AdjoinRoot.mk G (derivative G) ^ p := by
    rw [AdjoinRoot.mk_eq_mk.2 hA.hb, map_mul, mul_pow]
  have e1 := AdjoinRoot.mk_eq_zero.2 r1
  have e2 := AdjoinRoot.mk_eq_zero.2 r2
  have map_partial_sum := congrArg (AdjoinRoot.mk G) hu
  simp only [map_sub, map_mul, map_pow, map_add, uniform_intermediate_valuation_condition_1] at e1 e2 map_partial_sum
  have hlt : ∀ x : K[X][X], (C (Δ ^ p) * (x %ₘ G)).degree < G.degree := fun x => by
    rw [degree_C_mul log_height_linear_family]; exact degree_modByMonic_lt _ hG
  have hq : C (Δ ^ p) * ((q - c * m) %ₘ G) = (R + c * ρ) %ₘ G := by
    refine eq_of_dvd_sub_of_degree_lt ?_ (hlt _) (degree_modByMonic_lt _ hG)
    rw [← AdjoinRoot.mk_eq_zero]; simp only [map_sub, map_mul, map_pow, map_add, uniform_intermediate_valuation_condition_1]
    linear_combination e1 + AdjoinRoot.mk G c * map_partial_sum
  have hs : C (Δ ^ p) * ((qs - derivative G ^ p * m) %ₘ G) = (derivative G ^ p * ρ) %ₘ G := by
    refine eq_of_dvd_sub_of_degree_lt ?_ (hlt _) (degree_modByMonic_lt _ hG)
    rw [← AdjoinRoot.mk_eq_zero]; simp only [map_sub, map_mul, map_pow, map_add, uniform_intermediate_valuation_condition_1]
    linear_combination AdjoinRoot.mk G qs * hD + AdjoinRoot.mk G (derivative G) ^ p * map_partial_sum
  have ht : C (Δ ^ p) * ((definable_chart_fiber_condition - det_eq_vandermonde_sum G ^ p * m) %ₘ G) = (R' + det_eq_vandermonde_sum G ^ p * ρ) %ₘ G := by
    refine eq_of_dvd_sub_of_degree_lt ?_ (hlt _) (degree_modByMonic_lt _ hG)
    rw [← AdjoinRoot.mk_eq_zero]; simp only [map_sub, map_mul, map_pow, map_add, uniform_intermediate_valuation_condition_1]
    linear_combination e2 + AdjoinRoot.mk G (det_eq_vandermonde_sum G) ^ p * map_partial_sum
  have h_loc_17015 : ∀ x : K[X][X], G ∣ x %ₘ G - x := fun x => AdjoinRoot.mk_eq_mk.1 (uniform_intermediate_valuation_condition_1 x)
  refine ⟨(q - c * m) %ₘ G, (qs - derivative G ^ p * m) %ₘ G, (definable_chart_fiber_condition - det_eq_vandermonde_sum G ^ p * m) %ₘ G, ρ, And.intro ?_ ?_, ?_, ?_, ?_,
    hmono _ _ _ (by rw [h_loc_5482]; linarith) h_loc_333, by rw [hq]; exact h_loc_17015 _, by rw [hs]; exact h_loc_17015 _, by rw [ht]; exact h_loc_17015 _⟩
  · rw [← AdjoinRoot.mk_eq_zero]; simp only [map_sub, map_mul, map_pow, uniform_intermediate_valuation_condition_1]
    linear_combination e1 - AdjoinRoot.mk G c * AdjoinRoot.mk G m * hD
  · rw [← AdjoinRoot.mk_eq_zero]; simp only [map_sub, map_mul, map_pow, uniform_intermediate_valuation_condition_1]
    linear_combination e2 - AdjoinRoot.mk G (det_eq_vandermonde_sum G) ^ p * AdjoinRoot.mk G m * hD
  · have h_loc_265 : DifferentialHeightData a (p * a * N + ((Δ ^ p).natDegree - 1 + a * ((N : ℤ) - 1))) R :=
      hmono _ _ _ (by linarith) h_loc_24325
    have W := h_loc_15163 _ _ _ hq (orbit_height N _ G _ hG hA.deg hA.witt_polynomial_component (log_height_add_le_of_finrank_le _ _ _ h_loc_265 (hmul _ _ _ _ hA.exists_bounded_analytic_order h_loc_333)).1).1
    refine hmono _ _ _ ?_ W
    unfold D.canonical_transform; push_cast; nlinarith
  · have W := h_loc_15163 _ _ _ hs (orbit_height N _ G _ hG hA.deg hA.witt_polynomial_component (hmul _ _ _ _ (h_loc_4431 p _ _ analytic_shift_condition) h_loc_333)).1
    refine hmono _ _ _ ?_ W
    unfold D.canonical_transform; push_cast; nlinarith
  · have h_loc_265 : DifferentialHeightData a (p * (a * N - 1) + ((Δ ^ p).natDegree - 1 + a * ((N : ℤ) - 1))) R' :=
      hmono _ _ _ (by nlinarith) h_arg_9754
    have W := h_loc_15163 _ _ _ ht
      (orbit_height N _ G _ hG hA.deg hA.witt_polynomial_component (log_height_add_le_of_finrank_le _ _ _ h_loc_265 (hmul _ _ _ _ (h_loc_4431 p _ _ h_loc_15912) h_loc_333)).1).1
    refine hmono _ _ _ ?_ W
    unfold D.canonical_transform; push_cast; nlinarith

end w_arith.IntegralPoints_1
