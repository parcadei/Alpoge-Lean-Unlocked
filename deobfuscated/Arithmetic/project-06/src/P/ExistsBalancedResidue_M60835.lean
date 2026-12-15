import P.ValuationBoundOfFourTermRelation_M65069
import P.PolynomialLiftDecomposition_M80482

noncomputable section
namespace w_arith.IntegralPoints_1
open Polynomial Module
open w_arith.D hiding MonicPlanePolynomialData WeightedIrreducibilityBounds shifted_commutator_sandwich_eq_zero canonical_transform commutator_polynomial_prime_condition prime_polynomial_reduction_1 root_translation_condition section_polynomial_ideal_condition polynomial_ideal_condition polynomial_ideal_condition_3 exists_balanced_residue

theorem exists_balanced_residue (hS1 : root_translation_condition) : section_polynomial_ideal_condition := by
  intro K _ _ p _ _ a N G b c Δ hA hp
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have ha := hA.a1
  have hN := hA.N2
  have lie_103 : N ≠ 0 := by omega
  have hδ : 0 < Δ.natDegree := by have := hA.degree_lt_discriminant_degree; omega
  have h_ne_zero_829 : Δ ≠ 0 := by
    intro h
    have h' := hA.degree_lt_discriminant_degree
    rw [h, natDegree_zero] at h'
    omega
  obtain ⟨E, h_loc_3361, h_le_6634, w, h_loc_23993⟩ := exists_monic_scalar_mul_pow h_ne_zero_829 p
  have hM : E.natDegree = p * Δ.natDegree := h_le_6634
  have number_field_polynomial_4 : E ≠ 1 := by
    rintro rfl
    rw [natDegree_one] at hM
    exact (Nat.mul_pos hp0 hδ).ne hM
  have : IsDomain (AdjoinRoot G) :=
    AdjoinRoot.isDomain_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp hA.minimal_relation_of_independent_eval)
  have h_loc_3592 : AdjoinRoot.mk G (C Δ) = AdjoinRoot.mk G b * AdjoinRoot.mk G (derivative G) := by
    rw [← map_mul]
    exact AdjoinRoot.mk_eq_mk.mpr hA.hb
  have analytic_polynomial_condition_of_special_linear : AdjoinRoot.mk G b ≠ 0 := by
    intro h0
    have h1 : G ∣ C Δ := by rw [← AdjoinRoot.mk_eq_zero, h_loc_3592, h0, zero_mul]
    have h2 := natDegree_le_of_dvd h1 (C_ne_zero.2 h_ne_zero_829)
    rw [natDegree_C, hA.deg] at h2
    omega
  set I := Ideal.span {AdjoinRoot.mk G (derivative G ^ p)} with hI
  have hCE : ∀ z, AdjoinRoot.mk G (C E * z) ∈ I := by
    intro z
    have h : AdjoinRoot.mk G (C E * z) = AdjoinRoot.mk G (derivative G ^ p) *
        (AdjoinRoot.mk G b ^ p * AdjoinRoot.mk G (C (C w)) * AdjoinRoot.mk G z) := by
      simp only [h_loc_23993, map_mul, map_pow, h_loc_3592]
      ring
    rw [h]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have : Module.Finite K (degreeLT K E.natDegree) := Module.Finite.equiv (degreeLTEquiv K E.natDegree).symm
  have hmem : ∀ i x, polynomial_coefficient_map G E i x ∈ degreeLT K E.natDegree := fun i x => by
    rw [mem_degreeLT, polynomial_coefficient_map_apply, ← degree_eq_natDegree h_loc_3361.ne_zero]
    exact degree_modByMonic_lt _ h_loc_3361
  have hlt : ∀ i x, (polynomial_coefficient_map G E i x).natDegree < E.natDegree := fun i x => by
    rw [polynomial_coefficient_map_apply]
    exact natDegree_modByMonic_lt _ h_loc_3361 number_field_polynomial_4
  have hsurj : LinearMap.range ((quotient_evaluation_linear_map G I).comp (bivariate_of_coefficients_1 N E.natDegree)) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, rfl⟩ := AdjoinRoot.mk_surjective y
    refine ⟨fun i => ⟨polynomial_coefficient_map G E i x, hmem i x⟩, ?_⟩
    have h1 : bivariate_of_coefficients_1 N E.natDegree (fun i => ⟨polynomial_coefficient_map G E i x, hmem i x⟩) = polynomial_lift_step G E N x := by
      rw [assemble_polynomial_eq_sum_monomials, polynomial_lift_step]
      exact Fin.sum_univ_eq_sum_range (fun i => monomial i (polynomial_coefficient_map G E i x)) N
    rw [LinearMap.comp_apply, h1, adjoin_root_quotient_apply, Ideal.Quotient.eq, ← map_sub]
    have hx := polynomial_lift_decomposition hA.monic hA.deg lie_103 E x
    have h2 : polynomial_lift_step G E N x - x = -(C E * iterated_polynomial_reduction G E N x) - G * (x /ₘ G) := by linear_combination -hx
    rw [h2, map_sub, map_neg, map_mul (AdjoinRoot.mk G) G, AdjoinRoot.mk_self, zero_mul, sub_zero]
    exact neg_mem (hCE _)
  have hrank : p * (N + 1) ≤ finrank K (LinearMap.range
      ((LinearMap.mulLeft K (Ideal.Quotient.mk I (AdjoinRoot.mk G (det_eq_vandermonde_sum G ^ p)))).comp
        ((quotient_evaluation_linear_map G I).comp (bivariate_of_coefficients_1 N E.natDegree)))) := by
    rw [LinearMap.range_comp_of_range_eq_top _ hsurj]
    exact hS1 K p a N G b c Δ hA hp
  obtain ⟨k, hk⟩ : ∃ k, k = shifted_commutator_sandwich_eq_zero p N + 2 * a * N := ⟨_, rfl⟩
  have hcard : Fintype.card ((Σ i : Fin N, Fin (k + a * i)) ⊕ (Σ i : Fin N, Fin (k + exists_integral_adjoint_separator p N + a * i))) <
      p * (N + 1) := by
    rw [card_paired_triangular_indices]
    have val_151 : shifted_commutator_sandwich_eq_zero p N * (8 * N) + 1 ≤ p + 8 * N := by
      have h := Nat.div_mul_le_self (p + 8 * N - 1) (8 * N)
      change (p + 8 * N - 1) / (8 * N) * (8 * N) + 1 ≤ p + 8 * N
      generalize (p + 8 * N - 1) / (8 * N) * (8 * N) = Z at h ⊢
      omega
    have hT : a * (N * (N - 1)) ≤ a * (N * N) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have h_le_7697 : 2 * N ≤ a * (N * N) := by nlinarith
    have hp' : 30 * (a * (N * N)) < p := by nlinarith [hp]
    have hω := valuation_bound_of_four_term_relation p N lie_103
    subst hk
    nlinarith
  obtain ⟨v, wed_100, hφ⟩ := exists_common_kernel_vector_of_rank_gt
    (Sum.elim
      (fun j : Σ i : Fin N, Fin (k + a * i) => (lcoeff K (E.natDegree - 1 - j.2)).comp
        ((polynomial_coefficient_map G E j.1).comp ((LinearMap.mulLeft K (-(b ^ p * c))).comp (bivariate_of_coefficients_1 N E.natDegree))))
      (fun j : Σ i : Fin N, Fin (k + exists_integral_adjoint_separator p N + a * i) => (lcoeff K (E.natDegree - 1 - j.2)).comp
        ((polynomial_coefficient_map G E j.1).comp
          ((LinearMap.mulLeft K (-(b ^ p * det_eq_vandermonde_sum G ^ p))).comp (bivariate_of_coefficients_1 N E.natDegree)))))
    ((LinearMap.mulLeft K (Ideal.Quotient.mk I (AdjoinRoot.mk G (det_eq_vandermonde_sum G ^ p)))).comp
        ((quotient_evaluation_linear_map G I).comp (bivariate_of_coefficients_1 N E.natDegree)))
    (hcard.trans_le hrank)
  obtain ⟨qs, hqs⟩ : ∃ qs, qs = bivariate_of_coefficients_1 N E.natDegree v := ⟨_, rfl⟩
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, adjoin_root_quotient_apply, ← hqs] at hφ
  have h_loc_5266 : ∀ i (hi : i < N), ∀ m < k + a * i,
      (polynomial_coefficient_map G E i (-(b ^ p * c) * qs)).coeff (E.natDegree - 1 - m) = 0 := by
    intro i hi m hm
    have h := wed_100 (Sum.inl ⟨⟨i, hi⟩, ⟨m, hm⟩⟩)
    simp only [Sum.elim_inl, LinearMap.comp_apply, lcoeff_apply, LinearMap.mulLeft_apply, ← hqs] at h
    exact h
  have h_loc_5510 : ∀ i (hi : i < N), ∀ m < k + exists_integral_adjoint_separator p N + a * i,
      (polynomial_coefficient_map G E i (-(b ^ p * det_eq_vandermonde_sum G ^ p) * qs)).coeff (E.natDegree - 1 - m) = 0 := by
    intro i hi m hm
    have h := wed_100 (Sum.inr ⟨⟨i, hi⟩, ⟨m, hm⟩⟩)
    simp only [Sum.elim_inr, LinearMap.comp_apply, lcoeff_apply, LinearMap.mulLeft_apply, ← hqs] at h
    exact h
  have hx1 := polynomial_lift_decomposition hA.monic hA.deg lie_103 E (-(b ^ p * c) * qs)
  have hx2 := polynomial_lift_decomposition hA.monic hA.deg lie_103 E (-(b ^ p * det_eq_vandermonde_sum G ^ p) * qs)
  have h_loc_22857 : C E = C (Δ ^ p) * C (C w) := by rw [h_loc_23993, map_mul]
  rw [h_loc_22857] at hx1 hx2
  obtain ⟨definable_chart_fiber_condition, hqt⟩ : ∃ definable_chart_fiber_condition, definable_chart_fiber_condition = -(C (C w) * iterated_polynomial_reduction G E N (-(b ^ p * det_eq_vandermonde_sum G ^ p) * qs)) := ⟨_, rfl⟩
  obtain ⟨R', hR'⟩ : ∃ R', R' = polynomial_lift_step G E N (-(b ^ p * det_eq_vandermonde_sum G ^ p) * qs) := ⟨_, rfl⟩
  have h_loc_15120 : G ∣ C (Δ ^ p) * definable_chart_fiber_condition - b ^ p * det_eq_vandermonde_sum G ^ p * qs - R' :=
    ⟨(-(b ^ p * det_eq_vandermonde_sum G ^ p) * qs) /ₘ G, by rw [hqt, hR']; linear_combination hx2⟩
  refine ⟨-(C (C w) * iterated_polynomial_reduction G E N (-(b ^ p * c) * qs)), qs, definable_chart_fiber_condition, polynomial_lift_step G E N (-(b ^ p * c) * qs), R',
    ⟨⟨(-(b ^ p * c) * qs) /ₘ G, by linear_combination hx1⟩, h_loc_15120⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i hi
    rw [polynomial_lift_step_coeff] at hi ⊢
    split_ifs at hi ⊢ with nonnegative_scale_3
    · have h := nat_degree_le_of_top_coeff_zero (hlt _ _) (h_loc_5266 i nonnegative_scale_3) hi
      rw [hM, hk] at h
      have h' : (((polynomial_coefficient_map G E i (-(b ^ p * c) * qs)).natDegree + (shifted_commutator_sandwich_eq_zero p N + 2 * a * N + a * i) : ℕ) : ℤ) ≤
          ((p * Δ.natDegree : ℕ) : ℤ) := by exact_mod_cast h
      push_cast at h' ⊢
      linarith
    · exact absurd rfl hi
  · intro i hi
    rw [hR', polynomial_lift_step_coeff] at hi
    rw [hR', polynomial_lift_step_coeff]
    split_ifs at hi ⊢ with nonnegative_scale_3
    · have h := nat_degree_le_of_top_coeff_zero (hlt _ _) (h_loc_5510 i nonnegative_scale_3) hi
      rw [hM, hk] at h
      have h' : (((polynomial_coefficient_map G E i (-(b ^ p * det_eq_vandermonde_sum G ^ p) * qs)).natDegree + (shifted_commutator_sandwich_eq_zero p N + 2 * a * N + exists_integral_adjoint_separator p N + a * i) :
          ℕ) : ℤ) ≤ ((p * Δ.natDegree : ℕ) : ℤ) := by exact_mod_cast h
      push_cast at h' ⊢
      linarith
    · exact absurd rfl hi
  · intro hdvd
    apply hφ
    have h3 : G ∣ C (Δ ^ p) * definable_chart_fiber_condition - b ^ p * det_eq_vandermonde_sum G ^ p * qs := by
      have h := dvd_add h_loc_15120 hdvd
      rwa [sub_add_cancel] at h
    have h4 := AdjoinRoot.mk_eq_mk.mpr h3
    have h5 : AdjoinRoot.mk G (det_eq_vandermonde_sum G ^ p * qs) = AdjoinRoot.mk G (derivative G ^ p) * AdjoinRoot.mk G definable_chart_fiber_condition := by
      apply mul_left_cancel₀ (pow_ne_zero p analytic_polynomial_condition_of_special_linear)
      simp only [map_mul, map_pow, h_loc_3592] at h4 ⊢
      linear_combination -h4
    rw [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, h5]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

end w_arith.IntegralPoints_1
