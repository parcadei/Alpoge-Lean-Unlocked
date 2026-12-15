import P.ValuationBoundOfFourTermRelation_M65069

noncomputable section
namespace w_arith.IntegralPoints_1
open w_arith.D hiding MonicPlanePolynomialData WeightedIrreducibilityBounds shifted_commutator_sandwich_eq_zero canonical_transform commutator_polynomial_prime_condition prime_polynomial_reduction_1 root_translation_condition section_polynomial_ideal_condition polynomial_ideal_condition polynomial_ideal_condition_3
open Polynomial

section
variable {K : Type} [Field K]

private theorem differential_height_data_congr {a : ℕ} {n m : ℤ} {u : K[X][X]} (h : n = m) (hu : DifferentialHeightData a n u) : DifferentialHeightData a m u := h ▸ hu

private theorem remainder_difference_divisible {G : K[X][X]} (u : K[X][X]) : G ∣ u %ₘ G - u := by
  have e := modByMonic_add_div u G
  exact ⟨-(u /ₘ G), by linear_combination e⟩

private theorem eval_mod_monic_eq {G : K[X][X]} {t0 s0 : K} (h0 : aeval_section_eq_inv_smul G t0 s0 = 0) (u : K[X][X]) :
    aeval_section_eq_inv_smul (u %ₘ G) t0 s0 = aeval_section_eq_inv_smul u t0 s0 := by
  conv_rhs => rw [← modByMonic_add_div u G]
  simp only [aeval_section_eq_inv_smul, eval_add, eval_mul] at h0 ⊢
  rw [h0, zero_mul, add_zero]

private theorem submodule_limit_model_remainders {p : ℕ} {G b c : K[X][X]} {Δ : K[X]} {q qs definable_chart_fiber_condition R R' : K[X][X]}
    (h : SubmoduleLimitModel p G b c Δ q qs definable_chart_fiber_condition R R') : SubmoduleLimitModel p G b c Δ q qs definable_chart_fiber_condition (R %ₘ G) (R' %ₘ G) := by
  unfold D.SubmoduleLimitModel at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · have e := dvd_sub h1 (remainder_difference_divisible R)
    rwa [sub_sub, add_sub_cancel] at e
  · have e := dvd_sub h2 (remainder_difference_divisible R')
    rwa [sub_sub, add_sub_cancel] at e

private theorem exists_coeffwise_division (h : K[X]) (u : K[X][X]) :
    ∃ m ρ : K[X][X], u = C h * m + ρ ∧ ∀ i, ρ.coeff i = u.coeff i % h := by
  classical
  have hc : ∀ f : K[X] → K[X], f 0 = 0 → ∀ i,
      (∑ j ∈ u.support, monomial j (f (u.coeff j))).coeff i = f (u.coeff i) := by
    intro f hf i
    rw [finset_sum_coeff]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hi
    · rfl
    · have hz : u.coeff i = 0 := by simpa using hi
      rw [hz, hf]
  have height_ratio_le : ∀ i, (∑ j ∈ u.support, monomial j (u.coeff j / h)).coeff i = u.coeff i / h :=
    hc (fun x => x / h) (by simp)
  have orbit_height : ∀ i, (∑ j ∈ u.support, monomial j (u.coeff j % h)).coeff i = u.coeff i % h :=
    hc (fun x => x % h) (by simp)
  refine ⟨∑ j ∈ u.support, monomial j (u.coeff j / h), _, ?_, orbit_height⟩
  ext1 i
  rw [coeff_add, coeff_C_mul, height_ratio_le, orbit_height]
  exact (EuclideanDomain.div_add_mod _ _).symm

private theorem differential_height_of_coeff_remainders {a N : ℕ} {h : K[X]} (hh : h ≠ 0) {u ρ : K[X][X]} (hu : u.natDegree < N)
    (hρ : ∀ i, ρ.coeff i = u.coeff i % h) : DifferentialHeightData a (((h.natDegree + a * (N - 1) : ℕ) : ℤ) - 1) ρ := by
  intro i hi
  have hui : u.coeff i ≠ 0 := by
    intro h0
    apply hi
    rw [hρ, h0, EuclideanDomain.zero_mod]
  have nonnegative_scale_3 : i ≤ N - 1 := by
    have := le_natDegree_of_ne_zero hui
    omega
  have exists_weighted_homogeneous_monic_relation : (ρ.coeff i).natDegree < h.natDegree := by
    apply natDegree_lt_natDegree hi
    rw [hρ]
    exact degree_mod_lt _ hh
  have hai : a * i ≤ a * (N - 1) := Nat.mul_le_mul_left a nonnegative_scale_3
  have key : (((ρ.coeff i).natDegree + a * i + 1 : ℕ) : ℤ) ≤ ((h.natDegree + a * (N - 1) : ℕ) : ℤ) := by
    exact_mod_cast (by omega : (ρ.coeff i).natDegree + a * i + 1 ≤ h.natDegree + a * (N - 1))
  push_cast at key ⊢
  linarith

private theorem exists_mul_eq_norm {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {ι : Type*}
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R S) (x : S) :
    ∃ y : S, x * y = algebraMap R S (Algebra.norm R x) := by
  have hχ : aeval x (Algebra.leftMulMatrix b x).charpoly = 0 := by
    apply Algebra.leftMulMatrix_injective b
    rw [map_zero, ← Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly]
  refine ⟨-((-1) ^ Fintype.card ι * aeval x (Algebra.leftMulMatrix b x).charpoly.divX), ?_⟩
  have e := congrArg (aeval x) (X_mul_divX_add (Algebra.leftMulMatrix b x).charpoly)
  rw [hχ, map_add, map_mul, aeval_X, aeval_C] at e
  rw [Algebra.norm_eq_matrix_det b, Matrix.det_eq_sign_charpoly_coeff]
  simp only [map_mul, map_pow, map_neg, map_one]
  linear_combination (-(-1 : S) ^ Fintype.card ι) * e

private theorem exists_nonzero_constant_bezout {G H : K[X][X]} (hG : G.Monic) (hirr : Irreducible G) (hH : ¬ G ∣ H) :
    ∃ h : K[X], h ≠ 0 ∧ ∃ finite_place_sum : K[X][X], G ∣ C h - H * finite_place_sum := by
  haveI : IsDomain (AdjoinRoot G) := AdjoinRoot.isDomain_of_prime hirr.prime
  let pb := AdjoinRoot.powerBasis' hG
  haveI : Module.Free K[X] (AdjoinRoot G) := Module.Free.of_basis pb.basis
  haveI : Module.Finite K[X] (AdjoinRoot G) := Module.Finite.of_basis pb.basis
  refine ⟨Algebra.norm K[X] (AdjoinRoot.mk G H), ?_, ?_⟩
  · rw [Ne, Algebra.norm_eq_zero_iff, AdjoinRoot.mk_eq_zero]
    exact hH
  · obtain ⟨y, hy⟩ := exists_mul_eq_norm pb.basis (AdjoinRoot.mk G H)
    obtain ⟨finite_place_sum, rfl⟩ := AdjoinRoot.mk_surjective y
    refine ⟨finite_place_sum, AdjoinRoot.mk_eq_mk.mp ?_⟩
    rw [map_mul, hy, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]

private theorem differential_height_adjoin_coordinate (h0 : number_field_polynomial_hypothesis_1) {a N : ℕ} {G u : K[X][X]} {n : ℤ} (hG : DifferentialHeightData a (a * N) G) (hu : DifferentialHeightData a n u) :
    DifferentialHeightData a (n + a * N - a - 1) (adjoin_right_coordinate_eq_one G u) := by
  obtain ⟨hmul, log_height_add_le_of_finrank_le, -, hdt, has_deriv_at_radial_eval, -⟩ := h0 K a
  have e1 := hmul _ _ _ _ (has_deriv_at_radial_eval _ _ hG) (hdt _ _ hu)
  have e2 := hmul _ _ _ _ (hdt _ _ hG) (has_deriv_at_radial_eval _ _ hu)
  exact (log_height_add_le_of_finrank_le _ _ _ (differential_height_data_congr (by ring) e1) (differential_height_data_congr (by ring) e2)).2

private theorem differential_height_mod_monic_1 (h0 : number_field_polynomial_hypothesis_1) {a N : ℕ} {G X Y : K[X][X]} {h : K[X]} {n : ℤ} (hG : G.Monic)
    (hN : G.natDegree = N) (hwG : DifferentialHeightData a (a * N) G) (hh : h ≠ 0) (hd : G ∣ C h * Y - X) (hX : DifferentialHeightData a n X) :
    DifferentialHeightData a (n - h.natDegree) (Y %ₘ G) := by
  obtain ⟨-, -, -, -, -, orbit_height, hC, -⟩ := h0 K a
  have e : C h * (Y %ₘ G) = X %ₘ G := by
    have e1 : C h * (Y %ₘ G) = (C h * Y) %ₘ G := by
      simpa only [smul_eq_C_mul] using (smul_modByMonic h Y).symm
    rw [e1]
    exact modByMonic_eq_of_dvd_sub hG hd
  have hw := (orbit_height N n G X hG hN hwG hX).1
  rw [← e] at hw
  exact (hC _ h _ hh).mp (differential_height_data_congr (by ring) hw)

end

theorem prime_field_condition_of_auxiliary_bounds (h0 : number_field_polynomial_hypothesis_1) (h2 : section_polynomial_ideal_condition) (h3 : commutator_polynomial_prime_condition) (h4 : prime_polynomial_reduction_1) : polynomial_ideal_condition := by
  intro K _ _ p _ _ a N G b c Δ hA hp t0 s0 t1 hne_106 hΔ
  obtain ⟨hmul, log_height_add_le_of_finrank_le, hmono, -, has_deriv_at_radial_eval, -, -, h_monic_17⟩ := h0 K a
  obtain ⟨q, qs, definable_chart_fiber_condition, R, R', hrep, ⟨h_loc_11357, h_mem_652⟩, hR'⟩ := h2 K p a N G b c Δ hA hp
  obtain ⟨has_matrix_derivative_at_ratio, coefficient_linear_map_3, hsum, bounded_field_representation_one⟩ := h3 K p a N G b c Δ hA
  have hH := h4 K p a N G b c Δ hA hp R R' hR'
  have harnack_imaginary_part : (1 : ℤ) ≤ a := by exact_mod_cast hA.a1
  have hN2 : (2 : ℤ) ≤ N := by exact_mod_cast hA.N2
  have haN : (1 : ℤ) ≤ (a : ℤ) * N - a := by nlinarith
  have hp0 : (1 : ℤ) ≤ p := by
    have := (Fact.out : p.Prime).one_lt
    omega
  have hp1 : ((p - 1 : ℕ) : ℤ) = p - 1 := by omega
  have h_loc_968 : (p : ℤ) ≤ exists_integral_adjoint_separator p N := by exact_mod_cast Nat.le_add_right p _
  have hk : ((shifted_commutator_sandwich_eq_zero p N + 2 * a * N : ℕ) : ℤ) = (shifted_commutator_sandwich_eq_zero p N : ℤ) + 2 * a * N := by push_cast; ring
  have hN1 : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by
    have := hA.N2
    omega
  have max_le_norm_shift_add : DifferentialHeightData a (a * N - a) (derivative G) := has_deriv_at_radial_eval _ _ hA.witt_polynomial_component
  have adjoint_annihilator_products_zero : DifferentialHeightData a ((p - 1 : ℕ) : ℤ) (sum_vanishes_iff_on_uniqueness_sets p : K[X][X]) := by
    have := h_monic_17 (p - 1) 0
    rwa [pow_zero, mul_one, mul_zero, add_zero] at this
  have h_loc_14271 := (log_height_add_le_of_finrank_le _ _ _ (differential_height_adjoin_coordinate h0 hA.witt_polynomial_component h_loc_11357)
    (hmono _ _ _ (by linarith) (hmul _ _ _ _ (hmul _ _ _ _ max_le_norm_shift_add adjoint_annihilator_products_zero) h_mem_652))).2
  have h_loc_7558 := differential_height_adjoin_coordinate h0 hA.witt_polynomial_component h_mem_652
  obtain ⟨h, hh, finite_place_sum, hHs⟩ := exists_nonzero_constant_bezout hA.monic hA.minimal_relation_of_independent_eval hH
  obtain ⟨A1, h_arg_7886⟩ : ∃ A1, A1 = (C (Δ ^ p) * finite_place_sum * R') %ₘ G := ⟨_, rfl⟩
  obtain ⟨A2, h_arg_4407⟩ : ∃ A2, A2 = (-(C (Δ ^ p) * finite_place_sum * adjoin_right_coordinate_eq_one G R')) %ₘ G := ⟨_, rfl⟩
  obtain ⟨m1, h_loc_7310, hA1, h_le_5827⟩ := exists_coeffwise_division h A1
  obtain ⟨dot_product_singleton_words, rho_eq_of_mem_level_two, hA2, h_le_2977⟩ := exists_coeffwise_division h A2
  have continuous_matrix_eq : G ≠ 1 := by
    intro e
    have h1 := hA.deg
    rw [e, natDegree_one] at h1
    have := hA.N2
    omega
  have h_lt_385 : A1.natDegree < N := by
    rw [h_arg_7886, ← hA.deg]
    exact natDegree_modByMonic_lt _ hA.monic continuous_matrix_eq
  have h_lt_57 : A2.natDegree < N := by
    rw [h_arg_4407, ← hA.deg]
    exact natDegree_modByMonic_lt _ hA.monic continuous_matrix_eq
  have h_loc_12247 := differential_height_of_coeff_remainders (a := a) hh h_lt_385 h_le_5827
  have h_loc_17305 := differential_height_of_coeff_remainders (a := a) hh h_lt_57 h_le_2977
  have hcast : ((h.natDegree + a * (N - 1) : ℕ) : ℤ) = h.natDegree + a * N - a := by
    rw [Nat.cast_add, Nat.cast_mul, hN1]
    ring
  have d1 : G ∣ A1 - C (Δ ^ p) * finite_place_sum * R' := by
    rw [h_arg_7886]
    exact remainder_difference_divisible _
  have d2 : G ∣ A2 + C (Δ ^ p) * finite_place_sum * adjoin_right_coordinate_eq_one G R' := by
    rw [h_arg_4407, ← sub_neg_eq_add]
    exact remainder_difference_divisible _
  have h_loc_9892 := has_matrix_derivative_at_ratio q qs definable_chart_fiber_condition R R' hrep
  have tendsto_inv_pow_at_top_zero := submodule_limit_model_remainders (hsum _ _ _ _ _ _ _ _ _ _ (hsum _ _ _ _ _ _ _ _ _ _ bounded_field_representation_one (coefficient_linear_map_3 (-m1) _ _ _ _ _ h_loc_9892))
    (coefficient_linear_map_3 (-dot_product_singleton_words) _ _ _ _ _ hrep))
  have dX : G ∣ C h * (C (Δ ^ p) + -m1 * (adjoin_right_coordinate_eq_one G R - derivative G * sum_vanishes_iff_on_uniqueness_sets p * R') + -dot_product_singleton_words * R) -
      (h_loc_7310 * (adjoin_right_coordinate_eq_one G R - derivative G * sum_vanishes_iff_on_uniqueness_sets p * R') + rho_eq_of_mem_level_two * R) := by
    have e : C h * (C (Δ ^ p) + -m1 * (adjoin_right_coordinate_eq_one G R - derivative G * sum_vanishes_iff_on_uniqueness_sets p * R') + -dot_product_singleton_words * R) -
        (h_loc_7310 * (adjoin_right_coordinate_eq_one G R - derivative G * sum_vanishes_iff_on_uniqueness_sets p * R') + rho_eq_of_mem_level_two * R) =
        C (Δ ^ p) * (C h - (R' * adjoin_right_coordinate_eq_one G R - R * adjoin_right_coordinate_eq_one G R' - derivative G * sum_vanishes_iff_on_uniqueness_sets p * R' ^ 2) * finite_place_sum) -
          (adjoin_right_coordinate_eq_one G R - derivative G * sum_vanishes_iff_on_uniqueness_sets p * R') * (A1 - C (Δ ^ p) * finite_place_sum * R') -
          R * (A2 + C (Δ ^ p) * finite_place_sum * adjoin_right_coordinate_eq_one G R') := by
      rw [hA1, hA2]
      ring
    rw [e]
    exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right hHs _) (dvd_mul_of_dvd_right d1 _)) (dvd_mul_of_dvd_right d2 _)
  have diagonal_commutator_eq_smul : G ∣ C h * (0 + -m1 * adjoin_right_coordinate_eq_one G R' + -dot_product_singleton_words * R') - (h_loc_7310 * adjoin_right_coordinate_eq_one G R' + rho_eq_of_mem_level_two * R') := by
    have e : C h * (0 + -m1 * adjoin_right_coordinate_eq_one G R' + -dot_product_singleton_words * R') - (h_loc_7310 * adjoin_right_coordinate_eq_one G R' + rho_eq_of_mem_level_two * R') =
        -(adjoin_right_coordinate_eq_one G R' * (A1 - C (Δ ^ p) * finite_place_sum * R')) - R' * (A2 + C (Δ ^ p) * finite_place_sum * adjoin_right_coordinate_eq_one G R') := by
      rw [hA1, hA2]
      ring
    rw [e]
    exact dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_right d1 _)) (dvd_mul_of_dvd_right d2 _)
  have h_loc_23815 := (log_height_add_le_of_finrank_le _ _ _ (hmul _ _ _ _ h_loc_12247 h_loc_14271) (hmono _ _ _ (by linarith) (hmul _ _ _ _ h_loc_17305 h_loc_11357))).1
  have h_loc_13807 := (log_height_add_le_of_finrank_le _ _ _ (hmul _ _ _ _ h_loc_12247 h_loc_7558) (hmono _ _ _ (by linarith) (hmul _ _ _ _ h_loc_17305 h_mem_652))).1
  have h_loc_7702 := differential_height_mod_monic_1 h0 hA.monic hA.deg hA.witt_polynomial_component hh dX h_loc_23815
  have h_loc_20900 := differential_height_mod_monic_1 h0 hA.monic hA.deg hA.witt_polynomial_component hh diagonal_commutator_eq_smul h_loc_13807
  by_cases wed_100 : aeval_section_eq_inv_smul R t0 s0 + aeval_section_eq_inv_smul R' t0 s0 * t1 = 0
  swap
  · exact ⟨q, qs, definable_chart_fiber_condition, R, R', hrep, And.intro (hmono _ _ _ (by linarith) h_loc_11357) (hmono _ _ _ (by linarith) h_mem_652), wed_100⟩
  by_cases h_loc_17015 : aeval_section_eq_inv_smul (adjoin_right_coordinate_eq_one G R - derivative G * sum_vanishes_iff_on_uniqueness_sets p * R') t0 s0 + aeval_section_eq_inv_smul (adjoin_right_coordinate_eq_one G R') t0 s0 * t1 = 0
  swap
  · exact ⟨_, _, _, _, _, h_loc_9892, And.intro (hmono _ _ _ (by linarith) h_loc_14271) (hmono _ _ _ (by linarith) h_loc_7558), h_loc_17015⟩
  refine ⟨_, _, _, _, _, tendsto_inv_pow_at_top_zero, And.intro (hmono _ _ _ (by linarith) h_loc_7702) (hmono _ _ _ (by linarith) h_loc_20900), ?_⟩
  rw [eval_mod_monic_eq hne_106, eval_mod_monic_eq hne_106]
  intro hz
  apply pow_ne_zero p hΔ
  simp only [aeval_section_eq_inv_smul, eval_add, eval_mul, eval_neg, eval_sub, eval_C, eval_pow, eval_zero] at hz wed_100 h_loc_17015
  linear_combination hz + ((m1.eval (C s0)).eval t0) * h_loc_17015 + ((dot_product_singleton_words.eval (C s0)).eval t0) * wed_100

end w_arith.IntegralPoints_1
