import Mathlib
import P.ExistsFixedTripotentOfIdempotent_M34023
import P.ExistsRingMapsWithNilpotentImages_M16059

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_2

namespace IntermediateFieldSubstitution

open ContinuousDifferentiability_1

theorem lift {y k k' a : ℕ} (ha : a ≤ exists_ring_maps_with_nilpotent_images k y) (h : k ≤ k') : a ≤ exists_ring_maps_with_nilpotent_images k' y :=
  ha.trans (refinement_mono_left h y)

theorem mat_101 {y k a b : ℕ} (hy : ContainsSpecialLinear_1 y) (ha : a ≤ exists_ring_maps_with_nilpotent_images k y) (hb : b ≤ exists_ring_maps_with_nilpotent_images k y) : a * b ≤ exists_ring_maps_with_nilpotent_images (k + 1) y :=
  up hy (c := 2) (by norm_num) (by rw [sq]; exact Nat.mul_le_mul ha hb)

theorem lev_100 {y k a b : ℕ} (hy : ContainsSpecialLinear_1 y) (ha : a ≤ exists_ring_maps_with_nilpotent_images k y) (hb : b ≤ exists_ring_maps_with_nilpotent_images k y) : a + b ≤ exists_ring_maps_with_nilpotent_images (k + 1) y := by
  have ht : 65536 ≤ exists_ring_maps_with_nilpotent_images k y := hy.exists_ring_maps_with_nilpotent_images k
  refine up hy (c := 2) (by norm_num) ?_
  nlinarith

theorem pow_le_span_bounded_monomials {y k a b : ℕ} (hy : ContainsSpecialLinear_1 y) (ha : a ≤ exists_ring_maps_with_nilpotent_images k y) (hb : b ≤ exists_ring_maps_with_nilpotent_images k y) : a ^ b ≤ exists_ring_maps_with_nilpotent_images (k + 2) y :=
  pow_le_next_growth hy (c := 1) (by norm_num) (ha.trans (approximation_mono_step k y)) (by rw [pow_one]; exact hb)

theorem small {y c : ℕ} (hy : ContainsSpecialLinear_1 y) (hc : c ≤ 65536) (k : ℕ) : c ≤ exists_ring_maps_with_nilpotent_images k y :=
  le_trans (le_trans hc hy) (term_le_fibre_bound k y)

theorem lift_le_mul_sq {y B : ℕ} (hy : ContainsSpecialLinear_1 y) (hB : B ≤ y) : exists_integral_lift_of_integer B ≤ exists_ring_maps_with_nilpotent_images 2 y := by
  have h1 : 10 ^ 58 ≤ exists_ring_maps_with_nilpotent_images 1 y := by
    rw [refinement_succ_eq_mul, compatible_level_operator_bound]
    calc (10 : ℕ) ^ 58 ≤ 2 ^ 200 := by norm_num
      _ ≤ 2 ^ y := Nat.pow_le_pow_right (by norm_num) (le_trans (by norm_num) hy)
  have h2 : B + 4 ≤ exists_ring_maps_with_nilpotent_images 1 y := lev_100 hy hB (small hy (by norm_num) 0)
  unfold exists_integral_lift_of_integer
  exact mat_101 hy h1 h2

theorem monotone_idempotent_bound (n h : ℕ) : Monotone (exists_fixed_tripotent_of_idempotent n h) := fun a b hab => by
  unfold exists_fixed_tripotent_of_idempotent; exact matrix_diff_mono _ (by omega)

theorem sqrt_error_le_log_bound (n h : ℕ) (x : ℕ) : x ≤ exists_fixed_tripotent_of_idempotent n h x := by
  unfold exists_fixed_tripotent_of_idempotent; exact le_trans (by omega) (term_le_fibre_bound _ _)

theorem monotone_valuation_bound_1 {ν : ℕ → ℕ} (hν : Monotone ν) (A B D n : ℕ) : Monotone (valuation_bound_of_not_integral ν A B D n) := fun a b hab => by
  unfold valuation_bound_of_not_integral
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (hν (Nat.pow_le_pow_left hab _))) _

theorem valuation_bound_le_refinement {n A B D y : ℕ} (hy : ContainsSpecialLinear_1 y) (hn : n + 10 ≤ y) (hA : A ≤ y) (hB : B ≤ y) (hD : D ≤ y) :
    valuation_bound_of_not_integral (exists_fixed_tripotent_of_idempotent n (4 * exists_integral_lift_of_integer B)) A B D n y ≤ exists_ring_maps_with_nilpotent_images (4 * n + 33) y := by
  have h0 : ∀ c, c ≤ 65536 → ∀ k, c ≤ exists_ring_maps_with_nilpotent_images k y := fun c hc k => small hy hc k
  have hy0 : ∀ k, y ≤ exists_ring_maps_with_nilpotent_images k y := fun k => term_le_fibre_bound k y
  have hk := lift_le_mul_sq hy hB
  have h1 : ex n ≤ exists_ring_maps_with_nilpotent_images 3 y := by unfold ex; exact matrix_diff_mono 3 (by omega)
  have h2 : n + 1 ≤ exists_ring_maps_with_nilpotent_images 3 y := le_trans (by omega) (hy0 3)
  have hE : ex n ^ (n + 1) ≤ exists_ring_maps_with_nilpotent_images 5 y := pow_le_span_bounded_monomials hy h1 h2
  have hz : y ^ ex n ^ (n + 1) ≤ exists_ring_maps_with_nilpotent_images 7 y := pow_le_span_bounded_monomials hy (hy0 5) hE
  have harnack_imaginary_part : 8 * y ^ ex n ^ (n + 1) ≤ exists_ring_maps_with_nilpotent_images 8 y := mat_101 hy (h0 8 (by norm_num) 7) hz
  have polynomial_differentiation : 4 * exists_integral_lift_of_integer B ≤ exists_ring_maps_with_nilpotent_images 8 y := lift (mat_101 hy (h0 4 (by norm_num) 2) hk) (by norm_num)
  have analytic_germ_condition_holds : 6 * n ≤ exists_ring_maps_with_nilpotent_images 9 y := lift (mat_101 hy (h0 6 (by norm_num) 0) (by rw [compatible_level_operator_bound]; omega)) (by norm_num)
  have h_loc_9650 : 8 * y ^ ex n ^ (n + 1) + 4 * exists_integral_lift_of_integer B + 6 * n + 16 ≤ exists_ring_maps_with_nilpotent_images 11 y :=
    lev_100 hy (lev_100 hy (lev_100 hy harnack_imaginary_part polynomial_differentiation) analytic_germ_condition_holds) (h0 16 (by norm_num) 10)
  have h_loc_6260 : exists_fixed_tripotent_of_idempotent n (4 * exists_integral_lift_of_integer B) (y ^ ex n ^ (n + 1)) ≤ exists_ring_maps_with_nilpotent_images (4 * n + 30) y := by
    unfold exists_fixed_tripotent_of_idempotent
    calc exists_ring_maps_with_nilpotent_images (4 * n + 19) (8 * y ^ ex n ^ (n + 1) + 4 * exists_integral_lift_of_integer B + 6 * n + 16)
        ≤ exists_ring_maps_with_nilpotent_images (4 * n + 19) (exists_ring_maps_with_nilpotent_images 11 y) := matrix_diff_mono _ h_loc_9650
      _ = exists_ring_maps_with_nilpotent_images (4 * n + 30) y := by rw [map_polynomial_map]
  have hAD : 4 * A * D ≤ exists_ring_maps_with_nilpotent_images (4 * n + 30) y :=
    lift (mat_101 hy (mat_101 hy (h0 4 (by norm_num) 0) hA) (le_trans hD (hy0 1))) (by omega)
  have hV : 4 * A * D * exists_fixed_tripotent_of_idempotent n (4 * exists_integral_lift_of_integer B) (y ^ ex n ^ (n + 1)) ≤ exists_ring_maps_with_nilpotent_images (4 * n + 31) y := mat_101 hy hAD h_loc_6260
  have h2p : 2 ^ (n + 10) ≤ exists_ring_maps_with_nilpotent_images 2 y := by
    refine le_trans ?_ (approximation_mono_step 1 y)
    rw [refinement_succ_eq_mul, compatible_level_operator_bound]; exact Nat.pow_le_pow_right (by norm_num) hn
  have hex : exists_integral_lift_of_integer B * 2 ^ (n + 10) ≤ exists_ring_maps_with_nilpotent_images (4 * n + 31) y := lift (mat_101 hy hk h2p) (by omega)
  have := pow_le_span_bounded_monomials hy hV hex
  unfold valuation_bound_of_not_integral
  simpa [show 4 * n + 31 + 2 = 4 * n + 33 by omega] using this

theorem iterate_le_of_monotone_bound {f : ℕ → ℕ} (hf : Monotone f) {M c : ℕ} (hM : ∀ y, M ≤ y → f y ≤ exists_ring_maps_with_nilpotent_images c y) :
    ∀ j, f^[j] M ≤ exists_ring_maps_with_nilpotent_images (j * c) M
  | 0 => by rw [Function.iterate_zero_apply, Nat.zero_mul, compatible_level_operator_bound]
  | j + 1 => by
    rw [Function.iterate_succ_apply']
    calc f (f^[j] M) ≤ f (exists_ring_maps_with_nilpotent_images (j * c) M) := hf (iterate_le_of_monotone_bound hf hM j)
      _ ≤ exists_ring_maps_with_nilpotent_images c (exists_ring_maps_with_nilpotent_images (j * c) M) := hM _ (term_le_fibre_bound _ _)
      _ = exists_ring_maps_with_nilpotent_images ((j + 1) * c) M := by rw [map_polynomial_map]; congr 1; ring

theorem bounded_polynomial_ideal_mono {n : ℕ} {K : Set ℂ} {δ δ' : ℕ} {p : Ideal (MvPolynomial (Fin n) ℂ)} (h : is_bounded_polynomial_ideal K δ p)
    (hδ : δ ≤ δ') : is_bounded_polynomial_ideal K δ' p := by
  unfold is_bounded_polynomial_ideal at h ⊢
  have hp : p.radical = p := by
    conv_lhs => rw [h]
    rw [Ideal.radical_idem]; exact h.symm
  apply le_antisymm
  · calc p = _ := h
      _ ≤ (Ideal.span {F | F ∈ p ∧ F.totalDegree ≤ δ' ∧ ∀ m, F.coeff m ∈ K}).radical :=
        Ideal.radical_mono (Ideal.span_mono fun F (hF : F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ K) =>
          (⟨hF.1, hF.2.1.trans hδ, hF.2.2⟩ : F ∈ p ∧ F.totalDegree ≤ δ' ∧ ∀ m, F.coeff m ∈ K))
  · calc (Ideal.span {F | F ∈ p ∧ F.totalDegree ≤ δ' ∧ ∀ m, F.coeff m ∈ K}).radical ≤ p.radical :=
        Ideal.radical_mono (Ideal.span_le.2 fun F (hF : F ∈ p ∧ F.totalDegree ≤ δ' ∧ ∀ m, F.coeff m ∈ K) => hF.1)
      _ = p := hp

theorem finset_bound_mono {n : ℕ} {K : Set ℂ} {ω ω' : ℕ} {p : Ideal (MvPolynomial (Fin n) ℂ)} (h : subgroup_growth_condition K ω p)
    (hω : ω ≤ ω') : subgroup_growth_condition K ω' p := by
  unfold subgroup_growth_condition at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2.trans hω, fun q hq => ?_⟩
  obtain ⟨a, b, c⟩ := h3 q hq
  refine ⟨fun S hS => ?_, fun i x hx wed_100 => ?_, fun i k N h1 h2 => (c i k N h1 h2).trans hω⟩
  · unfold complex_set_ideal_degree_condition at a
    obtain ⟨G, hG, h0, hd, wed_100, hc⟩ := a S hS
    exact ⟨G, hG, h0, hd.trans hω, wed_100, hc⟩
  · have hb := b i x hx wed_100
    unfold complex_size_condition at hb ⊢
    obtain ⟨τ, a', b', c', e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff⟩ := hb
    exact ⟨τ, a', b', c', e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff.trans (by exact_mod_cast hω)⟩

end IntermediateFieldSubstitution

open ContinuousDifferentiability_1 IntermediateFieldSubstitution

theorem field_condition_of_auxiliary_polynomial : auxiliary_coefficient_polynomial → analytic_subfield_hypothesis_1 → characteristic_locus_subgroup_growth := by
  intro hlo_148 h_loc_20420 A B hA habc n δ D r t K₀ p ht hfd hfr h_loc_11894
  have hFG : complex_intermediate_field_bound D (K₀.restrictScalars ℚ) := ⟨r, t, K₀, ht, hfd, hfr, rfl⟩
  have hk : 1 ≤ exists_integral_lift_of_integer B := Nat.succ_le_of_lt (by unfold exists_integral_lift_of_integer; positivity)
  have hyp : CubicSplittingHeightData A B (exists_fixed_tripotent_of_idempotent n (4 * exists_integral_lift_of_integer B)) n :=
    ⟨hA, habc, monotone_idempotent_bound n _, sqrt_error_le_log_bound n _, hlo_148 n _ (by omega)⟩
  have h_loc_22479 : is_bounded_polynomial_ideal ((K₀.restrictScalars ℚ : IntermediateField ℚ ℂ) : Set ℂ)
      (n + δ + A + B + D + 65536) p := bounded_polynomial_ideal_mono h_loc_11894 (by omega)
  have hf := h_loc_20420 A B (exists_fixed_tripotent_of_idempotent n (4 * exists_integral_lift_of_integer B)) n (n + δ + A + B + D + 65536) D (K₀.restrictScalars ℚ) p hyp hFG
    (by omega) (by omega) h_loc_22479
  refine finset_bound_mono hf ?_
  have h_lt_382 : (2 : ℕ) ^ 16 = 65536 := by norm_num
  unfold characteristic_locus
  rw [h_lt_382]
  calc (valuation_bound_of_not_integral (exists_fixed_tripotent_of_idempotent n (4 * exists_integral_lift_of_integer B)) A B D n)^[n + 2] (n + δ + A + B + D + 65536)
      ≤ exists_ring_maps_with_nilpotent_images ((n + 2) * (4 * n + 33)) (n + δ + A + B + D + 65536) :=
        iterate_le_of_monotone_bound (monotone_valuation_bound_1 (monotone_idempotent_bound n _) A B D n)
          (fun y hy => valuation_bound_le_refinement (show ContainsSpecialLinear_1 y from le_trans (by omega) hy) (by omega) (by omega) (by omega)
            (by omega)) (n + 2)
    _ ≤ exists_ring_maps_with_nilpotent_images ((n + 3) * (4 * n + 40)) (n + δ + A + B + D + 65536) := refinement_mono_left (by nlinarith) _

end AnalyticFieldExtensions_2
