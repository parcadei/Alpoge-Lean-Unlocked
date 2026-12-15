import Mathlib
import P.LogProductRatioLeMatrixBound_M49818
import P.ModularMatrixValuationMatrixConditionH_M73073
import P.ExistsPosOfLocalEvalBounds_M27004
import P.PrimrecReindexRepresentation_M52964
import P.CoefficientComplexityLeCardMul_M24679
import P.FiniteComparisonData_M10048

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.X.PolynomialCoordinates_5

open MvPolynomial residue_matrix_condition_6.G residue_matrix_condition_6.E

theorem weierstrass_invariant_degree_bound (d z : ℕ) (hd : 1024 ≤ d) (hz : z ≤ 10) :
    2 ^ ((d ^ 43 + 1) ^ 11) * ((scaled_adjoint_representation_bound d + 1) * ((d ^ 14 * (3 * d ^ 28 + 1) + 1) ^ 10 *
      algebraic_coordinate_condition z d (3 * d ^ 28 + 1) (d ^ 31))) ≤ 2 ^ (d ^ 892) := by
  have has_deriv_at_linear_mul_difference : d ≤ 2 ^ d := (Nat.lt_two_pow_self).le
  have h_prime_12 : 1 ≤ d := by omega
  have hk : scaled_adjoint_representation_bound d ≤ d ^ 14 := by
    unfold scaled_adjoint_representation_bound lie_representation_of_adjoint_generation
    have : 11 ^ 10 ≤ d ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hd 4)
    calc 11 ^ 10 * d ^ 10 ≤ d ^ 4 * d ^ 10 := Nat.mul_le_mul_right _ this
      _ = d ^ 14 := by ring
  have h_loc_24560 : scaled_adjoint_representation_bound d * (3 * d ^ 28 + 1) + 1 ≤ d ^ 42 := by
    unfold scaled_adjoint_representation_bound lie_representation_of_adjoint_generation
    have h4 : 4 * 11 ^ 10 ≤ d ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hd 4)
    have h_loc_20446 : 1 ≤ d ^ 28 := Nat.one_le_pow _ _ (by omega)
    have : 11 ^ 10 * d ^ 10 * (3 * d ^ 28 + 1) + 1 ≤ 4 * 11 ^ 10 * d ^ 38 := by
      have hlo_156 : 1 ≤ 11 ^ 10 * d ^ 10 := Nat.one_le_iff_ne_zero.2 (by positivity)
      have h2 : 2 ≤ d ^ 28 := le_trans (by omega) (Nat.le_self_pow (by norm_num) d)
      calc 11 ^ 10 * d ^ 10 * (3 * d ^ 28 + 1) + 1
          ≤ 11 ^ 10 * d ^ 10 * (3 * d ^ 28 + 1) + 11 ^ 10 * d ^ 10 := by omega
        _ = 11 ^ 10 * d ^ 10 * (3 * d ^ 28 + 2) := by ring
        _ ≤ 11 ^ 10 * d ^ 10 * (4 * d ^ 28) := Nat.mul_le_mul_left _ (by omega)
        _ = 4 * 11 ^ 10 * d ^ 38 := by ring
    calc _ ≤ 4 * 11 ^ 10 * d ^ 38 := this
      _ ≤ d ^ 4 * d ^ 38 := Nat.mul_le_mul_right _ h4
      _ = d ^ 42 := by ring
  have h_le_5759 : d ^ 14 * (3 * d ^ 28 + 1) + 1 ≤ 4 * d ^ 42 := by
    have : d ^ 14 < d ^ 42 := Nat.pow_lt_pow_right (by omega) (by norm_num)
    rw [show d ^ 14 * (3 * d ^ 28 + 1) = 3 * d ^ 42 + d ^ 14 by ring]
    omega
  have h_le_634 : valuation_size_bound_1 z d (3 * d ^ 28 + 1) ≤ d ^ 435 := by
    unfold valuation_size_bound_1
    have h1 : (scaled_adjoint_representation_bound d * (3 * d ^ 28 + 1) + 1) ^ z ≤ d ^ 420 := by
      calc _ ≤ (d ^ 42) ^ z := Nat.pow_le_pow_left h_loc_24560 z
        _ ≤ (d ^ 42) ^ 10 := Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) hz
        _ = d ^ 420 := by ring
    have h2 : scaled_adjoint_representation_bound d + 1 ≤ d ^ 14 := by
      unfold scaled_adjoint_representation_bound lie_representation_of_adjoint_generation
      have : 11 ^ 10 * d ^ 10 + 1 ≤ 2 * 11 ^ 10 * d ^ 10 := by
        have : 1 ≤ d ^ 10 := Nat.one_le_pow _ _ (by omega); nlinarith
      have h4 : 2 * 11 ^ 10 ≤ d ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hd 4)
      calc _ ≤ 2 * 11 ^ 10 * d ^ 10 := this
        _ ≤ d ^ 4 * d ^ 10 := Nat.mul_le_mul_right _ h4
        _ = d ^ 14 := by ring
    have h3 : 10 * (d ^ 14 * (3 * d ^ 28 + 1) + 1) ^ 10 ≤ d ^ 423 := by
      have h5 : 10 * 4 ^ 10 ≤ d ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left hd 3)
      calc _ ≤ 10 * (4 * d ^ 42) ^ 10 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h_le_5759 10)
        _ = 10 * 4 ^ 10 * d ^ 420 := by ring
        _ ≤ d ^ 3 * d ^ 420 := Nat.mul_le_mul_right _ h5
        _ = d ^ 423 := by ring
    have abv_100 : d ^ 423 ≤ d ^ 434 := Nat.pow_le_pow_right h_prime_12 (by norm_num)
    have e : d ^ 435 = d * d ^ 434 := by ring
    calc _ ≤ d ^ 420 * d ^ 14 + d ^ 423 := Nat.add_le_add (Nat.mul_le_mul h1 h2) h3
      _ = d ^ 434 + d ^ 423 := by ring
      _ ≤ d ^ 435 := by
        have : 2 * d ^ 434 ≤ d * d ^ 434 := Nat.mul_le_mul_right _ (by omega)
        rw [e]; omega
  have hB : algebraic_coordinate_condition z d (3 * d ^ 28 + 1) (d ^ 31) ≤ 2 ^ (d ^ 871) := by
    unfold algebraic_coordinate_condition
    apply Nat.pow_le_pow_right (by norm_num)
    have h1 : 2 * (d ^ 31 * scaled_adjoint_representation_bound d) ≤ d ^ 46 := by
      calc _ ≤ 2 * (d ^ 31 * d ^ 14) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hk)
        _ = 2 * d ^ 45 := by ring
        _ ≤ d * d ^ 45 := Nat.mul_le_mul_right _ (by omega)
        _ = d ^ 46 := by ring
    have h2 : d ^ 46 ≤ d ^ 435 := Nat.pow_le_pow_right h_prime_12 (by norm_num)
    have e : d ^ 436 = d * d ^ 435 := by ring
    calc _ ≤ d ^ 435 * (d ^ 46 + d ^ 435) := Nat.mul_le_mul h_le_634 (Nat.add_le_add h1 h_le_634)
      _ ≤ d ^ 435 * d ^ 436 := Nat.mul_le_mul_left _ (by rw [e]; nlinarith)
      _ = d ^ 871 := by ring
  have hc1 : (d ^ 14 * (3 * d ^ 28 + 1) + 1) ^ 10 ≤ 2 ^ (d ^ 2) := by
    have : 4 * d ^ 42 ≤ 2 ^ (d * 43) := by
      have h := pow_le_two_pow_mul has_deriv_at_linear_mul_difference 43
      have e : d ^ 43 = d * d ^ 42 := by ring
      have : 4 * d ^ 42 ≤ d ^ 43 := by rw [e]; exact Nat.mul_le_mul_right _ (by omega)
      omega
    refine (pow_le_two_pow_mul (h_le_5759.trans this) 10).trans (Nat.pow_le_pow_right (by norm_num) ?_)
    nlinarith
  have nor_101 : scaled_adjoint_representation_bound d + 1 ≤ 2 ^ (d ^ 2) := by
    have h := pow_le_two_pow_mul has_deriv_at_linear_mul_difference 14
    have : scaled_adjoint_representation_bound d + 1 ≤ 2 ^ (d * 14) := by
      have h_lt_190 : d ^ 14 ≤ 2 ^ (d * 14) := h
      have : scaled_adjoint_representation_bound d < d ^ 14 := by
        unfold scaled_adjoint_representation_bound lie_representation_of_adjoint_generation
        have : 11 ^ 10 < d ^ 4 := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_left hd 4)
        calc 11 ^ 10 * d ^ 10 < d ^ 4 * d ^ 10 :=
              Nat.mul_lt_mul_of_pos_right this (pow_pos (by omega) _)
          _ = d ^ 14 := by ring
      omega
    exact le_two_pow_mono this (by nlinarith)
  have hG : (d ^ 43 + 1) ^ 11 ≤ d ^ 484 := by
    have : d ^ 43 + 1 ≤ d ^ 44 := by
      have e : d ^ 44 = d * d ^ 43 := by ring
      have : 1 ≤ d ^ 43 := Nat.one_le_pow _ _ (by omega)
      rw [e]; nlinarith
    calc _ ≤ (d ^ 44) ^ 11 := Nat.pow_le_pow_left this 11
      _ = d ^ 484 := by ring
  calc 2 ^ ((d ^ 43 + 1) ^ 11) * ((scaled_adjoint_representation_bound d + 1) * ((d ^ 14 * (3 * d ^ 28 + 1) + 1) ^ 10 *
        algebraic_coordinate_condition z d (3 * d ^ 28 + 1) (d ^ 31)))
      ≤ 2 ^ (d ^ 484) * (2 ^ (d ^ 2) * (2 ^ (d ^ 2) * 2 ^ (d ^ 871))) := by
        apply Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hG)
        exact Nat.mul_le_mul nor_101 (Nat.mul_le_mul hc1 hB)
    _ = 2 ^ (d ^ 484 + d ^ 2 + d ^ 2 + d ^ 871) := by rw [pow_add, pow_add, pow_add]; ring
    _ ≤ 2 ^ (d ^ 892) := by
        apply Nat.pow_le_pow_right (by norm_num)
        have h1 : d ^ 2 ≤ d ^ 871 := Nat.pow_le_pow_right h_prime_12 (by norm_num)
        have h2 : d ^ 484 ≤ d ^ 871 := Nat.pow_le_pow_right h_prime_12 (by norm_num)
        have h3 : d ^ 871 ≤ d ^ 891 := Nat.pow_le_pow_right h_prime_12 (by norm_num)
        have e : d ^ 892 = d * d ^ 891 := by ring
        rw [e]; nlinarith

theorem valuation_degree_sum_le_power (d : ℕ) (hd : 1024 ≤ d) : d ^ 14 * (3 * d ^ 28 + 1) + scaled_adjoint_representation_bound d ≤ d ^ 43 := by
  have hk : scaled_adjoint_representation_bound d ≤ d ^ 14 := by
    unfold scaled_adjoint_representation_bound lie_representation_of_adjoint_generation
    have : 11 ^ 10 ≤ d ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hd 4)
    calc 11 ^ 10 * d ^ 10 ≤ d ^ 4 * d ^ 10 := Nat.mul_le_mul_right _ this
      _ = d ^ 14 := by ring
  have h1 : d ^ 14 ≤ d ^ 42 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e : d ^ 14 * (3 * d ^ 28 + 1) = 3 * d ^ 42 + d ^ 14 := by ring
  have e2 : d ^ 43 = d * d ^ 42 := by ring
  rw [e, e2]; nlinarith


theorem aeval_bind_local_scale_system {CyclotomicBaseField : Type} [Field CyclotomicBaseField] (lam : Fin 10 → LocalScaleSystem) (η : Fin 10 → CyclotomicBaseField) :
    aeval η (bind₁ lam local_scale_system) = cyclotomic_polynomial_value lam η := by
  rw [aeval_bind₁]
  simp [local_scale_system, fin_five_int_polynomial_family, integral_coordinate_polynomial, cyclotomic_polynomial_value, cyclotomic_coordinate_vector, cyclotomic_coordinate_map]

theorem valuation_div_nonneg {CyclotomicBaseField : Type} [Field CyclotomicBaseField] (v : AddValuation CyclotomicBaseField (WithTop ℤ)) (a b : CyclotomicBaseField)
    (hb : b ≠ 0) (hab : v b ≤ v a) : 0 ≤ v (a / b) := by
  by_contra h
  rw [not_le] at h
  obtain ⟨analytic_growth_bound_of_local_estimates, residue_matrix_finset_property⟩ := residue_matrix_condition_6.G.DedekindDomains_1.val_eq_hom v hb
  have eva_108 : a / b ≠ 0 := by
    intro h0; rw [h0, AddValuation.map_zero] at h; exact absurd h (not_lt.2 le_top)
  obtain ⟨m, hm⟩ := residue_matrix_condition_6.G.DedekindDomains_1.val_eq_hom v eva_108
  have ha : v a = ((m + analytic_growth_bound_of_local_estimates : ℤ) : WithTop ℤ) := by
    rw [show a = a / b * b by field_simp, AddValuation.map_mul, hm, residue_matrix_finset_property]; rfl
  rw [hm] at h
  rw [residue_matrix_finset_property, ha] at hab
  have h1 : analytic_growth_bound_of_local_estimates ≤ m + analytic_growth_bound_of_local_estimates := WithTop.coe_le_coe.1 hab
  have h2 : m < 0 := by exact_mod_cast h
  omega

theorem exists_irreducible_factor_in_kernel {M CyclotomicBaseField : Type} [CommRing M] [IsDomain M] [UniqueFactorizationMonoid M]
    [Field CyclotomicBaseField] (E : M →+* CyclotomicBaseField) (x : M) (hx : x ≠ 0) (h_loc_4299 : E x = 0) :
    ∃ p : M, Irreducible p ∧ p ∣ x ∧ E p = 0 := by
  revert hx h_loc_4299
  induction x using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro h; exact absurd rfl h
  | h₂ x hx =>
    intro _ hE
    exact absurd hE ((hx.map E).ne_zero)
  | h₃ a p ha hp ih =>
    intro _ hE
    rw [map_mul] at hE
    rcases mul_eq_zero.1 hE with h | h
    · exact ⟨p, hp.irreducible, dvd_mul_right p a, h⟩
    · obtain ⟨r, hr, hra, h_loc_23715⟩ := ih ha h
      exact ⟨r, hr, dvd_mul_of_dvd_right hra p, h_loc_23715⟩

theorem clear_power_denominator {CyclotomicBaseField : Type} [Field CyclotomicBaseField] (a u v : CyclotomicBaseField) (wed_100 : v ≠ 0) (n K : ℕ) (hn : n ≤ K) :
    v ^ K * (a * (u / v) ^ n) = a * u ^ n * v ^ (K - n) := by
  rw [show v ^ K = v ^ n * v ^ (K - n) by rw [← pow_add, Nat.add_sub_cancel' hn], div_pow]
  field_simp

end residue_matrix_condition_6.X.PolynomialCoordinates_5

namespace residue_matrix_condition_6.X

open MvPolynomial residue_matrix_condition_6.G residue_matrix_condition_6.E residue_matrix_condition_6.X.PolynomialCoordinates_5

theorem log_product_ratio_matrix_bound : residue_matrix_condition_6.X.log_product_ratio_le_matrix_bound := by
  intro F _ _ y q z δ ξ lam mu m hδ hS CyclotomicBaseField _ _ η hG w hw is_compatible_lie_extension h_loc_17401 h_arg_14734 c hc ht wed_100 com_102
  classical
  obtain ⟨hz, hLP, -, h_loc_1905, -⟩ := hS
  obtain ⟨-, hAI, -, h_loc_5414, hfin, -, -⟩ := hG
  have hl : ∀ i, (lam i).totalDegree ≤ 1 ∧ coefficient_complexity (lam i) ≤ 2 ^ (δ ^ 2) := fun i =>
    ⟨(hLP.1 i).1.totalDegree_le, (hLP.1 i).2⟩
  obtain ⟨hud, h_loc_23147, h_loc_15804, h_loc_21870⟩ := specialized_scale_degree_complexity_bound δ c hδ hc lam hl
  obtain ⟨b, hne_101, hb, A, -, hrel⟩ := residue_matrix_condition_6.E.modular_matrix_valuation_matrix_condition_holds z δ (3 * δ ^ 28 + 1) (δ ^ 31) m
    (bind₁ lam (local_scale_system ^ valuation_degree_cutoff δ)) (bind₁ lam (local_scale_system_1 (valuation_degree_cutoff δ) c)) hz hδ (by omega)
    (Nat.one_le_pow _ _ (by omega)) h_loc_1905 hud h_loc_15804 h_loc_23147 h_loc_21870
  have h_loc_20055 : ∑ i : Fin (scaled_adjoint_representation_bound δ + 1), aeval η (b i) * (cyclotomic_polynomial_value lam η ^ valuation_degree_cutoff δ) ^ (scaled_adjoint_representation_bound δ - i.val) *
      (aeval η (bind₁ lam (local_scale_system_1 (valuation_degree_cutoff δ) c))) ^ i.val = 0 := by
    have h1 := congrArg (aeval η) hrel
    simp only [map_sum, map_mul, map_pow, aeval_bind_local_scale_system] at h1
    rw [h1]
    apply Finset.sum_eq_zero
    intro j hj
    rw [h_loc_5414 j (Finset.mem_filter.1 hj).2, mul_zero]
  have h_le_3715 : ∀ i, ∃ b' : MvPolynomial (valuation_tuple_equivalent z) ℤ, rename Subtype.val b' = b i := fun i =>
    exists_rename_eq_of_vars_subset_range (b i) Subtype.val Subtype.val_injective (by
      intro j hj
      have := (hb i).1 hj
      simp only [digit_indices, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact ⟨⟨j, this⟩, rfl⟩)
  choose b' hb' using h_le_3715
  set eva_110 := cyclotomic_polynomial_value lam η ^ valuation_degree_cutoff δ with h_ne_zero_489
  set elliptic_quotient_parameter := aeval η (bind₁ lam (local_scale_system_1 (valuation_degree_cutoff δ) c)) with h_loc_23247
  have h_loc_10574 : ∀ i, (primrec_reindex_representation z η).toRingHom (b' i) = aeval η (b i) := fun i => by
    rw [← hb' i, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, primrec_reindex_representation, aeval_rename]; rfl
  let B' : ℕ → MvPolynomial (valuation_tuple_equivalent z) ℤ := fun n =>
    if h : n ≤ scaled_adjoint_representation_bound δ then b' ⟨scaled_adjoint_representation_bound δ - n, by omega⟩ else 0
  let χ : Polynomial (MvPolynomial (valuation_tuple_equivalent z) ℤ) :=
    ∑ n ∈ Finset.range (scaled_adjoint_representation_bound δ + 1), Polynomial.C (B' n) * Polynomial.X ^ n
  have h_loc_10524 : ∀ n, χ.coeff n = B' n := by
    intro n
    simp only [χ, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single n (fun i _ hi => if_neg (Ne.symm hi)) (fun hn => ?_), if_pos rfl]
    rw [if_pos rfl]
    simp only [B']
    rw [dif_neg (by simp at hn; omega)]
  have h_loc_3360 : ∀ i : Fin (scaled_adjoint_representation_bound δ + 1), B' (scaled_adjoint_representation_bound δ - i.val) = b' i := by
    intro i
    simp only [B']
    rw [dif_pos (Nat.sub_le _ _)]
    exact congrArg b' (Fin.ext (by simp only; have := i.2; omega))
  have h_le_4882 : χ ≠ 0 := by
    obtain ⟨i, hi⟩ := hne_101
    intro h
    have h1 := h_loc_10524 (scaled_adjoint_representation_bound δ - i.val)
    rw [h, Polynomial.coeff_zero, h_loc_3360] at h1
    apply hi
    rw [← hb' i, ← h1, map_zero]
  have h_loc_17797 : elliptic_quotient_parameter ^ scaled_adjoint_representation_bound δ * (χ.map (primrec_reindex_representation z η).toRingHom).eval (eva_110 / elliptic_quotient_parameter) =
      ∑ n ∈ Finset.range (scaled_adjoint_representation_bound δ + 1), (primrec_reindex_representation z η).toRingHom (B' n) * eva_110 ^ n * elliptic_quotient_parameter ^ (scaled_adjoint_representation_bound δ - n) := by
    rw [Polynomial.eval_map]
    simp only [χ, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    exact clear_power_denominator _ eva_110 elliptic_quotient_parameter wed_100 n _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))
  have h_loc_4651 : ∑ n ∈ Finset.range (scaled_adjoint_representation_bound δ + 1),
      (primrec_reindex_representation z η).toRingHom (B' n) * eva_110 ^ n * elliptic_quotient_parameter ^ (scaled_adjoint_representation_bound δ - n) =
      ∑ i : Fin (scaled_adjoint_representation_bound δ + 1), aeval η (b i) * eva_110 ^ (scaled_adjoint_representation_bound δ - i.val) * elliptic_quotient_parameter ^ i.val := by
    rw [← Finset.sum_range_reflect, Finset.sum_range]
    apply Finset.sum_congr rfl
    intro i _
    rw [show scaled_adjoint_representation_bound δ + 1 - 1 - i.val = scaled_adjoint_representation_bound δ - i.val by omega, h_loc_3360, h_loc_10574,
      show scaled_adjoint_representation_bound δ - (scaled_adjoint_representation_bound δ - i.val) = i.val by have := i.2; omega]
  have hχφ : (χ.map (primrec_reindex_representation z η).toRingHom).eval (eva_110 / elliptic_quotient_parameter) = 0 := by
    have h := h_loc_17797.trans (h_loc_4651.trans h_loc_20055)
    exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ wed_100)
  obtain ⟨P, hPirr, h_arg_14585, h_arg_7406⟩ := exists_irreducible_factor_in_kernel
    ((Polynomial.evalRingHom (eva_110 / elliptic_quotient_parameter)).comp (Polynomial.mapRingHom (primrec_reindex_representation z η).toRingHom)) χ h_le_4882
    (by simpa using hχφ)
  have h_loc_15447 : (P.map (primrec_reindex_representation z η).toRingHom).eval (eva_110 / elliptic_quotient_parameter) = 0 := by simpa using h_arg_7406
  have h_loc_9127 := reindex_representation_injective z η hAI
  have h_loc_17362 : 1 ≤ P.natDegree := by
    by_contra h0
    have h1 : P.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero h1, Polynomial.map_C, Polynomial.eval_C] at h_loc_15447
    have h2 : P.coeff 0 = 0 := h_loc_9127 (by rw [map_zero (primrec_reindex_representation z η)]; exact h_loc_15447)
    exact hPirr.ne_zero (by rw [Polynomial.eq_C_of_natDegree_eq_zero h1, h2, map_zero])
  let galois_action : MvPolynomial (valuation_tuple_equivalent z) ℤ →+* LocalScaleSystem := (rename (Subtype.val : valuation_tuple_equivalent z → Fin 10)).toRingHom
  have h_inj_81 : Function.Injective galois_action := rename_injective _ Subtype.val_injective
  have hρ : ∀ p, galois_action p = rename Subtype.val p := fun p => rfl
  set subset_polynomial := P.map galois_action with h_arg_4689
  have h_loc_6518 : ∀ n, subset_polynomial.coeff n = rename Subtype.val (P.coeff n) := fun n => by
    rw [h_arg_4689, Polynomial.coeff_map]; rfl
  have h_loc_5335 : subset_polynomial.natDegree = P.natDegree := Polynomial.natDegree_map_eq_of_injective h_inj_81 P
  set f := (finSuccEquiv ℤ 10).symm subset_polynomial with h_arg_5757
  set h_loc_16736 := (finSuccEquiv ℤ 10).symm (χ.map galois_action) with h_arg_9448
  have hff : finSuccEquiv ℤ 10 f = subset_polynomial := AlgEquiv.apply_symm_apply _ _
  have h_loc_12714 : finSuccEquiv ℤ 10 h_loc_16736 = χ.map galois_action := AlgEquiv.apply_symm_apply _ _
  have hdvd : f ∣ h_loc_16736 := map_dvd (finSuccEquiv ℤ 10).symm (Polynomial.map_dvd galois_action h_arg_14585)
  have h_ne_zero_54 : h_loc_16736 ≠ 0 := by
    intro h
    apply h_le_4882
    apply Polynomial.map_injective galois_action h_inj_81
    rw [Polynomial.map_zero, ← h_loc_12714, h, map_zero]
  have h_loc_7174 : ∀ n, (χ.map galois_action).coeff n =
      if h : n ≤ scaled_adjoint_representation_bound δ then b ⟨scaled_adjoint_representation_bound δ - n, by omega⟩ else 0 := by
    intro n
    rw [Polynomial.coeff_map, h_loc_10524]
    simp only [B']
    split_ifs with h
    · rw [hρ, hb']
    · exact map_zero galois_action
  have h_le_8784 : h_loc_16736.totalDegree ≤ δ ^ 43 := by
    apply total_degree_le_of_coeff_degree_le h_loc_16736
    intro i hi
    rw [h_loc_12714, h_loc_7174] at hi ⊢
    split_ifs at hi ⊢ with h
    · have := (hb ⟨scaled_adjoint_representation_bound δ - i, by omega⟩).2.1
      have := valuation_degree_sum_le_power δ hδ
      omega
    · exact absurd rfl hi
  have intermediate_field_integrality_33 := residue_matrix_condition_6.G.valuation_normalization_2 (δ ^ 43) f h_loc_16736 h_ne_zero_54 hdvd h_le_8784
  have h_le_6107 : ∀ n, coefficient_complexity ((χ.map galois_action).coeff n) ≤
      (δ ^ 14 * (3 * δ ^ 28 + 1) + 1) ^ 10 * algebraic_coordinate_condition z δ (3 * δ ^ 28 + 1) (δ ^ 31) := by
    intro n
    rw [h_loc_7174]
    split_ifs with h
    · refine (coefficient_complexity_le_card_mul _ _ (hb _).2.2).trans (Nat.mul_le_mul_right _ ?_)
      exact card_support_le_of_homogeneous _ _ (hb _).2.1
    · simp [coefficient_complexity]
  have h_le_6011 : (χ.map galois_action).natDegree ≤ scaled_adjoint_representation_bound δ := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [h_loc_7174, dif_neg (by omega)]
  have h_le_3005 : coefficient_complexity h_loc_16736 ≤ (scaled_adjoint_representation_bound δ + 1) *
      ((δ ^ 14 * (3 * δ ^ 28 + 1) + 1) ^ 10 * algebraic_coordinate_condition z δ (3 * δ ^ 28 + 1) (δ ^ 31)) := by
    rw [fin_succ_coeff_complexity_bound h_loc_16736, h_loc_12714]
    calc _ ≤ ∑ _n ∈ Finset.range ((χ.map galois_action).natDegree + 1),
          (δ ^ 14 * (3 * δ ^ 28 + 1) + 1) ^ 10 * algebraic_coordinate_condition z δ (3 * δ ^ 28 + 1) (δ ^ 31) :=
          Finset.sum_le_sum fun n _ => h_le_6107 n
      _ = ((χ.map galois_action).natDegree + 1) *
          ((δ ^ 14 * (3 * δ ^ 28 + 1) + 1) ^ 10 * algebraic_coordinate_condition z δ (3 * δ ^ 28 + 1) (δ ^ 31)) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have eq_zero_of_rat_mul_integral : f ≠ 0 := fun h => h_ne_zero_54 (by obtain ⟨g, hg⟩ := hdvd; rw [hg, h, zero_mul])
  have h_le_1455 : f.totalDegree ≤ δ ^ 43 := by
    obtain ⟨g, hg⟩ := hdvd
    have hg0 : g ≠ 0 := fun h => h_ne_zero_54 (by rw [hg, h, mul_zero])
    have := totalDegree_mul_of_isDomain eq_zero_of_rat_mul_integral hg0
    rw [← hg] at this
    omega
  obtain ⟨h_loc_457, h_loc_20506⟩ := exists_rename_eq_of_vars_subset_range is_compatible_lie_extension (Subtype.val : valuation_tuple_equivalent z → Fin 10)
    Subtype.val_injective (by
      intro j hj
      have h1 := h_loc_17401.1.1 hj
      simp only [rank_preserving_evaluation_bound, Finset.mem_filter, Finset.mem_univ, true_and] at h1
      exact ⟨⟨j, by have : j.val ≤ w.val := h1; omega⟩, rfl⟩)
  have hN' : ∀ (v : AddValuation CyclotomicBaseField (WithTop ℤ)) (π : CyclotomicBaseField),
      residue_matrix_condition_6.G.uniformizer_condition_2 (κ := cyclotomic_coordinate_field_2 z η) (η w) v π → 0 < v (primrec_reindex_representation z η h_loc_457) → 0 ≤ v (eva_110 / elliptic_quotient_parameter) := by
    intro v π hvp hpos
    have e : primrec_reindex_representation z η h_loc_457 = aeval η is_compatible_lie_extension := by rw [← h_loc_20506, primrec_reindex_representation, aeval_rename]; rfl
    rw [e] at hpos
    exact valuation_div_nonneg v eva_110 elliptic_quotient_parameter wed_100 (com_102 v π hvp hpos)
  have hcop := cyclotomic_coordinate_extension_bound z η w hw hAI hfin P hPirr h_loc_17362 (eva_110 / elliptic_quotient_parameter) h_loc_15447 h_loc_457 hN'
  refine ⟨subset_polynomial, ?_, ?_, ?_, ?_, ?_⟩
  · intro n i hi
    rw [h_loc_6518] at hi
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ _ hi)
    simp [digit_indices, j.2]
  · intro n hn
    by_cases hc0 : subset_polynomial.coeff n = 0
    · rw [hc0, totalDegree_zero, zero_add]
      have h1 : subset_polynomial.natDegree ≤ f.totalDegree := by
        rw [← hff, natDegree_finSuccEquiv]; exact degreeOf_le_totalDegree f 0
      omega
    · have := totalDegree_coeff_finSuccEquiv_add_le f n (by rw [hff]; exact hc0)
      rw [hff] at this
      omega
  · rw [← hff, ← fin_succ_coeff_complexity_bound f]
    refine intermediate_field_integrality_33.trans ((Nat.mul_le_mul_left _ h_le_3005).trans (weierstrass_invariant_degree_bound δ z hδ hz))
  · unfold polynomial_map_of_coefficients
    rw [h_loc_5335]
    have h1 : elliptic_quotient_parameter ^ P.natDegree * (P.map (primrec_reindex_representation z η).toRingHom).eval (eva_110 / elliptic_quotient_parameter) =
        ∑ n ∈ Finset.range (P.natDegree + 1),
          ev η (subset_polynomial.coeff n) * eva_110 ^ n * elliptic_quotient_parameter ^ (P.natDegree - n) := by
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      rw [clear_power_denominator _ eva_110 elliptic_quotient_parameter wed_100 n _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)), h_loc_6518]
      congr 2
      simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, primrec_reindex_representation, aeval_rename]
      rfl
    rw [← h1, h_loc_15447, mul_zero]
  · rw [← h_loc_20506, h_arg_4689, Polynomial.leadingCoeff_map_of_injective h_inj_81]
    exact hcop

end residue_matrix_condition_6.X
