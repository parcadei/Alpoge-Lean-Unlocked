module
public import P.SpecializedRootHeightBound_M59607
public import P.ScaledCoeffDegreeLe_M05933

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real PowerSeries Matrix MvPolynomialReduction

private theorem quadratic_root_linear_independent {K : Type} [Field K] [CharZero K] (mp : Polynomial ℤ)
    (log_height_rat_cast_le_1 : ∀ r : ℚ, Polynomial.aeval r mp ≠ 0) (θ : K) (hθ : Polynomial.aeval θ mp = 0)
    (x y : ℚ) (h : (x : K) + y * θ = 0) : x = 0 ∧ y = 0 := by
  by_cases hy : y = 0
  · subst hy
    simp only [Rat.cast_zero, zero_mul, add_zero, Rat.cast_eq_zero] at h
    exact ⟨h, rfl⟩
  · exfalso
    have h_le_2273 : θ = algebraMap ℚ K (-x / y) := by
      have hy' : (y : K) ≠ 0 := Rat.cast_ne_zero.mpr hy
      rw [eq_ratCast]
      push_cast
      field_simp
      linear_combination h
    rw [h_le_2273, Polynomial.aeval_algebraMap_apply] at hθ
    exact log_height_rat_cast_le_1 _ ((FaithfulSMul.algebraMap_eq_zero_iff ℚ K).mp hθ)

private theorem linear_index_bound (h m M : ℕ) (hh : h ≤ 3) (hm : m < M) : h * m + 1 ≤ 10 * M := by
  have : h * m ≤ 3 * m := Nat.mul_le_mul_right m hh
  omega

private noncomputable def auxiliary_integer_coefficient (P : ℕ → Polynomial ℤ) (M : ℕ) (j₀ : ℤ) (p h : ℕ) (a b : ℤ)
    (mp : Polynomial ℤ) (D i m : ℕ) (k : Fin (D + 1) × Fin (D + 1)) : ℤ :=
  (scaled_affine_power_sum p h a b (indexed_integer_polynomial_1 P M j₀ ((k.1 : ℕ), (k.2 : ℕ)) m) m %ₘ mp).coeff i

private theorem quadratic_auxiliary_polynomial (P : ℕ → Polynomial ℤ) (hPdeg : ∀ n, (P n).natDegree ≤ n)
    (j₀ : ℤ) (mp : Polynomial ℤ) (hmp : mp.Monic) (h_arg_11254 : mp.natDegree = 2)
    (h p : ℕ) (a b : ℤ) (D M m : ℕ) (c : Fin (D + 1) × Fin (D + 1) → ℚ)
    {K : Type} [Field K] [CharZero K] (θ : K) (hθ : Polynomial.aeval θ mp = 0)
    (hp : (p : K) ≠ 0) :
    (p : K) ^ (h * m) * ∑ k, (c k : K) *
        Polynomial.aeval (((a : K) + b * θ) ^ (2 * h) / (p : K) ^ h)
          (indexed_integer_polynomial_1 P M j₀ ((k.1 : ℕ), (k.2 : ℕ)) m) =
      ((∑ k, (auxiliary_integer_coefficient P M j₀ p h a b mp D 0 m k : ℚ) * c k : ℚ) : K) +
        ((∑ k, (auxiliary_integer_coefficient P M j₀ p h a b mp D 1 m k : ℚ) * c k : ℚ) : K) * θ := by
  rw [Finset.mul_sum]
  simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_left_comm, aeval_scaled_even_power p h a b _ m (auxiliary_coeff_degree_le P hPdeg M j₀ _ m) θ hp,
    aeval_eq_linear_remainder mp _ hmp h_arg_11254 θ hθ, auxiliary_integer_coefficient, auxiliary_integer_coefficient]
  ring

private theorem bounded_j_auxiliary_estimate (P : ℕ → Polynomial ℤ)
    (hPdeg : ∀ n, (P n).natDegree ≤ n)
    (h_arg_9303 : ∀ n i, ((P n).coeff i).natAbs ≤ (6 * (3 * n + 1).factorial) ^ (200 * n))
    (j₀ : ℤ) (degree_budget : |j₀| ≤ 1728)
    (hP : ∀ (K : Type) [Field K] [CharZero K] (u : K) (φ : K⟦X⟧), u ≠ 0 →
      (matrix_orbit_condition (j₀ : K) u φ ↔ ∀ n, ((6 * (3 * n + 1).factorial : ℕ) : K) ^ (100 * n) * coeff n φ =
        Polynomial.aeval u (P n)))
    (mp : Polynomial ℤ) (hmp : mp.Monic) (h_arg_11254 : mp.natDegree = 2)
    (log_height_rat_cast_le_1 : ∀ r : ℚ, Polynomial.aeval r mp ≠ 0)
    (h_mem_467 : ℂ) (h_cont_15 : Polynomial.aeval h_mem_467 mp = 0) (h_arg_6532 : 1 / 2 ≤ |h_mem_467.im|) (h_lt_798 : ‖h_mem_467‖ = 1)
    (h : ℕ) (hh : h ≤ 3) (p : ℕ) (hp : 2 ^ 2 ^ 160 ≤ p) (a b : ℤ)
    (hab : ‖(a : ℂ) + b * h_mem_467‖ ^ 2 = p) (D M : ℕ) (hD : D ≤ 10 ^ 9) (hM : M ≤ 10 ^ 16) :
    ∃ α β : ℕ → Fin (D + 1) × Fin (D + 1) → ℤ,
      (∀ m < M, ∀ k, |(α m k : ℝ)| ≤ (p : ℝ) ^ (10 * M) ∧ |(β m k : ℝ)| ≤ (p : ℝ) ^ (10 * M)) ∧
      ∀ c : Fin (D + 1) × Fin (D + 1) → ℚ,
        ((∀ m < M, ∑ k, (α m k : ℚ) * c k = 0 ∧ ∑ k, (β m k : ℚ) * c k = 0) ↔
          ∀ (K : Type) [Field K] [CharZero K] (θ : K) (φ : K⟦X⟧), Polynomial.aeval θ mp = 0 →
            matrix_orbit_condition (j₀ : K) (((a : K) + b * θ) ^ (2 * h) / (p : K) ^ h) φ →
              (X : K⟦X⟧) ^ M ∣
                MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + φ] (bivariate_of_coeffs D c)) := by
  classical
  have h_loc_12458 : 3 * polynomial_level_bound_1 M ^ (2 * D) ≤ p := le_trans (polynomial_level_pow_bound M D hM hD) hp
  have h_le_8694 : 1 ≤ p := le_trans (Nat.succ_le_of_lt (by unfold polynomial_level_bound_1; positivity)) h_loc_12458
  have hpn : p ≠ 0 := Nat.pos_iff_ne_zero.mp h_le_8694
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast h_le_8694
  have h_lt_457 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpn
  have h_loc_1260 : ‖((a : ℂ) + b * h_mem_467) ^ (2 * h) / (p : ℂ) ^ h‖ = 1 := by
    rw [norm_div, norm_pow, norm_pow, pow_mul, hab, Complex.norm_natCast]
    exact div_self (pow_ne_zero _ (by exact_mod_cast hpn))
  refine ⟨auxiliary_integer_coefficient P M j₀ p h a b mp D 0, auxiliary_integer_coefficient P M j₀ p h a b mp D 1, ?_, ?_⟩
  · intro m hm k
    have hW := polynomial_family_coeff_bound P hPdeg h_arg_9303 M j₀ degree_budget D ((k.1 : ℕ), (k.2 : ℕ))
      (Nat.lt_succ_iff.mp k.1.isLt) (Nat.lt_succ_iff.mp k.2.isLt) m hm _ h_loc_1260
    have hR := aeval_scaled_even_power p h a b (indexed_integer_polynomial_1 P M j₀ ((k.1 : ℕ), (k.2 : ℕ)) m) m
      (auxiliary_coeff_degree_le P hPdeg M j₀ _ m) h_mem_467 h_lt_457
    obtain ⟨h0, h1⟩ := abs_remainder_constant_le mp
      (scaled_affine_power_sum p h a b (indexed_integer_polynomial_1 P M j₀ ((k.1 : ℕ), (k.2 : ℕ)) m) m) hmp h_arg_11254 h_mem_467 h_cont_15
      h_arg_6532 h_lt_798
    have h3 : (3 : ℝ) * (polynomial_level_bound_1 M : ℝ) ^ (2 * D) ≤ p := by
      exact_mod_cast h_loc_12458
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : h * m + 1 ≤ 10 * M := linear_index_bound h m M hh hm
    have hnorm : 3 * ‖Polynomial.aeval h_mem_467
        (scaled_affine_power_sum p h a b (indexed_integer_polynomial_1 P M j₀ ((k.1 : ℕ), (k.2 : ℕ)) m) m)‖ ≤
        (p : ℝ) ^ (10 * M) := by
      rw [← hR, norm_mul, norm_pow, Complex.norm_natCast]
      calc 3 * ((p : ℝ) ^ (h * m) * ‖Polynomial.aeval (((a : ℂ) + b * h_mem_467) ^ (2 * h) / (p : ℂ) ^ h)
              (indexed_integer_polynomial_1 P M j₀ ((k.1 : ℕ), (k.2 : ℕ)) m)‖)
            ≤ (p : ℝ) ^ (h * m) * (3 * (polynomial_level_bound_1 M : ℝ) ^ (2 * D)) := by
              rw [mul_left_comm]
              exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ (p : ℝ) ^ (h * m) * p := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = (p : ℝ) ^ (h * m + 1) := by ring
        _ ≤ (p : ℝ) ^ (10 * M) := pow_le_pow_right₀ hp1 parabolic_lie_automorphism_exp_of_nilpotent_ad
    exact ⟨h0.trans hnorm, h1.trans hnorm⟩
  · intro c
    constructor
    · intro hrows K _ _ θ φ hθ h_exists_154
      have h_loc_21698 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hpn
      have h_loc_2765 : (a : K) + b * θ ≠ 0 := by
        intro h0
        obtain ⟨ha, hb⟩ := quadratic_root_linear_independent mp log_height_rat_cast_le_1 θ hθ (a : ℚ) (b : ℚ) (by simpa using h0)
        have ha' : a = 0 := by exact_mod_cast ha
        have hb' : b = 0 := by exact_mod_cast hb
        have hp0 : ((p : ℕ) : ℝ) = 0 := by rw [← hab, ha', hb']; simp
        exact hpn (by exact_mod_cast hp0)
      have hu : ((a : K) + b * θ) ^ (2 * h) / (p : K) ^ h ≠ 0 :=
        div_ne_zero (pow_ne_zero _ h_loc_2765) (pow_ne_zero _ h_loc_21698)
      have complex_function_pairing := (hP K _ φ hu).mp h_exists_154
      rw [coefficient_specialization_relation P M D j₀ _ φ (fun n _ => complex_function_pairing n) c]
      intro m hm
      have hlo_102 := quadratic_auxiliary_polynomial P hPdeg j₀ mp hmp h_arg_11254 h p a b D M m c θ hθ h_loc_21698
      rw [(hrows m hm).1, (hrows m hm).2, Rat.cast_zero, zero_mul, add_zero] at hlo_102
      exact (mul_eq_zero.mp hlo_102).resolve_left (pow_ne_zero _ h_loc_21698)
    · intro szp_100 m hm
      have huc : ((a : ℂ) + b * h_mem_467) ^ (2 * h) / (p : ℂ) ^ h ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at h_loc_1260
        exact zero_ne_one h_loc_1260
      have h_exists_154 : matrix_orbit_condition (j₀ : ℂ) (((a : ℂ) + b * h_mem_467) ^ (2 * h) / (p : ℂ) ^ h)
          (PowerSeries.mk fun n => Polynomial.aeval (((a : ℂ) + b * h_mem_467) ^ (2 * h) / (p : ℂ) ^ h)
            (P n) / ((6 * (3 * n + 1).factorial : ℕ) : ℂ) ^ (100 * n)) := by
        rw [hP ℂ _ _ huc]
        intro n
        rw [PowerSeries.coeff_mk, mul_div_cancel₀]
        exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (by positivity))
      have complex_function_pairing := (hP ℂ _ _ huc).mp h_exists_154
      have hdvd := szp_100 ℂ h_mem_467 _ h_cont_15 h_exists_154
      rw [coefficient_specialization_relation P M D j₀ _ _ (fun n _ => complex_function_pairing n) c] at hdvd
      have hlo_102 := quadratic_auxiliary_polynomial P hPdeg j₀ mp hmp h_arg_11254 h p a b D M m c h_mem_467 h_cont_15 h_lt_457
      rw [hdvd m hm, mul_zero] at hlo_102
      exact quadratic_root_linear_independent mp log_height_rat_cast_le_1 h_mem_467 h_cont_15 _ _ hlo_102.symm

private theorem gaussian_prime_series_criterion (h_le_3861 : prime_j_uniqueness_up_to_inverse) (p : ℕ) (hp : p.Prime) (a b : ℤ)
    (hab : a ^ 2 + b ^ 2 = p) (Φ : ∀ (K : Type) [Field K] [CharZero K], K → K⟦X⟧ → Prop) :
    (∀ (K : Type) [Field K] [CharZero K] (u : K) (φ : K⟦X⟧), prime_j_condition p 1728 u →
        matrix_orbit_condition ((1728 : ℤ) : K) u φ → Φ K u φ) ↔
      ∀ (K : Type) [Field K] [CharZero K] (θ : K) (φ : K⟦X⟧),
        Polynomial.aeval θ (Polynomial.X ^ 2 + 1 : Polynomial ℤ) = 0 →
        matrix_orbit_condition ((1728 : ℤ) : K) (((a : K) + b * θ) ^ (2 * 2) / (p : K) ^ 2) φ →
          Φ K (((a : K) + b * θ) ^ (2 * 2) / (p : K) ^ 2) φ := by
  have h_loc_21698 : ∀ (K : Type) [Field K] [CharZero K], (p : K) ≠ 0 := fun K _ _ => by
    exact_mod_cast hp.ne_zero
  constructor
  · intro H K _ _ θ φ hθ hφ
    refine H K _ φ ⟨a, b, θ, Or.inl ⟨rfl, by simpa using hθ, hab, ?_⟩⟩ hφ
    rw [div_mul_cancel₀ _ (pow_ne_zero _ (h_loc_21698 K))]
  · intro H K _ _ u φ hu hφ
    obtain ⟨a', b', θ, hc⟩ := hu
    rcases hc with ⟨-, hθ, hab', hu⟩ | ⟨h0, -⟩
    swap
    · norm_num at h0
    have h_loc_24850 : (a : K) ^ 2 + (b : K) ^ 2 = p := by exact_mod_cast hab
    have h_loc_12216 : prime_j_condition p 1728 (((a : K) + b * θ) ^ (2 * 2) / (p : K) ^ 2) :=
      ⟨a, b, θ, Or.inl ⟨rfl, hθ, hab, by rw [div_mul_cancel₀ _ (pow_ne_zero _ (h_loc_21698 K))]⟩⟩
    have h_loc_15478 : prime_j_condition p 1728 u := ⟨a', b', θ, Or.inl ⟨rfl, hθ, hab', hu⟩⟩
    rcases h_le_3861 K p 1728 _ u hp h_loc_12216 h_loc_15478 with h | h
    · subst h
      exact H K θ φ (by simpa using hθ) hφ
    · have height_bound_prod : ((a : K) + b * θ) * ((a : K) + b * (-θ)) = p := by
        linear_combination (-(b : K) ^ 2) * hθ + h_loc_24850
      have h_loc_3347 : ((a : K) + b * θ) ^ (2 * 2) / (p : K) ^ 2 *
          (((a : K) + b * (-θ)) ^ (2 * 2) / (p : K) ^ 2) = 1 := by
        rw [div_mul_div_comm, ← mul_pow, height_bound_prod, ← pow_add]
        exact div_self (pow_ne_zero _ (h_loc_21698 K))
      have key : u = ((a : K) + b * (-θ)) ^ (2 * 2) / (p : K) ^ 2 := by
        calc u = u * (((a : K) + b * θ) ^ (2 * 2) / (p : K) ^ 2 *
              (((a : K) + b * (-θ)) ^ (2 * 2) / (p : K) ^ 2)) := by rw [h_loc_3347, mul_one]
          _ = u * (((a : K) + b * θ) ^ (2 * 2) / (p : K) ^ 2) *
              (((a : K) + b * (-θ)) ^ (2 * 2) / (p : K) ^ 2) := by ring
          _ = _ := by rw [h, one_mul]
      subst key
      exact H K (-θ) φ (by simp; linear_combination hθ) hφ

private theorem eisenstein_prime_series_criterion (h_le_3861 : prime_j_uniqueness_up_to_inverse) (p : ℕ) (hp : p.Prime) (a b : ℤ)
    (hab : a ^ 2 - a * b + b ^ 2 = p) (Φ : ∀ (K : Type) [Field K] [CharZero K], K → K⟦X⟧ → Prop) :
    (∀ (K : Type) [Field K] [CharZero K] (u : K) (φ : K⟦X⟧), prime_j_condition p 0 u →
        matrix_orbit_condition ((0 : ℤ) : K) u φ → Φ K u φ) ↔
      ∀ (K : Type) [Field K] [CharZero K] (θ : K) (φ : K⟦X⟧),
        Polynomial.aeval θ (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℤ) = 0 →
        matrix_orbit_condition ((0 : ℤ) : K) (((a : K) + b * θ) ^ (2 * 3) / (p : K) ^ 3) φ →
          Φ K (((a : K) + b * θ) ^ (2 * 3) / (p : K) ^ 3) φ := by
  have h_loc_21698 : ∀ (K : Type) [Field K] [CharZero K], (p : K) ≠ 0 := fun K _ _ => by
    exact_mod_cast hp.ne_zero
  constructor
  · intro H K _ _ θ φ hθ hφ
    refine H K _ φ ⟨a, b, θ, Or.inr ⟨rfl, by simpa using hθ, hab, ?_⟩⟩ hφ
    rw [div_mul_cancel₀ _ (pow_ne_zero _ (h_loc_21698 K))]
  · intro H K _ _ u φ hu hφ
    obtain ⟨a', b', θ, hc⟩ := hu
    rcases hc with ⟨h0, -⟩ | ⟨-, hθ, hab', hu⟩
    · norm_num at h0
    have h_loc_24850 : (a : K) ^ 2 - (a : K) * b + (b : K) ^ 2 = p := by exact_mod_cast hab
    have h_loc_12216 : prime_j_condition p 0 (((a : K) + b * θ) ^ (2 * 3) / (p : K) ^ 3) :=
      ⟨a, b, θ, Or.inr ⟨rfl, hθ, hab, by rw [div_mul_cancel₀ _ (pow_ne_zero _ (h_loc_21698 K))]⟩⟩
    have h_loc_15478 : prime_j_condition p 0 u := ⟨a', b', θ, Or.inr ⟨rfl, hθ, hab', hu⟩⟩
    rcases h_le_3861 K p 0 _ u hp h_loc_12216 h_loc_15478 with h | h
    · subst h
      exact H K θ φ (by simpa using hθ) hφ
    · have height_bound_prod : ((a : K) + b * θ) * ((a : K) + b * (-1 - θ)) = p := by
        linear_combination (-(b : K) ^ 2) * hθ + h_loc_24850
      have h_loc_3347 : ((a : K) + b * θ) ^ (2 * 3) / (p : K) ^ 3 *
          (((a : K) + b * (-1 - θ)) ^ (2 * 3) / (p : K) ^ 3) = 1 := by
        rw [div_mul_div_comm, ← mul_pow, height_bound_prod, ← pow_add]
        exact div_self (pow_ne_zero _ (h_loc_21698 K))
      have key : u = ((a : K) + b * (-1 - θ)) ^ (2 * 3) / (p : K) ^ 3 := by
        calc u = u * (((a : K) + b * θ) ^ (2 * 3) / (p : K) ^ 3 *
              (((a : K) + b * (-1 - θ)) ^ (2 * 3) / (p : K) ^ 3)) := by rw [h_loc_3347, mul_one]
          _ = u * (((a : K) + b * θ) ^ (2 * 3) / (p : K) ^ 3) *
              (((a : K) + b * (-1 - θ)) ^ (2 * 3) / (p : K) ^ 3) := by ring
          _ = _ := by rw [h, one_mul]
      subst key
      exact H K (-1 - θ) φ (by simp; linear_combination hθ) hφ

private def ramification_bound_1 (k : ℕ) : ℕ := 2 ^ 2 ^ k

private theorem weierstrass_degree_bound_eq_1 : weierstrass_degree_bound_1 = ramification_bound_1 160 := rfl

private theorem double_exponential_formula (k : ℕ) : ramification_bound_1 k = 2 ^ 2 ^ k := rfl

private theorem gaussian_quadratic_root_properties (a b : ℤ) :
    (Polynomial.X ^ 2 + 1 : Polynomial ℤ).Monic ∧
      (Polynomial.X ^ 2 + 1 : Polynomial ℤ).natDegree = 2 ∧
      (∀ r : ℚ, Polynomial.aeval r (Polynomial.X ^ 2 + 1 : Polynomial ℤ) ≠ 0) ∧
      Polynomial.aeval Complex.I (Polynomial.X ^ 2 + 1 : Polynomial ℤ) = 0 ∧
      1 / 2 ≤ |Complex.I.im| ∧ ‖Complex.I‖ = 1 ∧
      ‖(a : ℂ) + b * Complex.I‖ ^ 2 = ((a ^ 2 + b ^ 2 : ℤ) : ℝ) := by
  refine ⟨by monicity!, by compute_degree!, fun r => ?_, by simp, by simp; norm_num, by simp, ?_⟩
  · simp only [map_add, map_pow, Polynomial.aeval_X, map_one]
    positivity
  · rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring

private theorem cyclotomic_cubic_root_properties (a b : ℤ) :
    (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℤ).Monic ∧
      (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℤ).natDegree = 2 ∧
      (∀ r : ℚ, Polynomial.aeval r (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℤ) ≠ 0) ∧
      Polynomial.aeval (⟨-1 / 2, √3 / 2⟩ : ℂ)
        (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℤ) = 0 ∧
      1 / 2 ≤ |(⟨-1 / 2, √3 / 2⟩ : ℂ).im| ∧ ‖(⟨-1 / 2, √3 / 2⟩ : ℂ)‖ = 1 ∧
      ‖(a : ℂ) + b * (⟨-1 / 2, √3 / 2⟩ : ℂ)‖ ^ 2 = ((a ^ 2 - a * b + b ^ 2 : ℤ) : ℝ) := by
  have h_loc_14523 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h3 : (0 : ℝ) ≤ √3 := Real.sqrt_nonneg 3
  refine ⟨by monicity!, by compute_degree!, fun r => ?_, ?_, ?_, ?_, ?_⟩
  · simp only [map_add, map_pow, Polynomial.aeval_X, map_one]
    intro h
    nlinarith [sq_nonneg (2 * r + 1)]
  · simp only [map_add, map_pow, Polynomial.aeval_X, map_one]
    refine Complex.ext ?_ ?_
    · simp [pow_two]
      linear_combination (-1 / 4 : ℝ) * h_loc_14523
    · simp [pow_two]
      ring
  · show 1 / 2 ≤ |√3 / 2|
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_mk]
    linear_combination (1 / 4 : ℝ) * h_loc_14523
  · rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    linear_combination ((b : ℝ) ^ 2 / 4) * h_loc_14523

theorem prime_matrix_condition_28 : bivariate_modular_kernel_representation := by
  intro hAC h_le_3861 p D M hp h_loc_3150 hD hM
  have hp2 : 2 ^ 2 ^ 160 ≤ p := by
    rw [weierstrass_degree_bound_eq_1, double_exponential_formula] at h_loc_3150
    exact h_loc_3150
  obtain ⟨P₁, hP₁, h_arg_3301⟩ := hAC 1728 (Or.inr rfl)
  obtain ⟨P₀, hP₀, h_arg_4723⟩ := hAC 0 (Or.inl rfl)
  obtain ⟨α₁, β₁, hb₁, hi₁⟩ : ∃ α β : ℕ → Fin (D + 1) × Fin (D + 1) → ℤ,
      (∀ m < M, ∀ k, |(α m k : ℝ)| ≤ (p : ℝ) ^ (10 * M) ∧ |(β m k : ℝ)| ≤ (p : ℝ) ^ (10 * M)) ∧
      ∀ c : Fin (D + 1) × Fin (D + 1) → ℚ,
        ((∀ m < M, ∑ k, (α m k : ℚ) * c k = 0 ∧ ∑ k, (β m k : ℚ) * c k = 0) ↔
          ∀ (K : Type) [Field K] [CharZero K] (u : K) (φ : K⟦X⟧), prime_j_condition p 1728 u →
            matrix_orbit_condition ((1728 : ℤ) : K) u φ → (X : K⟦X⟧) ^ M ∣ MvPolynomial.aeval
              ![C ((1728 : ℤ) : K) + X, C ((1728 : ℤ) : K) + φ] (bivariate_of_coeffs D c)) := by
    by_cases hrep : ∃ a b : ℤ, a ^ 2 + b ^ 2 = p
    · obtain ⟨a, b, hab⟩ := hrep
      obtain ⟨hm1, par_101, thr_100, h_le_1907, h_loc_9908, h_loc_20933, h_le_2842⟩ := gaussian_quadratic_root_properties a b
      obtain ⟨α, β, noe_100, hiff⟩ := bounded_j_auxiliary_estimate P₁ (fun n => ((hP₁ n).1)) (fun n i => (hP₁ n).2 i)
        1728 (by norm_num) h_arg_3301 _ hm1 par_101 thr_100 _ h_le_1907 h_loc_9908 h_loc_20933 2 (by norm_num) p hp2 a b
        (h_le_2842.trans (by exact_mod_cast hab)) D M hD hM
      refine ⟨α, β, noe_100, fun c => (hiff c).trans ?_⟩
      exact (gaussian_prime_series_criterion h_le_3861 p hp a b hab (fun K _ _ _ φ => (X : K⟦X⟧) ^ M ∣
        MvPolynomial.aeval ![C ((1728 : ℤ) : K) + X, C ((1728 : ℤ) : K) + φ]
          (bivariate_of_coeffs D c))).symm
    · refine ⟨0, 0, fun m _ k => by simp, fun c => ?_⟩
      simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, and_self,
        implies_true, true_iff]
      intro K _ _ u φ hu
      exfalso
      obtain ⟨a, b, θ, h | h⟩ := hu
      · exact hrep ⟨a, b, h.2.2.1⟩
      · exact absurd h.1 (by norm_num)
  obtain ⟨α₀, β₀, hb₀, hi₀⟩ : ∃ α β : ℕ → Fin (D + 1) × Fin (D + 1) → ℤ,
      (∀ m < M, ∀ k, |(α m k : ℝ)| ≤ (p : ℝ) ^ (10 * M) ∧ |(β m k : ℝ)| ≤ (p : ℝ) ^ (10 * M)) ∧
      ∀ c : Fin (D + 1) × Fin (D + 1) → ℚ,
        ((∀ m < M, ∑ k, (α m k : ℚ) * c k = 0 ∧ ∑ k, (β m k : ℚ) * c k = 0) ↔
          ∀ (K : Type) [Field K] [CharZero K] (u : K) (φ : K⟦X⟧), prime_j_condition p 0 u →
            matrix_orbit_condition ((0 : ℤ) : K) u φ → (X : K⟦X⟧) ^ M ∣ MvPolynomial.aeval
              ![C ((0 : ℤ) : K) + X, C ((0 : ℤ) : K) + φ] (bivariate_of_coeffs D c)) := by
    by_cases hrep : ∃ a b : ℤ, a ^ 2 - a * b + b ^ 2 = p
    · obtain ⟨a, b, hab⟩ := hrep
      obtain ⟨hm1, par_101, thr_100, h_le_1907, h_loc_9908, h_loc_20933, h_le_2842⟩ := cyclotomic_cubic_root_properties a b
      obtain ⟨α, β, noe_100, hiff⟩ := bounded_j_auxiliary_estimate P₀ (fun n => ((hP₀ n).1)) (fun n i => (hP₀ n).2 i)
        0 (by norm_num) h_arg_4723 _ hm1 par_101 thr_100 _ h_le_1907 h_loc_9908 h_loc_20933 3 (by norm_num) p hp2 a b
        (h_le_2842.trans (by exact_mod_cast hab)) D M hD hM
      refine ⟨α, β, noe_100, fun c => (hiff c).trans ?_⟩
      exact (eisenstein_prime_series_criterion h_le_3861 p hp a b hab (fun K _ _ _ φ => (X : K⟦X⟧) ^ M ∣
        MvPolynomial.aeval ![C ((0 : ℤ) : K) + X, C ((0 : ℤ) : K) + φ]
          (bivariate_of_coeffs D c))).symm
    · refine ⟨0, 0, fun m _ k => by simp, fun c => ?_⟩
      simp only [Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, and_self,
        implies_true, true_iff]
      intro K _ _ u φ hu
      exfalso
      obtain ⟨a, b, θ, h | h⟩ := hu
      · exact absurd h.1 (by norm_num)
      · exact hrep ⟨a, b, h.2.2.1⟩
  let e : (Fin 2 × Fin M) × Fin 2 ≃ Fin (4 * M) :=
    ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv).trans
      (finCongr (by ring))
  let row : (Fin 2 × Fin M) × Fin 2 → Fin (D + 1) × Fin (D + 1) → ℤ := fun x =>
    if x.1.1 = 0 then (if x.2 = 0 then α₁ x.1.2 else β₁ x.1.2)
    else (if x.2 = 0 then α₀ x.1.2 else β₀ x.1.2)
  refine ⟨Matrix.of fun i k => row (e.symm i) k, ?_, fun c => ?_⟩
  · intro i k
    have h1 := hb₁ _ (e.symm i).1.2.isLt k
    have h0 := hb₀ _ (e.symm i).1.2.isLt k
    simp only [Matrix.of_apply, row]
    split_ifs
    · exact h1.1
    · exact h1.2
    · exact h0.1
    · exact h0.2
  · have hrows : (Matrix.of fun i k => row (e.symm i) k).map (Int.cast : ℤ → ℚ) *ᵥ c = 0 ↔
        ∀ x, ∑ k, (row x k : ℚ) * c k = 0 := by
      rw [funext_iff, ← e.forall_congr_right]
      simp [Matrix.mulVec, dotProduct]
    rw [hrows]
    simp only [Prod.forall, Fin.forall_fin_two, row]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
    have hsplit : bivariate_modular_condition p M (bivariate_of_coeffs D c) ↔
        (∀ (K : Type) [Field K] [CharZero K] (u : K) (φ : K⟦X⟧), prime_j_condition p 1728 u →
            matrix_orbit_condition ((1728 : ℤ) : K) u φ → (X : K⟦X⟧) ^ M ∣ MvPolynomial.aeval
              ![C ((1728 : ℤ) : K) + X, C ((1728 : ℤ) : K) + φ] (bivariate_of_coeffs D c)) ∧
        (∀ (K : Type) [Field K] [CharZero K] (u : K) (φ : K⟦X⟧), prime_j_condition p 0 u →
            matrix_orbit_condition ((0 : ℤ) : K) u φ → (X : K⟦X⟧) ^ M ∣ MvPolynomial.aeval
              ![C ((0 : ℤ) : K) + X, C ((0 : ℤ) : K) + φ] (bivariate_of_coeffs D c)) := by
      constructor
      · intro hV
        exact ⟨fun K _ _ u φ => hV K 1728 u φ, fun K _ _ u φ => hV K 0 u φ⟩
      · rintro ⟨h1, h0⟩ K _ _ j₀ u φ hu
        have hj : j₀ = 1728 ∨ j₀ = 0 := by
          obtain ⟨a, b, θ, h | h⟩ := hu
          · exact Or.inl h.1
          · exact Or.inr h.1
        rcases hj with rfl | rfl
        · exact h1 K u φ hu
        · exact h0 K u φ hu
    rw [hsplit, ← hi₁ c, ← hi₀ c]
    constructor
    · rintro ⟨h1, h0⟩
      exact ⟨fun m hm => ⟨(h1 ⟨m, hm⟩).1, (h1 ⟨m, hm⟩).2⟩,
        fun m hm => ⟨(h0 ⟨m, hm⟩).1, (h0 ⟨m, hm⟩).2⟩⟩
    · rintro ⟨h1, h0⟩
      exact ⟨fun m => h1 m m.isLt, fun m => h0 m m.isLt⟩

end Corollaries_1
