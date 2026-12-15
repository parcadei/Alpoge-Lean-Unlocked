module
public import P.AlgebraicRelationOfCofiniteSpecializat_M84902
public import P.CombinedArithmeticConditions_M53852
public import P.ExistsModularBoundInBall_M14001
import all P.ExistsModularBoundInBall_M14001
import all P.WeightedDoubleExpSumLe_M48041

@[expose] public section

namespace PrimeValuations.E
open Corollaries_1 hiding prime_residue_space_2 modular_expansion_condition_1 residue_character_sum residue_kernel_1 modular_pair_value residue_theta_value residue_component_value residue_kernel modular_kernel
  residue_integer_value two_variable_modular_kernel paired_residue_value residue_pair_coefficient local_bivariate_series transform_residue_function polynomial_coefficient_product matrix_residue_weight_1 PrimeKernelExpansionData
open UpperHalfPlane Matrix Real Function.Periodic Filter Topology Asymptotics
open scoped MatrixGroups Manifold ModularForm

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : prime_residue_space_2 p} {F : PairedCoordinateIndices p → residue_ring_mod_nat p → ℍ → ℂ} {ψ : PairedCoordinateIndices p}
  {A r n : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → prime_complex_subring p}
  {m : PairedCoordinateIndices p → Fin r → Fin r → prime_complex_subring p} {R : PairedCoordinateIndices p → ℍ → ℍ → ℂ}

open Finset
open scoped Classical

noncomputable def factorial_mem_prime_of_log_norm_bound (τ w : ℍ) (x : ℕ × ℕ × ℕ) : ℝ := log⁺ ‖modular_discriminant τ - modular_discriminant (ofComplex ((x.1 * (w : ℂ) + x.2.1) / x.2.2))‖
def wit_100 (w : ℍ) : Prop := w ∈ ModularGroup.fd ∧ w.im ≤ 2
variable {τ w : ℍ}

theorem triple_sum_le_divisor_sum_mul_log (hτ : wit_100 τ) (h : wit_100 w) {k : ℕ} (val_151 : 1 ≤ k) :
    ∑ x ∈ triple_indices k, factorial_mem_prime_of_log_norm_bound τ w x ≤ 10 ^ 5 * (ArithmeticFunction.sigma 1 k * log (2 * k)) := by
  obtain ⟨hw, exists_norm_reduction⟩ := h
  have blo_104 := combined_arithmetic_conditions.1; have hS := combined_arithmetic_conditions.2.2.1; have hH := real_logarithmic_bound
  have exists_ad_nilpotent_eigenvector_of_row_pairings := hH k val_151 w hw exists_norm_reduction (fun x => ofComplex ((x.1 * (w : ℂ) + x.2.1) / x.2.2)) (by
    intro x hx
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hx
    have ha : 0 < x.1 := Nat.pos_of_ne_zero fun h => by rw [h] at h1; omega
    have hd : 0 < x.2.2 := by omega
    have has_fderiv_at_im_of_has_deriv_at : 0 < ((x.1 * (w : ℂ) + x.2.1) / x.2.2).im := by
      have := w.im_pos
      simp only [Complex.div_natCast_im, Complex.add_im, Complex.mul_im, Complex.natCast_re,
        coe_im, Complex.natCast_im, zero_mul, add_zero]
      positivity
    rw [ofComplex_apply_of_im_pos has_fderiv_at_im_of_has_deriv_at])
  have hx : ∀ x ∈ triple_indices k,
      log⁺ ‖modular_discriminant τ - modular_discriminant (ofComplex ((x.1 * (w : ℂ) + x.2.1) / x.2.2))‖ ≤
        (log⁺ ‖modular_discriminant τ‖ + 101) + 7 * modular_height_1 (ofComplex ((x.1 * (w : ℂ) + x.2.1) / x.2.2)) := by
    intro x _
    have h1 := Real.posLog_norm_add_le (modular_discriminant τ)
      (-modular_discriminant (ofComplex ((x.1 * (w : ℂ) + x.2.1) / x.2.2)))
    rw [norm_neg, ← sub_eq_add_neg] at h1
    linarith [log_discriminant_bound blo_104 hS (ofComplex ((x.1 * (w : ℂ) + x.2.1) / x.2.2)),
      Real.log_two_lt_d9]
  have hsum := Finset.sum_le_sum hx
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum
  have c1 : (#(triple_indices k) : ℝ) ≤ ArithmeticFunction.sigma 1 k := by
    refine Nat.cast_le.2 ((card_le_card_of_injOn (t := k.divisors.sigma range) (fun x => ⟨x.2.2, x.2.1⟩) (fun x a =>
      mem_sigma.2 ⟨Nat.mem_divisors.2 ⟨Dvd.intro_left _ (mem_filter.1 a).2.1, by omega⟩, mem_range.2 (mem_filter.1 a).2.2⟩)
      fun ⟨a, b, d⟩ u ⟨a', b', d'⟩ v e => ?_).trans_eq (by simp [ArithmeticFunction.sigma_one_apply]))
    cases e
    rw [show a = a' from Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt (mem_filter.1 u).2.2)
      ((mem_filter.1 u).2.1.trans (mem_filter.1 v).2.1.symm)]
  have c2 : 1 / 2 ≤ log (2 * k) := le_trans (by linarith [log_two_gt_d9]) (log_le_log two_pos
    (le_mul_of_one_le_right two_pos.le (Nat.one_le_cast.2 val_151)))
  have curve_point_vanishing_of_fiber_hypotheses : log⁺ ‖modular_discriminant τ‖ + 101 ≤ 217 := by nlinarith [(abs_le.1 (hS τ hτ.1)).2, pi_le_four, pi_pos, hτ.2]
  unfold factorial_mem_prime_of_log_norm_bound
  linarith [mul_le_mul c1 curve_point_vanishing_of_fiber_hypotheses (add_nonneg posLog_nonneg (by norm_num)) (Nat.cast_nonneg _),
    mul_le_mul_of_nonneg_left c2 (Nat.cast_nonneg (ArithmeticFunction.sigma 1 k)),
    (Nat.cast_nonneg (ArithmeticFunction.sigma 1 k) : (0 : ℝ) ≤ _)]

theorem weighted_divisor_sum_bound {b : ℝ} (hb : 1 ≤ b) (M : ℕ) : ∑ k ∈ Icc 1 M, exp (-(k : ℝ) / b) *
    (10 ^ 5 * (ArithmeticFunction.sigma 1 k * log (2 * k))) ≤ 10 ^ 5 * (20 * b ^ 2 * log (2 * b)) := by
  have h2 := hecke_group_bound b hb (M + 1)
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.add_one_pos M), Ico_add_one_right_eq_Icc] at h2
  simp only [ArithmeticFunction.map_zero, Nat.cast_zero, zero_mul, zero_add] at h2
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left h2 (by norm_num))
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem prime_log_norm_bound (hτ : wit_100 τ) (h : wit_100 w) {b : ℝ} (hb : 1 ≤ b) (M : ℕ) :
    ∑ k ∈ Icc 1 M, exp (-(k : ℝ) / b) * ∑ x ∈ triple_indices k, factorial_mem_prime_of_log_norm_bound τ w x ≤ 10 ^ 5 * (20 * b ^ 2 * log (2 * b)) :=
  (sum_le_sum fun _ a => mul_le_mul_of_nonneg_left (triple_sum_le_divisor_sum_mul_log hτ h (mem_Icc.1 a).1) (exp_pos _).le).trans (weighted_divisor_sum_bound hb M)

theorem exists_factorial_clear_denominator (x) : 0 ≤ factorial_mem_prime_of_log_norm_bound τ w x := posLog_nonneg

theorem projected_roots_condition (hτ : wit_100 τ) (h : wit_100 w) (hL : 1 ≤ log p) {b : ℝ} (hb : 1 ≤ b) (M : ℕ) :
    ∑ k ∈ Icc 1 M, (if p ∣ k then exp (-(k : ℝ) / (p * b)) * ∑ x ∈ triple_indices k, factorial_mem_prime_of_log_norm_bound τ w x else 0) ≤
      2 * p * (3 * log p) * (10 ^ 5 * (20 * b ^ 2 * log (2 * b))) := by
  have hp := (Fact.out : p.Prime)
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 hp.pos
  refine (sum_over_divisible_le_sum_multiples hp.pos M fun k => mul_nonneg (exp_pos _).le (sum_nonneg fun x _ => exists_factorial_clear_denominator x)).trans
    (((sum_le_sum fun k a => ?_).trans_eq (mul_sum _ _ _).symm).trans (mul_le_mul_of_nonneg_left (weighted_divisor_sum_bound hb M) (by positivity)))
  have shifted_commutator_sandwich_eq_zero := (mem_Icc.1 a).1
  have c1 : ArithmeticFunction.sigma 1 (p * k) ≤ 2 * p * ArithmeticFunction.sigma 1 k := by
    simp only [ArithmeticFunction.sigma_one_apply]
    rw [Nat.divisors_mul, mul_def]
    refine (sum_image_le_of_nonneg fun _ _ => Nat.zero_le _).trans ?_
    rw [sum_product, ← sum_mul_sum, hp.sum_divisors]
    exact Nat.mul_le_mul_right _ (by have := hp.pos; omega)
  have c2 : 1 / 2 ≤ log (2 * k) := le_trans (by linarith [log_two_gt_d9]) (log_le_log two_pos
    (le_mul_of_one_le_right two_pos.le (Nat.one_le_cast.2 shifted_commutator_sandwich_eq_zero)))
  have curve_point_vanishing_of_fiber_hypotheses : log (2 * (p * k : ℕ)) ≤ 3 * log p * log (2 * k) := by
    rw [Nat.cast_mul, mul_left_comm, log_mul p0.ne' (by positivity)]; nlinarith
  rw [show -((p * k : ℕ) : ℝ) / (p * b) = -k / b by push_cast; field_simp, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ((triple_sum_le_divisor_sum_mul_log hτ h (Nat.mul_pos hp.pos shifted_commutator_sandwich_eq_zero)).trans ((mul_le_mul_of_nonneg_left (mul_le_mul
    (Nat.cast_le.2 c1) curve_point_vanishing_of_fiber_hypotheses (by exact_mod_cast log_natCast_nonneg (2 * (p * k))) (Nat.cast_nonneg _)) (by norm_num)).trans_eq
    (by push_cast; ring))) (exp_pos _).le

theorem weighted_sum_dvd_triples_le (hτ : wit_100 τ) (h : wit_100 w) (M : ℕ) : ∑ k ∈ Icc 1 M, exp (-(k : ℝ) / p ^ 2) *
    ∑ x ∈ triple_indices k with p ∣ x.1 ∧ p ∣ x.2.1 ∧ p ∣ x.2.2, factorial_mem_prime_of_log_norm_bound τ w x ≤ 10 ^ 5 * 20 := by
  have hp := (Fact.out : p.Prime).pos
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  refine le_trans (sum_le_sum fun k _ => ?_) ((sum_over_divisible_le_sum_multiples (pow_pos hp 2) M (g := fun k => exp (-(k : ℝ) / p ^ 2) *
    ∑ x ∈ triple_indices k with p ∣ x.1 ∧ p ∣ x.2.1 ∧ p ∣ x.2.2, factorial_mem_prime_of_log_norm_bound τ w x) fun k => mul_nonneg (exp_pos _).le
    (sum_nonneg fun x _ => exists_factorial_clear_denominator x)).trans ((sum_le_sum fun k hk => ?_).trans ((prime_log_norm_bound hτ h le_rfl M).trans
    (by rw [mul_one (2 : ℝ)]; linarith [log_two_lt_d9]))))
  · split_ifs with e
    · rfl
    · rw [filter_false_of_mem fun x a (b : _ ∧ _ ∧ _) => e (by rw [← (mem_filter.1 a).2.1, sq]; exact mul_dvd_mul b.1 b.2.2),
        sum_empty, mul_zero]
  · rw [show -((p ^ 2 * k : ℕ) : ℝ) / p ^ 2 = -k / 1 by push_cast; field_simp]
    refine mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (t := (triple_indices k).image fun x =>
      (p * x.1, p * x.2.1, p * x.2.2)) ?_ fun x _ _ => exists_factorial_clear_denominator x).trans ((sum_image_le_of_nonneg fun x _ => exists_factorial_clear_denominator x).trans_eq
      (sum_congr rfl fun x _ => ?_))) (exp_pos _).le
    · rintro ⟨a, b, d⟩ u
      simp only [triple_indices, mem_filter] at u
      obtain ⟨⟨-, u, v⟩, ⟨a, rfl⟩, ⟨b, rfl⟩, d, rfl⟩ := u
      obtain rfl : a * d = k := Nat.eq_of_mul_eq_mul_left (pow_pos hp 2) (by rw [← u]; ring)
      have := Nat.lt_of_mul_lt_mul_left v
      have := Nat.le_mul_of_pos_right a (Nat.zero_lt_of_lt this)
      have := Nat.le_mul_of_pos_left d (Nat.pos_of_mul_pos_right (mem_Icc.1 hk).1)
      exact mem_image.2 ⟨(a, b, d), by simp [triple_indices]; omega, rfl⟩
    · simp only [factorial_mem_prime_of_log_norm_bound, Nat.cast_mul, mul_assoc, ← mul_add, mul_div_mul_left _ _ p0]

theorem modular_family_discriminant_bound (hp : 37 ≤ p) (f : SL(2, ZMod p) → ℍ → ℂ) (a : ℕ) (h1 : ∀ g, MDiff (fun z => f g z * ModularForm.discriminant z ^ a) ∧
      IsBoundedAtImInfty fun z => f g z * ModularForm.discriminant z ^ a)
    (h2 : ∀ g (γ : SL(2, ℤ)) z, f g (γ • z) = f (g * SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) z) : ∃ w, wit_100 w ∧ ∀ z,
      Fintype.card SL(2, ZMod p) * log⁺ ‖f 1 z‖ ≤
        log⁺ ‖∏ g, f g w‖ + Fintype.card SL(2, ZMod p) * (a * (10 ^ 16 * (log⁺ ‖modular_discriminant z‖ + log p ^ 3))) := by
  have hp' : (37 : ℝ) ≤ p := by exact_mod_cast hp
  have hL : 1 ≤ log (p : ℝ) ^ 3 := one_le_pow₀ (by rw [le_log_iff_exp_le (by linarith)]; linarith [exp_one_lt_d9])
  have hnorm : ∀ g (z : ℍ), Corollaries_1.truncated_series_seminorm (6 * a : ℕ) (fun z => f g z * ModularForm.discriminant z ^ a) z =
      ‖f g z‖ * (‖ModularForm.discriminant z‖ * z.im ^ 6) ^ a := fun φ z => by
    rw [Corollaries_1.truncated_series_seminorm, rpow_natCast, norm_mul, norm_pow, mul_pow, pow_mul, mul_assoc]
  obtain ⟨w, hw, hb⟩ := finite_differential_bound _ _ _ (6 * a : ℕ) ((p : ℝ) ^ 160) _ (fun g => (h1 g).1) (fun g => (h1 g).2)
    (Nat.cast_nonneg _) (one_le_pow₀ (by linarith)) (Nat.ceil_pos.2 (by
      have := log_pos (one_lt_pow₀ (show (1 : ℝ) < p by linarith) (n := 160) (by norm_num))
      positivity)) (fun g γ z => by rw [hnorm, hnorm, discriminant_norm_invariant, h2]) (exists_congruent_lifts prime_matrix_identity hp)
  obtain ⟨hw0, hw1, exists_norm_reduction⟩ := ball_subset_fundamental_domain hw
  refine ⟨w, ⟨hw0, exists_norm_reduction⟩, fun z => ?_⟩
  obtain ⟨γ, hτ⟩ := ModularGroup.exists_smul_mem_fd z
  rw [← inv_mul_cancel (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ), ← h2, ← modular_discriminant_smul γ z]
  generalize γ • z = τ₂ at hτ
  generalize (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)⁻¹ = g
  have h1 := hb g τ₂
  have h3 := logarithmic_level_bound hp (Nat.cast_nonneg (6 * a))
  simp only [hnorm] at h1
  rw [prod_mul_distrib, prod_const, card_univ, ← norm_prod] at h1
  have h_le_2898 : 0 ≤ log⁺ ‖modular_discriminant τ₂‖ := posLog_nonneg
  rcases le_total ‖f g τ₂‖ 1 with h0 | h0
  · rw [(posLog_eq_zero_iff _).2 (by rwa [abs_norm]), mul_zero]
    exact add_nonneg posLog_nonneg (by positivity)
  rw [posLog_eq_log (by rwa [abs_norm])]
  generalize Corollaries_1.coefficient_growth_factor _ _ _ _ = E at h1 h3
  generalize Fintype.card SL(2, ZMod p) = G at h1
  have hy : 1 / 2 ≤ τ₂.im := by
    nlinarith [ModularGroup.three_le_four_mul_im_sq_of_mem_fd hτ, τ₂.im_pos]
  have height_linear_forms_le : ‖ModularForm.discriminant w‖ * w.im ^ 6 ≤ exp 255 := by
    have h2 : exp (-2 * π * w.im) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
    calc _ ≤ (4 * 1 * 2 ^ 6 : ℝ) := by
          gcongr
          exact (discriminant_norm_le_exp w (by linarith)).trans (by gcongr)
      _ ≤ exp 255 := by linarith [Real.add_one_le_exp 255]
  have hei_109 : exp (-2 * π * τ₂.im - 3 + 6 * log τ₂.im) ≤
      ‖ModularForm.discriminant τ₂‖ * τ₂.im ^ 6 := by
    rw [Real.exp_add, show 6 * log τ₂.im = log (τ₂.im ^ 6) by rw [Real.log_pow]; norm_num,
      Real.exp_log (pow_pos τ₂.im_pos 6), Real.exp_sub]
    gcongr
    refine le_trans ?_ (discriminant_norm_lower_bound_1 τ₂ hy)
    gcongr
    linarith [Real.add_one_le_exp 3]
  have h4 : |log τ₂.im| ≤ log τ₂.im + 2 := by
    have h5 := Real.log_le_log (by norm_num) hy
    rw [one_div, Real.log_inv] at h5
    exact abs_le.2 ⟨by linarith [Real.log_two_lt_d9], by linarith⟩
  have h5 := (abs_le.1 (combined_arithmetic_conditions.2.2.1 τ₂ hτ)).1
  have abv_100 : (exp (log ‖f g τ₂‖) * exp (-2 * π * τ₂.im - 3 + 6 * log τ₂.im) ^ a) ^ G ≤
      exp (log⁺ ‖∏ g, f g w‖) * (exp 255 ^ a) ^ G * exp (G * ((6 * a : ℕ) * |log τ₂.im| + E)) := by
    rw [exp_log (one_pos.trans_le h0)]
    refine le_trans (by gcongr) (h1.trans ?_)
    gcongr
    exact (le_exp_log _).trans (exp_le_exp.2 (le_max_right _ _))
  simp only [← exp_nat_mul, ← exp_add, exp_le_exp] at abv_100
  push_cast at h3 abv_100
  have q : (0 : ℝ) ≤ G * a := by positivity
  linarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg G), mul_le_mul_of_nonneg_left h4 q, mul_le_mul_of_nonneg_left h5 q,
    mul_le_mul_of_nonneg_left hL q, mul_nonneg q h_le_2898]

end PrimeValuations.E
