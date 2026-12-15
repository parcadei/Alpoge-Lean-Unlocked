import P.AbsoluteValueOfGaloisModel_M25305

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.bounded_directional_polynomial_tests
open Polynomial NumberField IsDedekindDomain NumberFieldPolynomials_7.dedekind_domain_field_condition_2

namespace rational_matrix_estimate

section ideal_growth_bound
variable {L : Type} [Field L] [NumberField L]

theorem valuation_exponent_mul (w : HeightOneSpectrum (𝓞 L)) {y z : L} (hy : y ≠ 0) (hz : z ≠ 0) :
    IntegralPolynomialModel.submodule_exponent w (y * z) = IntegralPolynomialModel.submodule_exponent w y + IntegralPolynomialModel.submodule_exponent w z := by
  unfold IntegralPolynomialModel.submodule_exponent
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hy) ((Valuation.ne_zero_iff _).2 hz)]
  ring

theorem submodule_exponent_pos {w : HeightOneSpectrum (𝓞 L)} {q : ℕ} (hq : IntegralPolynomialModel.height_one_prime_extension_condition w q) :
    0 < IntegralPolynomialModel.submodule_exponent w (q : L) := by
  have hlt : w.valuation L (q : L) < 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L) q, HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact hq.2
  have eva_108 : w.valuation L (q : L) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 hq.1.ne_zero)
  have h := (WithZero.log_lt_log eva_108 one_ne_zero).2 hlt
  rw [WithZero.log_one] at h
  unfold IntegralPolynomialModel.submodule_exponent
  omega

theorem local_valuation_weight_prime_mul {w : HeightOneSpectrum (𝓞 L)} {q : ℕ} (hq : IntegralPolynomialModel.height_one_prime_extension_condition w q) {y : L}
    (hy : y ≠ 0) :
    IntegralPolynomialModel.local_valuation_weight w q ((q : L) * y) = 1 + IntegralPolynomialModel.local_valuation_weight w q y := by
  have tan_101 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hq.1.ne_zero
  have h : (0 : ℝ) < IntegralPolynomialModel.submodule_exponent w (q : L) := by exact_mod_cast submodule_exponent_pos hq
  unfold IntegralPolynomialModel.local_valuation_weight
  rw [valuation_exponent_mul w tan_101 hy]
  push_cast
  field_simp

theorem local_valuation_weight_eq_zero_of_unit {w : HeightOneSpectrum (𝓞 L)} (q : ℕ) {y : L} (h : w.valuation L y = 1) :
    IntegralPolynomialModel.local_valuation_weight w q y = 0 := by
  simp [IntegralPolynomialModel.local_valuation_weight, IntegralPolynomialModel.submodule_exponent, h]

theorem local_value_eq_zero {w : HeightOneSpectrum (𝓞 L)} (q : ℕ) {y : L} (h₀ : w.valuation L y = 1)
    (h₁ : w.valuation L (1 - y) = 1) : IntegralPolynomialModel.local_value (IntegralPolynomialModel.local_valuation_weight w q) y = 0 :=
        by
  simp [IntegralPolynomialModel.local_value, local_valuation_weight_eq_zero_of_unit q h₀, local_valuation_weight_eq_zero_of_unit q h₁]

theorem valuation_extension_lt_one {F : Type} [Field F] [NumberField F] (ψ : F →ₐ[ℚ] L)
    (P : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 L)) (hP : ∀ y, P.valuation F y < 1 ↔ w.valuation L (ψ y) < 1) {y : F}
    (hy : P.valuation F y = 1) : w.valuation L (ψ y) = 1 := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
  have h₁ : 1 ≤ w.valuation L (ψ y) := not_lt.1 fun h => (hP y).2 h |>.ne hy
  have h₂ : 1 ≤ w.valuation L (ψ y⁻¹) :=
      not_lt.1 fun h => (hP y⁻¹).2 h |>.ne (by rw [map_inv₀, hy, inv_one])
  have h₃ : w.valuation L (ψ y) * w.valuation L (ψ y⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hy0, map_one, map_one]
  exact le_antisymm (h₃ ▸ le_mul_of_one_le_right' h₂) h₁

end ideal_growth_bound

theorem finite_place_weight_nonneg_1 {F : Type} [Field F] [NumberField F] (P : HeightOneSpectrum (𝓞 F)) (q : ℕ)
    (x₀ : F) :
    0 ≤ finite_place_element_weight P q x₀ := by
  unfold finite_place_element_weight
  split_ifs
  · have h : (1 : ℝ) / (IntegralPolynomialModel.submodule_exponent P (q : F) : ℝ) ≤ 1 := by
      rcases le_or_gt (IntegralPolynomialModel.submodule_exponent P (q : F)) 0 with h | h
      · exact (div_nonpos_of_nonneg_of_nonpos zero_le_one (by exact_mod_cast h)).trans zero_le_one
      · rw [div_le_one (by exact_mod_cast h)]
        exact_mod_cast h
    linarith
  · exact zero_le_one

section Padic
variable {q : ℕ} [Fact q.Prime]

theorem padic_norm_le_one {t : ℚ} (ht : 0 ≤ padicValRat q t) : padicNorm q t ≤ 1 := by
  rcases eq_or_ne t 0 with rfl | h
  · simp
  · rw [padicNorm.eq_zpow_of_nonzero h]
    exact zpow_le_one_of_nonpos₀ (by exact_mod_cast (Fact.out : q.Prime).one_lt.le)
        (neg_nonpos.2 ht)

theorem padic_norm_prime_mul_lt_one {t : ℚ} (ht : 0 ≤ padicValRat q t) :
    padicNorm q (q * t) < 1 := by
  rw [padicNorm.mul, padicNorm.padicNorm_p_of_prime]
  have h₁ := padic_norm_le_one (q := q) ht
  have h₂ : (q : ℚ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : q.Prime).one_lt)
  exact (mul_le_of_le_one_right (inv_nonneg.2 (Nat.cast_nonneg q)) h₁).trans_lt h₂

end Padic

theorem extended_substitution_sum_smul {d s : ℕ} (t : Fin d → ℚ) (c : Fin s → ℚ) (v : Matrix (Fin s) (Fin d) ℚ)
    (f : MvPolynomial (Fin d) ℚ) : extended_substitution t (fun l => ∑ b, c b * v b l) f = ∑ b,
        c b * extended_substitution t (v b) f := by
  unfold extended_substitution
  simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem extended_substitution_smul {d : ℕ} (t u : Fin d → ℚ) (r : ℚ) (f : MvPolynomial (Fin d) ℚ) :
    extended_substitution t (r • u) f = r * extended_substitution t u f := by
  unfold extended_substitution
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem weighted_substitution_identity {d s : ℕ} {ι : Type} (t : Fin d → ℚ) (C' : Matrix (Fin s) (Fin s) ℚ)
    (v : Matrix (Fin s) (Fin d) ℚ) (x : ι → ℚ) (V : Matrix (Fin s) ι ℚ)
    (f : MvPolynomial (Fin d) ℚ) (l : ι)
    (hl : ∀ b, V b l / x l = extended_substitution t (v b) f) (a : Fin s) :
    extended_substitution t ((C' * v) a) f = (C' * V) a l / x l := by
  have h : (C' * v) a = fun j => ∑ b, C' a b * v b j := funext fun j => Matrix.mul_apply
  rw [h, extended_substitution_sum_smul]
  simp only [Matrix.mul_apply, Finset.sum_div, mul_div_assoc, hl]

end rational_matrix_estimate

open rational_matrix_estimate in
theorem rational_matrix_bound_1 : rational_matrix_estimate := by
  intro h_loc_16342 special_linear h_loc_10984 h_loc_14536 derivation_mem_2 F L ι _ _ _ _ d s e x₀ v x V ψ P w q C hG hw hdi_100 hP dif_105 hC hrows
  obtain ⟨hd, hx0, hx1, -, h_exists_154, hsym⟩ := hG
  rcases s with _ | n
  · simp [IntegralPolynomialModel.local_valuation_weight, IntegralPolynomialModel.submodule_exponent]
  have : Fact q.Prime := ⟨hw.1⟩
  obtain ⟨C', a₀, h_arg_134, ⟨c, hc, nonvanishing_on_closed_ball_of_frequently⟩, hint⟩ := h_loc_16342 ι n q x V C hw.1 hrows
  have h_loc_8665 : (embedding_evaluation_matrix x₀ ψ (C * v)).det = (embedding_evaluation_matrix x₀ ψ (C' * v)).det := by
    rw [h_loc_10984, h_loc_10984, h_arg_134]
  have lie_103 : (embedding_evaluation_matrix x₀ ψ (C' * v)).det ≠ 0 := by
    rw [h_loc_10984, h_arg_134]
    exact mul_ne_zero (Rat.cast_ne_zero.2 hC) dif_105
  have hsum : ∑ a, ∑ a', (if a = a₀ then finite_place_element_weight (P a') q x₀ else 0) = ∑ a',
      finite_place_element_weight (P a') q x₀ := by
    rw [Finset.sum_comm]
    simp
  rw [h_loc_8665, Finset.sum_sub_distrib, ← hsum]
  refine derivation_mem_2 L w q (n + 1) _
      (fun a' => IntegralPolynomialModel.local_value (IntegralPolynomialModel.local_valuation_weight w q) (ψ a' x₀))
    (fun a a' => if a = a₀ then finite_place_element_weight (P a') q x₀ else 0) hw
    (fun a a' => by split_ifs; exacts [finite_place_weight_nonneg_1 _ _ _, le_rfl]) ?_ lie_103
  intro a a' eva_108
  simp only [embedding_evaluation_matrix, Matrix.of_apply] at eva_108 ⊢
  have h_le_7000 : dedekind_domain_field_condition_2.finsum_over_fiber_eq_base_add_ite x₀ ((C' * v) a) ≠ 0 := fun h => eva_108 (by rw [h, map_zero])
  have height_bihomogeneous_le : (C' * v) a = fun j => ∑ b, C' a b * v b j := funext fun j => Matrix.mul_apply
  split_ifs with ha
  ·
    rw [← ha] at nonvanishing_on_closed_ball_of_frequently
    have h_loc_10026 : dedekind_domain_field_condition_2.finsum_over_fiber_eq_base_add_ite x₀ (0 : Fin d → ℚ) = 0 := by simpa using special_linear F d x₀ 1 0 0
    have exists_bounded_automorphy_factor_1 : dedekind_domain_field_condition_2.finsum_over_fiber_eq_base_add_ite x₀ ((q : ℚ) • (C' * v) a) = (q : F) * dedekind_domain_field_condition_2.finsum_over_fiber_eq_base_add_ite x₀ ((C' * v) a) := by
      simpa [h_loc_10026] using special_linear F d x₀ q ((C' * v) a) 0
    have hψ : ψ a' (dedekind_domain_field_condition_2.finsum_over_fiber_eq_base_add_ite x₀ ((q : ℚ) • (C' * v) a)) = (q : L) * ψ a' (dedekind_domain_field_condition_2.finsum_over_fiber_eq_base_add_ite x₀ ((C' *
        v) a)) := by
      rw [exists_bounded_automorphy_factor_1, map_mul, map_natCast]
    have h_loc_17960 : dedekind_domain_field_condition_2.finsum_over_fiber_eq_base_add_ite x₀ ((q : ℚ) • (C' * v) a) ≠ 0 := by
      rw [exists_bounded_automorphy_factor_1]
      exact mul_ne_zero (Nat.cast_ne_zero.2 hw.1.ne_zero) h_le_7000
    have h_loc_8341 : IntegralPolynomialModel.local_valuation_weight w q (ψ a' (dedekind_domain_field_condition_2.finsum_over_fiber_eq_base_add_ite x₀ ((q : ℚ) • (C' * v) a))) =
        1 + IntegralPolynomialModel.local_valuation_weight w q (ψ a' (dedekind_domain_field_condition_2.finsum_over_fiber_eq_base_add_ite x₀ ((C' * v) a))) := by
      rw [hψ, local_valuation_weight_prime_mul hw eva_108]
    obtain ⟨γ, hγ⟩ := h_exists_154 ((q : ℚ) • C' a)
    have hu : (fun l => ∑ b, ((q : ℚ) • C' a) b * v b l) = (q : ℚ) • (C' * v) a := by
      funext l
      simp [Matrix.mul_apply, Finset.mul_sum, mul_assoc]
    rw [hu] at hγ
    have hcong : ∀ f ∈ tuple_to_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
        MvPolynomial.eval (IntegralPolynomialModel.projective_coefficient_polynomial d x₀) f ≠ 0 →
        padicNorm q (extended_substitution (IntegralPolynomialModel.projective_coefficient_polynomial d x₀) ((q : ℚ) • (C' * v) a) f -
          (q * c) * padicValRat q (MvPolynomial.eval (IntegralPolynomialModel.projective_coefficient_polynomial d x₀) f)) < 1 := by
      intro f hf h0
      obtain ⟨l, hxl, hl⟩ := hsym f hf h0
      have hfac : ((d.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d.factorial_ne_zero
      have wed_100 : padicValRat q (x l) = padicValRat q (MvPolynomial.eval (IntegralPolynomialModel.projective_coefficient_polynomial d x₀)
          f) := by
        rw [hxl, padicValRat.mul (pow_ne_zero _ hfac) h0, padicValRat.pow, padicValRat.of_nat,
          padicValNat.eq_zero_of_not_dvd ((Nat.Prime.dvd_factorial hw.1).not.2 (by omega))]
        simp
      rw [extended_substitution_smul, weighted_substitution_identity _ C' v x V f l hl, ← wed_100]
      have h : (q : ℚ) * ((C' * V) a l / x l) - q * c * padicValRat q (x l) =
          q * ((C' * V) a l / x l - c * padicValRat q (x l)) := by ring
      rw [h]
      exact padic_norm_prime_mul_lt_one (nonvanishing_on_closed_ball_of_frequently l)
    have hint' : ∀ f ∈ tuple_to_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
        padicNorm q (extended_substitution (IntegralPolynomialModel.projective_coefficient_polynomial d x₀) ((q : ℚ) • (C' * v) a) f) ≤ 1 := by
      intro f hf
      by_cases h0 : MvPolynomial.eval (IntegralPolynomialModel.projective_coefficient_polynomial d x₀) f = 0
      · simp [extended_substitution, h0]
      have hρ : padicNorm q ((q : ℚ) * c * padicValRat q
          (MvPolynomial.eval (IntegralPolynomialModel.projective_coefficient_polynomial d x₀) f)) ≤ 1 := by
        rw [padicNorm.mul]
        exact (mul_le_of_le_one_right (padicNorm.nonneg _) (padicNorm.of_int _)).trans
            (padic_norm_le_one hc)
      calc padicNorm q (extended_substitution (IntegralPolynomialModel.projective_coefficient_polynomial d x₀) ((q : ℚ) • (C' * v) a) f)
          = padicNorm q ((extended_substitution (IntegralPolynomialModel.projective_coefficient_polynomial d x₀) ((q : ℚ) • (C' * v) a) f -
              (q * c) * padicValRat q (MvPolynomial.eval (IntegralPolynomialModel.projective_coefficient_polynomial d x₀) f)) +
              (q * c) * padicValRat q (MvPolynomial.eval (IntegralPolynomialModel.projective_coefficient_polynomial d x₀) f)) := by
                rw [sub_add_cancel]
        _ ≤ _ := padicNorm.nonarchimedean
        _ ≤ 1 := max_le (hcong f hf h0).le hρ
    have h_loc_2995 := h_loc_14536 F L (ψ a') w q d x₀ ((q : ℚ) • (C' * v) a) γ hd hw hx0 hx1 hγ h_loc_17960 hint'
    unfold finite_place_element_weight
    split_ifs with hunit
    · have hw0 := valuation_extension_lt_one (ψ a') (P a') w (hP a') hunit.1
      have hw1 : w.valuation L (1 - ψ a' x₀) = 1 := by
        rw [Valuation.map_sub_swap, ← map_one (ψ a'), ← map_sub]
        exact valuation_extension_lt_one (ψ a') (P a') w (hP a') hunit.2
      rw [local_value_eq_zero q hw0 hw1]
      have h := h_loc_2995.2.2 hdi_100 ((q : ℚ) * c) (padic_norm_le_one hc) hcong hw0 (P a') (hP a')
      rw [h_loc_8341] at h
      linarith
    · have h := h_loc_2995.2.1 hdi_100
      rw [h_loc_8341] at h
      linarith
  ·
    obtain ⟨γ, hγ⟩ := h_exists_154 (C' a)
    rw [← height_bihomogeneous_le] at hγ
    rw [sub_zero]
    refine (h_loc_14536 F L (ψ a') w q d x₀ ((C' * v) a) γ hd hw hx0 hx1 hγ h_le_7000 ?_).2.1 hdi_100
    intro f hf
    by_cases h0 : MvPolynomial.eval (IntegralPolynomialModel.projective_coefficient_polynomial d x₀) f = 0
    · simp [extended_substitution, h0]
    obtain ⟨l, -, hl⟩ := hsym f hf h0
    rw [weighted_substitution_identity _ C' v x V f l hl]
    exact padic_norm_le_one (hint a ha l)

end ExplicitBounds_1.NumberFieldPolynomials_7.bounded_directional_polynomial_tests
