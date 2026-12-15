import P.AbsoluteValueOfGaloisModel_M25305
import P.ValuationExponentNonneg_M96004
import P.ValuationExponentMul_M33039
import P.PrimitiveRootMulConjugate_M28440

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.bounded_directional_polynomial_tests
open NumberField IsDedekindDomain NumberFieldPolynomials_7.dedekind_domain_field_condition_2
  NumberFieldPolynomials_7.MarkedSubalgebraFamily

namespace galois_model_dedekind_factorization_condition

section Base
variable {L : Type} [Field L] [NumberField L]

def prime_extension_weight (w : IntegralPolynomialModel.number_field_prime_space L) (q : ℕ) : NNReal := ⟨(q : ℝ) ^ (1 /
    (IntegralPolynomialModel.submodule_exponent w (q : L) : ℝ)), by positivity⟩

theorem one_lt_prime_extension_factor {w : IntegralPolynomialModel.number_field_prime_space L} {q : ℕ} (hw : IntegralPolynomialModel.height_one_prime_extension_condition w q) : 1 <
    prime_extension_weight w q := by
  rw [← NNReal.coe_lt_coe]
  exact Real.one_lt_rpow (by exact_mod_cast hw.1.one_lt)
    (div_pos one_pos (by exact_mod_cast MarkedSubalgebraFamily.DedekindExtensions.valuation_factor_pos_of_finite hw))

theorem adic_abs_eq_pow_neg_order {w : IntegralPolynomialModel.number_field_prime_space L} {q : ℕ} (hw : IntegralPolynomialModel.height_one_prime_extension_condition w q) {y : L} (hy :
    y ≠ 0) :
    w.adicAbv (one_lt_prime_extension_factor hw) y = (q : ℝ) ^ (-IntegralPolynomialModel.local_valuation_weight w q y) := by
  have wed_100 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  show ((WithZeroMulInt.toNNReal (ne_zero_of_lt (one_lt_prime_extension_factor hw)) (w.valuation L y) :
      NNReal) : ℝ) = _
  rw [WithZeroMulInt.toNNReal_neg_apply _ wed_100, NNReal.coe_zpow]
  have h1 : (WithZero.unzero wed_100).toAdd = WithZero.log (w.valuation L y) := by
    conv_rhs => rw [← WithZero.coe_unzero wed_100]
    rfl
  rw [h1, show ((prime_extension_weight w q : NNReal) : ℝ) = (q : ℝ) ^ (1 / (IntegralPolynomialModel.submodule_exponent w (q : L) : ℝ))
      from rfl,
    ← Real.rpow_intCast, ← Real.rpow_mul (Nat.cast_nonneg q)]
  congr 1
  simp only [IntegralPolynomialModel.local_valuation_weight, IntegralPolynomialModel.submodule_exponent]
  push_cast
  ring

end Base

section ring_lift_compatible
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]

def prime_extension_absolute_value (ψ : F →ₐ[ℚ] L) {w : IntegralPolynomialModel.number_field_prime_space L} {q : ℕ} (hw : IntegralPolynomialModel.height_one_prime_extension_condition w q) :
    AbsoluteValue F ℝ :=
  (w.adicAbv (one_lt_prime_extension_factor hw)).comp (f := ψ.toRingHom) ψ.toRingHom.injective

theorem local_weight_embedding (ψ : F →ₐ[ℚ] L) {w : IntegralPolynomialModel.number_field_prime_space L} {q : ℕ} (hw : IntegralPolynomialModel.height_one_prime_extension_condition w
    q) {y : F} (hy : y ≠ 0) :
    prime_extension_absolute_value ψ hw y = (q : ℝ) ^ (-IntegralPolynomialModel.local_valuation_weight w q (ψ y)) :=
  adic_abs_eq_pow_neg_order hw ((map_ne_zero_iff ψ ψ.toRingHom.injective).2 hy)

theorem is_nonarchimedean_of_prime_extension (ψ : F →ₐ[ℚ] L) {w : IntegralPolynomialModel.number_field_prime_space L} {q : ℕ} (hw :
    IntegralPolynomialModel.height_one_prime_extension_condition w q) :
    IsNonarchimedean (prime_extension_absolute_value ψ hw) :=
  fun x y => by
    have h := HeightOneSpectrum.isNonarchimedean_adicAbv w (one_lt_prime_extension_factor hw) (ψ x) (ψ y)
    rw [← map_add] at h
    exact h

theorem restricted_abs_eq_padic_norm (ψ : F →ₐ[ℚ] L) {w : IntegralPolynomialModel.number_field_prime_space L} {q : ℕ} (hw : IntegralPolynomialModel.height_one_prime_extension_condition w
    q) (z : ℚ) :
    prime_extension_absolute_value ψ hw z = padicNorm q z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have e0 : (IntegralPolynomialModel.submodule_exponent w (q : L) : ℝ) ≠ 0 :=
      by exact_mod_cast (MarkedSubalgebraFamily.DedekindExtensions.valuation_factor_pos_of_finite hw).ne'
  rw [local_weight_embedding ψ hw (Rat.cast_ne_zero.2 hz), map_ratCast, IntegralPolynomialModel.local_valuation_weight,
      MarkedSubalgebraFamily.NumberFieldLocalization.submodule_exponent_rat_cast hw hz,
    padicNorm.eq_zpow_of_nonzero hz]
  push_cast
  rw [mul_div_cancel_right₀ _ e0, ← Real.rpow_intCast]
  push_cast
  rfl

theorem local_weight_map_eval (ψ : F →ₐ[ℚ] L) {w : IntegralPolynomialModel.number_field_prime_space L} {q : ℕ} (hw :
    IntegralPolynomialModel.height_one_prime_extension_condition w q) {y : F} (hy : y ≠ 0) :
    -Real.logb q (prime_extension_absolute_value ψ hw y) = IntegralPolynomialModel.local_valuation_weight w q (ψ y) := by
  have hq : (1 : ℝ) < q := by exact_mod_cast hw.1.one_lt
  rw [local_weight_embedding ψ hw hy, Real.logb_rpow (by linarith) hq.ne', neg_neg]

end ring_lift_compatible

theorem positive_parts_le_max (a b : ℝ) (h : ¬ (0 < a ∧ 0 < b)) : max a 0 + max b 0 - max (-a) 0 ≤
    max a b := by
  have la := le_max_left a b
  have lb := le_max_right a b
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · rw [max_eq_right ha, max_eq_right hb, max_eq_left (neg_nonneg.2 ha)]
    linarith
  · rw [max_eq_right ha, max_eq_left hb, max_eq_left (neg_nonneg.2 ha)]
    linarith
  · rw [max_eq_left ha, max_eq_right hb, max_eq_right (neg_nonpos.2 ha)]
    linarith
  · rw [max_eq_left ha, max_eq_left hb, max_eq_right (neg_nonpos.2 ha)]
    rcases not_and_or.1 h with h' | h' <;> linarith

section rooted_direction_relation
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]

theorem local_order_map {ψ : F →ₐ[ℚ] L} {w : IntegralPolynomialModel.number_field_prime_space L} {q : ℕ} (hw : IntegralPolynomialModel.height_one_prime_extension_condition
    w q) {P : IntegralPolynomialModel.number_field_prime_space F}
    (hP : ∀ y, P.valuation F y < 1 ↔ w.valuation L (ψ y) < 1) {y : F} (hy : y ≠ 0) :
    IntegralPolynomialModel.local_valuation_weight w q (ψ y) = (IntegralPolynomialModel.submodule_exponent P y : ℝ) / (IntegralPolynomialModel.submodule_exponent P
        (q : F) : ℝ) := by
  obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer F
  have h_ne_zero_271 : P.valuation F π ≠ 0 := by
    rw [hπ]
    exact WithZero.exp_ne_zero
  have uniformizer_ne_zero_1 : π ≠ 0 := (Valuation.ne_zero_iff _).1 h_ne_zero_271
  have h_ne_zero_614 : ψ π ≠ 0 := (map_ne_zero_iff ψ ψ.toRingHom.injective).2 uniformizer_ne_zero_1
  have key : ∀ z : F, z ≠ 0 → IntegralPolynomialModel.submodule_exponent w (ψ z) = IntegralPolynomialModel.submodule_exponent P z *
      IntegralPolynomialModel.submodule_exponent w (ψ π) := by
    intro z hz
    have h_loc_12225 : P.valuation F z ≠ 0 := (Valuation.ne_zero_iff _).2 hz
    have hu : z / π ^ IntegralPolynomialModel.submodule_exponent P z ≠ 0 := div_ne_zero hz (zpow_ne_zero _ uniformizer_ne_zero_1)
    have exh_100 : WithZero.log (P.valuation F (z / π ^ IntegralPolynomialModel.submodule_exponent P z)) = 0 := by
      rw [map_div₀, map_zpow₀, WithZero.log_div h_loc_12225 (zpow_ne_zero _ h_ne_zero_271), WithZero.log_zpow, hπ,
        WithZero.log_exp]
      simp [IntegralPolynomialModel.submodule_exponent]
    have h_loc_14659 : P.valuation F (z / π ^ IntegralPolynomialModel.submodule_exponent P z) = 1 := by
      rw [← WithZero.exp_log ((Valuation.ne_zero_iff (P.valuation F)).2 hu), exh_100,
          WithZero.exp_zero]
    have hwu := (MarkedSubalgebraFamily.DedekindExtensions.valuation_eq_one_iff_2 hP hu).1 h_loc_14659
    have hwz : w.valuation L (ψ z) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((map_ne_zero_iff ψ ψ.toRingHom.injective).2 hz)
    have h_ne_zero_994 : w.valuation L (ψ π) ≠ 0 := (Valuation.ne_zero_iff _).2 h_ne_zero_614
    have h0 := congrArg WithZero.log hwu
    rw [map_div₀, map_zpow₀, map_div₀, map_zpow₀, WithZero.log_div hwz (zpow_ne_zero _ h_ne_zero_994),
      WithZero.log_zpow, WithZero.log_one, smul_eq_mul] at h0
    rw [show IntegralPolynomialModel.submodule_exponent w (ψ z) = -WithZero.log (w.valuation L (ψ z)) from rfl,
      show IntegralPolynomialModel.submodule_exponent w (ψ π) = -WithZero.log (w.valuation L (ψ π)) from rfl]
    linear_combination -h0
  have h_lt_441 : P.valuation F π < 1 := by
    rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  have he : 0 < IntegralPolynomialModel.submodule_exponent w (ψ π) := MarkedSubalgebraFamily.NumberFieldIdeal_3.submodule_exponent_pos_1 w h_ne_zero_614 ((hP
      π).1 h_lt_441)
  have hq : IntegralPolynomialModel.submodule_exponent w (q : L) = IntegralPolynomialModel.submodule_exponent P (q : F) * IntegralPolynomialModel.submodule_exponent w
      (ψ π) := by
    rw [← key _ (Nat.cast_ne_zero.2 hw.1.ne_zero), map_natCast]
  rw [IntegralPolynomialModel.local_valuation_weight, key y hy, hq]
  push_cast
  exact mul_div_mul_right _ _ (by exact_mod_cast he.ne')

theorem pos_order_of_prime {ψ : F →ₐ[ℚ] L} {w : IntegralPolynomialModel.number_field_prime_space L} {q : ℕ} (hw : IntegralPolynomialModel.height_one_prime_extension_condition
    w q) {P : IntegralPolynomialModel.number_field_prime_space F}
    (hP : ∀ y, P.valuation F y < 1 ↔ w.valuation L (ψ y) < 1) : 0 < IntegralPolynomialModel.submodule_exponent P (q :
        F) := by
  have h : w.valuation L (ψ (q : F)) < 1 := by
    rw [map_natCast]
    exact (MarkedSubalgebraFamily.DedekindExtensions.valuation_nat_lt_one_iff_mem_prime w q).2 hw.2
  exact MarkedSubalgebraFamily.NumberFieldIdeal_3.submodule_exponent_pos_1 P (Nat.cast_ne_zero.2 hw.1.ne_zero) ((hP _).2 h)

theorem local_weight_one_sub_comparison (ψ : F →ₐ[ℚ] L) {w : IntegralPolynomialModel.number_field_prime_space L} {q : ℕ} (hw : IntegralPolynomialModel.height_one_prime_extension_condition
    w q) {y : F} (hy0 : y ≠ 0)
    (hy1 : y ≠ 1) :
    IntegralPolynomialModel.local_value (IntegralPolynomialModel.local_valuation_weight w q) (ψ y) ≤ max (IntegralPolynomialModel.local_valuation_weight w q
        (ψ y)) (IntegralPolynomialModel.local_valuation_weight w q (ψ (1 - y))) := by
  unfold IntegralPolynomialModel.local_value
  rw [show (1 : L) - ψ y = ψ (1 - y) by simp]
  apply positive_parts_le_max
  rintro ⟨ha, hb⟩
  have hq : (1 : ℝ) < q := by exact_mod_cast hw.1.one_lt
  have h1 : prime_extension_absolute_value ψ hw y < 1 := by
    rw [local_weight_embedding ψ hw hy0]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  have h2 : prime_extension_absolute_value ψ hw (1 - y) < 1 := by
    rw [local_weight_embedding ψ hw (sub_ne_zero.2 hy1.symm)]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  have h := is_nonarchimedean_of_prime_extension ψ hw y (1 - y)
  rw [add_sub_cancel, map_one] at h
  exact absurd h (not_le.2 (max_lt h1 h2))

end rooted_direction_relation

end galois_model_dedekind_factorization_condition

open galois_model_dedekind_factorization_condition in
theorem dedekind_factorization : galois_model_dedekind_factorization_condition := by
  intro hB F L _ _ _ _ ψ w q d x₀ u γ hd hw hx0 hx1 h_exists_154 hs 𝒮 hsym
  have hq : (1 : ℝ) < q := by exact_mod_cast hw.1.one_lt
  have tan_101 : (0 : ℝ) < q := by linarith
  have has_matrix_derivative_at_ratio : 0 < d := hd ▸ Module.finrank_pos
  have log_height_rat_cast_le_1 := restricted_abs_eq_padic_norm ψ hw
  set A := prime_extension_absolute_value ψ hw with hA
  have h_mem_2271 : ∀ f ∈ 𝒮, A (extended_substitution (IntegralPolynomialModel.projective_coefficient_polynomial d x₀) u f : F) ≤ 1 := fun f hf => by
    rw [log_height_rat_cast_le_1]
    exact_mod_cast hsym f hf
  obtain ⟨h1, h2⟩ := hB F A d x₀ u γ hd hx0 hx1 h_exists_154 (Or.inl (is_nonarchimedean_of_prime_extension ψ hw)) h_mem_2271
  have h_loc_3325 : 1 - x₀ ≠ 0 := sub_ne_zero.2 hx1.symm
  have la : -Real.logb q (A x₀) = IntegralPolynomialModel.local_valuation_weight w q (ψ x₀) := local_weight_map_eval ψ hw hx0
  have lb : -Real.logb q (A (1 - x₀)) = IntegralPolynomialModel.local_valuation_weight w q (ψ (1 - x₀)) :=
      local_weight_map_eval ψ hw h_loc_3325
  have lc : -Real.logb q (A (dedekind_domain_field_condition_2.finsum_over_fiber_eq_base_add_ite x₀ u)) = IntegralPolynomialModel.local_valuation_weight w q (ψ (dedekind_domain_field_condition_2.finsum_over_fiber_eq_base_add_ite x₀
      u)) := local_weight_map_eval ψ hw hs
  have pa : 0 < A x₀ := A.pos hx0
  have pb : 0 < A (1 - x₀) := A.pos h_loc_3325
  have pc : 0 < A (dedekind_domain_field_condition_2.finsum_over_fiber_eq_base_add_ite x₀ u) := A.pos hs
  have hcusp := local_weight_one_sub_comparison ψ hw hx0 hx1
  have stable_subspace_of_commuting_span : Real.logb q (min (A x₀) (A (1 - x₀))) ≤
      -max (IntegralPolynomialModel.local_valuation_weight w q (ψ x₀)) (IntegralPolynomialModel.local_valuation_weight w q (ψ (1 - x₀))) := by
    have e1 := Real.logb_le_logb_of_le hq (lt_min pa pb) (min_le_left (A x₀) (A (1 - x₀)))
    have e2 := Real.logb_le_logb_of_le hq (lt_min pa pb) (min_le_right (A x₀) (A (1 - x₀)))
    rcases le_total (IntegralPolynomialModel.local_valuation_weight w q (ψ x₀)) (IntegralPolynomialModel.local_valuation_weight w q (ψ (1 -
        x₀))) with h | h
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left h]
      linarith
  refine ⟨?_, fun hdi_100 => ?_, fun hdi_100 ρ hρ hcong com_102 P hP => ?_⟩
  · have hfac : A (d.factorial : F) = (q : ℝ) ^ (-(padicValNat q d.factorial : ℝ)) := by
      have e : ((d.factorial : ℚ) : F) = (d.factorial : F) := Rat.cast_natCast _
      rw [← e, log_height_rat_cast_le_1, padicNorm.eq_zpow_of_nonzero (by exact_mod_cast d.factorial_ne_zero),
          padicValRat.of_nat, Rat.cast_zpow, Rat.cast_natCast, ← Real.rpow_intCast]
      simp
    have hmax : max 1 (A (d.factorial : F))⁻¹ = (q : ℝ) ^ (padicValNat q d.factorial : ℝ) := by
      rw [hfac, ← Real.rpow_neg tan_101.le, neg_neg]
      exact max_eq_right (Real.one_le_rpow hq.le (Nat.cast_nonneg _))
    rw [hmax] at h1
    have hK : 0 < 4 * (d : ℝ) * 4 ^ d := by positivity
    have exh_100 := Real.logb_le_logb_of_le hq pc h1
    rw [Real.logb_mul (by positivity) (lt_min pa pb).ne', Real.logb_pow,
        Real.logb_mul hK.ne' (by positivity),
      Real.logb_rpow tan_101 hq.ne'] at exh_100
    nlinarith
  · obtain ⟨hle, -⟩ := h2 q hw.1 hdi_100 log_height_rat_cast_le_1
    have := Real.logb_le_logb_of_le hq pc hle
    linarith
  · have hA1 : A x₀ = 1 := by
      rw [hA, local_weight_embedding ψ hw hx0]
      simp [IntegralPolynomialModel.local_valuation_weight, IntegralPolynomialModel.submodule_exponent, com_102]
    have hlt := (h2 q hw.1 hdi_100 log_height_rat_cast_le_1).2 ρ hρ hcong hA1
    have hpos : 0 < IntegralPolynomialModel.local_valuation_weight w q (ψ (dedekind_domain_field_condition_2.finsum_over_fiber_eq_base_add_ite x₀ u)) := by
      rw [hA, local_weight_embedding ψ hw hs] at hlt
      by_contra hc
      push Not at hc
      exact absurd hlt (not_lt.2 (Real.one_le_rpow hq.le (by linarith)))
    have h_loc_3991 : (0 : ℝ) < IntegralPolynomialModel.submodule_exponent P (q : F) := by exact_mod_cast pos_order_of_prime hw hP
    rw [local_order_map hw hP hs] at hpos ⊢
    have hPs : 0 < IntegralPolynomialModel.submodule_exponent P (dedekind_domain_field_condition_2.finsum_over_fiber_eq_base_add_ite x₀ u) :=
        by exact_mod_cast (div_pos_iff_of_pos_right h_loc_3991).1 hpos
    have h_loc_4419 : (1 : ℝ) ≤ IntegralPolynomialModel.submodule_exponent P (dedekind_domain_field_condition_2.finsum_over_fiber_eq_base_add_ite x₀ u) :=
        by exact_mod_cast (show (1 : ℤ) ≤ _ by omega)
    exact div_le_div_of_nonneg_right h_loc_4419 h_loc_3991.le

end ExplicitBounds_1.NumberFieldPolynomials_7.bounded_directional_polynomial_tests
