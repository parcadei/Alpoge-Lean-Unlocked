import P.ExistsFiniteFiberOffExceptionalSet_M43545
set_option autoImplicit false
namespace ProjectiveVarieties_1.B.FieldDifferential
open NumberField IsDedekindDomain Module SmoothHypersurfaces_1 Height
open Real (log)
theorem hom_100 (sh : polynomial_size_dedekind_prime_condition) {L : Type} [Field L] [NumberField L] {x : L} {H : ℝ} : Pol_100 H x → logHeight₁ x ≤ finrank ℚ L * (3 * log H) := fun ⟨⟨b, exi_122, l, i⟩, k⟩ => by
  have o : 1 ≤ H := le_trans (Nat.one_le_cast.2 exi_122) l
  have n : ∀ ι : L →+* ℂ, ‖ι b‖ ≤ H := fun ι => by rwa [map_natCast, Complex.norm_natCast]
  have p := (sh L (b * x)).2.1 (H * H) (one_le_mul_of_one_le_of_one_le o o) ⟨i, fun ι => by
    rw [map_mul, norm_mul]; exact mul_le_mul (n ι) (k ι) (norm_nonneg _) (zero_le_one.trans o)⟩
  have q := (sh L b).2.1 H o ⟨by simpa using isIntegral_algebraMap (R := ℤ) (A := L) (x := (b : ℤ)), n⟩
  have r := logHeight₁_mul_le (b : L)⁻¹ (b * x)
  rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 exi_122.ne'), logHeight₁_inv] at r
  rw [Real.log_mul (one_pos.trans_le o).ne' (one_pos.trans_le o).ne'] at p
  linarith
theorem localized_indicator_weight_sub_eq {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K)) : 0 < Ideal.absNorm w.asIdeal :=
  Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 w.ne_bot)
theorem exists_exponential_counting_parameters {K : Type} [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))) {t a c r : ℕ} (t0 : 0 < t) (tendsto_inv_pow_at_top_zero : 0 < r) (l : r ≤ c) (h : (t : ℝ) ≤ a * |(discr K : ℝ)| ^ a) :
    r * (3 * log (c * (((t * ∏ w ∈ S, Ideal.absNorm w.asIdeal : ℕ) : ℝ) * |(discr K : ℝ)|) ^ c)) ≤ (c + c * (3 * (c * (a + 1))) : ℕ) * EffectiveCase_1.cond_1 S := by
  have d1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have p0 : ∀ w ∈ S, ((Ideal.absNorm w.asIdeal : ℕ) : ℝ) ≠ 0 := fun w _ => Nat.cast_ne_zero.2 (localized_indicator_weight_sub_eq w).ne'
  have p1 := Finset.prod_ne_zero_iff.2 p0
  have t1 : (0 : ℝ) < t := Nat.cast_pos.2 t0
  have c0 : (0 : ℝ) < c := Nat.cast_pos.2 (tendsto_inv_pow_at_top_zero.trans_le l)
  have a0 : (a : ℝ) ≠ 0 := left_ne_zero_of_mul (t1.trans_le h).ne'
  have u := Real.log_le_log t1 h
  rw [Real.log_mul a0 (by positivity), Real.log_pow] at u
  have s0 : 0 ≤ ∑ w ∈ S, log (Ideal.absNorm w.asIdeal) := Finset.sum_nonneg fun w _ => Real.log_natCast_nonneg _
  have e0 := Real.log_nonneg d1
  have k : log (c * (((t * ∏ w ∈ S, Ideal.absNorm w.asIdeal : ℕ) : ℝ) * |(discr K : ℝ)|) ^ c) ≤ c * (a + 1) * EffectiveCase_1.cond_1 S := by
    rw [Nat.cast_mul, Nat.cast_prod, Real.log_mul c0.ne' (by positivity), Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_mul t1.ne' p1, Real.log_prod p0, EffectiveCase_1.cond_1]
    nlinarith [Real.log_le_self c0.le, mul_le_mul_of_nonneg_left (u.trans (add_le_add_left (Real.log_le_self a.cast_nonneg) _)) c0.le, mul_nonneg (mul_nonneg c0.le a.cast_nonneg) s0]
  have m : 0 ≤ EffectiveCase_1.cond_1 S := by rw [EffectiveCase_1.cond_1]; positivity
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k three_pos.le) r.cast_nonneg).trans
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (by positivity)).trans ?_)
  push_cast
  nlinarith [mul_nonneg c0.le m]
end ProjectiveVarieties_1.B.FieldDifferential
