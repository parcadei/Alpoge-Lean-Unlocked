module
public import P.PrimePowerFiberScaling_M78551
public import P.UpperHalfPlaneValueNeZero_M43155
public import P.TorsionCoordinateFourierExpansion_M29212
public import P.FgAdjoinAndIsTranscendenceBasis_M91905
public import P.PlaneInterpolationBound_M76427
public import P.EisensteinFourIntegralModularExpansion_M37124
public import P.InverseDiscriminantExpansion_M56969
public import P.PowFinrankMulLePlaceProd_M42481

@[expose] public section


namespace Corollaries_1.IterateUpperBound

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

private noncomputable def prime_power_series (k p : ℕ) (c : ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun m =>
    if m = 0 then 1 else if p ∣ m then c * (ArithmeticFunction.sigma (k - 1) (m / p) : ℤ) else 0

private lemma q_param_pow_eq_exp (p : ℕ) (hp : 0 < p) (τ : ℍ) :
    Function.Periodic.qParam p τ ^ p = cexp (2 * π * Complex.I * τ) := by
  rw [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  have : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  push_cast
  field_simp

private lemma eisenstein_prime_series_expansion {k : ℕ} (hk : 3 ≤ k) (valuation_condition_of_analytic_hypotheses : Even k) (c : ℤ)
    (hc : -(2 * k / bernoulli k : ℂ) = c) (p : ℕ) (hp : 0 < p) :
    has_modular_expansion p 0 (fun τ => ModularForm.E hk τ)
      (PowerSeries.map (Int.castRingHom ℂ) (prime_power_series k p c)) := by
  intro τ
  set T := Function.Periodic.qParam p τ
  set q := cexp (2 * π * Complex.I * τ)
  have hs := EisensteinSeries.summable_sigma_mul_cexp_pow (by omega : 1 ≤ k) τ
  have com_102 : ModularForm.E hk τ =
      1 + c * ∑' n : ℕ, (ArithmeticFunction.sigma (k - 1) n : ℂ) * q ^ n := by
    rw [EisensteinSeries.q_expansion_bernoulli hk valuation_condition_of_analytic_hypotheses τ]
    simp_rw [zpow_natCast]
    rw [tsum_pnat_eq_tsum_succ (f := fun n => (ArithmeticFunction.sigma (k - 1) n : ℂ) * q ^ n),
      hs.tsum_eq_zero_add, ← hc]
    simp only [ArithmeticFunction.map_zero, Nat.cast_zero, zero_mul, zero_add]
    ring
  have hsum : HasSum (fun n : ℕ => (if n = 0 then (1 : ℂ) else 0) +
      c * ((ArithmeticFunction.sigma (k - 1) n : ℂ) * q ^ n)) (ModularForm.E hk τ) := by
    rw [com_102]
    exact (hasSum_ite_eq 0 (1 : ℂ)).add (hs.hasSum.mul_left _)
  have hinj : Function.Injective (fun n : ℕ => p * n) := fun a b h => by
    simpa [hp.ne'] using h
  have hcoeff (m : ℕ) :
      PowerSeries.coeff m (PowerSeries.map (Int.castRingHom ℂ) (prime_power_series k p c)) =
        if m = 0 then 1
        else if p ∣ m then c * (ArithmeticFunction.sigma (k - 1) (m / p) : ℂ) else 0 := by
    simp only [prime_power_series, PowerSeries.coeff_map, PowerSeries.coeff_mk]
    split_ifs <;> simp
  simp only [pow_zero, one_mul]
  rw [← (hinj).hasSum_iff]
  · convert hsum using 1
    funext n
    simp only [Function.comp_apply, hcoeff, pow_mul, T, q_param_pow_eq_exp p hp τ]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have h1 : p * n ≠ 0 := by positivity
      have h2 : n ≠ 0 := hn.ne'
      simp [h1, h2, Nat.mul_div_cancel_left n hp, q, mul_assoc]
  · intro m hm
    rw [hcoeff]
    have h0 : m ≠ 0 := fun h => hm ⟨0, by simp [h]⟩
    have hd : ¬ p ∣ m := fun ⟨n, hn⟩ => hm ⟨n, hn.symm⟩
    simp [h0, hd]

private lemma constant_coeff_prime_series (k p : ℕ) (c : ℤ) :
    PowerSeries.constantCoeff (prime_power_series k p c) = 1 := by
  simp [prime_power_series]

private lemma exists_eisenstein_quotient_expansion (p : ℕ) (hp : 0 < p) :
    ∃ A : PowerSeries ℂ, PowerSeries.constantCoeff A = 1 ∧
      has_modular_expansion p p (fun τ => (ModularForm.discriminant τ)⁻¹ * ModularForm.E₄ τ *
        ModularForm.E₆ τ) A := by
  have h_ne_zero_235 : bernoulli 4 = -1 / 30 := by decide +kernel
  have h_loc_19943 : bernoulli 6 = 1 / 42 := by decide +kernel
  have h₄ : has_modular_expansion p 0 (fun τ => ModularForm.E₄ τ)
      (PowerSeries.map (Int.castRingHom ℂ) (prime_power_series 4 p 240)) :=
    eisenstein_prime_series_expansion (by norm_num) ⟨2, rfl⟩ 240 (by rw [h_ne_zero_235]; norm_num) p hp
  have h₆ : has_modular_expansion p 0 (fun τ => ModularForm.E₆ τ)
      (PowerSeries.map (Int.castRingHom ℂ) (prime_power_series 6 p (-504))) :=
    eisenstein_prime_series_expansion (by norm_num) ⟨3, rfl⟩ (-504) (by rw [h_loc_19943]; norm_num) p hp
  obtain ⟨d, has_matrix_derivative_at_ratio, hd⟩ := inverse_discriminant_expansion p hp
  refine ⟨_, ?_, (hd.mul hp h₄).mul hp h₆⟩
  rw [map_mul, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp only [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, has_matrix_derivative_at_ratio,
    constant_coeff_prime_series, map_one, mul_one]

private lemma neg_one_val_add_one (p : ℕ) [Fact (1 < p)] : (-1 : ZMod p).val + 1 = p := by
  have : Fact (1 < p) := ⟨(prime_power_fiber_scaling_of_one_lt p).one_lt⟩
  rw [ZMod.neg_val, ZMod.val_one]
  simp only [one_ne_zero, ↓reduceIte]
  have := (prime_power_fiber_scaling_of_one_lt p).one_lt
  omega

private lemma residue_pair_series_constant_coeff (p : ℕ) [Fact (1 < p)] (s : ZMod p) :
    PowerSeries.coeff 0 (residue_pair_series p ![s, -1]) = 1 / 12 := by
  have h := neg_one_val_add_one p
  have ha : (-1 : ZMod p).val ≠ 0 := by
    have := (prime_power_fiber_scaling_of_one_lt p).two_le
    omega
  simp [residue_pair_series, residue_power_series, ha]

private lemma coeff_one_residue_pair (p : ℕ) [Fact (1 < p)] (hp : 3 ≤ p) (s : ZMod p) :
    PowerSeries.coeff 1 (residue_pair_series p ![s, -1]) = prime_complex_parameter p ^ s.val := by
  have h := neg_one_val_add_one p
  have h1 : ¬ (-1 : ZMod p).val ∣ 1 := fun hd => by
    have := Nat.le_of_dvd one_pos hd
    omega
  have h2 : p = 1 + (-1 : ZMod p).val := by omega
  have h3 : p + (-1 : ZMod p).val ≠ 1 := by omega
  have h4 : p ≠ 1 := by omega
  simp only [residue_pair_series, residue_power_series, PowerSeries.coeff_mk]
  simpa [h1, h3, h4] using fun h' => absurd h2 h'

private lemma torsion_expansion_of_eisenstein_quotient (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p) (wed_100 : v ≠ 0)
    (A : PowerSeries ℂ) (hA : has_modular_expansion p p (fun τ => (ModularForm.discriminant τ)⁻¹ *
      ModularForm.E₄ τ * ModularForm.E₆ τ) A) :
    has_modular_expansion p p (fun τ => (valuation_exponent_1 0 p : ℂ) * modular_torsion_coordinate 0 p v τ)
      (-(PowerSeries.C (12 * (p : ℂ)) * (A * residue_pair_series p v))) := by
  have hp : 0 < p := (prime_power_fiber_scaling_of_one_lt p).pos
  have hπ : -(4 * (π : ℂ) ^ 2) ≠ 0 := by simp [pi_ne_zero]
  have int_109 := (modular_torsion_value_expansion p v wed_100).expansion_const_mul (-(12 * (p : ℂ) * (-(4 * (π : ℂ) ^ 2))⁻¹))
  rw [← mul_assoc, ← map_mul, neg_mul, inv_mul_cancel_right₀ hπ, map_neg, neg_mul] at int_109
  have h := hA.mul hp int_109
  rw [add_zero, mul_neg, mul_left_comm] at h
  intro τ
  convert h τ using 2
  have hΔ := ModularForm.discriminant_ne_zero τ
  simp only [valuation_exponent_1, modular_torsion_coordinate, upper_half_plane_function_eq_scaled_eisenstein, eisenstein_six_normalization, upper_half_plane_value_eq_discriminant]
  push_cast
  norm_num
  field_simp
  ring

theorem prime_modular_property_1 : torsion_expansion_initial_coefficients := by
  intro p _ hp3
  have hp : 0 < p := (prime_power_fiber_scaling_of_one_lt p).pos
  obtain ⟨A, h_ne_zero_861, hA⟩ := exists_eisenstein_quotient_expansion p hp
  have wed_100 : ∀ t : ZMod p, (![t, -1] : Fin 2 → ZMod p) ≠ 0 := fun t h => by
    have := congrFun h 1
    simp at this
  have key : ∀ (t : ZMod p) (β : ℕ → ℂ),
      has_fourier_expansion_2 p p (fun τ => valuation_exponent_1 0 p * modular_torsion_coordinate 0 p ![t, -1] τ) β →
      β 0 = -p ∧ β 1 = -(12 * p * prime_complex_parameter p ^ t.val) - PowerSeries.coeff 1 A * p := by
    intro t β hβ
    have hq : has_modular_expansion p p (fun τ => (valuation_exponent_1 0 p : ℂ) * modular_torsion_coordinate 0 p ![t, -1] τ)
        (PowerSeries.mk β) := fun τ => by simpa only [PowerSeries.coeff_mk] using hβ.2 τ
    have e := has_modular_expansion.plane_interpolation_bound hp hq (torsion_expansion_of_eisenstein_quotient p _ (wed_100 t) A hA)
    have c₀ := congrArg (PowerSeries.coeff 0) e
    have c₁ := congrArg (PowerSeries.coeff 1) e
    have h_loc_19417 : PowerSeries.coeff 0 A = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, h_ne_zero_861]
    simp only [PowerSeries.coeff_mk, map_neg, PowerSeries.coeff_C_mul] at c₀ c₁
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at c₀
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ (n := 0),
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at c₁
    constructor
    · rw [c₀, h_loc_19417, residue_pair_series_constant_coeff]
      ring
    · rw [c₁]
      simp only [zero_add, h_loc_19417, residue_pair_series_constant_coeff, coeff_one_residue_pair p hp3]
      ring
  refine ⟨-12 * p, by have := (prime_power_fiber_scaling_of_one_lt p).ne_zero; omega, ⟨-1, by ring⟩, ?_⟩
  intro s s' β β' hβ hβ'
  obtain ⟨h0, h1⟩ := key s β hβ
  obtain ⟨h_loc_23187, h_loc_21736⟩ := key s' β' hβ'
  refine ⟨h0.trans h_loc_23187.symm, ?_⟩
  rw [h1, h_loc_21736]
  push_cast
  ring

end Corollaries_1.IterateUpperBound
