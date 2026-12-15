import P.FinitePadicDifferentialData_M98757

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.EquivariantVectorCovectorFamily

open SmoothCurve_1 AlgebraicGeometry Polynomial IntermediateField KaehlerDifferential
open scoped TensorProduct

namespace valuation_support_condition_holds

local notation "𝐗" => Polynomial.X

theorem span_five_is_prime : (Ideal.span {(5 : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (by norm_num)).mpr (Int.prime_iff_natAbs_prime.mpr (by norm_num))

theorem span_pair_ne_bot_of_right : Ideal.span {(5 : ℤ)} ≠ ⊥ := by
  simp

def integer_height_one_prime : IsDedekindDomain.HeightOneSpectrum ℤ :=
  IsDedekindDomain.HeightOneSpectrum.ofPrime (Ideal.prime_of_isPrime span_pair_ne_bot_of_right span_five_is_prime)

def rational_valuation_subring : ValuationSubring ℚ := IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime ℚ integer_height_one_prime

theorem prime_ideal_eq_span_five : integer_height_one_prime.asIdeal = Ideal.span {(5 : ℤ)} :=
  IsDedekindDomain.HeightOneSpectrum.ofPrime_asIdeal _

instance is_localization_prime_complement : IsLocalization.AtPrime rational_valuation_subring integer_height_one_prime.asIdeal := by
  open IsDedekindDomain.HeightOneSpectrum in
  exact instIsLocalizationPrimeComplAsIdealSubtypeMemValuationSubringValuationSubringAtPrime
    (K := ℚ) integer_height_one_prime

instance residue_ring_is_dvr : IsDiscreteValuationRing rational_valuation_subring :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ (prime_ideal_eq_span_five ▸ span_pair_ne_bot_of_right) rational_valuation_subring

theorem is_unit_of_five_not_dvd (n : ℤ) (h : ¬ (5 : ℤ) ∣ n) : IsUnit (algebraMap ℤ rational_valuation_subring n) :=
  (IsLocalization.AtPrime.isUnit_to_map_iff rational_valuation_subring integer_height_one_prime.asIdeal n).mpr
    (by simpa [Ideal.primeCompl, prime_ideal_eq_span_five, Ideal.mem_span_singleton] using h)

theorem five_not_is_unit : ¬ IsUnit (5 : rational_valuation_subring) := by
  have := (IsLocalization.AtPrime.isUnit_to_map_iff rational_valuation_subring integer_height_one_prime.asIdeal 5).not.mpr
    (by simp [Ideal.primeCompl, prime_ideal_eq_span_five])
  simpa using this

theorem valuation_subring_ne_top : rational_valuation_subring ≠ ⊤ := by
  intro h
  apply five_not_is_unit
  have hm : ((5 : ℚ))⁻¹ ∈ rational_valuation_subring := h ▸ ValuationSubring.mem_top _
  have h5 : ((5 : rational_valuation_subring) : ℚ) = 5 := map_ofNat rational_valuation_subring.subtype 5
  refine ⟨⟨5, ⟨_, hm⟩, ?_, ?_⟩, rfl⟩ <;> ext <;> simp [h5]

theorem is_unit_two_of_odd_char : IsUnit (2 : rational_valuation_subring) := by
  simpa using is_unit_of_five_not_dvd 2 (by norm_num)

theorem bezout_constant_is_unit : IsUnit (46128 : rational_valuation_subring) := by
  simpa using is_unit_of_five_not_dvd 46128 (by norm_num)

def A : rational_valuation_subring[X] := 𝐗 ^ 8 - 5 * 𝐗 ^ 6 - 𝐗 ^ 2 + 5

def B : rational_valuation_subring[X] := 5 * 𝐗 ^ 8 - 𝐗 ^ 6 - 5 * 𝐗 ^ 2 + 1

theorem derivative_octic_1 (R : Type) [CommRing R] :
    derivative (𝐗 ^ 8 - 5 * 𝐗 ^ 6 - 𝐗 ^ 2 + 5 : R[X]) = 8 * 𝐗 ^ 7 - 30 * 𝐗 ^ 5 - 2 * 𝐗 := by
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_X_pow, derivative_ofNat]
  simp only [Nat.cast_ofNat, C_ofNat]
  ring

theorem derivative_octic (R : Type) [CommRing R] :
    derivative (5 * 𝐗 ^ 8 - 𝐗 ^ 6 - 5 * 𝐗 ^ 2 + 1 : R[X]) = 40 * 𝐗 ^ 7 - 6 * 𝐗 ^ 5 - 10 * 𝐗 := by
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_X_pow, derivative_ofNat,
    derivative_one]
  simp only [Nat.cast_ofNat, C_ofNat]
  ring

theorem derivative_octic_a : derivative A = 8 * 𝐗 ^ 7 - 30 * 𝐗 ^ 5 - 2 * 𝐗 := derivative_octic_1 _

theorem derivative_octic_b : derivative B = 40 * 𝐗 ^ 7 - 6 * 𝐗 ^ 5 - 10 * 𝐗 := derivative_octic _

theorem auxiliary_degree_eq_eight : A.natDegree = 8 := by
  simp only [A]
  compute_degree!

theorem polynomial_a_monic : A.Monic := by
  simp only [A]
  monicity!

theorem reverse_a_eq_b : A.reverse = B := by
  rw [Polynomial.reverse, auxiliary_degree_eq_eight, A, B]
  simp only [← C_ofNat, reflect_add, reflect_sub, reflect_C_mul_X_pow, reflect_monomial,
    reflect_C]
  rw [revAt_le (by norm_num), revAt_le (by norm_num), revAt_le (by norm_num)]
  simp
  ring

theorem bezout_octic_derivative : (-1016 * 𝐗 ^ 5 + 1210 * 𝐗 ^ 3 + 9150 * 𝐗) * A +
    (127 * 𝐗 ^ 6 - 310 * 𝐗 ^ 4 - 1550 * 𝐗 ^ 2 - 189) * derivative A = 46128 * 𝐗 := by
  rw [derivative_octic_a, A]
  ring

theorem octic_bezout_identity : (-189000 * 𝐗 ^ 6 - 21850 * 𝐗 ^ 4 - 4990 * 𝐗 ^ 2 + 46128) * B +
    (23625 * 𝐗 ^ 7 + 1550 * 𝐗 ^ 5 + 310 * 𝐗 ^ 3 - 23563 * 𝐗) * derivative B = 46128 := by
  rw [derivative_octic_b, B]
  ring

theorem is_coprime_of_linear_combination_unit {R : Type*} [CommRing R] {f g u v w : R} (hw : IsUnit w)
    (h : u * f + v * g = w) : IsCoprime f g := by
  obtain ⟨w', hw'⟩ := hw.exists_left_inv
  exact ⟨w' * u, w' * v, by rw [← hw', ← h]; ring⟩

theorem is_unit_valuation_polynomial_constant : IsUnit (46128 : rational_valuation_subring[X]) := by
  rw [← C_ofNat]
  exact isUnit_C.mpr bezout_constant_is_unit

theorem polynomial_b_coprime_derivative : IsCoprime B (derivative B) := is_coprime_of_linear_combination_unit is_unit_valuation_polynomial_constant octic_bezout_identity

theorem map_parameter_polynomial : A.map rational_valuation_subring.subtype = 𝐗 ^ 8 - 5 * 𝐗 ^ 6 - 𝐗 ^ 2 + 5 := by
  simp [A]

theorem mapped_polynomial_a_separable : (A.map rational_valuation_subring.subtype).Separable := by
  rw [Polynomial.Separable, map_parameter_polynomial]
  refine is_coprime_of_linear_combination_unit (u := -1512 * 𝐗 ^ 6 + 590 * 𝐗 ^ 4 + 6050 * 𝐗 ^ 2 + 46128)
    (v := 189 * 𝐗 ^ 7 - 310 * 𝐗 ^ 5 - 1550 * 𝐗 ^ 3 - 7939 * 𝐗) (w := 230640)
    (by rw [← C_ofNat]; exact isUnit_C.mpr (by norm_num)) ?_
  rw [derivative_octic_1]
  ring

theorem squarefree_of_map_of_unit_coeff (p : rational_valuation_subring[X]) (n : ℕ) (hn : IsUnit (p.coeff n))
    (hp : Squarefree (p.map rational_valuation_subring.subtype)) : Squarefree p := by
  intro b hb
  have hinj : Function.Injective rational_valuation_subring.subtype := Subtype.val_injective
  have h1 : IsUnit (b.map rational_valuation_subring.subtype) := by
    apply hp
    simpa [Polynomial.map_mul] using Polynomial.map_dvd rational_valuation_subring.subtype hb
  have h2 : b.natDegree = 0 := by
    rw [← natDegree_map_eq_of_injective hinj]
    exact natDegree_eq_zero_of_isUnit h1
  rw [eq_C_of_natDegree_eq_zero h2] at hb ⊢
  rw [← C_mul, C_dvd_iff_dvd_coeff] at hb
  exact isUnit_C.mpr (isUnit_of_mul_isUnit_left (isUnit_of_dvd_unit (hb n) hn))

theorem coeff_octic_eight : A.coeff 8 = 1 := by
  have := polynomial_a_monic
  rw [Monic, leadingCoeff, auxiliary_degree_eq_eight] at this
  exact this

theorem constant_coeff_eq_one_1 : B.coeff 0 = 1 := by
  rw [← reverse_a_eq_b, coeff_zero_reverse]
  exact polynomial_a_monic

theorem constant_coeff_eq : A.coeff 0 = 5 := by
  simp [A, coeff_X_pow]

theorem coeff_octic_one : A.coeff 1 = 0 := by
  simp [A, coeff_X_pow]

theorem variable_mem_neg_weight : (𝐗 : rational_valuation_subring[X]) ∈ Ideal.span {A, derivative A} := by
  obtain ⟨w, hw⟩ := is_unit_valuation_polynomial_constant.exists_left_inv
  rw [Ideal.mem_span_pair]
  refine ⟨w * (-1016 * 𝐗 ^ 5 + 1210 * 𝐗 ^ 3 + 9150 * 𝐗),
    w * (127 * 𝐗 ^ 6 - 310 * 𝐗 ^ 4 - 1550 * 𝐗 ^ 2 - 189), ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, bezout_octic_derivative, ← mul_assoc, hw, one_mul]

theorem aeval_unramified_of_derivations_eq_zero : Algebra.FormallyUnramified rational_valuation_subring (rational_valuation_subring[X] ⧸ Ideal.span {A, derivative A}) := by
  refine Algebra.FormallyUnramified.of_surjective (Algebra.ofId rational_valuation_subring _) ?_
  intro z
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨p.coeff 0, ?_⟩
  rw [Algebra.ofId_apply, ← Ideal.Quotient.mk_algebraMap, Polynomial.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply]
  rw [Ideal.Quotient.eq]
  obtain ⟨r, hr⟩ := X_dvd_iff.mpr (show (C (p.coeff 0) - p).coeff 0 = 0 by simp)
  rw [hr]
  exact Ideal.mul_mem_right _ _ variable_mem_neg_weight

theorem integral_family_over_fraction_field (k : Type) [Field k] [Algebra rational_valuation_subring k] (c : k) (ha : aeval c A = 0)
    (hd : aeval c (derivative A) = 0) : c = 0 := by
  have h := congrArg (aeval c) bezout_octic_derivative
  simp only [map_add, map_mul, ha, hd, mul_zero, add_zero, aeval_X] at h
  have hu : IsUnit (aeval c (46128 : rational_valuation_subring[X])) := is_unit_valuation_polynomial_constant.map _
  exact (hu.mul_right_eq_zero).mp h.symm

end valuation_support_condition_holds

theorem valuation_support_condition_holds : valuation_support_condition_1 := by
  refine ⟨valuation_support_condition_holds.rational_valuation_subring, inferInstance, valuation_support_condition_holds.A, valuation_support_condition_holds.valuation_subring_ne_top, valuation_support_condition_holds.is_unit_two_of_odd_char, valuation_support_condition_holds.polynomial_a_monic,
    valuation_support_condition_holds.auxiliary_degree_eq_eight, valuation_support_condition_holds.mapped_polynomial_a_separable.squarefree,
    valuation_support_condition_holds.squarefree_of_map_of_unit_coeff _ 8 (by rw [valuation_support_condition_holds.coeff_octic_eight]; exact isUnit_one)
      valuation_support_condition_holds.mapped_polynomial_a_separable.squarefree, ?_, valuation_support_condition_holds.aeval_unramified_of_derivations_eq_zero, ?_, valuation_support_condition_holds.integral_family_over_fraction_field, ?_, ?_⟩
  · rw [valuation_support_condition_holds.reverse_a_eq_b]
    exact (Polynomial.Separable.squarefree valuation_support_condition_holds.polynomial_b_coprime_derivative)
  · rw [valuation_support_condition_holds.reverse_a_eq_b]
    exact valuation_support_condition_holds.polynomial_b_coprime_derivative
  · rw [valuation_support_condition_holds.constant_coeff_eq]
    exact valuation_support_condition_holds.five_not_is_unit
  · rw [valuation_support_condition_holds.coeff_octic_one]
    exact not_isUnit_zero

end w_arith.ValuedFieldExtensions_5.EquivariantVectorCovectorFamily
