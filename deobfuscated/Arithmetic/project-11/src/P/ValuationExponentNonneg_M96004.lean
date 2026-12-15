import P.PermutedDensityOperator_M66992

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.MarkedSubalgebraFamily
open NumberField IsDedekindDomain

namespace DedekindExtensions

section MarkedSubalgebraFamily
variable {L : Type} [Field L] [NumberField L]

theorem finite_place_valuation_nat_cast_le_one (w : IntegralPolynomialModel.number_field_prime_space L) (n : ℕ) : w.valuation L (n : L) ≤
    1 := by
  simpa using w.valuation_le_one (K := L) (n : 𝓞 L)

theorem valuation_nat_lt_one_iff_mem_prime (w : IntegralPolynomialModel.number_field_prime_space L) (n : ℕ) : w.valuation L (n : L) <
    1 ↔
    (n : 𝓞 L) ∈ w.asIdeal := by
  simpa using w.valuation_lt_one_iff_mem (K := L) (n : 𝓞 L)

theorem nat_cast_not_mem_of_coprime {w : IntegralPolynomialModel.number_field_prime_space L} {q m : ℕ} (hw : IntegralPolynomialModel.height_one_prime_extension_condition w q) (hm :
    Nat.Coprime q m) :
    (m : 𝓞 L) ∉ w.asIdeal := by
  intro h
  have hb := Nat.gcd_eq_gcd_ab q m
  rw [hm.gcd_eq_one] at hb
  have h1 : (1 : 𝓞 L) = (q : 𝓞 L) * ((q.gcdA m : ℤ) : 𝓞 L) + (m : 𝓞 L) *
      ((q.gcdB m : ℤ) : 𝓞 L) := by
    have := congrArg (Int.cast : ℤ → 𝓞 L) hb
    push_cast at this
    exact this
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
    (h1 ▸ w.asIdeal.add_mem (w.asIdeal.mul_mem_right _ hw.2) (w.asIdeal.mul_mem_right _ h)))

theorem specialization_comparison {q : ℕ} (hq : q.Prime) : ∃ w : IntegralPolynomialModel.number_field_prime_space L, IntegralPolynomialModel.height_one_prime_extension_condition w
    q := by
  have hP : (Ideal.span {(q : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hq.ne_zero)).2 (Nat.prime_iff_prime_int.1 hq)
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := 𝓞 L)
      (Ideal.span {(q : ℤ)}) ⊥
    (by
      intro x hx
      simp only [Ideal.under, Ideal.mem_comap, Ideal.mem_bot] at hx
      have : x = 0 := by exact_mod_cast (FaithfulSMul.algebraMap_injective ℤ (𝓞 L))
                           (by simpa using hx)
      simp [this])
  have hmem : (q : 𝓞 L) ∈ Q := by
    have : (q : ℤ) ∈ Ideal.under ℤ Q := hQP ▸ Ideal.mem_span_singleton_self _
    simpa [Ideal.under, Ideal.mem_comap] using this
  refine ⟨⟨Q, hQ, ?_⟩, hq, hmem⟩
  intro h
  rw [h, Ideal.mem_bot] at hmem
  exact hq.ne_zero (by exact_mod_cast hmem)

theorem valuation_factor_pos_of_finite {w : IntegralPolynomialModel.number_field_prime_space L} {q : ℕ} (hw : IntegralPolynomialModel.height_one_prime_extension_condition w q) : 0 <
    IntegralPolynomialModel.submodule_exponent w (q : L) := by
  have h1 : w.valuation L (q : L) < 1 := (valuation_nat_lt_one_iff_mem_prime w q).2 hw.2
  have h0 : w.valuation L (q : L) ≠ 0 := by simp [hw.1.ne_zero]
  rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h1
  simp only [IntegralPolynomialModel.submodule_exponent]
  linarith

theorem submodule_exponent_eq_zero_of_unit {w : IntegralPolynomialModel.number_field_prime_space L} {y : L} (h : w.valuation L y = 1) :
    IntegralPolynomialModel.submodule_exponent w y = 0 := by
  simp [IntegralPolynomialModel.submodule_exponent, h]

theorem valuation_exponent_nonneg {w : IntegralPolynomialModel.number_field_prime_space L} {y : L} (h : w.valuation L y ≤ 1) : 0 ≤
    IntegralPolynomialModel.submodule_exponent w y := by
  by_cases h0 : w.valuation L y = 0
  · simp [IntegralPolynomialModel.submodule_exponent, h0]
  rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_le_exp] at h
  simp only [IntegralPolynomialModel.submodule_exponent]
  linarith

theorem one_lt_valuation_of_negative_exponent {w : IntegralPolynomialModel.number_field_prime_space L} {y : L} (h : IntegralPolynomialModel.submodule_exponent w y < 0) :
    1 < w.valuation L y := by
  by_contra h'
  exact absurd (valuation_exponent_nonneg (not_lt.1 h')) (not_le.2 h)

theorem local_weight_nonneg_of_valuation_le_one {w : IntegralPolynomialModel.number_field_prime_space L} {q : ℕ} {y : L} (hw : IntegralPolynomialModel.height_one_prime_extension_condition w q) (h :
    w.valuation L y ≤ 1) : 0 ≤
    IntegralPolynomialModel.local_valuation_weight w q y :=
  div_nonneg (by exact_mod_cast valuation_exponent_nonneg h) (by exact_mod_cast (valuation_factor_pos_of_finite hw).le)

theorem valuation_ne_one_of_weight_ne_zero {w : IntegralPolynomialModel.number_field_prime_space L} {q : ℕ} {y : L} (h :
    IntegralPolynomialModel.local_valuation_weight w q y ≠ 0) :
    w.valuation L y ≠ 1 := by
  intro h1
  simp [IntegralPolynomialModel.local_valuation_weight, submodule_exponent_eq_zero_of_unit h1] at h

theorem not_lt_of_same_exp_cuts {a b : WithZero (Multiplicative ℤ)} (hb : b ≤ 1)
    (h : ∀ n : ℕ, a ≤ WithZero.exp (-(n : ℤ)) ↔ b ≤ WithZero.exp (-(n : ℤ))) (hab : a < b) :
        False := by
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := ne_bot_of_gt hab
  have exh_100 : b.log ≤ 0 := by
    rw [← WithZero.exp_log analytic_polynomial_condition_of_special_linear, ← WithZero.exp_zero, WithZero.exp_le_exp] at hb
    exact hb
  have ha : a ≤ WithZero.exp (b.log - 1) := by
    by_cases ha0 : a = 0
    · simp [ha0]
    rw [← WithZero.exp_log ha0, WithZero.exp_le_exp]
    rw [← WithZero.exp_log ha0, ← WithZero.exp_log analytic_polynomial_condition_of_special_linear, WithZero.exp_lt_exp] at hab
    omega
  have hn := (h (1 - b.log).toNat).1 (by
    convert ha using 2
    omega)
  rw [← WithZero.exp_log analytic_polynomial_condition_of_special_linear, WithZero.exp_le_exp] at hn
  simp only [WithZero.log_exp] at hn
  omega

variable (g : L ≃ₐ[ℚ] L)

def transform_finite_place (w : IntegralPolynomialModel.number_field_prime_space L) : IntegralPolynomialModel.number_field_prime_space L :=
  HeightOneSpectrum.comap (RingOfIntegers.mapRingEquiv g.toRingEquiv : 𝓞 L →+* 𝓞 L)
    (RingOfIntegers.mapRingEquiv g.toRingEquiv).surjective w

theorem int_valuation_transform (w : IntegralPolynomialModel.number_field_prime_space L) (r : 𝓞 L) :
    (transform_finite_place g w).intValuation r = w.intValuation
        (RingOfIntegers.mapRingEquiv g.toRingEquiv r) := by
  set e := RingOfIntegers.mapRingEquiv g.toRingEquiv
  have key : ∀ n : ℕ, r ∈ (transform_finite_place g w).asIdeal ^ n ↔ e r ∈ w.asIdeal ^ n := by
    intro n
    have h1 : (transform_finite_place g w).asIdeal = Ideal.map e.symm w.asIdeal := by
      rw [← Ideal.comap_symm, RingEquiv.symm_symm]
      rfl
    rw [h1, ← Ideal.map_pow, ← Ideal.comap_symm, RingEquiv.symm_symm, Ideal.mem_comap]
  have h : ∀ n : ℕ, (transform_finite_place g w).intValuation r ≤ WithZero.exp (-(n : ℤ)) ↔
      w.intValuation (e r) ≤ WithZero.exp (-(n : ℤ)) := fun n => by
    rw [HeightOneSpectrum.intValuation_le_pow_iff_mem,
        HeightOneSpectrum.intValuation_le_pow_iff_mem, key]
  rcases lt_trichotomy ((transform_finite_place g w).intValuation r) (w.intValuation (e r)) with hl | hl | hl
  · exact (not_lt_of_same_exp_cuts (w.intValuation_le_one _) h hl).elim
  · exact hl
  · exact (not_lt_of_same_exp_cuts ((transform_finite_place g w).intValuation_le_one _) (fun n => (h n).symm) hl).elim

theorem valuation_transform_finite_place (w : IntegralPolynomialModel.number_field_prime_space L) (y : L) : (transform_finite_place g w).valuation L y =
    w.valuation L (g y) := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) y
  have hg : ∀ r : 𝓞 L, g (algebraMap (𝓞 L) L r) =
      algebraMap (𝓞 L) L (RingOfIntegers.mapRingEquiv g.toRingEquiv r) :=
    fun r => by
      change g.toRingEquiv (r : L) = _
      exact (RingOfIntegers.mapRingEquiv_apply _ r).symm
  rw [map_div₀, map_div₀, map_div₀, hg, hg, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, int_valuation_transform, int_valuation_transform]

theorem exponent_transform_finite_place (w : IntegralPolynomialModel.number_field_prime_space L) (y : L) : IntegralPolynomialModel.submodule_exponent (transform_finite_place g w) y
    = IntegralPolynomialModel.submodule_exponent w (g y) := by
  simp [IntegralPolynomialModel.submodule_exponent, valuation_transform_finite_place]

theorem conjugate_place_weight (w : IntegralPolynomialModel.number_field_prime_space L) (q : ℕ) (y : L) : IntegralPolynomialModel.local_valuation_weight
    (transform_finite_place g w) q y = IntegralPolynomialModel.local_valuation_weight w q (g y) := by
  simp [IntegralPolynomialModel.local_valuation_weight, exponent_transform_finite_place]

theorem prime_extension_transform {w : IntegralPolynomialModel.number_field_prime_space L} {q : ℕ} (hw : IntegralPolynomialModel.height_one_prime_extension_condition w q) :
    IntegralPolynomialModel.height_one_prime_extension_condition (transform_finite_place g w) q := by
  refine ⟨hw.1, ?_⟩
  rw [← valuation_nat_lt_one_iff_mem_prime, valuation_transform_finite_place, map_natCast]
  exact (valuation_nat_lt_one_iff_mem_prime w q).2 hw.2

section rooted_direction_relation
variable {F : Type} [Field F] [NumberField F]

theorem exists_uniform_section_delta (τ : F →ₐ[ℚ] L) {w : IntegralPolynomialModel.number_field_prime_space L} {q : ℕ} (hw : IntegralPolynomialModel.height_one_prime_extension_condition
    w q) :
    ∃ P : IntegralPolynomialModel.number_field_prime_space F, ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (τ y) < 1 := by
  set f := RingOfIntegers.mapRingHom τ.toRingHom
  have hf : ∀ r : 𝓞 F, τ (algebraMap (𝓞 F) F r) = algebraMap (𝓞 L) L (f r) := fun r => by
    change τ.toRingHom (r : F) = _
    exact (RingOfIntegers.mapRingHom_apply _ r).symm
  have eva_108 : w.asIdeal.comap f ≠ ⊥ := by
    intro h
    have hq : (q : 𝓞 F) ∈ w.asIdeal.comap f := by
      rw [Ideal.mem_comap, map_natCast]
      exact hw.2
    rw [h, Ideal.mem_bot] at hq
    exact hw.1.ne_zero (by exact_mod_cast hq)
  let P : IntegralPolynomialModel.number_field_prime_space F := ⟨w.asIdeal.comap f, Ideal.comap_isPrime f w.asIdeal, eva_108⟩
  have aux : ∀ y : F, P.valuation F y ≤ 1 → (P.valuation F y < 1 ↔ w.valuation L (τ y) < 1) := by
    intro y hy
    obtain ⟨n, d, hnd⟩ := P.exists_primeCompl_mul_eq_of_integer (K := F) y hy
    have hd : P.valuation F (algebraMap (𝓞 F) F d) = 1 := (P.valuation_eq_one_iff_notMem).2 d.2
    have hd' : w.valuation L (algebraMap (𝓞 L) L (f d)) = 1 := (w.valuation_eq_one_iff_notMem).2 d.2
    have h1 : P.valuation F y = P.valuation F (algebraMap (𝓞 F) F n) := by
      rw [← hnd, map_mul, hd, mul_one]
    have h2 : w.valuation L (τ y) = w.valuation L (algebraMap (𝓞 L) L (f n)) := by
      rw [← hf, ← hnd, map_mul, map_mul, hf, hd', mul_one]
    rw [h1, h2, P.valuation_lt_one_iff_mem, w.valuation_lt_one_iff_mem]
    rfl
  refine ⟨P, fun y => ?_⟩
  by_cases hy : P.valuation F y ≤ 1
  · exact aux y hy
  have hlt : 1 < P.valuation F y := not_le.1 hy
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hlt
  have hi : P.valuation F y⁻¹ < 1 := by
    rw [map_inv₀]
    exact (inv_lt_one₀ (zero_lt_one.trans hlt)).2 hlt
  have hw' := (aux y⁻¹ hi.le).1 hi
  rw [map_inv₀, map_inv₀] at hw'
  have hτ : τ y ≠ 0 := (map_ne_zero_iff τ τ.toRingHom.injective).2 hy0
  have hgt := (inv_lt_one₀ ((Valuation.pos_iff _).2 hτ)).1 hw'
  exact iff_of_false (not_lt.2 hlt.le) (not_lt.2 hgt.le)

theorem reduced_evaluation_eq_one_iff {K : Type} [Field K]
    (v : Valuation K (WithZero (Multiplicative ℤ))) {y : K}
    (hy : y ≠ 0) : v y = 1 ↔ ¬ v y < 1 ∧ ¬ v y⁻¹ < 1 := by
  have hpos : 0 < v y := (Valuation.pos_iff v).2 hy
  rw [map_inv₀, inv_lt_one₀ hpos]
  constructor
  · intro h
    simp [h]
  · rintro ⟨h1, h2⟩
    exact le_antisymm (not_lt.1 h2) (not_lt.1 h1)

theorem valuation_eq_one_iff_2 {P : IntegralPolynomialModel.number_field_prime_space F} {w : IntegralPolynomialModel.number_field_prime_space L} {τ
    : F →ₐ[ℚ] L}
    (hP : ∀ y, P.valuation F y < 1 ↔ w.valuation L (τ y) < 1) {y : F} (hy : y ≠ 0) :
    P.valuation F y = 1 ↔ w.valuation L (τ y) = 1 := by
  rw [reduced_evaluation_eq_one_iff _ hy, reduced_evaluation_eq_one_iff _
    ((map_ne_zero_iff τ τ.toRingHom.injective).2 hy), hP, hP, map_inv₀]

theorem finrank_le_card_galois_group [IsGalois ℚ L] (τ : F →ₐ[ℚ] L) : Module.finrank ℚ F ≤
    Nat.card (L ≃ₐ[ℚ] L) := by
  rw [IsGalois.card_aut_eq_finrank]
  exact LinearMap.finrank_le_finrank_of_injective (f := τ.toLinearMap) τ.toRingHom.injective

def embedding_permutation {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] L)) (γ : L ≃ₐ[ℚ] L) : Equiv.Perm (Fin d) where
  toFun i := σ.symm ((γ : L →ₐ[ℚ] L).comp (σ i))
  invFun i := σ.symm ((γ.symm : L →ₐ[ℚ] L).comp (σ i))
  left_inv i := by
    apply σ.injective
    ext y
    simp
  right_inv i := by
    apply σ.injective
    ext y
    simp

theorem automorphism_embedding_apply {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] L)) (γ : L ≃ₐ[ℚ] L) (i : Fin d) (y : F) :
    γ (σ i y) = σ (embedding_permutation σ γ i) y := by
  simp [embedding_permutation]

end rooted_direction_relation

theorem valuation_root_of_unity_1 {w : IntegralPolynomialModel.number_field_prime_space L} {u : L} {N : ℕ} (hN : N ≠ 0) (hu : u ^ N = 1) :
    w.valuation L u = 1 := by
  have h := congrArg (w.valuation L) hu
  rw [map_pow, map_one] at h
  exact (pow_eq_one_iff_left hN).1 h

theorem fixes_root_of_unity_of_coprime {w : IntegralPolynomialModel.number_field_prime_space L} {q N : ℕ} {γ : L ≃ₐ[ℚ] L} {ζ : L} (hw :
    IntegralPolynomialModel.height_one_prime_extension_condition w q) (hγ : IntegralPolynomialModel.faltings_field_condition w γ)
    (hN : Nat.Coprime q N) (lie_103 : N ≠ 0) (hζ : ζ ^ N = 1) : γ ζ = ζ := by
  have prime_measure_eq_1 : ζ ≠ 0 := by
    rintro rfl
    simp [lie_103] at hζ
  by_contra eva_108
  set δ := γ ζ / ζ with hδ
  have h_loc_17525 : δ ^ N = 1 := by
    rw [hδ, div_pow, ← map_pow, hζ, map_one, div_one]
  have hδ1 : δ ≠ 1 := fun h => eva_108 ((div_eq_one_iff_eq prime_measure_eq_1).1 h)
  have h_lt_821 : w.valuation L (1 - δ) < 1 := by
    have h : 1 - δ = -(γ ζ - ζ) / ζ := by
      rw [hδ]
      field_simp
      ring
    rw [h, map_div₀, Valuation.map_neg, valuation_root_of_unity_1 lie_103 hζ, div_one]
    exact hγ ζ (valuation_root_of_unity_1 lie_103 hζ).le
  have hsum : (N : L) = ∑ j ∈ Finset.range N, (1 - δ ^ j) := by
    rw [Finset.sum_sub_distrib, geom_sum_eq hδ1, h_loc_17525]
    simp
  have hlt : w.valuation L (N : L) < 1 := by
    rw [hsum]
    refine Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_
    rw [← mul_neg_geom_sum, map_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_right' (Valuation.map_sum_le _ fun i _ => ?_)) h_lt_821
    rw [valuation_root_of_unity_1 lie_103 (u := δ ^ i) (by rw [← pow_mul, mul_comm, pow_mul, h_loc_17525, one_pow])]
  exact nat_cast_not_mem_of_coprime hw hN ((valuation_nat_lt_one_iff_mem_prime w N).1 hlt)

def finite_place_factor (w : IntegralPolynomialModel.number_field_prime_space L) (q : ℕ) : NNReal := ⟨Real.exp (1 / IntegralPolynomialModel.submodule_exponent w
    (q : L)), (Real.exp_pos _).le⟩

theorem one_lt_prime_scale {w : IntegralPolynomialModel.number_field_prime_space L} {q : ℕ} (hw : IntegralPolynomialModel.height_one_prime_extension_condition w q) : 1 <
    finite_place_factor w q := by
  rw [← NNReal.coe_lt_coe]
  show (1 : ℝ) < Real.exp (1 / IntegralPolynomialModel.submodule_exponent w (q : L))
  exact lt_of_eq_of_lt Real.exp_zero.symm
      (Real.exp_lt_exp.2 (div_pos one_pos (by exact_mod_cast valuation_factor_pos_of_finite hw)))

theorem transported_local_weight {w : IntegralPolynomialModel.number_field_prime_space L} {q : ℕ} (hw : IntegralPolynomialModel.height_one_prime_extension_condition w q) {y : L}
    (hy : y ≠ 0) :
    -Real.log (w.adicAbv (one_lt_prime_scale hw) y) = IntegralPolynomialModel.local_valuation_weight w q y := by
  have wed_100 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  show -Real.log ((WithZeroMulInt.toNNReal (ne_zero_of_lt (one_lt_prime_scale hw)) (w.valuation L y) :
      NNReal) : ℝ) = _
  rw [WithZeroMulInt.toNNReal_neg_apply _ wed_100, NNReal.coe_zpow]
  have h1 : (WithZero.unzero wed_100).toAdd = WithZero.log (w.valuation L y) := by
    conv_rhs => rw [← WithZero.coe_unzero wed_100]
    rfl
  rw [h1, Real.log_zpow, show ((finite_place_factor w q : NNReal) : ℝ) = Real.exp (1 / IntegralPolynomialModel.submodule_exponent w (q
      : L)) from rfl,
      Real.log_exp]
  simp only [IntegralPolynomialModel.local_valuation_weight, IntegralPolynomialModel.submodule_exponent]
  push_cast
  ring

theorem finite_local_value_lower_bound {w : IntegralPolynomialModel.number_field_prime_space L} {q : ℕ} (hw : IntegralPolynomialModel.height_one_prime_extension_condition w q) (z : L) :
    max (IntegralPolynomialModel.local_valuation_weight w q z) 0 + IntegralPolynomialModel.local_valuation_weight w q (1 - z) ≤
        IntegralPolynomialModel.local_value (IntegralPolynomialModel.local_valuation_weight w q) z := by
  unfold IntegralPolynomialModel.local_value
  rcases le_or_gt 0 (IntegralPolynomialModel.local_valuation_weight w q z) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith : -IntegralPolynomialModel.local_valuation_weight w q z ≤ 0)]
    linarith [le_max_left (IntegralPolynomialModel.local_valuation_weight w q (1 - z)) 0]
  have h_loc_11950 : IntegralPolynomialModel.submodule_exponent w z < 0 := by
    by_contra hc
    exact absurd h (not_lt.2 (div_nonneg (by exact_mod_cast not_lt.1 hc)
        (by exact_mod_cast (valuation_factor_pos_of_finite hw).le)))
  have h1 : w.valuation L (1 - z) = w.valuation L z :=
    Valuation.map_sub_eq_of_lt_right (w.valuation L) (by rw [map_one]; exact one_lt_valuation_of_negative_exponent h_loc_11950)
  have h2 : IntegralPolynomialModel.local_valuation_weight w q (1 - z) = IntegralPolynomialModel.local_valuation_weight w q z :=
      by simp [IntegralPolynomialModel.local_valuation_weight, IntegralPolynomialModel.submodule_exponent, h1]
  rw [h2, max_eq_right h.le, max_eq_left (by linarith : 0 ≤ -IntegralPolynomialModel.local_valuation_weight w q z)]
  linarith

theorem archimedean_local_value_lower_bound (φ : L →+* ℂ) (z : L) :
    max (-Real.log ‖φ z‖) 0 + -Real.log ‖φ (1 - z)‖ - Real.log 2 ≤
        IntegralPolynomialModel.local_value (fun y => -Real.log ‖φ y‖) z := by
  unfold IntegralPolynomialModel.local_value
  have hab : ‖φ z‖ ≤ 1 + ‖φ (1 - z)‖ := by
    have := norm_sub_le (1 : ℂ) (φ (1 - z))
    simpa [map_sub] using this
  have exc_100 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have key : max (Real.log ‖φ z‖) 0 ≤ max (Real.log ‖φ (1 - z)‖) 0 + Real.log 2 := by
    rcases le_or_gt ‖φ z‖ 1 with ha | ha
    · rw [max_eq_right (Real.log_nonpos (norm_nonneg _) ha)]
      linarith [le_max_right (Real.log ‖φ (1 - z)‖) 0]
    rw [max_eq_left (Real.log_nonneg ha.le)]
    rcases le_or_gt ‖φ (1 - z)‖ 1 with hb | hb
    · have : Real.log ‖φ z‖ ≤ Real.log 2 := Real.log_le_log (by linarith) (by linarith)
      linarith [le_max_right (Real.log ‖φ (1 - z)‖) 0]
    · have : Real.log ‖φ z‖ ≤ Real.log (2 * ‖φ (1 - z)‖) :=
          Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul (by norm_num) (by linarith)] at this
      linarith [le_max_left (Real.log ‖φ (1 - z)‖) 0]
  have e1 : max (-Real.log ‖φ (1 - z)‖) 0 =
      max (Real.log ‖φ (1 - z)‖) 0 - Real.log ‖φ (1 - z)‖ := by
    rcases le_total (Real.log ‖φ (1 - z)‖) 0 with hc | hc
    · rw [max_eq_left (by linarith), max_eq_right hc]
      ring
    · rw [max_eq_right (by linarith), max_eq_left hc]
      ring
  rw [e1, neg_neg]
  linarith

def tuple_exceptional_places (y : L) : Set Nat.Primes := {q | ∃ w : IntegralPolynomialModel.number_field_prime_space L, IntegralPolynomialModel.height_one_prime_extension_condition w q
    ∧ w.valuation L y ≠ 1}

theorem exceptional_places_finite {y : L} (hy : y ≠ 0) : (tuple_exceptional_places y).Finite := by
  have hsub : tuple_exceptional_places y ⊆ ⋃ w ∈ HeightOneSpectrum.Support (𝓞 L) y ∪ HeightOneSpectrum.Support
      (𝓞 L) y⁻¹, {q : Nat.Primes | IntegralPolynomialModel.height_one_prime_extension_condition w q} := by
    rintro q ⟨w, hw, wed_100⟩
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, exists_prop]
    refine ⟨w, ?_, hw⟩
    rcases lt_or_gt_of_ne wed_100 with h | h
    · right
      show 1 < w.valuation L y⁻¹
      rw [map_inv₀]
      exact (one_lt_inv₀ ((Valuation.pos_iff _).2 hy)).2 h
    · exact Or.inl h
  refine Set.Finite.subset (Set.Finite.biUnion ((HeightOneSpectrum.Support.finite _ y).union
    (HeightOneSpectrum.Support.finite _ y⁻¹)) fun w _ => Set.Subsingleton.finite ?_) hsub
  intro q hq q' hq'
  by_contra eva_108
  have hc : Nat.Coprime q q' := (Nat.coprime_primes q.2 q'.2).2 fun h => eva_108 (Subtype.ext h)
  exact nat_cast_not_mem_of_coprime hq hc hq'.2

theorem local_weight_eq_zero_off_exceptional {y : L} {w : IntegralPolynomialModel.number_field_prime_space L} {q : Nat.Primes} (hw :
    IntegralPolynomialModel.height_one_prime_extension_condition w q)
    (hq : q ∉ tuple_exceptional_places y) :
    IntegralPolynomialModel.local_valuation_weight w q y = 0 := by
  by_contra h
  exact hq ⟨w, hw, valuation_ne_one_of_weight_ne_zero h⟩

def local_height_term (w : IntegralPolynomialModel.number_field_prime_space L) (y : L) (e : ℕ) : ℝ :=
  if w.valuation L y = 1 ∧ w.valuation L (1 - y) = 1 then 1 - 1 / (e : ℝ) else 1

theorem local_height_term_nonneg (w : IntegralPolynomialModel.number_field_prime_space L) (y : L) (e : ℕ) : 0 ≤ local_height_term w y e := by
  unfold local_height_term
  split_ifs
  · have : 1 / (e : ℝ) ≤ 1 := by
      rcases Nat.eq_zero_or_pos e with h | h
      · simp [h]
      · exact div_le_one_of_le₀ (by exact_mod_cast h) (by positivity)
    linarith
  · norm_num

theorem local_tensor_height_le_one {d s : ℕ} (ζ : L) (x : Fin d → L) (w : IntegralPolynomialModel.number_field_prime_space L) (H : Fin s
    → IntegralPolynomialModel.TensorDensityOperator d) :
    IntegralPolynomialModel.local_tensor_height ζ x w H ≤ 1 := by
  unfold IntegralPolynomialModel.local_tensor_height
  split_ifs <;> norm_num

omit [NumberField L] in
theorem specialization_of_discriminant_ne_zero {d s : ℕ} {ζ : L} {x : Fin d → L} {transfer_invariant_valuation_predicate : Fin d → Fin s → L}
    {H : Fin s → IntegralPolynomialModel.TensorDensityOperator d}
    (blo_104 : IntegralPolynomialModel.complement_jacobian ζ x transfer_invariant_valuation_predicate H ≠ 0) (a : Fin s) : (H a).exists_valuation_adapted_coordinates ζ x ≠ 0 := by
  intro h
  apply blo_104
  unfold IntegralPolynomialModel.complement_jacobian
  exact Matrix.det_eq_zero_of_row_eq_zero a fun j => by simp [h]

end MarkedSubalgebraFamily

theorem galois_embedding_estimate (h_loc_20356 : IntegralPolynomialModel.dedekind_field_condition_3) (hFI : IntegralCoordinates_2.integral_polynomial_norm_condition)
    (hIP : IntegralPolynomialModel.automorphism_pow_fixes_embedding) (h_ne_zero_522 : IntegralPolynomialModel.dedekind_norm_property)
    (h_loc_6968 : IntegralPolynomialModel.integral_ideal_bound) {L F : Type} [Field L] [NumberField L] [IsGalois ℚ L] [Field F]
    [NumberField F] {d s : ℕ}
    (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (ζ : L) (transfer_invariant_valuation_predicate : Fin d → Fin s → L) (A : Fin s → Fin d)
    (hgen : IntegralPolynomialModel.DifferentialCoordinateSystem ζ (fun i => σ i x₀) transfer_invariant_valuation_predicate) (dif_105 : (Matrix.of fun a => transfer_invariant_valuation_predicate (A a)).det ≠ 0)
    (h_le_3399 : d ≤ Nat.card (L ≃ₐ[ℚ] L)) {W : IntegralPolynomialModel.number_field_prime_space L} {q : ℕ} (hW : IntegralPolynomialModel.height_one_prime_extension_condition
        W q) (P : Fin d → IntegralPolynomialModel.number_field_prime_space F)
    (hP : ∀ i y, (P i).valuation F y < 1 ↔ W.valuation L (σ i y) < 1) :
    ∃ H : Fin s → IntegralPolynomialModel.TensorDensityOperator d, (IntegralPolynomialModel.complement_jacobian ζ
        (fun i => σ i x₀) transfer_invariant_valuation_predicate H ≠ 0 ∧ (∀ a, (H a).valuation_weight_bound) ∧
      (q ≤ Nat.card (L ≃ₐ[ℚ] L) → ∀ a, (H a).perm = 1) ∧
      (Nat.card (L ≃ₐ[ℚ] L) < q → ∃ γ π, IntegralPolynomialModel.place_automorphism_condition W γ ∧ IntegralPolynomialModel.ContinuousAutomorphismLift ζ
          (fun i => σ i x₀) γ π ∧ ∀ a,
      (H a).perm = π)) ∧ ∑ a, (IntegralPolynomialModel.local_value (IntegralPolynomialModel.local_valuation_weight W q) (σ (A a) x₀) -
          local_height_term W (σ (A a) x₀)
          (IntegralPolynomialModel.submodule_exponent (P (A a)) (q : F)).toNat) -
        (if q ≤ Nat.card (L ≃ₐ[ℚ] L) then s * (Real.log 2 + IntegralPolynomialModel.local_valuation_weight W q
            (d.factorial : L)) + 1 else 0) -
        IntegralPolynomialModel.local_valuation_weight W q (Matrix.of fun a => transfer_invariant_valuation_predicate (A a)).det ≤
      -IntegralPolynomialModel.local_valuation_weight W q (IntegralPolynomialModel.complement_jacobian ζ
          (fun i => σ i x₀) transfer_invariant_valuation_predicate H) - IntegralPolynomialModel.local_tensor_height ζ (fun i => σ i x₀) W H := by
  by_cases hq : q ≤ Nat.card (L ≃ₐ[ℚ] L)
  · obtain ⟨H, hH, blo_104, hineq⟩ := h_loc_6968 L ζ (fun i => σ i x₀) transfer_invariant_valuation_predicate A
        (W.adicAbv (one_lt_prime_scale hW)) hgen.ne dif_105
    refine ⟨H, ⟨blo_104, fun a => (hH a).2, fun _ a => (hH a).1, fun h => absurd h (not_lt.2 hq)⟩, ?_⟩
    simp only [hq, ↓reduceIte]
    have h_loc_8932 : ∑ a, IntegralPolynomialModel.local_value
        (fun y => -Real.log (W.adicAbv (one_lt_prime_scale hW) y)) (σ (A a) x₀) =
        ∑ a, IntegralPolynomialModel.local_value (IntegralPolynomialModel.local_valuation_weight W q) (σ (A a) x₀) := Finset.sum_congr
            rfl fun a _ => by
      unfold IntegralPolynomialModel.local_value
      dsimp only
      rw [transported_local_weight hW (hgen.ne _).1, transported_local_weight hW (sub_ne_zero.2 (hgen.ne _).2.symm)]
    have hfac : Real.log (W.adicAbv (one_lt_prime_scale hW) ((d.factorial : ℕ) : L)) =
        -IntegralPolynomialModel.local_valuation_weight W q (d.factorial : L) := by
      rw [← transported_local_weight hW (Nat.cast_ne_zero.2 d.factorial_ne_zero)]
      ring
    have hD : -Real.log (W.adicAbv (one_lt_prime_scale hW) (Matrix.of fun a => transfer_invariant_valuation_predicate (A a)).det) =
        IntegralPolynomialModel.local_valuation_weight W q (Matrix.of fun a => transfer_invariant_valuation_predicate (A a)).det := transported_local_weight hW dif_105
    have hJ' : Real.log (W.adicAbv (one_lt_prime_scale hW) (IntegralPolynomialModel.complement_jacobian ζ
        (fun i => σ i x₀) transfer_invariant_valuation_predicate H)) =
        -IntegralPolynomialModel.local_valuation_weight W q (IntegralPolynomialModel.complement_jacobian ζ (fun i => σ i x₀) transfer_invariant_valuation_predicate H) := by
      rw [← transported_local_weight hW blo_104]
      ring
    rw [h_loc_8932, hfac, hD, hJ'] at hineq
    have hr : ∑ a, (IntegralPolynomialModel.local_value (IntegralPolynomialModel.local_valuation_weight W q) (σ (A a) x₀) - local_height_term W (σ
        (A a) x₀)
        (IntegralPolynomialModel.submodule_exponent (P (A a)) (q : F)).toNat) ≤ ∑ a, IntegralPolynomialModel.local_value
            (IntegralPolynomialModel.local_valuation_weight W q) (σ (A a) x₀) :=
      Finset.sum_le_sum fun a _ => by linarith [local_height_term_nonneg W (σ (A a) x₀)
                                        (IntegralPolynomialModel.submodule_exponent (P (A a)) (q : F)).toNat]
    linarith [local_tensor_height_le_one ζ (fun i => σ i x₀) W H]
  · have h_lt_377 : Nat.card (L ≃ₐ[ℚ] L) < q := not_le.1 hq
    obtain ⟨γ, hγ⟩ := h_loc_20356 L W q hW h_lt_377
    have hcop : Nat.Coprime q d.factorial :=
      (Nat.Prime.coprime_iff_not_dvd hW.1).2 fun h => by
        have := (Nat.Prime.dvd_factorial hW.1).1 h
        omega
    have h_loc_22567 : IntegralPolynomialModel.ContinuousAutomorphismLift ζ (fun i => σ i x₀) γ (embedding_permutation σ γ) :=
      ⟨fixes_root_of_unity_of_coprime hW hγ.1 hcop d.factorial_ne_zero hgen.prim.pow_eq_one, fun i =>
          automorphism_embedding_apply σ γ i x₀⟩
    have h_loc_3991 : ∀ i, IntegralPolynomialModel.height_one_prime_extension_condition (P i) q := fun i =>
        ⟨hW.1, (valuation_nat_lt_one_iff_mem_prime (P i) q).1 ((hP i q).2 (by
      rw [map_natCast]
      exact (valuation_nat_lt_one_iff_mem_prime W q).2 hW.2))⟩
    have he : ∀ i, 0 < (IntegralPolynomialModel.submodule_exponent (P i) (q : F)).toNat ∧ (γ ^ (IntegralPolynomialModel.submodule_exponent (P i)
        (q : F)).toNat) (σ i x₀) =
        σ i x₀ := fun i =>
      ⟨by have := valuation_factor_pos_of_finite (h_loc_3991 i); omega, hIP L F (σ i) W (P i) q γ hW hγ (hP i) x₀⟩
    obtain ⟨H, hH, blo_104, hineq⟩ := h_ne_zero_522 hFI L ζ (fun i => σ i x₀) transfer_invariant_valuation_predicate A W q γ (embedding_permutation σ γ)
      (fun i => (IntegralPolynomialModel.submodule_exponent (P i) (q : F)).toNat) hgen hW
          (lt_of_le_of_lt h_le_3399 h_lt_377) hγ h_loc_22567 he dif_105
    refine ⟨H, ⟨blo_104, fun a => (hH a).2, fun h => absurd h hq, fun _ =>
        ⟨γ, embedding_permutation σ γ, hγ, h_loc_22567, fun a => (hH a).1⟩⟩, ?_⟩
    simp only [hq, ↓reduceIte, local_height_term]
    linarith

theorem determinant_transfer_identity (h_loc_6968 : IntegralPolynomialModel.integral_ideal_bound) {L : Type} [Field L] [NumberField L] {d s : ℕ} (ζ :
    L)
    (x : Fin d → L)
    (transfer_invariant_valuation_predicate : Fin d → Fin s → L) (A : Fin s → Fin d) (hx : ∀ i, x i ≠ 0 ∧ x i ≠ 1)
    (dif_105 : (Matrix.of fun a => transfer_invariant_valuation_predicate (A a)).det ≠ 0) (φ : L →+* ℂ) :
    ∃ H : Fin s → IntegralPolynomialModel.TensorDensityOperator d, (IntegralPolynomialModel.complement_jacobian ζ x transfer_invariant_valuation_predicate H ≠ 0 ∧ ∀ a, (H a).perm = 1 ∧ (H
        a).valuation_weight_bound) ∧
      ∑ a, IntegralPolynomialModel.local_value (fun y => -Real.log ‖φ y‖) (x (A a)) - s *
        (Real.log 2 - Real.log (d.factorial : ℝ)) + Real.log ‖φ (Matrix.of fun a => transfer_invariant_valuation_predicate (A a)).det‖ ≤
            Real.log ‖φ (IntegralPolynomialModel.complement_jacobian ζ x transfer_invariant_valuation_predicate H)‖ := by
  obtain ⟨H, hH, blo_104, hineq⟩ := h_loc_6968 L ζ x transfer_invariant_valuation_predicate A (NumberField.place φ) hx dif_105
  refine ⟨H, ⟨blo_104, hH⟩, ?_⟩
  simp only [NumberField.place_apply, map_natCast, Complex.norm_natCast] at hineq
  linarith

end DedekindExtensions
end ExplicitBounds_1.NumberFieldPolynomials_7.MarkedSubalgebraFamily
