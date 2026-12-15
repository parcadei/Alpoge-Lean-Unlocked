module
public import P.DistLeOfRareResidueError_M61427
public import P.NatDegreeHeckePolynomial_M15246
public import P.ExistsPolynomialWithCoeffsInIdeal_M80859

@[expose] public section

open UpperHalfPlane Polynomial ModularForm PolynomialMinor Corollaries_1
open scoped MatrixGroups

namespace PrimeValuations.G
noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S] {l : ℕ}

def exists_bounded_integer_kernel_generators (l : ℕ) (x y z : R) (w : ℕ → R) : R[X] :=
  (C (x ^ (l * l - 1)) * X - C z) * ∏ b ∈ Finset.range l, (X - C (w b)) -
    (C (x ^ (l * l - 1)) * X - C (y ^ l)) * (X ^ l - C y)

theorem map_kernel_polynomial_coeff (φ : R →+* S) (x y z : R) (w : ℕ → R) (k : ℕ) :
    φ ((exists_bounded_integer_kernel_generators l x y z w).coeff k) = (exists_bounded_integer_kernel_generators l (φ x) (φ y) (φ z) fun b ↦ φ (w b)).coeff k := by
  rw [← coeff_map]
  simp [exists_bounded_integer_kernel_generators, Polynomial.map_prod]

theorem double_expansion_relation (hl : l.Prime) (Y : PowerSeries (ZMod l)) :
    exists_bounded_integer_kernel_generators l PowerSeries.X (PowerSeries.expand l hl.ne_zero Y)
      (PowerSeries.expand l hl.ne_zero (PowerSeries.expand l hl.ne_zero Y)) (fun _ ↦ Y) = 0 := by
  have := Fact.mk hl
  have : ExpChar (ZMod l) l := ExpChar.prime hl
  have frob (f : PowerSeries (ZMod l)) : PowerSeries.expand l hl.ne_zero f = f ^ l := by
    simpa [ZMod.frobenius_zmod] using PowerSeries.map_frobenius_expand l hl.ne_zero (f := f)
  have : CharP (PowerSeries (ZMod l)) l :=
    charP_of_injective_algebraMap (algebraMap (ZMod l) (PowerSeries (ZMod l))).injective l
  unfold exists_bounded_integer_kernel_generators
  rw [Finset.prod_const, Finset.card_range, sub_pow_char, ← C_pow, frob, frob, sub_self]

def prime_twisted_series (hl : l.Prime) (c : ℕ → ℤ) (ζ : R) (k : ℕ) : PowerSeries R :=
  (exists_bounded_integer_kernel_generators l PowerSeries.X (PowerSeries.expand l hl.ne_zero (power_series_of_int_coeffs R c))
    (PowerSeries.expand l hl.ne_zero (PowerSeries.expand l hl.ne_zero (power_series_of_int_coeffs R c)))
    (fun b ↦ twisted_coefficient_series c ζ l b)).coeff k

theorem map_cyclotomic_expression (hl : l.Prime) (c : ℕ → ℤ) (ζ : R) (k : ℕ) (φ : R →+* S) :
    PowerSeries.map φ (prime_twisted_series hl c ζ k) = prime_twisted_series hl c (φ ζ) k := by
  simp only [prime_twisted_series, map_kernel_polynomial_coeff, PowerSeries.map_expand, PowerSeries.map_X, map_integral_power_series, map_twisted_power_series]

theorem series_coeff_mem_cyclotomic_ideal (hl : l.Prime) (c : ℕ → ℤ) {ζ : integralClosure ℤ ℂ}
    (hζ : (ζ : ℂ) = Complex.exp (2 * Real.pi * Complex.I / l)) (k n : ℕ) :
    PowerSeries.coeff n (prime_twisted_series hl c ζ k) ∈ Ideal.span {1 - ζ} := by
  set I := Ideal.span {1 - ζ}
  set π := Ideal.Quotient.mk I
  have h_loc_22146 : π ζ = 1 := by
    rw [← map_one π]
    exact (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self _)).symm
  have h_loc_16046 : (l : integralClosure ℤ ℂ ⧸ I) = 0 := by
    have hsum : ∑ i ∈ Finset.range l, ζ ^ i = 0 := Subtype.ext <| by
      push_cast [hζ]
      exact (Complex.isPrimitiveRoot_exp l hl.ne_zero).geom_sum_eq_zero hl.one_lt
    simpa [π, h_loc_22146] using congrArg π hsum
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← PowerSeries.coeff_map]
  rcases subsingleton_or_nontrivial (integralClosure ℤ ℂ ⧸ I) with hR | hR
  · exact Subsingleton.elim _ _
  have := Fact.mk hl
  have : CharP (integralClosure ℤ ℂ ⧸ I) l := (CharP.charP_iff_prime_eq_zero hl).mpr h_loc_16046
  let ι : ZMod l →+* integralClosure ℤ ℂ ⧸ I := ZMod.castHom (dvd_refl l) _
  have h0 : prime_twisted_series hl c (1 : ZMod l) k = 0 := by
    simp only [prime_twisted_series, series_at_one, double_expansion_relation hl, coeff_zero]
  rw [map_cyclotomic_expression, h_loc_22146, ← map_one ι, ← map_cyclotomic_expression, h0, map_zero, map_zero]

theorem series_constant_coeff_eq_zero (hl : l.Prime) {c : ℕ → ℤ} (h0 : c 0 = 1) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ l) (k : ℕ) :
    PowerSeries.coeff 0 (prime_twisted_series hl c ζ k) = 0 := by
  have h1 : IsPrimitiveRoot (ζ ^ (l - 1)) l := by
    refine hζ.pow_of_coprime _ ?_
    obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := Nat.exists_eq_add_one.mpr hl.pos
    simp
  have h2 := X_pow_sub_C_eq_prod h1 hl.pos (one_pow l)
  have e (f : PowerSeries ℂ) : PowerSeries.constantCoeff (PowerSeries.expand l hl.ne_zero f) =
      PowerSeries.constantCoeff f := by
    simp
  have blo_104 : PowerSeries.constantCoeff (power_series_of_int_coeffs ℂ c) = 1 := by
    simp [power_series_of_int_coeffs, h0]
  have hW (b : ℕ) : PowerSeries.constantCoeff (twisted_coefficient_series c ζ l b) = (ζ ^ (l - 1)) ^ b * 1 := by
    simp [twisted_coefficient_series, h0, ← pow_mul, mul_comm]
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, prime_twisted_series, map_kernel_polynomial_coeff]
  simp only [e, blo_104, hW, exists_bounded_integer_kernel_generators, ← h2, one_pow, sub_self, coeff_zero]

def laurent_linear_map (l : ℕ) (τ : ℍ) : ℂ[X] :=
  upper_half_plane_polynomial l τ - (X - C (upper_half_plane_value_2 τ ^ l)) * (X ^ l - C (upper_half_plane_value_2 τ))

theorem has_sum_series_coeff (hl : l.Prime) {c : ℕ → ℤ}
    (hc : ∀ τ : ℍ, HasSum (fun n ↦ (c n : ℂ) * Function.Periodic.qParam 1 τ ^ n)
      (Function.Periodic.qParam 1 τ * upper_half_plane_value_2 τ)) (τ : ℍ) (k : ℕ) :
    ∃ h, HasSum (fun n ↦ PowerSeries.coeff n (prime_twisted_series hl c (Complex.exp (2 * Real.pi * Complex.I / l)) k) *
          Function.Periodic.qParam l τ ^ n) h ∧ h * Function.Periodic.qParam l τ ^ k =
      Function.Periodic.qParam l τ ^ (l * l + l) * (laurent_linear_map l τ).coeff k := by
  have hlo_200 := hl.ne_zero
  have hprim := Complex.isPrimitiveRoot_exp l hlo_200
  set ζ := Complex.exp (2 * Real.pi * Complex.I / l)
  set T := Function.Periodic.qParam l τ with h_arg_14208
  have h_loc_11375 : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hlo_200
  have hT : ‖T‖ < 1 :=
    Function.Periodic.norm_qParam_lt_one (by exact_mod_cast hl.pos) τ.im_pos
  have blo_104 : power_series_of_int_coeffs ℂ c ∈ complex_series_subring := mk_mem_of_summable_q fun τ ↦ (hc τ).summable
  have hE := expand_mem_series_subring hlo_200 blo_104
  have h_loc_108 := expand_mem_series_subring hlo_200 hE
  have hW (b : ℕ) : twisted_coefficient_series c ζ l b ∈ complex_series_subring :=
    mem_series_of_coeff_le blo_104 fun n ↦ by
      simp [twisted_coefficient_series, power_series_of_int_coeffs, hprim.norm'_eq_one hlo_200]
  let local_section_transform_1 : complex_series_subring := (exists_bounded_integer_kernel_generators l ⟨_, power_series_variable_mem⟩ ⟨_, hE⟩ ⟨_, h_loc_108⟩
    fun b ↦ ⟨_, hW b⟩).coeff k
  have h_loc_20812 := map_kernel_polynomial_coeff (l := l) complex_series_subring.subtype ⟨_, power_series_variable_mem⟩
    ⟨_, hE⟩ ⟨_, h_loc_108⟩ (fun b ↦ ⟨_, hW b⟩) k
  simp only [Subring.subtype_apply] at h_loc_20812
  refine ⟨disc_evaluation T hT local_section_transform_1, by rw [prime_twisted_series, ← h_loc_20812]; exact has_sum_power_series_eval hT local_section_transform_1, ?_⟩
  have h_mem_2201 : ((l, 0, 1) : ℕ × ℕ × ℕ) ∈ hecke_representatives l :=
    mem_hecke_representatives_iff.mpr ⟨mul_one l, hlo_200, zero_lt_one⟩
  have h_loc_15134 {b : ℕ} (hb : b < l) : ((1, b, l) : ℕ × ℕ × ℕ) ∈ hecke_representatives l :=
    mem_hecke_representatives_iff.mpr ⟨one_mul l, hlo_200, hb⟩
  have tangent_size_one_of_height_axioms : Function.Periodic.qParam 1 τ = T ^ l := by
    simp only [h_arg_14208, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have h_loc_433 : Function.Periodic.qParam 1 (hecke_action (l, 0, 1) τ) = (T ^ l) ^ l := by
    simp only [h_arg_14208, Function.Periodic.qParam, coe_hecke_action h_mem_2201, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
    simp
  have h_loc_18040 (b : ℕ) (hb : b < l) :
      Function.Periodic.qParam 1 (hecke_action (1, b, l) τ) = ζ ^ b * T := by
    simp only [h_arg_14208, ζ, Function.Periodic.qParam, coe_hecke_action (h_loc_15134 hb),
      ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have six_row_relation_term : disc_evaluation T hT ⟨_, power_series_variable_mem⟩ = T :=
    (has_sum_power_series_eval hT _).unique has_sum_single_one
  have prime_power_residue_family : disc_evaluation T hT ⟨_, hE⟩ = T ^ l * upper_half_plane_value_2 τ :=
    (has_sum_power_series_eval hT _).unique <| has_sum_expand hlo_200 <| by
      simpa [power_series_of_int_coeffs, tangent_size_one_of_height_axioms] using hc τ
  have h_loc_24447 : disc_evaluation T hT ⟨_, h_loc_108⟩ = (T ^ l) ^ l * upper_half_plane_value_2 (hecke_action (l, 0, 1) τ) :=
    (has_sum_power_series_eval hT _).unique <| has_sum_expand hlo_200 <| has_sum_expand hlo_200 <| by
      simpa [power_series_of_int_coeffs, h_loc_433] using hc (hecke_action (l, 0, 1) τ)
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := Nat.exists_eq_add_one.mpr hl.pos
  have parameter_relation_term (b : ℕ) (hb : b < m + 1) :
      disc_evaluation T hT ⟨_, hW b⟩ = T * upper_half_plane_value_2 (hecke_action (1, b, m + 1) τ) := by
    refine (has_sum_power_series_eval hT _).unique ?_
    have := (hc (hecke_action (1, b, m + 1) τ)).mul_left (ζ ^ (b * m))
    rw [h_loc_18040 b hb] at this
    convert this using 1
    · funext n
      have e : n + (m + 1) - 1 = n + m := by omega
      simp only [twisted_coefficient_series, PowerSeries.coeff_mk, e]
      ring
    · rw [show ζ ^ (b * m) * (ζ ^ b * T * upper_half_plane_value_2 (hecke_action (1, b, m + 1) τ)) =
          (ζ ^ (m + 1)) ^ b * (T * upper_half_plane_value_2 (hecke_action (1, b, m + 1) τ)) by ring,
        hprim.pow_eq_one, one_pow, one_mul]
  rw [map_kernel_polynomial_coeff, six_row_relation_term, prime_power_residue_family, h_loc_24447, ← comp_C_mul_X_coeff, ← coeff_C_mul]
  refine congrArg (fun P : ℂ[X] ↦ P.coeff k) (Polynomial.funext fun z ↦ ?_)
  have e : (m + 1) * (m + 1) - 1 = m * (m + 2) := by
    rw [show (m + 1) * (m + 1) = m * (m + 2) + 1 by ring, Nat.add_sub_cancel]
  simp only [exists_bounded_integer_kernel_generators, laurent_linear_map, upper_half_plane_polynomial, eval_comp, eval_mul, eval_sub, eval_C, eval_X, eval_pow, eval_prod, e]
  rw [prod_prime_representatives hl]
  have height_bound_prod : ∏ b ∈ Finset.range (m + 1), (T * z - disc_evaluation T hT ⟨_, hW b⟩) =
      T ^ (m + 1) * ∏ b ∈ Finset.range (m + 1), (z - upper_half_plane_value_2 (hecke_action (1, b, m + 1) τ)) := by
    calc _ = ∏ b ∈ Finset.range (m + 1), T * (z - upper_half_plane_value_2 (hecke_action (1, b, m + 1) τ)) :=
          Finset.prod_congr rfl fun b hb ↦ by rw [parameter_relation_term b (Finset.mem_range.mp hb)]; ring
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [height_bound_prod]
  ring

theorem exists_gram_form_of_smooth_coordinates (hl : l.Prime) {k : ℕ} (hk : k ≤ l) : ∃ e : ℕ → ℤ, (k = l → e l = 0) ∧
    ∀ τ, (laurent_linear_map l τ).coeff k = l * ∑ i ∈ Finset.range (l + 1), (e i : ℂ) * upper_half_plane_value_2 τ ^ i := by
  obtain ⟨c, c0, -, hc⟩ := q_parameter_identity
  have hprim := Complex.isPrimitiveRoot_exp l hl.ne_zero
  let ζ : integralClosure ℤ ℂ := ⟨_, hprim.isIntegral hl.pos⟩
  let D : ℤ[X] := integral_auxiliary_polynomial l k - ((X - C (X ^ l)) * (X ^ l - C X) : ℤ[X][X]).coeff k
  have hD (τ : ℍ) : (laurent_linear_map l τ).coeff k = (D.map (Int.castRingHom ℂ)).eval (upper_half_plane_value_2 τ) := by
    simp only [laurent_linear_map, D, coeff_sub, Polynomial.map_sub, eval_sub, coeff_eq_integral_polynomial_eval]
    congr 1
    rw [eval_map, ← coe_eval₂RingHom, ← coeff_map]
    simp
  have exists_square_decomposition_of_quartic := hl.two_le
  have exi_119 : 0 < l * l := by positivity
  obtain ⟨a, ha⟩ : ∃ a, l * l + l = a + 1 + k := ⟨l * l + l - 1 - k, by omega⟩
  have hE : has_fourier_expansion_1 l a (fun n ↦ PowerSeries.coeff (n + 1) (prime_twisted_series hl c ζ k))
      fun τ ↦ (laurent_linear_map l τ).coeff k := by
    intro τ
    obtain ⟨h, h1, h2⟩ := has_sum_series_coeff hl hc τ k
    have hT : Function.Periodic.qParam l τ ≠ 0 := Complex.exp_ne_zero _
    set T := Function.Periodic.qParam l τ
    have h3 := ((hasSum_nat_add_iff' 1).2 h1).div_const T
    rw [Finset.sum_range_one, series_constant_coeff_eq_zero hl c0 hprim] at h3
    convert h3 using 1
    · funext n
      rw [← PowerSeries.coeff_map, map_cyclotomic_expression, pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hT]
      rfl
    · rw [ha, pow_add, mul_right_comm] at h2
      rw [mul_right_cancel₀ (pow_ne_zero k hT) h2]
      field_simp
      ring
  obtain ⟨P, scaled_corrections_mem_valuation_subring, BinaryPolynomial_1, finite_place_chordal_distance_properties⟩ := exists_polynomial_with_coeffs_in_ideal (Ideal.span {1 - ζ}) hl.pos
    (fun γ τ ↦ by simp only [hD, modular_value_smul]) (fun n ↦ series_coeff_mem_cyclotomic_ideal hl c rfl k _) hE
  have hP : D.map (Int.castRingHom ℂ) = P.map (algebraMap _ ℂ) :=
    polynomial_ext_upper_half_plane fun τ ↦ by rw [← hD, finite_place_chordal_distance_properties, eval_map_algebraMap]
  have hc' (i : ℕ) : ((D.coeff i : ℤ) : integralClosure ℤ ℂ) = P.coeff i := Subtype.ext <| by
    simpa using congrArg (coeff · i) hP
  have hdvd (i : ℕ) : (l : ℤ) ∣ D.coeff i := prime_dvd_of_mem_one_sub_zeta_span hl (ζ := ζ) rfl (hc' i ▸ BinaryPolynomial_1 i)
  choose e he using hdvd
  refine ⟨e, fun h ↦ ?_, fun τ ↦ ?_⟩
  · have : P.natDegree < l := scaled_corrections_mem_valuation_subring.trans_lt (Nat.div_lt_of_lt_mul (by omega))
    have h1 := hc' l
    rw [coeff_eq_zero_of_natDegree_lt this, he, Int.cast_eq_zero] at h1
    simpa [hl.ne_zero] using h1
  · have : P.natDegree < l + 1 := scaled_corrections_mem_valuation_subring.trans_lt (Nat.div_lt_of_lt_mul (by rw [mul_add]; omega))
    rw [finite_place_chordal_distance_properties, aeval_eq_sum_range' this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hc', he, Algebra.smul_def]
    simp [mul_assoc]

theorem product_hecke_translates (hl : l.Prime) (g : ℍ → ℂ) (τ : ℍ) :
    ∏ B, g (hecke_translate l B τ) = ∏ x ∈ hecke_representatives l, g (hecke_action x τ) := by
  rw [prod_prime_representatives hl, Fintype.prod_option, Finset.prod_range]
  simp [hecke_translate, hecke_action]

theorem laurent_linear_map_nat_degree_lt (hl : l.Prime) (τ : ℍ) : (laurent_linear_map l τ).natDegree < l + 1 := by
  have hc : (hecke_representatives l).card = l + 1 := by
    have := prod_prime_representatives hl fun _ ↦ 2
    rw [Finset.prod_const, Finset.prod_const, Finset.card_range, ← pow_succ'] at this
    exact Nat.pow_right_injective (le_refl 2) (by exact_mod_cast this)
  have m1 := upper_half_plane_polynomial_monic l τ
  have dot_product_singleton_words := (monic_X_sub_C (upper_half_plane_value_2 τ ^ l)).mul (monic_X_pow_sub_C (upper_half_plane_value_2 τ) hl.ne_zero)
  have d1 : (upper_half_plane_polynomial l τ).degree = (l + 1 : ℕ) := by
    rw [degree_eq_natDegree m1.ne_zero, nat_degree_upper_half_plane_polynomial, hc]
  have := degree_sub_lt_left (q := (X - C (upper_half_plane_value_2 τ ^ l)) * (X ^ l - C (upper_half_plane_value_2 τ)))
    (by rw [d1, degree_mul, degree_X_sub_C, degree_X_pow_sub_C hl.pos]; push_cast; rw [add_comm]) m1.ne_zero
    (by rw [m1, dot_product_singleton_words])
  rw [d1] at this
  by_cases h : laurent_linear_map l τ = 0
  · simp [h]
  · exact (natDegree_lt_iff_degree_lt h).2 this

theorem exists_scaled_comparison_maps : projective_residue_value := by
  intro l hl
  choose! e e1 e2 using fun k (hk : k ≤ l) ↦ exists_gram_form_of_smooth_coordinates hl hk
  let Ψ : MvPolynomial (Fin 2) ℤ := ∑ k ∈ Finset.range (l + 1), ∑ i ∈ Finset.range (l + 1),
    MvPolynomial.monomial (Finsupp.single 0 i + Finsupp.single 1 k) (e k i)
  have hs : ∀ m ∈ Ψ.support, m 0 ≤ l ∧ m 1 ≤ l ∧ m 0 + m 1 < 2 * l := by
    intro m hm
    obtain ⟨k, hk, hm⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hm)
    obtain ⟨i, hi, hm⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hm)
    rw [MvPolynomial.support_monomial] at hm
    split_ifs at hm with h
    · simp at hm
    rw [Finset.mem_singleton] at hm
    rw [Finset.mem_range] at hk hi
    have : ¬(k = l ∧ i = l) := by
      rintro ⟨rfl, rfl⟩
      exact h (e1 _ le_rfl rfl)
    subst hm
    simp
    omega
  refine ⟨Ψ, fun k ↦ MvPolynomial.degreeOf_le_iff.2 fun m hm ↦ ?_, ?_, fun τ z ↦ ?_⟩
  · fin_cases k
    exacts [(hs m hm).1, (hs m hm).2.1]
  · rw [MvPolynomial.totalDegree, Finset.sup_lt_iff (by simpa using hl.pos)]
    intro m hm
    rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl, Fin.sum_univ_two]
    exact (hs m hm).2.2
  · have h := eval_eq_sum_range' (laurent_linear_map_nat_degree_lt hl τ) z
    rw [product_hecke_translates hl fun t ↦ z - modular_discriminant t]
    simp only [laurent_linear_map, upper_half_plane_polynomial, eval_mul, eval_sub, eval_C, eval_X, eval_pow, eval_prod] at h
    rw [sub_eq_iff_eq_add'] at h
    refine h.trans ?_
    congr 1
    simp only [Ψ, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have := e2 k (by simpa [Nat.lt_succ_iff] using hk) τ
    simp only [laurent_linear_map, upper_half_plane_polynomial] at this
    rw [this, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp [mul_assoc, modular_discriminant, upper_half_plane_value_2]

end
end PrimeValuations.G
