import P.DerivationEstimateOfSquarefree_M09587

noncomputable section
namespace ExplicitBounds_1.NumberFieldPlaces_1
open w_arith w_arith.PlaneModel_1
open NumberField Polynomial IntermediateField Module WithZero w_arith.D

private lemma valuation_eval2_le_one {Ω R : Type} [Field Ω] [CommSemiring R] (v : Valuation Ω ℤᵐ⁰)
    (f : R →+* Ω) (hf : ∀ a, v (f a) ≤ 1) {x : Ω} (hx : v x ≤ 1) (p : R[X]) :
    v (p.eval₂ f x) ≤ 1 := by
  rw [eval₂_eq_sum_range]
  refine v.map_sum_le fun n _ => ?_
  rw [v.map_mul, v.map_pow]
  exact mul_le_one' (hf _) (pow_le_one' hx n)

private lemma place_algebra_map_le_one_2 {Ω : Type} [Field Ω] [Algebra Alg_100 Ω] (v : Place_1 Ω)
    (a : Alg_100) : v.1 (algebraMap Alg_100 Ω a) ≤ 1 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · exact (v.2.2 a ha).le

private lemma homogeneous_derivation_valuation_bound {K : Type} [Field K] [NumberField K] {Ω : Type} [Field Ω]
    [Algebra Alg_100 Ω] (v : Place_1 Ω) (i : K →+* Alg_100) {t y : Ω} (ht : v.1 t ≤ 1) (hy : v.1 y ≤ 1)
    (P : (𝓞 K)[X][X]) : v.1 (value_1 ((algebraMap Alg_100 Ω).comp i) t y P) ≤ 1 :=
  valuation_eval2_le_one v.1 _ (fun p => valuation_eval2_le_one v.1 _
    (fun a => by simpa using place_algebra_map_le_one_2 v (i a)) ht p) hy P

private lemma eval_constant_polynomial {K : Type} [Field K] [NumberField K] {Ω : Type} [Field Ω] [Algebra Alg_100 Ω]
    (i : K →+* Alg_100) (t y : Ω) (P : (𝓞 K)[X]) :
    value_1 ((algebraMap Alg_100 Ω).comp i) t y (.C P) =
      aeval t (P.map (i.comp (algebraMap (𝓞 K) K))) := by
  simp [value_1, aeval_def, eval₂_map, RingHom.comp_assoc]

private lemma parameter_le_one_of_over {Ω : Type} [Field Ω] [Algebra Alg_100 Ω] (C : FixedPairDecomposition Ω) {v : Place_1 Ω}
    {b : Alg_100} {e : ℕ} (wed_100 : C.Over v b e) : v.1 C.t ≤ 1 := by
  have h : v.1 (C.t - algebraMap Alg_100 Ω b) ≤ 1 := by
    rw [wed_100.2, ← exp_zero, exp_le_exp]
    omega
  simpa using v.1.map_add_le h (place_algebra_map_le_one_2 v b)

private lemma valuation_extension_of_independent {Ω : Type} [Field Ω] [Algebra Alg_100 Ω] (C : FixedPairDecomposition Ω) {v : Place_1 Ω}
    {b : Alg_100} {e : ℕ} (wed_100 : C.Over v b e) {Q : Alg_100[X]} (hQ : Q.eval b ≠ 0) :
    v.1 (aeval C.t Q) = 1 := by
  have hsplit := modByMonic_add_div Q (X - Polynomial.C b)
  rw [modByMonic_X_sub_C_eq_C_eval] at hsplit
  rw [← hsplit, map_add, map_mul, map_sub, aeval_C, aeval_X, aeval_C]
  have h1 : v.1 (algebraMap Alg_100 Ω (Q.eval b)) = 1 := v.2.2 _ hQ
  rw [v.1.map_add_eq_of_lt_left, h1]
  rw [h1, v.1.map_mul, wed_100.2]
  have hq : v.1 (aeval C.t (Q /ₘ (X - Polynomial.C b))) ≤ 1 := by
    rw [aeval_def]
    exact valuation_eval2_le_one v.1 _ (place_algebra_map_le_one_2 v) (parameter_le_one_of_over C wed_100) _
  calc exp (-(e : ℤ)) * v.1 (aeval C.t (Q /ₘ (X - Polynomial.C b))) ≤
        exp (-(e : ℤ)) * 1 := by gcongr
    _ < 1 := by rw [mul_one, ← exp_zero, exp_lt_exp]; have := wed_100.1; omega

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ} (M : ProjectiveImageCriterion K δ Λ) (i : K →+* Alg_100)
  {Ω : Type} [Field Ω] [Algebra Alg_100 Ω] (C : FixedPairDecomposition Ω) (y : Ω)

theorem ProjectiveImageCriterion.algebraic_coefficient_compatibility (h_loc_22416 : number_field_subextension_condition_1) (hPK : intermediate_field_height_condition_5) (hN : bounded_polynomial_numerator_exists)
    (hg : M.DifferentialCoordinateSystem i C y) {A : (𝓞 K)[X][X]} {L : ℝ} (hA : Sized_1 A (2 * δ ^ 3) L) :
    IsIntegral (Algebra.adjoin Alg_100 {C.t})
      (C.map_coefficients_of_algebra_compatibility (value_1 ((algebraMap Alg_100 Ω).comp i) C.t y (.C M.R)) δ (2 * δ ^ 4)
        (value_1 ((algebraMap Alg_100 Ω).comp i) C.t y A /
          value_1 ((algebraMap Alg_100 Ω).comp i) C.t y (.C M.Δ))) := by
  refine (h_loc_22416 Ω C).2.2.2 _ fun v hvt => ?_
  obtain ⟨b, e, wed_100⟩ := (h_loc_22416 Ω C).1 v hvt
  have he : e ≤ δ := ((h_loc_22416 Ω C).2.1 v b e wed_100).trans (M.residue_degree_bounds i C y hg).2
  have hy : v.1 y ≤ 1 := C.valuation_le_one_of_is_integral_of_bounded hvt (M.integral_and_dominant_of_flat_pullback i C y hg)
  set j : 𝓞 K →+* Alg_100 := i.comp (algebraMap (𝓞 K) K) with hj
  have h_ne_zero_829 : M.Δ.map j ≠ 0 :=
    (Polynomial.map_ne_zero_iff (f := j) (by
      rw [hj, RingHom.coe_comp]
      exact i.injective.comp (FaithfulSMul.algebraMap_injective (𝓞 K) K))).2 M.ne_zero
  set m := (M.Δ.map j).rootMultiplicity b with hm
  have h_loc_17330 : v.1 (value_1 ((algebraMap Alg_100 Ω).comp i) C.t y (.C M.Δ)) = exp (-((e * m : ℕ) : ℤ)) := by
    rw [eval_constant_polynomial, ← hj]
    conv_lhs => rw [← pow_mul_divByMonic_rootMultiplicity_eq (M.Δ.map j) b]
    rw [map_mul, map_pow, map_sub, aeval_X, aeval_C, v.1.map_mul, v.1.map_pow, wed_100.2,
      valuation_extension_of_independent C wed_100 (eval_divByMonic_pow_rootMultiplicity_ne_zero b h_ne_zero_829), mul_one,
      ← exp_nsmul]
    congr 1
    rw [nsmul_eq_mul, hm]
    push_cast
    ring
  by_cases hb : (M.Δ.map j).eval b = 0
  · have hm' : m ≤ 2 * δ ^ 3 := by
      classical
      rw [hm, ← count_roots]
      refine (Multiset.count_le_card _ _).trans ((card_roots' _).trans (natDegree_map_le.trans ?_))
      simpa using (M.sized.2.2.1.2 0).1
    have hem : e * m ≤ 2 * δ ^ 4 :=
      calc e * m ≤ δ * (2 * δ ^ 3) := Nat.mul_le_mul he hm'
        _ = 2 * δ ^ 4 := by ring
    rw [eval_constant_polynomial i C.t y M.R, ← hj]
    have hlo_118 : (M.R.map j).eval b = 0 := by
      obtain ⟨n, hn⟩ := M.zeros
      have h := Polynomial.map_dvd i hn
      rw [Polynomial.map_pow, Polynomial.map_map, Polynomial.map_map, ← hj] at h
      have h0 := eval_eq_zero_of_dvd_of_eval_eq_zero h hb
      rw [eval_pow] at h0
      exact (pow_eq_zero_iff'.1 h0).1
    refine (hPK Ω C v b e δ (2 * δ ^ 4) (M.R.map j) _ wed_100 he hlo_118 ?_).1 ?_
    · have hs : (M.R.map j).Separable := by
        have := M.separable.map (f := i)
        rwa [Polynomial.map_map, ← hj] at this
      exact hs.eval₂_derivative_ne_zero (RingHom.id Alg_100) hlo_118
    · rw [map_div₀, h_loc_17330, div_eq_mul_inv, ← exp_neg, neg_neg]
      exact (mul_le_of_le_one_left' (homogeneous_derivation_valuation_bound v i hvt hy A)).trans
        (exp_le_exp.2 (by exact_mod_cast hem))
  · obtain ⟨A', -, hA'⟩ := hN K δ Λ L M i Ω C y A hg hA
    dsimp only at hA'
    have hm0 : m = 0 := rootMultiplicity_eq_zero hb
    rw [hA', map_div₀, map_pow, h_loc_17330, hm0]
    simpa using homogeneous_derivation_valuation_bound v i hvt hy A'

end ExplicitBounds_1.NumberFieldPlaces_1
