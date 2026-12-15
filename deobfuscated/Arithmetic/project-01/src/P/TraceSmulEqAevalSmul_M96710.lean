import P.AlgebraMapInjectiveOfIndependent_M06524
import P.FinSuccEquivSubConst_M94719

open w_arith.Hyperbolic_1 w_arith.V.SchemeSetting_1 MvPolynomial

namespace w_arith.Hyperbolic_1.AlgebraicCoordinateIndependence

variable {k K F : Type} [Field k] [CharZero k] [Field K] [Algebra k K] {m : ℕ} {ξ : Fin (m + 1) → K}
  [Algebra (MvPolynomial (Fin (m + 1)) k) K] [Field F] [Algebra (MvPolynomial (Fin (m + 1)) k) F]
  [IsFractionRing (MvPolynomial (Fin (m + 1)) k) F] [Algebra F K]
  [IsScalarTower (MvPolynomial (Fin (m + 1)) k) F K] [FiniteDimensional F K]

omit [CharZero k] [Algebra k K] [IsFractionRing (MvPolynomial (Fin (m + 1)) k) F]
  [FiniteDimensional F K] in
theorem trace_smul_eq_aeval_smul (q : MvPolynomial (Fin (m + 1)) k) (w : K) :
    Algebra.trace F K (algebraMap (MvPolynomial (Fin (m + 1)) k) K q * w) =
      algebraMap (MvPolynomial (Fin (m + 1)) k) F q * Algebra.trace F K w := by
  rw [IsScalarTower.algebraMap_apply (MvPolynomial (Fin (m + 1)) k) F K, ← Algebra.smul_def,
    LinearMap.map_smul, smul_eq_mul]

theorem polynomial_localization_of_nonzero_discriminant (h_le_1179 : weighted_frame_bombieri_lang_condition) (hξ : AlgebraicIndependent k ξ)
    (hφ : ∀ p, algebraMap (MvPolynomial (Fin (m + 1)) k) K p = aeval ξ p)
    {ι : Type} [Fintype ι] (bv : ι → K) (Δ : MvPolynomial (Fin (m + 1)) k) (hΔ : Δ ≠ 0)
    (h_loc_16134 : ∀ z : K, (∀ a, Algebra.trace F K (z * bv a) ∈
      (algebraMap (MvPolynomial (Fin (m + 1)) k) F).range) →
        IsIntegral (MvPolynomial (Fin (m + 1)) k)
          (algebraMap (MvPolynomial (Fin (m + 1)) k) K Δ * z))
    {C0 : ℕ} (analytic_geometry : ∀ a, valuation_compatible_subalgebra k ξ C0 (bv a)) (Y : ProjectiveImageCriterion k K) (h : MvPolynomial (Fin (m + 1)) k)
    (log_height_linear_family : h ≠ 0) (hhx : ∀ b, IsIntegral (MvPolynomial (Fin (m + 1)) k)
      (algebraMap (MvPolynomial (Fin (m + 1)) k) K h * Y.x b))
    {E j i r : ℕ} (s : Fin r → K) (h0 : ∀ t, Wei_100 k Y.x ξ E j t → t = 0)
    (coefficient_linear_map_3 : LinearIndependent k s) (hs : ∀ a, Wei_100 k Y.x ξ E (j + i) (s a)) :
    r ≤ Fintype.card ι * (i * (j + i + C0 + 1) ^ m) := by
  classical
  have : Infinite k := Infinite.of_injective _ Nat.cast_injective
  have hinj := algebra_map_injective_of_independent hξ hφ
  have h_inj_168 := IsFractionRing.injective (MvPolynomial (Fin (m + 1)) k) F
  obtain ⟨a, ha⟩ := exists_linear_factor_not_dvd (mul_ne_zero hΔ log_height_linear_family)
  have mul_map_div_of_fixed : Prime (X 0 - C a : MvPolynomial (Fin (m + 1)) k) := prime_first_var_sub_const a
  have hlg : ¬ (X 0 - C a) ∣ Δ * h ^ E := by
    intro hd
    rcases mul_map_div_of_fixed.dvd_or_dvd hd with h1 | h1
    · exact ha (dvd_mul_of_dvd_left h1 _)
    · exact ha (dvd_mul_of_dvd_right (mul_map_div_of_fixed.dvd_of_dvd_pow h1) _)
  have trace_bound_of_entry_bounds : ∀ w, valuation_compatible_subalgebra k ξ (j + i) w → ∀ e, ∃ p : MvPolynomial (Fin (m + 1)) k,
      p.totalDegree ≤ j + i + C0 ∧ Algebra.trace F K (w * bv e) =
        algebraMap (MvPolynomial (Fin (m + 1)) k) F p :=
    fun w hw e => exists_bounded_trace_polynomial h_le_1179 hξ hφ (hw.mul (analytic_geometry e))
  choose p hpdeg hp using fun α => trace_bound_of_entry_bounds (s α) (Wei_100.prime_quotient_substitution_relations Y (hs α))
  let v : Fin r → (ι × (Fin i × (Fin m → Fin (j + i + C0 + 1))) → k) :=
    fun α exists_unique_adic_variable_lift => truncated_jet_map a i (j + i + C0) (p α exists_unique_adic_variable_lift.1) exists_unique_adic_variable_lift.2
  by_contra hr
  rw [not_le] at hr
  have hnot : ¬ LinearIndependent k v := by
    intro wed_100
    have := wed_100.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
      Fintype.card_fun] at this
    omega
  obtain ⟨c, hc, α0, hα0⟩ := Fintype.not_linearIndependent_iff.1 hnot
  have hzs : Wei_100 k Y.x ξ E (j + i) (∑ α, algebraMap k K (c α) * s α) :=
    Wei_100.weighted_frame_linear_combination_2 c s hs
  have h_loc_8439 : ∑ α, algebraMap k K (c α) * s α ≠ 0 := by
    intro hz
    have := Fintype.linearIndependent_iff.1 coefficient_linear_map_3 c (by simpa [Algebra.smul_def] using hz)
    exact hα0 (this α0)
  choose dependent_pair_germ_bound h_arg_8086 hpz using trace_bound_of_entry_bounds _ (Wei_100.prime_quotient_substitution_relations Y hzs)
  have h_le_7483 : ∀ c : k, algebraMap k K c = algebraMap (MvPolynomial (Fin (m + 1)) k) K (C c) :=
    fun c => by rw [hφ, aeval_C]
  have h_loc_6213 : ∀ e, dependent_pair_germ_bound e = ∑ α, C (c α) * p α e := by
    intro e
    apply h_inj_168
    rw [← hpz e, map_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [RingHom.map_mul (algebraMap _ F), ← hp α e, h_le_7483, mul_assoc, trace_smul_eq_aeval_smul]
  have hei_109 : ∀ e, truncated_jet_map a i (j + i + C0) (dependent_pair_germ_bound e) = 0 := by
    intro e
    funext t
    have := congrFun hc (e, t)
    rw [h_loc_6213 e, map_sum]
    simpa [v, C_mul', map_smul] using this
  have hdvd : ∀ e, (X 0 - C a) ^ i ∣ dependent_pair_germ_bound e := fun e => pow_dvd_of_taylor_vanish (h_arg_8086 e) (hei_109 e)
  choose q hq using hdvd
  have hlo_200 : algebraMap (MvPolynomial (Fin (m + 1)) k) K (X 0 - C a) ≠ 0 :=
    (map_ne_zero_iff _ hinj).2 mul_map_div_of_fixed.ne_zero
  set z := ∑ α, algebraMap k K (c α) * s α with h_arg_4264
  set u := (algebraMap (MvPolynomial (Fin (m + 1)) k) K (X 0 - C a) ^ i)⁻¹ * z with h_arg_6372
  have hzu : z = algebraMap (MvPolynomial (Fin (m + 1)) k) K (X 0 - C a) ^ i * u := by
    rw [h_arg_6372, mul_inv_cancel_left₀ (pow_ne_zero _ hlo_200)]
  have h_loc_20653 : IsIntegral (MvPolynomial (Fin (m + 1)) k)
      (algebraMap (MvPolynomial (Fin (m + 1)) k) K Δ * u) := by
    apply h_loc_16134
    intro e
    refine ⟨q e, ?_⟩
    have h1 := hpz e
    rw [hq e, RingHom.map_mul (algebraMap _ F), hzu, mul_assoc, ← map_pow (algebraMap _ K),
      trace_smul_eq_aeval_smul] at h1
    exact (mul_left_cancel₀ ((map_ne_zero_iff _ h_inj_168).2 (pow_ne_zero _ mul_map_div_of_fixed.ne_zero)) h1).symm
  have hus : Wei_100 k Y.x ξ E j u := by
    intro b
    change valuation_compatible_subalgebra k ξ j _
    refine linear_prime_trace_estimate (F := F) h_le_1179 hξ hφ mul_map_div_of_fixed (total_degree_first_var_sub_const a) hlg (i := i) ?_ ?_
    · have := hzs b
      rw [hzu, mul_assoc] at this
      exact this
    · have : algebraMap (MvPolynomial (Fin (m + 1)) k) K (Δ * h ^ E) * (u * Y.x b ^ E) =
          (algebraMap (MvPolynomial (Fin (m + 1)) k) K Δ * u) *
            (algebraMap (MvPolynomial (Fin (m + 1)) k) K h * Y.x b) ^ E := by
        rw [map_mul, map_pow]
        ring
      rw [this]
      exact h_loc_20653.mul ((hhx b).pow E)
  apply h_loc_8439
  rw [hzu, h0 u hus, mul_zero]

end w_arith.Hyperbolic_1.AlgebraicCoordinateIndependence
