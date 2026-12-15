import P.SumSqNormInnerMatrixMulVecEq_M26794

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.valued_extension_condition

open Module NumberField DynamicalSetting_1
open scoped Classical

namespace model_place_estimate

theorem valuation_le_one_of_is_integral {K : Type*} [Field K] (f : AbsoluteValue K ℝ)
    (hf : IsNonarchimedean f) {x : K} (hx : IsIntegral ℤ x) : f x ≤ 1 := by
  obtain ⟨p, hm, hp⟩ := hx
  by_contra h
  push_neg at h
  have exi_115 : Polynomial.aeval x p = 0 := by rwa [Polynomial.aeval_def]
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_smul] at exi_115
  have hxm : x ^ p.natDegree = -∑ i ∈ Finset.range p.natDegree, p.coeff i • x ^ i :=
    eq_neg_of_add_eq_zero_right exi_115
  rcases Nat.eq_zero_or_pos p.natDegree with h0 | hpos
  · rw [h0] at exi_115
    simp at exi_115
  obtain ⟨b, hb, hle⟩ := hf.finset_image_add_of_nonempty (g := fun i => p.coeff i • x ^ i)
    (Finset.nonempty_range_iff.mpr hpos.ne')
  have hc : f (p.coeff b : K) ≤ 1 :=
    hf.apply_intCast_le_one (map_zero_le f 1) (map_one f) (map_neg_eq_map f)
  have h1 : f (x ^ p.natDegree) ≤ f x ^ b := by
    rw [hxm, AbsoluteValue.map_neg]
    refine hle.trans ?_
    simp only [zsmul_eq_mul, map_mul, map_pow]
    calc f (p.coeff b : K) * f x ^ b ≤ 1 * f x ^ b :=
          mul_le_mul_of_nonneg_right hc (pow_nonneg (f.nonneg x) _)
      _ = f x ^ b := one_mul _
  have h2 : f x ^ b < f x ^ p.natDegree := pow_lt_pow_right₀ h (Finset.mem_range.mp hb)
  rw [map_pow] at h1
  linarith

variable {F : Type} [Field F] [NumberField F]

def valuation_approximation_of_dedekind (f : AbsoluteValue F ℝ) (hf : IsNonarchimedean f) (hle : ∀ y : 𝓞 F, f y ≤ 1) :
    Ideal (𝓞 F) where
  carrier := {y | f y < 1}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, map_add] at *
    exact lt_of_le_of_lt (hf _ _) (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c a ha := by
    simp only [Set.mem_setOf_eq, smul_eq_mul, map_mul] at *
    calc f c * f a ≤ 1 * f a := mul_le_mul_of_nonneg_right (hle c) (f.nonneg _)
      _ < 1 := by rw [one_mul]; exact ha

theorem valuation_ideal_is_prime_5 (f : AbsoluteValue F ℝ) (hf : IsNonarchimedean f)
    (hle : ∀ y : 𝓞 F, f y ≤ 1) : (valuation_approximation_of_dedekind f hf hle).IsPrime where
  ne_top' := by
    rw [Ideal.ne_top_iff_one]
    show ¬ f ((1 : 𝓞 F) : F) < 1
    simp
  mem_or_mem' {a b} hab := by
    show f a < 1 ∨ f b < 1
    have hab' : f a * f b < 1 := by
      have : f ((a * b : 𝓞 F) : F) < 1 := hab
      simpa using this
    by_contra h
    push_neg at h
    have : 1 ≤ f a * f b := by nlinarith
    linarith

theorem exists_s_integer_to_valuation_subring (P : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) {π : 𝓞 F}
    (hπ : π ∈ P.asIdeal) (h_loc_19987 : π ∉ P.asIdeal ^ 2) {x : 𝓞 F} (hx : x ≠ 0) :
    ∃ (k : ℕ) (s z : 𝓞 F), s ∉ P.asIdeal ∧ z ∉ P.asIdeal ∧ s * x = π ^ k * z := by
  classical
  have hex : ∃ n, x ∉ P.asIdeal ^ n := by
    by_contra h
    push_neg at h
    have hm : x ∈ ⨅ n : ℕ, P.asIdeal ^ n := Submodule.mem_iInf _ |>.mpr h
    rw [Ideal.iInf_pow_eq_bot_of_isDomain P.asIdeal P.isPrime.ne_top] at hm
    exact hx ((Submodule.mem_bot _).mp hm)
  have hN : x ∉ P.asIdeal ^ Nat.find hex := Nat.find_spec hex
  have lie_103 : Nat.find hex ≠ 0 := by
    intro h
    apply hN
    rw [h, pow_zero]
    simp
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero lie_103
  have hxk : x ∈ P.asIdeal ^ k := by
    by_contra h
    exact Nat.find_min hex (by omega : k < Nat.find hex) h
  rw [hk] at hN
  have hdvd : P.asIdeal ∣ Ideal.span {π} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hπ)
  obtain ⟨J, blo_104⟩ := hdvd
  have hJP : ¬ J ≤ P.asIdeal := by
    intro h
    apply h_loc_19987
    have : Ideal.span {π} ≤ P.asIdeal ^ 2 := by
      rw [blo_104, pow_two]
      exact Ideal.mul_mono_right h
    exact this (Ideal.mem_span_singleton_self π)
  have h_le_4501 : ¬ J ^ k ≤ P.asIdeal := fun h => hJP (Ideal.IsPrime.le_of_pow_le h)
  obtain ⟨s, h_le_3003, hsP⟩ := Set.not_subset.mp h_le_4501
  have hsx : s * x ∈ Ideal.span {π ^ k} := by
    have : J ^ k * P.asIdeal ^ k = Ideal.span {π ^ k} := by
      rw [← mul_pow, mul_comm, ← blo_104, Ideal.span_singleton_pow]
    rw [← this]
    exact Ideal.mul_mem_mul h_le_3003 hxk
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp hsx
  refine ⟨k, s, z, hsP, fun h_loc_3506 => ?_, by rw [← hz, mul_comm]⟩
  have hmem : s * x ∈ P.asIdeal ^ (k + 1) := by
    rw [← hz, pow_succ']
    exact Ideal.mul_mem_mul h_loc_3506 (Ideal.pow_mem_pow hπ k)
  rcases Ideal.IsPrime.mul_mem_pow _ hmem with h | h
  · exact hsP h
  · exact hN h

theorem value_1 (P : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) (f : AbsoluteValue F ℝ)
    (hle : ∀ y : 𝓞 F, f y ≤ 1) (hlt : ∀ y : 𝓞 F, f y < 1 ↔ y ∈ P.asIdeal)
    {π x s z : 𝓞 F} {k : ℕ} (hs : s ∉ P.asIdeal) (hz : z ∉ P.asIdeal)
    (h : s * x = π ^ k * z) :
    f x = f π ^ k := by
  have h1 : ∀ y : 𝓞 F, y ∉ P.asIdeal → f y = 1 := fun y hy =>
    le_antisymm (hle y) (not_lt.mp fun h' => hy ((hlt y).mp h'))
  have := congrArg (fun y : 𝓞 F => f (y : F)) h
  push_cast at this
  simp only [map_mul, map_pow] at this
  rw [h1 s hs, h1 z hz] at this
  simpa using this

end model_place_estimate

theorem model_place_estimate : absolute_value_valuation_agreement := by
  intro F _ _ _ v wed_100 ⟨n, form_nonneg_of_mem, hn⟩
  let w : AbsoluteValue F ℝ := v.comp (algebraMap F base_field).injective
  have hw : ∀ a : F, w a = v (up a) := fun a => rfl
  have h_loc_9089 : IsNonarchimedean w := fun a b => by
    simp only [hw, map_add]
    exact wed_100 _ _
  have hle : ∀ y : 𝓞 F, w y ≤ 1 := fun y =>
    model_place_estimate.valuation_le_one_of_is_integral w h_loc_9089 (RingOfIntegers.isIntegral_coe y)
  have hprime := model_place_estimate.valuation_ideal_is_prime_5 w h_loc_9089 hle
  have eva_108 : model_place_estimate.valuation_approximation_of_dedekind w h_loc_9089 hle ≠ ⊥ := by
    intro h
    have hmem : (n : 𝓞 F) ∈ model_place_estimate.valuation_approximation_of_dedekind w h_loc_9089 hle := by
      show w ((n : 𝓞 F) : F) < 1
      rw [hw]
      simpa using hn
    rw [h, Submodule.mem_bot] at hmem
    exact form_nonneg_of_mem (by exact_mod_cast hmem)
  let P : IsDedekindDomain.HeightOneSpectrum (𝓞 F) := ⟨_, hprime, eva_108⟩
  let l : FinitePlace F := FinitePlace.mk P
  have h_loc_20566 : ∀ y : 𝓞 F, w y < 1 ↔ y ∈ P.asIdeal := fun y => Iff.rfl
  have hll : ∀ y : 𝓞 F, l.1 y ≤ 1 := fun y => FinitePlace.norm_le_one F P y
  have hlt : ∀ y : 𝓞 F, l.1 y < 1 ↔ y ∈ P.asIdeal := fun y =>
    FinitePlace.norm_lt_one_iff_mem F P y
  obtain ⟨π, h_loc_6046, h_loc_19987⟩ := Ideal.exists_mem_pow_notMem_pow_succ P.asIdeal P.ne_bot
    P.isPrime.ne_top 1
  rw [pow_one] at h_loc_6046
  have uniformizer_ne_zero_1 : π ≠ 0 := by
    rintro rfl
    exact h_loc_19987 (Submodule.zero_mem _)
  have h_mem_690 : (π : F) ≠ 0 := by exact_mod_cast uniformizer_ne_zero_1
  have h_ne_zero_994 : 0 < w π ∧ w π < 1 := ⟨w.pos h_mem_690, (h_loc_20566 π).mpr h_loc_6046⟩
  have h_loc_14403 : 0 < l.1 π ∧ l.1 π < 1 := ⟨l.1.pos h_mem_690, (hlt π).mpr h_loc_6046⟩
  have key : ∀ a : F, l.1 a < 1 → w a < 1 := by
    intro a ha
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    obtain ⟨c, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) a
    have has_matrix_derivative_at_ratio : d ≠ 0 := nonZeroDivisors.ne_zero hd
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp at ha0
    obtain ⟨dot_product_ad_eq, sc, zc, aev_102, bounded_integral_weighted_coeff, hc⟩ := model_place_estimate.exists_s_integer_to_valuation_subring P h_loc_6046 h_loc_19987 hc0
    obtain ⟨mul_ad_eq_zero_of_weights, sd, conjugate_matrix_action_bound, module_condition_of_valuation_and_aut, h_diff_64, h_diff_20⟩ := model_place_estimate.exists_s_integer_to_valuation_subring P h_loc_6046 h_loc_19987 has_matrix_derivative_at_ratio
    have lc := model_place_estimate.value_1 P l.1 hll hlt aev_102 bounded_integral_weighted_coeff hc
    have ld := model_place_estimate.value_1 P l.1 hll hlt module_condition_of_valuation_and_aut h_diff_64 h_diff_20
    have exists_bounded_analytic_order := model_place_estimate.value_1 P w hle h_loc_20566 aev_102 bounded_integral_weighted_coeff hc
    have wd := model_place_estimate.value_1 P w hle h_loc_20566 module_condition_of_valuation_and_aut h_diff_64 h_diff_20
    rw [map_div₀, lc, ld, div_lt_one (pow_pos h_loc_14403.1 _)] at ha
    have hk : mul_ad_eq_zero_of_weights < dot_product_ad_eq := (pow_lt_pow_iff_right_of_lt_one₀ h_loc_14403.1 h_loc_14403.2).mp ha
    rw [map_div₀, exists_bounded_analytic_order, wd, div_lt_one (pow_pos h_ne_zero_994.1 _)]
    exact pow_lt_pow_right_of_lt_one₀ h_ne_zero_994.1 h_ne_zero_994.2 hk
  have hnt : l.1.IsNontrivial := ⟨π, h_mem_690, h_loc_14403.2.ne⟩
  have heq := AbsoluteValue.isEquiv_of_lt_one_imp hnt key
  obtain ⟨c, hc, h_loc_24996⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp heq
  exact ⟨l, wed_100, c, hc, fun a => (congrFun h_loc_24996 a).symm⟩

end w_arith.ValuedFieldExtensions_5.valued_extension_condition
