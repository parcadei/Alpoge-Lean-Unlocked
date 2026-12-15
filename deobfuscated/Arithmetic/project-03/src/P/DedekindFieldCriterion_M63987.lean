module
public import P.ConeEvaluationLogHeightBound_M13879
public import P.LogHeightIntLeOfAbsLe_M52286

noncomputable section

namespace w_arith.AbelianHeights_1

open NumberField Height MvPolynomial IsDedekindDomain Module

public theorem dedekind_field_criterion_15 : height_bound_with_finite_prime_log_sum := by
  classical
  intro d g ι _
  obtain ⟨D₀, h_loc_18716⟩ := prime_ideal_avoidance_condition d g ι
  set k : ℕ := Fintype.card ι with hk
  set c : ℝ := d + 1 with hc
  set a : ℝ := ((D₀ : ℝ) + 1) ^ k with ha
  set β : ℝ := k * Real.log (D₀ + 1) + Real.log c with hβ
  have hc1 : 1 ≤ c := by rw [hc]; linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have harnack_imaginary_part : 1 ≤ a := one_le_pow₀ (by linarith [(Nat.cast_nonneg D₀ : (0 : ℝ) ≤ D₀)])
  have h_ne_zero_1056 : 0 ≤ β := by
    have : 0 ≤ Real.log ((D₀ : ℝ) + 1) :=
      Real.log_nonneg (by linarith [(Nat.cast_nonneg D₀ : (0 : ℝ) ≤ D₀)])
    have : 0 ≤ Real.log c := Real.log_nonneg hc1
    positivity
  have h_le_7928 : 0 ≤ Real.log k := Real.log_natCast_nonneg k
  set subgroup_set_condition : ℝ := (k + 1) * a * (β + 2 + D₀) + g + Real.log k + 1 with h_loc_16681
  have h_loc_20745 : (g : ℝ) ≤ subgroup_set_condition := by
    have : 0 ≤ (k + 1) * a * (β + 2 + D₀) := by positivity
    linarith
  refine ⟨subgroup_set_condition, fun L _ _ hL ω S h_loc_968 hint hprim => ?_⟩
  set n : ℝ := (finrank ℚ L : ℝ) with hn
  have form_nonneg_of_mem : 0 ≤ n := Nat.cast_nonneg _
  have hδ : 0 ≤ Real.log |(discr L : ℝ)| := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero L)
  have hswap : ∀ y : L, logHeight ![(1 : L), y] = logHeight₁ y := fun y => by
    rw [logHeight_swap, logHeight₁_eq_logHeight]
  simp only [hswap]
  set T : ℝ := ∑ f, logHeight₁ (ω f) with hT
  have adj_101 : 0 ≤ T := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  have analytic_geometry : 0 ≤ subgroup_set_condition := by positivity
  let ω' : ι → 𝓞 L := fun f => ⟨ω f, hint f⟩
  have h_loc_17030 : ∀ f, algebraMap (𝓞 L) L (ω' f) = ω f := fun _ => rfl
  rcases S.eq_empty_or_nonempty with rfl | hS
  ·
    obtain ⟨f₀, hf₀⟩ := Function.ne_iff.mp h_loc_968
    have hf₀' : ω f₀ ≠ 0 := by simpa using hf₀
    let A : ι → L := Pi.single f₀ (ω f₀ ^ g)⁻¹
    refine ⟨A, ?_, by simp, fun f => ?_⟩
    · rw [Fintype.sum_eq_single f₀ (fun f hf => by simp [A, hf])]
      simpa [A] using inv_mul_cancel₀ (pow_ne_zero g hf₀')
    · have hA : logHeight₁ (A f) ≤ g * T := by
        by_cases hf : f = f₀
        · subst hf
          rw [show A f = (ω f ^ g)⁻¹ by simp [A], logHeight₁_inv, logHeight₁_pow]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun _ _ => zero_le_logHeight₁ _) (Finset.mem_univ _))
            (Nat.cast_nonneg g)
        · rw [show A f = 0 by simp [A, hf], logHeight₁_zero]
          positivity
      simp only [Finset.sum_empty, zero_add, mul_one]
      have h1 : (g : ℝ) * T ≤ subgroup_set_condition * T := mul_le_mul_of_nonneg_right h_loc_20745 adj_101
      have h2 : 0 ≤ subgroup_set_condition * Real.log |(discr L : ℝ)| := mul_nonneg analytic_geometry hδ
      have h3 : 0 ≤ subgroup_set_condition * n := mul_nonneg analytic_geometry form_nonneg_of_mem
      have h4 : subgroup_set_condition * (T + Real.log |(discr L : ℝ)| + n) =
          subgroup_set_condition * T + subgroup_set_condition * Real.log |(discr L : ℝ)| + subgroup_set_condition * n := by ring
      linarith
  have h_mem_684 : ∀ q ∈ S, ∀ w : HeightOneSpectrum (𝓞 L), ((q : ℕ) : 𝓞 L) ∈ w.asIdeal →
      ∃ f, ω' f ∉ w.asIdeal := by
    intro q hq w hw
    obtain ⟨f, hf⟩ := hprim q hq w hw
    refine ⟨f, ?_⟩
    rw [← HeightOneSpectrum.valuation_eq_one_iff_notMem (v := w) (K := L), h_loc_17030]
    exact hf
  have key : ∀ q ∈ S, ∃ Φ : ι → MvPolynomial ι ℤ, (∀ f, (Φ f).totalDegree ≤ D₀) ∧
      (∀ f m, |(((Φ f).coeff m : ℤ) : ℝ)| ≤ c) ∧
      ∀ w : HeightOneSpectrum (𝓞 L), ((q : ℕ) : 𝓞 L) ∈ w.asIdeal →
        ∑ f, aeval ω' (Φ f) * ω' f ^ g ∉ w.asIdeal := by
    intro q hq
    by_cases h_loc_3709 : (q : ℕ) ≤ d
    · obtain ⟨Φ, h1, h2, h3⟩ := h_loc_18716 L hL ω' q q.prop h_loc_3709 (h_mem_684 q hq)
      exact ⟨Φ, h1, fun f m => (h2 f m).trans hc1, h3⟩
    · obtain ⟨l, hl, hw⟩ :=
        exists_simultaneous_prime_avoidance d g ι L hL ω' q q.prop (not_le.mp h_loc_3709) (h_mem_684 q hq)
      refine ⟨fun f => MvPolynomial.C (l f : ℤ),
        fun f => by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _, fun f m => ?_,
        fun w hqw => by simpa using hw w hqw⟩
      rw [MvPolynomial.coeff_C]
      split_ifs
      · rw [hc]
        push_cast
        rw [abs_of_nonneg (by positivity)]
        have : (l f : ℝ) ≤ d := by exact_mod_cast hl f
        linarith
      · simp only [Int.cast_zero, abs_zero]
        linarith
  choose! h_arg_2570 h_le_7668 h_cont_19 h_cont_111 using key
  obtain ⟨e, he1, he0, h_arg_11473⟩ := exists_bounded_crt_coefficients S
  set Φ : ι → MvPolynomial ι ℤ := fun f => ∑ q ∈ S, MvPolynomial.C (e q) * h_arg_2570 q f with hΦ
  set B : ι → 𝓞 L := fun f => aeval ω' (Φ f) with hB
  set x : 𝓞 L := ∑ f, B f * ω' f ^ g with hx
  set X : Nat.Primes → 𝓞 L := fun q => ∑ f, aeval ω' (h_arg_2570 q f) * ω' f ^ g with hX
  have h_loc_23044 : x = ∑ q ∈ S, (e q : 𝓞 L) * X q := by
    simp only [hx, hB, hΦ, hX, map_sum, map_mul, MvPolynomial.aeval_C, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun f _ => ?_
    simp [mul_assoc]
  have hxw : ∀ q ∈ S, ∀ w : HeightOneSpectrum (𝓞 L), ((q : ℕ) : 𝓞 L) ∈ w.asIdeal →
      x ∉ w.asIdeal := by
    intro q hq w hw h_loc_23743
    apply h_cont_111 q hq w hw
    have hsplit : x = X q + ((e q - 1 : ℤ) : 𝓞 L) * X q + ∑ p ∈ S.erase q, (e p : 𝓞 L) * X p := by
      rw [h_loc_23044, ← Finset.add_sum_erase S _ hq]
      push_cast
      ring
    have h_loc_7999 : ∀ z : ℤ, ((q : ℕ) : ℤ) ∣ z → (z : 𝓞 L) ∈ w.asIdeal := by
      rintro z ⟨t, rfl⟩
      push_cast
      exact w.asIdeal.mul_mem_right _ hw
    have h1 : ((e q - 1 : ℤ) : 𝓞 L) * X q ∈ w.asIdeal :=
      w.asIdeal.mul_mem_right _ (h_loc_7999 _ (he1 q hq))
    have h2 : ∑ p ∈ S.erase q, (e p : 𝓞 L) * X p ∈ w.asIdeal :=
      w.asIdeal.sum_mem fun p hp => w.asIdeal.mul_mem_right _
        (h_loc_7999 _ (he0 p (Finset.mem_of_mem_erase hp) q hq (Finset.ne_of_mem_erase hp).symm))
    have h3 : X q = x - ((e q - 1 : ℤ) : 𝓞 L) * X q - ∑ p ∈ S.erase q, (e p : 𝓞 L) * X p := by
      rw [hsplit]
      ring
    show X q ∈ w.asIdeal
    rw [h3]
    exact w.asIdeal.sub_mem (w.asIdeal.sub_mem h_loc_23743 h1) h2
  obtain ⟨q₀, hq₀⟩ := hS
  obtain ⟨w₀, hw₀⟩ := exists_height_one_prime_above_1 L q₀ q₀.prop
  have hx0 : x ≠ 0 := fun h => hxw q₀ hq₀ w₀ hw₀ (h ▸ w₀.asIdeal.zero_mem)
  set shifted_weierstrass_value : L := algebraMap (𝓞 L) L x with hxL
  have h_ne_zero_1180 : shifted_weierstrass_value ≠ 0 := by
    rw [hxL, ← map_zero (algebraMap (𝓞 L) L)]
    exact (FaithfulSMul.algebraMap_injective (𝓞 L) L).ne hx0
  refine ⟨fun f => algebraMap (𝓞 L) L (B f) / shifted_weierstrass_value, ?_, ?_, fun f => ?_⟩
  · have hsum : ∑ f, algebraMap (𝓞 L) L (B f) / shifted_weierstrass_value * ω f ^ g = shifted_weierstrass_value / shifted_weierstrass_value := by
      rw [hxL, hx, map_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [map_mul, map_pow, h_loc_17030]
      ring
    rw [hsum, div_self h_ne_zero_1180]
  · intro f q hq w hw
    have wed_100 : w.valuation L shifted_weierstrass_value = 1 :=
      (HeightOneSpectrum.valuation_eq_one_iff_notMem (v := w) (K := L)).mpr (hxw q hq w hw)
    rw [map_div₀, wed_100, div_one]
    exact w.valuation_le_one _
  set IntegralFieldRealization : ℝ := ∏ p ∈ S, ((p : ℕ) : ℝ) with h_le_7967
  set sq : ℝ := ∑ p ∈ S, Real.log ((p : ℕ) : ℝ) with hsq
  have hp1 : ∀ p : Nat.Primes, (1 : ℝ) ≤ ((p : ℕ) : ℝ) := fun p => by
    exact_mod_cast p.prop.one_lt.le
  have h_loc_22748 : IntegralFieldRealization = ((∏ p ∈ S, (p : ℕ) : ℕ) : ℝ) := by
    rw [h_le_7967]
    push_cast
    rfl
  have h_loc_7281 : 2 ^ S.card ≤ ∏ p ∈ S, (p : ℕ) :=
    Finset.pow_card_le_prod S _ 2 fun p _ => p.prop.two_le
  have h_le_6301 : 1 ≤ IntegralFieldRealization := by
    rw [h_loc_22748]
    exact_mod_cast (Nat.one_le_two_pow).trans h_loc_7281
  have h_loc_24727 : Real.log IntegralFieldRealization = sq := by
    rw [h_le_7967, Real.log_prod]
    exact fun p _ => by linarith [hp1 p]
  have h_le_4414 : 0 ≤ sq := Finset.sum_nonneg fun p _ => Real.log_nonneg (hp1 p)
  have hcard : (S.card : ℝ) ≤ IntegralFieldRealization := by
    rw [h_loc_22748]
    exact_mod_cast (Nat.lt_two_pow_self).le.trans h_loc_7281
  have exists_weighted_homogeneous_monic_relation : ∀ f, (Φ f).totalDegree ≤ D₀ := fun f => by
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun q hq => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    exact h_le_7668 q hq f
  have hcoeff : ∀ f m, |(((Φ f).coeff m : ℤ) : ℝ)| ≤ IntegralFieldRealization * IntegralFieldRealization * c := fun f m => by
    have commute_adjoin_of_commute_pow : (Φ f).coeff m = ∑ q ∈ S, e q * (h_arg_2570 q f).coeff m := by
      simp only [hΦ, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
    rw [commute_adjoin_of_commute_pow]
    push_cast
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h_loc_5629 : ∀ q ∈ S, |(e q : ℝ) * ((h_arg_2570 q f).coeff m : ℝ)| ≤ IntegralFieldRealization * c := fun q hq => by
      rw [abs_mul]
      have he : |(e q : ℝ)| ≤ IntegralFieldRealization := by
        rw [abs_of_nonneg (by exact_mod_cast (h_arg_11473 q hq).1), h_le_7967]
        exact_mod_cast (h_arg_11473 q hq).2
      exact mul_le_mul he (h_cont_19 q hq f m) (abs_nonneg _) (by linarith)
    refine (Finset.sum_le_sum h_loc_5629).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have : 0 ≤ IntegralFieldRealization * c := by positivity
    nlinarith
  have nor_101 : 1 ≤ IntegralFieldRealization * IntegralFieldRealization * c := by
    have : 1 ≤ IntegralFieldRealization * IntegralFieldRealization := one_le_mul_of_one_le_of_one_le h_le_6301 h_le_6301
    nlinarith
  set R : ℝ := a * (n * (k * Real.log (D₀ + 1) + Real.log (IntegralFieldRealization * IntegralFieldRealization * c)) + D₀ * T) with hR
  have h_ne_zero_85 : ∀ f, logHeight₁ (algebraMap (𝓞 L) L (B f)) ≤ R := fun f => by
    have exi_115 : algebraMap (𝓞 L) L (B f) = aeval ω (Φ f) := by
      rw [hB, ← MvPolynomial.aeval_algebraMap_apply]
      rfl
    rw [exi_115]
    exact log_height_aeval_le_of_total_degree_le ω (Φ f) D₀ (IntegralFieldRealization * IntegralFieldRealization * c) (exists_weighted_homogeneous_monic_relation f) (hcoeff f) nor_101
  have hxh : logHeight₁ shifted_weierstrass_value ≤ n * Real.log k + (k * R + g * T) := by
    have hxs : shifted_weierstrass_value = ∑ f, algebraMap (𝓞 L) L (B f) * ω f ^ g := by
      rw [hxL, hx, map_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [map_mul, map_pow, h_loc_17030]
    rw [hxs]
    refine (logHeight₁_sum_le _ _).trans ?_
    rw [totalWeight_eq_finrank, Finset.card_univ, ← hk, ← hn]
    gcongr
    refine (Finset.sum_le_sum fun f _ => (logHeight₁_mul_le _ _).trans
      (add_le_add (h_ne_zero_85 f) (logHeight₁_pow (ω f) g).le)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ← hk, nsmul_eq_mul,
      ← Finset.mul_sum]
  have h_loc_8034 : logHeight₁ (algebraMap (𝓞 L) L (B f) / shifted_weierstrass_value) ≤
      R + (n * Real.log k + (k * R + g * T)) := by
    rw [div_eq_mul_inv]
    refine (logHeight₁_mul_le _ _).trans ?_
    rw [logHeight₁_inv]
    exact add_le_add (h_ne_zero_85 f) hxh
  refine h_loc_8034.trans ?_
  rw [hR, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
    (by positivity), h_loc_24727]
  have hA1 : (k + 1) * a * β + Real.log k ≤ subgroup_set_condition := by
    have : 0 ≤ (k + 1) * a * (2 + D₀) := by positivity
    have : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    have : (k + 1) * a * (β + 2 + D₀) = (k + 1) * a * β + (k + 1) * a * (2 + D₀) := by ring
    linarith
  have hA2 : 2 * (k + 1) * a ≤ subgroup_set_condition := by
    have : 0 ≤ (k + 1) * a * (β + D₀) := by positivity
    have : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    have : (k + 1) * a * (β + 2 + D₀) = 2 * (k + 1) * a + (k + 1) * a * (β + D₀) := by ring
    linarith
  have complex_derivative_eq : (k + 1) * a * D₀ + g ≤ subgroup_set_condition := by
    have : 0 ≤ (k + 1) * a * (β + 2) := by positivity
    have : (k + 1) * a * (β + 2 + D₀) = (k + 1) * a * D₀ + (k + 1) * a * (β + 2) := by ring
    linarith
  have h_loc_16538 : 0 ≤ n * sq := mul_nonneg form_nonneg_of_mem h_le_4414
  calc _ = ((k + 1) * a * β + Real.log k) * n + (2 * (k + 1) * a) * (n * sq) +
        ((k + 1) * a * D₀ + g) * T := by rw [hβ]; ring
    _ ≤ subgroup_set_condition * n + subgroup_set_condition * (n * sq) + subgroup_set_condition * T := by
        gcongr
    _ ≤ subgroup_set_condition * (T + Real.log |(discr L : ℝ)| + n * (sq + 1)) := by
        have := mul_nonneg analytic_geometry hδ
        have : subgroup_set_condition * (T + Real.log |(discr L : ℝ)| + n * (sq + 1)) =
            subgroup_set_condition * n + subgroup_set_condition * (n * sq) + subgroup_set_condition * T + subgroup_set_condition * Real.log |(discr L : ℝ)| := by ring
        linarith

end w_arith.AbelianHeights_1
