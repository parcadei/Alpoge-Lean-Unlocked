import P.BinaryFormShearLaws_M99866

noncomputable section
namespace w_arith.ridout_form_condition
open NumberField Module IsDedekindDomain w_arith.F

namespace has_smooth_point
variable {F : Type} [Field F] [NumberField F]

def weighted_norm_mul_le (v : HeightOneSpectrum (𝓞 F)) : ℝ := Real.log (Ideal.absNorm v.asIdeal : ℝ)

theorem weight_nonneg_of_depth_bound (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ weighted_norm_mul_le v := Real.log_natCast_nonneg _

theorem finite_prime_divisors {y : 𝓞 F} (hy : y ≠ 0) :
    ∃ T : Finset (HeightOneSpectrum (𝓞 F)), ∀ v, y ∈ v.asIdeal → v ∈ T := by
  have h : (Ideal.span {y} : Ideal (𝓞 F)) ≠ 0 := mt Ideal.span_singleton_eq_bot.1 hy
  exact ⟨(Ideal.finite_factors h).toFinset, fun v wed_100 =>
    (Set.Finite.mem_toFinset _).2 (Ideal.dvd_span_singleton.2 wed_100)⟩

open Classical in
theorem principal_ideal_weight_bound {y : 𝓞 F} {T : Finset (HeightOneSpectrum (𝓞 F))} (h : ∀ v, y ∈ v.asIdeal → v ∈ T) :
    log_ideal_norm (Ideal.span {y}) ≤ ∑ v ∈ T, if y ∈ v.asIdeal then weighted_norm_mul_le v else 0 := by
  have e : ∑ v ∈ T.filter (fun v => y ∈ v.asIdeal), weighted_norm_mul_le v =
      ∑ P ∈ (T.filter fun v => y ∈ v.asIdeal).image (fun v => v.asIdeal), Real.log (Ideal.absNorm P : ℝ) := by
    rw [Finset.sum_image fun v _ w _ e => HeightOneSpectrum.ext e]
    rfl
  rw [← Finset.sum_filter, e, log_ideal_norm]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun P hP => ?_) fun P _ _ => Real.log_natCast_nonneg _
  rw [Multiset.mem_toFinset] at hP
  have hp := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
  have hy : y ∈ P := Ideal.dvd_span_singleton.1 (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP)
  exact Finset.mem_image.2 ⟨⟨P, Ideal.isPrime_of_prime hp, hp.ne_zero⟩, Finset.mem_filter.2 ⟨h _ hy, hy⟩, rfl⟩

open Classical in
theorem prime_weight_sum_le_log_norm {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) (T : Finset (HeightOneSpectrum (𝓞 F)))
    {P : HeightOneSpectrum (𝓞 F) → Prop} (h : ∀ v, P v → I ≤ v.asIdeal) :
    ∑ v ∈ T, (if P v then weighted_norm_mul_le v else 0) ≤ Real.log (Ideal.absNorm I : ℝ) := by
  have h0 : ∀ {J : Ideal (𝓞 F)}, J ≠ ⊥ → Ideal.absNorm J ≠ 0 := fun blo_104 => mt Ideal.absNorm_eq_zero_iff.1 blo_104
  have h1 : ∏ v ∈ T.filter P, v.asIdeal ∣ I :=
    Finset.prod_dvd_of_coprime (fun v _ w _ ne => Ideal.isCoprime_iff_sup_eq.2
      (Ideal.IsMaximal.coprime_of_ne v.isMaximal w.isMaximal fun e => ne (HeightOneSpectrum.ext e)))
      fun v wed_100 => Ideal.dvd_iff_le.2 (h v (Finset.mem_filter.1 wed_100).2)
  have h2 := Nat.le_of_dvd (Nat.pos_of_ne_zero (h0 hI)) (map_dvd Ideal.absNorm h1)
  rw [map_prod] at h2
  have h3 : ∀ v ∈ T.filter P, (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := fun v _ =>
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (h0 v.ne_bot))
  have h4 : ∑ v ∈ T.filter P, weighted_norm_mul_le v = Real.log (∏ v ∈ T.filter P, (Ideal.absNorm v.asIdeal : ℝ)) := by
    rw [Real.log_prod]
    · rfl
    · exact fun v wed_100 => (h3 v wed_100).ne'
  rw [← Finset.sum_filter, h4]
  exact Real.log_le_log (Finset.prod_pos h3) (by exact_mod_cast h2)

theorem evaluation_mem_prime_of_valuation_lt (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (x y : 𝓞 F) (v : HeightOneSpectrum (𝓞 F))
    (h : v.intValuation (eval_bivariate G x y) < max (v.intValuation x) (v.intValuation y) ^ q) :
    eval_bivariate G x y ∈ v.asIdeal := by
  refine (v.intValuation_lt_one_iff_mem _).1 (h.trans_le (pow_le_one₀ zero_le ?_))
  exact max_le (v.intValuation_le_one x) (v.intValuation_le_one y)

theorem evaluation_span_le_prime (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (x y : 𝓞 F) (v : HeightOneSpectrum (𝓞 F))
    (wed_100 : eval_bivariate G x y ∈ v.asIdeal)
    (h : ¬ v.intValuation (eval_bivariate G x y) < max (v.intValuation x) (v.intValuation y) ^ q) :
    Ideal.span {x, y} ≤ v.asIdeal := by
  have h1 := (v.intValuation_lt_one_iff_mem _).2 wed_100
  have hm : max (v.intValuation x) (v.intValuation y) < 1 := by
    refine lt_of_le_of_ne (max_le (v.intValuation_le_one x) (v.intValuation_le_one y)) fun e => h ?_
    rw [e, one_pow]
    exact h1
  rw [Ideal.span_le]
  rintro _ (rfl | rfl)
  exacts [(v.intValuation_lt_one_iff_mem _).1 ((le_max_left _ _).trans_lt hm),
    (v.intValuation_lt_one_iff_mem _).1 ((le_max_right _ _).trans_lt hm)]

open Classical in
theorem binary_evaluation_weight_bound (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (x y : 𝓞 F)
    {T : Finset (HeightOneSpectrum (𝓞 F))}
    (hT : ∀ v, v.intValuation (eval_bivariate G x y) < max (v.intValuation x) (v.intValuation y) ^ q → v ∈ T) :
    finrank ℚ F * binary_eval_weight q G x y = ∑ v ∈ T,
      if v.intValuation (eval_bivariate G x y) < max (v.intValuation x) (v.intValuation y) ^ q then weighted_norm_mul_le v else 0 := by
  have hd : (finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  rw [binary_eval_weight, mul_div_cancel₀ _ hd, finsum_congr fun v => finsum_eq_if]
  refine finsum_eq_sum_of_support_subset _ fun v wed_100 => hT v ?_
  by_contra hb
  exact wed_100 (ite_eq_right hb)

end has_smooth_point
open has_smooth_point

theorem smooth_point_exists : has_smooth_point := by
  classical
  intro F _ _ q G x y hy h0
  obtain ⟨T, hT⟩ := finite_prime_divisors h0
  have blo_104 : (Ideal.span {x, y} : Ideal (𝓞 F)) ≠ ⊥ := fun h => hy (Ideal.span_eq_bot.1 h y (by simp))
  have h1 := principal_ideal_weight_bound hT
  have h2 := prime_weight_sum_le_log_norm blo_104 T (P := fun v => Ideal.span {x, y} ≤ v.asIdeal) fun _ h => h
  rw [binary_evaluation_weight_bound q G x y fun v h => hT v (evaluation_mem_prime_of_valuation_lt q G x y v h)]
  refine h1.trans (le_trans ?_ (add_le_add le_rfl h2))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  have w := weight_nonneg_of_depth_bound v
  by_cases wed_100 : eval_bivariate G x y ∈ v.asIdeal
  · rw [ite_eq_left wed_100]
    by_cases hp : v.intValuation (eval_bivariate G x y) < max (v.intValuation x) (v.intValuation y) ^ q
    · rw [ite_eq_left hp]
      split_ifs <;> linarith
    · rw [ite_eq_right hp, ite_eq_left (evaluation_span_le_prime q G x y v wed_100 hp)]
      linarith
  · rw [ite_eq_right wed_100]
    split_ifs <;> linarith

end w_arith.ridout_form_condition
