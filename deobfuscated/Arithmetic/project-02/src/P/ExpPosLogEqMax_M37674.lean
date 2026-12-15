import P.ExistsJointModularModel_M34108

open scoped BigOperators nonZeroDivisors
noncomputable section
namespace w_arith.Flat.LieFactorIsomorphism
open NumberField translated_modular_norm w_arith.AllDegreesForm_1 Module IsDedekindDomain

namespace witt_variable_renaming_condition

variable {F : Type} [Field F] [NumberField F]

theorem exp_pos_log_eq_max {x : ℝ} (hx : 0 ≤ x) : Real.exp (Real.posLog x) = max 1 x := by
  rw [Real.posLog_eq_log_max_one hx, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]

theorem prime_power_exponent_le_abs_norm (v : HeightOneSpectrum (𝓞 F)) {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) {j : ℕ}
    (h : v.asIdeal ^ j ∣ I) : j ≤ Ideal.absNorm I := by
  have h2 : 2 ≤ Ideal.absNorm v.asIdeal := by
    have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
    have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
      rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
    omega
  have hpos : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff])
  have hd := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd h)
  rw [map_pow] at hd
  have hle := Nat.le_of_dvd hpos hd
  calc j ≤ 2 ^ j := (Nat.lt_two_pow_self).le
    _ ≤ Ideal.absNorm v.asIdeal ^ j := Nat.pow_le_pow_left h2 j
    _ ≤ Ideal.absNorm I := hle

theorem exists_simultaneous_prime_congruences (S : Finset (HeightOneSpectrum (𝓞 F))) (c : HeightOneSpectrum (𝓞 F) → 𝓞 F)
    (e : HeightOneSpectrum (𝓞 F) → ℕ) {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) :
    ∃ z₀ : 𝓞 F, (∀ v ∈ S, z₀ - c v ∈ v.asIdeal ^ e v) ∧
      ∀ v ∉ S, ∀ j, v.asIdeal ^ j ∣ I → z₀ ∈ v.asIdeal ^ j := by
  classical
  set T : Finset (HeightOneSpectrum (𝓞 F)) := S ∪ (Ideal.finite_factors hI).toFinset
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := T) (fun v => v.asIdeal)
    (fun v => if v ∈ S then e v else Ideal.absNorm I) (fun v _ => v.prime)
    (fun v _ w _ hvw h => hvw (HeightOneSpectrum.ext h)) (fun v => if v.1 ∈ S then c v.1 else 0)
  refine ⟨y, fun v wed_100 => ?_, fun v wed_100 j hj => ?_⟩
  · have := hy v (Finset.mem_union_left _ wed_100)
    simpa [wed_100] using this
  · rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0; simp
    · have h_loc_17015 : v.asIdeal ∣ I := dvd_trans (dvd_pow_self _ hpos.ne') hj
      have hmem : v ∈ T := Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 h_loc_17015)
      have := hy v hmem
      simp only [wed_100, if_false, sub_zero] at this
      exact Ideal.pow_le_pow_right (prime_power_exponent_le_abs_norm v hI hj) this

def target (r : InfinitePlace F → ℝ) : mixedEmbedding.mixedSpace F :=
  (fun w => r w.1, fun w => (r w.1 : ℂ))

theorem norm_at_place_target (r : InfinitePlace F → ℝ) (hr : ∀ w, 0 ≤ r w) (w : InfinitePlace F) :
    mixedEmbedding.normAtPlace w (target r) = r w := by
  rcases w.isReal_or_isComplex with hw | hw
  · rw [mixedEmbedding.normAtPlace_apply_of_isReal hw]
    simp [target, Real.norm_eq_abs, abs_of_nonneg (hr w)]
  · rw [mixedEmbedding.normAtPlace_apply_of_isComplex hw]
    simp only [target]
    exact Complex.norm_of_nonneg (hr w)

end witt_variable_renaming_condition


open witt_variable_renaming_condition in
theorem dedekind_number_field_criterion_8 : dedekind_arithmetic_condition_15 := by
  intro h_le_1228 F _ _ S c e I η ν hI hsum
  classical
  obtain ⟨z₀, h_mem_1502, h_arg_6014⟩ := exists_simultaneous_prime_congruences S c e hI
  set J : Ideal (𝓞 F) := (∏ v ∈ S, v.asIdeal ^ e v) * I with h_loc_2352
  have h_ne_zero_1148 : ∀ v : HeightOneSpectrum (𝓞 F), Ideal.absNorm v.asIdeal ≠ 0 := fun v => by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have h_loc_5459 : Ideal.absNorm I ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
  have h_loc_11306 : (Ideal.absNorm J : ℝ) = (∏ v ∈ S, (Ideal.absNorm v.asIdeal : ℝ) ^ e v) * Ideal.absNorm I := by
    rw [h_loc_2352, map_mul, map_prod]
    push_cast
    simp [map_pow]
  have h_loc_7132 : (0 : ℝ) < Ideal.absNorm J := by
    rw [h_loc_11306]
    refine mul_pos (Finset.prod_pos fun v _ => pow_pos ?_ _) ?_
    · exact_mod_cast Nat.pos_of_ne_zero (h_ne_zero_1148 v)
    · exact_mod_cast Nat.pos_of_ne_zero h_loc_5459
  have h_loc_4412 : J ≠ ⊥ := by
    intro h
    rw [h, Ideal.absNorm_bot] at h_loc_7132
    simp at h_loc_7132
  have h_le_8402 : Real.log (Ideal.absNorm J) = ∑ v ∈ S, e v * paired_integrals_eq_diagonal v + Real.log (Ideal.absNorm I) := by
    rw [h_loc_11306, Real.log_mul (Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (by exact_mod_cast h_ne_zero_1148 v))
      (by exact_mod_cast h_loc_5459), Real.log_prod (fun v _ => pow_ne_zero _ (by exact_mod_cast h_ne_zero_1148 v))]
    simp [Real.log_pow, paired_integrals_eq_diagonal]
  set N : InfinitePlace F → ℝ := fun w => Real.exp (ν - Real.posLog (w η)) with h_loc_22791
  have h_le_1119 : ∀ w, 0 < N w := fun w => Real.exp_pos _
  have hm : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
  have height_bound_prod : ∏ w, N w ^ w.mult = Real.exp (finrank ℚ F * ν - ∑ w : InfinitePlace F, w.mult * Real.posLog (w η)) := by
    calc ∏ w, N w ^ w.mult = ∏ w, Real.exp ((w.mult : ℝ) * (ν - Real.posLog (w η))) :=
          Finset.prod_congr rfl fun w _ => (Real.exp_nat_mul _ _).symm
      _ = Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) * (ν - Real.posLog (w η))) := (Real.exp_sum _ _).symm
      _ = _ := by
          congr 1
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hm]
  have hnorm : ((FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult := by
    rw [FractionalIdeal.coeIdeal_absNorm, height_bound_prod]
    push_cast
    rw [← Real.exp_log h_loc_7132]
    exact Real.exp_le_exp.2 (by linarith)
  have hμ : 0 < degree_exponential_bound F := by
    have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    unfold degree_exponential_bound; positivity
  set t := target fun w => 2 * degree_exponential_bound F * N w with ht
  have height_comparison_of_auxiliary_hypotheses : ∀ w, mixedEmbedding.normAtPlace w t = 2 * degree_exponential_bound F * N w := fun w =>
    norm_at_place_target _ (fun w => by have := h_le_1119 w; positivity) w
  obtain ⟨u, hu, hcov⟩ := h_le_1228 F (J : FractionalIdeal (𝓞 F)⁰ F) N
    (FractionalIdeal.coeIdeal_ne_zero.2 h_loc_4412) h_le_1119 hnorm (t - mixedEmbedding F (z₀ : F))
  obtain ⟨u', h_arg_10317, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  set z : 𝓞 F := z₀ + u' with hz
  have hdiff : ∀ w, mixedEmbedding.normAtPlace w (t - mixedEmbedding F (z : F)) ≤ degree_exponential_bound F * N w := by
    intro w
    have := hcov w
    have e1 : t - mixedEmbedding F (z₀ : F) - mixedEmbedding F ((algebraMap (𝓞 F) F) u') =
        t - mixedEmbedding F (z : F) := by
      have bounded_integral_weighted_coeff : ((z : 𝓞 F) : F) = (z₀ : F) + algebraMap (𝓞 F) F u' := rfl
      rw [bounded_integral_weighted_coeff, map_add]; abel
    rwa [e1] at this
  have hei_109 : ∀ w : InfinitePlace F, degree_exponential_bound F * N w ≤ w (z : F) := by
    intro w
    have h1 := mixedEmbedding.normAtPlace_add_le w (t - mixedEmbedding F (z : F)) (mixedEmbedding F (z : F))
    rw [sub_add_cancel, height_comparison_of_auxiliary_hypotheses, mixedEmbedding.normAtPlace_apply] at h1
    linarith [hdiff w]
  have height_linear_forms_le : ∀ w : InfinitePlace F, w (z : F) ≤ 3 * degree_exponential_bound F * N w := by
    intro w
    have h1 := mixedEmbedding.normAtPlace_add_le w t (-(t - mixedEmbedding F (z : F)))
    have e1 : t + -(t - mixedEmbedding F (z : F)) = mixedEmbedding F (z : F) := by abel
    rw [e1, mixedEmbedding.normAtPlace_neg, height_comparison_of_auxiliary_hypotheses, mixedEmbedding.normAtPlace_apply] at h1
    linarith [hdiff w]
  refine ⟨z, ?_, fun v wed_100 => ?_, fun v wed_100 j hj => ?_, fun w => ?_⟩
  · obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
    intro h0
    have := hei_109 w₀
    rw [h0] at this
    simp only [map_zero] at this
    nlinarith [h_le_1119 w₀]
  · have h_lt_451 : J ≤ v.asIdeal ^ e v := by
      rw [h_loc_2352]
      exact le_trans (Ideal.mul_le_left (I := ∏ v ∈ S, v.asIdeal ^ e v) (J := I))
        (Ideal.le_of_dvd (Finset.dvd_prod_of_mem (fun v => v.asIdeal ^ e v) wed_100))
    have : z - c v = (z₀ - c v) + u' := by rw [hz]; ring
    rw [this]
    exact Ideal.add_mem _ (h_mem_1502 v wed_100) (h_lt_451 h_arg_10317)
  · exact Ideal.add_mem _ (h_arg_6014 v wed_100 j hj) (Ideal.le_of_dvd hj (Ideal.mul_le_right h_arg_10317))
  · have hx : N w * max 1 (w η) = Real.exp ν := by
      rw [h_loc_22791]; dsimp only
      rw [Real.exp_sub, exp_pos_log_eq_max (apply_nonneg w η), div_mul_cancel₀ _ (by positivity)]
    calc w (z : F) * max 1 (w η) ≤ 3 * degree_exponential_bound F * N w * max 1 (w η) :=
          mul_le_mul_of_nonneg_right (height_linear_forms_le w) (by positivity)
      _ = 3 * degree_exponential_bound F * Real.exp ν := by rw [mul_assoc, hx]

end w_arith.Flat.LieFactorIsomorphism
