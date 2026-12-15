import P.ArithmeticComparisonPrinciple_M10578
import P.Nat_M51740
import P.EventualResidueModel_M46456
import P.PreservedByAdjointTranslation_M61670
import P.FieldRangeLeOfRatiosGenerate_M07370
import P.TensorPowerHeightLe_M37527
import P.NumberFieldCoordinateConditions_M43051

noncomputable section
namespace w_arith.Variants_1.IntegralVariants
open NumberField Module Height
open scoped nonZeroDivisors

namespace logarithmic_height_finite_place_condition

variable {F : Type} [Field F] [NumberField F]

def option_restriction {ι : Type} (s : Finset ι) (x : ι → F) : Option s → F :=
  fun o => o.elim 1 fun i => x i

theorem mul_height_option_restriction_le {ι : Type} (s : Finset ι) (x : ι → F) :
    mulHeight (option_restriction s x) ≤ ∏ i ∈ s, mulHeight₁ (x i) := by
  classical
  let T : (s → Fin 2) → F := fun f => ∏ i : s, ![x i, 1] (f i)
  let g : Option s → (s → Fin 2) := fun o => o.elim (fun _ => 1) fun i j => if j = i then 0 else 1
  have hT : mulHeight T = ∏ i : s, mulHeight ![x i, 1] := by
    refine mulHeight_fun_prod_eq (x := fun i : s => ![x i, 1]) fun i h => ?_
    simpa using congrFun h 1
  have hg : option_restriction s x = T ∘ g := by
    funext o
    rcases o with _ | i
    · simp [option_restriction, T, g]
    · simp only [option_restriction, Option.elim_some, Function.comp_apply, T, g]
      rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
      simp
  rw [hg, ← Finset.prod_coe_sort s]
  calc mulHeight (T ∘ g) ≤ mulHeight T := mulHeight_comp_le g T
    _ = ∏ i : s, mulHeight₁ (x i) := by rw [hT]; simp [mulHeight₁_eq_mulHeight]

theorem exists_common_denominator_eq_finite_place_prod {ι : Type} (s : Finset ι) (x : ι → F) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ i ∈ s, IsIntegral ℤ ((n : F) * x i) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert a s ha ih =>
    obtain ⟨n, hn, h⟩ := ih
    obtain ⟨m, hm, -, parabolic_automorphism_of_scale⟩ := NumberField.exists_nat_le_mulHeight₁ (x a)
    have log_height_nat_cast_le_finrank_mul : ∀ k : ℕ, IsIntegral ℤ (k : F) := fun k => by
      simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ F k))
    refine ⟨m * n, mul_ne_zero hm hn, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · have e : ((m * n : ℕ) : F) * x i = (n : F) * ((m : F) * x i) := by push_cast; ring
      rw [e]
      exact (log_height_nat_cast_le_finrank_mul n).mul parabolic_automorphism_of_scale
    · have e : ((m * n : ℕ) : F) * x i = (m : F) * ((n : F) * x i) := by push_cast; ring
      rw [e]
      exact (log_height_nat_cast_le_finrank_mul m).mul (h i hi)

theorem house_le_of_forall_norm_le {a : F} {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w a ≤ B) :
    house a ≤ B := by
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  have := h (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply] at this

theorem height_le_log_of_place_bound {a : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (h : ∀ w : InfinitePlace F, w (a : F) ≤ B) :
    translated_modular_norm.lie_hom_of_commutator a ≤ Real.log B :=
  Real.log_le_log (by positivity) (max_le hB (house_le_of_forall_norm_le (by linarith) h))

theorem log_discriminant_nonneg_3 : 0 ≤ AllDegreesForm_1.log_discriminant F := by
  unfold AllDegreesForm_1.log_discriminant
  refine div_nonneg (Real.log_nonneg ?_) (by positivity)
  have := Int.one_le_abs (NumberField.discr_ne_zero F)
  exact_mod_cast this

theorem one_le_degree_exponential_bound : 1 ≤ AllDegreesForm_1.degree_exponential_bound F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have he : 1 ≤ Real.exp (AllDegreesForm_1.log_discriminant F) := Real.one_le_exp log_discriminant_nonneg_3
  unfold AllDegreesForm_1.degree_exponential_bound
  nlinarith [mul_le_mul hd hd zero_le_one (by linarith)]

theorem log_degree_bound_le_twice_height_1 : Real.log (3 * AllDegreesForm_1.degree_exponential_bound F) ≤
    2 * AllDegreesForm_1.logarithmic_field_height F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hL : 0 ≤ AllDegreesForm_1.log_discriminant F := log_discriminant_nonneg_3
  have hl : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have abv_100 : Real.log 6 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num), show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  have e : Real.log (3 * AllDegreesForm_1.degree_exponential_bound F) =
      Real.log 6 + 2 * Real.log (finrank ℚ F) + AllDegreesForm_1.log_discriminant F := by
    unfold AllDegreesForm_1.degree_exponential_bound
    rw [show 3 * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (AllDegreesForm_1.log_discriminant F)) =
      6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (AllDegreesForm_1.log_discriminant F) by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_exp]
    push_cast; ring
  rw [e]
  unfold AllDegreesForm_1.logarithmic_field_height
  nlinarith [mul_nonneg hl hL]

theorem mul_height_option_product_formula {ι : Type} (s : Finset ι) (x : ι → F) {n : ℕ} (hn : n ≠ 0)
    (y : Option s → 𝓞 F)
    (hy : ∀ o, (y o : F) = n * option_restriction s x o) :
    (n : ℝ) ^ finrank ℚ F * ∏ w : InfinitePlace F, (⨆ o, w (option_restriction s x o)) ^ w.mult =
      mulHeight (option_restriction s x) * (Ideal.span (Set.range y)).absNorm := by
  have hn' : (n : F) ≠ 0 := by exact_mod_cast hn
  have hy0 : y ≠ 0 := fun h => by
    have := hy none
    rw [h] at this
    simp [option_restriction] at this
    exact hn' this.symm
  have key := NumberField.absNorm_mul_finprod_finitePlace_eq_one hy0
  have hyz : (fun o => (y o : F)) = (n : F) • option_restriction s x := by funext o; simp [hy]
  have eva_108 : (fun o => (y o : F)) ≠ 0 := fun h => hy0 (by funext o; simpa using congrFun h o)
  have hm := NumberField.mulHeight_eq eva_108
  rw [hyz, mulHeight_smul_eq_mulHeight _ hn'] at hm
  have hw : ∀ w : InfinitePlace F, (⨆ o, w (y o : F)) = n * ⨆ o, w (option_restriction s x o) := by
    intro w
    simp_rw [hy, map_mul, InfinitePlace.map_natCast]
    exact (Real.mul_iSup_of_nonneg (Nat.cast_nonneg n) _).symm
  rw [hm, mul_assoc, mul_comm (∏ᶠ v : FinitePlace F, _), key, mul_one]
  simp_rw [hw, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      InfinitePlace.sum_mult_eq]

theorem abs_norm_inv_scaled_ideal (n : ℕ) (A : Ideal (𝓞 F)) :
    ((FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F)⁻¹) *
      (A : FractionalIdeal (𝓞 F)⁰ F))⁻¹ : ℚ) : ℝ) = (n : ℝ) ^ finrank ℚ F / A.absNorm := by
  rw [map_inv₀, map_mul, FractionalIdeal.absNorm_span_singleton, FractionalIdeal.coeIdeal_absNorm,
    show ((n : F)⁻¹) = algebraMap ℚ F ((n : ℚ)⁻¹) by simp, Algebra.norm_algebraMap,
    abs_of_nonneg (by positivity)]
  push_cast
  rw [mul_inv, inv_pow, inv_inv, div_eq_mul_inv]

end logarithmic_height_finite_place_condition

open logarithmic_height_finite_place_condition in
theorem arithmetic_comparison_principle_holds : arithmetic_comparison_principle := by
  intro hE F _ _ ι s x
  classical
  obtain ⟨n, hn, hint⟩ := exists_common_denominator_eq_finite_place_prod s x
  have hn' : (n : F) ≠ 0 := by exact_mod_cast hn
  set z := option_restriction s x
  have hzint : ∀ o, IsIntegral ℤ ((n : F) * z o) := by
    rintro (_ | i)
    · simpa [z, option_restriction] using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ F n))
    · exact hint i i.2
  let y : Option s → 𝓞 F := fun o => ⟨(n : F) * z o, hzint o⟩
  have hy : ∀ o, (y o : F) = n * z o := fun o => rfl
  set A := Ideal.span (Set.range y)
  have h_ne_zero_861 : A ≠ ⊥ := by
    intro h
    have hmem : y none ∈ A := Ideal.subset_span ⟨none, rfl⟩
    rw [h, Ideal.mem_bot] at hmem
    have := hy none
    rw [hmem] at this
    simp [z, option_restriction] at this
    exact hn' this.symm
  set J : FractionalIdeal (𝓞 F)⁰ F := FractionalIdeal.spanSingleton _ ((n : F)⁻¹) *
      (A : FractionalIdeal (𝓞 F)⁰ F) with blo_104
  have h_loc_16021 : J ≠ 0 := by
    rw [blo_104]
    refine mul_ne_zero (by rw [ne_eq, FractionalIdeal.spanSingleton_eq_zero_iff]; exact
                             inv_ne_zero hn') ?_
    exact (FractionalIdeal.coeIdeal_ne_zero).2 h_ne_zero_861
  have hzJ : ∀ o, z o ∈ J := fun o => by
    refine FractionalIdeal.mem_singleton_mul.2
        ⟨(y o : F), (FractionalIdeal.mem_coeIdeal _).2 ⟨y o, Ideal.subset_span ⟨o, rfl⟩, rfl⟩, ?_⟩
    rw [hy, ← mul_assoc, inv_mul_cancel₀ hn', one_mul]
  set M : InfinitePlace F → ℝ := fun w => ⨆ o, w (z o) with hM
  have h_le_5587 : ∀ w o, w (z o) ≤ M w := fun w o =>
      le_ciSup (f := fun o => w (z o)) (Set.finite_range _).bddAbove o
  have hM1 : ∀ w, 1 ≤ M w := fun w => by simpa [z, option_restriction] using h_le_5587 w none
  set H := ∑ i ∈ s, AbcStatement_1.ht (x i) with hH
  set N : InfinitePlace F → ℝ := fun w => Real.exp H / M w with hN
  have h_le_1119 : ∀ w, 0 < N w := fun w => div_pos (Real.exp_pos H) (by linarith [hM1 w])
  have hd : 0 < finrank ℚ F := Module.finrank_pos
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp H ^ finrank ℚ F = ∏ i ∈ s, mulHeight₁ (x i) := by
    rw [← Real.exp_nat_mul, hH, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [AbcStatement_1.ht, mul_div_cancel₀ _ (by positivity), logHeight₁, Real.exp_log (mulHeight₁_pos _)]
  have hnorm : ((FractionalIdeal.absNorm J⁻¹ : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult := by
    rw [blo_104, abs_norm_inv_scaled_ideal]
    have hP : 0 < ∏ w : InfinitePlace F, M w ^ w.mult :=
      Finset.prod_pos fun w _ => pow_pos (by linarith [hM1 w]) _
    have h_mem_1609 : (0 : ℝ) < A.absNorm := by
      exact_mod_cast Nat.pos_of_ne_zero fun h => h_ne_zero_861 (Ideal.absNorm_eq_zero_iff.1 h)
    have height_bound_prod : ∏ w, N w ^ w.mult = Real.exp H ^ finrank ℚ F / ∏ w : InfinitePlace F,
        M w ^ w.mult := by
      simp_rw [hN, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum,
          InfinitePlace.sum_mult_eq]
    rw [height_bound_prod, div_le_div_iff₀ h_mem_1609 hP, mul_height_option_product_formula s x hn y hy, parabolic_lie_automorphism_exp_of_nilpotent_ad]
    exact mul_le_mul_of_nonneg_right (mul_height_option_restriction_le s x) h_mem_1609.le
  obtain ⟨u, hu, noe_100⟩ := hE F J⁻¹ N (inv_ne_zero h_loc_16021) h_le_1119 hnorm
  have h_integrable_48 : ∀ o, ∃ b : 𝓞 F, (b : F) = u * z o := fun o => by
    obtain ⟨b, hb⟩ := (FractionalIdeal.mem_one_iff _).1
        (((FractionalIdeal.mem_inv_iff h_loc_16021).1 hu) (z o) (hzJ o))
    exact ⟨b, hb⟩
  choose b hb using h_integrable_48
  have hμ : 1 ≤ AllDegreesForm_1.degree_exponential_bound F := one_le_degree_exponential_bound
  have hH : 0 ≤ H := Finset.sum_nonneg fun i _ =>
      div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hwu : ∀ w : InfinitePlace F, w u * M w ≤ 3 * AllDegreesForm_1.degree_exponential_bound F * Real.exp H :=
      fun w => by
    have first_period_eq : 0 < M w := by linarith [hM1 w]
    calc w u * M w ≤ 3 * AllDegreesForm_1.degree_exponential_bound F * N w * M w :=
          mul_le_mul_of_nonneg_right (noe_100 w).2 first_period_eq.le
      _ = 3 * AllDegreesForm_1.degree_exponential_bound F * Real.exp H := by rw [hN]; field_simp
  have hB1 : 1 ≤ 3 * AllDegreesForm_1.degree_exponential_bound F * Real.exp H := by
    nlinarith [Real.one_le_exp hH]
  have exh_100 : Real.log (3 * AllDegreesForm_1.degree_exponential_bound F * Real.exp H) ≤
      H + 2 * AllDegreesForm_1.logarithmic_field_height F := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp]
    linarith [log_degree_bound_le_twice_height_1 (F := F)]
  have analytic_polynomial_condition_of_special_linear : (b none : F) = u := by rw [hb]; simp [z, option_restriction]
  refine ⟨b none, fun i => if h : i ∈ s then b (some ⟨i, h⟩) else 0, ?_, ?_, ?_⟩
  · intro h0
    have hu0 : u = 0 := by rw [← analytic_polynomial_condition_of_special_linear, h0]; simp
    let w : InfinitePlace F := Classical.arbitrary _
    have := (noe_100 w).1
    rw [hu0, map_zero] at this
    exact absurd this (not_le.2 (mul_pos (by linarith) (h_le_1119 w)))
  · refine (height_le_log_of_place_bound hB1 fun w => ?_).trans exh_100
    rw [analytic_polynomial_condition_of_special_linear]
    exact (le_mul_of_one_le_right (by positivity) (hM1 w)).trans (hwu w)
  · intro i hi
    simp only [hi, dite_true]
    have hxi : (b (some ⟨i, hi⟩) : F) = u * x i := by rw [hb]; simp [z, option_restriction]
    refine ⟨by rw [hxi, analytic_polynomial_condition_of_special_linear], (height_le_log_of_place_bound hB1 fun w => ?_).trans exh_100⟩
    rw [hxi, map_mul]
    have := h_le_5587 w (some ⟨i, hi⟩)
    simp only [z, option_restriction, Option.elim_some] at this
    exact (mul_le_mul_of_nonneg_left this (by positivity)).trans (hwu w)

end w_arith.Variants_1.IntegralVariants
