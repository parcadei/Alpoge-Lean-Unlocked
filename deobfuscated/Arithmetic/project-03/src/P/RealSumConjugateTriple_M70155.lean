import P.TwiceNormLeOfRotationNonneg_M50804
import P.MemDominantIndicesOfEqModulus_M56468

noncomputable section

namespace w_arith.Roth_1.Positivity_1

open w_arith.Roth_1.Subspace_1 Polynomial

variable {s : ℕ} {β : Fin s → ℂ} {Q : Fin s → ℂ[X]}

theorem dominant_term_estimate (hinj : Function.Injective β)
    (hq : abc_tuple_condition β)
    (nonvanishing_on_closed_ball_of_frequently : ∀ i, ∃ j, β j = starRingEnd ℂ (β i) ∧ Q j = (Q i).map (starRingEnd ℂ))
    {i₀ j : Fin s} (hi₀ : β i₀ = (dominantModulus_1 β : ℂ))
    (h_le_521 : (Q i₀).natDegree = dominantDegree_1 β Q) (hj : j ∈ dominantIndices_1 β)
    (degree_budget : β j ≠ (dominantModulus_1 β : ℂ)) (h_arg_14159 : (Q j).natDegree = dominantDegree_1 β Q)
    (he : 1 ≤ dominantDegree_1 β Q) (hD : dominantCount_1 β Q = 6) :
    ∃ j', β j' = starRingEnd ℂ (β j) ∧ Q j' = (Q j).map (starRingEnd ℂ) ∧ j ≠ i₀ ∧ j' ≠ i₀ ∧
      j' ≠ j ∧ dominantIndices_1 β = {i₀, j, j'} ∧ dominantDegree_1 β Q = 1 := by
  classical
  obtain ⟨has_independent_restrictions, -⟩ :=
    dominant_root_degree_criterion hinj hq nonvanishing_on_closed_ball_of_frequently hi₀ h_le_521 hj degree_budget h_arg_14159
  have he1 : dominantDegree_1 β Q = 1 := by omega
  obtain ⟨j', h_arg_9352, h_arg_13342⟩ := nonvanishing_on_closed_ball_of_frequently j
  have hji : j ≠ i₀ := fun h => degree_budget (h ▸ hi₀)
  have h_ne_46 : j' ≠ i₀ := by
    intro h
    apply degree_budget
    have h2 := congrArg (starRingEnd ℂ) (h_arg_9352.symm.trans (congrArg β h))
    rw [Complex.conj_conj, hi₀, Complex.conj_ofReal] at h2
    exact h2
  have h_ne_53 : j' ≠ j := fun h =>
    conj_ne_self_of_ne_dominant_root hinj hq hi₀ hj hji (by rw [← h_arg_9352, h])
  have h_loc_17313 : j' ∈ dominantIndices_1 β := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rw [h_arg_9352, Complex.norm_conj]
    exact (Finset.mem_filter.1 hj).2
  have h_mem_1304 := mem_dominant_indices_of_eq_modulus hi₀
  have h_le_2070 : (Q j').natDegree = (Q j).natDegree := by
    rw [h_arg_13342, natDegree_map_eq_of_injective (starRingEnd ℂ).injective]
  have hsub : ({i₀, j, j'} : Finset (Fin s)) ⊆ dominantIndices_1 β := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    exacts [h_mem_1304, hj, h_loc_17313]
  have hsum : ∑ i ∈ ({i₀, j, j'} : Finset (Fin s)), ((Q i).natDegree + 1) = 6 := by
    rw [Finset.sum_insert (by simp [hji.symm, h_ne_46.symm]), Finset.sum_pair h_ne_53.symm, h_le_2070]
    omega
  have heq : dominantIndices_1 β = {i₀, j, j'} := by
    refine (Finset.Subset.antisymm hsub fun i hi => ?_).symm
    by_contra hiS
    have h1 : ∑ t ∈ insert i ({i₀, j, j'} : Finset (Fin s)), ((Q t).natDegree + 1) ≤
        dominantCount_1 β Q := Finset.sum_le_sum_of_subset (Finset.insert_subset hi hsub)
    rw [Finset.sum_insert hiS, hsum, hD] at h1
    omega
  exact ⟨j', h_arg_9352, h_arg_13342, hji, h_ne_46, h_ne_53, heq, he1⟩

theorem real_sum_conjugate_triple {i₀ j j' : Fin s} (hji : j ≠ i₀) (h_ne_46 : j' ≠ i₀) (h_ne_53 : j' ≠ j)
    (T : Fin s → ℂ) (hT : T j' = starRingEnd ℂ (T j)) :
    (∑ i ∈ ({i₀, j, j'} : Finset (Fin s)), T i).re = (T i₀).re + 2 * (T j).re := by
  rw [Finset.sum_insert (by simp [hji.symm, h_ne_46.symm]), Finset.sum_pair h_ne_53.symm, hT,
    Complex.add_re, Complex.add_re, Complex.conj_re]
  ring

theorem eval_of_degree_le_one {P : ℂ[X]} (hP : P.natDegree ≤ 1) (y : ℂ) :
    P.eval y = P.coeff 0 + P.coeff 1 * y := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, mul_one, zero_add]

theorem dominant_triple_bound {i₀ j j' : Fin s} (hρ : dominantModulus_1 β ≠ 0)
    (hi₀ : β i₀ = (dominantModulus_1 β : ℂ)) (h_arg_9352 : β j' = starRingEnd ℂ (β j))
    (h_arg_13342 : Q j' = (Q j).map (starRingEnd ℂ)) (hji : j ≠ i₀) (h_ne_46 : j' ≠ i₀) (h_ne_53 : j' ≠ j)
    (hdom : dominantIndices_1 β = {i₀, j, j'}) (h₀ : (Q i₀).natDegree ≤ 1)
    (hj1 : (Q j).natDegree ≤ 1) (x : ℝ) (m : ℕ) :
    dominantPart_1 β Q x m = dominantModulus_1 β ^ m *
      (x * (((Q i₀).coeff 1).re + 2 * ((Q j).coeff 1 * (β j / dominantModulus_1 β) ^ m).re) +
        (((Q i₀).coeff 0).re + 2 * ((Q j).coeff 0 * (β j / dominantModulus_1 β) ^ m).re)) := by
  set ρ := dominantModulus_1 β with h_loc_19799
  have h_loc_19504 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  set l := β j / (ρ : ℂ) with hl
  have h_loc_16951 : β j = (ρ : ℂ) * l := by rw [hl, mul_div_cancel₀ _ h_loc_19504]
  have h_loc_19028 : ((Q j).map (starRingEnd ℂ)).natDegree ≤ 1 := by
    rwa [natDegree_map_eq_of_injective (starRingEnd ℂ).injective]
  have h_loc_19424 : (Q j').eval (x : ℂ) * β j' ^ m =
      starRingEnd ℂ ((Q j).eval (x : ℂ) * β j ^ m) := by
    rw [h_arg_13342, h_arg_9352, eval_of_degree_le_one h_loc_19028, eval_of_degree_le_one hj1, coeff_map,
      coeff_map]
    simp only [map_mul, map_add, map_pow, Complex.conj_ofReal]
  unfold dominantPart_1
  rw [hdom]
  refine (real_sum_conjugate_triple hji h_ne_46 h_ne_53 (fun i => (Q i).eval (x : ℂ) * β i ^ m) h_loc_19424).trans ?_
  simp only [hi₀, h_loc_16951, eval_of_degree_le_one h₀, eval_of_degree_le_one hj1, mul_pow,
    ← Complex.ofReal_pow, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem dominant_triple_comparison {i₀ j j' : Fin s} (hρ : dominantModulus_1 β ≠ 0)
    (hi₀ : β i₀ = (dominantModulus_1 β : ℂ)) (h_arg_9352 : β j' = starRingEnd ℂ (β j))
    (h_arg_13342 : Q j' = (Q j).map (starRingEnd ℂ)) (hji : j ≠ i₀) (h_ne_46 : j' ≠ i₀) (h_ne_53 : j' ≠ j)
    (hdom : dominantIndices_1 β = {i₀, j, j'}) (he1 : dominantDegree_1 β Q = 1) (m : ℕ) :
    dominantLead_1 β Q m = dominantModulus_1 β ^ m *
      (((Q i₀).coeff 1).re + 2 * ((Q j).coeff 1 * (β j / dominantModulus_1 β) ^ m).re) := by
  set ρ := dominantModulus_1 β with h_loc_19799
  have h_loc_19504 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ
  set l := β j / (ρ : ℂ) with hl
  have h_loc_16951 : β j = (ρ : ℂ) * l := by rw [hl, mul_div_cancel₀ _ h_loc_19504]
  have h_loc_19424 : (Q j').coeff 1 * β j' ^ m = starRingEnd ℂ ((Q j).coeff 1 * β j ^ m) := by
    rw [h_arg_13342, h_arg_9352, coeff_map, map_mul, map_pow]
  unfold dominantLead_1
  rw [hdom, he1]
  refine (real_sum_conjugate_triple hji h_ne_46 h_ne_53 (fun i => (Q i).coeff 1 * β i ^ m) h_loc_19424).trans ?_
  simp only [hi₀, h_loc_16951, mul_pow, ← Complex.ofReal_pow, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem dominant_term_estimate_1 (hinj : Function.Injective β) (hq : abc_tuple_condition β)
    (nonvanishing_on_closed_ball_of_frequently : ∀ i, ∃ j, β j = starRingEnd ℂ (β i) ∧ Q j = (Q i).map (starRingEnd ℂ))
    {i₀ j : Fin s} (hi₀ : β i₀ = (dominantModulus_1 β : ℂ))
    (h_le_521 : (Q i₀).natDegree = dominantDegree_1 β Q) (hj : j ∈ dominantIndices_1 β)
    (degree_budget : β j ≠ (dominantModulus_1 β : ℂ)) (h_arg_14159 : (Q j).natDegree = dominantDegree_1 β Q)
    (he : 1 ≤ dominantDegree_1 β Q) (hD : dominantCount_1 β Q = 6)
    (automorphy_function_size : ¬IsCriticalClass_1 7 β Q) (hst : ¬IsStableClass_1 β Q) (h_diff_61 : ¬IsOscillatingClass_1 β Q) :
    ∃ j', β j' = starRingEnd ℂ (β j) ∧ Q j' = (Q j).map (starRingEnd ℂ) ∧
      Q i₀ = (Q i₀).map (starRingEnd ℂ) ∧ (Q j).coeff 1 ≠ 0 ∧
      ((Q i₀).coeff 1).re = 2 * ‖(Q j).coeff 1‖ ∧ ‖β j / dominantModulus_1 β‖ = 1 ∧
      (∀ n : ℕ, 0 < n → (β j / dominantModulus_1 β) ^ n ≠ 1) ∧
      ∀ (A : ℝ) (z c : ℂ), A = ((Q i₀).coeff 1).re →
        z = -2 * starRingEnd ℂ ((Q j).coeff 1) / A → c = (Q j).coeff 0 * z →
        ‖z‖ = 1 ∧ 0 < A ∧
        ((((Q i₀).coeff 0).re + 2 * c.re < 0) ∨
          (((Q i₀).coeff 0).re + 2 * c.re = 0 ∧ 7 * A ≤ |-2 * c.im|)) ∧
        ∀ (x : ℝ) (m : ℕ), dominantPart_1 β Q x m = dominantModulus_1 β ^ m *
          ((A * x + -2 * c.re) * (1 - ((β j / dominantModulus_1 β) ^ m / z).re) +
            -2 * c.im * ((β j / dominantModulus_1 β) ^ m / z).im +
              (((Q i₀).coeff 0).re + 2 * c.re)) := by
  classical
  obtain ⟨j', h_arg_9352, h_arg_13342, hji, h_ne_46, h_ne_53, hdom, he1⟩ :=
    dominant_term_estimate hinj hq nonvanishing_on_closed_ball_of_frequently hi₀ h_le_521 hj degree_budget h_arg_14159 he hD
  have h_lt_505 : dominantModulus_1 β ≠ 0 := fun h => hq.1 i₀ (by rw [hi₀, h, Complex.ofReal_zero])
  have h_lt_112 : 0 < dominantModulus_1 β := lt_of_le_of_ne (NNReal.coe_nonneg _) (Ne.symm h_lt_505)
  have h_loc_11043 := dominant_triple_bound h_lt_505 hi₀ h_arg_9352 h_arg_13342 hji h_ne_46 h_ne_53 hdom
    (h_le_521.trans he1).le (h_arg_14159.trans he1).le
  have hlead := dominant_triple_comparison h_lt_505 hi₀ h_arg_9352 h_arg_13342 hji h_ne_46 h_ne_53 hdom he1
  set ρ := dominantModulus_1 β with h_loc_19799
  set l := β j / (ρ : ℂ) with hl
  obtain ⟨i', h_arg_2970, h_arg_2657⟩ := nonvanishing_on_closed_ball_of_frequently i₀
  have hi' : i' = i₀ := hinj (by rw [h_arg_2970, hi₀, Complex.conj_ofReal])
  have h_loc_17422 : Q i₀ = (Q i₀).map (starRingEnd ℂ) := by rw [← h_arg_2657, hi']
  have hb1 : (Q j).coeff 1 ≠ 0 := by
    have h_ne_zero_1135 : (Q j).natDegree = 1 := h_arg_14159.trans he1
    have h_le_7731 : Q j ≠ 0 := fun h => by simp [h] at h_ne_zero_1135
    have h1 := leadingCoeff_ne_zero.mpr h_le_7731
    rwa [leadingCoeff, h_ne_zero_1135] at h1
  have level_ne_one : ‖l‖ = 1 := by
    rw [hl, norm_div, (Finset.mem_filter.1 hj).2, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos h_lt_112, div_self h_lt_505]
  have hlr : ∀ n : ℕ, 0 < n → l ^ n ≠ 1 := by
    intro n hn
    rw [hl, ← hi₀]
    exact hq.2 j i₀ hji n hn
  have hnl : ∀ m : ℕ, 0 ≤ ((Q i₀).coeff 1).re + 2 * ((Q j).coeff 1 * l ^ m).re := by
    intro m
    have h1 : 0 ≤ dominantLead_1 β Q m := not_lt.mp fun h => h_diff_61 ⟨m, h⟩
    rw [hlead m] at h1
    exact (mul_nonneg_iff_of_pos_left (pow_pos h_lt_112 m)).mp h1
  have hA : ((Q i₀).coeff 1).re = 2 * ‖(Q j).coeff 1‖ := by
    refine le_antisymm ?_ (twice_norm_le_of_rotation_nonneg level_ne_one hlr hnl)
    by_contra hlt
    obtain ⟨X, hX⟩ := eventually_nonneg_rotation (b₀ := (Q j).coeff 0)
      (a₀ := ((Q i₀).coeff 0).re) level_ne_one (not_le.mp hlt)
    exact hst ⟨X, fun x hx m => by
      rw [h_loc_11043 x m]
      exact mul_nonneg (pow_nonneg h_lt_112.le m) (hX x hx m)⟩
  refine ⟨j', h_arg_9352, h_arg_13342, h_loc_17422, hb1, hA, level_ne_one, hlr, fun A z c h_arg_14139 hz hc => ?_⟩
  have admissible_forms_criterion : ‖(Q j).coeff 1‖ = A / 2 := by rw [h_arg_14139, hA]; ring
  have h_ne_zero_1198 : 0 < A := by
    rw [h_arg_14139, hA]
    exact mul_pos two_pos (norm_pos_iff.mpr hb1)
  have h_loc_13737 : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h_ne_zero_1198.ne'
  have h2n : ‖(-2 : ℂ)‖ = 2 := by simp
  have coordinate_height_bound_one : ‖z‖ = 1 := by
    rw [hz, norm_div, norm_mul, h2n, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos h_ne_zero_1198, admissible_forms_criterion]
    field_simp
  have h_loc_8439 : z ≠ 0 := fun h => by rw [h, norm_zero] at coordinate_height_bound_one; exact zero_ne_one coordinate_height_bound_one
  have h_ne_zero_1195 : (Q j).coeff 1 * starRingEnd ℂ ((Q j).coeff 1) = (((A / 2) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj', admissible_forms_criterion, Complex.ofReal_pow]
  have h_loc_18614 : (Q j).coeff 1 * z = ((-(A / 2) : ℝ) : ℂ) := by
    calc (Q j).coeff 1 * z = -2 * ((Q j).coeff 1 * starRingEnd ℂ ((Q j).coeff 1)) / A := by
          rw [hz]; ring
      _ = -2 * (((A / 2) ^ 2 : ℝ) : ℂ) / A := by rw [h_ne_zero_1195]
      _ = ((-(A / 2) : ℝ) : ℂ) := by
          rw [div_eq_iff h_loc_13737]
          push_cast
          ring
  have h_loc_8965 : ∀ (x : ℝ) (m : ℕ), dominantPart_1 β Q x m = ρ ^ m *
      ((A * x + -2 * c.re) * (1 - (l ^ m / z).re) + -2 * c.im * (l ^ m / z).im +
        (((Q i₀).coeff 0).re + 2 * c.re)) := by
    intro x m
    have e1 : (Q j).coeff 1 * l ^ m = ((Q j).coeff 1 * z) * (l ^ m / z) := by field_simp
    have e0 : (Q j).coeff 0 * l ^ m = ((Q j).coeff 0 * z) * (l ^ m / z) := by field_simp
    rw [h_loc_11043 x m, e1, e0, h_loc_18614, ← hc, Complex.re_ofReal_mul, Complex.mul_re, ← h_arg_14139]
    ring
  have hw : ∀ m : ℕ, ‖l ^ m / z‖ = 1 := fun m => by
    rw [norm_div, norm_pow, level_ne_one, one_pow, coordinate_height_bound_one, div_one]
  have hstab : ¬(0 < ((Q i₀).coeff 0).re + 2 * c.re ∨
      (((Q i₀).coeff 0).re + 2 * c.re = 0 ∧ -2 * c.im = 0)) := by
    intro hg
    obtain ⟨X, hX⟩ := eventually_nonneg_trig (C := -2 * c.re) h_ne_zero_1198 hg
    refine hst ⟨X, fun x hx m => ?_⟩
    have hw0 : l ^ m / z ≠ 0 := fun h => by
      have := hw m
      rw [h, norm_zero] at this
      exact zero_ne_one this
    have hcos := Complex.cos_arg hw0
    have h_mem_2166 := Complex.sin_arg (l ^ m / z)
    rw [hw m, div_one] at hcos h_mem_2166
    rw [h_loc_8965 x m]
    refine mul_nonneg (pow_nonneg h_lt_112.le m) ?_
    have h1 := hX x hx (Complex.arg (l ^ m / z))
    rwa [hcos, h_mem_2166] at h1
  refine ⟨coordinate_height_bound_one, h_ne_zero_1198, ?_, h_loc_8965⟩
  rcases lt_trichotomy (((Q i₀).coeff 0).re + 2 * c.re) 0 with hg | hg | hg
  · exact Or.inl hg
  · refine Or.inr ⟨hg, not_lt.mp fun h7 => ?_⟩
    rcases eq_or_ne (-2 * c.im) 0 with hB | hB
    · exact hstab (Or.inr ⟨hg, hB⟩)
    · exact automorphy_function_size ⟨l, z, A, -2 * c.im, -2 * c.re, level_ne_one, coordinate_height_bound_one, h_ne_zero_1198, abs_pos.mpr hB, h7,
        fun x m => by rw [h_loc_8965 x m, hg, add_zero]⟩
  · exact absurd (Or.inl hg) hstab

end w_arith.Roth_1.Positivity_1
