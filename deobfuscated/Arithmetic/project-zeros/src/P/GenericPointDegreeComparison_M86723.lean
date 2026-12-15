module

public import P.PrimePowerWindowIterateJump_M88766
public import Mathlib.Analysis.Complex.ExponentialBounds
public import P.MeasurableOfCompatibleReduction_M05791

@[expose] public section

noncomputable section

open scoped BigOperators

namespace ExtendedRiemannHypothesis_1

open IntegralThresholds

variable {G : Type*} [Group G] [Fintype G]

def generic_point_degree_comparison (η' L : ℝ) (n : ℕ) (F : G → ℝ → ℝ) : G → ℝ → ℝ := fun τ u =>
  if L ≤ ⌊u / η'⌋ * η' ∧ (⌊u / η'⌋ + 1) * η' ≤ 2 * L then
    n - max (F τ (⌊u / η'⌋ * η' - L)) (F τ ((⌊u / η'⌋ + 1) * η' - L))
  else 0

def integrability_cutoff (η' : ℝ) : ℕ := ⌊Real.log 2 / η'⌋₊

def log_interval_count (η' L : ℝ) : ℕ := ⌈L / (η' * integrability_cutoff η')⌉₊ + 1

def localized_function_piece (η' L : ℝ) (n : ℕ) (F : G → ℝ → ℝ) (i : ℕ) : G → ℝ → ℝ := fun τ u =>
  if ⌈L / η'⌉ ≤ ⌊u / η'⌋ ∧ (⌊u / η'⌋ - ⌈L / η'⌉) / (integrability_cutoff η' : ℤ) = i then generic_point_degree_comparison η' L n F τ u else 0

private theorem interval_defect_eq_if {η' L : ℝ} {n : ℕ} {F : G → ℝ → ℝ} (hη : 0 < η') (τ : G) (k : ℤ) :
    generic_point_degree_comparison η' L n F τ ((k : ℝ) * η') = if L ≤ (k : ℝ) * η' ∧ ((k : ℝ) + 1) * η' ≤ 2 * L then
      (n : ℝ) - max (F τ ((k : ℝ) * η' - L)) (F τ (((k : ℝ) + 1) * η' - L)) else 0 := by
  simp only [generic_point_degree_comparison, floor_int_mul_div_cancel hη]

section Block

variable {η' l L : ℝ} {n J : ℕ} {F : G → ℝ → ℝ}

theorem degree_comparison_nonneg (hFn : ∀ τ u, F τ u ≤ n) (τ : G) (u : ℝ) : 0 ≤ generic_point_degree_comparison η' L n F τ u := by
  simp only [generic_point_degree_comparison]
  split_ifs
  · exact sub_nonneg.2 (max_le (hFn τ _) (hFn τ _))
  · exact le_rfl

theorem degree_comparison_le (hF0 : ∀ τ u, 0 ≤ F τ u) (τ : G) (u : ℝ) : generic_point_degree_comparison η' L n F τ u ≤ n := by
  simp only [generic_point_degree_comparison]
  split_ifs
  · exact sub_le_self _ ((hF0 τ _).trans (le_max_left _ _))
  · exact Nat.cast_nonneg n

theorem degree_comparison_eq_zero (hη : 0 < η') (τ : G) {u : ℝ} (hu : u < L ∨ 2 * L ≤ u) : generic_point_degree_comparison η' L n F τ u = 0 := by
  simp only [generic_point_degree_comparison]
  rw [if_neg]
  rintro ⟨h1, h2⟩
  obtain ⟨c1, c2⟩ := integral_antitone_bounds hη u
  rcases hu with hu | hu <;> linarith

theorem reduction_step_compatible_1 (hη : 0 < η') (τ : G) : compatible_reduction_step η' (generic_point_degree_comparison η' L n F τ) := by
  intro u
  simp only [generic_point_degree_comparison, floor_mul_floor_div hη]

theorem generic_point_degree_nat (hF0 : ∀ τ u, 0 ≤ F τ u) (hFn : ∀ τ u, F τ u ≤ n) (h_loc_20310 : ∀ τ u, ∃ m : ℕ, F τ u = m)
    (τ : G) (u : ℝ) : ∃ m : ℕ, generic_point_degree_comparison η' L n F τ u = m := by
  simp only [generic_point_degree_comparison]
  split_ifs
  · obtain ⟨m1, hm1⟩ := h_loc_20310 τ (⌊u / η'⌋ * η' - L)
    obtain ⟨dot_product_singleton_words, par_101⟩ := h_loc_20310 τ ((⌊u / η'⌋ + 1) * η' - L)
    have h1 : (m1 : ℝ) ≤ n := by rw [← hm1]; exact hFn τ _
    have h2 : (dot_product_singleton_words : ℝ) ≤ n := by rw [← par_101]; exact hFn τ _
    have hmax : max m1 dot_product_singleton_words ≤ n := max_le (by exact_mod_cast h1) (by exact_mod_cast h2)
    refine ⟨n - max m1 dot_product_singleton_words, ?_⟩
    rw [hm1, par_101, Nat.cast_sub hmax, Nat.cast_max]
  · exact ⟨0, by simp⟩

theorem degree_comparison_add_le (hη : 0 < η') (hFn : ∀ τ u, F τ u ≤ n) (h_arg_11102 : ∀ τ, compatible_reduction_step η' (F τ)) (τ : G) (u : ℝ) :
    F τ u + generic_point_degree_comparison η' L n F τ (u + L) ≤ n := by
  simp only [generic_point_degree_comparison]
  split_ifs with h
  · obtain ⟨c1, c2⟩ := integral_antitone_bounds hη (u + L)
    have hs := step_value_eq_endpoint hη (h_arg_11102 τ) (a := (⌊(u + L) / η'⌋ : ℝ) * η' - L) (u := u)
      (by linarith) (by linarith)
    have e : (⌊(u + L) / η'⌋ : ℝ) * η' - L + η' = ((⌊(u + L) / η'⌋ : ℝ) + 1) * η' - L := by ring
    rw [e] at hs
    rcases hs with hs | hs
    · rw [hs]
      linarith [le_max_left (F τ ((⌊(u + L) / η'⌋ : ℝ) * η' - L))
        (F τ (((⌊(u + L) / η'⌋ : ℝ) + 1) * η' - L))]
    · rw [hs]
      linarith [le_max_right (F τ ((⌊(u + L) / η'⌋ : ℝ) * η' - L))
        (F τ (((⌊(u + L) / η'⌋ : ℝ) + 1) * η' - L))]
  · rw [add_zero]
    exact hFn τ u

private theorem exists_admissible_iterates (hη : 0 < η') (hl : 0 ≤ l) (h_loc_18130 : l ≤ L) (hF0 : ∀ τ u, 0 ≤ F τ u)
    (hFn : ∀ τ u, F τ u ≤ n) (hFs : ∀ τ u, u < 0 ∨ l ≤ u → F τ u = 0) (h_arg_11102 : ∀ τ, compatible_reduction_step η' (F τ))
    (blo_104 : ∀ τ, prime_power_window_iterate_jump_1 η' (F τ) (-1) (⌈l / η'⌉ + 1) ≤ J) (τ : G) :
    (n : ℝ) * L - (∫ u in (0 : ℝ)..l, F τ u) - n * η' * (J + 4) ≤ ∫ u in L..2 * L, generic_point_degree_comparison η' L n F τ u := by
  have h_mem_1880 := blo_104 τ
  unfold prime_power_window_iterate_jump_1 at h_mem_1880
  obtain ⟨automorphic_forms_1, h_le_4490⟩ : ∃ automorphic_forms_1 : Finset ℤ, automorphic_forms_1 = (Finset.Ico (-1 : ℤ) (⌈l / η'⌉ + 1)).filter
      (fun k : ℤ => F τ (k * η') ≠ F τ ((k + 1) * η')) := ⟨_, rfl⟩
  rw [← h_le_4490] at h_mem_1880
  obtain ⟨B, h_arg_4920⟩ : ∃ B : Finset ℤ,
      B = insert ⌊L / η'⌋ (insert ⌊2 * L / η'⌋ (automorphic_forms_1.image (· - ⌊-L / η'⌋))) := ⟨_, rfl⟩
  have hBc : (B.card : ℝ) ≤ J + 4 := by
    have h1 : B.card ≤ automorphic_forms_1.card + 2 := by
      rw [h_arg_4920]
      exact card_elimination_set_le _ _ _ _
    have h2 : B.card ≤ J + 4 := by omega
    exact_mod_cast h2
  have h_monic_9 : Measurable (F τ) := measurable_of_compatible_reduction (h_arg_11102 τ)
  have h_integrable_89 : IntervalIntegrable (fun u => F τ (u - L)) MeasureTheory.volume L (2 * L) :=
    interval_integrable_of_bounded_1 (h_monic_9.comp (measurable_id.sub_const L)) n
      (fun u => by show |F τ (u - L)| ≤ n; rw [abs_of_nonneg (hF0 τ _)]; exact hFn τ _) _ _
  have ib : IntervalIntegrable (fun u => if ⌊u / η'⌋ ∈ B then (1 : ℝ) else 0)
      MeasureTheory.volume L (2 * L) :=
    interval_integrable_of_bounded_1 (measurable_of_compatible_reduction (η' := η') (f := fun u => if ⌊u / η'⌋ ∈ B then (1 : ℝ) else 0)
      (fun u => by simp only [floor_mul_floor_div hη])) 1 (fun u => by split_ifs <;> norm_num) _ _
  have matrix_family_bilinear_form : IntervalIntegrable (generic_point_degree_comparison η' L n F τ) MeasureTheory.volume L (2 * L) :=
    interval_integrable_of_bounded_1 (measurable_of_compatible_reduction (reduction_step_compatible_1 hη τ)) n
      (fun u => by rw [abs_of_nonneg (degree_comparison_nonneg hFn τ u)]; exact degree_comparison_le hF0 τ u) _ _
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ u ∈ Set.Icc L (2 * L),
      ((n : ℝ) - F τ (u - L)) - n * (if ⌊u / η'⌋ ∈ B then (1 : ℝ) else 0) ≤ generic_point_degree_comparison η' L n F τ u := by
    intro u hu
    by_cases hk : ⌊u / η'⌋ ∈ B
    · rw [if_pos hk, mul_one]
      linarith [hF0 τ (u - L), degree_comparison_nonneg (η' := η') (L := L) hFn τ u]
    · rw [if_neg hk, mul_zero, sub_zero]
      rw [h_arg_4920] at hk
      simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists, not_and] at hk
      obtain ⟨val_151, valuation_condition_of_analytic_hypotheses, prime_measure_eq_4⟩ := hk
      obtain ⟨c1, c2⟩ := integral_antitone_bounds hη u
      have lo : ⌊L / η'⌋ ≤ ⌊u / η'⌋ := Int.floor_mono (div_le_div_of_nonneg_right hu.1 hη.le)
      have hi : ⌊u / η'⌋ ≤ ⌊2 * L / η'⌋ := Int.floor_mono (div_le_div_of_nonneg_right hu.2 hη.le)
      have lo' : ⌊L / η'⌋ + 1 ≤ ⌊u / η'⌋ := by omega
      have hi' : ⌊u / η'⌋ + 1 ≤ ⌊2 * L / η'⌋ := by omega
      obtain ⟨h_mem_1524, core_of_explicit_bounds⟩ := cell_bounds_of_floor_bounds hη lo' hi'
      have hnj : F τ ((⌊u / η'⌋ : ℝ) * η' - L) = F τ (((⌊u / η'⌋ : ℝ) + 1) * η' - L) := by
        by_contra eva_108
        refine prime_measure_eq_4 (⌊u / η'⌋ + ⌊-L / η'⌋) ?_ (by ring)
        rw [h_le_4490]
        exact mem_jump_indices hη hFs τ (shifted_grid_values_ne hη (h_arg_11102 τ) L _ eva_108)
      simp only [generic_point_degree_comparison]
      rw [if_pos ⟨h_mem_1524, core_of_explicit_bounds⟩]
      rcases step_value_eq_endpoint hη (h_arg_11102 τ) (a := (⌊u / η'⌋ : ℝ) * η' - L) (u := u - L)
        (by linarith) (by linarith) with h | h
      · have h_le_8669 : max (F τ ((⌊u / η'⌋ : ℝ) * η' - L)) (F τ (((⌊u / η'⌋ : ℝ) + 1) * η' - L)) =
            F τ (u - L) := by rw [h, ← hnj, max_self]
        linarith
      · have e : (⌊u / η'⌋ : ℝ) * η' - L + η' = ((⌊u / η'⌋ : ℝ) + 1) * η' - L := by ring
        rw [e] at h
        have h_le_8669 : max (F τ ((⌊u / η'⌋ : ℝ) * η' - L)) (F τ (((⌊u / η'⌋ : ℝ) + 1) * η' - L)) =
            F τ (u - L) := by rw [h, hnj, max_self]
        linarith
  have hmono := intervalIntegral.integral_mono_on (by linarith : L ≤ 2 * L)
    ((intervalIntegrable_const.sub h_integrable_89).sub (ib.const_mul (n : ℝ))) matrix_family_bilinear_form exists_ad_nilpotent_eigenvector_of_row_pairings
  rw [intervalIntegral.integral_sub (intervalIntegrable_const.sub h_integrable_89) (ib.const_mul (n : ℝ)),
    intervalIntegral.integral_sub intervalIntegrable_const h_integrable_89, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hshift : ∫ u in L..2 * L, F τ (u - L) = ∫ u in (0 : ℝ)..l, F τ u :=
    integral_translate_eq_of_vanish (h_arg_11102 τ) (M := n) (fun u => by rw [abs_of_nonneg (hF0 τ u)]; exact hFn τ u)
      (fun u hu => hFs τ u (Or.inr hu)) h_loc_18130
  have h_loc_18740 := integral_floor_cells_le_card hη (by linarith : L ≤ 2 * L) B
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hlast : (n : ℝ) * ∫ u in L..2 * L, (if ⌊u / η'⌋ ∈ B then (1 : ℝ) else 0) ≤
      n * η' * (J + 4) := by
    calc (n : ℝ) * ∫ u in L..2 * L, (if ⌊u / η'⌋ ∈ B then (1 : ℝ) else 0) ≤ n * (η' * B.card) :=
          mul_le_mul_of_nonneg_left h_loc_18740 hn
      _ ≤ n * (η' * (J + 4)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBc hη.le) hn
      _ = n * η' * (J + 4) := by ring
  rw [hshift] at hmono
  linarith

theorem integral_admissible_profile_bound (hη : 0 < η') (hl : 0 ≤ l) (h_loc_18130 : l ≤ L) (hF0 : ∀ τ u, 0 ≤ F τ u)
    (hFn : ∀ τ u, F τ u ≤ n) (hFs : ∀ τ u, u < 0 ∨ l ≤ u → F τ u = 0) (h_arg_11102 : ∀ τ, compatible_reduction_step η' (F τ))
    (blo_104 : ∀ τ, prime_power_window_iterate_jump_1 η' (F τ) (-1) (⌈l / η'⌉ + 1) ≤ J) :
    (Fintype.card G : ℝ) * n * L - paired_integrals_eq_diagonal l F - Fintype.card G * n * η' * (J + 4) ≤
      ∑ τ : G, ∫ u in L..2 * L, generic_point_degree_comparison η' L n F τ u := by
  have hs := Finset.sum_le_sum (fun τ (_ : τ ∈ Finset.univ) =>
    exists_admissible_iterates hη hl h_loc_18130 hF0 hFn hFs h_arg_11102 blo_104 τ)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  unfold paired_integrals_eq_diagonal
  linarith

theorem iterate_generic_point_admissible (hη : 0 < η') (hl : 0 ≤ l) (h_loc_18130 : l ≤ L) (hFs : ∀ τ u, u < 0 ∨ l ≤ u → F τ u = 0)
    (h_arg_11102 : ∀ τ, compatible_reduction_step η' (F τ)) (blo_104 : ∀ τ, prime_power_window_iterate_jump_1 η' (F τ) (-1) (⌈l / η'⌉ + 1) ≤ J) (τ : G) :
    prime_power_window_iterate_jump_1 η' (generic_point_degree_comparison η' L n F τ) (⌊L / η'⌋ - 1) (⌈2 * L / η'⌉ + 1) ≤ 2 * J + 4 := by
  have h_mem_1880 := blo_104 τ
  unfold prime_power_window_iterate_jump_1 at h_mem_1880 ⊢
  obtain ⟨automorphic_forms_1, h_le_4490⟩ : ∃ automorphic_forms_1 : Finset ℤ, automorphic_forms_1 = (Finset.Ico (-1 : ℤ) (⌈l / η'⌉ + 1)).filter
      (fun k : ℤ => F τ (k * η') ≠ F τ ((k + 1) * η')) := ⟨_, rfl⟩
  rw [← h_le_4490] at h_mem_1880
  refine (Finset.card_le_card (t := automorphic_forms_1.image (· - ⌊-L / η'⌋) ∪ automorphic_forms_1.image (· - ⌊-L / η'⌋ - 1) ∪
    {⌈L / η'⌉ - 1, ⌊2 * L / η'⌋ - 1}) ?_).trans ?_
  · intro k hk
    rw [Finset.mem_filter] at hk
    obtain ⟨-, hk⟩ := hk
    have e := interval_defect_eq_if (L := L) (n := n) (F := F) hη τ (k + 1)
    push_cast at e
    rw [interval_defect_eq_if hη τ k, e] at hk
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    split_ifs at hk with h1 h2 h2
    · by_cases hAB : F τ ((k : ℝ) * η' - L) = F τ (((k : ℝ) + 1) * η' - L)
      · have hBC : F τ (((k : ℝ) + 1) * η' - L) ≠ F τ (((k : ℝ) + 1 + 1) * η' - L) := by
          intro hBC
          apply hk
          rw [hAB, hBC]
        have hj := shifted_grid_values_ne hη (h_arg_11102 τ) L (k + 1) (by push_cast; exact hBC)
        exact Or.inl (Or.inr ⟨k + 1 + ⌊-L / η'⌋, by rw [h_le_4490]; exact mem_jump_indices hη hFs τ hj, by ring⟩)
      · exact Or.inl (Or.inl ⟨k + ⌊-L / η'⌋, by
          rw [h_le_4490]; exact mem_jump_indices hη hFs τ (shifted_grid_values_ne hη (h_arg_11102 τ) L k hAB), by ring⟩)
    · have := floor_eq_succ_of_last_cell hη h1 h2
      right; right; omega
    · have := ceil_eq_succ_of_first_cell hη h1 h2
      right; left; omega
    · exact absurd rfl hk
  · have h1 := Finset.card_union_le (automorphic_forms_1.image (· - ⌊-L / η'⌋) ∪ automorphic_forms_1.image (· - ⌊-L / η'⌋ - 1))
      ({⌈L / η'⌉ - 1, ⌊2 * L / η'⌋ - 1} : Finset ℤ)
    have h2 := Finset.card_union_le (automorphic_forms_1.image (· - ⌊-L / η'⌋)) (automorphic_forms_1.image (· - ⌊-L / η'⌋ - 1))
    have h3 := Finset.card_image_le (s := automorphic_forms_1) (f := (· - ⌊-L / η'⌋))
    have h4 := Finset.card_image_le (s := automorphic_forms_1) (f := (· - ⌊-L / η'⌋ - 1))
    have h5 : ({⌈L / η'⌉ - 1, ⌊2 * L / η'⌋ - 1} : Finset ℤ).card ≤ 2 := Finset.card_le_two
    omega

end Block

theorem integrability_cutoff_bounds {η' : ℝ} (hη : 0 < η') (h_le_3447 : η' ≤ 1 / 10) :
    0 < integrability_cutoff η' ∧ η' * integrability_cutoff η' ≤ Real.log 2 := by
  have exh_100 : (69 : ℝ) / 100 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have h1 : 1 ≤ Real.log 2 / η' := by rw [le_div_iff₀ hη]; linarith
  refine ⟨Nat.floor_pos.2 h1, ?_⟩
  have h2 : (integrability_cutoff η' : ℝ) ≤ Real.log 2 / η' := Nat.floor_le (le_trans zero_le_one h1)
  calc η' * (integrability_cutoff η' : ℝ) ≤ η' * (Real.log 2 / η') := mul_le_mul_of_nonneg_left h2 hη.le
    _ = Real.log 2 := by rw [mul_div_assoc', mul_div_cancel_left₀ _ hη.ne']

theorem integrable_scale_le_three_mul {η' L : ℝ} (hη : 0 < η') (h_le_3447 : η' ≤ 1 / 10) (hL : 2 ≤ L) :
    (log_interval_count η' L : ℝ) ≤ 3 * L := by
  obtain ⟨hW, -⟩ := integrability_cutoff_bounds hη h_le_3447
  have exh_100 : (69 : ℝ) / 100 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hWl : Real.log 2 / η' < (integrability_cutoff η' : ℝ) + 1 := Nat.lt_floor_add_one _
  have h_mem_50 : (59 : ℝ) / 100 ≤ η' * integrability_cutoff η' := by
    have := (div_lt_iff₀ hη).1 hWl
    nlinarith
  have hc := Nat.ceil_lt_add_one
    (div_nonneg (by linarith : (0 : ℝ) ≤ L) (by linarith : (0 : ℝ) ≤ η' * integrability_cutoff η'))
  have hq : L / (η' * integrability_cutoff η') ≤ L / (59 / 100) :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) h_mem_50
  unfold log_interval_count
  push_cast
  have : L / (59 / 100) = 100 / 59 * L := by ring
  linarith

section colored_interpolation_condition

variable {η' L : ℝ} {n : ℕ} {F : G → ℝ → ℝ}

theorem localized_piece_eq_profile (hη : 0 < η') (h_le_3447 : η' ≤ 1 / 10) (hL : 0 ≤ L) (τ : G) (u : ℝ) :
    ∑ i ∈ Finset.range (log_interval_count η' L), localized_function_piece η' L n F i τ u = generic_point_degree_comparison η' L n F τ u := by
  by_cases hp : generic_point_degree_comparison η' L n F τ u = 0
  · rw [hp]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    unfold localized_function_piece
    split_ifs
    · exact hp
    · rfl
  · obtain ⟨hW, -⟩ := integrability_cutoff_bounds hη h_le_3447
    have combine_arithmetic_bounds : L ≤ (⌊u / η'⌋ : ℝ) * η' ∧ ((⌊u / η'⌋ : ℝ) + 1) * η' ≤ 2 * L := by
      by_contra hc
      exact hp (by simp only [generic_point_degree_comparison]; rw [if_neg hc])
    have h_loc_23649 : (0 : ℤ) < (integrability_cutoff η' : ℤ) := by exact_mod_cast hW
    have hWr : (0 : ℝ) < (integrability_cutoff η' : ℝ) := by exact_mod_cast hW
    have h_loc_24255 : ⌈L / η'⌉ ≤ ⌊u / η'⌋ := Int.ceil_le.2 ((div_le_iff₀ hη).2 combine_arithmetic_bounds.1)
    have tan_101 : 0 ≤ (⌊u / η'⌋ - ⌈L / η'⌉) / (integrability_cutoff η' : ℤ) := Int.ediv_nonneg (by omega) h_loc_23649.le
    have e1 := Int.mul_ediv_add_emod (⌊u / η'⌋ - ⌈L / η'⌉) (integrability_cutoff η' : ℤ)
    have e2 := Int.emod_nonneg (⌊u / η'⌋ - ⌈L / η'⌉) h_loc_23649.ne'
    have hqW : (integrability_cutoff η' : ℝ) * (((⌊u / η'⌋ - ⌈L / η'⌉) / (integrability_cutoff η' : ℤ) : ℤ) : ℝ) ≤ L / η' := by
      have h1 : (integrability_cutoff η' : ℤ) * ((⌊u / η'⌋ - ⌈L / η'⌉) / (integrability_cutoff η' : ℤ)) ≤ ⌊u / η'⌋ - ⌈L / η'⌉ := by
        linarith
      have h_loc_21736 : (integrability_cutoff η' : ℝ) * (((⌊u / η'⌋ - ⌈L / η'⌉) / (integrability_cutoff η' : ℤ) : ℤ) : ℝ) ≤
          (⌊u / η'⌋ : ℝ) - ⌈L / η'⌉ := by exact_mod_cast h1
      have h2 : L / η' ≤ (⌈L / η'⌉ : ℝ) := Int.le_ceil _
      have h3 : (⌊u / η'⌋ : ℝ) + 1 ≤ 2 * L / η' := (le_div_iff₀ hη).2 combine_arithmetic_bounds.2
      have h4 : 2 * L / η' = 2 * (L / η') := by ring
      linarith
    have h_le_7927 : (((⌊u / η'⌋ - ⌈L / η'⌉) / (integrability_cutoff η' : ℤ) : ℤ) : ℝ) ≤ L / (η' * integrability_cutoff η') := by
      rw [← div_div, le_div_iff₀ hWr, mul_comm]
      exact hqW
    have hmem : ((⌊u / η'⌋ - ⌈L / η'⌉) / (integrability_cutoff η' : ℤ)).toNat ∈ Finset.range (log_interval_count η' L) := by
      rw [Finset.mem_range]
      unfold log_interval_count
      have h5 : (((⌊u / η'⌋ - ⌈L / η'⌉) / (integrability_cutoff η' : ℤ)).toNat : ℝ) ≤ ⌈L / (η' * integrability_cutoff η')⌉₊ := by
        have abv_100 : (((⌊u / η'⌋ - ⌈L / η'⌉) / (integrability_cutoff η' : ℤ)).toNat : ℝ) =
            (((⌊u / η'⌋ - ⌈L / η'⌉) / (integrability_cutoff η' : ℤ) : ℤ) : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg tan_101
        rw [abv_100]
        exact h_le_7927.trans (Nat.le_ceil _)
      have h7 : ((⌊u / η'⌋ - ⌈L / η'⌉) / (integrability_cutoff η' : ℤ)).toNat ≤ ⌈L / (η' * integrability_cutoff η')⌉₊ := by
        exact_mod_cast h5
      omega
    rw [Finset.sum_eq_single_of_mem _ hmem]
    · unfold localized_function_piece
      rw [if_pos ⟨h_loc_24255, (Int.toNat_of_nonneg tan_101).symm⟩]
    · intro i _ hi
      unfold localized_function_piece
      rw [if_neg]
      rintro ⟨-, h⟩
      apply hi
      rw [h]
      simp

theorem localized_piece_compatible (hη : 0 < η') (i : ℕ) (τ : G) : compatible_reduction_step η' (localized_function_piece η' L n F i τ) := by
  intro u
  simp only [localized_function_piece, generic_point_degree_comparison, floor_mul_floor_div hη]

theorem localized_eq_zero_outside (hη : 0 < η') (h_le_3447 : η' ≤ 1 / 10) (i : ℕ) (τ : G) {u : ℝ}
    (hu : u < (⌈L / η'⌉ + i * integrability_cutoff η') * η' ∨ (⌈L / η'⌉ + (i + 1) * integrability_cutoff η') * η' ≤ u) :
    localized_function_piece η' L n F i τ u = 0 := by
  obtain ⟨hW, -⟩ := integrability_cutoff_bounds hη h_le_3447
  unfold localized_function_piece
  rw [if_neg]
  rintro ⟨h1, h2⟩
  have h_loc_23649 : (0 : ℤ) < (integrability_cutoff η' : ℤ) := by exact_mod_cast hW
  have e1 := Int.mul_ediv_add_emod (⌊u / η'⌋ - ⌈L / η'⌉) (integrability_cutoff η' : ℤ)
  have e2 := Int.emod_nonneg (⌊u / η'⌋ - ⌈L / η'⌉) h_loc_23649.ne'
  have spe_100 := Int.emod_lt_of_pos (⌊u / η'⌋ - ⌈L / η'⌉) h_loc_23649
  rw [h2] at e1
  have hm : (integrability_cutoff η' : ℤ) * (i : ℤ) = (i : ℤ) * (integrability_cutoff η' : ℤ) := mul_comm _ _
  have lo : ⌈L / η'⌉ + (i : ℤ) * (integrability_cutoff η' : ℤ) ≤ ⌊u / η'⌋ := by linarith
  have hi : ⌊u / η'⌋ + 1 ≤ ⌈L / η'⌉ + ((i : ℤ) + 1) * (integrability_cutoff η' : ℤ) := by linarith
  have lo' : ((⌈L / η'⌉ : ℝ) + (i : ℝ) * (integrability_cutoff η' : ℝ)) ≤ ⌊u / η'⌋ := by exact_mod_cast lo
  have hi' : (⌊u / η'⌋ : ℝ) + 1 ≤ (⌈L / η'⌉ : ℝ) + ((i : ℝ) + 1) * (integrability_cutoff η' : ℝ) := by
    exact_mod_cast hi
  obtain ⟨c1, c2⟩ := integral_antitone_bounds hη u
  rcases hu with hu | hu
  · have := mul_le_mul_of_nonneg_right lo' hη.le
    linarith
  · have := mul_le_mul_of_nonneg_right hi' hη.le
    linarith

theorem localized_pieces_disjoint {i i' : ℕ} (hi : i ≠ i') (τ : G) (u : ℝ) :
    localized_function_piece η' L n F i τ u = 0 ∨ localized_function_piece η' L n F i' τ u = 0 := by
  unfold localized_function_piece
  by_cases h : ⌈L / η'⌉ ≤ ⌊u / η'⌋ ∧ (⌊u / η'⌋ - ⌈L / η'⌉) / (integrability_cutoff η' : ℤ) = i
  · right
    rw [if_neg]
    rintro ⟨-, h'⟩
    exact hi (by exact_mod_cast h.2.symm.trans h')
  · left
    rw [if_neg h]

end colored_interpolation_condition

end ExtendedRiemannHypothesis_1
