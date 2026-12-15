module
public import P.ExistsBoundedProjectiveScaling_M83858
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import P.OperatorMulEqOfCommutators_M49919

@[expose] public section

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter

def integral_kernel_1 (t : ℝ) : ℝ := Int.fract t * (1 - Int.fract t) / 2

private lemma integer_operator_eq : integral_kernel_1 = ContinuousIntegration.ope_100 := rfl

private lemma initial_values : A 0 = 2 / 5 ∧ A 1 = 2 / 5 ∧ A 2 = 1 / 5 := by
  simp [A]

private lemma parameter_pos_le_two_fifths (u : Fin 3) : 0 < A u ∧ A u ≤ 2 / 5 := by
  obtain ⟨h0, h1, h2⟩ := initial_values
  fin_cases u <;> simp [h0, h1, h2] <;> norm_num

private lemma eval_eq_quadratic_remainder (x : ℝ) (v : Fin 3) : ev x v = 1 + (∑ u, ⌊A u / x⌋ - ⌊A v / x⌋) := by
  unfold ev
  rw [← Finset.add_sum_erase Finset.univ (fun u => ⌊A u / x⌋) (Finset.mem_univ v)]
  ring

private lemma map_derivation_bound (x : ℝ) :
    ev x 0 = 1 + ⌊(2 / 5 : ℝ) / x⌋ + ⌊(1 / 5 : ℝ) / x⌋ ∧
      ev x 1 = 1 + ⌊(2 / 5 : ℝ) / x⌋ + ⌊(1 / 5 : ℝ) / x⌋ ∧
      ev x 2 = 1 + ⌊(2 / 5 : ℝ) / x⌋ + ⌊(2 / 5 : ℝ) / x⌋ := by
  obtain ⟨h0, h1, h2⟩ := initial_values
  refine ⟨?_, ?_, ?_⟩ <;> rw [eval_eq_quadratic_remainder, Fin.sum_univ_three, h0, h1, h2] <;> simp <;> ring

theorem sum_ev_eq_floor_sum (x : ℝ) : ∑ v, ev x v = 2 * ∑ v, ⌊A v / x⌋ + 3 := by
  simp only [eval_eq_quadratic_remainder, Fin.sum_univ_three]
  ring

theorem odd_sum_eval (x : ℝ) : Odd (∑ v, ev x v) := by
  rw [sum_ev_eq_floor_sum]
  exact ⟨∑ v, ⌊A v / x⌋ + 1, by ring⟩

theorem sum_floor_add_one_lt_pair {x : ℝ} (hx : 0 < x) {v v' : Fin 3} (h : v ≠ v') :
    ∑ u, ⌊A u / x⌋ + 1 < ev x v + ev x v' := by
  have hnn : ∀ u, 0 ≤ ⌊A u / x⌋ := fun u =>
    Int.floor_nonneg.mpr (div_nonneg (parameter_pos_le_two_fifths u).1.le hx.le)
  have h_loc_7251 : ⌊A v / x⌋ + ⌊A v' / x⌋ ≤ ∑ u, ⌊A u / x⌋ := by
    rw [← Finset.sum_pair (f := fun u => ⌊A u / x⌋) h]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun u _ _ => hnn u)
  rw [eval_eq_quadratic_remainder, eval_eq_quadratic_remainder]
  linarith

theorem weight_nonneg_3 (x : ℝ) : 0 ≤ ideal_tuple_condition x := by
  unfold ideal_tuple_condition
  exact div_nonneg (le_max_left _ _) (by norm_num)

theorem tuple_weight_le_half {x : ℝ} (hx : 0 ≤ x) : ideal_tuple_condition x ≤ x / 2 := by
  unfold ideal_tuple_condition
  have hs : 0 ≤ ∑ v, |exists_bounded_projective_scaling v - (ev x v : ℝ) * x| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have : max 0 (x - ∑ v, |exists_bounded_projective_scaling v - (ev x v : ℝ) * x|) ≤ x := max_le hx (by linarith)
  linarith

private lemma floor_ratio_zero {x : ℝ} (hx : 2 / 5 < x) (u : Fin 3) : ⌊A u / x⌋ = 0 := by
  obtain ⟨h0, h1⟩ := parameter_pos_le_two_fifths u
  exact Int.floor_eq_zero_iff.mpr
    ⟨div_nonneg h0.le (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

theorem ev_eq_one {x : ℝ} (hx : 2 / 5 < x) (v : Fin 3) : ev x v = 1 := by
  rw [eval_eq_quadratic_remainder]
  simp [floor_ratio_zero hx]

private lemma tuple_weight_eq_max {x : ℝ} (hx : 2 / 5 < x) :
    ideal_tuple_condition x = max 0 (x - (2 * |3 / 5 - x| + |4 / 5 - x|)) / 2 := by
  obtain ⟨h0, h1, h2⟩ := initial_values
  unfold ideal_tuple_condition
  simp only [Fin.sum_univ_three, ev_eq_one hx, exists_bounded_projective_scaling, h0, h1, h2]
  norm_num
  ring_nf

theorem tuple_zero_of_one_le {x : ℝ} (hx : 1 ≤ x) : ideal_tuple_condition x = 0 := by
  rw [tuple_weight_eq_max (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
    max_eq_left (by linarith)]
  simp

theorem tuple_zero_on_middle_interval {x : ℝ} (h₁ : 2 / 5 < x) (h₂ : x ≤ 1 / 2) : ideal_tuple_condition x = 0 := by
  rw [tuple_weight_eq_max h₁, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
    max_eq_left (by linarith)]
  simp

theorem mem_interval_of_tuple_pos {x : ℝ} (hx : 2 / 5 < x) (h : 0 < ideal_tuple_condition x) : 1 / 2 < x ∧ x < 1 := by
  constructor
  · by_contra h'
    rw [tuple_zero_on_middle_interval hx (not_lt.mp h')] at h
    exact lt_irrefl _ h
  · by_contra h'
    rw [tuple_zero_of_one_le (not_lt.mp h')] at h
    exact lt_irrefl _ h

private lemma floor_eq_floor_double_div_two (y : ℝ) : ⌊y⌋ = ⌊2 * y⌋ / 2 := by
  have h1 := Int.floor_le (2 * y)
  have h2 := Int.lt_floor_add_one (2 * y)
  have bracket_quadratic_form_le : 2 * (⌊2 * y⌋ / 2) ≤ ⌊2 * y⌋ := by omega
  have definable_formula_exists_arrays : ⌊2 * y⌋ ≤ 2 * (⌊2 * y⌋ / 2) + 1 := by omega
  have r1 : ((2 * (⌊2 * y⌋ / 2) : ℤ) : ℝ) ≤ ⌊2 * y⌋ := by exact_mod_cast bracket_quadratic_form_le
  have r2 : ((⌊2 * y⌋ : ℤ) : ℝ) ≤ ((2 * (⌊2 * y⌋ / 2) + 1 : ℤ) : ℝ) := by exact_mod_cast definable_formula_exists_arrays
  push_cast at r1 r2
  rw [Int.floor_eq_iff]
  constructor <;> linarith

theorem finite_eval_image_and_card_le {ε : ℝ} (hε : 0 < ε) :
    ((fun x => ev x) '' Set.Ioc ε 1).Finite ∧
      ((((fun x => ev x) '' Set.Ioc ε 1).ncard : ℕ) : ℝ) ≤ 10 / ε := by
  set M : ℤ := ⌊(2 / 5 : ℝ) / ε⌋ with hM
  set g : ℤ → Fin 3 → ℤ := fun a => ![1 + a + a / 2, 1 + a + a / 2, 1 + a + a] with hg
  have hsub : (fun x => ev x) '' Set.Ioc ε 1 ⊆ (((Finset.Icc 0 M).image g : Finset _) : Set _) := by
    rintro _ ⟨x, hx, rfl⟩
    have hx0 : 0 < x := hε.trans hx.1
    rw [Finset.coe_image]
    refine ⟨⌊(2 / 5 : ℝ) / x⌋, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨?_, ?_⟩), ?_⟩
    · exact Int.floor_nonneg.mpr (by positivity)
    · exact Int.floor_mono (div_le_div_of_nonneg_left (by norm_num) hε hx.1.le)
    · obtain ⟨e0, e1, e2⟩ := map_derivation_bound x
      have hb : ⌊(1 / 5 : ℝ) / x⌋ = ⌊(2 / 5 : ℝ) / x⌋ / 2 := by
        rw [floor_eq_floor_double_div_two ((1 / 5 : ℝ) / x), show 2 * ((1 / 5 : ℝ) / x) = (2 / 5) / x by ring]
      rw [hb] at e0 e1
      funext v
      fin_cases v <;> simp [hg, e0, e1, e2]
  have hfin := ((Finset.Icc 0 M).image g).finite_toSet
  refine ⟨hfin.subset hsub, ?_⟩
  rcases lt_or_ge ε 1 with h1 | h1
  · have hc := ((Set.ncard_le_ncard hsub hfin).trans (le_of_eq (Set.ncard_coe_finset _))).trans
      Finset.card_image_le
    rw [Int.card_Icc, sub_zero] at hc
    have first_period_eq : 0 ≤ M := Int.floor_nonneg.mpr (by positivity)
    have h_le_5587 : (M : ℝ) ≤ (2 / 5) / ε := Int.floor_le _
    have hcast : (((M + 1).toNat : ℕ) : ℝ) = M + 1 := by
      have := Int.toNat_of_nonneg (show 0 ≤ M + 1 by omega)
      exact_mod_cast this
    have hc' : ((((fun x => ev x) '' Set.Ioc ε 1).ncard : ℕ) : ℝ) ≤ (((M + 1).toNat : ℕ) : ℝ) := by
      exact_mod_cast hc
    rw [hcast] at hc'
    have hlo_156 : (2 / 5) / ε + 1 ≤ 10 / ε := by
      rw [div_add_one hε.ne', div_le_div_iff_of_pos_right hε]
      linarith
    linarith
  · rw [Set.Ioc_eq_empty (not_lt.mpr h1), Set.image_empty, Set.ncard_empty]
    simp only [Nat.cast_zero]
    positivity

theorem tuple_floor_expansion {x : ℝ} (hx : 0 < x) :
    ideal_tuple_condition x = x * (2 * integral_kernel_1 (2 * (1 / (5 * x))) + integral_kernel_1 (1 / (5 * x)) + integral_kernel_1 (5 * (1 / (5 * x))) -
      2 * integral_kernel_1 (3 * (1 / (5 * x))) - integral_kernel_1 (4 * (1 / (5 * x)))) := by
  set y := 1 / (5 * x) with hy
  have ha : (2 / 5 : ℝ) / x = 2 * y := by rw [hy]; field_simp
  have hb : (1 / 5 : ℝ) / x = y := by rw [hy]; field_simp
  have key : ∀ c m : ℝ, |c - m * x| = x * |c * (5 * y) - m| := by
    intro c m
    rw [show c - m * x = x * (c * (5 * y) - m) by rw [hy]; field_simp, abs_mul,
      abs_of_pos hx]
  have fac : ∀ p q r : ℝ,
      max 0 (x - (x * p + x * q + x * r)) / 2 = x * (max 0 (1 - p - q - r) / 2) := by
    intro p q r
    have h := mul_max_of_nonneg (0 : ℝ) (1 - p - q - r) hx.le
    rw [mul_zero] at h
    rw [show x - (x * p + x * q + x * r) = x * (1 - p - q - r) by ring, ← h]
    ring
  obtain ⟨e0, e1, e2⟩ := map_derivation_bound x
  obtain ⟨h0, h1, h2⟩ := initial_values
  rw [integer_operator_eq, ← ContinuousIntegration.scaled_function_identity y]
  unfold ideal_tuple_condition
  simp only [Fin.sum_univ_three, e0, e1, e2, exists_bounded_projective_scaling, h0, h1, h2, ha, hb, key, fac]
  congr 3
  push_cast
  ring_nf

private def real_weight_3 (x : ℝ) : ℝ :=
  2 * integral_kernel_1 (2 * (1 / (5 * x))) + integral_kernel_1 (1 / (5 * x)) + integral_kernel_1 (5 * (1 / (5 * x))) -
    2 * integral_kernel_1 (3 * (1 / (5 * x))) - integral_kernel_1 (4 * (1 / (5 * x)))

private lemma auxiliary_floor_zero : integral_kernel_1 0 = 0 := by
  simp [integral_kernel_1]

private lemma tuple_weight_div_eq {x : ℝ} (hx : 0 ≤ x) : ideal_tuple_condition x / x = real_weight_3 x := by
  rcases hx.eq_or_lt with h | h
  · subst h
    simp [real_weight_3, auxiliary_floor_zero]
  · rw [tuple_floor_expansion h, real_weight_3]
    field_simp

private lemma floor_operator_difference_formula : real_weight_3 = fun x => 2 * ContinuousIntegration.ope_100 (2 / 5 / x) + ContinuousIntegration.ope_100 (1 / 5 / x) +
    ContinuousIntegration.ope_100 (1 / x) - 2 * ContinuousIntegration.ope_100 (3 / 5 / x) - ContinuousIntegration.ope_100 (4 / 5 / x) := by
  funext x
  unfold real_weight_3
  rw [integer_operator_eq, show 2 * (1 / (5 * x)) = 2 / 5 / x by ring, show 5 * (1 / (5 * x)) = 1 / x by ring,
    show 3 * (1 / (5 * x)) = 3 / 5 / x by ring, show 4 * (1 / (5 * x)) = 4 / 5 / x by ring,
    show 1 / (5 * x) = 1 / 5 / x by ring]

private lemma interval_integrable_weight (a b : ℝ) : IntervalIntegrable real_weight_3 volume a b := by
  rw [floor_operator_difference_formula]
  exact (((((ContinuousIntegration.interval_integrable_reciprocal_transform _ a b).const_mul 2).add (ContinuousIntegration.interval_integrable_reciprocal_transform _ a b)).add (ContinuousIntegration.interval_integrable_reciprocal_transform _ a b)).sub
    ((ContinuousIntegration.interval_integrable_reciprocal_transform _ a b).const_mul 2)).sub (ContinuousIntegration.interval_integrable_reciprocal_transform _ a b)

private lemma integral_weight_eq_constant : ∫ x in (0 : ℝ)..1, real_weight_3 x = recursive_weight_bound := by
  rw [floor_operator_difference_formula]
  simp only
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_sub, intervalIntegral.integral_add,
    intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  · rw [ContinuousIntegration.integral_operator_reciprocal_formula (by norm_num : (0 : ℝ) < 2 / 5) (by norm_num),
      ContinuousIntegration.integral_operator_reciprocal_formula (by norm_num : (0 : ℝ) < 1 / 5) (by norm_num),
      ContinuousIntegration.integral_operator_reciprocal_formula (by norm_num : (0 : ℝ) < 1) le_rfl,
      ContinuousIntegration.integral_operator_reciprocal_formula (by norm_num : (0 : ℝ) < 3 / 5) (by norm_num),
      ContinuousIntegration.integral_operator_reciprocal_formula (by norm_num : (0 : ℝ) < 4 / 5) (by norm_num)]
    obtain ⟨h0, h1, h2⟩ := initial_values
    simp only [recursive_weight_bound, exists_bounded_projective_scaling, Fin.sum_univ_three, h0, h1, h2, Real.log_one]
    norm_num
    ring
  all_goals first
    | exact ContinuousIntegration.interval_integrable_reciprocal_transform _ _ _
    | exact (ContinuousIntegration.interval_integrable_reciprocal_transform _ _ _).const_mul 2
    | exact (((ContinuousIntegration.interval_integrable_reciprocal_transform _ _ _).const_mul 2).add (ContinuousIntegration.interval_integrable_reciprocal_transform _ _ _)).add (ContinuousIntegration.interval_integrable_reciprocal_transform _ _ _)
    | exact ((((ContinuousIntegration.interval_integrable_reciprocal_transform _ _ _).const_mul 2).add (ContinuousIntegration.interval_integrable_reciprocal_transform _ _ _)).add (ContinuousIntegration.interval_integrable_reciprocal_transform _ _ _)).sub
        ((ContinuousIntegration.interval_integrable_reciprocal_transform _ _ _).const_mul 2)
    | exact ((ContinuousIntegration.interval_integrable_reciprocal_transform _ _ _).const_mul 2).add (ContinuousIntegration.interval_integrable_reciprocal_transform _ _ _)

theorem constant_sub_le_integral_tuple {ε : ℝ} (hε : 0 < ε) : recursive_weight_bound - ε ≤ ∫ x in Set.Ioc ε 1, ideal_tuple_condition x / x := by
  have hei_103 : (0 : ℝ) ≤ 1 := zero_le_one
  have hfe : Set.EqOn (fun x => ideal_tuple_condition x / x) real_weight_3 (Set.uIcc 0 1) := fun x hx => by
    rw [Set.uIcc_of_le hei_103] at hx
    exact tuple_weight_div_eq hx.1
  have hI : ∫ x in (0 : ℝ)..1, ideal_tuple_condition x / x = recursive_weight_bound := by
    rw [intervalIntegral.integral_congr hfe, integral_weight_eq_constant]
  have hint : IntervalIntegrable (fun x => ideal_tuple_condition x / x) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hei_103]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hei_103).mp (interval_integrable_weight 0 1)).congr_fun
      (fun x hx => (tuple_weight_div_eq hx.1.le).symm) measurableSet_Ioc
  have noe_100 : ∀ x : ℝ, 0 ≤ x → ideal_tuple_condition x / x ≤ 1 / 2 := fun x hx => by
    rcases hx.eq_or_lt with h | h
    · subst h
      simp
    · rw [div_le_iff₀ h]
      linarith [tuple_weight_le_half h.le]
  have hnn : ∀ x : ℝ, 0 ≤ x → 0 ≤ ideal_tuple_condition x / x := fun x hx => div_nonneg (weight_nonneg_3 x) hx
  rcases lt_or_ge ε 1 with h1 | h1
  · rw [← intervalIntegral.integral_of_le h1.le]
    have h_loc_14761 : ε ∈ Set.uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le hei_103]
      exact ⟨hε.le, h1.le⟩
    have mul_vec_mem_kernel := hint.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc h_loc_14761)
    have hi1 := hint.mono_set (Set.uIcc_subset_uIcc h_loc_14761 Set.right_mem_uIcc)
    have log_height_add_le_of_finrank_le := intervalIntegral.integral_add_adjacent_intervals mul_vec_mem_kernel hi1
    have htail : ∫ x in (0 : ℝ)..ε, ideal_tuple_condition x / x ≤ ε / 2 := by
      have := intervalIntegral.integral_mono_on hε.le mul_vec_mem_kernel intervalIntegrable_const
        (fun x hx => noe_100 x hx.1)
      simp only [intervalIntegral.integral_const, smul_eq_mul] at this
      linarith
    linarith
  · have hz : 0 ≤ ∫ x in Set.Ioc ε 1, ideal_tuple_condition x / x :=
      setIntegral_nonneg measurableSet_Ioc (fun x hx => hnn x (by linarith [hx.1]))
    have hg : recursive_weight_bound ≤ 1 / 2 := by
      have := intervalIntegral.integral_mono_on hei_103 hint intervalIntegrable_const
        (fun x hx => noe_100 x hx.1)
      simp only [intervalIntegral.integral_const, smul_eq_mul] at this
      linarith
    linarith

end ExtendedRiemannHypothesis_1.Filter
