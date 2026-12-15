module

public import P.Eval2PderivSumSmulMap_M46651

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteSetFamilies
open Flat (half_support_integral)
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
  {T : (∀ v, X v) → ℚ}
  {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

private def antitone_data_of_finite_filtration (T : (∀ v, X v) → ℚ) (ξ : E → ℝ) (s : ℝ) : ℝ :=
  ⨆ e, if s ≤ ξ e then coordinate_influence T (.inr e) else 0

theorem coordinate_influence_nonneg (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) : 0 ≤ coordinate_influence T v :=
  Real.log_natCast_nonneg _

private theorem filtration_profile_nonneg (s : ℝ) : 0 ≤ antitone_data_of_finite_filtration T ξ s :=
  Real.iSup_nonneg fun _ => ite_nonneg (coordinate_influence_nonneg _ _) le_rfl

private theorem antitone_finite_filtration : Antitone (antitone_data_of_finite_filtration T ξ) := fun s s' h =>
  ciSup_mono (Set.finite_range _).bddAbove fun e => by
    split_ifs with h1 h2
    exacts [le_rfl, absurd (h.trans h1) h2, coordinate_influence_nonneg _ _, le_rfl]

private theorem coordinate_influence_le_profile {s : ℝ} {e : E} (h : s ≤ ξ e) : coordinate_influence T (.inr e) ≤ antitone_data_of_finite_filtration T ξ s :=
  le_ciSup_of_le (Set.finite_range _).bddAbove e (if_pos h).ge

private theorem interval_integrable_antitone_data (a b : ℝ) : IntervalIntegrable (antitone_data_of_finite_filtration T ξ) MeasureTheory.volume a b :=
  antitone_finite_filtration.intervalIntegrable

private theorem weighted_influence_le_profile_integral {m : ℝ} {e : E} (h : m ≤ ξ e) :
    (∫ s in (0 : ℝ)..m, antitone_data_of_finite_filtration T ξ s) + (ξ e - m) * coordinate_influence T (.inr e) ≤
      ∫ s in (0 : ℝ)..ξ e, antitone_data_of_finite_filtration T ξ s := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (interval_integrable_antitone_data 0 m) (interval_integrable_antitone_data m (ξ e))]
  gcongr
  simpa using intervalIntegral.integral_mono_on h intervalIntegrable_const (interval_integrable_antitone_data m _)
    fun s hs => coordinate_influence_le_profile (T := T) hs.2

private theorem half_profile_integral_le (hξ : ∀ e, ξ e ≤ Y) {m : ℝ} (h0 : 0 ≤ m) (hm : m ≤ Y) :
    (∫ s in (0 : ℝ)..m, antitone_data_of_finite_filtration T ξ s) / 2 ≤ tensor_weight T ξ := by
  have hY : ∫ s in Set.Ioi (0 : ℝ), antitone_data_of_finite_filtration T ξ s = ∫ s in (0 : ℝ)..Y, antitone_data_of_finite_filtration T ξ s := by
    rw [intervalIntegral.integral_of_le (h0.trans hm)]
    refine MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      Set.Ioc_subset_Ioi_self fun s hs => ?_
    have hs' : Y < s := lt_of_not_ge fun h => hs.2 ⟨hs.1, h⟩
    exact (congrArg iSup (funext fun e => if_neg (not_le.2 ((hξ e).trans_lt hs')))).trans
      Real.iSup_const_zero
  show _ ≤ (∫ s in Set.Ioi (0 : ℝ), antitone_data_of_finite_filtration T ξ s) / 2
  rw [hY, ← intervalIntegral.integral_add_adjacent_intervals (interval_integrable_antitone_data 0 m) (interval_integrable_antitone_data m Y)]
  linarith [intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hm fun s _ =>
    filtration_profile_nonneg (T := T) (ξ := ξ) s]

theorem half_support_integral_right_triangle {L : ℝ} (hL : 0 ≤ L) (m : ℝ) :
    half_support_integral ![0, !₂[0, L], !₂[m, 0]] = (L + |m| + √(L ^ 2 + m ^ 2)) / 2 := by
  rw [half_support_eq_half_perimeter]
  simp [EuclideanSpace.dist_eq, EuclideanSpace.norm_eq, Real.sqrt_sq hL, Real.sqrt_sq_eq_abs,
    add_comm]
  ring

private theorem configuration_mem_triangle {L m m' : ℝ} (h0 : 0 ≤ m) (h : m ≤ m') :
    (!₂[m, 0] : double_block_equiv) ∈ convexHull ℝ (Set.range ![0, !₂[0, L], (!₂[m', 0] : double_block_equiv)]) := by
  convert (convex_convexHull ℝ _).smul_mem_of_zero_mem
    (subset_convexHull ℝ (Set.range ![0, !₂[0, L], (!₂[m', 0] : double_block_equiv)]) ⟨0, rfl⟩)
    (subset_convexHull ℝ _ ⟨2, rfl⟩) (t := m / m')
    ⟨div_nonneg h0 (h0.trans h), div_le_one_of_le₀ h (h0.trans h)⟩ using 1
  ext i; fin_cases i <;>
    simp [div_mul_cancel_of_imp fun h' : m' = 0 => le_antisymm (h.trans h'.le) h0]

private def restricted_coordinate_setoid (T : (∀ v, X v) → ℚ) (D : Finset E) : Bool ⊕ E → Setoid (coefficient_order_condition T)
  | .inl false => change_box_modulus T (.inl false)
  | .inl true => ⊥
  | .inr e => if e ∈ D then change_box_modulus T (.inr e) else ⊤

private theorem empty_restriction_weight_bound (G : Flat) {L : ℝ} (hL : 0 ≤ L) :
    weighted_flat_value G (eval2_pderiv_sum_smul_map T) (axis_configuration ξ L) (restricted_coordinate_setoid T ∅) ≤ coordinate_influence T (.inl false) * L := by
  set y := axis_configuration ξ L
  let κ : Bool ⊕ E → Setoid (coefficient_order_condition T) := fun p => if p = .inl true then ⊥ else ⊤
  have ht := chart_density_difference_bound G (eval2_pderiv_sum_smul_map T) y (S := {.inl true}) (κ := κ) (σ := change_box_modulus T (.inl false))
    (singleton_nonempty _) (fun u hu => by simp [mem_singleton.1 hu, κ]) {.inl false}
  have wed_100 : compact_chart_density_gluing y ({.inl false} ∪ {.inl true}) ≤ L := by
    refine (chart_density_le_half_support_integral (y' := ![0, !₂[0, L], !₂[0, 0]]) fun p hp => ?_).trans
      (by rw [half_support_integral_right_triangle hL]; simp [Real.sqrt_sq hL])
    simp only [mem_union, mem_singleton] at hp
    rcases hp with rfl | rfl
    exacts [subset_convexHull ℝ _ ⟨0, rfl⟩, subset_convexHull ℝ _ ⟨1, rfl⟩]
  rw [show compact_chart_density_gluing y {.inl true} = 0 by simp [compact_chart_density_gluing, singleton_content_eq_zero], sub_zero, ← coordinate_influence_eq_functional] at ht
  refine (weighted_flat_value_antitone_1 G _ y fun p => ?_).trans (ht.trans ?_)
  · rcases p with (_ | _) | e <;> simp [group_condition_finset_update, restricted_coordinate_setoid, κ]
  · linarith [weighted_flat_nonpos_of_single_support G (eval2_pderiv_sum_smul_map T) y (κ := κ) (.inl true) fun p hp => if_neg hp,
      mul_le_mul_of_nonneg_right wed_100 (coordinate_influence_nonneg T (.inl false))]

private theorem weighted_flat_bound_of_coordinate_refinement (h : BoundedPermutationWeights T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 0 ≤ L)
    (D : Finset E) (e : E)
    {u : Bool ⊕ E} {m : ℝ} (hu : axis_configuration ξ L u = !₂[m, 0]) (h0 : 0 ≤ m) (hm : m ≤ ξ e)
    (h_loc_976 : restricted_coordinate_setoid T D u ≤ change_box_modulus T (.inr e)) :
    weighted_flat_value G (eval2_pderiv_sum_smul_map T) (axis_configuration ξ L) (restricted_coordinate_setoid T (insert e D)) ≤
      weighted_flat_value G (eval2_pderiv_sum_smul_map T) (axis_configuration ξ L) (restricted_coordinate_setoid T D) +
      ((ξ e - m) + (√(L ^ 2 + ξ e ^ 2) - √(L ^ 2 + m ^ 2))) / 2 * coordinate_influence T (.inr e) := by
  set y := axis_configuration ξ L
  set S : Finset (Bool ⊕ E) := {.inl false, .inl true, u}
  have ht := chart_density_difference_bound G (eval2_pderiv_sum_smul_map T) y (S := S) (κ := restricted_coordinate_setoid T D) (σ := change_box_modulus T (.inr e))
    (insert_nonempty _ _) (fun v wed_100 => by
      simp only [S, mem_insert, mem_singleton] at wed_100
      rcases wed_100 with rfl | rfl | rfl
      exacts [change_box_modulus_le h e, bot_le, h_loc_976]) {.inr e}
  have h1 : half_support_integral ![0, !₂[0, L], !₂[m, 0]] ≤ compact_chart_density_gluing y S := half_support_integral_le_chart_density fun i => by
    fin_cases i
    exacts [⟨.inl false, by simp [S], rfl⟩, ⟨.inl true, by simp [S], rfl⟩, ⟨u, by simp [S], hu⟩]
  have h2 : compact_chart_density_gluing y ({.inr e} ∪ S) ≤ half_support_integral ![0, !₂[0, L], !₂[ξ e, 0]] := chart_density_le_half_support_integral fun p hp => by
    simp only [S, mem_union, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    exacts [subset_convexHull ℝ _ ⟨2, rfl⟩, subset_convexHull ℝ _ ⟨0, rfl⟩,
      subset_convexHull ℝ _ ⟨1, rfl⟩, hu ▸ configuration_mem_triangle h0 hm]
  rw [half_support_integral_right_triangle hL, abs_of_nonneg h0] at h1
  rw [half_support_integral_right_triangle hL, abs_of_nonneg (h0.trans hm)] at h2
  rw [← coordinate_influence_eq_functional] at ht
  refine (weighted_flat_value_antitone_1 G _ y fun p => ?_).trans (ht.trans ?_)
  · rcases p with (_ | _) | e' <;> simp [group_condition_finset_update, restricted_coordinate_setoid] <;> split_ifs <;> simp_all
  · nlinarith [coordinate_influence_nonneg T (.inr e)]

private theorem exists_threshold_coordinate_refinement (h : BoundedPermutationWeights T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 0 ≤ L)
    (D : Finset E) :
    ∃ (u : Bool ⊕ E) (m : ℝ), axis_configuration ξ L u = !₂[m, 0] ∧ 0 ≤ m ∧ m ≤ Y ∧
      (∀ e, (∀ e' ∈ D, ξ e' ≤ ξ e) → m ≤ ξ e ∧ restricted_coordinate_setoid T D u ≤ change_box_modulus T (.inr e)) ∧
      weighted_flat_value G (eval2_pderiv_sum_smul_map T) (axis_configuration ξ L) (restricted_coordinate_setoid T D) ≤
        coordinate_influence T (.inl false) * (L + √(L ^ 2 + m ^ 2)) / 2 +
          (∫ s in (0 : ℝ)..m, antitone_data_of_finite_filtration T ξ s) / 2 := by
  induction D using Finset.induction_on_max_value ξ with
  | empty =>
    refine ⟨.inl false, 0, ?_, le_rfl, h.scale_y_nonneg_1, fun e _ => ⟨(h.range e).1, change_box_modulus_le h e⟩, ?_⟩
    · ext i; fin_cases i <;> simp [axis_configuration]
    · have := empty_restriction_weight_bound (T := T) (ξ := ξ) G hL
      rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, Real.sqrt_sq hL,
        intervalIntegral.integral_same]
      linarith
  | insert a s _ hmax ih =>
    obtain ⟨u, m, hu, h0, -, szp_100, hs⟩ := ih
    obtain ⟨parabolic_automorphism_of_scale, hk⟩ := szp_100 a hmax
    refine ⟨.inr a, ξ a, rfl, (h.range a).1, (h.range a).2,
      fun e he => ⟨he a (mem_insert_self a s), ?_⟩, ?_⟩
    · simpa [restricted_coordinate_setoid] using change_box_modulus_mono h (he a (mem_insert_self a s))
    · have h_mem_1598 := weighted_flat_bound_of_coordinate_refinement h G hL s a hu h0 parabolic_automorphism_of_scale hk
      have hint := weighted_influence_le_profile_integral (T := T) parabolic_automorphism_of_scale
      have hla : coordinate_influence T (.inr a) ≤ coordinate_influence T (.inl false) := by
        rw [coordinate_influence_eq_functional, coordinate_influence_eq_functional]; exact coordinate_functional_antitone (change_box_modulus_le h a)
      have hsq : √(L ^ 2 + m ^ 2) ≤ √(L ^ 2 + ξ a ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      linarith [mul_le_mul_of_nonneg_left hla (sub_nonneg.2 hsq)]

theorem coordinate_influence_quadratic_bound (h : BoundedPermutationWeights T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 0 < L) :
    G.val (is_term_eval_section T (axis_configuration ξ L)) ≤
      L * coordinate_influence T (.inl false) + tensor_weight T ξ + coordinate_influence T (.inl false) * Y ^ 2 / (4 * L) := by
  obtain ⟨u, m, -, h0, hm, -, hs⟩ := exists_threshold_coordinate_refinement h G hL.le univ
  have hq : √(L ^ 2 + m ^ 2) ≤ L + Y ^ 2 / (2 * L) :=
    (square_root_quartic_bounds hL).2.trans (by gcongr <;> assumption)
  have e : coordinate_influence T (.inl false) * Y ^ 2 / (4 * L) =
      coordinate_influence T (.inl false) * (Y ^ 2 / (2 * L)) / 2 := by field_simp; ring
  rw [flat_value_change_box, e]
  refine (weighted_flat_value_antitone_1 G _ _ fun p => ?_).trans (hs.trans ?_)
  · rcases p with (_ | _) | e <;> simp [restricted_coordinate_setoid]
  · nlinarith [mul_le_mul_of_nonneg_left hq (coordinate_influence_nonneg T (.inl false)),
      half_profile_integral_le (T := T) (fun e => (h.range e).2) h0 hm]

end Ari_102.FiniteConfigurations.FiniteSetFamilies
