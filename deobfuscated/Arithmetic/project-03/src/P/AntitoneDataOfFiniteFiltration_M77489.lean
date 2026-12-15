module

public import P.Eval2PderivSumSmulMap_M46651

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteSetFamilies
open Flat (half_support_integral)
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ}
  {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

private def antitone_data_of_finite_filtration (T : (∀ v, X v) → ℚ) (ξ : E → ℝ) (s : ℝ) : ℝ := ⨆ e, if s ≤ ξ e then coordinate_influence T (.inr e) else 0

theorem coordinate_influence_nonneg (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) : 0 ≤ coordinate_influence T v := Real.log_natCast_nonneg _

private theorem filtration_profile_nonneg (s : ℝ) : 0 ≤ antitone_data_of_finite_filtration T ξ s :=
  Real.iSup_nonneg fun e => by split_ifs; exacts [coordinate_influence_nonneg T _, le_rfl]

private theorem antitone_finite_filtration : Antitone (antitone_data_of_finite_filtration T ξ) := fun s s' h =>
  ciSup_mono (Finite.bddAbove_range _) fun e => by
    split_ifs with h1 h2
    exacts [le_rfl, absurd (h.trans h1) h2, coordinate_influence_nonneg T _, le_rfl]

private theorem coordinate_influence_le_profile {s : ℝ} {e : E} (h : s ≤ ξ e) : coordinate_influence T (.inr e) ≤ antitone_data_of_finite_filtration T ξ s :=
  le_trans (ite_eq_left h).ge (le_ciSup (f := fun e => if s ≤ ξ e then coordinate_influence T (.inr e) else 0)
    (Finite.bddAbove_range _) e)

private theorem weighted_influence_le_profile_integral {m : ℝ} {e : E} (h : m ≤ ξ e) :
    (∫ s in (0 : ℝ)..m, antitone_data_of_finite_filtration T ξ s) + (ξ e - m) * coordinate_influence T (.inr e) ≤ ∫ s in (0 : ℝ)..ξ e, antitone_data_of_finite_filtration T ξ s := by
  have h1 := intervalIntegral.integral_mono_on h (intervalIntegrable_const (μ := MeasureTheory.volume))
    (antitone_finite_filtration (T := T) (ξ := ξ)).intervalIntegrable fun s hs => coordinate_influence_le_profile hs.2
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := m) (c := ξ e) antitone_finite_filtration.intervalIntegrable
    antitone_finite_filtration.intervalIntegrable]
  linarith

private theorem half_profile_integral_le (hξ : ∀ e, ξ e ≤ Y) {m : ℝ} (h0 : 0 ≤ m) (hm : m ≤ Y) :
    (∫ s in (0 : ℝ)..m, antitone_data_of_finite_filtration T ξ s) / 2 ≤ tensor_weight T ξ := by
  have h1 : ∫ s in Set.Ioi (0 : ℝ), antitone_data_of_finite_filtration T ξ s = ∫ s in (0 : ℝ)..Y, antitone_data_of_finite_filtration T ξ s := by
    rw [intervalIntegral.integral_of_le (h0.trans hm)]
    refine MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self
      fun s hs => ?_
    have hs' : Y < s := lt_of_not_ge fun h => hs.2 ⟨hs.1, h⟩
    simp [antitone_data_of_finite_filtration, fun e => ((hξ e).trans_lt hs').not_ge]
  have h2 : 0 ≤ ∫ s in m..Y, antitone_data_of_finite_filtration T ξ s := intervalIntegral.integral_nonneg hm fun s _ => filtration_profile_nonneg s
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := m) antitone_finite_filtration.intervalIntegrable
    antitone_finite_filtration.intervalIntegrable] at h1
  have h3 : tensor_weight T ξ = (∫ s in Set.Ioi (0 : ℝ), antitone_data_of_finite_filtration T ξ s) / 2 := rfl
  linarith

theorem half_support_integral_right_triangle {L : ℝ} (hL : 0 ≤ L) (m : ℝ) :
    half_support_integral ![0, !₂[0, L], !₂[m, 0]] = (L + |m| + √(L ^ 2 + m ^ 2)) / 2 := by
  rw [half_support_eq_half_perimeter]
  simp [EuclideanSpace.dist_eq, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs, abs_of_nonneg hL, add_comm, add_left_comm,
    add_assoc]

private theorem configuration_mem_triangle {L m m' : ℝ} (h0 : 0 ≤ m) (h : m ≤ m') :
    (!₂[m, 0] : double_block_equiv) ∈ convexHull ℝ (Set.range ![0, !₂[0, L], (!₂[m', 0] : double_block_equiv)]) := by
  have e : (!₂[m, 0] : double_block_equiv) = (m / m') • !₂[m', 0] := by
    have : m / m' * m' = m := div_mul_cancel_of_imp fun h' => le_antisymm (h' ▸ h) h0
    ext i
    fin_cases i <;> simp [this]
  rw [e]
  exact (convex_convexHull ℝ _).smul_mem_of_zero_mem (subset_convexHull ℝ _ (Set.mem_range_self (0 : Fin 3)))
    (subset_convexHull ℝ _ (Set.mem_range_self (2 : Fin 3)))
    ⟨div_nonneg h0 (h0.trans h), div_le_one_of_le₀ h (h0.trans h)⟩

private def restricted_coordinate_setoid (T : (∀ v, X v) → ℚ) (D : Finset E) : Bool ⊕ E → Setoid (coefficient_order_condition T)
  | .inl false => change_box_modulus T (.inl false)
  | .inl true => ⊥
  | .inr e => if e ∈ D then change_box_modulus T (.inr e) else ⊤

private theorem empty_restriction_weight_bound (G : Flat) {L : ℝ} (hL : 0 ≤ L) :
    weighted_flat_value G (eval2_pderiv_sum_smul_map T) (axis_configuration ξ L) (restricted_coordinate_setoid T ∅) ≤ coordinate_influence T (.inl false) * L := by
  let κ : Bool ⊕ E → Setoid (coefficient_order_condition T) := fun v => if v = .inl true then ⊥ else ⊤
  have h0 := weighted_flat_nonpos_of_single_support G (eval2_pderiv_sum_smul_map T) (axis_configuration ξ L) (κ := κ) (.inl true) fun p hp => ite_eq_right hp
  have tell := chart_density_difference_bound G (eval2_pderiv_sum_smul_map T) (axis_configuration ξ L) (κ := κ) (σ := change_box_modulus T (.inl false))
    (singleton_nonempty (.inl true)) (by simp [κ]) {.inl false}
  have bound_index := weighted_flat_value_antitone_1 G (eval2_pderiv_sum_smul_map T) (axis_configuration ξ L) (κ := group_condition_finset_update κ {.inl false} (change_box_modulus T (.inl false)))
    (κ' := restricted_coordinate_setoid T ∅) (by rintro ((_ | _) | e) <;> simp [group_condition_finset_update, κ, restricted_coordinate_setoid])
  have h1 : compact_chart_density_gluing (axis_configuration ξ L) ({.inl false} ∪ {.inl true}) ≤ half_support_integral ![0, !₂[0, L], !₂[0, 0]] :=
    chart_density_le_half_support_integral fun p hp => subset_convexHull ℝ _ <| by
      rcases mem_union.1 hp with hp | hp <;> rw [mem_singleton.1 hp]
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  have h2 : 0 ≤ compact_chart_density_gluing (axis_configuration ξ L) {.inl true} := half_support_integral_eq_density _ _ ▸ half_support_integral_nonneg _
  rw [half_support_integral_right_triangle hL, abs_zero, zero_pow two_ne_zero, add_zero, add_zero, Real.sqrt_sq hL] at h1
  rw [← coordinate_influence_eq_functional] at tell
  nlinarith [coordinate_influence_nonneg T (.inl false)]

private theorem weighted_flat_bound_of_coordinate_refinement (h : BoundedPermutationWeights T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 0 ≤ L) (D : Finset E) (e : E)
    {u : Bool ⊕ E} {m : ℝ} (hu : axis_configuration ξ L u = !₂[m, 0]) (h0 : 0 ≤ m) (hm : m ≤ ξ e)
    (h_loc_976 : restricted_coordinate_setoid T D u ≤ change_box_modulus T (.inr e)) :
    weighted_flat_value G (eval2_pderiv_sum_smul_map T) (axis_configuration ξ L) (restricted_coordinate_setoid T (insert e D)) ≤ weighted_flat_value G (eval2_pderiv_sum_smul_map T) (axis_configuration ξ L) (restricted_coordinate_setoid T D) +
      ((ξ e - m) + (√(L ^ 2 + ξ e ^ 2) - √(L ^ 2 + m ^ 2))) / 2 * coordinate_influence T (.inr e) := by
  have tell := chart_density_difference_bound G (eval2_pderiv_sum_smul_map T) (axis_configuration ξ L) (κ := restricted_coordinate_setoid T D) (σ := change_box_modulus T (.inr e))
    (S := {.inl false, .inl true, u}) (insert_nonempty ..) (fun p hp => by
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      exacts [change_box_modulus_le h e, bot_le, h_loc_976]) {.inr e}
  have bound_index := weighted_flat_value_antitone_1 G (eval2_pderiv_sum_smul_map T) (axis_configuration ξ L) (κ := group_condition_finset_update (restricted_coordinate_setoid T D) {.inr e} (change_box_modulus T (.inr e)))
    (κ' := restricted_coordinate_setoid T (insert e D)) <| by
      rintro ((_ | _) | e')
      · simp [group_condition_finset_update, restricted_coordinate_setoid]
      · simp [group_condition_finset_update, restricted_coordinate_setoid]
      · by_cases he : e' = e <;> simp [group_condition_finset_update, restricted_coordinate_setoid, he]
  have h1 : compact_chart_density_gluing (axis_configuration ξ L) ({.inr e} ∪ {.inl false, .inl true, u}) ≤ half_support_integral ![0, !₂[0, L], !₂[ξ e, 0]] :=
    chart_density_le_half_support_integral fun p hp => by
      simp only [mem_union, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      exacts [subset_convexHull ℝ _ ⟨2, rfl⟩, subset_convexHull ℝ _ ⟨0, rfl⟩, subset_convexHull ℝ _ ⟨1, rfl⟩,
        hu ▸ configuration_mem_triangle h0 hm]
  have h2 : half_support_integral ![0, !₂[0, L], !₂[m, 0]] ≤ compact_chart_density_gluing (axis_configuration ξ L) {.inl false, .inl true, u} :=
    half_support_integral_le_chart_density fun i => by
      fin_cases i
      exacts [⟨.inl false, by simp, rfl⟩, ⟨.inl true, by simp, rfl⟩, ⟨u, by simp, hu⟩]
  rw [half_support_integral_right_triangle hL, abs_of_nonneg (h0.trans hm)] at h1
  rw [half_support_integral_right_triangle hL, abs_of_nonneg h0] at h2
  rw [← coordinate_influence_eq_functional] at tell
  nlinarith [coordinate_influence_nonneg T (.inr e)]

theorem influence_right_le_left (h : BoundedPermutationWeights T ξ Y Γ ρ) (e : E) : coordinate_influence T (.inr e) ≤ coordinate_influence T (.inl false) := by
  rw [coordinate_influence_eq_functional, coordinate_influence_eq_functional]
  exact coordinate_functional_antitone (change_box_modulus_le h e)

private theorem exists_threshold_coordinate_refinement (h : BoundedPermutationWeights T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 0 ≤ L) (D : Finset E) :
    ∃ (u : Bool ⊕ E) (m : ℝ), axis_configuration ξ L u = !₂[m, 0] ∧ 0 ≤ m ∧ m ≤ Y ∧
      (∀ e, (∀ e' ∈ D, ξ e' ≤ ξ e) → m ≤ ξ e ∧ restricted_coordinate_setoid T D u ≤ change_box_modulus T (.inr e)) ∧
      weighted_flat_value G (eval2_pderiv_sum_smul_map T) (axis_configuration ξ L) (restricted_coordinate_setoid T D) ≤
        coordinate_influence T (.inl false) * (L + √(L ^ 2 + m ^ 2)) / 2 + (∫ s in (0 : ℝ)..m, antitone_data_of_finite_filtration T ξ s) / 2 := by
  induction D using Finset.induction_on_max_value ξ with
  | empty =>
    refine ⟨.inl false, 0, by ext i; fin_cases i <;> rfl, le_rfl, h.scale_y_nonneg_1,
      fun e _ => ⟨(h.range e).1, change_box_modulus_le h e⟩, ?_⟩
    rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hL, intervalIntegral.integral_same]
    linarith [empty_restriction_weight_bound (T := T) (ξ := ξ) G hL]
  | insert e D _ hmax ih =>
    obtain ⟨u, m, hu, h0, -, hnext, ih⟩ := ih
    obtain ⟨hm, h_loc_976⟩ := hnext e hmax
    refine ⟨.inr e, ξ e, rfl, (h.range e).1, (h.range e).2, fun e' lie_bracket_eq_zero_of_ne => ?_, ?_⟩
    · have hee' := lie_bracket_eq_zero_of_ne e (mem_insert_self ..)
      exact ⟨hee', by simpa [restricted_coordinate_setoid] using change_box_modulus_mono h hee'⟩
    · have hs : √(L ^ 2 + m ^ 2) ≤ √(L ^ 2 + ξ e ^ 2) := by gcongr
      nlinarith [weighted_flat_bound_of_coordinate_refinement h G hL D e hu h0 hm h_loc_976, weighted_influence_le_profile_integral (T := T) hm,
        mul_le_mul_of_nonneg_left (influence_right_le_left h e) (sub_nonneg.2 hs)]

theorem coordinate_influence_quadratic_bound (h : BoundedPermutationWeights T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 0 < L) :
    G.val (is_term_eval_section T (axis_configuration ξ L)) ≤
      L * coordinate_influence T (.inl false) + tensor_weight T ξ + coordinate_influence T (.inl false) * Y ^ 2 / (4 * L) := by
  obtain ⟨u, m, -, h0, hY, -, hle⟩ := exists_threshold_coordinate_refinement h G hL.le univ
  have bound_index := weighted_flat_value_antitone_1 G (eval2_pderiv_sum_smul_map T) (axis_configuration ξ L) (κ := restricted_coordinate_setoid T univ) (κ' := change_box_modulus T)
    (by rintro ((_ | _) | e) <;> simp [restricted_coordinate_setoid])
  have hs : √(L ^ 2 + m ^ 2) ≤ L + Y ^ 2 / (2 * L) := (square_root_quartic_bounds hL).2.trans (by gcongr)
  have hmul := mul_le_mul_of_nonneg_left hs (coordinate_influence_nonneg T (.inl false))
  have e : coordinate_influence T (.inl false) * Y ^ 2 / (4 * L) = coordinate_influence T (.inl false) * (Y ^ 2 / (2 * L)) / 2 := by ring
  rw [flat_value_change_box, e]
  linarith [half_profile_integral_le (T := T) (fun e => (h.range e).2) h0 hY]

end Ari_102.FiniteConfigurations.FiniteSetFamilies
