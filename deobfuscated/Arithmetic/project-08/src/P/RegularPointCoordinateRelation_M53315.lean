module
public import P.FgAdjoinAndIsTranscendenceBasis_M20457
public import P.WeierstrassGlobalCoordinateBound_M14047

@[expose] public section

noncomputable section
namespace Corollaries_1.Integral
open NumberField Height Module AbcStatement_1 w_arith.V.EffectiveForm_1 Corollaries_1.DifferentialMatrixModel

theorem regular_point_coordinate_relation (hloc : place_bound_property) {F : Type} [Field F] [NumberField F]
    {a b c x y : F} {E : ℝ} (hc : c ≠ 0) (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (h_loc_11649 : y ^ 2 = x ^ 3 + a * x + b)
    (hx : x ≠ 0) (hy : y ≠ 0) (hdy : 3 * x ^ 2 + a ≠ 0) (hx1 : x + 1 ≠ 0) (hy1 : y + 1 ≠ 0)
    (hint : ∀ w : FinitePlace F, w 6 = 1 → w c = 1 → w a ≤ 1 → w b ≤ 1 → w (4 * a ^ 3 + 27 * b ^ 2) = 1 →
      w x ≤ 1)
    (h_loc_18716 : projective_integrality_at (five_coefficients a b c) (five_coordinates_2 a x y) (five_coordinate_row a x y) E) :
    weighted_coordinate_sum a b x - 1 ≤ E / finrank ℚ F := by
  classical
  have abv_100 : (6 : F) ≠ 0 := by norm_num
  set S : Finset F := (Finset.univ.image (five_coefficients a b c)).filter (· ≠ 0) with h_loc_17124
  have hS : ∀ s ∈ S, s ≠ 0 := fun s hs => (Finset.mem_filter.1 hs).2
  have h_mem_2308 : ∀ j, five_coefficients a b c j ≠ 0 → five_coefficients a b c j ∈ S := fun j hj =>
    Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j), hj⟩
  have hunit : ∀ w : FinitePlace F, (∀ s ∈ S, w s = 1) → ∀ j, w (five_coefficients a b c j) ≤ 1 := by
    intro w hw j
    by_cases hj : five_coefficients a b c j = 0
    · rw [hj, map_zero]; exact zero_le_one
    · exact (hw _ (h_mem_2308 j hj)).le
  have hlo_168 : ∀ w : FinitePlace F, (∀ s ∈ S, w s = 1) →
      w 6 = 1 ∧ w a ≤ 1 ∧ w b ≤ 1 ∧ w x ≤ 1 ∧ w (4 * a ^ 3 + 27 * b ^ 2) = 1 := by
    intro w hw
    have eval_zero_combination_eq_sq : w 6 = 1 := by simpa [five_coefficients] using hw _ (h_mem_2308 3 (by simp [five_coefficients]))
    have aeval_tower_eq_eval_map : w c = 1 := by simpa [five_coefficients] using hw _ (h_mem_2308 2 (by simpa [five_coefficients] using hc))
    have h_loc_13579 : w (4 * a ^ 3 + 27 * b ^ 2) = 1 := by
      simpa [five_coefficients] using hw _ (h_mem_2308 4 (by simpa [five_coefficients] using hΔ))
    have complex_linear_part_basis : w a ≤ 1 := by simpa [five_coefficients] using hunit w hw 0
    have antilinear_part_eq : w b ≤ 1 := by simpa [five_coefficients] using hunit w hw 1
    exact ⟨eval_zero_combination_eq_sq, complex_linear_part_basis, antilinear_part_eq, hint w eval_zero_combination_eq_sq aeval_tower_eq_eval_map complex_linear_part_basis antilinear_part_eq h_loc_13579, h_loc_13579⟩
  obtain ⟨p, q, hq, hle⟩ := weierstrass_global_coordinate_bound hloc S hS h_loc_11649 hx hy hdy hlo_168
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have eva_108 : ∀ i, five_coordinates_1 a x y i ≠ 0 := by
    intro i; fin_cases i <;> simp [five_coordinates_1, hx, hy, hdy, hx1, hy1, h2, abv_100]
  have blo_104 := h_loc_18716 (fun v _ => five_coordinate_index (p v)) (fun w _ => five_coordinate_index (q w))
    (fun v => by rw [minor_eq_five_coordinates]; exact eva_108 _)
    (fun w => by rw [minor_eq_five_coordinates]; exact eva_108 _)
  have hfin : ∀ w : FinitePlace F, ¬ ((∀ j, five_coefficients a b c j ≠ 0 → w (five_coefficients a b c j) = 1) ∧
      ∃ _ : Unit, w (five_coordinates_2 a x y (five_coordinate_index (q w))) ≠ 1) := by
    rintro w ⟨szp_100, -, hs⟩
    apply hs
    rw [five_coordinates_reindex]
    refine hq w fun t ht => ?_
    obtain ⟨mem_base_of_mem_dvr_localizations, exc_101⟩ := Finset.mem_filter.1 ht
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 mem_base_of_mem_dvr_localizations
    exact szp_100 j exc_101
  simp only [hfin, minor_eq_five_coordinates, ite_false, sub_zero] at blo_104
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  calc weighted_coordinate_sum a b x - 1 ≤ _ := hle
    _ ≤ E / finrank ℚ F := by rw [Curves_1.adelic_height_sum]; gcongr

end Corollaries_1.Integral
