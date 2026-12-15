module

public import P.CombineResidueCoordinatesSpec_M58629
public import P.ResidueCellEstimate_M85243
public import P.RationalUltrascale_M24752
public import P.LocalExponentSumSubCorrection_M52190
public import P.BoxPlaceTest_M92537
public import P.CoordinateEqBaseOffTorus_M88772
public import P.CardCarryPairsLe_M60505
public import P.FrameMatrixApplyBound_M35387
public import P.EntropyJointLeSum_M13805
public import P.BooleanEntropyLe_M25879
public import P.LogarithmicCutoffErrorBound_M66013

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.ResidueMeasures_1.ModularProbability

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm ExtendedRiemannHypothesis_1.BlockNormalForm.ResidueMeasures_1.FiniteResidueMeasure_1

theorem endpoint_box_translation_bound (w : com_125.FlatUltrafilterModel) {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ]
    [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ) {N Q : σ → ℕ} [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (u : ℤ)
    {PrimeToLevelData T : ℝ} (blo_104 : 2 ≤ PrimeToLevelData) (hT : 100 ≤ T) (weight_difference_bound : multiplicity_scale_condition e N (|u| * PrimeToLevelData) 1)
    (hQ : ∀ α, (N α : ℝ) * T ^ 8 ≤ Q α) (B' : characteristic_locus → Box Q) (Z : characteristic_locus → Box N) (h : siegel_uniformization_1 (exi_114 B' Z)) :
    ∃ B : characteristic_locus → Box Q, siegel_uniformization_1 (exi_114 B fun o => e.finite_polynomial_system_estimate u (Z o)) ∧
      (∀ o, e.finite_polynomial_system_estimate u (combine_residue_families_1 (B' o) (Z o)) = combine_residue_families_1 (B o) (e.finite_polynomial_system_estimate u (Z o))) ∧
      dist (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B') (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) ≤
        √(Fintype.card σ) * (4 * √(10 * Real.log PrimeToLevelData / PrimeToLevelData) + 4 / T) := by
  classical
  have hu : ∀ π, |u| * (N (e.lo π) : ℤ) ≤ N (e.up π) := by
    intro π
    have h1 := weight_difference_bound π
    have lie_103 : (0 : ℝ) ≤ N (e.lo π) := Nat.cast_nonneg _
    have ha : (0 : ℝ) ≤ |(u : ℝ)| := abs_nonneg _
    have hk : |(u : ℝ)| * N (e.lo π) * 1 ≤ |(u : ℝ)| * N (e.lo π) * PrimeToLevelData :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg ha lie_103)
    have h2 : |(u : ℝ)| * (N (e.lo π) : ℝ) ≤ N (e.up π) := by
      push_cast at h1
      nlinarith
    have h3 : ((|u| * (N (e.lo π) : ℤ) : ℤ) : ℝ) ≤ ((N (e.up π) : ℤ) : ℝ) := by
      push_cast; exact h2
    exact_mod_cast h3
  have h_loc_1709 : ∀ α, N α ≤ Q α := by
    intro α
    have h1 := hQ α
    have h_loc_20097 : (1 : ℝ) ≤ T ^ 8 := one_le_pow₀ (by linarith)
    have lie_103 : (0 : ℝ) ≤ N α := Nat.cast_nonneg _
    have : (N α : ℝ) ≤ Q α := by nlinarith
    exact_mod_cast this
  have hloc : ∀ {Γ : Type} (f : Box Q × Box N → Γ), Loc (fun o => f (B' o, Z o)) := by
    intro Γ f
    obtain ⟨I, hI⟩ := h.1
    exact ⟨I, fun x y hxy => congrArg f (hI hxy)⟩
  have h_loc_6260 : ∀ π, ¬ e.torus_realization_condition (e.lo π) := by
    rintro π ⟨π', h'⟩
    simp [endpoint_order_condition.up, endpoint_order_condition.lo] at h'
  have hinv : ∀ (b b' : Box Q) (z z' : Box N), box_translate e u b z = box_translate e u b' z' →
      (∀ π, box_place_test e u z π = box_place_test e u z' π) → (∀ π, box_pair_test e b z π = box_pair_test e b' z' π) → b = b' := by
    intro b b' z z' hm hw hc
    have hlo : ∀ π, b (e.lo π) = b' (e.lo π) := by
      intro π
      have := congrFun hm (e.lo π)
      rwa [coordinate_eq_base_off_torus e u b z _ (h_loc_6260 π), coordinate_eq_base_off_torus e u b' z' _ (h_loc_6260 π)] at this
    funext α
    by_cases hα : e.torus_realization_condition α
    · obtain ⟨π, rfl⟩ := hα
      have := congrFun hm (e.up π)
      rw [upper_coordinate_update_formula e u b z π (hu π) (h_loc_1709 _), upper_coordinate_update_formula e u b' z' π (hu π) (h_loc_1709 _), hw π, hc π, hlo π] at this
      linear_combination this
    · have := congrFun hm α
      rwa [coordinate_eq_base_off_torus e u b z _ hα, coordinate_eq_base_off_torus e u b' z' _ hα] at this
  have h_mem_847 : ∀ (b : Box Q) (z z' : Box N), (∀ π, box_place_test e u z π = box_place_test e u z' π) →
      (∀ π, box_pair_test e b z π = box_pair_test e b z' π) → box_translate e u b z = box_translate e u b z' := by
    intro b z z' hw hc
    funext α
    by_cases hα : e.torus_realization_condition α
    · obtain ⟨π, rfl⟩ := hα
      rw [upper_coordinate_update_formula e u b z π (hu π) (h_loc_1709 _), upper_coordinate_update_formula e u b z' π (hu π) (h_loc_1709 _), hw π, hc π]
    · rw [coordinate_eq_base_off_torus e u b z _ hα, coordinate_eq_base_off_torus e u b z' _ hα]
  let f : Box N → Box Q ≃ Box Q := fun z =>
    ((Equiv.addRight (fun α => (((z α).val : ℕ) : ZMod (Q α)))).trans (e.finite_polynomial_system_estimate u)).trans
      (Equiv.subRight (fun α => (((e.finite_polynomial_system_estimate u z α).val : ℕ) : ZMod (Q α))))
  have hf : ∀ b z, f z b = box_translate e u b z := fun b z => rfl
  let Φ : Box Q × Box N ≃ Box Q × Box N :=
    (Equiv.prodComm _ _).trans ((Equiv.prodShear (e.finite_polynomial_system_estimate u) f).trans (Equiv.prodComm _ _))
  refine ⟨fun o => box_translate e u (B' o) (Z o), ?_, ?_, ?_⟩
  · have := h.comp (uniform_fibers_of_equiv Φ)
    convert this using 1
    funext o
    simp [Φ, hf]
  · intro o
    funext α
    simp only [combine_residue_families_1, box_translate, sub_add_cancel]
  have h_loc_5529 : Loc B' := hloc Prod.fst
  have h_mem_752 : Loc (fun o => box_translate e u (B' o) (Z o)) := hloc fun p => box_translate e u p.1 p.2
  have h_loc_19681 : Loc (fun o (π : Pl) => (box_place_test e u (Z o) π, box_pair_test e (B' o) (Z o) π)) :=
    hloc fun p π => (box_place_test e u p.2 π, box_pair_test e p.1 p.2 π)
  have h1 : H (exi_114 B' fun o => box_translate e u (B' o) (Z o)) - H (fun o => box_translate e u (B' o) (Z o)) ≤
      H (fun o (π : Pl) => (box_place_test e u (Z o) π, box_pair_test e (B' o) (Z o) π)) := by
    have hm := entropy_le_of_observable (hloc fun p => (box_translate e u p.1 p.2, fun π => (box_place_test e u p.2 π, box_pair_test e p.1 p.2 π)))
      (Z' := exi_114 B' fun o => box_translate e u (B' o) (Z o)) (by
        intro x y hxy
        simp only [exi_114, Prod.mk.injEq] at hxy ⊢
        obtain ⟨hb, hl⟩ := hxy
        refine ⟨hinv _ _ _ _ hb (fun π => congrArg Prod.fst (congrFun hl π))
          (fun π => congrArg Prod.snd (congrFun hl π)), hb⟩)
    have hp := joint_entropy_le_add h_mem_752 h_loc_19681
    simp only [exi_114] at hm hp ⊢
    linarith
  have h2 : H (exi_114 B' fun o => box_translate e u (B' o) (Z o)) - H B' ≤
      H (fun o (π : Pl) => (box_place_test e u (Z o) π, box_pair_test e (B' o) (Z o) π)) := by
    have hm := entropy_le_of_observable (hloc fun p => (p.1, fun π => (box_place_test e u p.2 π, box_pair_test e p.1 p.2 π)))
      (Z' := exi_114 B' fun o => box_translate e u (B' o) (Z o)) (by
        intro x y hxy
        simp only [exi_114, Prod.mk.injEq] at hxy ⊢
        obtain ⟨hb, hl⟩ := hxy
        refine ⟨hb, ?_⟩
        have hw : ∀ π, box_place_test e u (Z x) π = box_place_test e u (Z y) π := fun π => congrArg Prod.fst (congrFun hl π)
        have hc : ∀ π, box_pair_test e (B' y) (Z x) π = box_pair_test e (B' y) (Z y) π := fun π => by
          have := congrArg Prod.snd (congrFun hl π)
          simp only at this
          rw [hb] at this
          exact this
        rw [hb]
        exact h_mem_847 _ _ _ hw hc)
    have hp := joint_entropy_le_add h_loc_5529 h_loc_19681
    simp only [exi_114] at hm hp ⊢
    linarith
  have h_loc_16021 : (0 : ℝ) < PrimeToLevelData := by linarith
  have adj_101 : (0 : ℝ) < T := by linarith
  have h_le_8376 : 1 / PrimeToLevelData ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) blo_104
  have hpT : (T ^ 8)⁻¹ ≤ 1 / 2 := by
    have h_loc_9582 : (2 : ℝ) ≤ T ^ 8 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ T) (by norm_num))
    rw [one_div]
    exact inv_anti₀ (by norm_num) h_loc_9582
  have h_loc_20923 : ∀ π : Pl, H (fun o => (box_place_test e u (Z o) π, box_pair_test e (B' o) (Z o) π)) ≤
      (1 / PrimeToLevelData) * Real.log (1 / (1 / PrimeToLevelData)) + 2 * (1 / PrimeToLevelData) +
        ((T ^ 8)⁻¹ * Real.log (1 / (T ^ 8)⁻¹) + 2 * (T ^ 8)⁻¹) := by
    intro π
    have hw := boolean_entropy_le (hloc fun p => box_place_test e u p.2 π) (box_place_test_measure_bound e u h.snd h_loc_16021 weight_difference_bound π) h_le_8376
    have hc := boolean_entropy_le (hloc fun p => box_pair_test e p.1 p.2 π) (frame_matrix_apply_bound e h adj_101 hQ π) hpT
    have hp := joint_entropy_le_add (hloc fun p => box_place_test e u p.2 π) (hloc fun p => box_pair_test e p.1 p.2 π)
    simp only [exi_114] at hp
    linarith
  have hΛ := entropy_joint_le_sum (fun (π : Pl) o => (box_place_test e u (Z o) π, box_pair_test e (B' o) (Z o) π))
    (fun π => hloc fun p => (box_place_test e u p.2 π, box_pair_test e p.1 p.2 π))
  have hsum := Finset.sum_le_sum fun (π : Pl) (_ : π ∈ Finset.univ) => h_loc_20923 π
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have h_loc_14038 : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    exact_mod_cast Fintype.card_le_of_injective (fun π => e.up π) fun a b hab => by
      simpa [endpoint_order_condition.up] using hab
  have hnum := logarithmic_cutoff_error_bound blo_104 hT (Nat.cast_nonneg _) h_loc_14038 (hΛ.trans hsum)
  have hd := prime_power_shift_estimate (W := w.A.toNormalizedMeasureAction) h_loc_5529 h_mem_752
  have hs1 := Real.sqrt_le_sqrt h1
  have det_eq_weight_two_minor := Real.sqrt_le_sqrt h2
  linarith

end ExtendedRiemannHypothesis_1.BlockNormalForm.ResidueMeasures_1.ModularProbability
