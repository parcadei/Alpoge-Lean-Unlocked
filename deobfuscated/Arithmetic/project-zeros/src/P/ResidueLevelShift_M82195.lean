module
public import P.CoordinateEqBaseOffTorus_M88772
public import P.BooleanEntropyLe_M25879
public import P.FrameMatrixApplyBound_M35387
public import P.EntropyJointLeSum_M13805
public import P.LogarithmicCutoffErrorBound_M66013
public import P.CardCarryPairsLe_M60505
public import P.BoxPlaceTest_M92537
public import P.BoundedParameterSetOfLoc_M68071
public import P.EntropyLeOfObservable_M67268

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.ModularMass

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm ExtendedRiemannHypothesis_1.BlockNormalForm.ResidueMeasures_1.FiniteResidueMeasure_1

theorem residue_level_shift {K : Type} [Field K] (W : NormalizedMeasureAction K) {Pl h_arg_11590 σ : Type} [Fintype Pl]
    [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ] (e : endpoint_order_condition Pl h_arg_11590 σ) {N Q : σ → ℕ} [∀ α, NeZero (N α)]
    [∀ α, NeZero (Q α)] (u : ℤ) {PrimeToLevelData T : ℝ} (blo_104 : 2 ≤ PrimeToLevelData) (hT : 100 ≤ T) (weight_difference_bound : multiplicity_scale_condition e N (|u| * PrimeToLevelData) 1)
    (hQ : ∀ α, (N α : ℝ) * T ^ 8 ≤ Q α) (B' : characteristic_locus → Box Q) (Z : characteristic_locus → Box N) (h : siegel_uniformization_1 (exi_114 B' Z)) :
    dist (witt_lift_matrix_condition W (exi_114 (shift_box_coordinates e u Z) (shift_box_coordinates e u B')))
      (witt_lift_matrix_condition W (exi_114 (shift_box_coordinates e u fun o => combine_residue_families_1 (B' o) (Z o)) (shift_box_coordinates e u Z))) ≤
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
      linarith
    have h3 : ((|u| * (N (e.lo π) : ℤ) : ℤ) : ℝ) ≤ ((N (e.up π) : ℤ) : ℝ) := by
      push_cast; exact h2
    exact_mod_cast h3
  have h_loc_1709 : ∀ α, N α ≤ Q α := by
    intro α
    have h1 := hQ α
    have h_loc_20097 : (1 : ℝ) ≤ T ^ 8 := one_le_pow₀ (by linarith)
    have lie_103 : (0 : ℝ) ≤ N α := Nat.cast_nonneg _
    have h2 : (N α : ℝ) * 1 ≤ N α * T ^ 8 := mul_le_mul_of_nonneg_left h_loc_20097 lie_103
    have : (N α : ℝ) ≤ Q α := by linarith
    exact_mod_cast this
  have hloc : ∀ {Γ : Type} (f : Box Q × Box N → Γ), Loc (fun o => f (B' o, Z o)) := by
    intro Γ f
    obtain ⟨I, hI⟩ := h.1
    exact ⟨I, fun x y hxy => congrArg f (hI hxy)⟩
  have key : ∀ (b : Box Q) (z : Box N) (π : Pl), e.finite_polynomial_system_estimate u (combine_residue_families_1 b z) (e.up π) =
      e.finite_polynomial_system_estimate u b (e.up π) +
        (((if box_place_test e u z π then Int.sign u * (N (e.up π) : ℤ) else 0) : ℤ) : ZMod (Q (e.up π))) -
        (((if box_pair_test e b z π then u * (Q (e.lo π) : ℤ) else 0) : ℤ) : ZMod (Q (e.up π))) +
        (((e.finite_polynomial_system_estimate u z (e.up π)).val : ℕ) : ZMod (Q (e.up π))) := by
    intro b z π
    have h1 : e.finite_polynomial_system_estimate u (combine_residue_families_1 b z) (e.up π) = box_translate e u b z (e.up π) +
        (((e.finite_polynomial_system_estimate u z (e.up π)).val : ℕ) : ZMod (Q (e.up π))) := by
      simp only [box_translate, sub_add_cancel]
    rw [h1, upper_coordinate_update_formula e u b z π (hu π) (h_loc_1709 _), e.system_estimate_up u b π]
  have commutator_of_weight_vector : ∀ (b : Box Q) (z : Box N) (π : Pl), e.finite_polynomial_system_estimate u b (e.up π) =
      e.finite_polynomial_system_estimate u (combine_residue_families_1 b z) (e.up π) -
        (((if box_place_test e u z π then Int.sign u * (N (e.up π) : ℤ) else 0) : ℤ) : ZMod (Q (e.up π))) +
        (((if box_pair_test e b z π then u * (Q (e.lo π) : ℤ) else 0) : ℤ) : ZMod (Q (e.up π))) -
        (((e.finite_polynomial_system_estimate u z (e.up π)).val : ℕ) : ZMod (Q (e.up π))) := by
    intro b z π
    rw [key b z π]
    ring
  have h_loc_1278 : Loc (exi_114 (shift_box_coordinates e u Z) (shift_box_coordinates e u B')) :=
    hloc fun p => ((fun π => e.finite_polynomial_system_estimate u p.2 (e.up π)), fun π => e.finite_polynomial_system_estimate u p.1 (e.up π))
  have h_loc_19485 : Loc (exi_114 (shift_box_coordinates e u fun o => combine_residue_families_1 (B' o) (Z o)) (shift_box_coordinates e u Z)) :=
    hloc fun p => ((fun π => e.finite_polynomial_system_estimate u (combine_residue_families_1 p.1 p.2) (e.up π)), fun π => e.finite_polynomial_system_estimate u p.2 (e.up π))
  have h_loc_19681 : Loc (fun o (π : Pl) => (box_place_test e u (Z o) π, box_pair_test e (B' o) (Z o) π)) :=
    hloc fun p π => (box_place_test e u p.2 π, box_pair_test e p.1 p.2 π)
  have h1 : H (exi_114 (exi_114 (shift_box_coordinates e u Z) (shift_box_coordinates e u B')) (exi_114 (shift_box_coordinates e u fun o => combine_residue_families_1 (B' o) (Z o))
      (shift_box_coordinates e u Z))) - H (exi_114 (shift_box_coordinates e u Z) (shift_box_coordinates e u B')) ≤
      H (fun o (π : Pl) => (box_place_test e u (Z o) π, box_pair_test e (B' o) (Z o) π)) := by
    have hm := entropy_le_of_observable (hloc fun p => (((fun π => e.finite_polynomial_system_estimate u p.2 (e.up π)), fun π => e.finite_polynomial_system_estimate u p.1 (e.up π)),
        fun π => (box_place_test e u p.2 π, box_pair_test e p.1 p.2 π)))
      (Z' := exi_114 (exi_114 (shift_box_coordinates e u Z) (shift_box_coordinates e u B')) (exi_114 (shift_box_coordinates e u fun o => combine_residue_families_1 (B' o) (Z o))
        (shift_box_coordinates e u Z))) (by
        intro x y hxy
        simp only [exi_114, Prod.mk.injEq] at hxy ⊢
        obtain ⟨⟨hs, ht⟩, hl⟩ := hxy
        refine ⟨⟨hs, ht⟩, ?_, hs⟩
        funext π
        have hw : box_place_test e u (Z x) π = box_place_test e u (Z y) π := congrArg Prod.fst (congrFun hl π)
        have hc : box_pair_test e (B' x) (Z x) π = box_pair_test e (B' y) (Z y) π := congrArg Prod.snd (congrFun hl π)
        have hs' : e.finite_polynomial_system_estimate u (Z x) (e.up π) = e.finite_polynomial_system_estimate u (Z y) (e.up π) := congrFun hs π
        have ht' : e.finite_polynomial_system_estimate u (B' x) (e.up π) = e.finite_polynomial_system_estimate u (B' y) (e.up π) := congrFun ht π
        simp only [shift_box_coordinates]
        rw [key, key, hw, hc, hs', ht'])
    have hp := joint_entropy_le_add h_loc_1278 h_loc_19681
    have hm' : H (exi_114 (exi_114 (shift_box_coordinates e u Z) (shift_box_coordinates e u B')) (exi_114 (shift_box_coordinates e u fun o => combine_residue_families_1 (B' o) (Z o)) (shift_box_coordinates e u Z))) ≤
        H (exi_114 (exi_114 (shift_box_coordinates e u Z) (shift_box_coordinates e u B')) (fun o (π : Pl) => (box_place_test e u (Z o) π, box_pair_test e (B' o) (Z o) π))) := hm
    linarith
  have h2 : H (exi_114 (exi_114 (shift_box_coordinates e u Z) (shift_box_coordinates e u B')) (exi_114 (shift_box_coordinates e u fun o => combine_residue_families_1 (B' o) (Z o))
      (shift_box_coordinates e u Z))) - H (exi_114 (shift_box_coordinates e u fun o => combine_residue_families_1 (B' o) (Z o)) (shift_box_coordinates e u Z)) ≤
      H (fun o (π : Pl) => (box_place_test e u (Z o) π, box_pair_test e (B' o) (Z o) π)) := by
    have hm := entropy_le_of_observable (hloc fun p => (((fun π => e.finite_polynomial_system_estimate u (combine_residue_families_1 p.1 p.2) (e.up π)),
        fun π => e.finite_polynomial_system_estimate u p.2 (e.up π)), fun π => (box_place_test e u p.2 π, box_pair_test e p.1 p.2 π)))
      (Z' := exi_114 (exi_114 (shift_box_coordinates e u Z) (shift_box_coordinates e u B')) (exi_114 (shift_box_coordinates e u fun o => combine_residue_families_1 (B' o) (Z o))
        (shift_box_coordinates e u Z))) (by
        intro x y hxy
        simp only [exi_114, Prod.mk.injEq] at hxy ⊢
        obtain ⟨⟨ha, hs⟩, hl⟩ := hxy
        refine ⟨⟨hs, ?_⟩, ha, hs⟩
        funext π
        have hw : box_place_test e u (Z x) π = box_place_test e u (Z y) π := congrArg Prod.fst (congrFun hl π)
        have hc : box_pair_test e (B' x) (Z x) π = box_pair_test e (B' y) (Z y) π := congrArg Prod.snd (congrFun hl π)
        have hs' : e.finite_polynomial_system_estimate u (Z x) (e.up π) = e.finite_polynomial_system_estimate u (Z y) (e.up π) := congrFun hs π
        have ha' : e.finite_polynomial_system_estimate u (combine_residue_families_1 (B' x) (Z x)) (e.up π) = e.finite_polynomial_system_estimate u (combine_residue_families_1 (B' y) (Z y)) (e.up π) :=
          congrFun ha π
        simp only [shift_box_coordinates]
        rw [commutator_of_weight_vector (B' x) (Z x), commutator_of_weight_vector (B' y) (Z y), hw, hc, hs', ha'])
    have hp := joint_entropy_le_add h_loc_19485 h_loc_19681
    have hm' : H (exi_114 (exi_114 (shift_box_coordinates e u Z) (shift_box_coordinates e u B')) (exi_114 (shift_box_coordinates e u fun o => combine_residue_families_1 (B' o) (Z o)) (shift_box_coordinates e u Z))) ≤
        H (exi_114 (exi_114 (shift_box_coordinates e u fun o => combine_residue_families_1 (B' o) (Z o)) (shift_box_coordinates e u Z)) (fun o (π : Pl) => (box_place_test e u (Z o) π, box_pair_test e (B' o) (Z o) π))) := hm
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
  have hd := prime_power_shift_estimate (W := W) h_loc_1278 h_loc_19485
  have hs1 := Real.sqrt_le_sqrt h1
  have det_eq_weight_two_minor := Real.sqrt_le_sqrt h2
  linarith

end ExtendedRiemannHypothesis_1.BlockNormalForm.ModularMass
