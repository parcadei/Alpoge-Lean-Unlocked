module

public import P.CoordinatesOfWeightOperator_M75473
public import P.ExistsSimultaneousValuationWitness_M95214
public import P.SquareCornerBounds_M41576
public import P.ExistsMaximalIdealOfValuation_M89781
public import P.FinsetSumMem_M44888
public import P.FinsetSumMemCone_M52545

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.FiniteMeasure_2

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ}

theorem operator_coordinate_weight_le_one (l : Fin (coordinates_of_weight_operator β r + 1)) : operator_coordinate_weight β r l ≤ 1 := by
  unfold operator_coordinate_weight scale_threshold
  rcases Nat.eq_zero_or_pos (coordinates_of_weight_operator β r + 2 * r) with h | h
  · rw [h, Nat.cast_zero, div_zero]; exact zero_le_one
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast (show coordinates_of_weight_operator β r - (l : ℕ) + r ≤ coordinates_of_weight_operator β r + 2 * r by omega)

theorem admissible_shear_preimage {Q : ℕ} [NeZero Q] (F : Φ × Fin (r + 1) → Inv_100 w (ZMod Q))
    (X : characteristic_locus → AdmissibleScale Φ β r → ZMod Q) (hX : siegel_uniformization_1 X) :
    (admissible_scale_preimage_shear (β := β) (Inv_100.wei_100 F)).Y X =
      (Inv_100.wei_100 fun x : AdmissibleScale Φ β r => Inv_100.smul (operator_coordinate_weight β r x.2) (F x.1)).Y X := by
  classical
  obtain ⟨hU, hI⟩ := (joint_iff_marginals_and_independence (E := fun x o => X o x)).1 hX
  obtain ⟨ℒ, h_arg_13434, hsub, -, -⟩ := bounded_polar_family_criterion hI
    (𝒦 := fun x => {y | ∃ a b : ℝ≥0, y = a • (F x.1).Y (fun o => X o x) ⊞₂ b • (0 : w.A.M.F)})
    (fun x => additive_pairing_cone_pair _ _) (by
      rintro x y ⟨a, b, rfl⟩
      rw [MetricCone.smul_zero_1, box_zero_eq_top]
      exact ⟨mem_polar_cone_1.smul (mem_polar_cone_of_action_eq_zero ((F x.1).mean _ (hU x))) a,
        (box_cone_and_is_closed_of_bounded_parameters _).1.smul a _ ((F x.1).fix _ (hU x))⟩)
  have hu : ∀ x : AdmissibleScale Φ β r, operator_coordinate_weight β r x.2 • (F x.1).Y (fun o => X o x) ∈ ℒ := fun x =>
    hsub x ⟨operator_coordinate_weight β r x.2, 0, by rw [MetricCone.smul_zero_1, box_zero_eq_top]⟩
  show prime_power_fiber_scaling_finset_sum Finset.univ (fun l => operator_coordinate_weight β r l • prime_power_fiber_scaling_finset_sum Finset.univ fun α => (F α).Y fun o => X o (α, l)) =
    prime_power_fiber_scaling_finset_sum Finset.univ fun x : AdmissibleScale Φ β r => operator_coordinate_weight β r x.2 • (F x.1).Y fun o => X o x
  rw [sum_character_prod_univ_right h_arg_13434 _ hu]
  exact finset_sum_character_congr_1 fun l _ => com_125.smul_finset_sum_character _ _ _

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.FiniteMeasure_2
