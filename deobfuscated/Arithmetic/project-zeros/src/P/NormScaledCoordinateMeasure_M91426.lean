module

public import P.NumField_Measure_M79877
import P.MatrixFamilyPairingComm_M10674
import P.BoundedParameterSetOfLoc_M68071
import P.EntropyLeOfObservable_M67268
import P.MatrixBoundsOfEntrywiseApprox_M59184

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisPlaceAction.GaloisArithmetic

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem norm_scaled_coordinate_measure (E : BlowupSequenceOpenCover L) {r q : ℕ} [NeZero q] (σ : ℕ → ℝ) {s : ℝ} (h_le_6533 : ∀ j, 0 ≤ σ j)
    (hσ : ∀ j, σ j ≤ s) (X : characteristic_locus → mem_of_coordinate_extension E.w.D q) (hX : siegel_uniformization_1 X) :
    isi_100 (E.scaled_coordinate_measure σ r X) ≤ r * s * Real.sqrt (Fintype.card E.w.D * Real.log q) := by
  have hs0 : 0 ≤ s := (h_le_6533 0).trans (hσ 0)
  have hF : ∀ j : ℕ, isi_100 (witt_lift_matrix_condition E.w.W (E.exists_residue_specialization (j + 1) X)) ≤ Real.sqrt (Fintype.card E.w.D * Real.log q) := by
    intro j
    have h_loc_24996 : observable_relation (E.exists_residue_specialization (j + 1) X) X := by
      intro ω ω' h
      have e1 : E.exists_residue_specialization (j + 1) X ω = E.exists_residue_specialization (j + 1) (fun _ => X ω) ω := rfl
      have e2 : E.exists_residue_specialization (j + 1) X ω' = E.exists_residue_specialization (j + 1) (fun _ => X ω') ω := rfl
      rw [e1, e2, h]
    have hsq : isi_100 (witt_lift_matrix_condition E.w.W (E.exists_residue_specialization (j + 1) X)) ^ 2 ≤ Fintype.card E.w.D * Real.log q := by
      rw [local_value_sq_eq (hX.1.smooth_curve_pair_function h_loc_24996)]
      refine (entropy_le_of_observable hX.1 h_loc_24996).trans_eq ?_
      rw [hX.H, Fintype.card_fun, ZMod.card]
      push_cast
      rw [Real.log_pow]
    exact (le_abs_self _).trans (Real.abs_le_sqrt hsq)
  have hw : ∀ j : ℕ, (((σ j - σ (j + 1)).toNNReal : ℝ≥0) : ℝ) ≤ s := by
    intro j
    rw [Real.coe_toNNReal']
    exact max_le (by linarith [hσ j, h_le_6533 (j + 1)]) hs0
  have height_bound_scaled_monomial : ∀ (l : List ℕ) (u : ℕ → E.w.W.M.F),
      isi_100 ((l.map u).foldr (· ⊞₂ ·) 0) ≤ (l.map fun j => isi_100 (u j)).sum := by
    intro l u
    induction l with
    | nil => simp [isi_100]
    | cons i l ih =>
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      exact (ModularMeasure_3.uniformization_weighted_bound _ _).trans (add_le_add le_rfl ih)
  have h_loc_5629 : ∀ j : ℕ, isi_100 ((σ j - σ (j + 1)).toNNReal • witt_lift_matrix_condition E.w.W (E.exists_residue_specialization (j + 1) X)) ≤
      s * Real.sqrt (Fintype.card E.w.D * Real.log q) := by
    intro j
    rw [gauss_valuation_smul]
    exact mul_le_mul (hw j) (hF j) dist_nonneg hs0
  unfold BlowupSequenceOpenCover.scaled_coordinate_measure prime_power_fiber_scaling_finset_sum
  refine (height_bound_scaled_monomial _ _).trans ?_
  rw [Finset.sum_map_toList (s := Finset.range r) (f := fun j => isi_100 ((σ j - σ (j + 1)).toNNReal •
    witt_lift_matrix_condition E.w.W (E.exists_residue_specialization (j + 1) X)))]
  refine (Finset.sum_le_sum fun j _ => h_loc_5629 j).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]

end ExtendedRiemannHypothesis_1.GaloisPlaceAction.GaloisArithmetic

end
