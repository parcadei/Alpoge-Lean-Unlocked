module
public import P.LargeScaleUniformEstimate_M53687
public import P.IndepConstOfLoc_M06101
public import P.ExistsMaximalIdealOfValuation_M89781
public import P.BoundedParameterSetOfLoc_M68071
public import P.PrimePowerLiftConditionReindex_M74183

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

theorem box_integer_shift_estimate {w : com_125.FlatUltrafilterModel} {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ]
    (e : endpoint_order_condition Pl h_arg_11590 σ) {N : σ → ℕ} [∀ α, NeZero (N α)] (P : Nat.Primes) (v : ℤ) (Z : characteristic_locus → Box N)
    (int_109 : siegel_uniformization_1 Z) :
    w.A.map_105 P (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (reindex_box_coordinates e Z)) ⊞₂ w.A.map_105 P (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (shift_box_coordinates e v Z)) =
      w.A.map_105 P (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) := by
  classical
  have h_loc_6260 : ∀ (π : Pl) (i : Fin 2), i ≠ 0 → ¬ e.torus_realization_condition (e (Sum.inl (π, i))) := by
    rintro π i hi ⟨π', h⟩
    have h' := e.injective h
    simp only [Sum.inl.injEq, Prod.mk.injEq] at h'
    exact hi h'.2.symm
  have h_loc_12229 : ∀ j : h_arg_11590, ¬ e.torus_realization_condition (e (Sum.inr j)) := by
    rintro j ⟨π', h⟩
    exact Sum.inl_ne_inr (e.injective h)
  have h_loc_12281 : ∀ x : Pl ⊕ h_arg_11590, ¬ e.torus_realization_condition (residue_coordinate_index e x) := by
    rintro (π | j)
    · exact h_loc_6260 π 1 (by decide)
    · exact h_loc_12229 j
  have hY : siegel_uniformization_1 ((e.finite_polynomial_system_estimate v) ∘ Z) := Ari_102.PrimeLocalAnalysis.siegel_uniformization_1.comp int_109 (e.prime_system_estimate v)
  have hT := ((Ari_102.PrimeLocalAnalysis.joint_iff_marginals_and_independence (E := fun α o => (e.finite_polynomial_system_estimate v) (Z o) α)).1 hY).2
  have adj_101 := com_125.indep_pi_of_coordinatewise_1 hT
    (A := fun α o => if e.torus_realization_condition α then (0 : ZMod (N α)) else (e.finite_polynomial_system_estimate v) (Z o) α)
    (B := fun α o => if e.torus_realization_condition α then (e.finite_polynomial_system_estimate v) (Z o) α else (0 : ZMod (N α)))
    (fun α o o' h => by simp only [h])
    (fun α o o' h => by simp only [h])
    (fun α => by
      by_cases hα : e.torus_realization_condition α
      · simp only [hα, if_true]
        exact com_125.indep_const_of_loc 0 (hT.1 α)
      · simp only [hα, if_false]
        exact (com_125.indep_const_of_loc 0 (hT.1 α)).symm)
  have h_loc_10636 : Ari_102.PrimeLocalAnalysis.Indep (reindex_box_coordinates e Z) (shift_box_coordinates e v Z) := by
    refine adj_101.mono ?_ ?_
    · intro o o' h
      funext x
      have hx := congrFun h (residue_coordinate_index e x)
      simp only [h_loc_12281 x, if_false] at hx
      show Z o (residue_coordinate_index e x) = Z o' (residue_coordinate_index e x)
      rw [← e.box_update_apply_of_inactive v (Z o) _ (h_loc_12281 x), ← e.box_update_apply_of_inactive v (Z o') _ (h_loc_12281 x)]
      exact hx
    · intro o o' h
      funext π
      have hx := congrFun h (e.up π)
      simp only [show e.torus_realization_condition (e.up π) from ⟨π, rfl⟩, if_true] at hx
      exact hx
  have h_loc_7251 : Ari_102.PrimeLocalAnalysis.observable_relation (Ari_102.PrimeLocalAnalysis.exi_114 (reindex_box_coordinates e Z) (shift_box_coordinates e v Z)) Z := by
    intro o o' h
    exact Prod.ext (show reindex_box_coordinates e Z o = reindex_box_coordinates e Z o' by unfold reindex_box_coordinates; rw [h])
      (show shift_box_coordinates e v Z o = shift_box_coordinates e v Z o' by unfold shift_box_coordinates; rw [h])
  have h_loc_4952 : Ari_102.PrimeLocalAnalysis.observable_relation Z (Ari_102.PrimeLocalAnalysis.exi_114 (reindex_box_coordinates e Z) (shift_box_coordinates e v Z)) := by
    intro o o' h
    have h1 : reindex_box_coordinates e Z o = reindex_box_coordinates e Z o' := congrArg Prod.fst h
    have h2 : shift_box_coordinates e v Z o = shift_box_coordinates e v Z o' := congrArg Prod.snd h
    apply (e.finite_polynomial_system_estimate v).injective
    funext α
    obtain ⟨x, rfl⟩ := e.surjective α
    rcases x with ⟨π, i⟩ | j
    · by_cases hi : i = 0
      · subst hi
        exact congrFun h2 π
      · rw [e.box_update_apply_of_inactive v (Z o) _ (h_loc_6260 π i hi), e.box_update_apply_of_inactive v (Z o') _ (h_loc_6260 π i hi)]
        have hi1 : i = 1 := by fin_cases i <;> simp_all
        subst hi1
        exact congrFun h1 (Sum.inl π)
    · rw [e.box_update_apply_of_inactive v (Z o) _ (h_loc_12229 j), e.box_update_apply_of_inactive v (Z o') _ (h_loc_12229 j)]
      exact congrFun h1 (Sum.inr j)
  rw [Ari_102.PrimeLocalAnalysis.residue_map_valuation_matrix P h_loc_10636.1, Ari_102.PrimeLocalAnalysis.residue_map_valuation_matrix P h_loc_10636.2.1, Ari_102.PrimeLocalAnalysis.residue_map_valuation_matrix P int_109.1,
    ← (Ari_102.PrimeLocalAnalysis.independent_sum_and_orthogonality (W := w.A.res P) h_loc_10636).1]
  exact Ari_102.PrimeLocalAnalysis.valuation_matrix_eq_of_same_fibers h_loc_7251 h_loc_4952

end ExtendedRiemannHypothesis_1.BlockNormalForm
