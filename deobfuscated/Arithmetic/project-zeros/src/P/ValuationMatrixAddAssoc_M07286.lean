module

public import P.LiftedModulusApply_M34857

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueFamilies

open ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueFamilies.FiniteResidueCoordinates

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueSets

section configuration_space
variable {w : com_125.FlatUltrafilterModel} {Γ Δ Δ' : Type} [Fintype Γ]

theorem valuation_matrix_add_assoc {β : characteristic_locus → Δ} (hβ : Loc β) {Z : characteristic_locus → Δ'} (h : Indep β Z) {y y' : w.A.M.F}
    (hy : bou_100 Z y) (hy' : bou_100 Z y') :
    witt_lift_matrix_condition w.A.toNormalizedMeasureAction β ⊞₂ (y ⊞₂ y') = (witt_lift_matrix_condition w.A.toNormalizedMeasureAction β ⊞₂ y) ⊞₂ y' :=
  (indep_dist_and_assoc h (mem_polar_cone_of_local hβ) (bounded_parameter_set_of_loc hβ) hy hy').2

theorem fold_add_eval_congr {ι : Type} (P : ι → Inv_100 w Γ) {B B' : characteristic_locus → Γ} :
    ∀ l : List ι, (∀ j ∈ l, (P j).Y B = (P j).Y B') →
      ((l.map P).foldr add exists_bounded_local_ideal_expansion).Y B = ((l.map P).foldr add exists_bounded_local_ideal_expansion).Y B'
  | [], _ => rfl
  | j :: l, h => by
    simp only [List.map_cons, List.foldr_cons]
    show (P j).Y B ⊞₂ _ = (P j).Y B' ⊞₂ _
    rw [h j List.mem_cons_self, fold_add_eval_congr P l fun k hk => h k (List.mem_cons_of_mem _ hk)]

theorem independent_family_single_coordinate_change {ι : Type} {β : characteristic_locus → Δ} (hβ : Loc β) (P : ι → Inv_100 w Γ) {B B' : characteristic_locus → Γ}
    (hB : siegel_uniformization_1 B) (hB' : siegel_uniformization_1 B') (h_le_1006 : Indep β B) (h_loc_1399 : Indep β B') (i₀ : ι)
    (hP : ∀ i, i ≠ i₀ → (P i).Y B = (P i).Y B') :
    ∀ l : List ι, l.Nodup →
      dist (witt_lift_matrix_condition w.A.toNormalizedMeasureAction β ⊞₂ ((l.map P).foldr add exists_bounded_local_ideal_expansion).Y B)
          (witt_lift_matrix_condition w.A.toNormalizedMeasureAction β ⊞₂ ((l.map P).foldr add exists_bounded_local_ideal_expansion).Y B') ≤
        dist (witt_lift_matrix_condition w.A.toNormalizedMeasureAction β ⊞₂ (P i₀).Y B) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction β ⊞₂ (P i₀).Y B')
  | [], _ => by
    show dist (witt_lift_matrix_condition w.A.toNormalizedMeasureAction β ⊞₂ (0 : w.A.M.F)) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction β ⊞₂ (0 : w.A.M.F)) ≤ _
    rw [dist_self]
    exact dist_nonneg
  | i :: l, hl => by
    obtain ⟨intermediate_valuation_condition_holds_2, hnd⟩ := List.nodup_cons.1 hl
    simp only [List.map_cons, List.foldr_cons]
    set R : Inv_100 w Γ := (l.map P).foldr add exists_bounded_local_ideal_expansion with h_loc_13445
    show dist (witt_lift_matrix_condition w.A.toNormalizedMeasureAction β ⊞₂ ((P i).Y B ⊞₂ R.Y B))
      (witt_lift_matrix_condition w.A.toNormalizedMeasureAction β ⊞₂ ((P i).Y B' ⊞₂ R.Y B')) ≤ _
    by_cases hi : i = i₀
    · subst hi
      have hR : R.Y B = R.Y B' :=
        fold_add_eval_congr P l fun j hj => hP j fun hji => intermediate_valuation_condition_holds_2 (hji ▸ hj)
      rw [valuation_matrix_add_assoc hβ h_le_1006 ((P i).fix B hB) (R.fix B hB),
        valuation_matrix_add_assoc hβ h_loc_1399 ((P i).fix B' hB') (R.fix B' hB'), hR]
      refine le_trans (dist_translate_scaled_sum _ _ _ _) ?_
      simp
    · rw [binary_sum_comm ((P i).Y B), binary_sum_comm ((P i).Y B'),
        valuation_matrix_add_assoc hβ h_le_1006 (R.fix B hB) ((P i).fix B hB),
        valuation_matrix_add_assoc hβ h_loc_1399 (R.fix B' hB') ((P i).fix B' hB'), hP i hi]
      refine le_trans (dist_translate_scaled_sum _ _ _ _) ?_
      simpa using independent_family_single_coordinate_change hβ P hB hB' h_le_1006 h_loc_1399 i₀ hP l hnd

end configuration_space

section Frame
variable {w : com_125.FlatUltrafilterModel} {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
  [Fintype h_arg_11590] {e : endpoint_order_condition Pl h_arg_11590 σ} {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a Q α)]

theorem endpoint_siegel_family_bound (h_loc_11852 : e.AuxiliarySizeBounds a Q) (J' : ∀ α, Inv_100 w (ZMod (e.skew_adjoint_of_hermitian_contraction a Q α)))
    (h_loc_19163 : ∀ π, Inv_100 w (ZMod (Q (e.lo π)))) {Δ : Type} {β : characteristic_locus → Δ} (hβ : Loc β) {B B' : characteristic_locus → Box (e.skew_adjoint_of_hermitian_contraction a Q)}
    (hB : siegel_uniformization_1 B) (hB' : siegel_uniformization_1 B') (h_le_1006 : Indep β B) (h_loc_1399 : Indep β B') (π₀ : Pl) (k : Δ → ℤ)
    (hk : ∀ d, (a : ℤ) ∣ k d)
    (h_arg_6643 : B' = fun o => single_variable_substitution e 0 (fun π => if π = π₀ then k (β o) else 0) (B o)) :
    dist ((box_index_data e h_loc_11852 J' h_loc_19163).Y B ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction β)
        ((box_index_data e h_loc_11852 J' h_loc_19163).Y B' ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction β) ≤
      dist ((J' (e.up π₀)).Y (valuation_of_directional_difference (fun o => B o (e.up π₀)) (k ∘ β)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction β)
        ((J' (e.up π₀)).Y (fun o => B o (e.up π₀)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction β) := by
  set F := witt_lift_matrix_condition w.A.toNormalizedMeasureAction β with h_diff_80
  set P : Pl → Inv_100 w (Box (e.skew_adjoint_of_hermitian_contraction a Q)) := fun π => add (exi_108 (proj (e.up π)) (padic_coefficient_proj _) (J' (e.up π)))
    (exi_108 (lower_endpoint_residue e a π) (padic_condition_of_size_bounds e h_loc_11852 π) (h_loc_19163 π)) with h_loc_13041
  set I : h_arg_11590 → Inv_100 w (Box (e.skew_adjoint_of_hermitian_contraction a Q)) := fun i =>
    exi_108 (proj (e (Sum.inr i))) (padic_coefficient_proj _) (J' (e (Sum.inr i))) with hId
  have h_le_5518 : box_index_data e h_loc_11852 J' h_loc_19163 = add (finite_place_sum_perm_le P) (finite_place_sum_perm_le I) := rfl
  have hc : ∀ o π, (a : ℤ) ∣ (if π = π₀ then k (β o) else 0) := by
    intro o π; split_ifs
    · exact hk _
    · exact dvd_zero _
  have hei_109 : ∀ π, (fun o => lower_endpoint_residue e a π (B' o)) = fun o => lower_endpoint_residue e a π (B o) := by
    intro π; funext o
    simp only [h_arg_6643, lower_endpoint_residue]
    rw [place_index_substitution_zero e _ (hc o)]
  have height_linear_forms_le : ∀ π, π ≠ π₀ → (fun o => B' o (e.up π)) = fun o => B o (e.up π) := by
    intro π hπ; funext o
    simp only [h_arg_6643]
    rw [lifted_coordinate_update]
    simp [hπ]
  have h_loc_21394 : ∀ i, (fun o => B' o (e (Sum.inr i))) = fun o => B o (e (Sum.inr i)) := by
    intro i; funext o
    simp only [h_arg_6643]
    rw [substitution_inr]
  have hP : ∀ π, π ≠ π₀ → (P π).Y B = (P π).Y B' := by
    intro π hπ
    show (J' (e.up π)).Y (fun o => B o (e.up π)) ⊞₂ (h_loc_19163 π).Y (fun o => lower_endpoint_residue e a π (B o)) =
      (J' (e.up π)).Y (fun o => B' o (e.up π)) ⊞₂ (h_loc_19163 π).Y (fun o => lower_endpoint_residue e a π (B' o))
    rw [height_linear_forms_le π hπ, hei_109 π]
  have hI : (finite_place_sum_perm_le I).Y B = (finite_place_sum_perm_le I).Y B' :=
    fold_add_eval_congr I _ fun i _ => by
      show (J' (e (Sum.inr i))).Y (fun o => B o (e (Sum.inr i))) =
        (J' (e (Sum.inr i))).Y (fun o => B' o (e (Sum.inr i)))
      rw [h_loc_21394 i]
  rw [binary_sum_comm _ F, binary_sum_comm _ F, h_le_5518]
  show dist (F ⊞₂ ((finite_place_sum_perm_le P).Y B ⊞₂ (finite_place_sum_perm_le I).Y B)) (F ⊞₂ ((finite_place_sum_perm_le P).Y B' ⊞₂ (finite_place_sum_perm_le I).Y B')) ≤ _
  rw [valuation_matrix_add_assoc hβ h_le_1006 ((finite_place_sum_perm_le P).fix B hB) ((finite_place_sum_perm_le I).fix B hB),
    valuation_matrix_add_assoc hβ h_loc_1399 ((finite_place_sum_perm_le P).fix B' hB') ((finite_place_sum_perm_le I).fix B' hB'), hI]
  refine le_trans (dist_translate_scaled_sum _ _ _ _) ?_
  rw [dist_self, add_zero]
  refine le_trans (independent_family_single_coordinate_change hβ P hB hB' h_le_1006 h_loc_1399 π₀ hP _ (Finset.nodup_toList _)) ?_
  set U := exi_108 (proj (e.up π₀)) (padic_coefficient_proj _) (J' (e.up π₀)) with pairwise_disjoint_1
  set V := exi_108 (lower_endpoint_residue e a π₀) (padic_condition_of_size_bounds e h_loc_11852 π₀) (h_loc_19163 π₀) with h_mem_425
  have hV : V.Y B = V.Y B' := by
    show (h_loc_19163 π₀).Y (fun o => lower_endpoint_residue e a π₀ (B o)) = (h_loc_19163 π₀).Y (fun o => lower_endpoint_residue e a π₀ (B' o))
    rw [hei_109 π₀]
  show dist (F ⊞₂ (U.Y B ⊞₂ V.Y B)) (F ⊞₂ (U.Y B' ⊞₂ V.Y B')) ≤ _
  rw [valuation_matrix_add_assoc hβ h_le_1006 (U.fix B hB) (V.fix B hB), valuation_matrix_add_assoc hβ h_loc_1399 (U.fix B' hB') (V.fix B' hB'),
    hV]
  refine le_trans (dist_translate_scaled_sum _ _ _ _) ?_
  rw [dist_self, add_zero, dist_comm, binary_sum_comm F, binary_sum_comm F]
  have h_loc_20222 : (fun o => B' o (e.up π₀)) = valuation_of_directional_difference (fun o => B o (e.up π₀)) (k ∘ β) := by
    funext o
    simp only [h_arg_6643, valuation_of_directional_difference, Function.comp]
    rw [lifted_coordinate_update]
    simp
  show dist ((J' (e.up π₀)).Y (fun o => B' o (e.up π₀)) ⊞₂ F) ((J' (e.up π₀)).Y (fun o => B o (e.up π₀)) ⊞₂ F) ≤ _
  rw [h_loc_20222]

end Frame

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueFamilies
