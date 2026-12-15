module

public import P.BoundedWeightedFamilyEstimate_M60266
public import P.ExistsBoundedIntegralRealization_M33384

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.FilteredFiniteSums

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

variable {w : com_125.FlatUltrafilterModel}

private theorem local_comp {Γ Δ : Type} {X : characteristic_locus → Γ} (hX : Loc X) (f : Γ → Δ) : Loc (f ∘ X) := by
  obtain ⟨I, hI⟩ := hX
  exact ⟨I, fun x y h => by simp only [Function.comp_apply, hI h]⟩

private theorem valuation_matrix_comp_1 {Γ Δ : Type} {X : characteristic_locus → Γ} (hX : Loc X) (f : Γ → Δ) :
    bou_100 X (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (f ∘ X)) := by
  intro g hg
  refine bounded_parameter_set_of_loc (local_comp hX f) g ?_
  change f ∘ X ∘ g.1.symm = f ∘ X
  exact congrArg (f ∘ ·) hg

private theorem fold_box_bilinear_identities {n n' : w.A.M.F} (h : Mri_100.compatible_ring_filtrations n n') (u : ℕ → w.A.M.F) (l : List ℕ)
    (hu : ∀ i ∈ l, Mri_100.weighted_witt_matrix_condition n n' (u i)) :
    Mri_100.weighted_witt_matrix_condition n n' (List.foldr (fun a b => box a b) 0 (l.map u)) ∧
      matrix_family_bilinear_form n (List.foldr (fun a b => box a b) 0 (l.map u)) = (l.map fun i => matrix_family_bilinear_form n (u i)).sum := by
  induction l with
  | nil => exact ⟨h.weighted_condition_const 0, by simp [bilinear_form_zero_right]⟩
  | cons a l ih =>
    obtain ⟨hk, hs⟩ := ih fun i hi => hu i (by simp [hi])
    have ha := hu a (by simp)
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact ⟨h.weighted_matrix_condition_add_2 ha hk, by rw [h.pairing_add_of_complementary ha hk, hs]⟩

theorem fiber_action_zero (B : FilteredNilpotentGenerators) : (FilteredNilpotentGenerators.exi_106 w.A.toNormalizedMeasureAction B).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  have hIs : B.Is (Quotient.mk'' : characteristic_locus → Quotient B.exists_complex_lattice_realization) := Setoid.ker_mk_eq B.exists_complex_lattice_realization
  rw [(FilteredNilpotentGenerators.adj_100 (W := w.A.toNormalizedMeasureAction) B).mul_volume_ball_le_lintegral_of_circle_average, hIs.top, neg_eq_zero]
  exact (w.A.toNormalizedMeasureAction.eventual_residue_invariants (eventual_residue_model_of_local hIs.exists_column_choice_for_det_product)).1

theorem fiber_bilinear_form {Γ Φ : Type} [Fintype Γ] {m : ℕ} (v : marked_geometric_fiber) (T : Γ → Φ × Fin (m + 1) → ℤ)
    (X : characteristic_locus → Γ) (hX : siegel_uniformization_1 X) (B : FilteredNilpotentGenerators) (hB : B.Is X) :
    matrix_family_bilinear_form ((invariant_family_of_fiber (w := w) m v T).Y X) (FilteredNilpotentGenerators.exi_106 w.A.toNormalizedMeasureAction B) =
      -∑ i ∈ Finset.range m, H (fun o => restrict_initial_coordinates v i (T (X o))) := by
  have h_loc_4242 : Loc X := hX.1
  have h_loc_17663 := FilteredNilpotentGenerators.adj_100 (W := w.A.toNormalizedMeasureAction) B
  have h_loc_23163 : Mri_100.weighted_witt_matrix_condition (FilteredNilpotentGenerators.top w.A.toNormalizedMeasureAction B) (FilteredNilpotentGenerators.exi_106 w.A.toNormalizedMeasureAction B)
      ((invariant_family_of_fiber (w := w) m v T).Y X) :=
    FilteredNilpotentGenerators.weighted_condition_of_power_series (PrimeIndexedMeasures.evaluation_of_bounded_parameters hB (bounded_parameter_of_uniformization v T X hX))
  rw [h_loc_17663.bilinear_form_eq_neg h_loc_23163, matrix_family_pairing_comm]
  congr 1
  have hk : ∀ i ∈ (Finset.range m).toList, Mri_100.weighted_witt_matrix_condition (FilteredNilpotentGenerators.top w.A.toNormalizedMeasureAction B)
      (FilteredNilpotentGenerators.exi_106 w.A.toNormalizedMeasureAction B) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_initial_coordinates v i (T (X o))) :=
    fun i _ => FilteredNilpotentGenerators.weighted_condition_of_power_series (PrimeIndexedMeasures.evaluation_of_bounded_parameters hB (valuation_matrix_comp_1 h_loc_4242 (fun x => restrict_initial_coordinates v i (T x))))
  change matrix_family_bilinear_form _ (prime_power_fiber_scaling_finset_sum (Finset.range m) fun i => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_initial_coordinates v i (T (X o))) = _
  unfold prime_power_fiber_scaling_finset_sum
  rw [(fold_box_bilinear_identities h_loc_17663 _ _ hk).2, Finset.sum_map_toList]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hB.top]
  exact pairing_eq_entropy_of_observable h_loc_4242 (PrimeIndexedMeasures.observable_relation_comp_1 X (fun x => restrict_initial_coordinates v i (T x)))

end ExtendedRiemannHypothesis_1.Filter.FilteredFiniteSums
