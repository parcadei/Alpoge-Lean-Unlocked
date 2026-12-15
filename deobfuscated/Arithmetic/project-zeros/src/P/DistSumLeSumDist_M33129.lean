module
public import P.BoundedWeightedFamilyEstimate_M60266
public import P.SquareCornerBounds_M08298
import P.ScaledEntropyErrorLeInvPow_M44968
import P.MatrixFamilyPairingComm_M10674
import P.EventFunctionalMono_M01722
import P.ExistsUniformTraceBound_M17797

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueMeasure_1.FiniteSetCounting

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

private theorem dist_foldr_le_sum_dist_1 {w : com_125.FlatUltrafilterModel} {ι : Type} (l : List ι) (u v : ι → w.A.M.F) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤ (l.map fun i => dist (u i) (v i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (MetricCone.dist_translate_scaled_sum _ _ _ _).trans (add_le_add le_rfl ih)

private theorem dist_sum_le_sum_dist_1 {w : com_125.FlatUltrafilterModel} {ι : Type} (s : Finset ι) (u v : ι → w.A.M.F) :
    dist (prime_power_fiber_scaling_finset_sum s u) (prime_power_fiber_scaling_finset_sum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold prime_power_fiber_scaling_finset_sum
  rw [← Finset.sum_map_toList]
  exact dist_foldr_le_sum_dist_1 _ _ _

private theorem int_to_lex_product_mono_1 {τ a b : ℝ} (hτ : 0 ≤ τ) (hab : a ≤ b) : int_to_lex_product τ a ≤ int_to_lex_product τ b := by
  unfold int_to_lex_product
  apply Real.sqrt_le_sqrt
  nlinarith [mul_le_mul_of_nonneg_left hab hτ]

theorem analytic_matrix_bounds_of_fiber {w : com_125.FlatUltrafilterModel} {Γ Φ : Type} [Fintype Γ] {m : ℕ} (v : marked_geometric_fiber)
    (T : Γ → Φ × Fin (m + 1) → ℤ) {S : ℝ} (hS : Real.log (Fintype.card Γ) ≤ S) :
    FiniteIndexData.dist_le_of_observable_family_close (invariant_family_of_fiber (w := w) m v T) S (2 * m) 0 := by
  intro X X' hX hX' τ h0 h1 hτ
  show dist (prime_power_fiber_scaling_finset_sum (Finset.range m) fun i => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_initial_coordinates v i (T (X o)))
    (prime_power_fiber_scaling_finset_sum (Finset.range m) fun i => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_initial_coordinates v i (T (X' o))) ≤ 0 + 2 * m * int_to_lex_product τ S
  have hN : ∀ (i : ℕ) (Z : characteristic_locus → Γ), (Set.range fun o => restrict_initial_coordinates v i (T (Z o))).ncard ≤ Fintype.card Γ := by
    intro i Z
    have hsub : (Set.range fun o => restrict_initial_coordinates v i (T (Z o))) ⊆ (fun g => restrict_initial_coordinates v i (T g)) '' Set.univ := by
      rintro _ ⟨o, rfl⟩
      exact ⟨Z o, Set.mem_univ _, rfl⟩
    calc _ ≤ ((fun g => restrict_initial_coordinates v i (T g)) '' Set.univ).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ (Set.univ : Set Γ).ncard := Set.ncard_image_le (Set.toFinite _)
      _ = Fintype.card Γ := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  have hb : ∀ i, dist (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_initial_coordinates v i (T (X o)))
      (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_initial_coordinates v i (T (X' o))) ≤ 2 * int_to_lex_product τ S := by
    intro i
    have hp : (thi_100 fun o => restrict_initial_coordinates v i (T (X o)) ≠ restrict_initial_coordinates v i (T (X' o))) ≤ τ := by
      refine le_trans (ResidueSums.event_functional_mono fun o ho => ?_) hτ
      intro hc
      exact ho (by rw [hc])
    have b := normalized_action_comparison w.A.toNormalizedMeasureAction (Loc.comp hX.1 fun g => restrict_initial_coordinates v i (T g))
      (Loc.comp hX'.1 fun g => restrict_initial_coordinates v i (T g)) (hN i X) (hN i X') h0 h1 hp
    exact b.trans (mul_le_mul_of_nonneg_left (int_to_lex_product_mono_1 h0 hS) (by norm_num))
  refine (dist_sum_le_sum_dist_1 _ _ _).trans ?_
  calc ∑ i ∈ Finset.range m, dist (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_initial_coordinates v i (T (X o)))
        (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => restrict_initial_coordinates v i (T (X' o))) ≤ ∑ _i ∈ Finset.range m, 2 * int_to_lex_product τ S :=
        Finset.sum_le_sum fun i _ => hb i
    _ = 0 + 2 * m * int_to_lex_product τ S := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

end ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueMeasure_1.FiniteSetCounting
