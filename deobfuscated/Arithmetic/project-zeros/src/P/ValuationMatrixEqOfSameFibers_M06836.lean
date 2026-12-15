module

public import P.ExistsValuationAdaptedCoordinates_M23699
public import P.ExistsFiniteFiberOffExceptionalSet_M74690
public import P.FiniteActionReindex_M30961
public import P.ExistsBoundAfterMatrixMap_M59365

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.complex_period_condition.ResidueMeasure_16

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.complex_period_condition ExtendedRiemannHypothesis_1.SignedPairingIdentities.FiniteMeasureSum_6
  ExtendedRiemannHypothesis_1.complex_period_condition.ModularDistribution_4

variable {w : com_125.FlatUltrafilterModel}

section SquareCornerBounds

variable {Γ : Type} [Fintype Γ]

theorem square_corner_bounds_symm_1 {y y' : Inv_100 w Γ} {e : ℝ} (h : SquareCornerBounds y y' e) : SquareCornerBounds y' y e :=
  fun X hX => by rw [dist_comm]; exact h X hX

theorem valuation_sub_mul_lt_of_close {y y' y'' : Inv_100 w Γ} {e e' : ℝ} (h : SquareCornerBounds y y' e) (h' : SquareCornerBounds y' y'' e') :
    SquareCornerBounds y y'' (e + e') :=
  fun X hX => (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem zero_corner_bounds_of_eq {y y' : Inv_100 w Γ} (h : ∀ X, siegel_uniformization_1 X → y.Y X = y'.Y X) : SquareCornerBounds y y' 0 :=
  fun X hX => by rw [h X hX, dist_self]

theorem square_corner_direct_sum {t t' : ℕ → Inv_100 w Γ} (h : ∀ i, SquareCornerBounds (t i) (t' i) 0) (n : ℕ) :
    SquareCornerBounds (value_direct_sum_ge_log_card t n) (value_direct_sum_ge_log_card t' n) 0 := by
  induction n with
  | zero => exact zero_corner_bounds_of_eq fun _ _ => rfl
  | succ n ih =>
    have := SquareCornerBounds.add ih (h n)
    rw [add_zero] at this
    exact this

end SquareCornerBounds

theorem valuation_matrix_eq_of_same_fibers {Γ Δ Δ' : Type} (X : characteristic_locus → Γ) (f : Γ → Δ) (f' : Γ → Δ')
    (h : ∀ a a', f a = f a' ↔ f' a = f' a') :
    witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => f (X o)) = witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => f' (X o)) := by
  unfold witt_lift_matrix_condition
  congr 2
  exact Setoid.ext fun o o' => h (X o) (X o')

theorem power_series_lift_zero {m : ℕ} (Z : Fin (m + 1) → ℤ) : exists_unique_power_series_lift (0 : ℤ) Z = Z := by
  funext i
  simp only [exists_unique_power_series_lift, scalar_step_matrix, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single i]
  · simp
  · intro l _ hl
    rcases lt_or_gt_of_ne hl with h | h
    · rw [Nat.choose_eq_zero_of_lt (Fin.lt_def.mp h)]
      simp
    · have : (l : ℕ) - i ≠ 0 := by
        have := Fin.lt_def.mp h
        omega
      rw [zero_pow this]
      simp
  · simp

section AnalyticLocalSection

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

variable {Γ : Type} [Fintype Γ]

theorem fiber_weight_transform_estimate (v : marked_geometric_fiber) (T : Γ → Φ × Fin (r + 1) → ℤ) {ι : Type} (s : ι → Φ × Fin (r + 1))
    {scale_eq_1 : Type} (ψ : Γ → scale_eq_1) (g : scale_eq_1 → ι → ℤ) (hg : ∀ γ j, fiber_weight_transform v (T γ) (s j) = g (ψ γ) j)
    {τ H : ℝ} (h_loc_6163 : 0 ≤ τ)
    (hτ : ((Finset.univ.filter fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × Γ =>
        place_interpolation_coeff v T p.1 p.2 ≠ 0).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) * Fintype.card Γ))
    (hH : Real.log ((Finset.univ.image fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × Γ =>
        place_interpolation_coeff v T p.1 p.2).card) ≤ H) :
    Le (residue_pair_action v T) (weighted_observable_family 1 fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => fun j => p.2 (s j))
      (weighted_observable_family 1 ψ : Inv_100 w Γ) (2 * int_to_lex_product τ H) := by
  refine ⟨modular_pair_map_bijective v T, fun A X h_le_5470 => ?_⟩
  simp only [weighted_observable_identity, one_smul]
  exact ExtendedRiemannHypothesis_1.SignedPairingIdentities.PairingPermutations.finite_action_reindex (modular_pair_map_bijective v T)
    (fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => fun j => p.2 (s j)) ψ (place_interpolation_coeff v T)
    (fun e u x j => x j + ((u (s j) - g e j : ℤ) : ZMod (q (s j))))
    (fun e u x y hxy => funext fun j => by simpa using congrFun hxy j)
    (fun a d => by
      funext j
      simp only [residue_pair_action, residue_translate, place_interpolation_coeff, Pi.add_apply, Pi.sub_apply]
      rw [← hg]
      push_cast
      ring)
    0 _ (fun a d => Finset.mem_image_of_mem _ (Finset.mem_univ (a, d))) h_loc_6163 hτ hH A X h_le_5470

def fiber_support_bound (v : marked_geometric_fiber) (T : Γ → Φ × Fin (r + 1) → ℤ) (q q' : Φ × Fin (r + 1) → ℕ) [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] (τ H : ℝ) : Prop :=
  0 ≤ τ ∧
    ((Finset.univ.filter fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × Γ =>
        place_interpolation_coeff v T p.1 p.2 ≠ 0).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) * Fintype.card Γ) ∧
    Real.log ((Finset.univ.image fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × Γ =>
        place_interpolation_coeff v T p.1 p.2).card) ≤ H

theorem initial_coordinate_factor_bound (v : marked_geometric_fiber) (T : Γ → Φ × Fin (r + 1) → ℤ) {Θ : ℕ → Type}
    (h : ∀ i, (Φ × Fin (r + 1) → ℤ) → Θ i) (g : ∀ i, Θ i → Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i} → ℤ)
    (hg : ∀ i x, restrict_initial_coordinates v i x = g i (h i x)) {τ H : ℝ} (hR : fiber_support_bound v T q q' τ H) :
    Le (residue_pair_action v T)
      (value_direct_sum_ge_log_card (fun i => weighted_observable_family 1 fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => restrict_residue_prefix i p.2) r)
      (value_direct_sum_ge_log_card (fun i => weighted_observable_family 1 fun γ => h i (T γ)) r : Inv_100 w Γ) (r * (2 * int_to_lex_product τ H)) := by
  have := shift_box_relation_comp (modular_pair_map_bijective v T) r fun i _ =>
    fiber_weight_transform_estimate (w := w) v T (fun j : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i} => (j.1, j.2.1))
      (fun γ => h i (T γ)) (g i) (fun γ j => by rw [← hg]; rfl) hR.1 hR.2.1 hR.2.2
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  exact this

theorem snd_projection_observable_bound (v : marked_geometric_fiber) (T : Γ → Φ × Fin (r + 1) → ℤ) (ρ₀ : ℝ≥0) {τ H : ℝ}
    (hR : fiber_support_bound v T q q' τ H) :
    Le (residue_pair_action v T) (weighted_observable_family ρ₀ fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => p.2)
      (weighted_observable_family ρ₀ T : Inv_100 w Γ) (ρ₀ * (2 * int_to_lex_product τ H)) := by
  have h1 := le_smul (fiber_weight_transform_estimate (w := w) v T (q := q) (q' := q') (fun j => j) T
    (fun e j => fiber_weight_transform v e j) (fun _ _ => rfl) hR.1 hR.2.1 hR.2.2) ρ₀
  have h2 := le_of_square_corner_bounds (action_bound_of_square_error h1 (zero_corner_bounds_of_eq (y' := weighted_observable_family ρ₀
    fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => p.2) fun X _ => by
      simp only [Inv_100.smul, weighted_observable_identity, one_smul]))
    (zero_corner_bounds_of_eq (y' := weighted_observable_family ρ₀ T) fun X _ => by simp only [Inv_100.smul, weighted_observable_identity, one_smul])
  simpa using h2

omit [Fintype Φ] [DecidableEq Φ] [∀ α, NeZero (q' α)] in
theorem restrict_initial_lift_eq (i : ℕ) (A B : ∀ α, ZMod (q α)) :
    restrict_residue_prefix i A = restrict_residue_prefix i B ↔ restrict_initial_coordinates (some 0) i (lift A) = restrict_initial_coordinates (some 0) i (lift B) := by
  have e : ∀ C : ∀ α, ZMod (q α), restrict_initial_coordinates (some 0) i (lift C) = fun j => ((C (j.1, j.2.1)).val : ℤ) := by
    intro C
    funext j
    change exists_unique_power_series_lift (0 : ℤ) (fun l => lift C (j.1, l)) j.2 = _
    rw [power_series_lift_zero]
    rfl
  rw [e, e]
  constructor
  · intro hAB
    funext j
    have : A (j.1, j.2.1) = B (j.1, j.2.1) := congrFun hAB j
    rw [this]
  · intro hAB
    funext j
    have := congrFun hAB j
    exact ZMod.val_injective _ (by exact_mod_cast this)

theorem initial_coordinate_factorization (v : marked_geometric_fiber) (ρ₀ : ℝ≥0) (Y : Inv_100 w (∀ α, ZMod (q α))) (T : Γ → Φ × Fin (r + 1) → ℤ)
    {Θ : ℕ → Type} (h : ∀ i, (Φ × Fin (r + 1) → ℤ) → Θ i)
    (g : ∀ i, Θ i → Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i} → ℤ) (hg : ∀ i x, restrict_initial_coordinates v i x = g i (h i x))
    {τ H : ℝ} (hR : fiber_support_bound v T q q' τ H) :
    Le (residue_pair_action v T) (invariant_siegel_product (q' := q') v ρ₀ Y)
      (add (value_direct_sum_ge_log_card (fun i => weighted_observable_family 1 fun γ => h i (T γ)) r) (weighted_observable_family ρ₀ T) : Inv_100 w Γ)
      ((r + ρ₀) * (2 * int_to_lex_product τ H)) := by
  have height_bihomogeneous_le : ∀ i, SquareCornerBounds (w := w)
      (weighted_observable_family 1 fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => restrict_residue_prefix i p.2)
      (weighted_observable_family 1 fun p => restrict_initial_coordinates (some 0) i (lift p.2)) 0 := fun i => zero_corner_bounds_of_eq fun X _ => by
    simp only [weighted_observable_identity]
    rw [valuation_matrix_eq_of_same_fibers X _ _ fun a a' => restrict_initial_lift_eq i a.2 a'.2]
  have hC := valuation_sub_mul_lt_of_close (square_corner_direct_sum height_bihomogeneous_le r)
    (square_corner_bounds_symm_1 (square_corner_bounds_of_fiber r (some 0) fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => lift p.2))
  rw [add_zero] at hC
  have coefficient_norm_4 := SquareCornerBounds.add (zero_corner_bounds_of_eq (y := lift_modular_siegel_family (q' := q') v Y) fun _ _ => rfl)
    (SquareCornerBounds.add hC (zero_corner_bounds_of_eq (y := weighted_observable_family ρ₀ fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => p.2)
      fun _ _ => rfl))
  have hL2 : SquareCornerBounds (add (lift_modular_siegel_family (q' := q') v Y) (add (invariant_family_of_fiber r (some 0)
      fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => lift p.2) (weighted_observable_family ρ₀ fun p => p.2)))
      (invariant_siegel_product v ρ₀ Y) 0 := zero_corner_bounds_of_eq fun X _ => by
    simp only [add, Inv_100.combine_siegel_families, lift_modular_siegel_family, Inv_100.exi_108, exists_valuation_adapted_coordinates, invariant_siegel_product, siegel_family_statistic, invariant_family_of_fiber, weighted_character, weighted_observable_identity]
    congr 2
    refine congrArg _ (funext fun i => ?_)
    exact valuation_matrix_eq_of_same_fibers X _ _ fun a a' => (restrict_initial_lift_eq i a.2 a'.2).symm
  have h_le_389 : SquareCornerBounds (add (exists_bounded_local_ideal_expansion : Inv_100 w Γ) (add (value_direct_sum_ge_log_card (fun i => weighted_observable_family 1 fun γ => h i (T γ)) r) (weighted_observable_family ρ₀ T)))
      (add (value_direct_sum_ge_log_card (fun i => weighted_observable_family 1 fun γ => h i (T γ)) r) (weighted_observable_family ρ₀ T)) 0 :=
    zero_corner_bounds_of_eq fun X _ => by simp [add, Inv_100.combine_siegel_families, exists_bounded_local_ideal_expansion]
  have hle := lintegral_le_of_exceptional_set (marked_fiber_family_le v T Y) (lintegral_le_of_exceptional_set (initial_coordinate_factor_bound v T h g hg hR) (snd_projection_observable_bound v T ρ₀ hR))
  have := le_of_square_corner_bounds (action_bound_of_square_error hle (valuation_sub_mul_lt_of_close coefficient_norm_4 hL2)) h_le_389
  exact family_le_mono this (le_of_eq (by ring))

end AnalyticLocalSection

end ExtendedRiemannHypothesis_1.complex_period_condition.ResidueMeasure_16
