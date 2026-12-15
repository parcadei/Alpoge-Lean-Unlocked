module

public import P.BoundedWeightedFamilyEstimate_M60266
public import P.SeparatedScaleBounds_M23067
public import P.ExistsPositivePairingFamily_M24057
public import P.ConeSumLeAdd_M07095

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Base.FiniteEnumeration_14

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

section Classes

variable {Γ β : Type} [Fintype Γ]

def fiber_finset (f : Γ → β) (x : Γ) : Finset Γ :=
  @Finset.filter Γ (fun y => f y = f x) (fun _ => Classical.propDecidable _) Finset.univ

theorem fiber_eq_iff_value_eq (f : Γ → β) (a b : Γ) : fiber_finset f a = fiber_finset f b ↔ f a = f b := by
  constructor
  · intro h
    have ha : a ∈ fiber_finset f a := by simp [fiber_finset]
    rw [h] at ha
    simpa [fiber_finset] using ha
  · intro h
    ext y
    simp [fiber_finset, h]

end Classes

variable {w : com_125.FlatUltrafilterModel}

theorem valuation_comp {Γ β : Type} [Fintype Γ] (f : Γ → β) (X : characteristic_locus → Γ) :
    witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => fiber_finset f (X o)) = witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => f (X o)) := by
  have hk : Setoid.ker (fun o => fiber_finset f (X o)) = Setoid.ker (fun o => f (X o)) :=
    Setoid.ext fun a b => fiber_eq_iff_value_eq f (X a) (X b)
  unfold witt_lift_matrix_condition
  rw [hk]

theorem norm_finset_sum_le_1 {Y : Type} [MetricSpace Y] [MetricCone Y] [Had_100 Y] {κ : Type} (s : Finset κ)
    (u : κ → Y) : isi_100 (prime_power_fiber_scaling_finset_sum s u) ≤ ∑ i ∈ s, isi_100 (u i) := by
  unfold prime_power_fiber_scaling_finset_sum
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (com_125.FinitePrimeSets_1.cone_sum_le_add _ _).trans (add_le_add le_rfl ih)

theorem gauge_valuation_le {Θ : Type} {Z : characteristic_locus → Θ} (int_109 : Loc Z) {σ : ℝ} (hσ : 0 ≤ σ) (hH : H Z ≤ σ ^ 2) :
    isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) ≤ σ := by
  have h2 := local_value_sq_eq (W := w.A.toNormalizedMeasureAction) int_109
  have h0 : 0 ≤ isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) := by
    show 0 ≤ dist _ _
    exact dist_nonneg
  nlinarith

section valued_subfield_condition_3

variable {Γ Φ : Type} [Fintype Γ] {m : ℕ}

def orbit_neighbors (v : marked_geometric_fiber) (T : Γ → Φ × Fin (m + 1) → ℤ) (i : ℕ) : Γ → Finset Γ :=
  fiber_finset fun x => restrict_initial_coordinates v i (T x)

theorem restrict_initial_congr (v : marked_geometric_fiber) {i j : ℕ} (hij : i ≤ j) {x y : Φ × Fin (m + 1) → ℤ}
    (h : restrict_initial_coordinates v j x = restrict_initial_coordinates v j y) : restrict_initial_coordinates v i x = restrict_initial_coordinates v i y := by
  funext p
  exact congrFun h (p.1, ⟨p.2.1, le_trans p.2.2 hij⟩)

theorem loc_coordinate (v : marked_geometric_fiber) (T : Γ → Φ × Fin (m + 1) → ℤ) (i : ℕ) {X : characteristic_locus → Γ} (hX : Loc X) :
    Loc fun o => orbit_neighbors v T i (X o) := by
  obtain ⟨I, hI⟩ := hX
  refine ⟨I, fun x y hxy => ?_⟩
  show orbit_neighbors v T i (X x) = orbit_neighbors v T i (X y)
  rw [hI hxy]

theorem entropy_le_sq (v : marked_geometric_fiber) (T : Γ → Φ × Fin (m + 1) → ℤ) (i : ℕ) {σ : ℝ}
    (hH : Real.log (Fintype.card Γ) ≤ σ ^ 2) (X : characteristic_locus → Γ) (hX : siegel_uniformization_1 X) :
    H (fun o => orbit_neighbors v T i (X o)) ≤ σ ^ 2 := by
  have h1 : H (fun o => orbit_neighbors v T i (X o)) ≤ H X :=
    entropy_le_of_observable hX.1 fun ω ω' h => by simp only [h]
  rw [siegel_uniformization_1.H hX] at h1
  exact h1.trans hH

def compact_analytic_limit (v : marked_geometric_fiber) (T : Γ → Φ × Fin (m + 1) → ℤ) : ℕ → Inv_100 w Γ
  | 0 => FiniteIndexData.exists_bounded_local_ideal_expansion
  | k + 1 => square_corner_bounds_map 1 (orbit_neighbors v T k) (compact_analytic_limit v T k)

theorem uniform_coordinate_estimate_1 (v : marked_geometric_fiber) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : characteristic_locus → Γ) (hX : siegel_uniformization_1 X) (k : ℕ) :
    (compact_analytic_limit (w := w) v T k).Y X =
      prime_power_fiber_scaling_finset_sum (Finset.range k) fun i => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => orbit_neighbors v T i (X o) := by
  obtain ⟨𝒦, h_loc_5357, hmem⟩ := ExtendedRiemannHypothesis_1.complex_period_condition.FiniteMeasureIntegration.exists_positive_pairing_family (w := w) X hX (orbit_neighbors v T) (by
    intro i j hij a b hab
    simp only [orbit_neighbors, fiber_eq_iff_value_eq] at hab ⊢
    exact restrict_initial_congr v hij hab)
  induction k with
  | zero =>
    show (0 : w.A.M.F) = _
    rw [Finset.range_zero, PrimeAverages.sum_character_empty]
  | succ k ih =>
    rw [PrimeAverages.character_sum_range_succ h_loc_5357 (fun i _ => hmem i), ← ih]
    show (compact_analytic_limit (w := w) v T k).Y X ⊞₂ (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => orbit_neighbors v T k (X o)) = _
    rw [one_smul]

theorem invariant_family_fiber_apply (v : marked_geometric_fiber) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : characteristic_locus → Γ) :
    (invariant_family_of_fiber (w := w) m v T).Y X =
      prime_power_fiber_scaling_finset_sum (Finset.range m) fun i => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => orbit_neighbors v T i (X o) := by
  show weighted_character (w := w) v T X = _
  unfold weighted_character
  congr 1
  funext i
  exact (valuation_comp (w := w) (fun x => restrict_initial_coordinates v i (T x)) X).symm

theorem separated_scale_coordinate_bound {S S₁ δ σ : ℝ} (hr : SeparatedScaleBounds S S₁ δ) (v : marked_geometric_fiber) (T : Γ → Φ × Fin (m + 1) → ℤ)
    (hσ : 1 ≤ σ) (h_loc_6297 : σ ≤ S₁) (hH : Real.log (Fintype.card Γ) ≤ σ ^ 2) {a b : ℝ}
    (ha : a = 20 * σ * (1 + Real.log (σ / δ)) + 1) (hb : b = S₁ ^ 6 * Real.log S) (ha0 : 0 ≤ a)
    (analytic_polynomial_condition_of_special_linear : 0 ≤ b) (k : ℕ) (hk : k * a ≤ S₁) (residue_matrix_finset_property : k * b ≤ S / 10 ^ 9) :
    cartier_image_condition (compact_analytic_limit (w := w) v T k) (k * a) (k * b) (k * (3 * δ)) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    intro X _
    exact ⟨0, IsRat.exists_bounded_local_ideal_expansion w.exists_bihomogeneous_coordinates, by simp [compact_analytic_limit, FiniteIndexData.exists_bounded_local_ideal_expansion]⟩
  | succ k ih =>
    have hk' : (k : ℝ) * a ≤ S₁ := le_trans (by push_cast at hk ⊢; nlinarith) hk
    have h_le_1138 : (k : ℝ) * b ≤ S / 10 ^ 9 := le_trans (by push_cast at residue_matrix_finset_property ⊢; nlinarith) residue_matrix_finset_property
    have h1 : ((1 : ℝ≥0) : ℝ) ≤ S₁ := by
      have := hr.power_lower_bound
      simp only [NNReal.coe_one]
      linarith
    have step := entropy_bound_of_separated_scales hr 1 h1 (orbit_neighbors v T k) hσ h_loc_6297 (entropy_le_sq v T k hH) hk' h_le_1138 (ih hk' h_le_1138)
    refine cartier_image_condition_mono step (le_of_eq ?_) (le_of_eq ?_) (le_of_eq ?_)
    · rw [ha]; push_cast; ring
    · rw [hb]; push_cast; ring
    · push_cast; ring

theorem exists_uniform_fiber_constant : ∃ C : ℝ, 1 ≤ C ∧ ∀ (w : com_125.FlatUltrafilterModel) {Γ Φ : Type} [Fintype Γ] {m : ℕ} {S S₁ δ : ℝ},
    SeparatedScaleBounds S S₁ δ → ∀ (v : marked_geometric_fiber) (T : Γ → Φ × Fin (m + 1) → ℤ) (σ : ℝ), 1 ≤ σ → σ ≤ S₁ →
    Real.log (Fintype.card Γ) ≤ σ ^ 2 →
    C * (m + 1) * σ * (1 + Real.log (σ / δ)) ≤ S₁ →
    C * (m + 1) * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9 →
    cartier_image_condition (invariant_family_of_fiber (w := w) m v T) (C * (m + 1) * σ * (1 + Real.log (σ / δ)))
            (C * (m + 1) * S₁ ^ 6 * Real.log S) (C * (m + 1) * δ) ∧
      specialized_height_data (invariant_family_of_fiber (w := w) m v T) ≤ m * σ := by
  refine ⟨21, by norm_num, ?_⟩
  intro w Γ Φ _ m S S₁ δ hr v T σ hσ h_loc_6297 hH hR hD
  have hS₁ := hr.power_lower_bound
  have prime_bound_le : 0 < δ := lt_of_lt_of_le (one_div_pos.mpr (by linarith)) hr.inv_scale_le
  have hL : 0 ≤ Real.log (σ / δ) :=
    Real.log_nonneg ((one_le_div prime_bound_le).mpr (le_trans hr.inv_le_one_1 hσ))
  have h_le_6265 : 0 ≤ Real.log S := Real.log_nonneg (by linarith [hr.bound_refl])
  have analytic_polynomial_condition_of_special_linear : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) h_le_6265
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hA : 20 * σ * (1 + Real.log (σ / δ)) + 1 ≤ 21 * σ * (1 + Real.log (σ / δ)) := by nlinarith
  have ha0 : 0 ≤ 20 * σ * (1 + Real.log (σ / δ)) + 1 := by positivity
  have parabolic_automorphism_of_scale : (m : ℝ) * (20 * σ * (1 + Real.log (σ / δ)) + 1) ≤ 21 * (m + 1) * σ * (1 + Real.log (σ / δ)) := by
    have h_ne_zero_861 : 0 ≤ 21 * σ * (1 + Real.log (σ / δ)) := by positivity
    nlinarith
  have hmb : (m : ℝ) * (S₁ ^ 6 * Real.log S) ≤ 21 * (m + 1) * S₁ ^ 6 * Real.log S := by nlinarith
  have hacc := separated_scale_coordinate_bound (w := w) hr v T hσ h_loc_6297 hH rfl rfl ha0 analytic_polynomial_condition_of_special_linear m (parabolic_automorphism_of_scale.trans hR) (hmb.trans hD)
  refine ⟨?_, ?_⟩
  · intro X hX
    rw [invariant_family_fiber_apply, ← uniform_coordinate_estimate_1 (w := w) v T X hX m]
    refine cartier_image_condition_mono hacc parabolic_automorphism_of_scale hmb ?_ X hX
    nlinarith
  · by_cases hex : ∃ X : characteristic_locus → Γ, siegel_uniformization_1 X
    · obtain ⟨X, hX⟩ := hex
      rw [siegel_value_eq_of_uniformization _ X hX, invariant_family_fiber_apply]
      calc isi_100 (prime_power_fiber_scaling_finset_sum (Finset.range m) fun i => witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => orbit_neighbors v T i (X o))
          ≤ ∑ i ∈ Finset.range m, isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => orbit_neighbors v T i (X o)) :=
            norm_finset_sum_le_1 _ _
        _ ≤ ∑ _i ∈ Finset.range m, σ := Finset.sum_le_sum fun i _ =>
            gauge_valuation_le (loc_coordinate v T i hX.1) (by linarith) (entropy_le_sq v T i hH X hX)
        _ = m * σ := by simp
    · unfold specialized_height_data
      rw [dif_neg hex]
      exact mul_nonneg hm0 (by linarith)

end valued_subfield_condition_3

end ExtendedRiemannHypothesis_1.Base.FiniteEnumeration_14
