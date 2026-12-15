module
public import P.SumEqZeroOfMomentsEqZero_M24467
public import P.ExistsPositivePairingFamily_M24057
public import P.SiegelUniformizationFstOfProd_M67785

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.FiniteMeasureSum_6

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel}

section Defs

variable {Γ : Type} [Fintype Γ]

open Classical in
def exi_113 {Θ : Type} (f : Γ → Θ) (a : Γ) : Finset Γ := Finset.univ.filter fun a' => f a' = f a

def weighted_observable_family {Θ : Type} (c : ℝ≥0) (f : Γ → Θ) : Inv_100 w Γ := square_corner_bounds_map c (exi_113 f) exists_bounded_local_ideal_expansion

def value_direct_sum_ge_log_card (t : ℕ → Inv_100 w Γ) : ℕ → Inv_100 w Γ
  | 0 => exists_bounded_local_ideal_expansion
  | n + 1 => add (value_direct_sum_ge_log_card t n) (t n)

private theorem fiber_label_eq_iff {Θ : Type} (f : Γ → Θ) (a b : Γ) : exi_113 f a = exi_113 f b ↔ f a = f b := by
  classical
  constructor
  · intro h
    have ha : a ∈ exi_113 f b := by
      rw [← h]
      simp [exi_113]
    simpa [exi_113] using ha
  · intro h
    ext x
    simp [exi_113, h]

private theorem valuation_matrix_congr_1 {Θ scale_eq_1 : Type} (Z : characteristic_locus → Θ) (Z' : characteristic_locus → scale_eq_1)
    (h : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') : witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z = witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z' :=
  valuation_matrix_eq_of_same_fibers (fun ω ω' e => (h ω ω').2 e) (fun ω ω' e => (h ω ω').1 e)

private theorem direct_sum_value_eq_sum {𝒦 : Set w.A.M.F} (h_loc_5357 : AdditivePairingCone 𝒦) (t : ℕ → Inv_100 w Γ) (X : characteristic_locus → Γ)
    (u : ℕ → w.A.M.F) (n : ℕ) (hu : ∀ i < n, (t i).Y X = u i ∧ u i ∈ 𝒦) :
    (value_direct_sum_ge_log_card t n).Y X = prime_power_fiber_scaling_finset_sum (Finset.range n) u := by
  induction n with
  | zero =>
    rw [Finset.range_zero, sum_character_empty]
    rfl
  | succ n ih =>
    have hmem : ∀ i ∈ insert n (Finset.range n), u i ∈ 𝒦 := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_range] at hi
      exact (hu i (by omega)).2
    rw [Finset.range_add_one, uniformized_polar_family_bound h_loc_5357 (by simp) hmem]
    show (value_direct_sum_ge_log_card t n).Y X ⊞₂ (t n).Y X = _
    rw [ih (fun i hi => hu i (by omega)), (hu n (by omega)).1, binary_sum_comm]

theorem weighted_observable_identity {Θ : Type} (c : ℝ≥0) (f : Γ → Θ) (X : characteristic_locus → Γ) :
    (weighted_observable_family (w := w) c f).Y X = c • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => f (X o)) := by
  show (0 : w.A.M.F) ⊞₂ c • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => exi_113 f (X o)) = _
  rw [zero_box_add_1, valuation_matrix_congr_1 (fun o => exi_113 f (X o)) (fun o => f (X o)) (fun ω ω' => fiber_label_eq_iff f _ _)]

theorem shift_box_relation_comp {Δ : Type} [Fintype Δ] {act : Γ → Δ → Γ} (hact : ∀ d, Function.Bijective fun a => act a d)
    {t : ℕ → Inv_100 w Γ} {y : ℕ → Inv_100 w Δ} {δ : ℕ → ℝ} (n : ℕ) (h : ∀ i < n, Le act (t i) (y i) (δ i)) :
    Le act (value_direct_sum_ge_log_card t n) (value_direct_sum_ge_log_card y n) (∑ i ∈ Finset.range n, δ i) := by
  induction n with
  | zero =>
    refine ⟨hact, fun A X _ => ?_⟩
    rw [Finset.range_zero, Finset.sum_empty]
    exact (dist_self _).le
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact lintegral_le_of_exceptional_set (ih fun i hi => h i (by omega)) (h n (by omega))

end Defs

section valued_subfield_condition_3

variable {Γ Φ : Type} [Fintype Γ]

private def shift_observable_index {m : ℕ} (v : marked_geometric_fiber) (i : ℕ) (x : Φ × Fin (m + 1) → ℤ) : Φ × Fin (m + 1) → ℤ :=
  fun p => if (p.2 : ℕ) ≤ i then fiber_transform v (fun l => x (p.1, l)) p.2 else 0

private theorem coordinate_eq_iff_restriction_eq {m : ℕ} (v : marked_geometric_fiber) (i : ℕ) (x y : Φ × Fin (m + 1) → ℤ) :
    shift_observable_index v i x = shift_observable_index v i y ↔ restrict_initial_coordinates v i x = restrict_initial_coordinates v i y := by
  constructor
  · intro h
    funext p
    have hp := congrFun h (p.1, p.2.1)
    simpa [shift_observable_index, p.2.2, restrict_initial_coordinates] using hp
  · intro h
    funext p
    by_cases hp : (p.2 : ℕ) ≤ i
    · have h' := congrFun h (p.1, ⟨p.2, hp⟩)
      simpa [shift_observable_index, hp, restrict_initial_coordinates] using h'
    · simp [shift_observable_index, hp]

private theorem coordinate_eq_of_later_eq {m : ℕ} (v : marked_geometric_fiber) {i j : ℕ} (hij : i ≤ j) {x y : Φ × Fin (m + 1) → ℤ}
    (h : shift_observable_index v j x = shift_observable_index v j y) : shift_observable_index v i x = shift_observable_index v i y := by
  funext p
  by_cases hp : (p.2 : ℕ) ≤ i
  · have h' := congrFun h p
    simpa [shift_observable_index, hp, hp.trans hij] using h'
  · simp [shift_observable_index, hp]

omit [Fintype Γ] in
private theorem restricted_transform_matrix_condition {m : ℕ} (v : marked_geometric_fiber) (i : ℕ) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : characteristic_locus → Γ) :
    witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => shift_observable_index v i (T (X o))) =
      witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => restrict_initial_coordinates v i (T (X o))) :=
  valuation_matrix_congr_1 _ _ fun _ _ => coordinate_eq_iff_restriction_eq v i _ _

theorem square_corner_bounds_of_fiber (m : ℕ) (v : marked_geometric_fiber) (T : Γ → Φ × Fin (m + 1) → ℤ) :
    SquareCornerBounds (invariant_family_of_fiber (w := w) m v T) (value_direct_sum_ge_log_card (fun i => weighted_observable_family 1 fun a => restrict_initial_coordinates v i (T a)) m) 0 := by
  intro X hX
  obtain ⟨𝒦, h_loc_5357, hmem⟩ := ExtendedRiemannHypothesis_1.complex_period_condition.FiniteMeasureIntegration.exists_positive_pairing_family (w := w) X hX (fun i a => shift_observable_index v i (T a))
    (fun i j hij a b h => coordinate_eq_of_later_eq v hij h)
  have hF : ∀ i, witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => restrict_initial_coordinates v i (T (X o))) ∈ 𝒦 := fun i => by
    rw [← restricted_transform_matrix_condition]
    exact hmem i
  have h1 : (invariant_family_of_fiber (w := w) m v T).Y X =
      prime_power_fiber_scaling_finset_sum (Finset.range m) fun i => witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => restrict_initial_coordinates v i (T (X o))) := rfl
  rw [h1, direct_sum_value_eq_sum h_loc_5357 _ X _ m fun i _ => ⟨by simp only [weighted_observable_identity, one_smul], hF i⟩]
  exact (dist_self _).le

theorem square_corner_family_bounds {k m : ℕ} (global_bound_of_local_estimates_1 : k ≤ m) (s : ℤ) (T : Γ → Φ × Fin (k + 1) → ℤ) :
    SquareCornerBounds (square_corner_bounds_map ((m - k : ℕ) : ℝ≥0) id (invariant_family_of_fiber (w := w) k (some s) T))
      (value_direct_sum_ge_log_card (fun i => if i < k then weighted_observable_family 1 (fun a => restrict_initial_coordinates (some s) i (T a)) else weighted_observable_family 1 id) m)
      0 := by
  intro X hX
  obtain ⟨𝒦, h_loc_5357, hmem⟩ := ExtendedRiemannHypothesis_1.complex_period_condition.FiniteMeasureIntegration.exists_positive_pairing_family (w := w) X hX
    (fun i a => if i < k then (Sum.inl (shift_observable_index (some s) i (T a)) : (Φ × Fin (k + 1) → ℤ) ⊕ Γ)
      else Sum.inr a)
    (fun i j hij a b h => by
      by_cases hj : j < k
      · have hi : i < k := by omega
        simp only [hj, hi, ite_true, Sum.inl.injEq] at h ⊢
        exact coordinate_eq_of_later_eq _ hij    h
      · simp only [hj, ite_false, Sum.inr.injEq] at h
        rw [h])
  have hF : ∀ i < k, witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => restrict_initial_coordinates (some s) i (T (X o))) ∈ 𝒦 := fun i hi => by
    have h' := hmem i
    simp only [hi, ite_true] at h'
    rwa [valuation_matrix_congr_1 (fun o => (Sum.inl (shift_observable_index (some s) i (T (X o))) : (Φ × Fin (k + 1) → ℤ) ⊕ Γ))
      (fun o => restrict_initial_coordinates (some s) i (T (X o)))
      (fun ω ω' => Sum.inl.inj_iff.trans (coordinate_eq_iff_restriction_eq _ _ _ _))] at h'
  have h_mem_53 : witt_lift_matrix_condition w.A.toNormalizedMeasureAction X ∈ 𝒦 := by
    have h' := hmem k
    simp only [lt_irrefl, ite_false] at h'
    rwa [valuation_matrix_congr_1 (fun o => (Sum.inr (X o) : (Φ × Fin (k + 1) → ℤ) ⊕ Γ)) X
      (fun ω ω' => Sum.inr.inj_iff)] at h'
  set p : ℕ → w.A.M.F := fun i => witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => restrict_initial_coordinates (some s) i (T (X o))) with hp
  set u : ℕ → w.A.M.F := fun i => if i < k then p i else witt_lift_matrix_condition w.A.toNormalizedMeasureAction X with hu
  have h_mem_763 : ∀ i, u i ∈ 𝒦 := fun i => by
    by_cases hi : i < k
    · simp only [hu, hi, ite_true]
      exact hF i hi
    · simp only [hu, hi, ite_false]
      exact h_mem_53
  have h1 : (square_corner_bounds_map ((m - k : ℕ) : ℝ≥0) id (invariant_family_of_fiber (w := w) k (some s) T)).Y X =
      prime_power_fiber_scaling_finset_sum (Finset.range k) p ⊞₂ ((m - k : ℕ) : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X := rfl
  have h2 := direct_sum_value_eq_sum h_loc_5357 (fun i => if i < k then weighted_observable_family 1 (fun a => restrict_initial_coordinates (some s) i (T a))
      else weighted_observable_family 1 id) X u m fun i _ => ⟨by
        by_cases hi : i < k
        · simp only [hu, hp, hi, ite_true, weighted_observable_identity, one_smul]
        · simp only [hu, hi, ite_false, weighted_observable_identity, one_smul]
          rfl, h_mem_763 i⟩
  have hsplit : Finset.range m = Finset.range k ∪ Finset.Ico k m := by
    ext i
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range k) (Finset.Ico k m) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2
    omega
  have e1 : prime_power_fiber_scaling_finset_sum (Finset.range k) u = prime_power_fiber_scaling_finset_sum (Finset.range k) p := finset_sum_character_congr_1 fun i hi => by
    have hi' : i < k := Finset.mem_range.1 hi
    simp only [hu, hi', ite_true]
  have e2 : prime_power_fiber_scaling_finset_sum (Finset.Ico k m) u = prime_power_fiber_scaling_finset_sum (Finset.Ico k m) fun _ => witt_lift_matrix_condition w.A.toNormalizedMeasureAction X :=
    finset_sum_character_congr_1 fun i hi => by
      have hi' : ¬ i < k := by
        simp only [Finset.mem_Ico] at hi
        omega
      simp only [hu, hi', ite_false]
  rw [h1, h2, hsplit, AdditivePairingCone.disjoint_union_character h_loc_5357 hdisj fun i _ => h_mem_763 i, e1, e2, sum_character_const, Nat.card_Ico]
  exact (dist_self _).le

theorem square_corner_bounds_fiber {k m : ℕ} (global_bound_of_local_estimates_1 : k ≤ m) (T : Γ → Φ × Fin (k + 1) → ℤ) :
    SquareCornerBounds (square_corner_bounds_map 0 id (invariant_family_of_fiber (w := w) k none T))
      (value_direct_sum_ge_log_card (fun i => if i + k < m then exists_bounded_local_ideal_expansion else weighted_observable_family 1 fun a => restrict_initial_coordinates none (i + k - m) (T a)) m)
      0 := by
  intro X hX
  obtain ⟨𝒦, h_loc_5357, hmem⟩ := ExtendedRiemannHypothesis_1.complex_period_condition.FiniteMeasureIntegration.exists_positive_pairing_family (w := w) X hX (fun i a => shift_observable_index none i (T a))
    (fun i j hij a b h => coordinate_eq_of_later_eq none hij h)
  set p : ℕ → w.A.M.F := fun i => witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => restrict_initial_coordinates none i (T (X o))) with hp
  have hF : ∀ i, p i ∈ 𝒦 := fun i => by
    simp only [hp]
    rw [← restricted_transform_matrix_condition]
    exact hmem i
  set u : ℕ → w.A.M.F := fun i => if i + k < m then 0 else p (i + k - m) with hu
  have h_mem_763 : ∀ i, u i ∈ 𝒦 := fun i => by
    by_cases hi : i + k < m
    · simp only [hu, hi, ite_true]
      exact AdditivePairingCone.zero h_loc_5357
    · simp only [hu, hi, ite_false]
      exact hF _
  have h1 : (square_corner_bounds_map 0 id (invariant_family_of_fiber (w := w) k none T)).Y X =
      prime_power_fiber_scaling_finset_sum (Finset.range k) p ⊞₂ (0 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X := rfl
  have h2 := direct_sum_value_eq_sum h_loc_5357 (fun i => if i + k < m then exists_bounded_local_ideal_expansion else weighted_observable_family 1 fun a => restrict_initial_coordinates none (i + k - m) (T a))
      X u m fun i _ => ⟨by
        by_cases hi : i + k < m
        · simp only [hu, hi, ite_true]
          rfl
        · simp only [hu, hp, hi, ite_false, weighted_observable_identity, one_smul], h_mem_763 i⟩
  rw [h1, h2, MetricCone.nnreal_zero_smul, box_zero_eq_top]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le global_bound_of_local_estimates_1
  have h3 : prime_power_fiber_scaling_finset_sum (Finset.range (k + d)) u = prime_power_fiber_scaling_finset_sum (Finset.range k) p := by
    refine AdditivePairingCone.sum_character_congr h_loc_5357 (fun i _ => h_mem_763 i) (fun i _ => hF i) fun z _ => ?_
    rw [show k + d = d + k from Nat.add_comm k d, Finset.sum_range_add,
      Finset.sum_eq_zero fun i hi => by
        rw [Finset.mem_range] at hi
        simp only [hu, show i + k < k + d by omega, ite_true, bilinear_form_zero_right], zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hu, show ¬ (d + j + k < k + d) by omega, ite_false, show d + j + k - (k + d) = j by omega]
  rw [h3]
  exact (dist_self _).le

end valued_subfield_condition_3

end ExtendedRiemannHypothesis_1.SignedPairingIdentities.FiniteMeasureSum_6
