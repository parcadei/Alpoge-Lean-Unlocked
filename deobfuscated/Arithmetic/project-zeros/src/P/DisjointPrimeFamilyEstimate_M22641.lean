module
public import P.RestrictionConditionOfMeasurable_M42304
public import P.PairingNonnegOfSpecialization_M73814
public import P.RecursiveWeightEstimate_M51404

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.ArithmeticMatrixMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Ari_102.weighted_atlas_transform ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n r : ℕ}
  {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)}

theorem disjoint_prime_family_estimate (hW : com_125.pri_102) (int_109 : siegel_uniformization_1 Z) {ι : Type} (l : List ι) (hl : l.Nodup) {U : ι → Set ℝ}
    (hU : ∀ k ∈ l, IsOpen (U k)) (hUI : ∀ k ∈ l, U k ⊆ ima_100 p)
    (pairwise_disjoint_1 : ∀ k ∈ l, ∀ k' ∈ l, k ≠ k' → Disjoint (U k) (U k'))
    {d : ι → Fin (r + 1) → ℕ → ℝ≥0} (hd : ∀ k ∈ l, coefficient_level_condition n (d k))
    (hgd : ∀ k ∈ l, sign_order_weight_condition p (recursive_weight_bound (U k)) (eq_zero_of_forall_lie_eq_zero (d k) (U k))) {v : ℤ} {τ : ι → scalar_extension_condition_1 p W.M}
    (hτ : ∀ k ∈ l, FixedResidueParameters S n (U k) Z v (d k) (τ k)) {w : scalar_extension_condition_1 p W.M} (hw : w.transcendental_parameter_condition) :
    (l.map fun k => matrix_family_bilinear_form (τ k) w).sum ≤ TranscendentalParameter.estimate_of_single_depth_weight (marked_geometric_fiber.field_range_le_of_ratios_generate p (some v)) (optional_residue_weight S n (sign_order_data_of_list l d U) Z (some v)) w := by
  induction l with
  | nil =>
    have h0 : sign_order_condition_1 n (sign_order_data_of_list ([] : List ι) d U) := sign_order_data_of_list_spec (p := p) [] (by simp) (by simp) (by simp)
    have hz : optional_residue_weight S n (sign_order_data_of_list ([] : List ι) d U) Z (some v) = 0 := by
      have h := optional_residue_weight_smul S h0 0 int_109 (some v)
      have e : (0 : ℝ≥0) • sign_order_data_of_list ([] : List ι) d U = sign_order_data_of_list ([] : List ι) d U := by simp [sign_order_data_of_list]
      rw [e] at h
      simpa using h
    rw [hz, TranscendentalParameter.estimate_zero]
    simp
  | cons a l ih =>
    have dependent_of_height_axioms : a ∉ l := (List.nodup_cons.mp hl).1
    have hl' : l.Nodup := (List.nodup_cons.mp hl).2
    have parabolic_automorphism_of_scale : a ∈ a :: l := List.mem_cons_self ..
    have hsub : ∀ k ∈ l, k ∈ a :: l := fun k hk => List.mem_cons_of_mem a hk
    have h_le_4924 : sign_order_condition_1 n (eq_zero_of_forall_lie_eq_zero (d a) (U a)) := restriction_condition_of_measurable (hd a parabolic_automorphism_of_scale) (hU a parabolic_automorphism_of_scale).measurableSet (hUI a parabolic_automorphism_of_scale)
    have h_iff_20 : sign_order_condition_1 n (sign_order_data_of_list l d U) := sign_order_data_of_list_spec l (fun k hk => hd k (hsub k hk))
      (fun k hk => (hU k (hsub k hk)).measurableSet) (fun k hk => hUI k (hsub k hk))
    have hsum : sign_order_data_of_list (a :: l) d U = eq_zero_of_forall_lie_eq_zero (d a) (U a) + sign_order_data_of_list l d U := by simp [sign_order_data_of_list]
    have height_bound_scaled_monomial : optional_residue_weight S n (sign_order_data_of_list (a :: l) d U) Z (some v) =
        optional_residue_weight S n (sign_order_data_of_list l d U) Z (some v) ⊞₂ theta_signed_value S n (eq_zero_of_forall_lie_eq_zero (d a) (U a)) Z v := by
      rw [hsum, optional_residue_weight_add_1 S h_le_4924 h_iff_20 int_109, binary_sum_comm]
      rfl
    have h_loc_3952 : matrix_family_bilinear_form (optional_residue_weight S n (sign_order_data_of_list l d U) Z (some v)) (theta_signed_value S n (eq_zero_of_forall_lie_eq_zero (d a) (U a)) Z v) = 0 := by
      have h1 := pairing_residue_weights S h_iff_20 h_le_4924 int_109 (some v)
      rw [show theta_signed_value S n (eq_zero_of_forall_lie_eq_zero (d a) (U a)) Z v = optional_residue_weight S n (eq_zero_of_forall_lie_eq_zero (d a) (U a)) Z (some v) from rfl, h1,
        sign_order_distance_bound l (fun k hk => hd k (hsub k hk)) (fun k hk => (hU k (hsub k hk)).measurableSet)
          (fun k hk => hUI k (hsub k hk)) h_le_4924]
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      exact residue_distance_zero (pairwise_disjoint_1 k (hsub k hk) a parabolic_automorphism_of_scale fun h => dependent_of_height_axioms (h ▸ hk)) _ _
    have hpos : 0 ≤ matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (optional_residue_weight S n (sign_order_data_of_list l d U) Z (some v))) (τ a) :=
      (hτ a parabolic_automorphism_of_scale).pos _ ((bounded_optional_residue_weight S h_iff_20 int_109 (some v)).parameter_condition_of_local int_109.1)
    have h_mem_2089 := recursive_weight_estimate S hW (hU a parabolic_automorphism_of_scale) (hUI a parabolic_automorphism_of_scale) int_109 (hd a parabolic_automorphism_of_scale) (hgd a parabolic_automorphism_of_scale) (hτ a parabolic_automorphism_of_scale) hw
      (z₀ := optional_residue_weight S n (sign_order_data_of_list l d U) Z (some v)) (by rw [h_loc_3952]; exact hpos)
    have ih' := ih hl' (fun k hk => hU k (hsub k hk)) (fun k hk => hUI k (hsub k hk))
      (fun k hk k' hk' => pairwise_disjoint_1 k (hsub k hk) k' (hsub k' hk')) (fun k hk => hd k (hsub k hk))
      (fun k hk => hgd k (hsub k hk)) (fun k hk => hτ k (hsub k hk))
    rw [List.map_cons, List.sum_cons, height_bound_scaled_monomial]
    linarith

theorem disjoint_prime_family_uniform_bound (hW : com_125.pri_102) (int_109 : siegel_uniformization_1 Z) {ι : Type} (l : List ι) (hl : l.Nodup) {U : ι → Set ℝ}
    (hU : ∀ k ∈ l, IsOpen (U k)) (hUI : ∀ k ∈ l, U k ⊆ ima_100 p)
    (pairwise_disjoint_1 : ∀ k ∈ l, ∀ k' ∈ l, k ≠ k' → Disjoint (U k) (U k'))
    {d : ι → Fin (r + 1) → ℕ → ℝ≥0} (hd : ∀ k ∈ l, coefficient_level_condition n (d k)) (hfd : ∀ k ∈ l, denominator_growth_condition p (eq_zero_of_forall_lie_eq_zero (d k) (U k)))
    (hgd : ∀ k ∈ l, sign_order_weight_condition p (recursive_weight_bound (U k)) (eq_zero_of_forall_lie_eq_zero (d k) (U k))) {v : ℤ} {τ : ι → scalar_extension_condition_1 p W.M}
    (hτ : ∀ k ∈ l, FixedResidueParameters S n (U k) Z v (d k) (τ k)) {w : scalar_extension_condition_1 p W.M} (hw : w.transcendental_parameter_condition) :
    (l.map fun k => matrix_family_bilinear_form (τ k) w).sum ≤ TranscendentalParameter.estimate_of_single_depth_weight (marked_geometric_fiber.field_range_le_of_ratios_generate p none) (optional_residue_weight S n (sign_order_data_of_list l d U) Z none) w := by
  induction l with
  | nil =>
    have h0 : sign_order_condition_1 n (sign_order_data_of_list ([] : List ι) d U) := sign_order_data_of_list_spec (p := p) [] (by simp) (by simp) (by simp)
    have hz : optional_residue_weight S n (sign_order_data_of_list ([] : List ι) d U) Z none = 0 := by
      have h := optional_residue_weight_smul S h0 0 int_109 none
      have e : (0 : ℝ≥0) • sign_order_data_of_list ([] : List ι) d U = sign_order_data_of_list ([] : List ι) d U := by simp [sign_order_data_of_list]
      rw [e] at h
      simpa using h
    rw [hz, TranscendentalParameter.estimate_zero]
    simp
  | cons a l ih =>
    have dependent_of_height_axioms : a ∉ l := (List.nodup_cons.mp hl).1
    have hl' : l.Nodup := (List.nodup_cons.mp hl).2
    have parabolic_automorphism_of_scale : a ∈ a :: l := List.mem_cons_self ..
    have hsub : ∀ k ∈ l, k ∈ a :: l := fun k hk => List.mem_cons_of_mem a hk
    have h_le_4924 : sign_order_condition_1 n (eq_zero_of_forall_lie_eq_zero (d a) (U a)) := restriction_condition_of_measurable (hd a parabolic_automorphism_of_scale) (hU a parabolic_automorphism_of_scale).measurableSet (hUI a parabolic_automorphism_of_scale)
    have h_iff_20 : sign_order_condition_1 n (sign_order_data_of_list l d U) := sign_order_data_of_list_spec l (fun k hk => hd k (hsub k hk))
      (fun k hk => (hU k (hsub k hk)).measurableSet) (fun k hk => hUI k (hsub k hk))
    have hsum : sign_order_data_of_list (a :: l) d U = eq_zero_of_forall_lie_eq_zero (d a) (U a) + sign_order_data_of_list l d U := by simp [sign_order_data_of_list]
    have height_bound_scaled_monomial : optional_residue_weight S n (sign_order_data_of_list (a :: l) d U) Z none =
        optional_residue_weight S n (sign_order_data_of_list l d U) Z none ⊞₂ signed_theta_value S n (eq_zero_of_forall_lie_eq_zero (d a) (U a)) Z := by
      rw [hsum, optional_residue_weight_add_1 S h_le_4924 h_iff_20 int_109, binary_sum_comm]
      rfl
    have h_loc_3952 : matrix_family_bilinear_form (optional_residue_weight S n (sign_order_data_of_list l d U) Z none) (signed_theta_value S n (eq_zero_of_forall_lie_eq_zero (d a) (U a)) Z) = 0 := by
      have h1 := pairing_residue_weights S h_iff_20 h_le_4924 int_109 none
      rw [show signed_theta_value S n (eq_zero_of_forall_lie_eq_zero (d a) (U a)) Z = optional_residue_weight S n (eq_zero_of_forall_lie_eq_zero (d a) (U a)) Z none from rfl, h1,
        sign_order_distance_bound l (fun k hk => hd k (hsub k hk)) (fun k hk => (hU k (hsub k hk)).measurableSet)
          (fun k hk => hUI k (hsub k hk)) h_le_4924]
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      exact residue_distance_zero (pairwise_disjoint_1 k (hsub k hk) a parabolic_automorphism_of_scale fun h => dependent_of_height_axioms (h ▸ hk)) _ _
    have hpos : 0 ≤ matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ (optional_residue_weight S n (sign_order_data_of_list l d U) Z none)) (τ a) :=
      (hτ a parabolic_automorphism_of_scale).pos _ ((bounded_optional_residue_weight S h_iff_20 int_109 none).parameter_condition_of_local int_109.1)
    have h_mem_2089 := coefficient_expansion_denominator_bound S hW (hU a parabolic_automorphism_of_scale) (hUI a parabolic_automorphism_of_scale) int_109 (hd a parabolic_automorphism_of_scale) (hfd a parabolic_automorphism_of_scale) (hgd a parabolic_automorphism_of_scale) (hτ a parabolic_automorphism_of_scale) hw
      (z₀ := optional_residue_weight S n (sign_order_data_of_list l d U) Z none) (by rw [h_loc_3952]; exact hpos)
    have ih' := ih hl' (fun k hk => hU k (hsub k hk)) (fun k hk => hUI k (hsub k hk))
      (fun k hk k' hk' => pairwise_disjoint_1 k (hsub k hk) k' (hsub k' hk')) (fun k hk => hd k (hsub k hk))
      (fun k hk => hfd k (hsub k hk)) (fun k hk => hgd k (hsub k hk)) (fun k hk => hτ k (hsub k hk))
    rw [List.map_cons, List.sum_cons, height_bound_scaled_monomial]
    have exists_ad_nilpotent_eigenvector_of_row_pairings : marked_geometric_fiber.field_range_le_of_ratios_generate p none = OnePoint.infty := rfl
    rw [exists_ad_nilpotent_eigenvector_of_row_pairings] at ih'
    rw [exists_ad_nilpotent_eigenvector_of_row_pairings]
    linarith

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.ArithmeticMatrixMeasure
