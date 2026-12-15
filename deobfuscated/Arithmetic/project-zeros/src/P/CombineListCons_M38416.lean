module
public import P.RestrictionConditionOfMeasurable_M42304
public import P.PairingNonnegOfSpecialization_M73814
public import P.ExistsIntegerFiltration_M42674
public import P.HomogeneousIdealVanishesSmul_M26364

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.ArithmeticMatrixMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Ari_102.weighted_atlas_transform ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n r : ℕ}
  {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)}

def combine_list {α : Type} (l : List α) (u : α → scalar_extension_condition_1 p W.M) : scalar_extension_condition_1 p W.M := (l.map u).foldr (· ⊞₂ ·) 0

private theorem combine_list_cons {α : Type} (a : α) (l : List α) (u : α → scalar_extension_condition_1 p W.M) :
    combine_list (a :: l) u = u a ⊞₂ combine_list l u := rfl

private theorem zero_fiber_value (s : OnePoint (padic_matrix_set_transform p)) : (0 : scalar_extension_condition_1 p W.M).exi_113 s = 0 := by
  simpa using TranscendentalParameter.polynomial_criterion_smul (0 : scalar_extension_condition_1 p W.M) s 0

private theorem zero_coefficient_bound : (0 : scalar_extension_condition_1 p W.M).transcendental_parameter_condition ∧ (0 : scalar_extension_condition_1 p W.M).coefficient_bound_of_algebraic_independence = 0 := by
  have h := TranscendentalParameter.differential_operator_smul (ξ := (0 : scalar_extension_condition_1 p W.M)) (a := 0)
  simp only [MetricCone.nnreal_zero_smul, ENNReal.coe_zero, zero_mul] at h
  exact ⟨by simp [TranscendentalParameter.transcendental_parameter_condition, h], by simp [TranscendentalParameter.coefficient_bound_of_algebraic_independence, h]⟩

private theorem combine_disjoint_open_list (int_109 : siegel_uniformization_1 Z) {ι : Type} {U : ι → Set ℝ} {c : ι → Fin (r + 1) → ℕ → ℝ≥0}
    {T : ι → scalar_extension_condition_1 p W.M} (l : List ι) (hl : l.Nodup) (hU : ∀ k ∈ l, IsOpen (U k))
    (hUI : ∀ k ∈ l, U k ⊆ ima_100 p) (pairwise_disjoint_1 : ∀ k ∈ l, ∀ k' ∈ l, k ≠ k' → Disjoint (U k) (U k'))
    (hc : ∀ k ∈ l, coefficient_level_condition n (c k)) (h_mem_2316 : ∀ k ∈ l, prime_sign_condition p (eq_zero_of_forall_lie_eq_zero (c k) (U k)))
    (hT : ∀ k ∈ l, FixedResidueParameters S n (U k) Z 0 (c k) (T k)) :
    (combine_list l T).transcendental_parameter_condition ∧ (combine_list l T).coefficient_bound_of_algebraic_independence ≤ (l.map fun k => (T k).coefficient_bound_of_algebraic_independence).sum ∧
      (∀ g : residue_coordinate_space, prime_power_lift_condition_reindex g Z = Z → TranscendentalParameter.hom (W.act.hom g) (W.ratio_multiplier_eq g Unit) (combine_list l T) = combine_list l T) ∧
      (∀ v : marked_geometric_fiber, (combine_list l T).exi_113 (marked_geometric_fiber.field_range_le_of_ratios_generate p v) = optional_residue_weight S n (sign_order_data_of_list l c U) Z v) ∧
      ∀ ξ : scalar_extension_condition_1 p W.M, (l.map fun k => matrix_family_bilinear_form ξ (T k)).sum ≤ matrix_family_bilinear_form ξ (combine_list l T) := by
  induction l with
  | nil =>
    obtain ⟨h_arg_2843, h0d⟩ := zero_coefficient_bound (p := p) (W := W)
    refine ⟨h_arg_2843, by simp [combine_list, h0d], fun g _ => Mri_100.order_transfer_zero _ _ _, fun v => ?_, fun ξ => ?_⟩
    · simp only [optional_residue_weight_formula S int_109 [] (by simp) (by simp) (by simp) v, List.map_nil, List.foldr_nil]
      exact zero_fiber_value _
    · simp [combine_list]
  | cons a l ih =>
    have ha : a ∈ a :: l := List.mem_cons_self ..
    have hsub : ∀ k ∈ l, k ∈ a :: l := fun k hk => List.mem_cons_of_mem a hk
    have hna : a ∉ l := (List.nodup_cons.1 hl).1
    have h_le_297 : ∀ k ∈ a :: l, MeasurableSet (U k) := fun k hk => (hU k hk).measurableSet
    obtain ⟨h_arg_10129, h_arg_1482, h_arg_12074, ihn, ihp⟩ := ih (List.nodup_cons.1 hl).2
      (fun k hk => hU k (hsub k hk)) (fun k hk => hUI k (hsub k hk))
      (fun k hk k' hk' => pairwise_disjoint_1 k (hsub k hk) k' (hsub k' hk')) (fun k hk => hc k (hsub k hk))
      (fun k hk => h_mem_2316 k (hsub k hk)) (fun k hk => hT k (hsub k hk))
    have h_le_4924 := hT a ha
    rw [combine_list_cons]
    refine ⟨h_le_4924.frobenius_scaling_of_admissible.box h_arg_10129, ?_, ?_, ?_, ?_⟩
    · have hb : (T a ⊞₂ combine_list l T).ideal_tuple_condition ≤ (T a).ideal_tuple_condition + (combine_list l T).ideal_tuple_condition := TranscendentalParameter.ideal_tuple_subadditive _ _
      have h1 : (T a ⊞₂ combine_list l T).coefficient_bound_of_algebraic_independence ≤ (T a).coefficient_bound_of_algebraic_independence + (combine_list l T).coefficient_bound_of_algebraic_independence := by
        unfold TranscendentalParameter.coefficient_bound_of_algebraic_independence
        rw [← ENNReal.toReal_add h_le_4924.frobenius_scaling_of_admissible h_arg_10129]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h_le_4924.frobenius_scaling_of_admissible, h_arg_10129⟩) hb
      simp only [List.map_cons, List.sum_cons]
      linarith
    · intro g hg
      have h_cont_63 : ∀ y : W.M.F, Fin_101.map_mem_cone_of_maps_generators (W.act.hom g) (W.ratio_multiplier_eq g Unit) y = g • y := fun y => rfl
      rw [com_125.PrimeMeasure_15.rank_bound_of_infinite_field, h_arg_12074 g hg]
      congr 1
      exact TranscendentalParameter.ext_of_fiber_eq _ _ fun t => by rw [TranscendentalParameter.hom_apply_fiber, h_cont_63]; exact h_le_4924.fix t g hg
    · intro v
      have h_loc_544 : sign_order_distance p n (eq_zero_of_forall_lie_eq_zero (c a) (U a)) (sign_order_data_of_list l c U) = 0 := by
        rw [sign_order_distance_bound_1 l (fun k hk => hc k (hsub k hk)) (fun k hk => h_le_297 k (hsub k hk))
          (fun k hk => hUI k (hsub k hk)) (restriction_condition_of_measurable (hc a ha) (h_le_297 a ha) (hUI a ha))]
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
        exact residue_distance_zero (pairwise_disjoint_1 a ha k (hsub k hk) fun e => hna (by subst e; exact hk)) _ _
      have house_nonneg_1 : 0 ≤ matrix_family_bilinear_form (T a) (combine_list l T) := by
        refine le_trans ?_ (ihp (T a))
        refine List.sum_nonneg fun x hx => ?_
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
        exact pairing_nonneg_of_specialization int_109.1 h_le_4924.fix (hT k (hsub k hk)).pos
      have period_pairing_add_left_1 := h_le_4924.fiber_weight_eq (h_mem_2316 a ha) v
      have h_exists_120 : matrix_family_bilinear_form ((T a).exi_113 (marked_geometric_fiber.field_range_le_of_ratios_generate p v)) ((combine_list l T).exi_113 (marked_geometric_fiber.field_range_le_of_ratios_generate p v)) ≤ matrix_family_bilinear_form (T a) (combine_list l T) := by
        rw [period_pairing_add_left_1, ihn v, pairing_residue_weights S (restriction_condition_of_measurable (hc a ha) (h_le_297 a ha) (hUI a ha))
          (sign_order_data_of_list_spec l (fun k hk => hc k (hsub k hk)) (fun k hk => h_le_297 k (hsub k hk))
            (fun k hk => hUI k (hsub k hk))) int_109 v, h_loc_544]
        exact house_nonneg_1
      have hR : optional_residue_weight S n (sign_order_data_of_list (a :: l) c U) Z v =
          optional_residue_weight S n (eq_zero_of_forall_lie_eq_zero (c a) (U a)) Z v ⊞₂ optional_residue_weight S n (sign_order_data_of_list l c U) Z v := by
        simp only [optional_residue_weight_formula S int_109 (a :: l) hc h_le_297 hUI v,
          optional_residue_weight_formula S int_109 l (fun k hk => hc k (hsub k hk)) (fun k hk => h_le_297 k (hsub k hk))
            (fun k hk => hUI k (hsub k hk)) v, List.map_cons, List.foldr_cons]
      rw [TranscendentalParameter.fiber_add _ _ _ h_exists_120, period_pairing_add_left_1, ihn v, hR]
    · intro ξ
      simp only [List.map_cons, List.sum_cons]
      have h1 := ihp ξ
      have h2 := MetricCone.pairing_box_add_of_opposite ξ (T a) (combine_list l T)
      linarith

theorem sign_order_list_of_disjoint_opens (int_109 : siegel_uniformization_1 Z) {ι : Type} (l : List ι) (hl : l.Nodup) {U : ι → Set ℝ}
    (hU : ∀ k ∈ l, IsOpen (U k)) (hUI : ∀ k ∈ l, U k ⊆ ima_100 p)
    (pairwise_disjoint_1 : ∀ k ∈ l, ∀ k' ∈ l, k ≠ k' → Disjoint (U k) (U k'))
    {c : ι → Fin (r + 1) → ℕ → ℝ≥0} (hc : ∀ k ∈ l, coefficient_level_condition n (c k))
    (h_mem_2316 : ∀ k ∈ l, prime_sign_condition p (eq_zero_of_forall_lie_eq_zero (c k) (U k))) {T : ι → scalar_extension_condition_1 p W.M}
    (hT : ∀ k ∈ l, FixedResidueParameters S n (U k) Z 0 (c k) (T k)) :
    (combine_list l T).transcendental_parameter_condition ∧ (combine_list l T).coefficient_bound_of_algebraic_independence ≤ (l.map fun k => (T k).coefficient_bound_of_algebraic_independence).sum ∧
      (∀ s, bou_100 Z ((combine_list l T).exi_113 s)) ∧
      (∀ v : marked_geometric_fiber, (combine_list l T).exi_113 (marked_geometric_fiber.field_range_le_of_ratios_generate p v) = optional_residue_weight S n (sign_order_data_of_list l c U) Z v) ∧
      ∀ ξ : scalar_extension_condition_1 p W.M, (l.map fun k => matrix_family_bilinear_form ξ (T k)).sum ≤ matrix_family_bilinear_form ξ (combine_list l T) := by
  obtain ⟨hf, hd, hh, hn, hp⟩ := combine_disjoint_open_list S int_109 l hl hU hUI pairwise_disjoint_1 hc h_mem_2316 hT
  refine ⟨hf, hd, fun s g hg => ?_, hn, hp⟩
  calc g • (combine_list l T).exi_113 s = Fin_101.map_mem_cone_of_maps_generators (W.act.hom g) (W.ratio_multiplier_eq g Unit) ((combine_list l T).exi_113 s) := rfl
    _ = (TranscendentalParameter.hom (W.act.hom g) (W.ratio_multiplier_eq g Unit) (combine_list l T)).exi_113 s := (TranscendentalParameter.hom_apply_fiber _ _ _ _).symm
    _ = (combine_list l T).exi_113 s := by rw [hh g hg]

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.ArithmeticMatrixMeasure
