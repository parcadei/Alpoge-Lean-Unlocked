module

public import P.SiegelUniformizationCompEquiv_M60858

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators
export _root_.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators (Is uniform_polynomial_criterion top)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators.Is
export _root_.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators.Is (top)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FilteredNilpotentGenerators.Is
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.bou_100
export _root_.Ari_102.PrimeLocalAnalysis.bou_100 (exists_common_exceptional_integer on)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.bou_100
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Indep
export _root_.Ari_102.PrimeLocalAnalysis.Indep (symm)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Indep
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (polar_add_1 dist_translate_and_assoc bilinear_form_eq_zero_of_polar_1 algebraic_independent_of_adjoin_eq_top projection_eq_of_pairings_eq)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.siegel_uniformization_1
export _root_.Ari_102.PrimeLocalAnalysis.siegel_uniformization_1 (periodic_relation_of_coefficients)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.siegel_uniformization_1
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FiniteAverages
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis

open MetricCone Had_100

variable {K : Type} [Field K] {W : NormalizedMeasureAction K} [W.IsDense]
  {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

private theorem pairing_joint_projection {Δ Θ : Type} {Z : characteristic_locus → Δ} {Z' : characteristic_locus → Θ} (h : Indep Z Z') {y : W.M.F}
    (hy : bou_100 Z y) :
    matrix_family_bilinear_form y (witt_lift_matrix_condition W (exi_114 Z Z')) = matrix_family_bilinear_form y (witt_lift_matrix_condition W Z) := by
  rw [(independent_sum_and_orthogonality h).1, MetricCone.binary_sum_comm, MetricCone.matrix_family_pairing_comm,
    bilinear_form_sum_eq_right h.symm (mem_polar_cone_of_local h.2.1) (bounded_parameter_set_of_loc h.2.1) (bounded_parameter_set_of_loc h.1) hy, MetricCone.matrix_family_pairing_comm]

theorem exists_complement_of_equivariant {a c : (characteristic_locus → Γ) → W.M.F} (ha : EquivariantFiltrationAssignment a) (hc : EquivariantFiltrationAssignment c) (flat : Le c c)
    (compl : ∀ E, siegel_uniformization_1 E → a E ⊞₂ c E = witt_lift_matrix_condition W E) {E E' : characteristic_locus → Γ} (hE : siegel_uniformization_1 (exi_114 E E')) :
    ∃ a', a E' ⊞₂ a' = 0 ∧ (∀ v, bou_100 E v → MetricCone.HomogeneousEliminationData (a E') a' v) ∧
      (∀ x, bou_100 E' x → mem_polar_cone_1 x → matrix_family_bilinear_form x (witt_lift_matrix_condition W E') ≤ matrix_family_bilinear_form x (a E') + matrix_family_bilinear_form x (c E') → MetricCone.HomogeneousEliminationData (a E') a' x) ∧
      ∀ b, bou_100 (fun ω => E ω + E' ω) b → mem_polar_cone_1 b →
        matrix_family_bilinear_form b (witt_lift_matrix_condition W fun ω => E ω + E' ω) ≤ matrix_family_bilinear_form b (c fun ω => E ω + E' ω) → MetricCone.HomogeneousEliminationData (a E') a' b := by
  have u1 := siegel_uniformization_fst_of_prod_1 hE
  have mem_subfield_of_algebraic_sequence := uniformization_right hE
  have ind := indep_of_joint_uniformization hE
  have prime_parameters_of_polynomial_bounds := (indep_of_joint_uniformization (siegel_uniformization_sum_transfer hE)).symm
  have h_loc_24114 := indep_of_joint_uniformization (uniformization_add_left hE)
  obtain ⟨B, hB, -⟩ := siegel_uniformization_1.periodic_relation_of_coefficients hE (Z := fun _ : characteristic_locus => ()) (by
    obtain ⟨I, hI⟩ := hE.1
    exact indep_of_disjoint_supports (I' := ∅) hI (fun _ _ _ => rfl) (Finset.disjoint_empty_right I))
  obtain ⟨B₁, hB₁, h_loc_23154⟩ := siegel_uniformization_1.periodic_relation_of_coefficients u1 ind
  obtain ⟨B₂, hB₂, h_arg_4393⟩ := siegel_uniformization_1.periodic_relation_of_coefficients mem_subfield_of_algebraic_sequence (Indep.symm ind)
  obtain ⟨B₃, h_loc_708, h_arg_8217⟩ := siegel_uniformization_1.periodic_relation_of_coefficients mem_subfield_of_algebraic_sequence (Indep.symm prime_parameters_of_polynomial_bounds)
  obtain ⟨B₄, h_arg_9765, h_arg_8416⟩ := siegel_uniformization_1.periodic_relation_of_coefficients u1 h_loc_24114
  have arithmetic_parameter_bound_3 := bounded_parameter_set_of_loc (W := W) u1.1
  have h_loc_20774 := mem_polar_cone_of_local (W := W) u1.1
  have h_loc_12805 : ∀ {y : W.M.F} {Δ : Type} {Z : characteristic_locus → Δ}, bou_100 Z y → observable_relation Z (exi_114 E E') → B.power_series_evaluation_condition y :=
    fun hy int_109 => bou_100.on (bou_100.mono hy int_109) hB.ge
  have fst : observable_relation E (exi_114 E E') := fun _ _ => congrArg Prod.fst
  have snd : observable_relation E' (exi_114 E E') := fun _ _ => congrArg Prod.snd
  have zero : ∀ {B' : FilteredNilpotentGenerators} {Δ : Type} {Z : characteristic_locus → Δ} {x y : W.M.F}, B'.Is Z → mem_polar_cone_1 x → bou_100 Z x →
      FilteredNilpotentGenerators.uniform_polynomial_criterion W B' y → MetricCone.matrix_family_bilinear_form y x = 0 := fun int_109 hx fx hy =>
    (MetricCone.matrix_family_pairing_comm _ _).trans (bilinear_form_eq_zero_of_polar_1 hx (bou_100.on fx int_109.ge) hy)
  set definable_exists_of_reindexing := MetricCone.box (witt_lift_matrix_condition W E) (c E') with hxc
  have top : MetricCone.box (a E') definable_exists_of_reindexing = FilteredNilpotentGenerators.top W B := by
    have h₁ := (dist_translate_and_assoc h_loc_20774 (bou_100.on arithmetic_parameter_bound_3 hB₁.ge)
      (bou_100.exists_common_exceptional_integer (hc.eqv.exists_base_coordinates_of_galois_stable_line mem_subfield_of_algebraic_sequence) h_loc_23154) (bou_100.exists_common_exceptional_integer (ha.eqv.exists_base_coordinates_of_galois_stable_line mem_subfield_of_algebraic_sequence) h_loc_23154)).2
    rw [FilteredNilpotentGenerators.Is.top hB, (independent_sum_and_orthogonality ind).1, ← compl E' mem_subfield_of_algebraic_sequence, hxc,
      MetricCone.binary_sum_comm, ← h₁, MetricCone.binary_sum_comm (c E')]
  have cm := power_series_map_of_derivations ⟨ha.preserved_under_nonneg_shift E' mem_subfield_of_algebraic_sequence, h_loc_12805 (ha.eqv.exists_base_coordinates_of_galois_stable_line mem_subfield_of_algebraic_sequence) snd⟩
    ⟨polar_add_1 h_loc_20774 (bou_100.on arithmetic_parameter_bound_3 hB₁.ge) (bou_100.exists_common_exceptional_integer (hc.eqv.exists_base_coordinates_of_galois_stable_line mem_subfield_of_algebraic_sequence) h_loc_23154)
      (hc.preserved_under_nonneg_shift E' mem_subfield_of_algebraic_sequence), (box_cone_and_is_closed B).1.box _ (h_loc_12805 arithmetic_parameter_bound_3 fst) _ (h_loc_12805 (hc.eqv.exists_base_coordinates_of_galois_stable_line mem_subfield_of_algebraic_sequence) snd)⟩ top
  refine ⟨_, cm.1, fun v wed_100 => ?_, fun x hx mem_succ_of_bounded_iteration hle => ?_, fun b hb nb hle => ?_⟩
  · rw [← cm.1.weighted_condition_iff_elimination, cm.2.2.2 v (h_loc_12805 wed_100 fst), FilteredNilpotentGenerators.Is.top hB, pairing_joint_projection ind wed_100]
    linarith [zero hB₂ (ha.preserved_under_nonneg_shift E' mem_subfield_of_algebraic_sequence) (ha.eqv.exists_base_coordinates_of_galois_stable_line mem_subfield_of_algebraic_sequence) (bou_100.exists_common_exceptional_integer wed_100 h_arg_4393),
      zero hB₂ (hc.preserved_under_nonneg_shift E' mem_subfield_of_algebraic_sequence) (hc.eqv.exists_base_coordinates_of_galois_stable_line mem_subfield_of_algebraic_sequence) (bou_100.exists_common_exceptional_integer wed_100 h_arg_4393), MetricCone.pairing_box_add_of_opposite v (witt_lift_matrix_condition W E) (c E')]
  · rw [← cm.1.weighted_condition_iff_elimination, cm.2.2.2 x (h_loc_12805 hx snd), FilteredNilpotentGenerators.Is.top hB,
      valuation_matrix_eq_of_same_fibers (Z' := exi_114 E' E) (fun _ _ e => by simp_all) (fun _ _ e => by simp_all),
      pairing_joint_projection ind.symm hx]
    linarith [zero hB₁ h_loc_20774 arithmetic_parameter_bound_3 (bou_100.exists_common_exceptional_integer hx h_loc_23154), MetricCone.pairing_box_add_of_opposite x (witt_lift_matrix_condition W E) (c E')]
  · have hu := h_loc_12805 hb fun _ _ => congrArg fun z : Γ × Γ => z.1 + z.2
    have assoc := (dist_translate_and_assoc (hc.preserved_under_nonneg_shift E' mem_subfield_of_algebraic_sequence) (bou_100.on (hc.eqv.exists_base_coordinates_of_galois_stable_line mem_subfield_of_algebraic_sequence) hB₂.ge)
      (bou_100.exists_common_exceptional_integer (hc.eqv.exists_base_coordinates_of_galois_stable_line u1) h_arg_4393) (bou_100.exists_common_exceptional_integer (ha.eqv.exists_base_coordinates_of_galois_stable_line u1) h_arg_4393)).2
    have split : definable_exists_of_reindexing = MetricCone.box (a E) (MetricCone.box (c fun ω => E ω + E' ω) (c E')) := by
      rw [flat E E' hE, hxc, ← compl E u1, MetricCone.binary_sum_comm (a E),
        MetricCone.binary_sum_comm (MetricCone.box (c E) (a E)), MetricCone.binary_sum_comm (a E), MetricCone.binary_sum_comm (c E) (c E'),
        assoc]
    rw [← cm.1.weighted_condition_iff_elimination, cm.2.2.2 b hu, FilteredNilpotentGenerators.Is.top hB,
      valuation_matrix_eq_of_same_fibers (Z' := exi_114 (fun ω => E ω + E' ω) E')
        (fun _ _ e => by
          simp only [exi_114, Prod.mk.injEq] at e ⊢
          exact ⟨by rw [e.2] at e; exact add_right_cancel e.1, e.2⟩)
        (fun _ _ e => by simp_all [exi_114]),
      pairing_joint_projection prime_parameters_of_polynomial_bounds hb, ← hxc, split]
    linarith [zero h_loc_708 (ha.preserved_under_nonneg_shift E' mem_subfield_of_algebraic_sequence) (ha.eqv.exists_base_coordinates_of_galois_stable_line mem_subfield_of_algebraic_sequence) (bou_100.exists_common_exceptional_integer hb h_arg_8217),
      zero h_loc_708 (hc.preserved_under_nonneg_shift E' mem_subfield_of_algebraic_sequence) (hc.eqv.exists_base_coordinates_of_galois_stable_line mem_subfield_of_algebraic_sequence) (bou_100.exists_common_exceptional_integer hb h_arg_8217),
      zero h_arg_9765 (ha.preserved_under_nonneg_shift E u1) (ha.eqv.exists_base_coordinates_of_galois_stable_line u1) (bou_100.exists_common_exceptional_integer hb h_arg_8416),
      MetricCone.pairing_box_add_of_opposite b (a E) (MetricCone.box (c fun ω => E ω + E' ω) (c E')),
      MetricCone.pairing_box_add_of_opposite b (c fun ω => E ω + E' ω) (c E')]

theorem equivariant_order_comparison {a c x b : (characteristic_locus → Γ) → W.M.F} (ha : EquivariantFiltrationAssignment a) (hc : EquivariantFiltrationAssignment c) (hx : EquivariantFiltrationAssignment x) (hb : EquivariantFiltrationAssignment b)
    (hxb : EquivariantFiltrationAssignment fun E => x E ⊞₂ b E) (flat : Le c c) (h_arg_13666 : Le x x) (le : Le x fun E => x E ⊞₂ b E)
    (neg : ∀ E, siegel_uniformization_1 E → x (fun ω => -E ω) = x E) (compl : ∀ E, siegel_uniformization_1 E → a E ⊞₂ c E = witt_lift_matrix_condition W E)
    (add : ∀ E, siegel_uniformization_1 E → matrix_family_bilinear_form (x E) (witt_lift_matrix_condition W E) ≤ matrix_family_bilinear_form (x E) (a E) + matrix_family_bilinear_form (x E) (c E))
    (disjoint_span_image_1 : ∀ E, siegel_uniformization_1 E → matrix_family_bilinear_form (b E) (witt_lift_matrix_condition W E) ≤ matrix_family_bilinear_form (b E) (c E)) (ϱ : ℝ≥0) {E E' : characteristic_locus → Γ}
    (hE : siegel_uniformization_1 (exi_114 E E')) :
    filtration_level_condition_bounded_filtration_map E ((x E' ⊞₂ ϱ • a E') ⊞₂ ((x fun ω => E ω + E' ω) ⊞₂ b fun ω => E ω + E' ω)) = x E := by
  obtain ⟨a', adj_100, p₁, p₂, p₃⟩ := exists_complement_of_equivariant ha hc flat compl hE
  have v₁ := siegel_uniformization_fst_of_prod_1 hE
  have v₂ := uniformization_right hE
  have v₃ := uniformization_right (uniformization_add_left hE)
  have i₁ := indep_of_joint_uniformization (uniformization_add_left hE)
  have i₂ := indep_of_joint_uniformization (siegel_uniformization_sum_transfer hE)
  set T : characteristic_locus → Γ := fun ω => E ω + E' ω with hT
  have fa := (box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) E').1.smul ϱ _ (ha.eqv.exists_base_coordinates_of_galois_stable_line v₂)
  have re : (x E' ⊞₂ ϱ • a E') ⊞₂ (x T ⊞₂ b T) = (x E' ⊞₂ (x T ⊞₂ b T)) ⊞₂ ϱ • a E' := by
    rw [binary_sum_comm, (indep_dist_and_assoc i₂.symm (hxb.preserved_under_nonneg_shift _ v₃) (hxb.eqv.exists_base_coordinates_of_galois_stable_line v₃) (hx.eqv.exists_base_coordinates_of_galois_stable_line v₂) fa).2,
      binary_sum_comm _ (x E')]
  have exists_integral_regular_representation : MetricCone.HomogeneousEliminationData (a E') a' (x E' ⊞₂ (x T ⊞₂ b T)) := by
    rw [(indep_dist_and_assoc i₂ (hx.preserved_under_nonneg_shift _ v₂) (hx.eqv.exists_base_coordinates_of_galois_stable_line v₂) (hx.eqv.exists_base_coordinates_of_galois_stable_line v₃) (hb.eqv.exists_base_coordinates_of_galois_stable_line v₃)).2,
      binary_sum_comm (x E'), h_arg_13666 E E' hE]
    exact MetricCone.HomogeneousEliminationData.box adj_100 (MetricCone.HomogeneousEliminationData.box adj_100 (p₁ _ (hx.eqv.exists_base_coordinates_of_galois_stable_line v₁))
      (p₂ _ (hx.eqv.exists_base_coordinates_of_galois_stable_line v₂) (hx.preserved_under_nonneg_shift _ v₂) (add _ v₂)))
      (p₃ _ (hb.eqv.exists_base_coordinates_of_galois_stable_line v₃) (hb.preserved_under_nonneg_shift _ v₃) (disjoint_span_image_1 _ v₃))
  have sh : x E' ⊞₂ (x T ⊞₂ b T) = x E ⊞₂ (x T ⊞₂ b T) := by
    simpa only [hT, neg_add_cancel_left, neg E v₁] using
      le (fun ω => -E ω) T (siegel_uniformization_comp_equiv (uniformization_add_left hE) ((Equiv.neg Γ).prodCongr (Equiv.refl Γ)))
  have K := box_cone_and_is_closed_of_bounded_parameters (X := W.M.F) E
  rw [filtration_level_condition_bounded_filtration_map, projection_eq_of_pairings_eq K.1 K.2 (z' := x E) fun v wed_100 => ?_]
  · exact pro_108 (K.1.clo_100 K.2) (hx.eqv.exists_base_coordinates_of_galois_stable_line v₁)
  rw [re, matrix_family_pairing_comm, MetricCone.HomogeneousEliminationData.pairing_box_add_of_opposite (compatible_pair_smul_1 adj_100 ϱ) (exists_integral_regular_representation.bilinear_rat_smul_left ϱ) ((p₁ v wed_100).bilinear_rat_smul_left ϱ), sh,
    matrix_family_pairing_comm v, matrix_family_pairing_comm v, bilinear_form_eq_zero_of_indep (indep_of_joint_uniformization hE).symm ((ha.preserved_under_nonneg_shift _ v₂).smul ϱ) fa wed_100, add_zero,
    binary_sum_comm, bilinear_form_sum_eq_right i₁.symm (hxb.preserved_under_nonneg_shift _ v₃) (hxb.eqv.exists_base_coordinates_of_galois_stable_line v₃) (hx.eqv.exists_base_coordinates_of_galois_stable_line v₁) wed_100]

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FiniteAverages
