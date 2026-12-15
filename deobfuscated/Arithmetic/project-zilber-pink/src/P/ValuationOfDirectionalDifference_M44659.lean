module
public import P.PowMemWittEvaluationSubmodule_M83657
public import P.InfStepLeSumStep_M77897
public import P.JacobianDetProjectionBound_M89541

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u
open int_102 int_102.Sub MetricCone

namespace Fin_101
variable {R : Type} [CommRing R] {M : Fin_101.{u} R} {ι : Type} [Fintype ι]
namespace DescendingFiltration
variable (C : M.DescendingFiltration)

theorem integrated_subspace_rank_bound (S : Fin C.n → M.Sub ι) :
    eta_100 (M := C.transfer_invariant_valuation_predicate) (C.eli_100 S) = ∑ j, (eta_100 (S j ⊓ C.up ι j) - eta_100 (S j ⊓ C.low ι j)) := by
  simp only [matrix_subspace_rank_bound, cell_bound_eq_measure_real]

theorem intersection_bound_mono {S S' : Fin C.n → M.Sub ι} (h : ∀ j, S' j ≤ S j) :
    eta_100 (M := C.transfer_invariant_valuation_predicate) (C.eli_100 S) - eta_100 (M := C.transfer_invariant_valuation_predicate) (C.eli_100 S') ≤ ∑ j, (eta_100 (S j) - eta_100 (S' j)) := by
  rw [integrated_subspace_rank_bound, integrated_subspace_rank_bound, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have m := weight_sup_add_weight_inf (S j ⊓ C.up ι j) (S' j)
  rw [inf_right_comm, inf_eq_right.2 (h j)] at m
  linarith [subspace_measure_strict_mono.monotone (sup_le (inf_le_left (b := C.up ι j)) (h j)),
    subspace_measure_strict_mono.monotone (inf_le_inf_right (C.low ι j) (h j))]

theorem complete_directional_filtration (c : Fin C.n → ℝ) (y : M.F) :
    IsCompleteFiltration (L := C.transfer_invariant_valuation_predicate.Sub Unit) fun a => C.eli_100 fun j => y.step (a + c j) := by
  refine Mri_100.filtration_valuation_sum_bound (fun j => y.represents_ultralimit_scalar_action (-c j)) (fun a b hab => C.elimination_bound_mono fun j =>
    C.cell_mono_of_ae_le j (y.anti (by linarith))) (fun a b hab => ?_) (fun a => ?_) (fun a => ?_) <;>
    simp only [Mri_100.shift_step, sub_neg_eq_add, val_eq_ratio_multiplier]
  · exact C.intersection_bound_mono fun j => y.anti (by linarith)
  · simpa [C.elimination_eq_bot_of_low (S := fun _ => (⊥ : M.Sub Unit)) fun _ => bot_le, bottom_weight_eq_zero] using
      C.intersection_bound_mono (S' := fun _ => ⊥) (S := fun j => y.step (a + c j)) fun _ => bot_le
  · simpa [C.elimination_eq_top_of_contains (S := fun _ => (⊤ : M.Sub Unit)) fun _ => le_top, Ari_102.paired_integrals_eq_diagonal,
      val_eq_ratio_multiplier] using
      C.intersection_bound_mono (S := fun _ => ⊤) (S' := fun j => y.step (a + c j)) fun _ => le_top

def valuation_of_directional_difference (c : Fin C.n → ℝ) (y : M.F) : C.transfer_invariant_valuation_predicate.F := Mri_100.reindex_bounded_family _ (C.complete_directional_filtration c y)
theorem exterior_circuit_mul_generator (c : Fin C.n → ℝ) (y : M.F) (a : ℝ) : (C.valuation_of_directional_difference c y).step a = C.eli_100 fun j => y.step (a + c j) := rfl
theorem filtration_map_step (y : M.F) (a : ℝ) : (C.filtration_map_preserves_condition y).step a = C.filtration_subspace_map Unit (y.step a) := rfl
theorem eq_zero_of_disjoint_supports (y : M.F) : C.valuation_of_directional_difference 0 y = C.filtration_map_preserves_condition y := Mri_100.ext (funext fun a => by
  simp only [exterior_circuit_mul_generator, filtration_map_step, submodule_value_eq_const_family, Pi.zero_apply, add_zero])
theorem filtration_map_smul (t : ℝ≥0) (y : M.F) : C.filtration_map_preserves_condition (t • y) = t • C.filtration_map_preserves_condition y :=
  Mri_100.filtration_map_smul_1 _ _ _ t y
theorem filtration_map_preserves_coloring (y : M.F) : (C.filtration_map_preserves_condition y).mul_volume_ball_le_lintegral_of_circle_average = y.mul_volume_ball_le_lintegral_of_circle_average := Mri_100.map_filtration_value _ _ _ y
theorem theta_level_eq (y : M.F) : (C.filtration_map_preserves_condition y).exists_computable_theta_level = y.exists_computable_theta_level := Mri_100.filtration_map_level _ _ _ y
theorem filtration_map_preserves_norm (y : M.F) : isi_100 (C.filtration_map_preserves_condition y) = isi_100 y := (sq_eq_sq₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _)).1
  (by rw [Mri_100.norm_sq_eq_integral_sq, Mri_100.norm_sq_eq_integral_sq, theta_level_eq])
theorem filtration_map_dist_le (y y' : M.F) : dist (C.filtration_map_preserves_condition y) (C.filtration_map_preserves_condition y') ≤ dist y y' :=
  ((Mri_100.lipschitz_with_one_pullback _ _ _).dist_le_mul y y').trans (by simp)

def hom_congruence_of_trace_nondegenerate (c : Fin C.n → ℝ) : ℝ := ∑ j, c j * (eta_100 (C.up Unit j) - eta_100 (C.low Unit j))

private theorem residual_independence_transform (c : Fin C.n → ℝ) (y : M.F) : (C.valuation_of_directional_difference c y).mul_volume_ball_le_lintegral_of_circle_average = ∑ j,
    (matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (C.c j.castSucc)) (y.represents_ultralimit_scalar_action (-c j)) - matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (C.c j.succ)) (y.represents_ultralimit_scalar_action (-c j))) := by
  have hm : Ari_102.paired_integrals_eq_diagonal (C.transfer_invariant_valuation_predicate.Sub Unit) = ∑ j : Fin C.n, (eta_100 (C.c j.castSucc) - eta_100 (C.c j.succ)) := by
    rw [Ari_102.paired_integrals_eq_diagonal, val_eq_ratio_multiplier, ← C.elimination_eq_top_of_contains (S := fun _ => ⊤) fun _ => le_top, integrated_subspace_rank_bound]
    simp only [top_inf_eq, up, low, pow_unit_1]
  have i := fun U j => Mri_100.integrable_meet_step_sub (L := M.Sub Unit) U (y.represents_ultralimit_scalar_action (-c j))
  simp only [Mri_100.step_pairing_eq_integral]
  rw [Finset.sum_congr rfl fun j _ => (integral_sub (i _ j) (i _ j)).symm, ← integral_finsetSum,
    Mri_100.projection_coloring_eq_integral]
  · refine integral_congr_ae (.of_forall fun a => ?_)
    simp only [exterior_circuit_mul_generator, val_eq_ratio_multiplier, integrated_subspace_rank_bound, hm, Mri_100.shift_step, sub_neg_eq_add, up, low,
      pow_unit_1, inf_comm (C.c _)]
    split_ifs <;> simp only [Finset.sum_sub_distrib, sub_zero]
    ring
  · exact fun j _ => (i _ j).sub (i _ j)

theorem directional_difference_projection (c : Fin C.n → ℝ) (y : M.F) : (C.valuation_of_directional_difference c y).mul_volume_ball_le_lintegral_of_circle_average = y.mul_volume_ball_le_lintegral_of_circle_average - C.hom_congruence_of_trace_nondegenerate c := by
  have t₁ := Fin.sum_univ_castSucc fun i => matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (C.c i)) y
  have t₂ := Fin.sum_univ_succ fun i => matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (C.c i)) y
  simp only [C.last, C.first, Mri_100.residual_bot, bilinear_form_zero_left, Mri_100.residual_top, Mri_100.bilinear_form_const_left, one_mul,
    add_zero] at t₁ t₂
  simp only [residual_independence_transform, Mri_100.pairing_translate_right, Mri_100.residual_total_eq_val, hom_congruence_of_trace_nondegenerate, up, low, pow_unit_1, val_eq_ratio_multiplier, mul_sub,
    neg_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  linarith

theorem homogeneous_circuit_comparison (c c' : Fin C.n → ℝ) {y z : M.F}
    (h : ∀ j a b, C.one_le_valuation_of_integral_ratios j (y.step a) ⊓ C.one_le_valuation_of_integral_ratios j (z.step b) ≤ C.one_le_valuation_of_integral_ratios j (y.step a ⊓ z.step b)) :
    C.valuation_of_directional_difference c y ⊞₂ C.valuation_of_directional_difference c' z = C.valuation_of_directional_difference (c + c') (y ⊞₂ z) := by
  refine Mri_100.sum_eq_of_projection_add (fun a b => ?_) (le_of_eq ?_)
  · rw [exterior_circuit_mul_generator, exterior_circuit_mul_generator, exterior_circuit_mul_generator, valuation_bound_inf]
    refine C.elimination_bound_mono fun j =>
      (C.cell_mono_of_ae_le j ((h j _ _).trans (C.cell_mono_of_ae_le j (Mri_100.inf_step_le_sum_step_1 y z _ _)))).trans_eq ?_
    rw [coordinate_projection_idempotent, Pi.add_apply, add_add_add_comm]
  · simp only [directional_difference_projection, Mri_100.filtration_sum_projection, hom_congruence_of_trace_nondegenerate, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring

theorem directional_difference_add_1 (c c' : Fin C.n → ℝ) (y : M.F) : C.valuation_of_directional_difference c 0 ⊞₂ C.valuation_of_directional_difference c' y = C.valuation_of_directional_difference (c + c') y := by
  rw [C.homogeneous_circuit_comparison c c' fun j a b => ?_, binary_sum_comm, box_zero_eq_top]
  rw [Mri_100.zero_step]
  split_ifs <;> simp [C.coordinate_projection_eq_upper_of_le, C.normalize_eq_low, C.valuation_ratio_le, C.low_le_submodule_value]

private def relative_submodule_weight (j : Fin C.n) (S S' : M.Sub Unit) : ℝ :=
  eta_100 (C.one_le_valuation_of_integral_ratios j S) - eta_100 (C.one_le_valuation_of_integral_ratios j S ⊓ C.one_le_valuation_of_integral_ratios j S')
private theorem coordinate_distance_nonneg_1 (j : Fin C.n) (S S' : M.Sub Unit) : 0 ≤ C.relative_submodule_weight j S S' :=
  sub_nonneg.2 (subspace_measure_strict_mono.monotone inf_le_left)
private theorem distance_eq_sum_coordinate_distances (S S' : Fin C.n → M.Sub Unit) :
    Con_101.rel (C.eli_100 S) (C.eli_100 S') = ∑ j, C.relative_submodule_weight j (S j) (S' j) := by
  rw [Con_101.rel, valuation_bound_inf, val_eq_ratio_multiplier, val_eq_ratio_multiplier, matrix_subspace_rank_bound, matrix_subspace_rank_bound, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [relative_submodule_weight, C.clamp_eq_self_of_mem (le_inf (C.low_le_submodule_value j _) (C.low_le_submodule_value j _))
    (inf_le_left.trans (C.valuation_ratio_le j _))]
  ring
private theorem sum_coordinate_distances_le_rel (S S' : M.Sub Unit) : ∑ j, C.relative_submodule_weight j S S' ≤ Con_101.rel S S' := by
  have e := C.distance_eq_sum_coordinate_distances (fun _ => S) (fun _ => S')
  rw [← submodule_value_eq_const_family, ← submodule_value_eq_const_family] at e
  rw [← e, Con_101.rel, Con_101.rel, val_eq_ratio_multiplier, val_eq_ratio_multiplier, val_eq_ratio_multiplier, val_eq_ratio_multiplier, submodule_invariant_transform,
    ← C.submodule_invariant_transform (S ⊓ S')]
  exact sub_le_sub_left (subspace_measure_strict_mono.monotone (le_inf ((C.filtration_subspace_map Unit).mono inf_le_left)
    ((C.filtration_subspace_map Unit).mono inf_le_right))) _

private theorem directional_difference_bound (c : Fin C.n → ℝ) (y y' : M.F) {r : ℝ} (hr : 0 ≤ r) :
    Mri_100.exists_monic_annihilator_of_commute (C.valuation_of_directional_difference c y) (C.valuation_of_directional_difference c y') r ≤ Mri_100.exists_monic_annihilator_of_commute y y' r := by
  have mea_102 : ∀ j, Measurable fun b => C.relative_submodule_weight j (y.step b) (y'.step (b - r)) := fun j =>
    (Antitone.measurable fun a b h => subspace_measure_strict_mono.monotone (C.cell_mono_of_ae_le j (y.anti h))).sub
      (Antitone.measurable fun a b h => subspace_measure_strict_mono.monotone
        (inf_le_inf (C.cell_mono_of_ae_le j (y.anti h))
          (C.cell_mono_of_ae_le j (y'.anti (sub_le_sub_right h r)))))
  have int : ∀ j, Integrable fun b => C.relative_submodule_weight j (y.step b) (y'.step (b - r)) := fun j =>
    (Mri_100.integrable_shifted_step_pairing y y' r hr).mono' (mea_102 j).aestronglyMeasurable (.of_forall fun b =>
      (Real.norm_of_nonneg (C.coordinate_distance_nonneg_1 _ _ _)).trans_le ((Finset.single_le_sum
        (fun i _ => C.coordinate_distance_nonneg_1 i _ _) (Finset.mem_univ j)).trans (C.sum_coordinate_distances_le_rel _ _)))
  simp only [Mri_100.exists_monic_annihilator_of_commute, exterior_circuit_mul_generator, distance_eq_sum_coordinate_distances, sub_add_eq_add_sub]
  rw [integral_finsetSum, Finset.sum_congr rfl fun j _ => integral_add_right_eq_self
    (fun b => C.relative_submodule_weight j (y.step b) (y'.step (b - r))) (c j),
    ← integral_finsetSum _ fun j _ => int j]
  · exact integral_mono (integrable_finsetSum _ fun j _ => int j) (Mri_100.integrable_shifted_step_pairing y y' r hr)
      fun b => C.sum_coordinate_distances_le_rel _ _
  · exact fun j _ => (int j).comp_add_right (c j)

theorem dist_directional_valuation_le (c : Fin C.n → ℝ) (y y' : M.F) : dist (C.valuation_of_directional_difference c y) (C.valuation_of_directional_difference c y') ≤ dist y y' := by
  rw [Mri_100.dist_eq_sqrt_integral, Mri_100.dist_eq_sqrt_integral]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (setIntegral_mono_on
    ((Mri_100.integrable_on_positive_ray _ _).add (Mri_100.integrable_on_positive_ray _ _))
    ((Mri_100.integrable_on_positive_ray y y').add (Mri_100.integrable_on_positive_ray y' y)) measurableSet_Ioi
    fun r hr => add_le_add (C.directional_difference_bound c y y' hr.le) (C.directional_difference_bound c y' y hr.le)) zero_le_two)

theorem directional_valuation_eq_zero {c : Fin C.n → ℝ} {z : M.F} (h : ∀ j a, a ≤ c j → C.c j.castSucc ≤ z.step a)
    (h' : ∀ j a, c j < a → z.step a ≤ C.c j.succ) : C.valuation_of_directional_difference c z = 0 := by
  refine Mri_100.ext (funext fun a => ?_)
  rw [exterior_circuit_mul_generator, Mri_100.zero_step]
  split_ifs with ha
  · exact C.elimination_eq_top_of_contains fun j => by rw [up, pow_unit_1]; exact h j _ (by linarith)
  · exact C.elimination_eq_bot_of_low fun j => by rw [low, pow_unit_1]; exact h' j _ (by linarith)

end DescendingFiltration

theorem exists_step_approximation (V : M.F) {η : ℝ} (hη : 0 < η) : ∃ (C : M.DescendingFiltration) (c : Fin C.n → ℝ),
    (∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a) ∧ isi_100 (C.valuation_of_directional_difference c V) ≤ η := by
  obtain ⟨W, fin, steps, mab_100⟩ := V.exists_finite_step_approximation_1 hη
  obtain ⟨n, β, mono, top, eq⟩ := Mri_100.exists_strict_mono_step_representation fin
  let c : Fin (n + 2) → M.Sub Unit := fun i => if h : (i : ℕ) < n + 1 then W.step (β ⟨i, h⟩) else ⊥
  have anti : Antitone c := fun i j hij => by
    have := Fin.le_def.1 hij
    simp only [c]
    split_ifs <;> first | exact W.anti (mono.monotone hij) | exact bot_le | omega
  let C : M.DescendingFiltration := ⟨n + 1, c, anti, by simpa [c] using top, by simp [c]⟩
  have h₁ : ∀ (j : Fin C.n) a, a ≤ β j → C.c j.castSucc ≤ W.step a := fun j a ha =>
    (dite_eq_left_of_eq_true (eq_true j.isLt)).trans_le (W.anti ha)
  have h₂ : ∀ (j : Fin C.n) a, β j < a → W.step a ≤ C.c j.succ := fun j a ha => by
    rw [eq a]
    refine iSup₂_le fun i hi => ?_
    have := Fin.lt_def.1 (mono.lt_iff_lt.1 (ha.trans_le hi))
    show _ ≤ c _
    simp only [c, Fin.val_succ]
    rw [dite_eq_left_of_eq_true (eq_true (by omega))]
    exact W.anti (mono.monotone (Fin.le_def.2 (by simp; omega)))
  refine ⟨C, β, fun j => ?_, ?_⟩
  · dsimp only [C, c]
    split_ifs
    exacts [steps _, .inr (.inl rfl)]
  · have := C.dist_directional_valuation_le β V W
    rw [C.directional_valuation_eq_zero h₁ h₂] at this
    exact this.trans mab_100.le

end Fin_101
end Ari_102
