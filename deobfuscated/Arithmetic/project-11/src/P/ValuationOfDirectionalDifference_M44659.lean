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
  have h₁ := Con_101.inf_val_sub_le (C.up ι j) (h j)
  have h₂ := ratio_multiplier_mono (inf_le_inf_right (C.low ι j) (h j))
  simp only [val_eq_ratio_multiplier, inf_comm (C.up ι j)] at h₁
  linarith

theorem complete_directional_filtration (c : Fin C.n → ℝ) (y : M.F) :
    IsCompleteFiltration (L := C.transfer_invariant_valuation_predicate.Sub Unit) fun a => C.eli_100 fun j => y.step (a + c j) := by
  refine Mri_100.filtration_valuation_sum_bound (fun j => y.represents_ultralimit_scalar_action (-c j))
    (fun a b h => C.elimination_bound_mono fun j => C.cell_mono_of_ae_le j (y.anti (by linarith)))
    (fun a b h => ?_) (fun a => ?_) fun a => ?_
  · simpa [val_eq_ratio_multiplier] using C.intersection_bound_mono fun j => y.anti (by linarith : a + c j ≤ b + c j)
  · simpa [val_eq_ratio_multiplier, C.elimination_eq_bot_of_low, bottom_weight_eq_zero] using
      C.intersection_bound_mono (S := fun j => y.step (a + c j)) (S' := fun _ => ⊥) fun j => bot_le
  · simpa [val_eq_ratio_multiplier, C.elimination_eq_top_of_contains, Ari_102.paired_integrals_eq_diagonal] using
      C.intersection_bound_mono (S' := fun j => y.step (a + c j)) (S := fun _ => ⊤) fun j => le_top

def valuation_of_directional_difference (c : Fin C.n → ℝ) (y : M.F) : C.transfer_invariant_valuation_predicate.F := Mri_100.reindex_bounded_family _ (C.complete_directional_filtration c y)
theorem exterior_circuit_mul_generator (c : Fin C.n → ℝ) (y : M.F) (a : ℝ) : (C.valuation_of_directional_difference c y).step a = C.eli_100 fun j => y.step (a + c j) := rfl
theorem filtration_map_step (y : M.F) (a : ℝ) : (C.filtration_map_preserves_condition y).step a = C.filtration_subspace_map Unit (y.step a) := rfl
theorem eq_zero_of_disjoint_supports (y : M.F) : C.valuation_of_directional_difference 0 y = C.filtration_map_preserves_condition y := by
  ext1
  funext a
  simp [exterior_circuit_mul_generator, filtration_map_step, submodule_value_eq_const_family]
theorem filtration_map_smul (t : ℝ≥0) (y : M.F) : C.filtration_map_preserves_condition (t • y) = t • C.filtration_map_preserves_condition y := Mri_100.filtration_map_smul_1 _ _ _ t y
theorem filtration_map_preserves_coloring (y : M.F) : (C.filtration_map_preserves_condition y).mul_volume_ball_le_lintegral_of_circle_average = y.mul_volume_ball_le_lintegral_of_circle_average := Mri_100.map_filtration_value _ _ _ y
theorem theta_level_eq (y : M.F) : (C.filtration_map_preserves_condition y).exists_computable_theta_level = y.exists_computable_theta_level := Mri_100.filtration_map_level _ _ _ y
theorem filtration_map_preserves_norm (y : M.F) : isi_100 (C.filtration_map_preserves_condition y) = isi_100 y := (Mri_100.pairing_le_and_norm_eq _ _ _ y y).2
theorem filtration_map_dist_le (y y' : M.F) : dist (C.filtration_map_preserves_condition y) (C.filtration_map_preserves_condition y') ≤ dist y y' := by
  simpa [filtration_map_preserves_condition] using (Mri_100.lipschitz_with_one_pullback _ _ _).dist_le_mul y y'

def hom_congruence_of_trace_nondegenerate (c : Fin C.n → ℝ) : ℝ := ∑ j, c j * (eta_100 (C.up Unit j) - eta_100 (C.low Unit j))

private theorem residual_independence_transform (c : Fin C.n → ℝ) (y : M.F) : (C.valuation_of_directional_difference c y).mul_volume_ball_le_lintegral_of_circle_average =
    ∑ j, (matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (C.up Unit j)) y - matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (C.low Unit j)) y) - C.hom_congruence_of_trace_nondegenerate c := by
  have hm : Ari_102.paired_integrals_eq_diagonal (C.transfer_invariant_valuation_predicate.Sub Unit) = ∑ j, (eta_100 (C.up Unit j) - eta_100 (C.low Unit j)) := by
    rw [Ari_102.paired_integrals_eq_diagonal, ← C.elimination_eq_top_of_contains (S := fun _ => ⊤) fun _ => le_top, val_eq_ratio_multiplier, integrated_subspace_rank_bound]
    simp only [top_inf_eq]
  have int := fun (S : M.Sub Unit) j => Mri_100.integrable_meet_step_sub S (y.represents_ultralimit_scalar_action (-c j))
  have e : ∀ a, val ((C.valuation_of_directional_difference c y).step a) - (if a ≤ 0 then Ari_102.paired_integrals_eq_diagonal (C.transfer_invariant_valuation_predicate.Sub Unit) else 0) =
      ∑ j, ((val (C.up Unit j ⊓ (y.represents_ultralimit_scalar_action (-c j)).step a) - if a ≤ 0 then val (C.up Unit j) else 0) -
        (val (C.low Unit j ⊓ (y.represents_ultralimit_scalar_action (-c j)).step a) - if a ≤ 0 then val (C.low Unit j) else 0)) := fun a => by
    rw [exterior_circuit_mul_generator, val_eq_ratio_multiplier, integrated_subspace_rank_bound, hm]
    simp only [val_eq_ratio_multiplier, Mri_100.shift_step, sub_neg_eq_add, inf_comm (y.step _)]
    split_ifs
    · rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    · simp only [sub_zero]
  rw [Mri_100.projection_coloring_eq_integral]
  simp only [e]
  rw [integral_finsetSum _ fun j _ => by exact (int _ j).sub (int _ j), hom_congruence_of_trace_nondegenerate, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_sub (int _ j) (int _ j), ← Mri_100.step_pairing_eq_integral, ← Mri_100.step_pairing_eq_integral, Mri_100.pairing_translate_right,
    Mri_100.pairing_translate_right, Mri_100.residual_total_eq_val, Mri_100.residual_total_eq_val, val_eq_ratio_multiplier, val_eq_ratio_multiplier]
  ring

theorem directional_difference_projection (c : Fin C.n → ℝ) (y : M.F) : (C.valuation_of_directional_difference c y).mul_volume_ball_le_lintegral_of_circle_average = y.mul_volume_ball_le_lintegral_of_circle_average - C.hom_congruence_of_trace_nondegenerate c := by
  have h := C.residual_independence_transform 0 y
  rw [eq_zero_of_disjoint_supports, filtration_map_preserves_coloring] at h
  rw [residual_independence_transform, h]
  simp [hom_congruence_of_trace_nondegenerate]

theorem homogeneous_circuit_comparison (c c' : Fin C.n → ℝ) {y z : M.F}
    (h : ∀ j a b, C.one_le_valuation_of_integral_ratios j (y.step a) ⊓ C.one_le_valuation_of_integral_ratios j (z.step b) ≤ C.one_le_valuation_of_integral_ratios j (y.step a ⊓ z.step b)) :
    C.valuation_of_directional_difference c y ⊞₂ C.valuation_of_directional_difference c' z = C.valuation_of_directional_difference (c + c') (y ⊞₂ z) := by
  refine Mri_100.sum_eq_of_projection_add (fun a b => ?_) (le_of_eq ?_)
  · rw [exterior_circuit_mul_generator, exterior_circuit_mul_generator, exterior_circuit_mul_generator, valuation_bound_inf, ← C.elimination_bound_transform fun j => (y ⊞₂ z).step _]
    refine C.elimination_bound_mono fun j => C.cell_mono_of_ae_le j ((h j _ _).trans (C.cell_mono_of_ae_le j ?_))
    rw [show a + b + (c + c') j = a + c j + (b + c' j) by rw [Pi.add_apply]; ring]
    exact Mri_100.inf_step_le_sum_step_1 y z _ _
  · simp only [directional_difference_projection, Mri_100.filtration_sum_projection, hom_congruence_of_trace_nondegenerate, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring

theorem directional_difference_add_1 (c c' : Fin C.n → ℝ) (y : M.F) : C.valuation_of_directional_difference c 0 ⊞₂ C.valuation_of_directional_difference c' y = C.valuation_of_directional_difference (c + c') y := by
  rw [C.homogeneous_circuit_comparison c c', zero_box_add_1]
  intro j a b
  rw [Mri_100.zero_step]
  split_ifs
  · rw [top_inf_eq]; exact inf_le_right
  · rw [bot_inf_eq]; exact inf_le_left

theorem dist_directional_valuation_le (c : Fin C.n → ℝ) (y y' : M.F) : dist (C.valuation_of_directional_difference c y) (C.valuation_of_directional_difference c y') ≤ dist y y' := by
  have e : ∀ y, C.valuation_of_directional_difference c y = C.valuation_of_directional_difference c 0 ⊞₂ C.filtration_map_preserves_condition y := fun y => by rw [← eq_zero_of_disjoint_supports, directional_difference_add_1, add_zero]
  rw [e y, e y']
  exact (dist_translate_scaled_sum _ _ _ _).trans (by simpa using C.filtration_map_dist_le y y')

theorem directional_valuation_eq_zero {c : Fin C.n → ℝ} {z : M.F} (h : ∀ j a, a ≤ c j → C.c j.castSucc ≤ z.step a)
    (h' : ∀ j a, c j < a → z.step a ≤ C.c j.succ) : C.valuation_of_directional_difference c z = 0 := by
  ext1
  funext a
  rw [exterior_circuit_mul_generator, Mri_100.zero_step]
  split_ifs with ha
  · exact C.elimination_eq_top_of_contains fun j => (pow_unit_1 _).trans_le (h j _ (by linarith))
  · exact C.elimination_eq_bot_of_low fun j => (h' j _ (by linarith [not_le.1 ha])).trans_eq (pow_unit_1 _).symm

end DescendingFiltration

theorem exists_step_approximation (V : M.F) {η : ℝ} (hη : 0 < η) : ∃ (C : M.DescendingFiltration) (c : Fin C.n → ℝ),
    (∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a) ∧ isi_100 (C.valuation_of_directional_difference c V) ≤ η := by
  obtain ⟨n, hn⟩ := ((Mri_100.tendsto_dist_approx_zero V).eventually_lt_const (half_pos hη)).exists
  have hm : 0 < √(Ari_102.paired_integrals_eq_diagonal (M.Sub Unit)) + 1 := by positivity
  set δ := η / 2 / (√(Ari_102.paired_integrals_eq_diagonal (M.Sub Unit)) + 1) with prime_measure_eq_3
  have hδ : 0 < δ := by positivity
  set Z := (V.prime_weight_bound_of_uniform_estimate n).modular_transition δ 0 hδ with int_109
  have mab_100 : dist V Z ≤ η := by
    have h₁ := dist_triangle V (V.prime_weight_bound_of_uniform_estimate n) Z
    have h₂ := Mri_100.dist_discretization_le (θ := 0) hδ (V.prime_weight_bound_of_uniform_estimate n)
    have h₃ : δ * √(Ari_102.paired_integrals_eq_diagonal (M.Sub Unit)) ≤ η / 2 := by
      rw [prime_measure_eq_3, div_mul_eq_mul_div, div_le_iff₀ hm]
      exact mul_le_mul_of_nonneg_left (by linarith) (half_pos hη).le
    linarith
  have step : ∀ a, Z.step a = (V.prime_weight_bound_of_uniform_estimate n).step (δ * ⌈a / δ⌉) := fun a => by simp [int_109]
  have eq_zero_of_grid_vanishing : ∀ k : ℤ, Z.step (δ * k) = (V.prime_weight_bound_of_uniform_estimate n).step (δ * k) := fun k => by
    rw [step, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  obtain ⟨r, hr⟩ := exists_nat_ge ((n : ℝ) / δ)
  rw [div_le_iff₀ hδ] at hr
  let C : M.DescendingFiltration :=
    { n := 2 * r + 1
      c j := Z.step (δ * ((j : ℤ) - r : ℤ))
      anti i j h := Z.anti (by have : (i : ℕ) ≤ j := h; gcongr)
      first := by
        rw [eq_zero_of_grid_vanishing]
        exact (Mri_100.bounded_filtration_truncate V n).low _ (by simp; linarith)
      last := by
        rw [eq_zero_of_grid_vanishing]
        exact (Mri_100.bounded_filtration_truncate V n).high _ (by simp; linarith) }
  refine ⟨C, fun j => δ * ((j : ℤ) - r : ℤ), fun j => ?_, ?_⟩
  · change Z.step _ = ⊤ ∨ Z.step _ = ⊥ ∨ ∃ a, Z.step _ = V.step a
    rw [eq_zero_of_grid_vanishing, Mri_100.truncated_filtration_step]
    split_ifs
    exacts [.inl rfl, .inr (.inr ⟨_, rfl⟩), .inr (.inl rfl)]
  · rw [isi_100, ← C.directional_valuation_eq_zero (z := Z) (fun j a ha => Z.anti ha) fun j a ha => ?_]
    · exact (C.dist_directional_valuation_le _ _ _).trans mab_100
    · change Z.step a ≤ Z.step (δ * (((j : ℕ) + 1 : ℕ) - r : ℤ))
      rw [eq_zero_of_grid_vanishing, step]
      refine (V.prime_weight_bound_of_uniform_estimate n).anti (mul_le_mul_of_nonneg_left (Int.cast_le.2 ?_) hδ.le)
      have : ((j : ℤ) - r : ℤ) < ⌈a / δ⌉ := Int.lt_ceil.2 (by rwa [lt_div_iff₀' hδ])
      push_cast
      omega

end Fin_101
end Ari_102
