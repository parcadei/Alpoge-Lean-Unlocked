module
public import P.ValuationOfDirectionalDifference_M44659

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u
open int_102 int_102.Sub MetricCone

namespace Fin_101
section Classes
variable {R : Type} [CommRing R] {M : Fin_101.{u} R} {𝒲 h_arg_9097 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

def satisfies_submodule_family (𝒲 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (y : M.F) : Prop := ∀ a, y.step a ∈ 𝒲 Unit

private theorem nnreal_zero_smul_1 (y : M.F) : (0 : ℝ≥0) • y = 0 := by
  rw [Mri_100.smul_eq_left_mul_matrix, Mri_100.weighted_scale_zero, Mri_100.zero_eq_mk_zero]

theorem satisfies_submodule_family.exists_bounded_local_ideal_expansion (c : int_102.Closed_1 𝒲) : satisfies_submodule_family 𝒲 0 := fun a => by
  rw [Mri_100.zero_step]
  split_ifs
  exacts [c.smul_differential_mem_top Unit, c.bot Unit]
theorem satisfies_submodule_family.smul (c : int_102.Closed_1 𝒲) {y : M.F} (hy : satisfies_submodule_family 𝒲 y) (t : ℝ≥0) : satisfies_submodule_family 𝒲 (t • y) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [nnreal_zero_smul_1]
    exact satisfies_submodule_family.exists_bounded_local_ideal_expansion c
  · intro a
    rw [Mri_100.smul_step_bounds ht]
    exact hy _
theorem satisfies_submodule_family.valuation_of_directional_difference (C : M.DescendingFiltration) (c : Fin C.n → ℝ) {y : M.F} (hy : satisfies_submodule_family 𝒲 y) :
    satisfies_submodule_family (C.admissible_subspaces 𝒲) (C.valuation_of_directional_difference c y) :=
  fun a => ⟨_, fun _ => hy _, C.exterior_circuit_mul_generator c y a⟩
theorem satisfies_submodule_family.filtration_map_preserves_condition (C : M.DescendingFiltration) {y : M.F} (hy : satisfies_submodule_family 𝒲 y) : satisfies_submodule_family (C.invariant_subspaces 𝒲) (C.filtration_map_preserves_condition y) :=
  fun a => ⟨_, hy a, C.filtration_map_step y a⟩

def DescendingFiltration.ThetaRelationEmbedding (C : M.DescendingFiltration) (z : M.F) : Prop := ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a
theorem DescendingFiltration.ThetaRelationEmbedding.pow_mul_mem_of_span_mul_le {C : M.DescendingFiltration} {z : M.F} (hC : C.ThetaRelationEmbedding z) (c : int_102.Closed_1 𝒲) (hz : satisfies_submodule_family 𝒲 z) (j) :
    C.c j ∈ 𝒲 Unit := by
  rcases hC j with e | e | ⟨a, e⟩ <;> rw [e]
  exacts [c.smul_differential_mem_top Unit, c.bot Unit, hz a]
theorem exists_small_scaled_embedding (T : M.F) (ϱ : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    ∃ (C : M.DescendingFiltration) (c : Fin C.n → ℝ), C.ThetaRelationEmbedding T ∧ isi_100 (C.valuation_of_directional_difference c (ϱ • T)) ≤ η := by
  obtain ⟨C, c, hC, hn⟩ := exists_step_approximation (ϱ • T) hη
  refine ⟨C, c, fun j => ?_, hn⟩
  rcases hC j with e | e | ⟨a, e⟩
  · exact .inl e
  · exact .inr (.inl e)
  rcases eq_or_ne ϱ 0 with rfl | h_loc_1054
  · rw [e, nnreal_zero_smul_1, Mri_100.zero_step]
    split_ifs
    exacts [.inl rfl, .inr (.inl rfl)]
  · exact .inr (.inr ⟨a / ϱ, by rw [e, Mri_100.smul_step_bounds h_loc_1054]⟩)

variable (h : M.Indep 𝒲 h_arg_9097) (c : int_102.Closed_1 𝒲) (c' : int_102.Closed_1 h_arg_9097)
include h c c'
theorem Indep.independent_sum_assoc {x y z : M.F} (hx : satisfies_submodule_family 𝒲 x) (hy : satisfies_submodule_family 𝒲 y) (hz : satisfies_submodule_family h_arg_9097 z) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  refine Mri_100.filtration_add_assoc_of_distrib fun s d t => le_of_eq ?_
  suffices key : (s.sup fun a => x.step a ⊓ y.step (d - a)) ∈ 𝒲 Unit ∧
      (s.sup fun a => x.step a ⊓ y.step (d - a)) ⊓ z.step t = s.sup fun a => x.step a ⊓ y.step (d - a) ⊓ z.step t from
    key.2
  induction s using Finset.induction_on with
  | empty => exact ⟨c.bot Unit, by simp⟩
  | insert b s _ ih =>
    have hb := c.inf _ (hx b) _ (hy (d - b))
    have e := h.sup_inf_power_distrib c c' hb ih.1 (hz t)
    simp only [int_102.Sub.pow_unit_1] at e
    simp only [Finset.sup_insert]
    exact ⟨c.sup _ hb _ ih.1, by rw [e, ih.2]⟩

variable {C : M.DescendingFiltration} (hC : ∀ j, C.c j ∈ 𝒲 Unit)
include hC
theorem DescendingFiltration.directional_difference_add (l : Fin C.n → ℝ) {y z : M.F} (hy : satisfies_submodule_family 𝒲 y) (hz : satisfies_submodule_family h_arg_9097 z) :
    C.valuation_of_directional_difference l (y ⊞₂ z) = C.valuation_of_directional_difference l y ⊞₂ C.filtration_map_preserves_condition z := by
  have e := C.homogeneous_circuit_comparison l 0 fun j a b => DescendingFiltration.inf_transfer_le_transfer_inf h c c' hC j (hy a) (hz b)
  rw [add_zero, DescendingFiltration.eq_zero_of_disjoint_supports] at e
  exact e.symm
theorem DescendingFiltration.filtration_map_add {y z : M.F} (hy : satisfies_submodule_family h_arg_9097 y) (hz : satisfies_submodule_family h_arg_9097 z) :
    C.filtration_map_preserves_condition (y ⊞₂ z) = C.filtration_map_preserves_condition y ⊞₂ C.filtration_map_preserves_condition z := by
  refine (Mri_100.sum_eq_of_projection_add (fun a b => ?_) ?_).symm
  · rw [DescendingFiltration.filtration_map_step, DescendingFiltration.filtration_map_step, DescendingFiltration.filtration_map_step,
      ← DescendingFiltration.filtration_subspace_map_inf_1 h c c' hC (hy a) (hz b)]
    exact (C.filtration_subspace_map Unit).mono (Mri_100.inf_step_le_sum_step_1 y z a b)
  · rw [DescendingFiltration.filtration_map_preserves_coloring, DescendingFiltration.filtration_map_preserves_coloring, DescendingFiltration.filtration_map_preserves_coloring, Mri_100.filtration_sum_projection]
end Classes

section Degree
variable {K : Type} [Field K] {M : Fin_101.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ]
  {v : Matrix ρ κ ℤ} (hm : M.paired_integrals_eq_diagonal = 1) (wed_100 : integer_matrix_condition_4 v) (C : M.DescendingFiltration) (l : Fin C.n → ℝ)
include hm

theorem DescendingFiltration.abs_difference_le_directional_norm {V : M.F} (hV : V.mul_volume_ball_le_lintegral_of_circle_average = 0) : |C.hom_congruence_of_trace_nondegenerate l| ≤ isi_100 (C.valuation_of_directional_difference l V) := by
  have e := Mri_100.abs_coordinate_le_norm (L := C.transfer_invariant_valuation_predicate.Sub Unit) (C.transfer_preserves_diagonal_integral.trans hm) (C.valuation_of_directional_difference l V)
  rwa [C.directional_difference_projection, hV, zero_sub, abs_neg] at e

include wed_100
theorem DescendingFiltration.jacobian_filtration_bound (y : κ → M.F) (β : κ → ℝ) :
    differentiable_at_jacobian_det v (fun i => C.valuation_of_directional_difference l (y i)) β = differentiable_at_jacobian_det v (fun i => C.filtration_map_preserves_condition (y i)) β - Fintype.card ρ * C.hom_congruence_of_trace_nondegenerate l := by
  have hg : C.transfer_invariant_valuation_predicate.paired_integrals_eq_diagonal = 1 := C.transfer_preserves_diagonal_integral.trans hm
  have e₁ : ∀ i, C.valuation_of_directional_difference l 0 ⊞₂ C.filtration_map_preserves_condition (y i) = C.valuation_of_directional_difference l (y i) := fun i => by
    rw [← C.eq_zero_of_disjoint_supports, C.directional_difference_add_1, add_zero]
  have e₂ : ∀ i, C.valuation_of_directional_difference (-l) 0 ⊞₂ C.valuation_of_directional_difference l (y i) = C.filtration_map_preserves_condition (y i) := fun i => by
    rw [C.directional_difference_add_1, neg_add_cancel, C.eq_zero_of_disjoint_supports]
  have m₁ : (C.valuation_of_directional_difference l 0).mul_volume_ball_le_lintegral_of_circle_average = -C.hom_congruence_of_trace_nondegenerate l := by rw [C.directional_difference_projection, Mri_100.projection_eq_zero_of_galois, zero_sub]
  have m₂ : (C.valuation_of_directional_difference (-l) 0).mul_volume_ball_le_lintegral_of_circle_average = C.hom_congruence_of_trace_nondegenerate l := by
    rw [C.directional_difference_projection, Mri_100.projection_eq_zero_of_galois, zero_sub, DescendingFiltration.hom_congruence_of_trace_nondegenerate, DescendingFiltration.hom_congruence_of_trace_nondegenerate]
    simp [Finset.sum_neg_distrib]
  have u₁ := jacobian_det_projection_bound hg wed_100 (C.valuation_of_directional_difference l 0) (fun i => C.filtration_map_preserves_condition (y i)) β
  have finite_index_system_data := jacobian_det_projection_bound hg wed_100 (C.valuation_of_directional_difference (-l) 0) (fun i => C.valuation_of_directional_difference l (y i)) β
  simp only [e₁, e₂, m₁, m₂] at u₁ finite_index_system_data
  linarith

variable {η : ℝ} (hη : |C.hom_congruence_of_trace_nondegenerate l| ≤ η)
include hη
theorem DescendingFiltration.jacobian_directional_upper_bound (y : κ → M.F) (β : κ → ℝ) :
    differentiable_at_jacobian_det v (fun i => C.valuation_of_directional_difference l (y i)) β ≤ differentiable_at_jacobian_det v y β + Fintype.card ρ * η := by
  rw [DescendingFiltration.jacobian_filtration_bound hm wed_100 C l y β]
  have e₁ : differentiable_at_jacobian_det v (fun i => C.filtration_map_preserves_condition (y i)) β ≤ differentiable_at_jacobian_det v y β := jacobian_bound_map_le hm wed_100 C.siegel_value_le_of_polynomial_map y β
  have e₂ := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hη)
    (Nat.cast_nonneg (Fintype.card ρ) : (0 : ℝ) ≤ _)
  rw [mul_neg] at e₂
  linarith
theorem DescendingFiltration.jacobian_perturbation_lower_bound {T : M.F} (hT : T.mul_volume_ball_le_lintegral_of_circle_average = 0) (nonarchimedean_sum_le_one_mul : ∀ a, T.exists_computable_theta_level {a} = 0) (hC : C.ThetaRelationEmbedding T) (y : κ → M.F)
    (β : κ → ℝ) {L : ℝ} (hL : ∀ τ : ℝ≥0, L ≤ differentiable_at_jacobian_det v (fun i => τ • T ⊞₂ y i) β) :
    L - Fintype.card ρ * η ≤ differentiable_at_jacobian_det v (fun i => C.valuation_of_directional_difference l (y i)) β := by
  have e₁ : L ≤ differentiable_at_jacobian_det v (fun i => C.filtration_map_preserves_condition (y i)) β := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨τ, hτ⟩ := (eventually_scaled_jacobian_bound hm wed_100 hT nonarchimedean_sum_le_one_mul C hC y β ε hε).exists
    exact (hL τ).trans hτ
  have e₂ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hη)
    (Nat.cast_nonneg (Fintype.card ρ) : (0 : ℝ) ≤ _)
  rw [DescendingFiltration.jacobian_filtration_bound hm wed_100 C l y β]
  linarith
end Degree

variable {K : Type} [Field K] {M : Fin_101.{u} K} {𝒲 h_arg_9097 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

structure NormalizedRankComparison (𝒲 h_arg_9097 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) (T T' : M.F) (ϱ : ℝ≥0) (η : ℝ) where
  N : Fin_101.{u} K
  mass : N.paired_integrals_eq_diagonal = 1
  𝒱 : ∀ (ι : Type) [Fintype ι], Set (N.Sub ι)
  submodule_sets : ∀ (ι : Type) [Fintype ι], Set (N.Sub ι)
  closed : int_102.Closed_1 𝒱
  closed' : int_102.Closed_1 submodule_sets
  indep : N.Indep 𝒱 submodule_sets
  G : M.F → N.F
  G' : M.F → N.F
  steps : ∀ y, satisfies_submodule_family 𝒲 y → satisfies_submodule_family 𝒱 (G y)
  steps' : ∀ y, satisfies_submodule_family h_arg_9097 y → satisfies_submodule_family submodule_sets (G' y)
  small : isi_100 (G (ϱ • T)) ≤ η
  homogeneous_system_change_of_basis : isi_100 (G' (ϱ • T')) ≤ η
  upper : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ] {v : Matrix ρ κ ℤ}, integer_matrix_condition_4 v →
    ∀ (y y' : κ → M.F) (β : κ → ℝ), (∀ i, satisfies_submodule_family 𝒲 (y i)) → (∀ i, satisfies_submodule_family h_arg_9097 (y' i)) →
      differentiable_at_jacobian_det v (fun i => G (y i) ⊞₂ G' (y' i)) β ≤ differentiable_at_jacobian_det v (fun i => y i ⊞₂ y' i) β + 2 * (Fintype.card ρ * η)
  lower : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ] {v : Matrix ρ κ ℤ}, integer_matrix_condition_4 v →
    ∀ (y y' : κ → M.F) (β : κ → ℝ), (∀ i, satisfies_submodule_family 𝒲 (y i)) → (∀ i, satisfies_submodule_family h_arg_9097 (y' i)) →
      (∀ (σ : ℝ≥0) i, satisfies_submodule_family h_arg_9097 (σ • T' ⊞₂ y' i)) → ∀ L : ℝ,
      (∀ τ σ : ℝ≥0, L ≤ differentiable_at_jacobian_det v (fun i => (τ • T ⊞₂ y i) ⊞₂ (σ • T' ⊞₂ y' i)) β) →
      L - 2 * (Fintype.card ρ * η) ≤ differentiable_at_jacobian_det v (fun i => G (y i) ⊞₂ G' (y' i)) β

theorem independent_measure_comparison (hm : M.paired_integrals_eq_diagonal = 1) (h : M.Indep 𝒲 h_arg_9097) (c : int_102.Closed_1 𝒲) (c' : int_102.Closed_1 h_arg_9097) {T T' : M.F}
    (hT : satisfies_submodule_family 𝒲 T) (hT' : satisfies_submodule_family h_arg_9097 T') (m₀ : T.mul_volume_ball_le_lintegral_of_circle_average = 0) (m₀' : T'.mul_volume_ball_le_lintegral_of_circle_average = 0) (nonarchimedean_sum_le_one_mul : ∀ a, T.exists_computable_theta_level {a} = 0)
    (na' : ∀ a, T'.exists_computable_theta_level {a} = 0) (ϱ : ℝ≥0) {η : ℝ} (hη : 0 < η) : Nonempty (NormalizedRankComparison 𝒲 h_arg_9097 T T' ϱ η) := by
  obtain ⟨C, l, hC, hn⟩ := exists_small_scaled_embedding T ϱ hη
  have h_loc_13343 := hC.pow_mul_mem_of_span_mul_le c hT
  have hg : C.transfer_invariant_valuation_predicate.paired_integrals_eq_diagonal = 1 := C.transfer_preserves_diagonal_integral.trans hm
  have cc := DescendingFiltration.coordinate_family_closed c h_loc_13343
  have cg := DescendingFiltration.auxiliary_family_closed h c c' h_loc_13343
  have mul_vec_mem_kernel : C.transfer_invariant_valuation_predicate.Indep (C.admissible_subspaces 𝒲) (C.invariant_subspaces h_arg_9097) := DescendingFiltration.valuation_families_indep h c h_loc_13343
  have hi : C.transfer_invariant_valuation_predicate.Indep (C.invariant_subspaces h_arg_9097) (C.admissible_subspaces 𝒲) := mul_vec_mem_kernel.symm
  have hl : |C.hom_congruence_of_trace_nondegenerate l| ≤ η :=
    (DescendingFiltration.abs_difference_le_directional_norm hm C l (by rw [Mri_100.residue_weight_eq_succ, m₀, mul_zero])).trans hn
  obtain ⟨D, l', hD, hn'⟩ := exists_small_scaled_embedding (C.filtration_map_preserves_condition T') ϱ hη
  have h_le_1648 := hD.pow_mul_mem_of_span_mul_le cg (hT'.filtration_map_preserves_condition C)
  have hl' : |D.hom_congruence_of_trace_nondegenerate l'| ≤ η :=
    (DescendingFiltration.abs_difference_le_directional_norm hg D l' (by rw [Mri_100.residue_weight_eq_succ, DescendingFiltration.filtration_map_preserves_coloring, m₀', mul_zero])).trans hn'
  have hf : ∀ {y y' : M.F}, satisfies_submodule_family 𝒲 y → satisfies_submodule_family h_arg_9097 y' →
      D.filtration_map_preserves_condition (C.valuation_of_directional_difference l y) ⊞₂ D.valuation_of_directional_difference l' (C.filtration_map_preserves_condition y') = D.valuation_of_directional_difference l' (C.valuation_of_directional_difference l (y ⊞₂ y')) := fun hy hy' => by
    rw [DescendingFiltration.directional_difference_add h c c' h_loc_13343 l hy hy', binary_sum_comm (C.valuation_of_directional_difference l _),
      DescendingFiltration.directional_difference_add hi cg cc h_le_1648 l' (hy'.filtration_map_preserves_condition C) (hy.valuation_of_directional_difference C l), binary_sum_comm]
  have hj : D.transfer_invariant_valuation_predicate.Indep (D.admissible_subspaces (C.invariant_subspaces h_arg_9097)) (D.invariant_subspaces (C.admissible_subspaces 𝒲)) := DescendingFiltration.valuation_families_indep hi cg h_le_1648
  refine ⟨⟨D.transfer_invariant_valuation_predicate, (DescendingFiltration.transfer_preserves_diagonal_integral D).trans hg, D.invariant_subspaces (C.admissible_subspaces 𝒲), D.admissible_subspaces (C.invariant_subspaces h_arg_9097),
    DescendingFiltration.auxiliary_family_closed hi cg cc h_le_1648, DescendingFiltration.coordinate_family_closed cg h_le_1648, hj.symm,
    fun y => D.filtration_map_preserves_condition (C.valuation_of_directional_difference l y), fun y => D.valuation_of_directional_difference l' (C.filtration_map_preserves_condition y), fun y hy => (hy.valuation_of_directional_difference C l).filtration_map_preserves_condition D,
    fun y hy => (hy.filtration_map_preserves_condition C).valuation_of_directional_difference D l', (DescendingFiltration.filtration_map_preserves_norm D _).trans_le hn, ?_, ?_, ?_⟩⟩
  · show isi_100 (D.valuation_of_directional_difference l' (C.filtration_map_preserves_condition (ϱ • T'))) ≤ η
    rwa [DescendingFiltration.filtration_map_smul]
  · intro ρ κ _ _ _ v wed_100 y y' β hy hy'
    show differentiable_at_jacobian_det v (fun i => D.filtration_map_preserves_condition (C.valuation_of_directional_difference l (y i)) ⊞₂ D.valuation_of_directional_difference l' (C.filtration_map_preserves_condition (y' i))) β ≤ _
    simp only [hf (hy _) (hy' _)]
    have e₁ := DescendingFiltration.jacobian_directional_upper_bound hg wed_100 D l' hl' (fun i => C.valuation_of_directional_difference l (y i ⊞₂ y' i)) β
    have e₂ := DescendingFiltration.jacobian_directional_upper_bound hm wed_100 C l hl (fun i => y i ⊞₂ y' i) β
    linarith
  · intro ρ κ _ _ _ v wed_100 y y' β hy hy' hσ L hL
    show L - _ ≤ differentiable_at_jacobian_det v (fun i => D.filtration_map_preserves_condition (C.valuation_of_directional_difference l (y i)) ⊞₂ D.valuation_of_directional_difference l' (C.filtration_map_preserves_condition (y' i))) β
    simp only [hf (hy _) (hy' _)]
    have s₁ : ∀ σ : ℝ≥0, L - Fintype.card ρ * η ≤
        differentiable_at_jacobian_det v (fun i => σ • C.filtration_map_preserves_condition T' ⊞₂ C.valuation_of_directional_difference l (y i ⊞₂ y' i)) β := fun σ => by
      have hw : ∀ i, σ • C.filtration_map_preserves_condition T' ⊞₂ C.valuation_of_directional_difference l (y i ⊞₂ y' i) = C.valuation_of_directional_difference l (y i ⊞₂ (σ • T' ⊞₂ y' i)) :=
          fun i => by
        rw [DescendingFiltration.directional_difference_add h c c' h_loc_13343 l (hy i) (hy' i),
          DescendingFiltration.directional_difference_add h c c' h_loc_13343 l (hy i) (hσ σ i),
          DescendingFiltration.filtration_map_add h c c' h_loc_13343 (hT'.smul c' σ) (hy' i), DescendingFiltration.filtration_map_smul,
          binary_sum_comm (C.valuation_of_directional_difference l (y i)),
          ← hi.independent_sum_assoc cg cc ((hT'.filtration_map_preserves_condition C).smul cg σ) ((hy' i).filtration_map_preserves_condition C) ((hy i).valuation_of_directional_difference C l),
          binary_sum_comm (C.valuation_of_directional_difference l (y i))]
      simp only [hw]
      refine DescendingFiltration.jacobian_perturbation_lower_bound hm wed_100 C l hl m₀ nonarchimedean_sum_le_one_mul hC _ β fun τ => ?_
      have e : ∀ i, τ • T ⊞₂ (y i ⊞₂ (σ • T' ⊞₂ y' i)) = τ • T ⊞₂ y i ⊞₂ (σ • T' ⊞₂ y' i) :=
        fun i => (h.independent_sum_assoc c c' (hT.smul c τ) (hy i) (hσ σ i)).symm
      simp only [e]
      exact hL τ σ
    have e₁ := DescendingFiltration.jacobian_perturbation_lower_bound hg wed_100 D l' hl' (by rw [DescendingFiltration.filtration_map_preserves_coloring, m₀'])
      (fun a => by rw [DescendingFiltration.theta_level_eq, na']) hD (fun i => C.valuation_of_directional_difference l (y i ⊞₂ y' i)) β s₁
    linarith

end Fin_101
end Ari_102
