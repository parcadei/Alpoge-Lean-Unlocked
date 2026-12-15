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

theorem satisfies_submodule_family.exists_bounded_local_ideal_expansion (c : int_102.Closed_1 𝒲) : satisfies_submodule_family 𝒲 0 := fun a => by
  rw [Mri_100.zero_step]
  split_ifs
  exacts [c.smul_differential_mem_top Unit, c.bot Unit]
theorem satisfies_submodule_family.smul (c : int_102.Closed_1 𝒲) {y : M.F} (hy : satisfies_submodule_family 𝒲 y) (t : ℝ≥0) : satisfies_submodule_family 𝒲 (t • y) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [MetricCone.nnreal_zero_smul]; exact satisfies_submodule_family.exists_bounded_local_ideal_expansion c
  · exact fun a => Mri_100.smul_step_bounds ht y a ▸ hy _
theorem satisfies_submodule_family.valuation_of_directional_difference (C : M.DescendingFiltration) (c : Fin C.n → ℝ) {y : M.F} (hy : satisfies_submodule_family 𝒲 y) :
    satisfies_submodule_family (C.admissible_subspaces 𝒲) (C.valuation_of_directional_difference c y) := fun _ => ⟨_, fun _ => hy _, rfl⟩
theorem satisfies_submodule_family.filtration_map_preserves_condition (C : M.DescendingFiltration) {y : M.F} (hy : satisfies_submodule_family 𝒲 y) : satisfies_submodule_family (C.invariant_subspaces 𝒲) (C.filtration_map_preserves_condition y) :=
  fun _ => ⟨_, hy _, rfl⟩

def DescendingFiltration.ThetaRelationEmbedding (C : M.DescendingFiltration) (z : M.F) : Prop := ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a
theorem DescendingFiltration.ThetaRelationEmbedding.pow_mul_mem_of_span_mul_le {C : M.DescendingFiltration} {z : M.F} (hC : C.ThetaRelationEmbedding z) (c : int_102.Closed_1 𝒲) (hz : satisfies_submodule_family 𝒲 z) (j) :
    C.c j ∈ 𝒲 Unit := by
  rcases hC j with e | e | ⟨a, e⟩ <;> rw [e]
  exacts [c.smul_differential_mem_top Unit, c.bot Unit, hz a]
theorem exists_small_scaled_embedding (T : M.F) (ϱ : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    ∃ (C : M.DescendingFiltration) (c : Fin C.n → ℝ), C.ThetaRelationEmbedding T ∧ isi_100 (C.valuation_of_directional_difference c (ϱ • T)) ≤ η := by
  obtain ⟨C, c, hC, hc⟩ := exists_step_approximation (ϱ • T) hη
  refine ⟨C, c, fun j => ?_, hc⟩
  rcases hC j with e | e | ⟨a, e⟩
  exacts [.inl e, .inr (.inl e), by
    rcases eq_or_ne ϱ 0 with rfl | h
    · rw [e, MetricCone.nnreal_zero_smul, Mri_100.zero_step]
      split_ifs <;> simp
    · exact .inr (.inr ⟨_, e.trans (Mri_100.smul_step_bounds h T a)⟩)]

variable (h : M.Indep 𝒲 h_arg_9097) (c : int_102.Closed_1 𝒲) (c' : int_102.Closed_1 h_arg_9097)
include h c c'
theorem Indep.independent_sum_assoc {x y z : M.F} (hx : satisfies_submodule_family 𝒲 x) (hy : satisfies_submodule_family 𝒲 y) (hz : satisfies_submodule_family h_arg_9097 z) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  refine Mri_100.filtration_add_assoc_of_distrib fun s a t => ?_
  induction s using Finset.cons_induction with
  | empty => simp
  | cons b s hb ih =>
    have mem : (s.sup fun b => x.step b ⊓ y.step (a - b)) ∈ 𝒲 Unit :=
      Finset.sup_induction (c.bot Unit) c.sup fun _ _ => c.inf _ (hx _) _ (hy _)
    have e := h.sup_inf_power_distrib c c' (c.inf _ (hx b) _ (hy (a - b))) mem (hz t)
    rw [pow_unit_1] at e
    rw [Finset.sup_cons, Finset.sup_cons, e]
    exact sup_le_sup_left ih _

variable {C : M.DescendingFiltration} (hC : ∀ j, C.c j ∈ 𝒲 Unit)
include hC
theorem DescendingFiltration.directional_difference_add (l : Fin C.n → ℝ) {y z : M.F} (hy : satisfies_submodule_family 𝒲 y) (hz : satisfies_submodule_family h_arg_9097 z) :
    C.valuation_of_directional_difference l (y ⊞₂ z) = C.valuation_of_directional_difference l y ⊞₂ C.filtration_map_preserves_condition z := by
  rw [← C.eq_zero_of_disjoint_supports, C.homogeneous_circuit_comparison l 0 fun j a b => DescendingFiltration.inf_transfer_le_transfer_inf h c c' hC j (hy a) (hz b), add_zero]
theorem DescendingFiltration.filtration_map_add {y z : M.F} (hy : satisfies_submodule_family h_arg_9097 y) (hz : satisfies_submodule_family h_arg_9097 z) :
    C.filtration_map_preserves_condition (y ⊞₂ z) = C.filtration_map_preserves_condition y ⊞₂ C.filtration_map_preserves_condition z := by
  refine (Mri_100.sum_eq_of_projection_add (fun a b => ?_) (by simp only [C.filtration_map_preserves_coloring, Mri_100.filtration_sum_projection, le_refl])).symm
  rw [C.filtration_map_step, C.filtration_map_step, C.filtration_map_step, ← DescendingFiltration.filtration_subspace_map_inf_1 h c c' hC (hy a) (hz b)]
  exact (C.filtration_subspace_map Unit).monotone (Mri_100.inf_step_le_sum_step_1 y z a b)
end Classes

section Degree
variable {K : Type} [Field K] {M : Fin_101.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ]
  {v : Matrix ρ κ ℤ} (hm : M.paired_integrals_eq_diagonal = 1) (wed_100 : integer_matrix_condition_4 v) (C : M.DescendingFiltration) (l : Fin C.n → ℝ)
include hm

theorem DescendingFiltration.abs_difference_le_directional_norm {V : M.F} (hV : V.mul_volume_ball_le_lintegral_of_circle_average = 0) : |C.hom_congruence_of_trace_nondegenerate l| ≤ isi_100 (C.valuation_of_directional_difference l V) := by
  have := Mri_100.abs_coordinate_le_norm (L := C.transfer_invariant_valuation_predicate.Sub Unit) (C.transfer_preserves_diagonal_integral.trans hm) (C.valuation_of_directional_difference l V)
  rwa [C.directional_difference_projection, hV, zero_sub, abs_neg] at this

include wed_100
theorem DescendingFiltration.jacobian_filtration_bound (y : κ → M.F) (β : κ → ℝ) :
    differentiable_at_jacobian_det v (fun i => C.valuation_of_directional_difference l (y i)) β = differentiable_at_jacobian_det v (fun i => C.filtration_map_preserves_condition (y i)) β - Fintype.card ρ * C.hom_congruence_of_trace_nondegenerate l := by
  have h₁ := jacobian_det_projection_bound (C.transfer_preserves_diagonal_integral.trans hm) wed_100 (C.valuation_of_directional_difference l 0) (fun i => C.valuation_of_directional_difference 0 (y i)) β
  have h₂ := jacobian_det_projection_bound (C.transfer_preserves_diagonal_integral.trans hm) wed_100 (C.valuation_of_directional_difference (-l) 0) (fun i => C.valuation_of_directional_difference l (y i)) β
  have e : C.hom_congruence_of_trace_nondegenerate (-l) = -C.hom_congruence_of_trace_nondegenerate l := by simp [DescendingFiltration.hom_congruence_of_trace_nondegenerate]
  simp only [C.directional_difference_add_1, add_zero, neg_add_cancel, C.directional_difference_projection, Mri_100.projection_eq_zero_of_galois, e] at h₁ h₂
  simp only [C.eq_zero_of_disjoint_supports] at h₁ h₂
  linarith

variable {η : ℝ} (hη : |C.hom_congruence_of_trace_nondegenerate l| ≤ η)
include hη
theorem DescendingFiltration.jacobian_directional_upper_bound (y : κ → M.F) (β : κ → ℝ) :
    differentiable_at_jacobian_det v (fun i => C.valuation_of_directional_difference l (y i)) β ≤ differentiable_at_jacobian_det v y β + Fintype.card ρ * η := by
  have h₁ : differentiable_at_jacobian_det v (fun i => C.filtration_map_preserves_condition (y i)) β ≤ differentiable_at_jacobian_det v y β := jacobian_bound_map_le hm wed_100 C.measure_preserving_transfer_1 y β
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.1 hη).1 (Nat.cast_nonneg (α := ℝ) (Fintype.card ρ))
  rw [C.jacobian_filtration_bound hm wed_100]
  linarith
theorem DescendingFiltration.jacobian_perturbation_lower_bound {T : M.F} (hT : T.mul_volume_ball_le_lintegral_of_circle_average = 0) (nonarchimedean_sum_le_one_mul : ∀ a, T.exists_computable_theta_level {a} = 0) (hC : C.ThetaRelationEmbedding T) (y : κ → M.F)
    (β : κ → ℝ) {L : ℝ} (hL : ∀ τ : ℝ≥0, L ≤ differentiable_at_jacobian_det v (fun i => τ • T ⊞₂ y i) β) :
    L - Fintype.card ρ * η ≤ differentiable_at_jacobian_det v (fun i => C.valuation_of_directional_difference l (y i)) β := by
  have h₁ : L ≤ differentiable_at_jacobian_det v (fun i => C.filtration_map_preserves_condition (y i)) β := le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨τ, hτ⟩ := (eventually_scaled_jacobian_bound hm wed_100 hT nonarchimedean_sum_le_one_mul C hC y β ε hε).exists
    exact (hL τ).trans hτ
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.1 hη).2 (Nat.cast_nonneg (α := ℝ) (Fintype.card ρ))
  rw [C.jacobian_filtration_bound hm wed_100]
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
  obtain ⟨C, l, hC, hl⟩ := exists_small_scaled_embedding T ϱ hη
  obtain ⟨C', l', hC', hl'⟩ := exists_small_scaled_embedding (C.filtration_map_preserves_condition T') ϱ hη
  have polynomial_scale_index := hC.pow_mul_mem_of_span_mul_le c hT
  have hm₁ := C.transfer_preserves_diagonal_integral.trans hm
  have h₁ : C.transfer_invariant_valuation_predicate.Indep (C.invariant_subspaces h_arg_9097) (C.admissible_subspaces 𝒲) := Indep.symm (DescendingFiltration.valuation_families_indep h c polynomial_scale_index)
  have c₁ := DescendingFiltration.coordinate_family_closed c polynomial_scale_index
  have c₁' := DescendingFiltration.auxiliary_family_closed h c c' polynomial_scale_index
  have h_loc_1961 := hC'.pow_mul_mem_of_span_mul_le c₁' (hT'.filtration_map_preserves_condition C)
  have norm_kronecker_eq_mul : |C.hom_congruence_of_trace_nondegenerate l| ≤ η := (C.abs_difference_le_directional_norm hm l (by rw [Mri_100.residue_weight_eq_succ, m₀, mul_zero])).trans hl
  have coordinate_relation_of_dependence : |C'.hom_congruence_of_trace_nondegenerate l'| ≤ η :=
    (C'.abs_difference_le_directional_norm hm₁ l' (by rw [Mri_100.residue_weight_eq_succ, C.filtration_map_preserves_coloring, m₀', mul_zero])).trans hl'
  have split : ∀ {y y' : M.F}, satisfies_submodule_family 𝒲 y → satisfies_submodule_family h_arg_9097 y' →
      C'.filtration_map_preserves_condition (C.valuation_of_directional_difference l y) ⊞₂ C'.valuation_of_directional_difference l' (C.filtration_map_preserves_condition y') = C'.valuation_of_directional_difference l' (C.valuation_of_directional_difference l (y ⊞₂ y')) := fun hy hy' => by
    rw [DescendingFiltration.directional_difference_add h c c' polynomial_scale_index l hy hy', binary_sum_comm (C.valuation_of_directional_difference l _),
      DescendingFiltration.directional_difference_add h₁ c₁' c₁ h_loc_1961 l' (hy'.filtration_map_preserves_condition C) (hy.valuation_of_directional_difference C l), binary_sum_comm]
  refine ⟨{
    N := C'.transfer_invariant_valuation_predicate
    mass := C'.transfer_preserves_diagonal_integral.trans hm₁
    𝒱 := C'.invariant_subspaces (C.admissible_subspaces 𝒲)
    submodule_sets := C'.admissible_subspaces (C.invariant_subspaces h_arg_9097)
    closed := DescendingFiltration.auxiliary_family_closed h₁ c₁' c₁ h_loc_1961
    closed' := DescendingFiltration.coordinate_family_closed c₁' h_loc_1961
    indep := Indep.symm (DescendingFiltration.valuation_families_indep h₁ c₁' h_loc_1961)
    G y := C'.filtration_map_preserves_condition (C.valuation_of_directional_difference l y)
    G' y := C'.valuation_of_directional_difference l' (C.filtration_map_preserves_condition y)
    steps y hy := (hy.valuation_of_directional_difference C l).filtration_map_preserves_condition C'
    steps' y hy := (hy.filtration_map_preserves_condition C).valuation_of_directional_difference C' l'
    small := (C'.filtration_map_preserves_norm _).trans_le hl
    homogeneous_system_change_of_basis := by rwa [C.filtration_map_smul]
    upper := fun wed_100 y y' β hy hy' => ?_
    lower := fun wed_100 y y' β hy hy' hs L hL => ?_ }⟩
  · simp only [fun i => split (hy i) (hy' i)]
    linarith [C'.jacobian_directional_upper_bound hm₁ wed_100 l' coordinate_relation_of_dependence (fun i => C.valuation_of_directional_difference l (y i ⊞₂ y' i)) β,
      C.jacobian_directional_upper_bound hm wed_100 l norm_kronecker_eq_mul (fun i => y i ⊞₂ y' i) β]
  · simp only [fun i => split (hy i) (hy' i)]
    rw [two_mul, ← sub_sub]
    refine C'.jacobian_perturbation_lower_bound hm₁ wed_100 l' coordinate_relation_of_dependence ((C.filtration_map_preserves_coloring T').trans m₀') (fun a => by rw [C.theta_level_eq, na']) hC' _ β
      fun σ => ?_
    have e : ∀ i, σ • C.filtration_map_preserves_condition T' ⊞₂ C.valuation_of_directional_difference l (y i ⊞₂ y' i) = C.valuation_of_directional_difference l (y i ⊞₂ (σ • T' ⊞₂ y' i)) := fun i => by
      rw [DescendingFiltration.directional_difference_add h c c' polynomial_scale_index l (hy i) (hy' i), DescendingFiltration.directional_difference_add h c c' polynomial_scale_index l (hy i) (hs σ i),
        DescendingFiltration.filtration_map_add h c c' polynomial_scale_index (hT'.smul c' σ) (hy' i), C.filtration_map_smul, binary_sum_comm (C.valuation_of_directional_difference l _),
        binary_sum_comm (C.valuation_of_directional_difference l _),
        h₁.independent_sum_assoc c₁' c₁ ((hT'.filtration_map_preserves_condition C).smul c₁' σ) ((hy' i).filtration_map_preserves_condition C) ((hy i).valuation_of_directional_difference C l)]
    simp only [e]
    refine C.jacobian_perturbation_lower_bound hm wed_100 l norm_kronecker_eq_mul m₀ nonarchimedean_sum_le_one_mul hC _ β fun τ => ?_
    simp only [fun i => (h.independent_sum_assoc c c' (hT.smul c τ) (hy i) (hs σ i)).symm]
    exact hL τ σ

end Fin_101
end Ari_102
