module

public import P.ThetaFunctionalEq_M21999

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace Ari_102.is_admissible_residue_matrix
universe u

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {A : Type}

private theorem specialized_block_unit_of_kernel (Z : A → Prop) (v : Matrix ρ κ ℚ) (a : κ → Option (A × ℝ)) :
    ∃ (v' : Matrix ρ κ ℤ) (a' : κ → Option ({a // ¬Z a} × ℝ)), ∀ (P : Fin_101.{u} ℚ) (y : A → P.F),
      (∀ a, Z a → y a = 0) → int_102.Sub.is_unit_of_specialized_block_matrix v (fun k => (a k).elim ⊤ (indexed_level_subspace y)) =
        matrix_subspace v' fun k => (a' k).elim ⊤ (indexed_level_subspace fun a => y a.1) := by
  classical
  obtain ⟨w, hw⟩ := exists_integer_polynomial_span_multiple.{u} v
  refine ⟨fun j k => if ∃ p ∈ a k, Z p.1 ∧ 0 < p.2 then 0 else w j k,
    fun k => (a k).bind fun p => if h : Z p.1 then none else some (⟨p.1, h⟩, p.2), fun P y hy => ?_⟩
  rw [hw, ← integral_matrix_block_compatibility]
  refine iSup_congr fun k => ?_
  beta_reduce
  rcases a k with _ | ⟨x, b⟩
  · simp
  by_cases hx : Z x
  · rcases le_or_gt b 0 with hb | hb
    · simp [hx, hb, hb.not_gt, indexed_level_subspace, hy x hx, Mri_100.zero_step]
    · simp only [hx, hb, hb.not_ge, indexed_level_subspace, hy x hx, Mri_100.zero_step, Option.elim_some, Option.mem_def,
        Option.some.injEq, exists_eq_left', and_self, ite_true, ite_false, Int.cast_zero, int_102.Sub.homogeneous_gradient_estimate,
        int_102.Sub.map_bot_1]
      exact (int_102.Sub.map_zero_matrix _).symm
  · simp [hx, indexed_level_subspace]

theorem normalized_measure_family_estimate {I : Type*} (l : Filter I) (M : I → Fin_101.{u} ℚ) (hM : ∀ i, (M i).paired_integrals_eq_diagonal = 1)
    (y : ∀ i, A → (M i).F) (N : Fin_101.{u} ℚ) (hN : N.paired_integrals_eq_diagonal = 1) (z : A → N.F) (Z : A → Prop) {a₀ : A} (h₀ : Z a₀)
    (hy : ∀ i a, Z a → y i a = 0) (hz : ∀ a, Z a → z a = 0) (nonarchimedean_sum_le_one_mul : ∀ a, ¬Z a → ∀ b, (z a).exists_computable_theta_level {b} = 0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → A) (β : κ → ℝ),
      integer_matrix_condition_4 v → Tendsto (fun i => differentiable_at_jacobian_det v (fun k => y i (a k)) β) l (𝓝 (differentiable_at_jacobian_det v (fun k => z (a k)) β)))
    (v : Matrix ρ κ ℚ) (a : κ → Option (A × ℝ)) :
    Tendsto (fun i => Fin_101.eta_100 (M := M i) (int_102.Sub.is_unit_of_specialized_block_matrix v fun k => (a k).elim ⊤ (indexed_level_subspace (y i)))) l
      (𝓝 (Fin_101.eta_100 (M := N) (int_102.Sub.is_unit_of_specialized_block_matrix v fun k => (a k).elim ⊤ (indexed_level_subspace z)))) := by
  obtain ⟨v', a', e⟩ := specialized_block_unit_of_kernel.{u} Z v a
  rw [e N z hz]
  refine (integrable_of_atomless_limit (A := {a // ¬Z a}) l M hM (fun i a => y i a.1) N hN (fun a => z a.1)
    (fun a => nonarchimedean_sum_le_one_mul a.1 a.2) (fun w c β hw => ?_) v' a').congr fun i => by rw [e (M i) (y i) (hy i)]
  have read : ∀ {P : Fin_101.{u} ℚ} (x : A → P.F), x a₀ = 0 →
      (fun k => (c k).elim 0 fun a => x a.1) = fun k => x ((c k).elim a₀ Subtype.val) := fun x hx =>
    funext fun k => by cases c k <;> simp [hx]
  rw [read z (hz a₀ h₀)]
  exact (h w _ β hw).congr fun i => by rw [read (y i) (hy i a₀ h₀)]

theorem jacobian_det_map_cone {K : Type} [Field K] {M N : Fin_101.{u} K} {φ : M.toint_102.Hom N.toint_102} (hφ : Fin_101.is_measure_preserving φ)
    (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) :
    differentiable_at_jacobian_det v (fun k => Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (y k)) β = differentiable_at_jacobian_det v y β := by
  refine integral_congr_ae (.of_forall fun b => ?_)
  simp only [weighted_matrix_bound_1, integral_matrix_block_compatibility, int_102.Sub.is_unit_of_specialized_block_matrix, Fin_101.map_filtration_step_2, ← φ.map_gradient, ← φ.map_finset_sup_2, hφ ρ]

end Ari_102.is_admissible_residue_matrix
