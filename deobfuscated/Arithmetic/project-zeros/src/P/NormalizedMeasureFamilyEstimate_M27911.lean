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
  let a' : κ → Option ({a // ¬Z a} × ℝ) := fun k =>
    (a k).bind fun p => if h : Z p.1 then none else some (⟨p.1, h⟩, p.2)
  refine ⟨Matrix.of fun j k => if (a k).elim False fun p => Z p.1 ∧ 0 < p.2 then 0 else w j k,
    a', fun P y hy => ?_⟩
  rw [hw, integral_matrix_block_compatibility]
  unfold int_102.Sub.is_unit_of_specialized_block_matrix
  refine Finset.sup_congr rfl fun k _ => ?_
  rcases hk : a k with _ | ⟨b, t⟩
  · simp [a', hk, cast_int_matrix]
  rcases le_or_gt t 0 with ht | ht <;> by_cases hb : Z b <;>
    simp [a', hk, hb, ht, not_lt.2, not_le.2, indexed_level_subspace, hy b, Mri_100.zero_step, int_102.Sub.homogeneous_gradient_estimate, cast_int_matrix,
      show Matrix.of (fun (_ : ρ) (_ : Unit) => (0 : ℚ)) = 0 from rfl]

theorem normalized_measure_family_estimate {I : Type*} (l : Filter I) (M : I → Fin_101.{u} ℚ) (hM : ∀ i, (M i).paired_integrals_eq_diagonal = 1)
    (y : ∀ i, A → (M i).F) (N : Fin_101.{u} ℚ) (hN : N.paired_integrals_eq_diagonal = 1) (z : A → N.F) (Z : A → Prop) {a₀ : A} (h₀ : Z a₀)
    (hy : ∀ i a, Z a → y i a = 0) (hz : ∀ a, Z a → z a = 0) (nonarchimedean_sum_le_one_mul : ∀ a, ¬Z a → ∀ b, (z a).exists_computable_theta_level {b} = 0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → A) (β : κ → ℝ),
      integer_matrix_condition_4 v → Tendsto (fun i => differentiable_at_jacobian_det v (fun k => y i (a k)) β) l (𝓝 (differentiable_at_jacobian_det v (fun k => z (a k)) β)))
    (v : Matrix ρ κ ℚ) (a : κ → Option (A × ℝ)) :
    Tendsto (fun i => Fin_101.eta_100 (M := M i) (int_102.Sub.is_unit_of_specialized_block_matrix v fun k => (a k).elim ⊤ (indexed_level_subspace (y i)))) l
      (𝓝 (Fin_101.eta_100 (M := N) (int_102.Sub.is_unit_of_specialized_block_matrix v fun k => (a k).elim ⊤ (indexed_level_subspace z)))) := by
  obtain ⟨v', a', hs⟩ := specialized_block_unit_of_kernel.{u} Z v a
  let y' : ∀ i, {a // ¬Z a} → (M i).F := fun i b => y i b.1
  let z' : {a // ¬Z a} → N.F := fun b => z b.1
  have key : Tendsto (fun i => Fin_101.eta_100 (matrix_subspace v' fun k => (a' k).elim ⊤ (indexed_level_subspace (y' i)))) l
      (𝓝 (Fin_101.eta_100 (matrix_subspace v' fun k => (a' k).elim ⊤ (indexed_level_subspace z')))) := by
    refine integrable_of_atomless_limit l M hM y' N hN z' (fun b => nonarchimedean_sum_le_one_mul b.1 b.2) ?_ v' a'
    intro ρ' κ' _ _ _ w c β hw
    convert h w (fun k => (c k).elim a₀ Subtype.val) β hw using 3 <;>
      funext k <;> cases c k <;> simp [y', z', hy, hz, h₀]
  rw [hs N z hz]
  exact key.congr fun i => by rw [hs (M i) (y i) (hy i)]

theorem jacobian_det_map_cone {K : Type} [Field K] {M N : Fin_101.{u} K} {φ : M.toint_102.Hom N.toint_102} (hφ : Fin_101.is_measure_preserving φ)
    (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) :
    differentiable_at_jacobian_det v (fun k => Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (y k)) β = differentiable_at_jacobian_det v y β := by
  have e : ∀ U : κ → M.Sub Unit, matrix_subspace v (fun k => φ.app Unit (U k)) = φ.app ρ (matrix_subspace v U) := fun U => by
    simp only [matrix_subspace, hφ.app_finite_sup, int_102.Hom.map_gradient]
  simp only [differentiable_at_jacobian_det, weighted_matrix_bound_1, Fin_101.map_filtration_step_2, e, hφ ρ]

end Ari_102.is_admissible_residue_matrix
