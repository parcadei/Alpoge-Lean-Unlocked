module
public import P.CyclicKernelRankNonneg_M87908

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.MatrixSubmodules_3
open int_102 int_102.Sub
universe u

section Span
variable {R : Type} [CommRing R] {M : int_102.{u} R} {ρ κ : Type} [Fintype ρ] [Fintype κ]

private theorem mem_scalar_family_iff {v : ρ → R} {U : M.Sub Unit} {x : ρ → M.W} :
    x ∈ (homogeneous_gradient_estimate v U).1 ↔ ∃ y ∈ U.1, (fun k => v k • y ()) = x := by
  simp [homogeneous_gradient_estimate, Sub.map, funext_iff, binary_map_apply_eq_sum]

theorem identity_block_eq_power [DecidableEq ρ] (V : M.Sub Unit) : is_unit_of_specialized_block_matrix (1 : Matrix ρ ρ R) (fun _ => V) = V.pow ρ := by
  have ten_101 : ∀ x : ρ → M.W, x ∈ (V.pow ρ).1 ↔ ∀ k, (fun _ : Unit => x k) ∈ V.1 := fun x => by
    simp only [Sub.pow, Submodule.mem_iInf, Submodule.mem_comap]
    rfl
  apply le_antisymm
  · refine Finset.sup_le fun i _ x hx => ?_
    obtain ⟨y, hy, rfl⟩ := mem_scalar_family_iff.1 hx
    exact (ten_101 _).2 fun k => V.1.smul_mem ((1 : Matrix ρ ρ R) k i) hy
  · intro x hx
    rw [show x = ∑ k, fun j => (1 : Matrix ρ ρ R) j k • x k by
      funext j
      simp [Finset.sum_apply, Matrix.one_apply]]
    refine Submodule.sum_mem _ fun k _ => ?_
    exact Finset.le_sup (f := fun i => homogeneous_gradient_estimate (fun j => (1 : Matrix ρ ρ R) j i) V) (Finset.mem_univ k)
      (mem_scalar_family_iff.2 ⟨_, (ten_101 x).1 hx k, rfl⟩)

theorem from_cols_identity_image_eq_sup [DecidableEq ρ] (v : Matrix ρ κ R) (U : κ → M.Sub Unit) (V : M.Sub Unit) :
    is_unit_of_specialized_block_matrix (Matrix.fromCols v (1 : Matrix ρ ρ R)) (Sum.elim U fun _ => V) = is_unit_of_specialized_block_matrix v U ⊔ V.pow ρ := by
  rw [← identity_block_eq_power]
  simp only [is_unit_of_specialized_block_matrix, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem map_specialized_block_matrix {N : int_102.{u} R} (ψ : M.Hom N) (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    ψ.app ρ (is_unit_of_specialized_block_matrix v U) = is_unit_of_specialized_block_matrix v fun i => ψ.app Unit (U i) := by
  simp only [is_unit_of_specialized_block_matrix, Hom.map_finset_sup_2, Hom.map_gradient]

variable {I : Type} {N : I → int_102.{u} R}

theorem block_map_product (v : Matrix ρ κ R) (U : ∀ p, κ → (N p).Sub Unit) :
    is_unit_of_specialized_block_matrix v (fun i => product_subobject_1 fun p => U p i) = product_subobject_1 fun p => is_unit_of_specialized_block_matrix v (U p) := by
  simp only [is_unit_of_specialized_block_matrix, homogeneous_gradient_estimate, ← product_subobject_commutes_with_map]
  exact (map_finset_sup (⟨⟨product_subobject_1, product_subobject_sup⟩, product_subobject_bot_1⟩ : SupBotHom (∀ p, (N p).Sub ρ) _) _ _).symm.trans
    (congrArg product_subobject_1 (funext fun p => Finset.sup_apply _ _ p))

theorem product_subobject_pow (V : ∀ p, (N p).Sub Unit) : (product_subobject_1 V).pow ρ = product_subobject_1 fun p => (V p).pow ρ := by
  simp only [weighted_pow_eq_aeval, ← product_subobject_matrix_map]
  exact (map_finset_inf (⟨⟨product_subobject_1, product_subobject_inf_1⟩, product_subobject_top_1⟩ : InfTopHom (∀ p, (N p).Sub ρ) _) _ _).symm.trans
    (congrArg product_subobject_1 (funext fun p => Finset.inf_apply _ _ p))
end Span

variable {T : Type} [Preorder T] (τ : OrderedShiftAction T)

theorem exists_projective_data_at_blowup_stage (𝓛 : Finset T) (n : ℝ) : ∃ (M : Fin_101.{0} ℤ) (U : T → M.Sub Unit), Monotone U ∧
    ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T), 𝓛.Nonempty → (∀ i, rooted_direction_relation 𝓛 (l i)) →
      Fin_101.eta_100 (M := M) (is_unit_of_specialized_block_matrix v fun i => U (l i)) = τ.r n v l := by
  obtain ⟨M, U, hU, -, hlg⟩ := (paired_coordinate_matrix τ 𝓛 n).exists_complete_strict_rank_quotient
  refine ⟨M, fun l => U l, hU.comp WithTop.coe_mono, fun v l h_arg_14030 hl => ?_⟩
  have h := hlg (fun i => (l i : WithTop T)) v
  rw [← Finset.sup_univ_eq_iSup] at h
  rw [is_unit_of_specialized_block_matrix, h, ← lifted_rank_eq_model_rank τ 𝓛 n h_arg_14030 hl v]
  rfl

theorem shifted_family_relation_bound (𝓛 : Finset T) (n : ℝ) : ∃ (M : Fin_101.{0} ℤ) (U : T → M.Sub Unit), Monotone U ∧
    ∀ φ ≤ n, ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T), τ.sh (-φ) τ.o ∈ 𝓛 →
      (∀ i, l i ∈ 𝓛) →
      M.rel (is_unit_of_specialized_block_matrix v fun i => U (l i)) ((U (τ.sh (-φ) τ.o)).pow ρ) = ENNReal.ofReal (τ.r φ v l) := by
  obtain ⟨M, U, hU, hlg⟩ := exists_projective_data_at_blowup_stage τ 𝓛 n
  refine ⟨M, U, hU, fun φ hφ ρ κ _ _ v l hw hl => ?_⟩
  classical
  set w := τ.sh (-φ) τ.o
  have key : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq ρ] (v : Matrix ρ κ ℤ) (l : κ → T),
      (∀ i, l i ∈ 𝓛) → Fin_101.eta_100 (M := M) (is_unit_of_specialized_block_matrix v (fun i => U (l i)) ⊔ (U w).pow ρ) =
        τ.r φ v l + Fintype.card ρ * (n - φ) := by
    intro ρ κ _ _ _ v l hl
    rw [← from_cols_identity_image_eq_sup, ← τ.rank_from_cols_identity φ n hφ v l, ← hlg _ _ ⟨w, hw⟩]
    · congr 2
      funext i
      cases i <;> rfl
    · rintro (i | i)
      exacts [⟨⟨_, hl i⟩, le_rfl⟩, ⟨⟨_, hw⟩, le_rfl⟩]
  have hw1 : Fin_101.eta_100 (M := M) (U w) = n - φ := by
    have h := key (ρ := Unit) (κ := Empty) (fun _ e => e.elim) (fun e => e.elim) (fun e => e.elim)
    have hr := τ.rank_eq_zero_of_is_empty φ (fun (_ : Unit) (e : Empty) => (e.elim : ℤ)) fun e => (e.elim : T)
    simpa [is_unit_of_specialized_block_matrix, hr, Fin_101.matrix_bounds_of_pow] using h
  rw [Fin_101.rel_eq_of_real, Con_101.rel_eq_val_sup_sub, Fin_101.val_eq_ratio_multiplier, Fin_101.val_eq_ratio_multiplier, key v l hl, Fin_101.matrix_bounds_of_pow, hw1,
    add_sub_cancel_right]

end Ari_102.MatrixSubmodules_3
