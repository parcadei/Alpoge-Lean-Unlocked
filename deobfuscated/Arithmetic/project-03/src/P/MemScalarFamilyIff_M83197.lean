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

theorem identity_block_eq_power [DecidableEq ρ] (V : M.Sub Unit) : is_unit_of_specialized_block_matrix (1 : Matrix ρ ρ R) (fun _ => V) = V.pow ρ := by
  refine le_antisymm (Finset.sup_le fun i _ x hx => ?_) fun x hx => ?_
  · obtain ⟨w, hw, rfl⟩ := mem_scalar_family_iff.1 hx
    exact aeval_mem_submodule_pow.2 fun j => V.1.smul_mem _ hw
  · rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun i _ => ?_
    refine Finset.le_sup (f := fun i => homogeneous_gradient_estimate (fun j => (1 : Matrix ρ ρ R) j i) V) (Finset.mem_univ i) ?_
    refine mem_scalar_family_iff.2 ⟨x i, aeval_mem_submodule_pow.1 hx i, funext fun j => ?_⟩
    simp [Pi.single_apply, Matrix.one_apply]

theorem from_cols_identity_image_eq_sup [DecidableEq ρ] (v : Matrix ρ κ R) (U : κ → M.Sub Unit) (V : M.Sub Unit) :
    is_unit_of_specialized_block_matrix (Matrix.fromCols v (1 : Matrix ρ ρ R)) (Sum.elim U fun _ => V) = is_unit_of_specialized_block_matrix v U ⊔ V.pow ρ := by
  rw [← identity_block_eq_power, is_unit_of_specialized_block_matrix, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem map_specialized_block_matrix {N : int_102.{u} R} (ψ : M.Hom N) (v : Matrix ρ κ R) (U : κ → M.Sub Unit) :
    ψ.app ρ (is_unit_of_specialized_block_matrix v U) = is_unit_of_specialized_block_matrix v fun i => ψ.app Unit (U i) := by
  simp only [is_unit_of_specialized_block_matrix, map_finset_sup, Function.comp_def, ψ.map_gradient]

variable {I : Type} {N : I → int_102.{u} R}

private theorem eq_product_of_mem_iff {A : (wei_100 N).Sub ρ} {S : ∀ p, (N p).Sub ρ}
    (h : ∀ p (π : (wei_100 N).Hom (N p)), (∀ ι [Fintype ι] S, π.app ι (product_subobject_1 S) = S p) → π.app ρ A = S p) :
    A = product_subobject_1 S := by
  obtain ⟨S', rfl⟩ := product_submodule_bijective.2 A
  refine congrArg _ (funext fun p => ?_)
  obtain ⟨π, hπ⟩ := exists_product_projection (N := N) p
  rw [← h p π hπ, hπ]

theorem block_map_product (v : Matrix ρ κ R) (U : ∀ p, κ → (N p).Sub Unit) :
    is_unit_of_specialized_block_matrix v (fun i => product_subobject_1 fun p => U p i) = product_subobject_1 fun p => is_unit_of_specialized_block_matrix v (U p) :=
  eq_product_of_mem_iff fun p π hπ => by simp only [map_specialized_block_matrix, hπ]

theorem product_subobject_pow (V : ∀ p, (N p).Sub Unit) : (product_subobject_1 V).pow ρ = product_subobject_1 fun p => (V p).pow ρ :=
  eq_product_of_mem_iff fun p π hπ => by simp only [π.map_submodule_pow, hπ]
end Span

variable {T : Type} [Preorder T] (τ : OrderedShiftAction T)

theorem exists_projective_data_at_blowup_stage (𝓛 : Finset T) (n : ℝ) : ∃ (M : Fin_101.{0} ℤ) (U : T → M.Sub Unit), Monotone U ∧
    ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T), 𝓛.Nonempty → (∀ i, rooted_direction_relation 𝓛 (l i)) →
      Fin_101.eta_100 (M := M) (is_unit_of_specialized_block_matrix v fun i => U (l i)) = τ.r n v l := by
  obtain ⟨M, U, mono, -, h⟩ := (paired_coordinate_matrix τ 𝓛 n).exists_complete_strict_rank_quotient
  refine ⟨M, fun l => U l, mono.comp WithTop.coe_mono, fun v l h_arg_14030 hl => ?_⟩
  rw [← lifted_rank_eq_model_rank τ 𝓛 n h_arg_14030 hl v]
  refine Eq.trans (congrArg _ (Subtype.ext ?_)) (h (fun i => (l i : WithTop T)) v)
  rw [Fin_101.coe_finite_isup, is_unit_of_specialized_block_matrix, finset_sup_val, Finset.sup_univ_eq_iSup]

theorem shifted_family_relation_bound (𝓛 : Finset T) (n : ℝ) : ∃ (M : Fin_101.{0} ℤ) (U : T → M.Sub Unit), Monotone U ∧
    ∀ φ ≤ n, ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T), τ.sh (-φ) τ.o ∈ 𝓛 →
      (∀ i, l i ∈ 𝓛) →
      M.rel (is_unit_of_specialized_block_matrix v fun i => U (l i)) ((U (τ.sh (-φ) τ.o)).pow ρ) = ENNReal.ofReal (τ.r φ v l) := by
  classical
  obtain ⟨M, U, mono, h⟩ := exists_projective_data_at_blowup_stage τ 𝓛 n
  refine ⟨M, U, mono, fun φ hφ ρ κ _ _ v l ho hl => ?_⟩
  have weight_sequence_bounds : ∀ {κ : Type} [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → T), (∀ i, l i ∈ 𝓛) →
      Fin_101.eta_100 (M := M) (is_unit_of_specialized_block_matrix v (fun i => U (l i)) ⊔ (U (τ.sh (-φ) τ.o)).pow ρ) =
        τ.r φ v l + Fintype.card ρ * (n - φ) := fun v l hl => by
    rw [← from_cols_identity_image_eq_sup, ← τ.rank_from_cols_identity φ n hφ, ← h _ _ ⟨_, ho⟩]
    · congr 2
      ext1 (i | j) <;> rfl
    · rintro (i | j)
      exacts [⟨⟨_, hl i⟩, le_rfl⟩, ⟨⟨_, ho⟩, le_rfl⟩]
  have empty := weight_sequence_bounds (0 : Matrix ρ Empty ℤ) Empty.elim fun i => i.elim
  rw [is_unit_of_specialized_block_matrix, Finset.univ_eq_empty, Finset.sup_empty, bot_sup_eq, τ.rank_eq_zero_of_is_empty, zero_add] at empty
  rw [Fin_101.rel_eq_of_real, Con_101.rel_eq_val_sup_sub, Fin_101.val_eq_ratio_multiplier, Fin_101.val_eq_ratio_multiplier, empty]
  exact congrArg _ (sub_eq_of_eq_add (weight_sequence_bounds v l hl))

end Ari_102.MatrixSubmodules_3
