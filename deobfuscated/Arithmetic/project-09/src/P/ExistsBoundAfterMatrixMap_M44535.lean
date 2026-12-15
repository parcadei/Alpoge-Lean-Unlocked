module

public import P.ExistsGeometricBoundOfGenerators_M31590

@[expose] public section

open scoped BigOperators TensorProduct
noncomputable section
namespace Ari_102.ProjectiveMatrix
open int_102
universe u
set_option linter.unusedSectionVars false

variable {K K' F : Type} [Field K] [Field K'] [Field F] [Algebra K K'] [Algebra K F] [Algebra F K']
  [IsScalarTower K F K'] {n ι κ : Type} [Fintype n] [DecidableEq n] [Fintype ι] [Fintype κ]

def eval_eq_zero_of_aeval_eq_zero_of_indep (K' : Type) [Field K'] [Algebra K K'] {W : Type u} [AddCommGroup W] [Module K W]
    (A : Submodule K (ι → W)) : Submodule K' (ι → K' ⊗[K] W) where
  carrier := {y | ∀ l : K' →ₗ[K] K, (fun i => exists_geometric_bound_of_generators l (y i)) ∈ A}
  add_mem' ha hb l := by simp only [Pi.add_apply, map_add]; exact A.add_mem (ha l) (hb l)
  zero_mem' l := by simp only [Pi.zero_apply, map_zero]; exact A.zero_mem
  smul_mem' c y hy l := by simpa only [Pi.smul_apply, generator_bound_comp_mul_left] using hy _

omit [Fintype ι] in
theorem base_change_mem {W : Type u} [AddCommGroup W] [Module K W] {A : Submodule K (ι → W)} {x : ι → W} (hx : x ∈ A) :
    tendsto_of_flat_valuation_transfer K' x ∈ eval_eq_zero_of_aeval_eq_zero_of_indep K' A := fun l => by simp only [tendsto_of_flat_valuation_transfer, tensor_projection_tmul]; exact A.smul_mem (l 1) hx

structure SubmoduleDescent {M : int_102.{u} K} (b : Module.Basis n K F) (S : Submodule K' (ι → K' ⊗[K] M.W))
    (X : M.Sub (ι × n)) : Prop where
  mem_of_map_mem_of_invariant : ∀ x ∈ X.1, inj K' b x ∈ S
  ret_mem : ∀ y ∈ S, ∀ π : K' →ₗ[F] F, exists_matrix_descent b π y ∈ X.1

namespace SubmoduleDescent
section PP
variable {M : int_102.{u} K} {b : Module.Basis n K F} {S S' : Submodule K' (ι → K' ⊗[K] M.W)} {X X' : M.Sub (ι × n)}
  {T : Submodule K' (κ → K' ⊗[K] M.W)} {Y : M.Sub (κ × n)}

theorem valuation_le_iff_inv_mul_mem_comap (h : SubmoduleDescent b S X) (h' : SubmoduleDescent b S' X') : S ≤ S' ↔ X ≤ X' := by
  refine ⟨fun l x hx => ?_, fun l y hy => mem_of_all_scalar_projections b fun π => h'.mem_of_map_mem_of_invariant _ (l (h.ret_mem y hy π))⟩
  obtain ⟨π, hπ⟩ := exists_compatible_linear_retractions F K'
  rw [← matrix_descent_inj b π hπ x]
  exact h'.ret_mem _ (l (h.mem_of_map_mem_of_invariant x hx)) π

theorem valuation_extension_unique_1 (h : SubmoduleDescent b S X) (h' : SubmoduleDescent b S' X) : S = S' :=
  le_antisymm ((h.valuation_le_iff_inv_mul_mem_comap h').2 le_rfl) ((h'.valuation_le_iff_inv_mul_mem_comap h).2 le_rfl)

theorem valuation_extension_unique (h : SubmoduleDescent b S X) (h' : SubmoduleDescent b S X') : X = X' :=
  le_antisymm ((h.valuation_le_iff_inv_mul_mem_comap h').1 le_rfl) ((h'.valuation_le_iff_inv_mul_mem_comap h).1 le_rfl)

theorem box_parametrization_bot (b : Module.Basis n K F) : SubmoduleDescent b (⊥ : Submodule K' (ι → K' ⊗[K] M.W)) ⊥ :=
  ⟨fun x hx => by rw [Sub.mem_bot_of_empty_variables.1 hx, inj_zero]; exact zero_mem _,
    fun y hy π => by rw [(Submodule.mem_bot _).1 hy, matrix_descent_zero]; exact zero_mem _⟩

theorem log_quadratic_bound (h : SubmoduleDescent b S X) (h' : SubmoduleDescent b S' X') : SubmoduleDescent b (S ⊓ S') (X ⊓ X') :=
  ⟨fun x hx => ⟨h.mem_of_map_mem_of_invariant x hx.1, h'.mem_of_map_mem_of_invariant x hx.2⟩, fun y hy π => ⟨h.ret_mem y hy.1 π, h'.ret_mem y hy.2 π⟩⟩

theorem ana_100 (h : SubmoduleDescent b S X) (h' : SubmoduleDescent b S' X') : SubmoduleDescent b (S ⊔ S') (X ⊔ X') := by
  refine ⟨fun x hx => ?_, fun y hy π => ?_⟩
  · obtain ⟨a, ha, a', ha', rfl⟩ := Sub.mem_adjoin_inv_iff_mul_pow_mem.1 hx
    rw [injective_block_submatrix_mul_vec]
    exact Submodule.add_mem_sup (h.mem_of_map_mem_of_invariant a ha) (h'.mem_of_map_mem_of_invariant a' ha')
  · obtain ⟨a, ha, a', ha', rfl⟩ := Submodule.mem_sup.1 hy
    rw [matrix_descent_add]
    exact Submodule.add_mem_sup (h.ret_mem a ha π) (h'.ret_mem a' ha' π)

theorem map (h : SubmoduleDescent b S X) (t : Matrix κ ι F) :
    SubmoduleDescent b (S.map (arithmeticAction_1 _ (t.map (algebraMap F K')))) (X.map (restrict_scalars_matrix_1 b t)) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, h.mem_of_map_mem_of_invariant x hx, (injection_restrict_scalars_action b t x).symm⟩
  · rintro _ ⟨y, hy, rfl⟩ π
    exact ⟨_, h.ret_mem y hy π, (descent_matrix_action b π t y).symm⟩

theorem exi_108 (h : SubmoduleDescent b T Y) (t : Matrix κ ι F) :
    SubmoduleDescent b (T.comap (arithmeticAction_1 _ (t.map (algebraMap F K')))) (Y.exi_108 (restrict_scalars_matrix_1 b t)) :=
  ⟨fun x hx => by rw [Submodule.mem_comap, ← injection_restrict_scalars_action]; exact h.mem_of_map_mem_of_invariant _ hx,
    fun y hy π => by rw [Sub.mem_matrix_preimage_iff, ← descent_matrix_action]; exact h.ret_mem _ hy π⟩

theorem eval_eq_zero_of_aeval_eq_zero_of_indep (b : Module.Basis n K F) (A : M.Sub ι) : SubmoduleDescent b (eval_eq_zero_of_aeval_eq_zero_of_indep K' A.1) (Sub.wei_100 fun _ : n => A) := by
  refine ⟨fun x hx => ?_, fun y hy π => Sub.mem_weighted_product_iff.2 fun l => hy (gram_form_eq_quadratic_of_sum b π l)⟩
  rw [inj_eq_sum_smul]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (base_change_mem (Sub.mem_weighted_product_iff.1 hx l))

theorem map_frobenius_matrix_equation [DecidableEq ι] (h : SubmoduleDescent b S X) :
    S = (ProjectiveMatrix.eval_eq_zero_of_aeval_eq_zero_of_indep K' X.1).map (arithmeticAction_1 _ ((basis_expansion_matrix b ι).map (algebraMap F K'))) := by
  refine le_antisymm (fun y hy => mem_of_all_scalar_projections b fun π => ?_) ?_
  · exact Submodule.mem_map.2 ⟨_, base_change_mem (h.ret_mem y hy π), expansion_matrix_apply_eq_inj b _⟩
  · rw [Submodule.map_le_iff_le_comap]
    refine fun y hy => mem_of_all_scalar_projections b fun π => ?_
    rw [inj_eq_sum_smul]
    refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
    rw [Submodule.mem_comap, expansion_matrix_apply_eq_inj]
    exact h.mem_of_map_mem_of_invariant _ (hy (gram_form_eq_quadratic_of_sum b π l))
end PP

theorem up {M : Fin_101.{u} K} {E m : Type} [Field E] [Algebra K E] [Algebra E K'] [IsScalarTower K E K'] [Fintype m]
    [DecidableEq m] {b : Module.Basis n K F} {S : Submodule K' (ι → K' ⊗[K] M.W)} {X : M.Sub (ι × n)}
    (h : SubmoduleDescent b S X) (φ : F →ₐ[K] E) (hφ : ∀ s, algebraMap E K' (φ s) = algebraMap F K' s)
    (c : Module.Basis m K E) :
    ∃ Y : M.Sub (ι × m), SubmoduleDescent c S Y ∧ Fintype.card n * Fin_101.eta_100 Y = Fintype.card m * Fin_101.eta_100 X := by
  classical
  have hX : (Sub.wei_100 fun _ : n => X).map (restrict_scalars_matrix_1 b (basis_expansion_matrix b ι)) = X :=
    ((eval_eq_zero_of_aeval_eq_zero_of_indep b X).map (basis_expansion_matrix b ι)).valuation_extension_unique (by rwa [← h.map_frobenius_matrix_equation])
  have e : ((basis_expansion_matrix b ι).map φ).map (algebraMap E K') = (basis_expansion_matrix b ι).map (algebraMap F K') :=
    Matrix.ext fun _ _ => hφ _
  have hY := (eval_eq_zero_of_aeval_eq_zero_of_indep (K' := K') c X).map ((basis_expansion_matrix b ι).map φ)
  rw [e, ← h.map_frobenius_matrix_equation] at hY
  exact ⟨_, hY, by rw [rank_restrict_scalars_bound φ b c, hX]⟩
end SubmoduleDescent

section Int_101
variable {M : int_102.{u} K}

theorem adic_pushout_inf (A B : M.Sub ι) : eval_eq_zero_of_aeval_eq_zero_of_indep K' (A ⊓ B).1 = eval_eq_zero_of_aeval_eq_zero_of_indep K' A.1 ⊓ eval_eq_zero_of_aeval_eq_zero_of_indep K' B.1 :=
  Submodule.ext fun _ => forall_and

theorem adic_pushout_top : eval_eq_zero_of_aeval_eq_zero_of_indep K' (⊤ : M.Sub ι).1 = ⊤ := top_unique fun _ _ _ => trivial

theorem adic_pushout_bot : eval_eq_zero_of_aeval_eq_zero_of_indep K' (⊥ : M.Sub ι).1 = ⊥ := by
  have h := SubmoduleDescent.eval_eq_zero_of_aeval_eq_zero_of_indep (K' := K') (.singleton Unit K) (⊥ : M.Sub ι)
  rw [Sub.weighted_product_bot] at h
  exact h.valuation_extension_unique_1 (.box_parametrization_bot _)

theorem adic_pushout_sup (A B : M.Sub ι) : eval_eq_zero_of_aeval_eq_zero_of_indep K' (A ⊔ B).1 = eval_eq_zero_of_aeval_eq_zero_of_indep K' A.1 ⊔ eval_eq_zero_of_aeval_eq_zero_of_indep K' B.1 := by
  have h := SubmoduleDescent.eval_eq_zero_of_aeval_eq_zero_of_indep (K' := K') (.singleton Unit K) (A ⊔ B)
  rw [Sub.weighted_product_sup] at h
  exact h.valuation_extension_unique_1 ((SubmoduleDescent.eval_eq_zero_of_aeval_eq_zero_of_indep _ A).ana_100 (.eval_eq_zero_of_aeval_eq_zero_of_indep _ B))

theorem adic_pushout_map (t : Matrix κ ι K) (A : M.Sub ι) :
    eval_eq_zero_of_aeval_eq_zero_of_indep K' (A.map t).1 = (eval_eq_zero_of_aeval_eq_zero_of_indep K' A.1).map (arithmeticAction_1 _ (t.map (algebraMap K K'))) := by
  have h := (SubmoduleDescent.eval_eq_zero_of_aeval_eq_zero_of_indep (K' := K') (.singleton Unit K) A).map (t.map (algebraMap K K))
  rw [restrict_scalars_matrix_map, map_block_diagonal_product] at h
  exact (SubmoduleDescent.eval_eq_zero_of_aeval_eq_zero_of_indep _ _).valuation_extension_unique_1 h

theorem adic_pushout_comap (t : Matrix κ ι K) (B : M.Sub κ) :
    eval_eq_zero_of_aeval_eq_zero_of_indep K' (B.exi_108 t).1 = (eval_eq_zero_of_aeval_eq_zero_of_indep K' B.1).comap (arithmeticAction_1 _ (t.map (algebraMap K K'))) := by
  refine Submodule.ext fun y => forall_congr' fun l => iff_of_eq (congrArg (· ∈ B.1) (funext fun k => ?_))
  simp [binary_map_apply_eq_sum]
end Int_101

end Ari_102.ProjectiveMatrix
