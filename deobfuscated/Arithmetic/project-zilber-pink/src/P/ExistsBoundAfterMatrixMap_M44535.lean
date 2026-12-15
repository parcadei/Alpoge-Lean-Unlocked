module

public import P.ExistsGeometricBoundOfGenerators_M31590

@[expose] public section

open scoped BigOperators TensorProduct
noncomputable section
namespace Ari_102.ProjectiveMatrix
open int_102
universe u

variable {K K' F : Type} [Field K] [Field K'] [Field F] [Algebra K K'] [Algebra K F]
  [Algebra F K'] [IsScalarTower K F K'] {n ι κ : Type} [Fintype n] [DecidableEq n] [Fintype ι]
  [Fintype κ]

def eval_eq_zero_of_aeval_eq_zero_of_indep (K' : Type) [Field K'] [Algebra K K'] {W : Type u} [AddCommGroup W] [Module K W]
    (A : Submodule K (ι → W)) : Submodule K' (ι → K' ⊗[K] W) where
  carrier := {y | ∀ l : K' →ₗ[K] K, (fun i => exists_geometric_bound_of_generators l (y i)) ∈ A}
  add_mem' ha hb l := by simpa only [Pi.add_def, map_add] using A.add_mem (ha l) (hb l)
  zero_mem' l := by simpa only [Pi.zero_def, map_zero] using A.zero_mem
  smul_mem' c y hy l := by
    simpa only [Pi.smul_apply, generator_bound_comp_mul_left] using hy (l ∘ₗ LinearMap.mulLeft K c)

omit [Fintype ι] in
theorem base_change_mem {W : Type u} [AddCommGroup W] [Module K W] {A : Submodule K (ι → W)}
    {x : ι → W} (hx : x ∈ A) :
    tendsto_of_flat_valuation_transfer K' x ∈ eval_eq_zero_of_aeval_eq_zero_of_indep K' A := fun l => by simpa [tendsto_of_flat_valuation_transfer, Pi.smul_def] using A.smul_mem (l 1) hx

section Helpers
variable {W : Type u} [AddCommGroup W] [Module K W]

private theorem base_change_matrix_action (t : Matrix κ ι K) (x : ι → W) :
    tendsto_of_flat_valuation_transfer K' (arithmeticAction_1 W t x) = arithmeticAction_1 (K' ⊗[K] W) (t.map (algebraMap K K')) (tendsto_of_flat_valuation_transfer K' x) := by
  funext k
  simp [tendsto_of_flat_valuation_transfer, binary_map_apply_eq_sum, TensorProduct.tmul_sum, TensorProduct.tmul_smul, algebraMap_smul]

private theorem tensor_contraction_matrix_action (l : K' →ₗ[K] K) (t : Matrix κ ι K) (z : ι → K' ⊗[K] W) :
    (fun k => exists_geometric_bound_of_generators l (arithmeticAction_1 _ (t.map (algebraMap K K')) z k)) = arithmeticAction_1 W t fun i => exists_geometric_bound_of_generators l (z i) := by
  funext k
  simp [binary_map_apply_eq_sum, map_sum, algebraMap_smul]

private theorem mem_of_coordinate_extensions_mem {S : Submodule K' (ι → K' ⊗[K] W)} {y : ι → K' ⊗[K] W}
    (h : ∀ l : K' →ₗ[K] K, tendsto_of_flat_valuation_transfer K' (fun i => exists_geometric_bound_of_generators l (y i)) ∈ S) : y ∈ S := by
  refine mem_of_all_scalar_projections (Module.Basis.singleton Unit K) fun π => ?_
  convert h (gram_form_eq_quadratic_of_sum (Module.Basis.singleton Unit K) π ()) using 1
  funext i
  simp [inj, tendsto_of_flat_valuation_transfer, exists_matrix_descent]

private theorem mem_coordinate_product_iff_1 {M : int_102.{u} K} {J ι₀ : Type} [Fintype J] [Fintype ι₀] {A : J → M.Sub ι₀}
    {x : ι₀ × J → M.W} : x ∈ (Sub.wei_100 A).1 ↔ ∀ j, (fun i => x (i, j)) ∈ (A j).1 := by
  simp only [Sub.wei_100, Submodule.mem_iInf, Submodule.mem_comap]
  rfl
end Helpers

structure SubmoduleDescent {M : int_102.{u} K} (b : Module.Basis n K F) (S : Submodule K' (ι → K' ⊗[K] M.W))
    (X : M.Sub (ι × n)) : Prop where
  mem_of_map_mem_of_invariant : ∀ x ∈ X.1, inj K' b x ∈ S
  ret_mem : ∀ y ∈ S, ∀ π : K' →ₗ[F] F, exists_matrix_descent b π y ∈ X.1

namespace SubmoduleDescent
section PP
variable {M : int_102.{u} K} {b : Module.Basis n K F} {S S' : Submodule K' (ι → K' ⊗[K] M.W)}
  {X X' : M.Sub (ι × n)} {T : Submodule K' (κ → K' ⊗[K] M.W)} {Y : M.Sub (κ × n)}

theorem valuation_le_iff_inv_mul_mem_comap (h : SubmoduleDescent b S X) (h' : SubmoduleDescent b S' X') : S ≤ S' ↔ X ≤ X' := by
  obtain ⟨π, hπ⟩ := exists_compatible_linear_retractions F K'
  exact ⟨fun hS x hx => matrix_descent_inj b π hπ x ▸ h'.ret_mem _ (hS (h.mem_of_map_mem_of_invariant x hx)) π,
    fun hX y hy => mem_of_all_scalar_projections b fun π => h'.mem_of_map_mem_of_invariant _ (hX (h.ret_mem y hy π))⟩

theorem valuation_extension_unique_1 (h : SubmoduleDescent b S X) (h' : SubmoduleDescent b S' X) : S = S' :=
  le_antisymm ((h.valuation_le_iff_inv_mul_mem_comap h').2 le_rfl) ((h'.valuation_le_iff_inv_mul_mem_comap h).2 le_rfl)

theorem valuation_extension_unique (h : SubmoduleDescent b S X) (h' : SubmoduleDescent b S X') : X = X' :=
  le_antisymm ((h.valuation_le_iff_inv_mul_mem_comap h').1 le_rfl) ((h'.valuation_le_iff_inv_mul_mem_comap h).1 le_rfl)

theorem box_parametrization_bot (b : Module.Basis n K F) : SubmoduleDescent b (⊥ : Submodule K' (ι → K' ⊗[K] M.W)) ⊥ :=
  ⟨fun x hx => by simp [(Submodule.mem_bot K).1 hx, inj_zero],
   fun y hy π => by simp [(Submodule.mem_bot K').1 hy, matrix_descent_zero]⟩

theorem log_quadratic_bound (h : SubmoduleDescent b S X) (h' : SubmoduleDescent b S' X') : SubmoduleDescent b (S ⊓ S') (X ⊓ X') :=
  ⟨fun x hx => ⟨h.mem_of_map_mem_of_invariant x hx.1, h'.mem_of_map_mem_of_invariant x hx.2⟩,
   fun y hy π => ⟨h.ret_mem y hy.1 π, h'.ret_mem y hy.2 π⟩⟩

theorem ana_100 (h : SubmoduleDescent b S X) (h' : SubmoduleDescent b S' X') : SubmoduleDescent b (S ⊔ S') (X ⊔ X') :=
  ⟨fun x hx => by
    obtain ⟨a, ha, a', ha', rfl⟩ := Submodule.mem_sup.1 hx
    exact injective_block_submatrix_mul_vec (K' := K') b a a' ▸ Submodule.add_mem_sup (h.mem_of_map_mem_of_invariant a ha) (h'.mem_of_map_mem_of_invariant a' ha'),
   fun y hy π => by
    obtain ⟨s, hs, s', hs', rfl⟩ := Submodule.mem_sup.1 hy
    exact matrix_descent_add b π s s' ▸ Submodule.add_mem_sup (h.ret_mem s hs π) (h'.ret_mem s' hs' π)⟩

theorem map (h : SubmoduleDescent b S X) (t : Matrix κ ι F) :
    SubmoduleDescent b (S.map (arithmeticAction_1 _ (t.map (algebraMap F K')))) (X.map (restrict_scalars_matrix_1 b t)) :=
  ⟨fun x hx => by
    obtain ⟨x₀, hx₀, rfl⟩ := Submodule.mem_map.1 hx
    exact injection_restrict_scalars_action (K' := K') b t x₀ ▸ Submodule.mem_map_of_mem (h.mem_of_map_mem_of_invariant x₀ hx₀),
   fun y hy π => by
    obtain ⟨y₀, hy₀, rfl⟩ := Submodule.mem_map.1 hy
    exact descent_matrix_action b π t y₀ ▸ Submodule.mem_map_of_mem (h.ret_mem y₀ hy₀ π)⟩

theorem exi_108 (h : SubmoduleDescent b T Y) (t : Matrix κ ι F) :
    SubmoduleDescent b (T.comap (arithmeticAction_1 _ (t.map (algebraMap F K')))) (Y.exi_108 (restrict_scalars_matrix_1 b t)) :=
  ⟨fun x hx => (injection_restrict_scalars_action (K' := K') b t x ▸ h.mem_of_map_mem_of_invariant _ (Submodule.mem_comap.1 hx) :),
   fun y hy π => (descent_matrix_action b π t y ▸ h.ret_mem _ (Submodule.mem_comap.1 hy) π :)⟩

theorem eval_eq_zero_of_aeval_eq_zero_of_indep (b : Module.Basis n K F) (A : M.Sub ι) :
    SubmoduleDescent b (eval_eq_zero_of_aeval_eq_zero_of_indep K' A.1) (Sub.wei_100 fun _ : n => A) :=
  ⟨fun x hx l => by
    simpa [inj, map_sum, Finset.sum_fn] using
      A.1.sum_mem (t := Finset.univ) fun m _ => A.1.smul_mem (l (algebraMap F K' (b m)))
        (mem_coordinate_product_iff_1.1 hx m),
   fun y hy π => mem_coordinate_product_iff_1.2 fun j => hy (gram_form_eq_quadratic_of_sum b π j)⟩

theorem map_frobenius_matrix_equation [DecidableEq ι] (h : SubmoduleDescent b S X) :
    S = (ProjectiveMatrix.eval_eq_zero_of_aeval_eq_zero_of_indep K' X.1).map (arithmeticAction_1 _ ((basis_expansion_matrix b ι).map (algebraMap F K'))) := by
  refine le_antisymm (fun y hy => mem_of_all_scalar_projections b fun π => expansion_matrix_apply_eq_inj (K' := K') b
    (exists_matrix_descent b π y) ▸ Submodule.mem_map_of_mem (base_change_mem (h.ret_mem y hy π))) ?_
  rintro _ ⟨z, hz, rfl⟩
  refine mem_of_all_scalar_projections b fun π => ?_
  rw [descent_matrix_action, injection_restrict_scalars_action, inj_eq_sum_smul, map_sum]
  refine Submodule.sum_mem _ fun l _ => ?_
  rw [map_smul, expansion_matrix_apply_eq_inj]
  exact S.smul_mem _ (h.mem_of_map_mem_of_invariant _ (mem_coordinate_product_iff_1.1 ((SubmoduleDescent.eval_eq_zero_of_aeval_eq_zero_of_indep b X).ret_mem z hz π) l))
end PP

theorem up {M : Fin_101.{u} K} {E m : Type} [Field E] [Algebra K E] [Algebra E K']
    [IsScalarTower K E K'] [Fintype m] [DecidableEq m] {b : Module.Basis n K F}
    {S : Submodule K' (ι → K' ⊗[K] M.W)} {X : M.Sub (ι × n)}
    (h : SubmoduleDescent b S X) (φ : F →ₐ[K] E) (hφ : ∀ s, algebraMap E K' (φ s) = algebraMap F K' s)
    (c : Module.Basis m K E) :
    ∃ Y : M.Sub (ι × m), SubmoduleDescent c S Y ∧
      Fintype.card n * Fin_101.eta_100 Y = Fintype.card m * Fin_101.eta_100 X := by
  classical
  have hX := h.valuation_extension_unique (h.map_frobenius_matrix_equation ▸ (SubmoduleDescent.eval_eq_zero_of_aeval_eq_zero_of_indep (K' := K') b X).map (basis_expansion_matrix b ι))
  refine ⟨(Sub.wei_100 fun _ : m => X).map (restrict_scalars_matrix_1 c ((basis_expansion_matrix b ι).map φ)), ?_, ?_⟩
  · simpa [Matrix.map_map, Function.comp_def, hφ, ← h.map_frobenius_matrix_equation] using
      (SubmoduleDescent.eval_eq_zero_of_aeval_eq_zero_of_indep (K' := K') c X).map ((basis_expansion_matrix b ι).map φ)
  · rw [rank_restrict_scalars_bound φ b c (basis_expansion_matrix b ι) X, ← hX]
end SubmoduleDescent

section Int_101
variable {M : int_102.{u} K}

theorem adic_pushout_inf (A B : M.Sub ι) : eval_eq_zero_of_aeval_eq_zero_of_indep K' (A ⊓ B).1 = eval_eq_zero_of_aeval_eq_zero_of_indep K' A.1 ⊓ eval_eq_zero_of_aeval_eq_zero_of_indep K' B.1 :=
  SetLike.ext fun _ => forall_and

theorem adic_pushout_top : eval_eq_zero_of_aeval_eq_zero_of_indep K' (⊤ : M.Sub ι).1 = ⊤ :=
  eq_top_iff.2 fun _ _ _ => Submodule.mem_top

theorem adic_pushout_bot : eval_eq_zero_of_aeval_eq_zero_of_indep K' (⊥ : M.Sub ι).1 = ⊥ :=
  eq_bot_iff.2 fun y hy => mem_of_coordinate_extensions_mem fun l => by
    rw [(Submodule.mem_bot K).1 (hy l)]; simp [funext_iff, tendsto_of_flat_valuation_transfer]

theorem adic_pushout_sup (A B : M.Sub ι) : eval_eq_zero_of_aeval_eq_zero_of_indep K' (A ⊔ B).1 = eval_eq_zero_of_aeval_eq_zero_of_indep K' A.1 ⊔ eval_eq_zero_of_aeval_eq_zero_of_indep K' B.1 := by
  refine le_antisymm (fun y hy => mem_of_coordinate_extensions_mem fun l => ?_)
    (sup_le (fun _ hy l => Submodule.mem_sup_left (hy l))
      fun _ hy l => Submodule.mem_sup_right (hy l))
  obtain ⟨a, ha, a', ha', he⟩ := Submodule.mem_sup.1 (hy l)
  rw [← he, show tendsto_of_flat_valuation_transfer K' (a + a') = _ from funext fun _ => TensorProduct.tmul_add _ _ _]
  exact Submodule.add_mem_sup (base_change_mem ha) (base_change_mem ha')

theorem adic_pushout_map (t : Matrix κ ι K) (A : M.Sub ι) :
    eval_eq_zero_of_aeval_eq_zero_of_indep K' (A.map t).1 = (eval_eq_zero_of_aeval_eq_zero_of_indep K' A.1).map (arithmeticAction_1 _ (t.map (algebraMap K K'))) := by
  refine le_antisymm (fun y hy => mem_of_coordinate_extensions_mem fun l => ?_) ?_
  · obtain ⟨a, ha, he⟩ := Submodule.mem_map.1 (hy l)
    exact he ▸ base_change_matrix_action (K' := K') t a ▸ Submodule.mem_map_of_mem (base_change_mem ha)
  · rintro _ ⟨z, hz, rfl⟩ l
    exact tensor_contraction_matrix_action l t z ▸ Submodule.mem_map_of_mem (hz l)

theorem adic_pushout_comap (t : Matrix κ ι K) (B : M.Sub κ) :
    eval_eq_zero_of_aeval_eq_zero_of_indep K' (B.exi_108 t).1 = (eval_eq_zero_of_aeval_eq_zero_of_indep K' B.1).comap (arithmeticAction_1 _ (t.map (algebraMap K K'))) :=
  SetLike.ext fun _ => forall_congr' fun l => by rw [tensor_contraction_matrix_action]; rfl
end Int_101

end Ari_102.ProjectiveMatrix
