module
public import P.LiftOfValuationAndNonresonance_M38405

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
open scoped TensorProduct

namespace unique_common_extension

variable {F₁ F₂ F : Type} [Field F₁] [Field F₂] [Field F] [Algebra base_field F₁] [Algebra base_field F₂] [Algebra base_field F]
  (i₁ : F₁ →ₐ[base_field] F) (i₂ : F₂ →ₐ[base_field] F)

theorem linear_independent_of_independent_embeddings (h : independent_embeddings i₁ i₂) {ι : Type} {x : ι → F₁}
    (hx : LinearIndependent base_field x) : letI := (i₂ : F₂ →+* F).toAlgebra; LinearIndependent F₂ (i₁ ∘ x) := by
  classical
  letI := (i₂ : F₂ →+* F).toAlgebra
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  have hb : (algebraMap base_field F₁).toAlgebra = ‹Algebra base_field F₁› := Algebra.algebra_ext _ _ fun _ => rfl
  have key : ∀ (n : ℕ) (y : Fin n → F₁), LinearIndependent base_field y → LinearIndependent F₂ (i₁ ∘ y) := by
    have h21 := h.2.1
    rw [hb] at h21
    exact h21
  exact (linearIndependent_equiv s.equivFin.symm).1
    (key _ _ (hx.comp _ (Subtype.val_injective.comp s.equivFin.symm.injective)))

abbrev bidegree_component : F₁ ⊗[base_field] F₂ →ₐ[base_field] F := Algebra.TensorProduct.productMap i₁ i₂

theorem tensor_map_injective_of_independent (h : independent_embeddings i₁ i₂) : Function.Injective (bidegree_component i₁ i₂) := by
  classical
  letI : Algebra F₂ F := (i₂ : F₂ →+* F).toAlgebra
  let b := Module.Basis.ofVectorSpace base_field F₁
  have hli : LinearIndependent F₂ (i₁ ∘ b) := linear_independent_of_independent_embeddings i₁ i₂ h b.linearIndependent
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨f, rfl⟩ : ∃ f, (TensorProduct.equivFinsuppOfBasisLeft b).symm f = t :=
    ⟨_, LinearEquiv.symm_apply_apply _ t⟩
  rw [TensorProduct.equivFinsuppOfBasisLeft_symm_apply] at ht ⊢
  have hf : Finsupp.linearCombination F₂ (i₁ ∘ b) f = 0 := by
    rw [Finsupp.linearCombination_apply, ← ht, map_finsuppSum]
    refine Finsupp.sum_congr fun i _ => ?_
    rw [Algebra.TensorProduct.productMap_apply_tmul, Algebra.smul_def, RingHom.algebraMap_toAlgebra,
      Function.comp_apply, mul_comm]
    rfl
  rw [linearIndependent_iff.1 hli f hf, Finsupp.sum_zero_index]

theorem exists_ratio_of_linear_combinations (h : independent_embeddings i₁ i₂) (z : F) : ∃ x y, z = bidegree_component i₁ i₂ x / bidegree_component i₁ i₂ y := by
  have hz : z ∈ Subfield.closure (Set.range (i₂ : F₂ →+* F) ∪ Set.range (i₁ : F₁ →+* F)) := h.2.2 ▸ Subfield.mem_top z
  obtain ⟨y, hy, w, hw, rfl⟩ := Subfield.mem_closure_iff.1 hz
  have hle : Subring.closure (Set.range (i₂ : F₂ →+* F) ∪ Set.range (i₁ : F₁ →+* F)) ≤
      (bidegree_component i₁ i₂).range.toSubring := by
    rw [Subring.closure_le]
    rintro _ (⟨c, rfl⟩ | ⟨a, rfl⟩)
    · exact Subalgebra.mem_toSubring.2 ((AlgHom.mem_range _).2 ⟨1 ⊗ₜ c, by simp⟩)
    · exact Subalgebra.mem_toSubring.2 ((AlgHom.mem_range _).2 ⟨a ⊗ₜ 1, by simp⟩)
  obtain ⟨x, hx⟩ := (AlgHom.mem_range _).1 (Subalgebra.mem_toSubring.1 (hle hy))
  obtain ⟨x', hx'⟩ := (AlgHom.mem_range _).1 (Subalgebra.mem_toSubring.1 (hle hw))
  exact ⟨x, x', by rw [hx, hx']⟩

theorem exists_algebra_hom_on_generated_subalgebra (h : independent_embeddings i₁ i₂) (σ₁ : F₁ ≃ₐ[base_field] F₁) (σ₂ : F₂ ≃ₐ[base_field] F₂) :
    ∃ τ : F →ₐ[base_field] F, (∀ x, τ (i₁ x) = i₁ (σ₁ x)) ∧ ∀ x, τ (i₂ x) = i₂ (σ₂ x) := by
  set μ := bidegree_component i₁ i₂ with h_arg_11858
  have hμ := tensor_map_injective_of_independent i₁ i₂ h
  letI : Algebra (F₁ ⊗[base_field] F₂) F := μ.toRingHom.toAlgebra
  haveI : IsScalarTower base_field (F₁ ⊗[base_field] F₂) F := IsScalarTower.of_algebraMap_eq fun c => (μ.commutes c).symm
  haveI : IsDomain (F₁ ⊗[base_field] F₂) := hμ.isDomain μ.toRingHom
  haveI : FaithfulSMul (F₁ ⊗[base_field] F₂) F := (faithfulSMul_iff_algebraMap_injective _ _).2 hμ
  haveI : IsFractionRing (F₁ ⊗[base_field] F₂) F := IsFractionRing.of_field (R := _) (K := F) fun z => by
    obtain ⟨x, y, hxy⟩ := exists_ratio_of_linear_combinations i₁ i₂ h z
    exact ⟨x, y, hxy⟩
  let θ : F₁ ⊗[base_field] F₂ →ₐ[base_field] F := μ.comp (Algebra.TensorProduct.congr σ₁ σ₂).toAlgHom
  have hθ : Function.Injective θ := hμ.comp (AlgEquiv.injective _)
  have h1 : ∀ x, i₁ x = algebraMap (F₁ ⊗[base_field] F₂) F (x ⊗ₜ 1) := fun x => by
    simp [μ, RingHom.algebraMap_toAlgebra]
  have h2 : ∀ x, i₂ x = algebraMap (F₁ ⊗[base_field] F₂) F (1 ⊗ₜ x) := fun x => by
    simp [μ, RingHom.algebraMap_toAlgebra]
  refine ⟨IsFractionRing.liftAlgHom (K := F) hθ, fun x => ?_, fun x => ?_⟩
  · rw [h1, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
    simp [θ, μ]
  · rw [h2, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
    simp [θ, μ]

theorem alg_hom_ext_of_independent_embeddings (h : independent_embeddings i₁ i₂) {τ τ' : F →ₐ[base_field] F} (h1 : ∀ x, τ (i₁ x) = τ' (i₁ x))
    (h2 : ∀ x, τ (i₂ x) = τ' (i₂ x)) : τ = τ' := by
  have : Subfield.closure (Set.range (i₂ : F₂ →+* F) ∪ Set.range (i₁ : F₁ →+* F)) ≤
      RingHom.eqLocusField (τ : F →+* F) (τ' : F →+* F) := by
    rw [Subfield.closure_le]
    rintro _ (⟨c, rfl⟩ | ⟨a, rfl⟩)
    · exact h2 c
    · exact h1 a
  rw [h.2.2] at this
  ext z
  exact this (Subfield.mem_top z)

end unique_common_extension

open unique_common_extension in
public theorem linear_independence_criterion : core_condition_kappa := by
  intro F₁ F₂ F _ _ _ _ _ _ i₁ i₂ h σ₁ σ₂
  obtain ⟨τ, hτ1, hτ2⟩ := exists_algebra_hom_on_generated_subalgebra i₁ i₂ h σ₁ σ₂
  obtain ⟨τ', h_le_6275, h_arg_5603⟩ := exists_algebra_hom_on_generated_subalgebra i₁ i₂ h σ₁.symm σ₂.symm
  have hc1 : τ.comp τ' = AlgHom.id base_field F :=
    alg_hom_ext_of_independent_embeddings i₁ i₂ h (fun x => by simp [h_le_6275, hτ1]) (fun x => by simp [h_arg_5603, hτ2])
  have nor_101 : τ'.comp τ = AlgHom.id base_field F :=
    alg_hom_ext_of_independent_embeddings i₁ i₂ h (fun x => by simp [h_le_6275, hτ1]) (fun x => by simp [h_arg_5603, hτ2])
  refine ⟨AlgEquiv.ofAlgHom τ τ' hc1 nor_101, ⟨hτ1, hτ2⟩, fun τ'' h_loc_20515 => ?_⟩
  have := alg_hom_ext_of_independent_embeddings i₁ i₂ h (τ := (τ'' : F →ₐ[base_field] F)) (τ' := τ)
    (fun x => by simp [h_loc_20515.1, hτ1]) (fun x => by simp [h_loc_20515.2, hτ2])
  ext z
  exact congrArg (· z) this

end w_arith.AbelianHeights_1.Dual
