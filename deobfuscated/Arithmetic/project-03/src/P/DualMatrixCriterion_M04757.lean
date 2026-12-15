module
public import P.LocallyPrincipalModAevalKer_M64792
import P.ExistsEvalDetNeZeroOfLinearIndependent_M20874
import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.local_relation_bound

open Module Fintype

public theorem dual_matrix_criterion : exists_nonsingular_minor_of_kernel_bound := by
  intro L κ μ _ _ _ r n V hn hme_100 hV
  classical
  set W : Submodule L (κ → L) := Submodule.span L (Set.range r)
  let ψ : Module.Dual L (κ → L) →ₗ[L] (κ → L) :=
    LinearMap.pi fun j => LinearMap.applyₗ (Pi.single j (1 : L))
  have hψ : ∀ ξ j, ψ ξ j = ξ (Pi.single j 1) := fun _ _ => rfl
  have is_unit_of_matrix_base_change : ∀ ξ ∈ W.dualAnnihilator, ψ ξ ∈ V := by
    intro ξ hξ
    refine hme_100 _ fun i => ?_
    have h0 : ξ (r i) = 0 := (Submodule.mem_dualAnnihilator ξ).mp hξ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hsum := congrArg ξ ((Pi.basisFun L κ).sum_repr (r i))
    simp only [map_sum, map_smul, Pi.basisFun_repr, Pi.basisFun_apply, smul_eq_mul] at hsum
    simpa [hψ, hsum] using h0
  have hinj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro ξ hξ
    refine (Pi.basisFun L κ).ext fun j => ?_
    simpa [hψ] using congr_fun hξ j
  let f : W.dualAnnihilator →ₗ[L] V :=
    (ψ.comp W.dualAnnihilator.subtype).codRestrict V fun ξ => is_unit_of_matrix_base_change ξ.1 ξ.2
  have hf : Function.Injective f := fun a b hab =>
    Subtype.ext (hinj (congrArg Subtype.val hab))
  have hdim : card κ ≤ finrank L W + n := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hf
    have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq W
    rw [Module.finrank_fintype_fun_eq_card] at h2
    omega
  obtain ⟨T, h_loc_8922, h_loc_7270, h_linIndep_51⟩ := exists_linearIndependent L (Set.range r)
  haveI : Fintype T := (LinearIndependent.setFinite h_linIndep_51).fintype
  have h_loc_25005 : finrank L W = card T := by
    change finrank L (Submodule.span L (Set.range r)) = card T
    rw [← h_loc_7270, ← finrank_span_eq_card h_linIndep_51, Subtype.range_coe]
  set m := card κ - n with hm
  have h_le_4108 : m ≤ card T := by omega
  let emb : Fin m ↪ T := (Fin.castLEEmb h_le_4108).trans (Fintype.equivFin T).symm.toEmbedding
  let ρ : Fin m → κ → L := fun k => (emb k : κ → L)
  have hρ : LinearIndependent L ρ := h_linIndep_51.comp emb emb.injective
  have height_bihomogeneous_le : ∀ k, ∃ i, r i = ρ k := fun k => h_loc_8922 (emb k).2
  choose row h_lt_405 using height_bihomogeneous_le
  obtain ⟨col, hcol⟩ := cone_coordinate_polynomial_condition.exists_eval_det_ne_zero_of_linear_independent L κ m ρ hρ
  have h_inj_123 : Function.Injective col := by
    intro a b hab
    by_contra eva_108
    exact hcol (Matrix.det_zero_of_column_eq eva_108 fun k => by simp [hab])
  let B : Finset κ := Finset.univ.image col
  have hB : ∀ x, x ∈ B ↔ x ∈ Set.range col := fun x => by simp [B]
  let τ : B ≃ Fin m := (Equiv.subtypeEquivRight hB).trans (Equiv.ofInjective col h_inj_123).symm
  have hτ : ∀ b : B, col (τ b) = b := fun b =>
    Equiv.apply_ofInjective_symm h_inj_123 ⟨b, (hB b).mp b.2⟩
  refine ⟨B, fun b => row (τ b), ?_, ?_⟩
  · have : B.card = m := by
      rw [Finset.card_image_of_injective _ h_inj_123, Finset.card_univ, Fintype.card_fin]
    omega
  · have hsub : (Matrix.of fun i j : B => r (row (τ i)) j) =
        (Matrix.of fun k k' => ρ k (col k')).submatrix τ τ := by
      ext i j
      simp [h_lt_405, hτ]
    rw [hsub, Matrix.det_submatrix_equiv_self]
    exact hcol

end w_arith.AbelianHeights_1.GradedOperatorExpansion.local_relation_bound
