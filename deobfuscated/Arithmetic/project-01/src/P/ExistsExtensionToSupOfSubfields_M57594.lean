module
public import P.FiniteMeasureHypothesis_M33468
public import Mathlib.RingTheory.LinearDisjoint

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.Dual
namespace archimedean_height_product_formula

open scoped TensorProduct

variable {F C : Type} [Field F] [Algebra base_field F] [CommRing C] [Algebra base_field C]

private theorem exists_extension_to_sup_of_subfields {A B : Subalgebra base_field F} (H : A.LinearDisjoint B)
    (f : A →ₐ[base_field] C) (g : B →ₐ[base_field] C) :
    ∃ h : ↥(A ⊔ B) →ₐ[base_field] C, (∀ (x : F) (hx : x ∈ A) (hx' : x ∈ A ⊔ B), h ⟨x, hx'⟩ = f ⟨x, hx⟩) ∧
      ∀ (x : F) (hx : x ∈ B) (hx' : x ∈ A ⊔ B), h ⟨x, hx'⟩ = g ⟨x, hx⟩ := by
  refine ⟨(Algebra.TensorProduct.productMap f g).comp H.mulMap.symm.toAlgHom, ?_, ?_⟩
  · intro x hx hx'
    have e : (⟨x, hx'⟩ : ↥(A ⊔ B)) = H.mulMap (⟨x, hx⟩ ⊗ₜ[base_field] 1) := by
      apply Subtype.ext; simp
    rw [AlgHom.comp_apply, e]
    simp
  · intro x hx hx'
    have e : (⟨x, hx'⟩ : ↥(A ⊔ B)) = H.mulMap (1 ⊗ₜ[base_field] ⟨x, hx⟩) := by
      apply Subtype.ext; simp
    rw [AlgHom.comp_apply, e]
    simp

private theorem linear_independent_over_subfield {K : IntermediateField base_field F} {A : Subalgebra base_field F}
    (hA : A ≤ K.toSubalgebra) {ι : Type*} {v : ι → F} (wed_100 : LinearIndependent K v) :
    LinearIndependent A v := by
  rw [linearIndependent_iff'] at wed_100 ⊢
  intro s g hg i hi
  have := wed_100 s (fun j => ⟨g j, hA (g j).2⟩) (by
    rw [← hg]; refine Finset.sum_congr rfl fun j _ => ?_; rfl) i hi
  simpa using congrArg Subtype.val this

public theorem finite_field_criterion : finite_measure_hypothesis_2 := by
  classical
  intro J _ E _ _ F _ _ i R C _ _ hI ρ
  let B : J → Subalgebra base_field F := fun j => (R j).map (i j)
  let e : ∀ j, R j ≃ₐ[base_field] B j := fun j =>
    Subalgebra.equivMapOfInjective (R j) (i j) (i j).toRingHom.injective
  let ψ : ∀ j, B j →ₐ[base_field] C := fun j => (ρ j).comp (e j).symm.toAlgHom
  have hψ : ∀ j (r : R j) (h : i j r ∈ B j), ψ j ⟨i j r, h⟩ = ρ j r := by
    intro j r h
    have : (⟨i j r, h⟩ : B j) = e j r := Subtype.ext rfl
    simp only [ψ, AlgHom.comp_apply, this]
    simp
  have key : ∀ S : Finset J, ∃ h : ↥(⨆ j ∈ S, B j) →ₐ[base_field] C,
      ∀ j ∈ S, ∀ (x : F) (hx : x ∈ B j) (hx' : x ∈ ⨆ j ∈ S, B j), h ⟨x, hx'⟩ = ψ j ⟨x, hx⟩ := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have h0 : (⨆ j ∈ (∅ : Finset J), B j) = ⊥ := by simp
      exact ⟨(Algebra.ofId base_field C).comp
        ((Algebra.botEquiv base_field F).toAlgHom.comp (Subalgebra.inclusion h0.le)), by simp⟩
    | insert k S hk ih =>
      obtain ⟨h, hh⟩ := ih
      have hle : (⨆ j ∈ S, B j) ≤
          (IntermediateField.adjoin base_field (⋃ (j' : J) (_ : j' ≠ k), Set.range (i j'))).toSubalgebra := by
        refine iSup₂_le fun j hj => ?_
        intro x hx
        obtain ⟨r, -, rfl⟩ := Subalgebra.mem_map.mp hx
        have eva_108 : j ≠ k := fun h => hk (h ▸ hj)
        exact IntermediateField.subset_adjoin _ _ (Set.mem_iUnion₂.mpr ⟨j, eva_108, ⟨r, rfl⟩⟩)
      have h_diff_61 : (⨆ j ∈ S, B j).LinearDisjoint (B k) := by
        let h_loc_15100 := Module.Basis.ofVectorSpace base_field (R k)
        let b := h_loc_15100.map (e k).toLinearEquiv
        refine Subalgebra.LinearDisjoint.of_basis_right _ _ b (linear_independent_over_subfield hle ?_)
        have wed_100 : (B k).val ∘ b = i k ∘ ((R k).val ∘ h_loc_15100) := by
          funext t; simp only [Function.comp_apply, b, Module.Basis.map_apply]; rfl
        rw [wed_100]
        have hy : LinearIndependent base_field ((R k).val ∘ h_loc_15100) :=
          h_loc_15100.linearIndependent.map' (R k).val.toLinearMap (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
        rw [linearIndependent_iff_finset_linearIndependent]
        intro s
        have h1 := hI k s.card ((R k).val ∘ h_loc_15100 ∘ Subtype.val ∘ s.equivFin.symm)
          (hy.comp _ (Subtype.val_injective.comp s.equivFin.symm.injective))
        exact (linearIndependent_equiv s.equivFin.symm).mp h1
      obtain ⟨h2, h_loc_10225, h2B⟩ := exists_extension_to_sup_of_subfields h_diff_61 h (ψ k)
      have heq : (⨆ j ∈ insert k S, B j) ≤ (⨆ j ∈ S, B j) ⊔ B k := by
        rw [Finset.iSup_insert]; exact le_of_eq (sup_comm _ _)
      refine ⟨h2.comp (Subalgebra.inclusion heq), ?_⟩
      intro j hj x hx hx'
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact h2B x hx _
      · have hxS : x ∈ ⨆ j ∈ S, B j := (le_iSup₂ (f := fun j (_ : j ∈ S) => B j) j hj) hx
        exact (h_loc_10225 x hxS _).trans (hh j hj x hx hxS)
  obtain ⟨h, hh⟩ := key Finset.univ
  have hle : Algebra.adjoin base_field (⋃ j, i j '' (R j : Set (E j))) ≤ ⨆ j ∈ (Finset.univ : Finset J), B j := by
    refine Algebra.adjoin_le ?_
    intro x hx
    obtain ⟨j, r, hr, rfl⟩ := Set.mem_iUnion.mp hx
    exact (le_iSup₂ (f := fun j (_ : j ∈ (Finset.univ : Finset J)) => B j) j (Finset.mem_univ j))
      (Subalgebra.mem_map.mpr ⟨r, hr, rfl⟩)
  refine ⟨h.comp (Subalgebra.inclusion hle), fun j r hr => ?_⟩
  exact (hh j (Finset.mem_univ j) (i j r) (Subalgebra.mem_map.mpr ⟨r, r.2, rfl⟩) _).trans (hψ j r _)

end archimedean_height_product_formula
end w_arith.AbelianHeights_1.Dual
