import P.ExistsDisjointReindexing_M92338
import P.AnalyticLocalSection_M34617

namespace PairedCoreHypotheses

open CategoryTheory AlgebraicGeometry NumberField int_106
variable {K F M : Equ_100}

theorem spectrum_derivation_naturality {K R R' : Type} [Field K] [CommRing R] [CommRing R'] (A : Abe_100 K)
    {i : K →+* R} {i' : K →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') (P : WittCoordinateLift A i) :
    (WittCoordinateLift.map A ψ h P).derivation_compatibility_of_realizations = specMap_1 ψ ≫ P.derivation_compatibility_of_realizations := rfl

theorem point_map_injective {K R R' : Type} [Field K] [Field R] [Field R'] (A : Abe_100 K)
    {i : K →+* R} {i' : K →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') :
    Function.Injective (WittCoordinateLift.map A ψ h) := by
  intro P Q e
  have : Flat (specMap_1 ψ) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    let _ := ψ.toAlgebra
    exact (inferInstance : Module.Flat R R')
  have : Surjective (specMap_1 ψ) := ⟨fun x => ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
  have := Flat.epi_of_flat_of_surjective (specMap_1 ψ)
  exact WittCoordinateLift.ext ((cancel_epi (specMap_1 ψ)).mp (congrArg WittCoordinateLift.derivation_compatibility_of_realizations e))

theorem exists_lift_of_torsion (h : card_nsmul_ker_eq_pow_twice_dim) {A : Abe_100 K} {σ : K →+* ℂ} {e : Alg_100 →+* ℂ}
    (he : e.comp (algebraMap K Alg_100) = σ) {n : ℕ} (hn : n ≠ 0) {P : WittCoordinateLift A σ} (hP : n • P = 0) :
    ∃ Q : TranslatedThresholdFamily A, WittCoordinateLift.map A e he Q = P := by
  let f : (nsmulAddMonoidHom (α := TranslatedThresholdFamily A) n).ker → (nsmulAddMonoidHom (α := WittCoordinateLift A σ) n).ker :=
    fun Q => ⟨WittCoordinateLift.map A e he Q.1, by
      show n • WittCoordinateLift.map A e he Q.1 = 0
      rw [← map_nsmul, show n • Q.1 = 0 from Q.2, map_zero]⟩
  have h1 := h K A ℂ σ n hn
  have h2 := h K A Alg_100 (algebraMap K Alg_100) n hn
  have : Finite (nsmulAddMonoidHom (α := WittCoordinateLift A σ) n).ker :=
    Nat.finite_of_card_ne_zero (by rw [h1]; positivity)
  have hf : Function.Bijective f := (Nat.bijective_iff_injective_and_card f).mpr
    ⟨fun a b hab => Subtype.ext (point_map_injective A e he (congrArg Subtype.val hab)),
      h2.trans h1.symm⟩
  obtain ⟨Q, hQ⟩ := hf.2 ⟨P, hP⟩
  exact ⟨Q.1, congrArg Subtype.val hQ⟩

theorem exists_embedding_of_subset : Nonempty (Alg_100 →+* ℂ) := by
  have : Algebra.IsAlgebraic ℚ Alg_100 := AlgebraicClosure.isAlgebraic ℚ
  exact ⟨(IsAlgClosed.lift : Alg_100 →ₐ[ℚ] ℂ)⟩

theorem mem_range_of_fixed_by_aut_1 [NumberField K] {z : Alg_100} (h : ∀ g : compatible_group_actions K, g.1 z = z) : z ∈ K := by
  have := card_common_zeros_le_of_not_dvd.exists_galois_extension_of_solution K
  have h1 : z ∈ (⊥ : IntermediateField K Alg_100) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup ⊥, IntermediateField.fixingSubgroup_bot]
    intro g
    exact h ⟨g.1.toRingEquiv, fun z hz => g.1.commutes ⟨z, hz⟩⟩
  obtain ⟨y, rfl⟩ := h1
  exact y.2

variable {A : Abe_100 K} {B : Abe_100 F} {C : Abe_100 M} {a : AnalyticLocalSection A} {b : AnalyticLocalSection B} {c : AnalyticLocalSection C}
end PairedCoreHypotheses
