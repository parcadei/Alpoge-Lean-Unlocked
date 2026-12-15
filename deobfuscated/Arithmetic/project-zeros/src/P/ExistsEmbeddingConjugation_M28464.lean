import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871
import P.SumExEqIteDvd_M71685

namespace Deduction_1
namespace is_admissible_shift

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem exists_embedding_conjugation (v : {v : InfinitePlace K // v.IsReal}) :
    ∃ (φ : L →+* ℂ) (τ : Gal(L/K)),
      φ.comp (algebraMap K L) = v.1.embedding ∧ ComplexEmbedding.IsConj φ τ := by
  let psi_cast_add : K →+* ℂ := v.1.embedding
  have h1 : (ComplexEmbedding.lift L psi_cast_add).comp (algebraMap K L) = psi_cast_add :=
    ComplexEmbedding.lift_comp_algebraMap L psi_cast_add
  have h_loc_17422 : ComplexEmbedding.conjugate psi_cast_add = psi_cast_add :=
    ComplexEmbedding.isReal_iff.mp (isReal_iff.mp v.2)
  have h2 : (ComplexEmbedding.conjugate (ComplexEmbedding.lift L psi_cast_add)).comp (algebraMap K L) =
      (ComplexEmbedding.lift L psi_cast_add).comp (algebraMap K L) := by
    rw [ComplexEmbedding.conjugate_comp, h1, h_loc_17422]
  obtain ⟨σ, hσ⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := K)
    (ComplexEmbedding.lift L psi_cast_add) (ComplexEmbedding.conjugate (ComplexEmbedding.lift L psi_cast_add)) h2.symm
  exact ⟨ComplexEmbedding.lift L psi_cast_add, σ.symm, h1, hσ.symm⟩

theorem mem_real_places_iff (hr : dirichlet_series_condition_1) (ψ : Gal(L/K) →* ℂˣ)
    (v : {v : InfinitePlace K // v.IsReal}) (φ : L →+* ℂ) (τ : Gal(L/K))
    (hφ : φ.comp (algebraMap K L) = v.1.embedding) (hτ : ComplexEmbedding.IsConj φ τ) :
    v ∈ (ideal_character_of_galois_character hr ψ).real_places ↔ ψ τ ≠ 1 := by
  unfold ideal_character_of_galois_character
  exact (hr K L ψ).choose_spec.2 v φ τ hφ hτ

theorem ideal_galois_character_series (hr : dirichlet_series_condition_1) :
    (ideal_character_of_galois_character (K := K) (L := L) hr 1).real_places = ∅ := by
  ext v
  simp only [Finset.notMem_empty, iff_false]
  obtain ⟨φ, τ, hφ, hτ⟩ := exists_embedding_conjugation (L := L) v
  rw [mem_real_places_iff hr 1 v φ τ hφ hτ]
  simp

end

end is_admissible_shift
end Deduction_1
