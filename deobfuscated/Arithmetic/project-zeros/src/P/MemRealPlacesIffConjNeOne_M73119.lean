import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusScalingOfPowMemSubring_M96595

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace integer_polynomial_pair_condition

open NumberField NumberField.InfinitePlace

noncomputable section

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem mem_real_places_iff_conj_ne_one (v : {v : InfinitePlace K // v.IsReal}) (φ : M →+* ℂ) (τ : Gal(M/K))
    (hφ : φ.comp (algebraMap K M) = v.1.embedding) (hτ : ComplexEmbedding.IsConj φ τ) :
    v ∈ real_places_1 K M ↔ τ ≠ 1 := by
  classical
  have hw0 : (InfinitePlace.mk φ).comap (algebraMap K M) = v.1 := by
    rw [InfinitePlace.comap_mk, hφ, InfinitePlace.mk_embedding]
  rw [ComplexEmbedding.isConj_ne_one_iff hτ, ← InfinitePlace.isReal_mk_iff,
    InfinitePlace.not_isReal_iff_isComplex]
  simp only [real_places_1, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨w, hw, hc⟩
    obtain ⟨σ, hσ⟩ := InfinitePlace.exists_smul_eq_of_comap_eq (k := K) (hw.trans hw0.symm)
    rw [← hσ]
    exact (InfinitePlace.isComplex_smul_iff).2 hc
  · intro hc
    exact ⟨_, hw0, hc⟩

end

end integer_polynomial_pair_condition

end two_operator_vanishing_principle

end Deduction_1
