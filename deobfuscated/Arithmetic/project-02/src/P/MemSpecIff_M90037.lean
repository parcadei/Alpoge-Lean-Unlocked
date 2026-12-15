import P.AffineRatioCoverBounds_M31453

noncomputable section
namespace w_arith.UniformTestBounds.ValuationSubmodules
open has_bounded_polynomial_representation.V IsLocalRing
open scoped Classical

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L} {m : ℕ}
  {Q : Fin m → PadicComplexValuation K L}

theorem valuation_witness_inj_on (V : ValuationExtensionWithFrame L W) (s : Set (PadicComplexValuation (ResidueField W) V.extended_coordinate_values)) :
    Set.InjOn (fun P : PadicComplexValuation (ResidueField W) V.extended_coordinate_values => (⟨V, P⟩ : PolynomialIdentityWitness L W)) s := fun _ _ _ _ h => by simpa using h

def spec (ν : TranscendentalPlaceData W f Q) (V : ValuationExtensionWithFrame L W) : Finset (PadicComplexValuation (ResidueField W) V.extended_coordinate_values) :=
  (ν.N ∪ Finset.univ.image ν.sum_abs_log_finite_places_le).preimage (fun P => (⟨V, P⟩ : PolynomialIdentityWitness L W)) (valuation_witness_inj_on V _)

theorem mem_spec_iff (ν : TranscendentalPlaceData W f Q) {V : ValuationExtensionWithFrame L W} {P : PadicComplexValuation (ResidueField W) V.extended_coordinate_values} :
    P ∈ spec ν V ↔ ⟨V, P⟩ ∈ ν.N ∨ ⟨V, P⟩ ∈ Set.range ν.sum_abs_log_finite_places_le := by
  rw [spec, Finset.mem_preimage]
  simp

theorem spec_card_le_specialization (ν : TranscendentalPlaceData W f Q) (V : ValuationExtensionWithFrame L W) : ((spec ν V).card : ℤ) ≤ ν.exi_118 V := by
  have h1 : (spec ν V).card ≤ ((ν.N ∪ Finset.univ.image ν.sum_abs_log_finite_places_le).filter fun b => b.1 = V).card :=
    Finset.card_le_card_of_injOn (fun P => ⟨V, P⟩) (fun P hP => by
      simp only [Finset.coe_filter, Set.mem_setOf_eq]
      exact ⟨Finset.mem_preimage.1 (Finset.mem_coe.1 hP), trivial⟩) (valuation_witness_inj_on V _)
  have h2 : ((ν.N ∪ Finset.univ.image ν.sum_abs_log_finite_places_le).filter fun b => b.1 = V).card ≤
      (ν.N.filter fun b => b.1 = V).card + (Finset.univ.filter fun j => (ν.sum_abs_log_finite_places_le j).1 = V).card := by
    rw [Finset.filter_union]
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
    rw [Finset.filter_image]
    exact Finset.card_image_le
  simp only [TranscendentalPlaceData.exi_118, TranscendentalPlaceData.filtration_data_of_injective_cast]
  omega

end w_arith.UniformTestBounds.ValuationSubmodules
