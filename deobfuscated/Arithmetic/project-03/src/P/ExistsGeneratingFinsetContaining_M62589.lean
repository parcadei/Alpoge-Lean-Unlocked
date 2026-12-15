module
public import P.LiftOfValuationAndNonresonance_M38405
public import P.DerivationMvPolynomialAeval_M43778
public import P.FormallyEtaleDerivationExtension_M36704
public import P.DedekindFieldConditionHolds_M29730
public import P.ExtendedMeasureBound_M48884
public import P.IsFractionRingOfLe_M68239
public import P.IntermediateFieldFinsetProperty_M70580

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
open Module

namespace additive_lattice_condition

variable {L F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ}

theorem archimedean_height_eq_contribution (m : AffineFunctionFieldModel L F g) {φ : F} {x : Fin g → F} (hφ : (m.coeff : F) = φ)
    (hx : ∀ j, (m.coord j : F) = x j) (σ : L →+* ℂ) : archimedean_height σ φ x = m.archimedean_contribution σ := by
  have hR := dedekind_specialization_condition_holds dedekind_field_condition_holds_4
  have key : ∀ m' : AffineFunctionFieldModel L F g, (m'.coeff : F) = φ → (∀ j, (m'.coord j : F) = x j) →
      m'.archimedean_contribution σ = m.archimedean_contribution σ := by
    intro m' h₁ h₂
    obtain ⟨n, n', hmn, hc₁, h_inj_119, h_arg_13170, hc₂, h_arg_5203, heq⟩ := field_algebra_result g L F m m'
    rw [hR g L F m n hmn hc₁ h_inj_119 σ, hR g L F m' n' h_arg_13170 hc₂ h_arg_5203 σ]
    refine (hR g L F n n' heq.le (fun j => ?_) ?_ σ).symm
    · rw [← hc₁ j, ← hc₂ j, hx j, h₂ j]
    · rw [← h_inj_119, ← h_arg_5203, hφ, h₁]
  unfold archimedean_height
  refine le_antisymm (iInf₂_le m ⟨hφ, hx⟩) (le_iInf₂ fun m' h => (key m' h.1 h.2).ge)

theorem finite_dimensional_adjoin_coordinates_2 (m : AffineFunctionFieldModel L F g) :
    FiniteDimensional (IntermediateField.adjoin L (Set.range fun j => (m.coord j : F))) F := by
  set E := IntermediateField.adjoin L (Set.range fun j => (m.coord j : F))
  haveI : Algebra.IsAlgebraic E F := m.isTranscendenceBasis.isAlgebraic_field
  obtain ⟨S, hS⟩ := m.algebra_map_compatibility
  have hL : IntermediateField.adjoin L (S : Set F) = ⊤ := by
    rw [eq_top_iff]
    intro f _
    haveI := m.isFractionRing
    have mem : ∀ r : m.ring, (r : F) ∈ IntermediateField.adjoin L (S : Set F) := fun r =>
      IntermediateField.algebra_adjoin_le_adjoin L (S : Set F) (by rw [hS]; exact r.2)
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := m.ring) f
    exact div_mem (mem a) (mem b)
  have hE : IntermediateField.adjoin E (S : Set F) = ⊤ := by
    rw [eq_top_iff]
    intro f _
    have hf : f ∈ IntermediateField.adjoin L (S : Set F) := by rw [hL]; exact IntermediateField.mem_top
    have hle : IntermediateField.adjoin L (S : Set F) ≤ (IntermediateField.adjoin E (S : Set F)).restrictScalars L :=
      IntermediateField.adjoin_le_iff.mpr fun s hs => IntermediateField.subset_adjoin E (S : Set F) hs
    exact hle hf
  have hfin := IntermediateField.finiteDimensional_adjoin (K := E) (S := (S : Set F))
    fun s _ => (Algebra.IsAlgebraic.isAlgebraic s).isIntegral
  rw [hE] at hfin
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

theorem exists_generating_finset_containing {x : Fin g → F} (hx : Dua_100 L x) :
    ∃ S : Finset F, IntermediateField.adjoin L (S : Set F) = ⊤ := by
  classical
  set E := IntermediateField.adjoin L (Set.range x)
  haveI : FiniteDimensional E F := hx.2
  let b := Module.finBasis E F
  refine ⟨Finset.univ.image x ∪ Finset.univ.image fun i => (b i : F), ?_⟩
  rw [eq_top_iff]
  intro f _
  set A := IntermediateField.adjoin L ((Finset.univ.image x ∪ Finset.univ.image fun i => (b i : F) : Finset F) : Set F)
  have h_loc_3274 : ∀ e : E, (e : F) ∈ A := fun e =>
    IntermediateField.adjoin.mono L (Set.range x) _ (fun y ⟨j, hj⟩ => by simp [← hj]) e.2
  have h_loc_5200 : ∀ i, (b i : F) ∈ A := fun i => IntermediateField.subset_adjoin L _ (by simp)
  rw [← b.sum_repr f]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem (h_loc_3274 _) (h_loc_5200 i)

end additive_lattice_condition

open additive_lattice_condition in
public theorem integral_field_criterion : core_condition_mu := by
  intro L F _ _ _ g
  refine ⟨fun m => ⟨⟨m.isTranscendenceBasis.1, finite_dimensional_adjoin_coordinates_2 m⟩,
    fun σ => archimedean_height_eq_contribution m rfl (fun _ => rfl) σ⟩, fun φ x hx hφ => ?_⟩
  obtain ⟨S, hS⟩ := exists_generating_finset_containing hx
  obtain ⟨m, co_mul_vec_eq_map_of_real_mul_vec, hcf⟩ := intermediate_field_finset_property L F g S hS x φ
    (intermediate_valuation_restriction.transcendence_basis_of_dual_tangents hx) hφ
  refine ⟨⟨m, hcf, co_mul_vec_eq_map_of_real_mul_vec⟩, fun σ c hc => ?_⟩
  rw [archimedean_height_eq_contribution m hcf co_mul_vec_eq_map_of_real_mul_vec σ, ← extended_measure_bound_1 g L F m c hc σ]
  refine archimedean_height_eq_contribution (m.smul c hc) ?_ co_mul_vec_eq_map_of_real_mul_vec σ
  simp [AffineFunctionFieldModel.smul, hcf]

end w_arith.AbelianHeights_1.Dual
