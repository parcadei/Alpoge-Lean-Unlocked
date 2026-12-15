import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871
import P.EncardGeOfShortVector_M51919
import P.ValuationPowDegreeLeOfTotalDegreeLe_M73507

namespace Deduction_1.IdealSeries.differential_continuity_condition_2.place_indexed_space

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem different_condition_holds (p : Ideal (𝓞 K)) (hp : p.IsMaximal) :
    ∃ g : Kˣ →* Multiplicative ℤ, g.ker ≤ two_operator_vanishing_principle.submodule_group_condition_8.prime_congruence_subgroup K p 0 := by
  obtain ⟨φ, -, exists_det_difference_representation, -⟩ := two_operator_vanishing_principle.submodule_group_condition_8.Local_1.NumberRingIntegrals.exists_equivariant_valuation_hom (K := K) (M := K) 1 p hp
    (Equiv.refl _) (fun Q => by ext x; simp [Ideal.mem_comap])
  have hsub : ∀ Q : {Q : Ideal (𝓞 K) // Q.IsMaximal ∧ Q.under (𝓞 K) = p}, Q.1 = p := by
    intro Q
    have h := Q.2.2
    simpa [Ideal.under] using h
  let entry_condition : {Q : Ideal (𝓞 K) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} :=
    ⟨p, hp, by simp [Ideal.under]⟩
  refine ⟨(Pi.evalMonoidHom (fun _ => Multiplicative ℤ) entry_condition).comp φ, ?_⟩
  intro x hx
  have hQ : ∀ Q, Q = entry_condition := fun Q => Subtype.ext (hsub Q)
  have h1 : φ x = 1 := by
    funext Q
    rw [hQ Q]
    exact MonoidHom.mem_ker.mp hx
  exact (exists_det_difference_representation x).1 h1 entry_condition

end

end Deduction_1.IdealSeries.differential_continuity_condition_2.place_indexed_space
