import P.WittCoordinateLift_M77920
import P.PowMulMemOfSpanMulLe_M15561
import P.ExistsUniformTraceBound_M06476
import P.PrimeQuotientSubstitutionRelations_M39144

open int_106 PairedCoreHypotheses ComplexArithmetic.K is_dependent_over_set Matrix Module
noncomputable section
namespace finite_place_sum.ControlledFiberMap

variable {K M L : Equ_100} [NumberField K] [NumberField M] [NumberField L] {A : Abe_100 K} {e : Alg_100 →+* ℂ}
  {ε : ℚ → Alg_100} {g l : ℕ} {π : auxiliary_index_type (Fin g) →+ PairedCoreHypotheses.TranslatedThresholdFamily A} {n ι : Type} [Fintype n] [DecidableEq n]
  [Fintype ι] {W : Matrix n n ℂ} {φ : ι → auxiliary_index_type n →ₗ[ℚ] auxiliary_index_type (Fin g)}

theorem torsion_ncard_le {N g : ℕ} (is_compatible_lie_extension : N ≠ 0) : {y : auxiliary_index_type (Fin g) ⧸ is_dependent_over_set.NondegenerateAdjointRepresentation (Fin g) | N • y = 0}.Finite ∧
    {y : auxiliary_index_type (Fin g) ⧸ is_dependent_over_set.NondegenerateAdjointRepresentation (Fin g) | N • y = 0}.ncard ≤ N ^ (2 * g) := by
  have s : {y : auxiliary_index_type (Fin g) ⧸ is_dependent_over_set.NondegenerateAdjointRepresentation (Fin g) | N • y = 0} ⊆
      Set.range fun b : FiniteRelationWitnesses (Fin g) N => (exists_coordinate_slice_degree_lt_three b : auxiliary_index_type (Fin g) ⧸ is_dependent_over_set.NondegenerateAdjointRepresentation (Fin g)) := fun y q => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨b, k⟩ := PolynomialSystems.exists_relation_mod_adjoint is_compatible_lie_extension ((QuotientAddGroup.eq_zero_iff (N • a)).1 q)
    exact ⟨b, (QuotientAddGroup.eq_iff_sub_mem.2 k).symm⟩
  refine ⟨(Set.finite_range _).subset s, (Set.ncard_le_ncard s).trans ?_⟩
  rw [← Set.image_univ]
  refine (Set.ncard_image_le).trans_eq ?_
  simp [Set.ncard_univ, two_mul, pow_add]

end finite_place_sum.ControlledFiberMap

end
