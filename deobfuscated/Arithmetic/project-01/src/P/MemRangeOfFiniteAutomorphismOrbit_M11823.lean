import P.Core_M98206
import P.CoefficientDegreeCondition_M05632
import P.SumPullbackEqOfBilinearFormEq_M58490
import P.DerivationResidueSet_M93614
import P.PrimeFieldElementCondition_M46760
import P.AbsNormSpanNatCast_M27523
import P.ExNatMul_M73137
import P.EquivariantCoordinateAlgebra_M95339
import P.TranscendenceBasisComparison_M83975
import P.FieldRangeLeOfRatiosGenerate_M71913

namespace ComplexArithmetic.K

open Complex ComplexConjugate
open int_106 MvPolynomial
variable {κ N : ℕ} {ι : Alg_100 →+* ℂ} {σ : RingAut ℂ} {τ τ' : ℂ}

theorem mem_range_of_finite_automorphism_orbit {x : ℂ}
    (h : {y | ∃ ψ : RingAut ℂ, (∀ a, ψ (ι a) = ι a) ∧ y = ψ x}.Finite) : x ∈ ι.range := by
  let := ι.toAlgebra
  by_contra hx
  obtain ⟨ψ, h1, h2⟩ := exists_translation_aut_of_transcendental (k := Alg_100) (a := x) fun ha =>
    hx (minpoly.mem_range_of_degree_eq_one Alg_100 x
      (IsAlgClosed.degree_eq_one_of_irreducible Alg_100 (minpoly.irreducible ha.isIntegral)))
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => x + n)
    (fun a b e => by simpa using e) (fun n => ?_) h
  induction n with
  | zero => exact ⟨1, fun _ => rfl, by simp⟩
  | succ n ih =>
    obtain ⟨χ, c1, c2⟩ := ih
    refine ⟨χ.trans ψ, fun a => (congrArg ψ (c1 a)).trans (h1 a), ?_⟩
    rw [RingEquiv.trans_apply, ← c2, map_add, h2, map_natCast]
    push_cast
    ring

end ComplexArithmetic.K
