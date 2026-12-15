module
public import P.LocalValuationCondition_M30898
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

@[expose] public section
namespace w_arith.MonotoneChainCompleteness.ArithmeticValuations

namespace finite_place_condition

open w_arith.V.SchemeSetting_1 IsLocalRing

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem algebra_map_mem_of_generator_mem [NumberField k] [CharZero K] (O : ValuationSubring K) (hO : ∀ q : ℚ, algebraMap ℚ K q ∈ O) (c : k) :
    algebraMap k K c ∈ O := by
  let ρ : ℚ →+* O := ((algebraMap k K).comp (algebraMap ℚ k)).codRestrict O fun q => by
    simpa using hO q
  have hc : IsIntegral O (algebraMap k K c) :=
    (Algebra.IsIntegral.isIntegral (R := ℚ) c).map_of_comp_eq ρ (algebraMap k K) (RingHom.ext fun _ => rfl)
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hc
  exact hy ▸ y.2

theorem valuation_one_iff_residue_independent (O : ValuationSubring K) (hk : ∀ c : k, algebraMap k K c ∈ O)
    {ι : Type} (z : ι → O) (P : MvPolynomial ι k) :
    letI : Algebra k (ResidueField O) :=
      ((residue O).comp ((algebraMap k K).codRestrict O hk)).toAlgebra
    O.valuation (MvPolynomial.aeval (fun i => (z i : K)) P) = 1 ↔
      MvPolynomial.aeval (fun i => residue O (z i)) P ≠ 0 := by
  let φ : k →+* O := (algebraMap k K).codRestrict O hk
  let _ : Algebra k (ResidueField O) := ((residue O).comp φ).toAlgebra
  have hK : ((MvPolynomial.eval₂ φ z P : O) : K) = MvPolynomial.aeval (fun i => (z i : K)) P :=
    MvPolynomial.eval₂_comp_left (algebraMap O K) φ z P
  have hR : residue O (MvPolynomial.eval₂ φ z P) = MvPolynomial.aeval (fun i => residue O (z i)) P :=
    MvPolynomial.eval₂_comp_left (residue O) φ z P
  rw [← hK, ← hR, ← O.valuation_eq_one_iff, residue_ne_zero_iff_isUnit]

end finite_place_condition

open w_arith.V.SchemeSetting_1 IsLocalRing finite_place_condition

theorem finite_place_condition_holds : finite_place_condition := by
  intro k K _ _ _ _ _ n O hO
  obtain ⟨hQ, htop, z, hz, com_102⟩ := hO
  have hk : ∀ c : k, algebraMap k K c ∈ O := algebra_map_mem_of_generator_mem O hQ
  refine ⟨hk, htop, z, hz, fun P hP => ?_⟩
  let z' : Fin (n - 1) → O := fun i => ⟨z i, hz i⟩
  let ψ : k →+* ResidueField O := (residue O).comp ((algebraMap k K).codRestrict O hk)
  let _ : Algebra k (ResidueField O) := ψ.toAlgebra
  let _ : Algebra ℚ (ResidueField O) := (ψ.comp (algebraMap ℚ k)).toAlgebra
  have : IsScalarTower ℚ k (ResidueField O) := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower ℚ k K := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have hind : AlgebraicIndependent ℚ fun i => residue O (z' i) := by
    refine algebraicIndependent_iff.2 fun Q h_ne_zero_368 => by_contra fun eva_108 => ?_
    have h1 := com_102 Q eva_108
    rw [← MvPolynomial.aeval_map_algebraMap k] at h1 h_ne_zero_368
    exact (valuation_one_iff_residue_independent O hk z' _).1 h1 h_ne_zero_368
  have h_loc_6770 : AlgebraicIndependent k fun i => residue O (z' i) := hind.extendScalars k
  exact (valuation_one_iff_residue_independent O hk z' P).2 fun h0 => hP (algebraicIndependent_iff.1 h_loc_6770 P h0)

end w_arith.MonotoneChainCompleteness.ArithmeticValuations
