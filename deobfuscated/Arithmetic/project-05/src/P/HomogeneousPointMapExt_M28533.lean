module
public import P.NumberFieldCoordinateConditions_M89084

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.RationalValues_1
open Polynomial IntermediateField
namespace polynomial_pairing_uniqueness_condition

namespace BivariateAlgebraMap

theorem homogeneous_point_map_ext {B : Type*} [CommRing B] [Algebra ℚ B] {φ ψ : BinaryPolynomial_1 →ₐ[ℚ] B}
    (h₁ : φ (C X) = ψ (C X)) (h₂ : φ X = ψ X) : φ = ψ :=
  (aevalAevalEquiv ℚ B).symm.injective (Prod.ext h₁ h₂)

theorem transcendental_of_nat_degree_pos {f : BinaryPolynomial_1} (hf : 1 ≤ f.natDegree) :
    Transcendental ℚ f := by
  rintro ⟨p, hp, hpf⟩
  have key : aeval f p = (p.map (algebraMap ℚ ℚ[X])).comp f := by
    rw [comp, eval₂_map, aeval_def]
    rfl
  have exists_weighted_homogeneous_monic_relation := natDegree_comp (p := p.map (algebraMap ℚ ℚ[X])) (q := f)
  rw [← key, hpf, natDegree_zero,
    natDegree_map_eq_of_injective (algebraMap ℚ ℚ[X]).injective] at exists_weighted_homogeneous_monic_relation
  have hp0 : p.natDegree = 0 := by
    rcases Nat.mul_eq_zero.mp exists_weighted_homogeneous_monic_relation.symm with h | h
    · exact h
    · omega
  rw [eq_C_of_natDegree_eq_zero hp0, aeval_C] at hpf
  rw [eq_C_of_natDegree_eq_zero hp0, ne_eq, C_eq_zero] at hp
  exact hp (by simpa using hpf)

theorem injective_binary_aeval :
    Function.Injective (aevalAeval (R := ℚ) (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ)
      (MvPolynomial.X 1)) := by
  have h : (MvPolynomial.aeval ![(C X : BinaryPolynomial_1), X]).comp
      (aevalAeval (MvPolynomial.X 0) (MvPolynomial.X 1)) = AlgHom.id ℚ BinaryPolynomial_1 :=
    homogeneous_point_map_ext (by simp) (by simp)
  exact Function.LeftInverse.injective (g := MvPolynomial.aeval ![(C X : BinaryPolynomial_1), X])
    fun g => DFunLike.congr_fun h g

end BivariateAlgebraMap

theorem injective_aeval_of_transcendental {Ω : Type} [Field Ω] [CharZero Ω] [Algebra E Ω] (f : BinaryPolynomial_1)
    (hf : 1 ≤ f.natDegree) (x ρ : Ω) (hx : Transcendental E x)
    (hρ : aevalAeval x ρ f = algebraMap E Ω (ι f)) :
    Function.Injective (aevalAeval (R := ℚ) x ρ) := by
  have hι : Transcendental ℚ (ι f) :=
    mt ((isAlgebraic_algHom_iff (algebraMap BinaryPolynomial_1 E).toRatAlgHom (IsFractionRing.injective BinaryPolynomial_1 E)).mp)
      (BivariateAlgebraMap.transcendental_of_nat_degree_pos hf)
  have h_loc_1325 : Transcendental ℚ (algebraMap E Ω (ι f)) :=
    mt ((isAlgebraic_algHom_iff (algebraMap E Ω).toRatAlgHom (algebraMap E Ω).injective).mp) hι
  set e := (algebraMap E Ω).rangeRestrictFieldEquiv
  have hxK : Transcendental (algebraMap E Ω).fieldRange x :=
    Transcendental.of_ringHom_of_comp_eq e.symm (RingHom.id Ω) hx e.symm.injective (by
      ext k
      change ((e (e.symm k) : (algebraMap E Ω).fieldRange) : Ω) = algebraMap _ Ω k
      rw [RingEquiv.apply_symm_apply]
      rfl)
  have hk : Transcendental ℚ (e (ι f)) :=
    mt ((isAlgebraic_algHom_iff (algebraMap E Ω).fieldRange.subtype.toRatAlgHom
      Subtype.val_injective).mpr) h_loc_1325
  have h_loc_7251 : AlgebraicIndependent ℚ
      (Sum.elim ![x] (algebraMap (algebraMap E Ω).fieldRange Ω ∘ ![e (ι f)])) :=
    AlgebraicIndependent.sumElim_comp (algebraicIndependent_iff_transcendental.mpr hk)
      (algebraicIndependent_iff_transcendental.mpr hxK)
  set A := (aevalAeval (R := ℚ) x ρ).range
  set hA := (aevalAeval (R := ℚ) x ρ).rangeRestrict
  have hAs : Function.Surjective hA := AlgHom.rangeRestrict_surjective _
  set a : A := hA (C X)
  set b : A := hA X
  set c : A := hA f
  have extended_function_family : AlgebraicIndependent ℚ (Sum.elim ![a] ![c]) := by
    refine AlgebraicIndependent.of_comp A.val ?_
    convert h_loc_7251 using 1
    funext i
    rcases i with i | i <;> obtain rfl : i = 0 := Subsingleton.elim _ _
    · simp [a, hA]
    · simp only [Sum.elim_inr, Function.comp_apply, Matrix.cons_val_fin_one]
      exact hρ
  have h2 : Cardinal.mk (Fin 2) ≤ Algebra.trdeg ℚ A := by
    have := extended_function_family.cardinalMk_le_trdeg
    rwa [Cardinal.mk_congr finSumFinEquiv] at this
  have hadj : ∀ z : A, z ∈ Algebra.adjoin ℚ (Set.range ![a, b]) := by
    intro z
    obtain ⟨g, rfl⟩ := hAs z
    set B := Algebra.adjoin ℚ (Set.range ![a, b])
    have ha' : a ∈ B := Algebra.subset_adjoin ⟨0, rfl⟩
    have hb' : b ∈ B := Algebra.subset_adjoin ⟨1, rfl⟩
    have h : hA = B.val.comp (aevalAeval (⟨a, ha'⟩ : B) ⟨b, hb'⟩) :=
      BivariateAlgebraMap.homogeneous_point_map_ext (by simp [a]) (by simp [b])
    rw [h, AlgHom.comp_apply]
    exact SetLike.coe_mem _
  have : FaithfulSMul ℚ A :=
    (faithfulSMul_iff_algebraMap_injective ℚ A).mpr (algebraMap ℚ A).injective
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range ![a, b])) A :=
    ⟨fun z => isAlgebraic_algebraMap (⟨z, hadj z⟩ : Algebra.adjoin ℚ (Set.range ![a, b]))⟩
  have hab : AlgebraicIndependent ℚ ![a, b] :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℚ ![a, b] h2).1
  have h_lt_1343 : AlgebraicIndependent ℚ ![x, ρ] := by
    have := hab.map' (f := A.val) Subtype.val_injective
    convert this using 1
    funext i
    fin_cases i
    · simp [a, hA]
    · simp [b, hA]
  have hcomp : aevalAeval (R := ℚ) x ρ =
      (MvPolynomial.aeval ![x, ρ]).comp (aevalAeval (MvPolynomial.X 0) (MvPolynomial.X 1)) :=
    BivariateAlgebraMap.homogeneous_point_map_ext (by simp) (by simp)
  rw [hcomp, AlgHom.coe_comp]
  exact (algebraicIndependent_iff_injective_aeval.mp h_lt_1343).comp
    BivariateAlgebraMap.injective_binary_aeval

end polynomial_pairing_uniqueness_condition
end w_arith.Deduction_1.RationalValues_1
