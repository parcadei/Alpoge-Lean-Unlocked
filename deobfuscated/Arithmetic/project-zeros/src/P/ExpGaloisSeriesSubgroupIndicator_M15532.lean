module

public import P.CharacterOrder_M51632
public import P.FrobeniusPowerValueFormula_M40517
public import P.IdealGaloisPairsAtPrime_M29016
public import P.ExistsUniformSectionDelta_M28931
public import Mathlib.FieldTheory.Galois.Basic

@[expose] public section

namespace ExtendedRiemannHypothesis_1.ideal_growth_bound.IntermediateFieldBounds

open NumberField

open scoped Classical in
theorem exp_galois_series_subgroup_indicator {F M : Type} [Field F] [NumberField F] [Field M]
    [NumberField M] [Algebra F M] [IsGalois F M] (H : Subgroup Gal(M/F)) [H.Normal] {s : ℂ}
    (hs : 1 < s.re) :
    Complex.exp (galois_series (fun g : Gal(M/F) => if g ∈ H then (H.index : ℂ) else 0) s) =
      dedekindZeta (IntermediateField.fixedField H) s := by
  have hmem : ∀ g : Gal(M/F),
      g ∈ H ↔ AlgEquiv.restrictNormalHom (IntermediateField.fixedField H) g = 1 := by
    intro g
    rw [← MonoidHom.mem_ker, IntermediateField.restrictNormalHom_ker,
      IntermediateField.fixingSubgroup_fixedField]
  have hidx : (H.index : ℂ) = (Module.finrank F (IntermediateField.fixedField H) : ℂ) := by
    have h1 : H.index = Nat.card Gal(IntermediateField.fixedField H/F) :=
      Nat.card_congr (IsGalois.normalAutEquivQuotient H).toEquiv
    rw [h1, IsGalois.card_aut_eq_finrank]
  have h_loc_24996 : (fun g : Gal(M/F) => if g ∈ H then (H.index : ℂ) else 0) =
      fun g => (fun x : Gal(IntermediateField.fixedField H/F) =>
        if x = 1 then (Module.finrank F (IntermediateField.fixedField H) : ℂ) else 0)
        (AlgEquiv.restrictNormalHom (IntermediateField.fixedField H) g) := by
    funext g
    simp only [hmem g, hidx]
  have exh_100 : galois_series (fun g : Gal(M/F) => if g ∈ H then (H.index : ℂ) else 0) s =
      galois_series (L := IntermediateField.fixedField H) (fun x : Gal(IntermediateField.fixedField H/F) =>
        if x = 1 then (Module.finrank F (IntermediateField.fixedField H) : ℂ) else 0) s := by
    rw [h_loc_24996]
    unfold galois_series
    congr 1
    funext vj
    unfold prime_power_term
    rw [FiniteModularConfigurations.frobenius_power_value_formula (L := IntermediateField.fixedField H)
      (fun x : Gal(IntermediateField.fixedField H/F) =>
        if x = 1 then (Module.finrank F (IntermediateField.fixedField H) : ℂ) else 0)
      vj.1 (vj.2 + 1) (by omega)]
  rw [exh_100, HeightOneIdeals.galois_series_extension hs,
    FiniteModularConfigurations.exp_galois_series_one_eq_dedekind_zeta (K := IntermediateField.fixedField H) (L := IntermediateField.fixedField H) hs]

end ExtendedRiemannHypothesis_1.ideal_growth_bound.IntermediateFieldBounds
