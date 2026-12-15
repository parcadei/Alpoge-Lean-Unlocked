module
public import P.LocalNumberFieldValuationCondition_M62110
public import P.ExistsAnalyticInverseAdd_M62924
public import Mathlib.AlgebraicGeometry.ValuativeCriterion

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness
open AlgebraicGeometry CategoryTheory Limits IsLocalRing ProperIntegralVariety

namespace unique_center_of_dominating_valuation

variable {k : Type} [Field k] {V : ProperIntegralVariety k}

private lemma proper_integral_variety_separated (V : ProperIntegralVariety k) : V.X.IsSeparated :=
  ⟨by rw [← terminal.comp_from V.toBase]; infer_instance⟩

private def stalk_to_valuation_ring (O : ValuationSubring V.K) (x : V.X)
    (h : Dominates_1 O (algebraMap (V.X.presheaf.stalk x) V.K)) : V.X.presheaf.stalk x →+* O :=
  (algebraMap (V.X.presheaf.stalk x) V.K).codRestrict O h.1

private lemma is_local_hom_of_dominates (O : ValuationSubring V.K) (x : V.X)
    (h : Dominates_1 O (algebraMap (V.X.presheaf.stalk x) V.K)) :
    IsLocalHom (stalk_to_valuation_ring O x h) := by
  refine ⟨fun a ha => ?_⟩
  by_contra hna
  have hm : a ∈ maximalIdeal (V.X.presheaf.stalk x) := (mem_maximalIdeal a).2 hna
  have h1 := h.2 a hm
  have h2 := (O.valuation_eq_one_iff (stalk_to_valuation_ring O x h a)).1 ha
  exact (ne_of_lt h1) h2

private def center_morphism (O : ValuationSubring V.K) (x : V.X)
    (h : Dominates_1 O (algebraMap (V.X.presheaf.stalk x) V.K)) : Spec (CommRingCat.of O) ⟶ V.X :=
  Spec.map (CommRingCat.ofHom (stalk_to_valuation_ring O x h)) ≫ V.X.fromSpecStalk x

private lemma valuation_morphism_closed_point (O : ValuationSubring V.K) (x : V.X)
    (h : Dominates_1 O (algebraMap (V.X.presheaf.stalk x) V.K)) :
    center_morphism O x h (closedPoint (CommRingCat.of O)) = x := by
  have := is_local_hom_of_dominates O x h
  exact (congrArg (V.X.fromSpecStalk x)
    (Spec_closedPoint (f := CommRingCat.ofHom (stalk_to_valuation_ring O x h)))).trans
      Scheme.fromSpecStalk_closedPoint

private lemma valuation_morphism_generic_restriction (O : ValuationSubring V.K) (x : V.X)
    (h : Dominates_1 O (algebraMap (V.X.presheaf.stalk x) V.K)) :
    Spec.map (CommRingCat.ofHom (algebraMap O V.K)) ≫ center_morphism O x h =
      V.X.fromSpecStalk (genericPoint V.X) := by
  rw [center_morphism, ← Category.assoc, ← Spec.map_comp]
  exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk ((genericPoint_spec V.X).specializes trivial)

end unique_center_of_dominating_valuation

open unique_center_of_dominating_valuation in
theorem etale_valuation : unique_center_of_dominating_valuation := by
  intro k _ V O x y hx hy
  have := proper_integral_variety_separated V
  let S : ValuativeCommSq (terminal.from V.X) :=
    { R := O, K := V.K, i₁ := V.X.fromSpecStalk (genericPoint V.X), i₂ := terminal.from _,
      commSq := ⟨terminal.hom_ext _ _⟩ }
  have hS : Subsingleton S.commSq.LiftStruct := IsSeparated.valuativeCriterion _ S
  let l₁ : S.commSq.LiftStruct :=
    { l := center_morphism O x hx, fac_left := valuation_morphism_generic_restriction O x hx,
      fac_right := terminal.hom_ext _ _ }
  let l₂ : S.commSq.LiftStruct :=
    { l := center_morphism O y hy, fac_left := valuation_morphism_generic_restriction O y hy,
      fac_right := terminal.hom_ext _ _ }
  have hl : center_morphism O x hx = center_morphism O y hy :=
    congrArg (·.l) (Subsingleton.elim l₁ l₂)
  rw [← valuation_morphism_closed_point O x hx, ← valuation_morphism_closed_point O y hy, hl]

end w_arith.MonotoneChainCompleteness
