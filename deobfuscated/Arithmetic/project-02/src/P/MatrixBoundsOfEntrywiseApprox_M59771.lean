import P.Bounded_M94421

noncomputable section
namespace w_arith.UniformTestBounds.separates_subsets
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential IsLocalRing
open SmoothCurve_1 SmoothCurve_1.witt_homogeneous_certificate SmoothCurve_1.CyclicInvariantDivisor

namespace ValuationProlongation_3

theorem lift {X T : Scheme.{0}} (π : X ⟶ T) [IsProper π] {L : Type} [Field L] (O : ValuationSubring L)
    (p : Spec (.of L) ⟶ X) (t : Spec (.of O) ⟶ T) (h : p ≫ π = spec (algebraMap O L) ≫ t) :
    ∃ l : Spec (.of O) ⟶ X, spec (algebraMap O L) ≫ l = p ∧ l ≫ π = t := by
  let S : ValuativeCommSq π := { R := O, K := L, i₁ := p, i₂ := t, commSq := ⟨h⟩ }
  have h_subset_27 : ValuativeCriterion π := by
    have h : (ValuativeCriterion ⊓ @QuasiCompact ⊓ @QuasiSeparated ⊓ @LocallyOfFiniteType) π := by
      rw [← IsProper.eq_valuativeCriterion]; infer_instance
    exact h.1.1.1
  obtain ⟨u⟩ := h_subset_27 S
  let M : S.commSq.LiftStruct := default
  exact ⟨M.l, M.fac_left, M.fac_right⟩

theorem mab_100 {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] (O : ValuationSubring L)
    (l : Spec (.of O) ⟶ X) : SquareCornerBounds (spec (algebraMap O L) ≫ l) O (l (closedPoint O)) := by
  have commuting_matrix_polynomial_relation : combine_projector_height_bounds (spec (algebraMap O L) ≫ l) ⤳ l (closedPoint O) := (specializes_closedPoint _).map l.continuous
  refine ⟨commuting_matrix_polynomial_relation, ?_⟩
  rintro _ ⟨s, rfl⟩
  obtain ⟨U, hyU, a, rfl⟩ := X.presheaf.exists_germ_eq s
  have hg : genericPoint X ∈ U := ((genericPoint_spec X).specializes (Set.mem_univ _)).mem_open U.2 hyU
  have hpU := commuting_matrix_polynomial_relation.mem_open U.2 hyU
  have htop : (⊤ : (Spec (.of O)).Opens) ≤ l ⁻¹ᵁ U := (Scheme.preimage_eq_top_of_closedPoint_mem l hyU).ge
  refine ⟨((Scheme.ΓSpecIso (.of O)).hom (l.appLE U ⊤ htop a) : L), Subtype.property _, ?_⟩
  rw [valuation_of_integral_zero_set_bounds.algebra_map_germ_eq_generic_germ U hyU hg a, (bound_index.dedekind_integrality X L _).2.1 U hg a _ hpU,
    ← ((bound_index.homogeneous_scheme_condition (Spec (.of O)) ⊤ L).1 _).2.2 X l U htop a _ trivial]
  refine ⟨trivial, ?_⟩
  have e := congrArg (fun k => k.hom (l.appLE U ⊤ htop a))
    (Scheme.germ_stalkClosedPointTo_Spec (R := .of O) (S := .of L) (CommRingCat.ofHom (algebraMap O L)))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at e
  exact e

end ValuationProlongation_3

theorem valuation_tuple_of_finite_hypotheses (_h : FiniteValuationHypotheses) : valuation_tuple_compatibility := by
  intro K L _ _ _ _ Φ d S W hW
  obtain ⟨φ, hφ⟩ : ∃ φ, Spec.map φ = (S.p ≫ Φ.π) ≫ Φ.b := ⟨_, Spec.map_preimage _⟩
  let c : ℚ →+* W := φ.hom.codRestrict W fun q => by rw [eq_ratCast]; exact hW q
  have hc : (algebraMap W K).comp c = φ.hom := rfl
  obtain ⟨t, ht, -⟩ := ValuationProlongation_3.lift Φ.b W (S.p ≫ Φ.π) (spec c) (by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hc, CommRingCat.ofHom_hom, hφ])
  refine ⟨t (closedPoint W), fun U hU => ?_⟩
  let i : W →+* U := ((algebraMap K L).comp W.subtype).codRestrict U fun a => hU a a.2
  have hi : (algebraMap U L).comp i = (algebraMap K L).comp (algebraMap W K) := rfl
  obtain ⟨l, hl, hπ⟩ := ValuationProlongation_3.lift Φ.π U S.q (spec i ≫ t) (by
    rw [S.base, ← ht, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hi])
  have e : Φ.π (l (closedPoint U)) = t (spec i (closedPoint U)) :=
    (Scheme.Hom.comp_apply l Φ.π _).symm.trans (hπ ▸ Scheme.Hom.comp_apply (spec i) t _)
  refine ⟨l (closedPoint U), hl ▸ ValuationProlongation_3.mab_100 U l, ?_, fun norm_bound_operator_action => ?_⟩
  · rw [e]
    exact (specializes_closedPoint _).map t.continuous
  · have : IsLocalHom (CommRingCat.ofHom i).hom := ⟨fun a h => by
      obtain ⟨u, hu⟩ := h.exists_right_inv
      have e : algebraMap K L a * u = 1 := congrArg Subtype.val hu
      have a0 : (a : K) ≠ 0 := fun z => by simp [z] at e
      have : algebraMap K L (a : K)⁻¹ ∈ U := by rw [map_inv₀, ← eq_inv_of_mul_eq_one_right e]; exact u.2
      exact .of_mul_eq_one ⟨_, (norm_bound_operator_action _).1 this⟩ (Subtype.ext (mul_inv_cancel₀ a0))⟩
    exact e.trans (congrArg t Spec_closedPoint)

end w_arith.UniformTestBounds.separates_subsets
