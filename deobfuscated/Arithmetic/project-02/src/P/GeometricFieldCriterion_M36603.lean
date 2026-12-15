import P.AdmissibleHeightIndexOfAdaptedBasis_M21329
import P.ExistsAnalyticInverseAdd_M62924

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open AlgebraicGeometry w_arith.MonotoneChainCompleteness w_arith.V.SchemeSetting_1

namespace local_valuation_model_condition
variable {k : Type} [Field k] {V : ProperIntegralVariety k} {F : Type} [Field F] [Algebra k F]

def local_ring_point_hom (P : V.FieldValuedPoint F) : localRing_1 P.pt →+* F :=
  P.eval.comp (RingEquiv.ofLeftInverse
    (Function.leftInverse_invFun (stalk_to_function_field_injective P.pt))).symm.toRingHom

theorem local_eval_algebra_map (P : V.FieldValuedPoint F) (a : V.X.presheaf.stalk P.pt)
    (h : algebraMap _ V.K a ∈ localRing_1 P.pt) : local_ring_point_hom P ⟨_, h⟩ = P.eval a := by
  change P.eval (Function.invFun _ (algebraMap _ V.K a)) = P.eval a
  rw [Function.leftInverse_invFun (stalk_to_function_field_injective P.pt) a]

def restrict_field_valued_point (P : V.FieldValuedPoint F) : w_arith.V.FieldValuedPoint V.K F := ⟨localRing_1 P.pt, local_ring_point_hom P⟩

theorem local_ring_point_hom_val (P : V.FieldValuedPoint F) : (restrict_field_valued_point P).val = P.value_1 := by
  funext y
  rw [w_arith.V.FieldValuedPoint.val]
  split_ifs with hy
  · obtain ⟨a, rfl⟩ := hy
    rw [ProperIntegralVariety.FieldValuedPoint.homogeneous_coeff_scalar_tower]
    exact local_eval_algebra_map P a _
  · exact (Function.extend_apply' (g := P.eval) (e' := (0 : V.K → F)) _ hy).symm

theorem charted_deformation_of_point (P : V.FieldValuedPoint F) : EffectiveHeightBounds.ChartedDeformationData (restrict_field_valued_point P) := by
  intro f _ hf
  rw [local_ring_point_hom_val] at hf
  exact (P.value_ne_zero_iff_is_unit_at_1.1 hf).2.2

theorem closure_local_ring_eq_top (x : V.X) : Subfield.closure (localRing_1 x : Set V.K) = ⊤ := by
  refine eq_top_iff.2 fun f _ => ?_
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := V.X.presheaf.stalk x) f
  exact Subfield.div_mem _ (Subfield.subset_closure ⟨a, rfl⟩) (Subfield.subset_closure ⟨b, rfl⟩)

end local_valuation_model_condition

theorem geometric_field_criterion : local_valuation_model_condition := by
  intro k _ _ V F _ _ P
  exact ⟨local_valuation_model_condition.restrict_field_valued_point P, local_valuation_model_condition.local_ring_point_hom_val P, fun _ => Iff.rfl,
    local_valuation_model_condition.charted_deformation_of_point P, local_valuation_model_condition.closure_local_ring_eq_top P.pt⟩

end w_arith.V.number_field_polynomial_2
