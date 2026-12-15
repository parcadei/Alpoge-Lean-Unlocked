module
public import P.ToProperIntegralVariety_M25134
public import P.ExistsAnalyticInverseAdd_M62924

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness
open AlgebraicGeometry CategoryTheory w_arith.V.SchemeSetting_1

namespace exists_variety_point_preserving_relations
variable {k : Type} [Field k] {V : ProperIntegralSchemeData k} {F : Type} [Field F] [Algebra k F]

private theorem map_germ_const (x : V.X) (c : k) :
    algebraMap (V.X.presheaf.stalk x) V.K (V.X.presheaf.germ ⊤ x trivial (V.const c)) =
      algebraMap k V.K c := by
  have : Nonempty (⊤ : V.X.Opens) := ⟨⟨x, trivial⟩⟩
  rw [V.algebraMap_eq, Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) (U := ⊤) trivial]
  rfl

private def toFieldValuedPoint (P : V.FieldValuedPoint F) : (to_proper_integral_variety V).FieldValuedPoint F where
  pt := P.pt
  eval := P.iso.toRingHom.comp (V.X.residue P.pt).hom
  isLocalHom := ⟨fun a ha => by
    have h : IsLocalRing.residue (V.X.presheaf.stalk P.pt) a ≠ 0 := fun h₀ => by
      have h₁ : (V.X.residue P.pt).hom a = 0 := h₀
      exact ha.ne_zero (show P.iso ((V.X.residue P.pt).hom a) = 0 by rw [h₁, map_zero])
    exact (IsLocalRing.residue_ne_zero_iff_isUnit a).1 h⟩
  eval_const c a h := by
    obtain rfl : a = V.X.presheaf.germ ⊤ P.pt trivial (V.const c) :=
      stalk_to_function_field_injective (X := V.X) P.pt (h.trans (map_germ_const P.pt c).symm)
    exact P.residue_const c

private theorem unit_at_of_finite_family (P : V.FieldValuedPoint F) {ι E : Type} [AddCommGroup E] [Module V.K E]
    {e : E} {f : ι → V.K} (he : e ≠ 0)
    (hf : ∀ i, f i = 0 ∨ ProperIntegralVariety.is_unit_at (V := to_proper_integral_variety V) P.pt (f i)) {w : E}
    {a : ι → V.X.presheaf.stalk P.pt} (hw : w ≠ 0)
    (period_pairing_add_left_1 : ∀ i, f i • e = algebraMap (V.X.presheaf.stalk P.pt) V.K (a i) • w)
    (ha : ∃ i, IsUnit (a i)) :
    ∃ v : V.K, ProperIntegralVariety.is_unit_at (V := to_proper_integral_variety V) P.pt v ∧
      ∀ i, algebraMap (V.X.presheaf.stalk P.pt) V.K (a i) = f i * v := by
  obtain ⟨i₀, hi₀⟩ := ha
  have hα : ProperIntegralVariety.is_unit_at (V := to_proper_integral_variety V) P.pt
      (algebraMap (V.X.presheaf.stalk P.pt) V.K (a i₀)) :=
    (ProperIntegralVariety.unit_at_iff_stalk_unit (V := to_proper_integral_variety V) (x := P.pt)).2 hi₀
  set u := (algebraMap (V.X.presheaf.stalk P.pt) V.K (a i₀))⁻¹ * f i₀ with h_arg_6372
  have hwu : w = u • e := by
    rw [h_arg_6372, mul_smul, period_pairing_add_left_1 i₀, smul_smul, inv_mul_cancel₀ hα.1, one_smul]
  have hu : u ≠ 0 := fun h => hw (by rw [hwu, h, zero_smul])
  have hf₀ : f i₀ ≠ 0 := fun h => hu (by rw [h_arg_6372, h, mul_zero])
  have hunit : ProperIntegralVariety.is_unit_at (V := to_proper_integral_variety V) P.pt (f i₀) := (hf i₀).resolve_left hf₀
  refine ⟨u⁻¹, ?_, fun i => ?_⟩
  · rw [h_arg_6372, mul_inv, inv_inv]
    exact hα.mul hunit.exi_104
  · have h : f i • e = (algebraMap (V.X.presheaf.stalk P.pt) V.K (a i) * u) • e := by
      rw [period_pairing_add_left_1 i, hwu, smul_smul]
    rw [smul_left_injective V.K he h, mul_inv_cancel_right₀ hu]

end exists_variety_point_preserving_relations

open exists_variety_point_preserving_relations in
theorem arithmetic_scheme_criterion : exists_variety_point_preserving_relations := by
  intro k _ V F _ _ P
  refine ⟨toFieldValuedPoint P, rfl, ?_⟩
  intro ι E _ _ e f z he hf ⟨w, a, hw, period_pairing_add_left_1, ha, hz⟩
  obtain ⟨v, wed_100, hav⟩ := unit_at_of_finite_family P he hf hw period_pairing_add_left_1 ha
  refine ⟨(toFieldValuedPoint P).value_1 v, ((toFieldValuedPoint P).value_ne_zero_iff_is_unit_at_1).2 wed_100, funext fun i => ?_⟩
  have hreg : formal_series_relation P.pt (f i) :=
    (hf i).elim (fun h => h ▸ ⟨0, map_zero _⟩) (fun h => h.2.1)
  have com_102 : (toFieldValuedPoint P).value_1 (f i * v) = (toFieldValuedPoint P).eval (a i) := by
    rw [← hav i]
    exact (toFieldValuedPoint P).homogeneous_coeff_scalar_tower (a i)
  calc z i = (toFieldValuedPoint P).eval (a i) := hz i
    _ = (toFieldValuedPoint P).value_1 (f i * v) := com_102.symm
    _ = (toFieldValuedPoint P).value_1 (f i) * (toFieldValuedPoint P).value_1 v := ProperIntegralVariety.FieldValuedPoint.theta_eq_base_mul_eval _ hreg wed_100.2.1
    _ = ((toFieldValuedPoint P).value_1 v • ((toFieldValuedPoint P).value_1 ∘ f)) i := mul_comm _ _

end w_arith.MonotoneChainCompleteness
