module
public import P.ExistsSectionDerivativeMatrix_M69096
import P.ExistsAnalyticInverseAdd_M62924

@[expose] public section

namespace w_arith.MonotoneChainCompleteness
open AlgebraicGeometry CategoryTheory w_arith.V.SchemeSetting_1

namespace function_field_fraction_of_stalk

private theorem is_unit_germ_of_not_mem_prime {X : Scheme.{0}} {U : X.Opens}
    (hU : IsAffineOpen U) (p : PrimeSpectrum Γ(X, U)) {s : Γ(X, U)} (hs : s ∉ p.asIdeal) :
    IsUnit (X.presheaf.germ U (hU.fromSpec p) (from_spec_mem_affine_open hU p) s) := by
  have hx : hU.fromSpec p ∈ U := from_spec_mem_affine_open hU p
  let _ : Algebra Γ(X, U) (X.presheaf.stalk (hU.fromSpec p)) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨hU.fromSpec p, hx⟩
  have : IsLocalization p.asIdeal.primeCompl (X.presheaf.stalk (hU.fromSpec p)) :=
    hU.isLocalization_stalk' p hx
  exact IsLocalization.map_units (X.presheaf.stalk (hU.fromSpec p))
    (⟨s, hs⟩ : p.asIdeal.primeCompl)

end function_field_fraction_of_stalk

open function_field_fraction_of_stalk in
theorem scheme_condition_holds : function_field_fraction_of_stalk := by
  intro k _ V U x f hx hf
  have hU := U.2
  have : Nonempty U.1 := ⟨⟨x, hx⟩⟩
  obtain ⟨p, rfl⟩ : x ∈ Set.range hU.fromSpec := by rw [hU.range_fromSpec]; exact hx
  obtain ⟨s, hs, a, ha⟩ := (local_relation_iff_clear_denominator hU p f).1 hf
  have hreg : ∀ c : Γ(V.X, U.1), ∀ y ∈ U.1, formal_series_relation y (V.X.germToFunctionField U.1 c) :=
    fun c ↦ (mem_germ_range_iff hU _).1 ⟨c, rfl⟩
  refine ⟨V.X.germToFunctionField U.1 a, V.X.germToFunctionField U.1 s,
    fun y hy ↦ ⟨hreg a y hy, hreg s y hy⟩, ?_, ha.symm⟩
  rw [← Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) (from_spec_mem_affine_open hU p) s,
    ProperIntegralVariety.unit_at_iff_stalk_unit]
  exact is_unit_germ_of_not_mem_prime hU p hs

end w_arith.MonotoneChainCompleteness
