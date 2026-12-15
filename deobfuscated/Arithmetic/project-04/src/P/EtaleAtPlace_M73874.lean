module
public import P.LocalNumberFieldValuationCondition_M62110
public import P.ExistsAnalyticInverseAdd_M62924

@[expose] public section

noncomputable section
open AlgebraicGeometry CategoryTheory IsLocalRing w_arith.V.SchemeSetting_1

namespace w_arith.MonotoneChainCompleteness.is_etale_at_place_1

variable {X : Scheme.{0}} [IsIntegral X]

private theorem regular_at_germ_to_function_field {U : X.Opens} [Nonempty U] (b : Γ(X, U))
    {x : X} (hx : x ∈ U) : formal_series_relation x (X.germToFunctionField U b) :=
  ⟨X.presheaf.germ U x hx b, Scheme.algebraMap_germ_eq_germToFunctionField X hx b⟩

private def valuation_center_2 {U : X.Opens} [Nonempty U] (O : ValuationSubring X.functionField)
    (hO : ∀ b : Γ(X, U), X.germToFunctionField U b ∈ O) : PrimeSpectrum Γ(X, U) :=
  ⟨(maximalIdeal O).comap ((X.germToFunctionField U).hom.codRestrict O.toSubring hO),
    Ideal.comap_isPrime _ _⟩

private theorem mem_center_iff_germ_valuation_lt_one {U : X.Opens} [Nonempty U]
    (O : ValuationSubring X.functionField) (hO : ∀ b : Γ(X, U), X.germToFunctionField U b ∈ O)
    (b : Γ(X, U)) :
    b ∈ (valuation_center_2 O hO).asIdeal ↔ O.valuation (X.germToFunctionField U b) < 1 :=
  O.valuation_lt_one_iff ⟨_, hO b⟩

private theorem valuation_ring_dominates_stalk {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U]
    (O : ValuationSubring X.functionField) (hO : ∀ b : Γ(X, U), X.germToFunctionField U b ∈ O)
    (hy : hU.fromSpec (valuation_center_2 O hO) ∈ U) :
    Dominates_1 O
      (algebraMap (X.presheaf.stalk (hU.fromSpec (valuation_center_2 O hO))) X.functionField) := by
  set p := valuation_center_2 O hO
  set x : U := ⟨hU.fromSpec p, hy⟩
  change Dominates_1 O (algebraMap (X.presheaf.stalk (x : X)) X.functionField)
  let : Algebra Γ(X, U) (X.presheaf.stalk (x : X)) := (X.presheaf.germ U x x.2).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk (x : X)) p.asIdeal :=
    hU.isLocalization_stalk' p hy
  have is_unit_of_matrix_base_change : ∀ b : Γ(X, U), algebraMap (X.presheaf.stalk (x : X)) X.functionField
      (algebraMap Γ(X, U) _ b) = X.germToFunctionField U b :=
    fun b => Scheme.algebraMap_germ_eq_germToFunctionField X hy b
  have com_102 : ∀ (r : Γ(X, U)) (s : p.asIdeal.primeCompl),
      O.valuation (algebraMap (X.presheaf.stalk (x : X)) X.functionField
        (IsLocalization.mk' _ r s)) = O.valuation (X.germToFunctionField U r) := by
    intro r s
    have hs : O.valuation (X.germToFunctionField U s) = 1 := by
      rcases O.valuation_lt_one_or_eq_one ⟨_, hO s⟩ with h | h
      · exact absurd ((mem_center_iff_germ_valuation_lt_one O hO s).mpr h) s.2
      · exact h
    have hspec := congrArg (fun a => O.valuation
      (algebraMap (X.presheaf.stalk (x : X)) X.functionField a))
      (IsLocalization.mk'_spec (X.presheaf.stalk (x : X)) r s)
    simp only [map_mul, is_unit_of_matrix_base_change] at hspec
    rw [hs, mul_one] at hspec
    exact hspec
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl a
    rw [← O.valuation_le_one_iff, com_102]
    exact O.valuation_le_one ⟨_, hO r⟩
  · obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl a
    rw [com_102]
    rw [IsLocalization.AtPrime.mk'_mem_maximal_iff (S := X.presheaf.stalk (x : X))
      (I := p.asIdeal)] at ha
    exact (mem_center_iff_germ_valuation_lt_one O hO r).mp ha

end w_arith.MonotoneChainCompleteness.is_etale_at_place_1

namespace w_arith.MonotoneChainCompleteness

theorem etale_at_place_1 : is_etale_at_place_1 := by
  intro k _ V U O ⟨x₀, hx₀⟩ hO
  have : Nonempty U.1 := ⟨⟨x₀, hx₀⟩⟩
  have h_loc_12522 : ∀ b : Γ(V.X, U.1), V.X.germToFunctionField U.1 b ∈ O := fun b =>
    hO _ fun x hx => is_etale_at_place_1.regular_at_germ_to_function_field b hx
  have hU : IsAffineOpen U.1 := U.2
  have hy : hU.fromSpec (is_etale_at_place_1.valuation_center_2 O h_loc_12522) ∈ U.1 := by
    rw [← SetLike.mem_coe, ← hU.range_fromSpec]
    exact ⟨_, rfl⟩
  exact ⟨_, hy, is_etale_at_place_1.valuation_ring_dominates_stalk hU O h_loc_12522 hy⟩

end w_arith.MonotoneChainCompleteness
