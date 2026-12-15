import P.OrthogonalTripotentDecomposition_M32657
import P.PolynomialExpressionBoundMapOfMonomial_M27013
import P.FinrankAdjoinLeCardOfGaloisLabels_M86264

set_option autoImplicit false
noncomputable section
namespace UniformBounds_1.IntermediateFieldGenerators_1
open IntermediateField GT Set

lemma semilinear_degree_transfer (hS : parabolic_automorphism_condition) {F F' W W' : Type} [Field F] [CharZero F] [Field F'] [Field W] [Field W'] [Algebra F W] [Algebra F' W']
    (s : F →+* F') (β : W →+* W') (h : ∀ c, β (algebraMap F W c) = algebraMap F' W' (s c)) (hW : GeneralType_1 F W)
    (hg : adjoin F' (range β) = ⊤) : GeneralType_1 F' W' := by
  let _ := s.toAlgebra
  let _ : Algebra F W' := ((algebraMap F' W').comp s).toAlgebra
  have : IsScalarTower F F' W' := .of_algebraMap_eq fun _ => rfl
  let j : W →ₐ[F] W' := ⟨β, h⟩
  exact hS F F' W' W j hW (fg_of_adjoin_range_eq_top j hg hW.1) (is_algebraic_of_adjoin_eq_top_1 _ hg)

theorem exists_independent_descent (hT : UniformBounds_1.prime_arithmetic_condition) (hC : UniformBounds_1.general_type_finite_sup_condition) (hS : UniformBounds_1.parabolic_automorphism_condition) (hD : UniformBounds_1.mv_polynomial_elimination_condition) : UniformBounds_1.number_field_prime_condition_16 := by
  intro k F L _ _ _ _ _ _ _ _ K _ _ j _ hfg hG hF W hW
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨-, hl, he⟩ := hT.1 k F L K j hfg hG hF
  have hf : ∀ C : IntermediateField k K, C.FG := fun C => GT.AdjoinTower.fg_of_le le_top hfg
  obtain ⟨C, ι, _, α, hα, h1, h2⟩ := exists_quartic_duplication_matrix j hF.1 (fun s => he F L j s hF) hf W
  have h3 : GeneralType_1 F (⨆ i, adjoin F (α i '' W) :) := hC F L ι (fun i => adjoin F (α i '' W)) fun i => by
    obtain ⟨s, hs⟩ := hα i
    obtain ⟨β, h4, h5⟩ := exists_embedding_generating_adjoin (α i) W
    exact semilinear_degree_transfer hS s β (fun c => Subtype.ext ((h4 _).trans (hs c))) hW h5
  rw [h1] at h3
  obtain ⟨j', h4⟩ := exists_generating_field_embedding j hl C
  exact ⟨C, hD k F _ C j' (fg_top_of_fg C (hf C)) h4 h3, h2⟩

end UniformBounds_1.IntermediateFieldGenerators_1
