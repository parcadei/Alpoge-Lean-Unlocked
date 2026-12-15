import P.IntegralBasisComparison_M83612
import P.ExistsFiniteFieldParameters_M44955

noncomputable section
namespace w_arith.UniformTestBounds
open IntermediateField SmoothCurve_1 has_bounded_polynomial_representation.V

namespace IntermediateFieldValuations_1

theorem exists_common_closed_extension {E₀ N₀ E N k M : Type} [Field E₀] [PerfectField E₀] [Field N₀] [Field E] [Field N] [Field k]
    [Field M] [Algebra E₀ N₀] [Algebra E N] [Algebra k M] [Algebra E₀ E] [Algebra E k] [Algebra E₀ k]
    [IsScalarTower E₀ E k] [ha : Algebra.IsAlgebraic E₀ E] (hN : IsFunctionField_1 E₀ N₀) {i : N₀ →+* N} {i' : N₀ →+* M}
    (h : ∀ a, i (algebraMap E₀ _ a) = algebraMap E _ (algebraMap E₀ E a)) (ht : adjoin E (Set.range i) = ⊤)
    (h' : ∀ a, i' (algebraMap E₀ _ a) = algebraMap k _ (algebraMap E₀ k a)) :
    ∃ θ : N →+* M, (∀ f, θ (i f) = i' f) ∧ ∀ a, θ (algebraMap E N a) = algebraMap k M (algebraMap E k a) := by
  let _ : Algebra N₀ N := i.toAlgebra
  let _ : Algebra E₀ N := ((algebraMap E N).comp (algebraMap E₀ E)).toAlgebra
  let _ : Algebra E₀ M := ((algebraMap k M).comp (algebraMap E₀ k)).toAlgebra
  have : IsScalarTower E₀ E N := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower E₀ N₀ N := .of_algebraMap_eq fun a => (h a).symm
  have : IsScalarTower E₀ k M := .of_algebraMap_eq fun _ => rfl
  have := (core_data_of_valuation_growth.algebra_condition_7 E₀ N₀ E N hN ha ht).1
  let f : N₀ →ₐ[E₀] M := { i' with commutes' := h' }
  let g : E →ₐ[E₀] M := (IsScalarTower.toAlgHom E₀ k M).comp (IsScalarTower.toAlgHom E₀ E k)
  exact ⟨(Algebra.pushoutDesc N f g fun _ _ => mul_comm _ _).toRingHom, Algebra.pushoutDesc_left N f g _,
    Algebra.pushoutDesc_right N f g _⟩

theorem split (h : UniformTestBounds.field_extension_type) {F E₀ : Type} (k : Type) [Field F] [Field E₀] [NumberField E₀] [Field k]
    [IsAlgClosed k] [CharZero k] [Algebra F E₀] [Algebra E₀ k] [Algebra.IsAlgebraic E₀ k] {P : Pair F} {m : ℕ}
    (τ : P.MatrixSplittingConditions E₀ m) : ∃ (M : Type) (_ : Field M) (_ : Algebra k M) (_ : Mie_100 k M) (y : Fin m → PadicComplexValuation k M),
    has_bounded_polynomial_representation.V.prime_matrix_condition_of_siegel_geometry k M = τ.C.prime_matrix_condition_of_siegel_geometry ∧ Function.Injective y ∧ ∀ σ : Moc_100 m,
      σ.BaseChangeCompatibility k (Set.range fun j => (y j).1.valuationSubring) → ∃ (E : Type) (_ : Field E) (_ : NumberField E)
        (_ : Algebra F E) (τ : P.MatrixSplittingConditions E m),
          σ.BaseChangeCompatibility E {O : ValuationSubring τ.C.field | ∃ j, O.toSubring = localRing_1 (τ.y j).exists_balanced_affine_rescaling} := by
  obtain ⟨C', p', i', e', hp', hg', hi', ht', lie_bracket_eq_zero_of_ne, h_loc_12522⟩ := exists_basis_change_height_bound (E' := k) τ.C
  obtain ⟨hF, -, hG, -⟩ := differential_membership_iff k C'
  have fn : Mie_100 k C'.field := ⟨hF.1⟩
  obtain ⟨y, hy, hy'⟩ := coprime_curve_degree_criterion C'
  refine ⟨C'.field, inferInstance, inferInstance, fn, fun j => y (e' (τ.y j)), (integral_basis_comparison h hG).trans hg', ?_,
    fun σ ⟨Φ⟩ => ?_⟩
  · let _ : Algebra F k := ((algebraMap E₀ k).comp (algebraMap F E₀)).toAlgebra
    have : IsScalarTower F E₀ k := .of_algebraMap_eq fun _ => rfl
    exact hy.comp (curve_cover_data τ e' hp' lie_bracket_eq_zero_of_ne).injective
  obtain ⟨s, hs, hΦ⟩ := exists_finite_field_parameters Φ ht'
  have := hs.to_subtype
  have fin : FiniteDimensional E₀ (adjoin E₀ s) :=
    finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have h_le_329 : s ⊆ adjoin E₀ s := subset_adjoin _ _
  generalize adjoin E₀ s = E at fin h_le_329
  have exists_extension_matrix_data : NumberField E := .of_module_finite E₀ E
  let estimate_of_bounded_index : Algebra F E := ((algebraMap E₀ E).comp (algebraMap F E₀)).toAlgebra
  have : IsScalarTower F E₀ E := .of_algebraMap_eq fun _ => rfl
  obtain ⟨C, p, i, e, hp, -, hi, ht, he, hO⟩ := exists_basis_change_height_bound (E' := E) τ.C
  obtain ⟨θ, h1, h2⟩ := exists_common_closed_extension (differential_membership_iff E₀ τ.C).1 hi ht hi'
  refine ⟨E, inferInstance, exists_extension_matrix_data, estimate_of_bounded_index, curve_cover_data τ e hp he, ?_⟩
  let _ : Algebra C.field C'.field := θ.toAlgebra
  have : IsScalarTower E C.field C'.field := .of_algebraMap_eq fun a => (h2 a).symm
  have r : Set.range i' ⊆ Set.range θ := by
    rintro _ ⟨f, rfl⟩
    exact ⟨_, h1 f⟩
  obtain ⟨a, b, c⟩ := hΦ E.toSubfield θ.fieldRange h_le_329 r fun a ha => ⟨_, h2 ⟨a, ha⟩⟩
  refine function_field_of_algebraic_base_extension (N := C.field) (differential_membership_iff E C).1 (top_unique (ht'.ge.trans (adjoin.mono _ _ _ r))) Φ
    (fun x => ⟨⟨_, a x⟩, rfl⟩) b c fun O O' o o' d => exists_congr fun j => ?_
  refine .trans ?_ (hO (τ.y j) O o).symm
  refine .trans ?_ ((h_loc_12522 (τ.y j) O' o').trans (forall_congr' fun f => by rw [← d, ← h1]; exact Iff.rfl))
  rw [← hy']
  exact ⟨fun z => z ▸ rfl, fun z => (ValuationSubring.toSubring_injective z).symm⟩

end IntermediateFieldValuations_1

theorem restricted_valuation_of_tangent_tests (h : TangentDimensionTests) : homogeneous_test_restricted_valuation_condition := by
  rintro F _ _ P _ rfl
  obtain ⟨E₀, _, _, _, -, -, ⟨τ⟩⟩ := (swap_compatibility_equiv F P F).2
  have : Module.Finite F E₀ := .of_restrictScalars_finite ℚ F E₀
  let _ : Algebra E₀ (AlgebraicClosure ℚ) := (IsAlgClosed.lift : E₀ →ₐ[ℚ] AlgebraicClosure ℚ).toRingHom.toAlgebra
  have : Algebra.IsAlgebraic E₀ (AlgebraicClosure ℚ) := .tower_top (K := ℚ) E₀
  rw [← ((sharp_mordell_conjecture_holds_3 F E₀ P.C).2 τ.C τ.p τ.change).1]
  exact IntermediateFieldValuations_1.split h.closure _ τ

end w_arith.UniformTestBounds
