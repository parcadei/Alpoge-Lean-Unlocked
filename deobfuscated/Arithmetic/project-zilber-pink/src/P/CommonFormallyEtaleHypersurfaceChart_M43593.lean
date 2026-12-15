import P.ExistsPositiveTraceRatio_M58780
import P.ExistsIntegralCommutatorExpansion_M21339

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.Top
open Matrix Complex MvPolynomial

abbrev BoundedLieFiltration := IntermediateField ℚ ℂ
structure FermionicVacuumRelations (D : IsHypersurfacePresentation) (E : BoundedLieFiltration) where
  m : ℕ
  r : Fin m → ℕ
  A : ∀ j, Matrix (Fin (r j)) (Fin (r j)) ℤ
  U : Fin m → RootCorootAxioms D.n
  P : ∀ j, Lie.ComplexVectorPairData D.L D.y₀ E (A j) (U j)
  cm : Lie.complex_matrix_function_condition E
  sum : ⨆ j, U j = ⊤ ∧ ∀ i j, i ≠ j → U i ≤ D.exists_common_valuation_denominator (U j)
  prime_power_move_estimate : ∀ j, (P j).Full_1 ∧ (A j)ᵀ = A j ∧ 2 ≤ r j ∧ ∃ σ, (P j).μ σ ≠ 0
def FermionicVacuumRelations.box_parametrization_principle {D : IsHypersurfacePresentation} {E : BoundedLieFiltration} (p : FermionicVacuumRelations D E) : Prop :=
  ∀ j σ μ, Lie.complex_parameter_condition_1 (p.A j) ((p.P j).μ σ) μ → ∃ σ', (p.P j).μ σ' = μ
def is_admissible_form (D : IsHypersurfacePresentation) : Prop := ∃ E, ∃ p : FermionicVacuumRelations D E, p.box_parametrization_principle
def WeightFiltrationSplitting (r n : ℕ) (E : BoundedLieFiltration) : Prop := ∀ ν : AbsoluteValue ℂ ℝ, IsNonarchimedean ν → ν r < 1 → ∀ f : Polynomial ℤ, f.Monic →
  f.natDegree ≤ n → ∀ a : ℂ, Polynomial.aeval a f = 0 → ∀ ε : ℝ, 0 < ε → ∃ b ∈ E, star b = b ∧ ν (a - b) < ε
def CommonFormallyEtaleHypersurfaceChart (D : IsHypersurfacePresentation) (U₀ : RootCorootAxioms D.n) : Prop := D.Sub U₀ ∧
  ⊤ ≤ Submodule.span ℚ {v | ∃ ω : transform_compatible D.n ℚ, (∀ z, ω * ad D.L ℚ z = ad D.L ℚ z * ω) ∧ ∃ x ∈ U₀, v = ω *ᵥ x}
def hypersurface_root_condition (D : IsHypersurfacePresentation) (U₀ : RootCorootAxioms D.n) : Prop := CommonFormallyEtaleHypersurfaceChart D U₀ ∧ ∃ E, ∃ p : FermionicVacuumRelations D E, p.box_parametrization_principle ∧
  ∃ r : ℕ, r.Prime ∧ 3 < r ∧ WeightFiltrationSplitting r (Module.finrank ℚ U₀) E
structure AffineLieMorphism (D D' : IsHypersurfacePresentation) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (z : complex_coordinate_condition D'.n ℝ) : Prop where
  lie : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α
  exists_common_valuation_denominator : ad D'.L ℝ z * exists_positive_trace_ratio α = 0 ∧ D'.aev_100 (D'.subobject_of_weighted_submodule z) = ⊥
  mem : ∀ y ∈ D.X, exists_positive_trace_ratio α *ᵥ y + z ∈ D'.X
  ker : ∀ x, α *ᵥ x = 0 → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field x = 0
def theta_hypersurface_condition (S : DerivationEmbeddingInvariance) (D : IsHypersurfacePresentation) (O : Set (complex_coordinate_condition D.n ℝ)) : Prop := ∃ c : ℕ, ∀ y ∈ O, ∀ k η, (S.C D).GeneratedFunctionAlgebra k y → (S.C D).arithmetic_point_condition k y η →
  ∃ N, D.BoundedCoefficientFamily y N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def even_theta_relation_condition_3 (S : DerivationEmbeddingInvariance) : Prop := ∀ D U₀, hypersurface_root_condition D U₀ → theta_hypersurface_condition S D (derivation_residue_set U₀)

def filtration_even_theta_condition : Prop := ∀ (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℚ 𝔤] [FiniteDimensional ℚ 𝔤], ∃ (n : ℕ) (L : IntegralLieBracket n)
  (e : 𝔤 ≃ₗ[ℚ] complex_coordinate_condition n ℚ), ∀ x y, e ⁅x, y⁆ = ad L ℚ (e x) *ᵥ e y
def polynomial_method_hypothesis : Prop := ∀ D : IsHypersurfacePresentation, ∃ (m : ℕ) (F : Fin m → IsHypersurfacePresentation) (π : ∀ j, Matrix (Fin (F j).n) (Fin D.n) ℚ),
  (∀ j, Lie.Isn_100 (F j).L ∧ (F j).y₀ ≠ 0 ∧ D.Hom (F j) (π j) ∧ (π j).rank = (F j).n) ∧
    ∀ x, (∀ j, π j *ᵥ x = 0) → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field x = 0
def hypersurface_size_condition_2 : Prop := ∀ (D : IsHypersurfacePresentation) E r A (P : Lie.ComplexVectorPairData D.L D.y₀ E (r := r) A ⊤), Lie.complex_matrix_function_condition E → P.Full_1 → D.y₀ ≠ 0 →
  Lie.Ab A (Set.range P.μ) → ∃ D' α z, AffineLieMorphism D D' α z ∧ Nonempty (FermionicVacuumRelations D' E)
def eventual_linear_change_height_criterion : Prop := ∀ (s : Finset BoundedLieFiltration) (n : ℕ), (∀ E ∈ s, Lie.complex_matrix_function_condition E) → ∃ (r : ℕ) (E : BoundedLieFiltration), r.Prime ∧ 3 < r ∧ Lie.complex_matrix_function_condition E ∧ WeightFiltrationSplitting r n E ∧
  ∀ E' ∈ s, E' ≤ E ∧ n * Module.finrank ℚ E' ≤ Module.finrank ℚ E
def intermediate_field_valuation_condition_22 : Prop := ∀ (m : ℕ) (F : Fin m → IsHypersurfacePresentation), ∃ (D : IsHypersurfacePresentation) (ι : ∀ j, Matrix (Fin D.n) (Fin (F j).n) ℚ),
  (∀ j x, ι j * ad (F j).L ℚ x = ad D.L ℚ (ι j *ᵥ x) * ι j ∧ ∀ i, i ≠ j → ad D.L ℚ (ι j *ᵥ x) * ι i = 0) ∧
  Function.Bijective (fun x : ∀ j, complex_coordinate_condition (F j).n ℚ => ∑ j, ι j *ᵥ x j) ∧
  (∀ y : ∀ j, complex_coordinate_condition (F j).n ℝ, ∑ j, exists_positive_trace_ratio (ι j) *ᵥ y j ∈ D.X ↔ ∀ j, y j ∈ (F j).X) ∧
  ∀ E, Lie.complex_matrix_function_condition E → (∀ j, ∃ p : FermionicVacuumRelations (F j) E, p.box_parametrization_principle) → ∃ p : FermionicVacuumRelations D E, p.box_parametrization_principle
def SubobjectUltraproduct : Prop := ∀ (D : IsHypersurfacePresentation) E', Nonempty (FermionicVacuumRelations D E') → ∃ n : ℕ, ∀ E, Lie.complex_matrix_function_condition E → E' ≤ E →
  n * Module.finrank ℚ E' ≤ Module.finrank ℚ E → ∃ D' α, AffineLieMorphism D D' α 0 ∧ CommonFormallyEtaleHypersurfaceChart D' (LinearMap.range α.mulVecLin) ∧
    ∃ p : FermionicVacuumRelations D' E, p.box_parametrization_principle
def absolute_value_extension_condition : Prop := ∀ D : IsHypersurfacePresentation, ∃ D' α z U₀, AffineLieMorphism D D' α z ∧ hypersurface_root_condition D' U₀ ∧ ∀ y ∈ D.X, exists_positive_trace_ratio α *ᵥ y + z ∈ derivation_residue_set U₀
def absolute_value_extension_of_ultraproduct : Prop := Lie.bounded_convex_lie_chart_laws → Lie.matrix_extension_property → Lie.matrix_extension_condition_4 → Lie.intermediate_field_matrix_condition_4 → Lie.integral_commutator_matrix_condition → polynomial_method_hypothesis → hypersurface_size_condition_2 → eventual_linear_change_height_criterion → intermediate_field_valuation_condition_22 → SubobjectUltraproduct → absolute_value_extension_condition

def analytic_continuation_hypothesis_1 : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (𝓡 : Set (MvPolynomial (κ ⊕ κ') ℂ)),
  (∀ f ∈ 𝓡, ∀ μ, IsAlgebraic ℚ (f.coeff μ)) → (∀ p, {q | ∀ f ∈ 𝓡, eval (Sum.elim p q) f = 0}.Countable) →
  ∃ c : ℕ, ∀ p q (k : BoundedLieFiltration) (s : ℂ) (η : ℝ), (∀ f ∈ 𝓡, eval (Sum.elim p q) f = 0) → FiniteDimensional ℚ k → s ≠ 0 → 0 ≤ η →
    (∀ i : Option κ, s * i.elim 1 p ∈ k ∧ IsIntegral ℤ (s * i.elim 1 p) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (s * i.elim 1 p)‖ ≤ Real.exp η) →
    ∃ (k' : BoundedLieFiltration) (s' : ℂ), k ≤ k' ∧ FiniteDimensional ℚ k' ∧ Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧ s' ≠ 0 ∧
      ∀ i : Option κ', s' * i.elim 1 q ∈ k' ∧ IsIntegral ℤ (s' * i.elim 1 q) ∧
        ∀ σ : ℂ ≃+* ℂ, ‖σ (s' * i.elim 1 q)‖ ≤ Real.exp (c * (η + 1))
def affine_lie_arithmetic_point_transfer : Prop := ∀ (D D' : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) (C' : D'.LevelIndexedCoordinateFamily) α z, AffineLieMorphism D D' α z → ∃ c : ℕ, ∀ y k η, C.GeneratedFunctionAlgebra k y → C.arithmetic_point_condition k y η →
  ∃ k', k ≤ k' ∧ Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧ C'.GeneratedFunctionAlgebra k' (exists_positive_trace_ratio α *ᵥ y + z) ∧
    C'.arithmetic_point_condition k' (exists_positive_trace_ratio α *ᵥ y + z) (c * (η + 1))
def absolute_value_extension_condition_4 : Prop := ∀ (D D' : IsHypersurfacePresentation) α z, AffineLieMorphism D D' α z → ∃ c : ℕ, ∀ y ∈ D.X, ∀ N', D'.BoundedCoefficientFamily (exists_positive_trace_ratio α *ᵥ y + z) N' →
  ∃ N, D.BoundedCoefficientFamily y N ∧ N ≤ (N' + 2) ^ c
def analytic_extension_of_exponential_coordinates : Prop := absolute_value_extension_condition → affine_lie_arithmetic_point_transfer → absolute_value_extension_condition_4 → ∀ S, even_theta_relation_condition_3 S → is_admissible_theta_system S

end finite_scale_index.Top
