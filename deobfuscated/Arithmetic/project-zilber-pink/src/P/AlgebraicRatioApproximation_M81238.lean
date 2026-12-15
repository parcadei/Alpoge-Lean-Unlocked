import P.PadicComplexValuation_M53575

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.E7
open Matrix Complex NumberField finite_scale_index.indexed_polynomial_row
open multivariate_polynomial_analytic_hypothesis (Pad_200 pairing_condition_of_abs_det_le)
open E (Equ_100 PeriodIsogenyData complex_linear_map_of_rational)
open finite_scale_index.Lie (ProductFieldAutomorphism exists_integral_commutator_expansion)

def period_isogeny_commutes_with_congruence : Prop := ∀ (D : IsHypersurfacePresentation) (l M : ℕ), l.Prime → 3 ≤ M → M.Coprime l → ∀ α ∈ PeriodIsogenyData D l M, ∀ ω ∈ W.matrix_sequence_congruence D, α * ω = ω * α
def adic_idempotent_span_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (m : ℕ) (ω : F →+* transform_compatible m ℚ) (l : ℕ) [Fact l.Prime] (ε : transform_compatible m ℚ_[l]),
  (∀ b : 𝓞 F, ∃ A, ω b = pairing_condition_of_abs_det_le A) → ε ∈ Submodule.span ℚ_[l] (complex_linear_map_of_rational '' Set.range ω) → ε * ε = ε → recursive_degree_bound_1 1 ε
def iterate_continuity_condition : Prop := ∀ n (L : IntegralLieBracket n) (l : ℕ) [Fact l.Prime] (h Z : complex_coordinate_condition n ℚ_[l]) (𝔰 : polynomial_base n ℚ_[l]) (T lam : transform_compatible n ℚ_[l]) (e : ℕ), 0 < e →
  projection_sum_smul_eq_self L h = ⊤ → (∀ i, ∀ v ∈ wt L h i, lam *ᵥ v = ((l : ℚ_[l]) ^ e) ^ i • v) → ProductFieldAutomorphism L T → (∀ a ∈ insert h (𝔰 : Set _), T *ᵥ a = a) →
  Z ∈ 𝔰 → IsNilpotent (ad L ℚ_[l] Z) → ∃ C : ℝ, ∀ ϑ, local_bracket_compatibility L ϑ → (∀ g ∈ ({ϑ, ϑ⁻¹} : Set _), g ∈ Algebra.adjoin ℚ_[l]
    (ad L ℚ_[l] '' ↑(wt L h 0 ⊓ exists_spanning_field_generators L 𝔰 ⊔ ⨆ i > 0, wt L h i))) → ∀ (B : ℕ) (s : ℚ_[l]), ‖s‖ ≤ l ^ B →
    let g := IsNilpotent.exp (s • ad L ℚ_[l] Z) * lam ^ (2 * n * B) * ϑ
    recursive_degree_bound_1 C (g * T * g⁻¹)
def minimal_polynomial_condition_1 : Prop := lie_valuation_induction fun {n} L K _ I => ∃ h ∈ I, projection_sum_smul_eq_self L h = ⊤ ∧ ∃ s : Finset (complex_coordinate_condition n K), (∀ a ∈ s, a ∈ I ∧ projection_sum_smul_eq_self L a = ⊤ ∧
  ∀ b, exists_integral_commutator_expansion L K h b = 0 → exists_integral_commutator_expansion L K a b = 0) ∧ ∀ b ∈ I, exists_integral_commutator_expansion L K h b = 0 → b ∈ Submodule.span K (s : Set _)
def number_field_minpoly_condition_1 : Prop := lie_valuation_induction fun {n} L K _ I => ∀ (A : transform_compatible n K), ∀ x ∈ I, (minpoly K A).Separable → ad L K x ∈ Algebra.adjoin K {A} →
  ¬ I ≤ projection_sum_smul_eq_self L x → ∃ T ∈ Algebra.adjoin K {ad L K x}, ProductFieldAutomorphism L T ∧ IsOfFinOrder T ∧ (∀ v ∈ projection_sum_smul_eq_self L x, T *ᵥ v = v) ∧
    ∀ 𝔫, Lie.Sub L 𝔫 → (∀ v, T *ᵥ v - v ∈ 𝔫) → I ≤ 𝔫
def polynomial_method_condition_1 : Prop := ∀ (l : ℕ) [Fact l.Prime] (s : Finset (weighted_integrality_condition l)), (∀ τ : weighted_integrality_condition l ≃+* ℂ, ∀ c ∈ s, star (τ c) = τ c) →
  ∃ (L : Equ_100) (_ : NumberField L) (_ : IsTotallyReal L) (_ : IsGalois ℚ L) (j : L →+* weighted_integrality_condition l), ↑s ⊆ Set.range j
def prime_valuation_condition_2 : Prop := ∀ n (L : IntegralLieBracket n), ∀ x ∈ homogeneous_system_of_integral_extension L, ∀ s : transform_compatible n ℂ, sᵀ * scaled_mul_mem_filtration L ℂ * s = scaled_mul_mem_filtration L ℂ → Commute s (ad L ℂ (block_mem_lie_algebra_iff x)) →
  Commute s (s.map star) → IsOfFinOrder s → s.map star = s
def intermediate_field_analyticity_1 : Prop := ∀ (L : Equ_100) (σ : ℂ ≃+* ℂ) (r : ℕ), FiniteDimensional ℚ L → 0 < r →
  ∃ (p : ℕ) (v : Pad_200 p), IntegralValuations_3.val_166 v ∧ ¬ p ∣ r ∧ ∀ a ∈ L, v.σ a = σ a
def number_field_condition_45 : Prop := E.analytic_matrix_condition_17 → IntegralValuations_3.valuation_conditions_comap_iff → intermediate_field_analyticity_1
def number_field_minpoly_condition_3 : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) k y (M : ℕ), C.GeneratedFunctionAlgebra k y → 0 < M → ∃ k' : Equ_100, k ≤ k' ∧ C.GeneratedFunctionAlgebra k' y ∧
  ∀ u, E.compatible_group_actions C k' y u → ConjugatePeriodLattice M (u M) 1
def algebraic_ratio_approximation : Prop := ∀ (D : IsHypersurfacePresentation) U y, D.lie_subspace_compatible U y → E.conjugate_orbit_condition D U → ∃ V x 𝔱, D.SmallRangeSequence V y ∧ (∀ a ∈ V, ∀ b ∈ U, ad D.L ℚ a *ᵥ b ∈ U) ∧
  x ∈ D.analytic_sequence_of_auxiliary_hypotheses V y ∧ D.SmallRangeSequence 𝔱 x ∧ D.exists_common_valuation_denominator 𝔱 = 𝔱 ∧ 𝔱 ≤ V
end finite_scale_index.E7
