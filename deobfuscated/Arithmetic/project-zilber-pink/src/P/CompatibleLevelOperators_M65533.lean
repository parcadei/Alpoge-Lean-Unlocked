import P.SumPullbackEqOfBilinearFormEq_M47845
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_matrix_data
open Matrix Complex Filter Topology
open SiegelGeometry (HomogeneousEliminationData)

section
variable (D : IsHypersurfacePresentation)
abbrev differential_generation_condition := complex_coordinate_condition D.n ℝ → ℂ
def height_estimate_of_quartic_duplication (g : transform_compatible D.n ℝ) (k : ℕ) (f : differential_generation_condition D) : differential_generation_condition D := fun y => f (g *ᵥ y) / D.automorphy_factor_pow_ne_zero_and_continuous (g.map ofReal) y ^ k
def hypersurface_presentation_inr (k : ℕ) (x : complex_coordinate_condition D.n ℝ) (f : differential_generation_condition D) : differential_generation_condition D := fun y =>
  deriv (fun t : ℝ => height_estimate_of_quartic_duplication D (NormedSpace.exp (ad D.L ℝ (t • x))) k f y) 0
def exists_glued_residue_data (k : ℕ) (w : List (complex_coordinate_condition D.n ℂ)) (f : differential_generation_condition D) : differential_generation_condition D :=
  w.foldr (fun x f y => hypersurface_presentation_inr D k (re ∘ x) f y + I * hypersurface_presentation_inr D k (im ∘ x) f y) f
def analytic_at_point (f : differential_generation_condition D) (y : complex_coordinate_condition D.n ℝ) : Prop := ∃ φ, AnalyticAt ℂ φ (D.co D.y₀ y) ∧ ∀ᶠ x in 𝓝[D.X] y, f x = φ (D.co D.y₀ x)
structure RationalAndLocalMatrixData where
  σ : ℂ ≃+* ℂ
  y : complex_coordinate_condition D.n ℝ
  y' : complex_coordinate_condition D.n ℝ
  h : transform_compatible D.n ℂ
  s : ℂ
  ok : y ∈ D.X ∧ y' ∈ D.X ∧ N.ProductFieldAutomorphism D h ∧ s ≠ 0 ∧ D.exi_101 y' * h * (D.exi_101 y).map σ = h * (D.exi_101 y).map σ
def rational_transform_condition_1 (g : transform_compatible D.n ℚ) : Prop := D.OrderedFamilyIso D g ∧ ∀ x, (∀ y ∈ D.X, ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field x = 0) → g *ᵥ x = x
def FinitelyGeneratedRelAlgClosedBase (k : ℕ) (f : differential_generation_condition D) : Prop := f ∈ D.affine_pullback_mem ∧ ((fun γ (y : D.X) => analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ k f y) '' D.norm_kronecker_eq_mul 3).Finite
def admissible_transform (e : transform_compatible D.n ℝ) : Prop := (∀ y ∈ D.X, e *ᵥ y = y) ∧ ∀ v, e *ᵥ v ∈ Submodule.span ℝ D.X ∧
  ∀ y ∈ D.X, ad D.L ℝ y *ᵥ (v - e *ᵥ v) = 0
def HasComplexityBound (α : transform_compatible D.n ℚ) (y : complex_coordinate_condition D.n ℝ) (x : complex_coordinate_condition D.n ℚ) : Prop := rational_transform_condition_1 D α ∧ D.complex_matrix_function_condition y ∧ exists_positive_trace_ratio α *ᵥ y = y ∧ x ∈ D.subobject_of_weighted_submodule y ∧
  Algebra.adjoin ℚ {α} = Algebra.adjoin ℚ {ad D.L ℚ x}
def extend_with_witnesses : Submonoid (transform_compatible D.n ℚ) := Submonoid.closure {α | ∃ y x, HasComplexityBound D α y x}
variable {D}
def RationalAndLocalMatrixData.J (c : RationalAndLocalMatrixData D) (k : ℕ) (f f' : differential_generation_condition D) : Prop := analytic_at_point D f c.y ∧ analytic_at_point D f' c.y' ∧ ∀ w : List (complex_coordinate_condition D.n ℚ),
  c.σ (exists_glued_residue_data D k (w.map fun x => block_mem_lie_algebra_iff (cartier_operator_of_perfect_field x)) f c.y) = c.s ^ k * exists_glued_residue_data D k (w.map fun x => c.h *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field x)) f' c.y'
def RationalAndLocalMatrixData.theta_pair_condition (c : RationalAndLocalMatrixData D) {κ : Type} (k : ℕ) (θ θ' : complex_coordinate_condition D.n ℝ → κ → ℂ) : Prop := ∀ i, c.J k (θ · i) (θ' · i)
def AnalyticParametrization (M k : ℕ) {r : ℕ} (θ : complex_coordinate_condition D.n ℝ → Fin r → ℂ) : Prop := (∃ 𝒯, D.Base M θ 𝒯 ∧ ∀ T ∈ 𝒯, T.card = 1) ∧
   0 < k ∧ (∀ i, D.OrthogonalTripotentDecomposition M k (θ · i)) ∧ (LinearIndependent ℂ fun i (y : D.X) => θ y i) ∧ ∀ j f, D.OrthogonalTripotentDecomposition M (k * j) f →
    ∃ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous j ∧ ∀ y ∈ D.X, f y = MvPolynomial.eval (θ y) P
end
def galois_valuation_estimate : Filter (ℂ ≃+* ℂ) := 𝓟 {σ | ∀ z, IsAlgebraic ℚ z → σ z = z} ⊓ ⨅ z, comap (fun σ => σ z) (𝓝 z)
def power_series_evaluation_condition (P : ∀ {D : IsHypersurfacePresentation} (_ : ℕ) {r : ℕ}, (complex_coordinate_condition D.n ℝ → Fin r → ℂ) → Prop) : Prop := ∀ (D : IsHypersurfacePresentation) k r θ, AnalyticParametrization (D := D) 3 k θ → @P D k r θ

def analytic_polynomial_condition_112 : Prop := ∀ (D : IsHypersurfacePresentation) (c : RationalAndLocalMatrixData D), (∀ k f f' f'', c.J k f f' → (c.J k f f'' ↔ f' =ᶠ[𝓝[D.X] c.y'] f'')) ∧
  (∀ k l f f' g g' a, c.J k f f' → c.J l g g' → c.J (k + l) (f * g) (f' * g') ∧ (k = l → c.J k (a • f + g) (c.σ a • f' + g'))) ∧
  c.J 0 1 1 ∧ (∃ d : RationalAndLocalMatrixData D, d.σ = c.σ.symm ∧ d.y = c.y' ∧ d.y' = c.y ∧ ∀ k f f', c.J k f f' ↔ d.J k f' f) ∧
  (∀ d : RationalAndLocalMatrixData D, d.y = c.y' → ∃ e : RationalAndLocalMatrixData D, e.σ = c.σ.trans d.σ ∧ e.y = c.y ∧ e.y' = d.y' ∧ e.h = d.h * c.h.map d.σ ∧
    ∀ k f f' f'', c.J k f f' → d.J k f' f'' → e.J k f f'') ∧ ∀ g, analytic_on_complex_ball.differential_height_family_condition D g → ∃ d : RationalAndLocalMatrixData D, d.σ = .refl ℂ ∧ d.y = c.y ∧
    d.y' = g *ᵥ c.y ∧ d.h = g.map ofReal ∧ ∀ k f, analytic_at_point D f d.y' → d.J k (height_estimate_of_quartic_duplication D g k f) f
def series_evaluation_algebra : Prop := ∀ (D : IsHypersurfacePresentation) M k, 0 < M → 3 ∣ M → 0 < k → ∃ j r θ, AnalyticParametrization (D := D) M (k * j) (r := r) θ
def idempotent_component_hom : Prop := ∀ D : IsHypersurfacePresentation, ∃ e, admissible_transform D e ∧ (∀ i j, IsAlgebraic ℚ (e i j)) ∧ (∀ g, analytic_on_complex_ball.differential_height_family_condition D g → g * e = e * g) ∧
  ∀ U, D.ultrafilter_bounded U D.y₀ → D.analytic_sequence_of_auxiliary_hypotheses U D.y₀ = D.X → (∀ x ∈ U, e *ᵥ cartier_operator_of_perfect_field x = 0 → x = 0) ∧
    ∀ a ∈ Algebra.adjoin ℝ (ad D.L ℝ '' D.X), (∀ b ∈ Algebra.adjoin ℝ (ad D.L ℝ '' D.X), (e * a * b).trace = 0) → e * a = 0
def analytic_polynomial_series_condition : Prop := ∀ (D : IsHypersurfacePresentation) y, D.complex_matrix_function_condition y → (∀ i, IsAlgebraic ℚ (y i)) ∧ ∃ T ≤ extend_with_witnesses D, (∀ g ∈ T, g⁻¹ ∈ T ∧ exists_positive_trace_ratio g *ᵥ y = y) ∧
  IsPreconnected (closure (exists_positive_trace_ratio '' (T : Set (transform_compatible D.n ℚ)))) ∧
  (∀ t : ℝ, NormedSpace.exp (ad D.L ℝ (t • y)) ∈ closure (exists_positive_trace_ratio '' (T : Set (transform_compatible D.n ℚ)))) ∧
  ∀ V < D.subobject_of_weighted_submodule y, ∀ O ∈ 𝓝 (1 : transform_compatible D.n ℝ), ∃ α ∈ T, ∃ x ∉ V, HasComplexityBound D α y x ∧ exists_positive_trace_ratio α ∈ O
def number_field_valuation_criterion : Prop := ∀ D : IsHypersurfacePresentation, ∃ H ≤ extend_with_witnesses D, (∀ g ∈ H, g⁻¹ ∈ H ∧ ∀ a, rational_transform_condition_1 D a → a * g * a⁻¹ ∈ H) ∧
  (∀ y ∈ D.X, ∀ t : ℝ, NormedSpace.exp (ad D.L ℝ (t • y)) ∈ closure (exists_positive_trace_ratio '' H)) ∧
  (∀ y, D.complex_matrix_function_condition y → ∀ V < D.subobject_of_weighted_submodule y, ∀ O ∈ 𝓝 (1 : transform_compatible D.n ℝ), ∃ α ∈ H, ∃ x ∉ V, HasComplexityBound D α y x ∧ exists_positive_trace_ratio α ∈ O) ∧
  ∀ (K A : Type) [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A] (f : H →* A), ∀ O ∈ 𝓝 (1 : transform_compatible D.n ℝ),
    Set.range f ⊆ Submodule.span K (f '' {g | exists_positive_trace_ratio g.1 ∈ O})
def valuation_extension_hypothesis_5 : Prop := ∀ (D : IsHypersurfacePresentation), ∀ c ∈ D.X, ∀ t : ℝ, exp (t * I) ≠ 1 → ∃ O ∈ 𝓝[D.X] c, ∀ O' ∈ 𝓝[D.X] c,
  ∀ᶠ g in 𝓝 (NormedSpace.exp (ad D.L ℝ (t • c))), N.ProductFieldAutomorphism D g → ∃ p ∈ O', g *ᵥ p = p ∧ ∀ q ∈ O, g *ᵥ q = q → q = p
def complex_intermediate_field_bound : Prop := ∀ (D : IsHypersurfacePresentation) M, 0 < M → (D.norm_kronecker_eq_mul M).FG
def differential_span_height_comparison : Prop := ∀ n (γ : matrix_transformation_group n) d, 0 < d → ConjugatePeriodLattice 3 γ.1 1 → inv_height_bound_iff_mul_mem γ ∈ Algebra.adjoin ℚ {inv_height_bound_iff_mul_mem γ ^ d}
def graded_fraction_analytic_extension_condition : Prop := ∀ (D : IsHypersurfacePresentation) e (c : RationalAndLocalMatrixData D) (Γ : Subgroup (matrix_transformation_group D.n)), admissible_transform D e → c.σ = .refl ℂ →
  c.h * e.map ofReal = e.map ofReal * c.h → Γ.relIndex (D.norm_kronecker_eq_mul 3) ≠ 0 →
  (∀ γ ∈ Γ ⊓ D.norm_kronecker_eq_mul 3, ∃ β ∈ D.norm_kronecker_eq_mul 3, e.map ofReal * analytic_on_complex_ball.local_parameter D γ * c.h = e.map ofReal * c.h * analytic_on_complex_ball.local_parameter D β) →
  ∃ a, rational_transform_condition_1 D a ∧ (e * exists_positive_trace_ratio a).map ofReal = e.map ofReal * c.h ∧ exists_positive_trace_ratio a *ᵥ c.y = c.y'
def weierstrass_rational_function_3 : Prop := power_series_evaluation_condition fun {D} k {r} θ => ∀ j f, (FinitelyGeneratedRelAlgClosedBase D (k * j) f → ∀ g, rational_transform_condition_1 D g → FinitelyGeneratedRelAlgClosedBase D (k * j) (height_estimate_of_quartic_duplication D (exists_positive_trace_ratio g) (k * j) f)) ∧
  (FinitelyGeneratedRelAlgClosedBase D (k * j) f ↔ (∀ y ∈ D.X, analytic_at_point D f y) ∧ ∃ (d : ℕ) (P : Fin d → MvPolynomial (Fin r) ℂ),
    (∀ i, (P i).IsHomogeneous (j * (d - i))) ∧ ∀ y ∈ D.X, f y ^ d + ∑ i, MvPolynomial.eval (θ y) (P i) * f y ^ (i : ℕ) = 0) ∧
  ∀ Γ ≤ D.norm_kronecker_eq_mul 3, Γ.relIndex (D.norm_kronecker_eq_mul 3) ≠ 0 → ∀ y ∈ D.X, ∃ j f, f ∈ D.affine_pullback_mem ∧ ∀ γ ∈ D.norm_kronecker_eq_mul 3,
    (γ ∈ Γ → ∀ x ∈ D.X, analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ (k * j) f x = f x) ∧ (analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ (k * j) f y = f y → γ ∈ Γ)
def signed_level_compact_cover_criterion : Prop := power_series_evaluation_condition fun {D} k {_} θ => ∀ c : RationalAndLocalMatrixData D, (∀ j f, FinitelyGeneratedRelAlgClosedBase D (k * j) f → ∃ f', c.J (k * j) f f') ∧
  ∀ θ', c.theta_pair_condition k θ θ' → ∀ᶠ x in 𝓝[D.X] c.y', ∃ d : RationalAndLocalMatrixData D, d.σ = c.σ ∧ d.y' = x ∧ (c.σ = .refl ℂ → d.h = c.h) ∧ d.theta_pair_condition k θ θ'
def parabolic_automorphism_condition_1 : Prop := power_series_evaluation_condition fun {D} k {_} θ => ∀ e (c d : RationalAndLocalMatrixData D) θ', admissible_transform D e → (∀ i j, c.σ (e i j) = e i j) → c.theta_pair_condition k θ θ' →
  c.h * e.map ofReal = e.map ofReal * c.h ∧ (d.σ = c.σ → d.y' = c.y' → d.theta_pair_condition k θ θ' → ∃ β ∈ D.norm_kronecker_eq_mul 3, d.y = arithmeticAction_1 β c.y ∧
    c.h * e.map ofReal = d.h * analytic_on_complex_ball.local_parameter D β * e.map ofReal ∧ ∀ j f f', d.J (k * j) f f' ↔ c.J (k * j) (analytic_on_complex_ball.height_estimate_of_quartic_duplication D β (k * j) f) f')
def normalized_weight_valuation_condition : Prop := power_series_evaluation_condition fun {D} k {_} θ => ∀ (c : RationalAndLocalMatrixData D) θ' (S : Set (complex_coordinate_condition D.n ℝ)) (ι : Type) [Fintype ι] j (f : complex_coordinate_condition D.n ℝ → ι → ℂ),
  (∀ x ∈ S, S ∈ 𝓝[D.X] x ∧ ∃ d : RationalAndLocalMatrixData D, d.σ = c.σ ∧ d.y' = x ∧ d.theta_pair_condition k θ θ') → ContractibleSpace S → c.y' ∈ S → c.theta_pair_condition k θ θ' →
  (∀ i, FinitelyGeneratedRelAlgClosedBase D (k * j) (f · i)) → ∃ f', c.theta_pair_condition (k * j) f f' ∧ ∀ x ∈ S, ∃ d : RationalAndLocalMatrixData D, d.σ = c.σ ∧ d.y' = x ∧ d.theta_pair_condition k θ θ' ∧ d.theta_pair_condition (k * j) f f'
def polynomial_descent_of_iterate : Prop := power_series_evaluation_condition fun {D} k {_} θ => ∀ p, D.complex_matrix_function_condition p → ∃ U ∈ 𝓝[D.X] p, ∀ (ι : Type) [Fintype ι] j (f : complex_coordinate_condition D.n ℝ → ι → ℂ)
  (𝒢 : Set (transform_compatible D.n ℚ)), (∀ i, FinitelyGeneratedRelAlgClosedBase D (k * j) (f · i)) → 𝒢.Finite → (∀ g ∈ 𝒢, rational_transform_condition_1 D g ∧ exists_positive_trace_ratio g *ᵥ p ∈ U) → ∀ Q ⊆ U, Q.Finite → (∀ q ∈ Q, D.complex_matrix_function_condition q) →
  ∀ᶠ σ in galois_valuation_estimate, ∃ (c : RationalAndLocalMatrixData D) (θ' : _) (f' : _), c.σ = σ ∧ c.y = p ∧ c.y' = p ∧ c.theta_pair_condition k θ θ' ∧ c.theta_pair_condition (k * j) f f' ∧
    (∀ x ∈ U, ∃ d : RationalAndLocalMatrixData D, d.σ = σ ∧ d.y' = x ∧ (x ∈ Q → d.y = x) ∧ d.theta_pair_condition k θ θ' ∧ d.theta_pair_condition (k * j) f f') ∧
    ∀ g ∈ 𝒢, ∀ i, c.J (k * j) (height_estimate_of_quartic_duplication D (exists_positive_trace_ratio g) (k * j) (f · i)) (height_estimate_of_quartic_duplication D (exists_positive_trace_ratio g) (k * j) (f' · i))
def block_diagonal_adjoint (D : IsHypersurfacePresentation) (c : complex_coordinate_condition D.n ℝ) (r : ℝ) : Set (complex_coordinate_condition D.n ℝ) := {y ∈ D.X | ((D.exists_exponential_summability c)⁻¹ * D.exists_exponential_summability y).trace < r}
def adjoint_dilate_cover : Prop := ∀ (D : IsHypersurfacePresentation), ∀ c ∈ D.X, (∀ r, D.n < r → ContractibleSpace (block_diagonal_adjoint D c r)) ∧ ContractibleSpace D.X ∧
  (∀ c' ∈ D.X, ∀ r, IsPreconnected (block_diagonal_adjoint D c r ∩ block_diagonal_adjoint D c' r)) ∧ ∀ U ∈ 𝓝[D.X] c, ∃ r₀ l : ℝ, D.n < r₀ ∧ 1 < l ∧ block_diagonal_adjoint D c r₀ ⊆ U ∧
    ∃ 𝒜 : Set (transform_compatible D.n ℚ), 𝒜.Finite ∧ 1 ∈ 𝒜 ∧ (∀ a ∈ 𝒜, rational_transform_condition_1 D a ∧ exists_positive_trace_ratio a *ᵥ c ∈ block_diagonal_adjoint D c r₀) ∧
      ∀ r ≥ r₀, block_diagonal_adjoint D c (l * r) ⊆ ⋃ a ∈ 𝒜, (exists_positive_trace_ratio a).mulVec '' block_diagonal_adjoint D c r
def intermediate_field_matrix_condition_4 : Prop := power_series_evaluation_condition fun {D} k {_} _ => ∀ M j r η, 0 < M → 3 ∣ M → AnalyticParametrization (D := D) M (k * j) (r := r) η →
  ∀ Q : Set (complex_coordinate_condition D.n ℝ), Q.Finite → (∀ q ∈ Q, D.complex_matrix_function_condition q) → ∀ᶠ σ in galois_valuation_estimate, ∃ A : Matrix (Fin r) (Fin r) ℂ,
    ∀ x ∈ D.X, ∃ c : RationalAndLocalMatrixData D, c.σ = σ ∧ c.y' = x ∧ (x ∈ Q → c.y = x) ∧ c.theta_pair_condition (k * j) η fun y => A *ᵥ η y
def local_fiber_equivalence_mod_three : Prop := ∀ z : ℂ, (∀ᶠ σ in galois_valuation_estimate, σ z = z) → IsAlgebraic ℚ z
def NaturalScalarFamilyCondition {D : IsHypersurfacePresentation} {r : ℕ} (θ : complex_coordinate_condition D.n ℝ → Fin r → ℂ) : Prop := ∀ y, D.complex_matrix_function_condition y → ∀ i j, IsAlgebraic ℚ (θ y i / θ y j)
def bounded_field_elements_2 : Prop := ∀ (D : IsHypersurfacePresentation) M k, 0 < M → 3 ∣ M → 0 < k → ∃ j r θ, AnalyticParametrization (D := D) M (k * j) (r := r) θ ∧ NaturalScalarFamilyCondition θ
def paired_representation_even_theta_condition : Prop := power_series_evaluation_condition fun {D} k {_} θ => NaturalScalarFamilyCondition θ → ∀ N j r' η, 0 < N → 3 ∣ N → AnalyticParametrization (D := D) N (k * j) (r := r') η → NaturalScalarFamilyCondition η →
  ∃ ζ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ y ∈ D.X, ∃ (c : RationalAndLocalMatrixData D) (t : ℂ), c.σ = σ ∧ c.y = y ∧ c.theta_pair_condition k θ θ ∧
    ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∀ i, c.J (k * j) (analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ (k * j) (η · i)) (t • analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ (k * j) (η · i))
structure CompatibleLevelOperators (D : IsHypersurfacePresentation) (e : transform_compatible D.n ℝ) (ν : ℕ → transform_compatible D.n ℚ → transform_compatible D.n ℚ) : Prop where
  mem : ∀ N g, rational_transform_condition_1 D g → rational_transform_condition_1 D (ν N g) ∧ ∀ N', 0 < N' → 3 ∣ N → N ∣ N' → ∃ β ∈ D.norm_kronecker_eq_mul N, ν N' g = inv_height_bound_iff_mul_mem β * ν N g
  mul : ∀ N g g', 0 < N → 3 ∣ N → rational_transform_condition_1 D g → rational_transform_condition_1 D g' → ∃ N', 0 < N' ∧ N ∣ N' ∧ ∀ N'', 0 < N'' → N' ∣ N'' →
    ∃ β ∈ D.norm_kronecker_eq_mul N, ν N (g * g') = inv_height_bound_iff_mul_mem β * ν N g * ν N'' g'
  int : ∀ N, 0 < N → 3 ∣ N → ∀ γ ∈ D.norm_kronecker_eq_mul 3, (∃ β ∈ D.norm_kronecker_eq_mul 3, ν N (inv_height_bound_iff_mul_mem γ) = inv_height_bound_iff_mul_mem β) ∧
    ∃ β ∈ D.norm_kronecker_eq_mul 3, ∃ β' ∈ D.norm_kronecker_eq_mul N, ν N (inv_height_bound_iff_mul_mem β) = inv_height_bound_iff_mul_mem (β' * γ)
  exists_monic_annihilator_of_commute : ∀ δ, ∀ p ∈ D.X, rational_transform_condition_1 D δ → exists_positive_trace_ratio δ *ᵥ p = p → ∃ δ' h, rational_transform_condition_1 D δ' ∧ N.ProductFieldAutomorphism D h ∧ h * e.map ofReal = e.map ofReal * h ∧
    (e * exists_positive_trace_ratio δ').map ofReal * h = h * (e * exists_positive_trace_ratio δ).map ofReal ∧ ∀ N, 0 < N → 3 ∣ N → ∃ κ ∈ D.norm_kronecker_eq_mul 3, ∃ β ∈ D.norm_kronecker_eq_mul N,
      ν N δ = inv_height_bound_iff_mul_mem (β * κ) * δ' * inv_height_bound_iff_mul_mem κ⁻¹
def siegel_uniformization_of_galois_compatibility : Prop := power_series_evaluation_condition fun {D} k {_} θ => ∀ e (c : RationalAndLocalMatrixData D), admissible_transform D e → (∀ i j, c.σ (e i j) = e i j) → c.theta_pair_condition k θ θ →
  (∀ y ∈ D.X, (∃ d : RationalAndLocalMatrixData D, d.σ = c.σ ∧ d.y = y ∧ d.theta_pair_condition k θ θ) ∧ ∃ d : RationalAndLocalMatrixData D, d.σ = c.σ ∧ d.y' = y ∧ d.theta_pair_condition k θ θ) →
  ∃ ν, CompatibleLevelOperators D e ν ∧ ∀ N j f f' g, 0 < N → 3 ∣ N → rational_transform_condition_1 D g → FinitelyGeneratedRelAlgClosedBase D (k * j) f → D.OrthogonalTripotentDecomposition N (k * j) f' → c.J (k * j) f f' →
    c.J (k * j) (height_estimate_of_quartic_duplication D (exists_positive_trace_ratio g) (k * j) f) (height_estimate_of_quartic_duplication D (exists_positive_trace_ratio (ν N g)) (k * j) f')
def extended_lie_algebra : Prop := ∀ (D : IsHypersurfacePresentation) e, admissible_transform D e → ∃ N₀, 0 < N₀ ∧ ∀ M ν, 0 < M → 3 ∣ M → CompatibleLevelOperators D e ν →
  (∀ γ ∈ D.norm_kronecker_eq_mul 3, ∃ β ∈ D.norm_kronecker_eq_mul (N₀ * M), ν (N₀ * M) (inv_height_bound_iff_mul_mem γ) = inv_height_bound_iff_mul_mem (β * γ)) → ∃ u : ℕ → transform_compatible D.n ℤ, ConjugatePeriodLattice M (u M) 1 ∧
    (∀ N N', 0 < N' → N ∣ N' → ConjugatePeriodLattice N (u N) (u N')) ∧ ∀ N : ℕ, 0 < N → (∀ a, ConjugatePeriodLattice N (u N * ad D.L ℤ a) (ad D.L ℤ (u N *ᵥ a) * u N) ∧
      ((∀ x ∈ D.X, ad D.L ℝ x *ᵥ cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) = 0) → ∀ i, (N : ℤ) ∣ (u N *ᵥ a - a) i)) ∧ (∃ v : transform_compatible D.n ℤ, ConjugatePeriodLattice N (v * u N) 1) ∧
      ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∀ β : matrix_transformation_group D.n, 3 ∣ N → ν N (inv_height_bound_iff_mul_mem γ) = inv_height_bound_iff_mul_mem β → ConjugatePeriodLattice N (u N * γ.1) (β.1 * u N)
def analytic_polynomial_condition_33 : Prop := F.CanonicalHeights_1 → F.card_common_zeros_le_of_not_dvd → local_approximation_bound → analytic_polynomial_condition_112 → idempotent_component_hom → weierstrass_rational_function_3 → parabolic_automorphism_condition_1 → normalized_weight_valuation_condition → adjoint_dilate_cover → bounded_field_elements_2 → paired_representation_even_theta_condition → siegel_uniformization_of_galois_compatibility → extended_lie_algebra →
  ∀ D : IsHypersurfacePresentation, Nonempty D.LevelIndexedCoordinateFamily

end finite_scale_index.analytic_matrix_data
