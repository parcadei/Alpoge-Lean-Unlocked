import P.ExistsMonicDivisionDegreeBound_M57049
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_matrix_data
open Matrix Complex Filter Topology
open SiegelGeometry (HomogeneousEliminationData)
open analytic_on_complex_ball (local_parameter)

def locally_uniform_convergence_of_uniform_on_nhd : Prop := ∀ (N : ℕ) (ι : Type) (𝓕 : Filter ι) (S : Set (Fin N → ℂ)) (F : ι → (Fin N → ℂ) → ℂ) f (C : ℝ), IsOpen S →
  IsPreconnected S → AnalyticOnNhd ℂ f S → (∀ᶠ i in 𝓕, AnalyticOnNhd ℂ (F i) S ∧ ∀ v ∈ S, ‖F i v‖ ≤ C) →
  ∀ p ∈ S, ∀ O ∈ 𝓝 p, TendstoUniformlyOn F f 𝓕 O → TendstoLocallyUniformlyOn F f 𝓕 S
def IterateGrowthBounds {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] (𝓕 : Filter ι) (O : Set E)
    (Φ' : ι → E → F) (Φ : E → F) : Prop := AnalyticOnNhd ℂ Φ O ∧ (∀ᶠ i in 𝓕, AnalyticOnNhd ℂ (Φ' i) O) ∧ TendstoUniformlyOn Φ' Φ 𝓕 O
def analytic_polynomial_extension_property_1 : Prop := ∀ (E ι : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] (n : ℕ) (𝓕 : Filter ι) (a : E),
  ∀ O ∈ 𝓝 a, ∀ (Φ : E → Fin n → ℂ) Φ', Module.finrank ℂ E = n → Function.Injective (fderiv ℂ Φ a) → IterateGrowthBounds 𝓕 O Φ' Φ →
  (∃ O' ∈ 𝓝 a, ∀ᶠ i in 𝓕, Set.InjOn (Φ' i) O') ∧ ∀ h_arg_899, IterateGrowthBounds 𝓕 O h_arg_899 Φ → ∃ x : ι → E, Tendsto x 𝓕 (𝓝 a) ∧
    (∀ᶠ i in 𝓕, Φ' i (x i) = h_arg_899 i a) ∧ ∀ (r : E → ℂ) r' r'' (P : MvPolynomial (Option (Fin n)) ℂ) (P' : ι → MvPolynomial (Option (Fin n)) ℂ),
      IterateGrowthBounds 𝓕 O r' r → IterateGrowthBounds 𝓕 O r'' r → (∀ i, (P' i).support ⊆ P.support) → (∀ m, Tendsto (fun i => (P' i).coeff m) 𝓕 (𝓝 (P.coeff m))) →
      (∀ᶠ i in 𝓕, ∀ p ∈ O, MvPolynomial.eval (fun b => b.elim (r' i p) (Φ' i p)) (P' i) = 0 ∧
        MvPolynomial.eval (fun b => b.elim (r'' i p) (h_arg_899 i p)) (P' i) = 0) →
      (∃ᶠ p in 𝓝 a, MvPolynomial.eval (fun b => b.elim (r p) (Φ p)) (MvPolynomial.pderiv none P) ≠ 0) → ∀ᶠ i in 𝓕, r' i (x i) = r'' i a
def analytic_polynomial_property_10 : Prop := ∀ f : Polynomial ℚ, f ≠ 0 → ∃ (d : ℕ) (P : ℕ → Polynomial ℚ), 0 < d ∧ ∀ a ∈ f.rootSet ℂ,
  Tendsto (fun n : ℕ => (n : ℂ) * (Polynomial.aeval a (P n) - 1)) atTop (𝓝 (d * a)) ∧ ∀ᶠ n in atTop, ∀ b ∈ f.rootSet ℂ,
    a + b ∈ f.rootSet ℂ → Polynomial.aeval (a + b) (P n) = Polynomial.aeval a (P n) * Polynomial.aeval b (P n)
def orthogonal_splitting_polynomial_estimate : Prop := ∀ D : IsHypersurfacePresentation, (∀ y, D.complex_matrix_function_condition y → (∀ i, IsAlgebraic ℚ (y i)) ∧ (∀ x ∈ D.subobject_of_weighted_submodule y, ∀ O ∈ 𝓝 (1 : transform_compatible D.n ℝ), ∃ α, HasComplexityBound D α y x ∧ exists_positive_trace_ratio α ∈ O) ∧
    ∀ t : ℝ, NormedSpace.exp (ad D.L ℝ (t • y)) ∈ closure (exists_positive_trace_ratio '' {α | ∃ x ∈ D.subobject_of_weighted_submodule y, double_block_equiv D α y x})) ∧
  (∀ g, rational_transform_condition_1 D g → rational_transform_condition_1 D g⁻¹ ∧ analytic_on_complex_ball.differential_height_family_condition D (exists_positive_trace_ratio g) ∧ (∀ g', rational_transform_condition_1 D g' → rational_transform_condition_1 D (g * g')) ∧
    ∀ α y x, HasComplexityBound D α y x → HasComplexityBound D (g * α * g⁻¹) (exists_positive_trace_ratio g *ᵥ y) (g *ᵥ x)) ∧ (∀ γ ∈ D.norm_kronecker_eq_mul 3, rational_transform_condition_1 D (inv_height_bound_iff_mul_mem γ)) ∧
  (∀ c ∈ D.X, ∀ Z ∈ D.pp c, NormedSpace.exp (ad D.L ℝ Z) ∈ closure (exists_positive_trace_ratio '' {g | rational_transform_condition_1 D g})) ∧ ∀ U, D.ultrafilter_bounded U D.y₀ → D.analytic_sequence_of_auxiliary_hypotheses U D.y₀ = D.X →
    ∀ c ∈ D.X, D.subobject_of_weighted_submodule c ≤ U ∧ ∀ S ∈ 𝓝[D.X] c, ∀ V, D.Sub V → (∀ y ∈ S, D.complex_matrix_function_condition y → D.subobject_of_weighted_submodule y ≤ V) → U ≤ V
def arithmetic_polynomial_condition_91 : Prop := ∀ (F K ι Λ : Type) [Field F] [CommRing K] [Algebra F K] (n : ℕ) (a : ι → transform_compatible n F) (a' : ι → transform_compatible n K)
  (l : Λ → transform_compatible n F) (l' : Λ → transform_compatible n K), let B := Submodule.span F (Set.range a)
  let parameter_matrix_3 := Submodule.span K (Set.range fun i => (a i).map (algebraMap F K))
  (∀ i j, a i * a j ∈ B) → (∀ b ∈ B, (∀ m, (l m * b).trace = 0) → b = 0) → (∀ i, a' i ∈ parameter_matrix_3) →
  (∀ m i j, (l' m * a' i).trace = algebraMap F K (l m * a i).trace ∧
    (l' m * (a' i * a' j)).trace = algebraMap F K (l m * (a i * a j)).trace) → ∃ ψ : transform_compatible n K ≃ₗ[K] transform_compatible n K,
    (∀ i, ψ ((a i).map (algebraMap F K)) = a' i) ∧ ∀ b ∈ parameter_matrix_3, ∀ b' ∈ parameter_matrix_3, ψ (b * b') = ψ b * ψ b'
def fixed_point_of_field_action_compatibility : Prop := ∀ (D : IsHypersurfacePresentation) U (F K : Type) [Field F] [CommRing K] [Algebra ℚ F] [Algebra F K] [Algebra ℚ K] (π : transform_compatible D.n F),
  D.ultrafilter_bounded U D.y₀ → D.analytic_sequence_of_auxiliary_hypotheses U D.y₀ = D.X → π * π = π → (∀ x, π * ad D.L F x = ad D.L F (π *ᵥ x) ∧ ad D.L F x * π = ad D.L F (π *ᵥ x) ∧
    π *ᵥ x ∈ Submodule.span F ((algebraMap ℚ F ∘ ·) '' (U : Set (complex_coordinate_condition D.n ℚ)))) →
  ∀ c ∈ D.X, ∀ S ∈ 𝓝[D.X] c, ∀ O ∈ 𝓝 (1 : transform_compatible D.n ℝ), let p := π.map (algebraMap F K)
  let 𝒜 := {α | (∃ y ∈ S, ∃ x, HasComplexityBound D α y x) ∧ exists_positive_trace_ratio α ∈ O}
  let B := Algebra.adjoin F (Set.range fun x => ad D.L F (π *ᵥ x))
  (∀ z, N.ProductFieldAutomorphism D z → (∀ α ∈ 𝒜, z * (p * α.map (algebraMap ℚ K)) = p * α.map (algebraMap ℚ K) * z) → z * p = p * z → z * p = p) ∧
  ∀ (ℰ : Set (transform_compatible D.n F)) (δ : transform_compatible D.n ℚ) (δ' : transform_compatible D.n K) (ρ : transform_compatible D.n ℚ → transform_compatible D.n K), IsUnit δ →
    δ ∈ Algebra.adjoin ℚ (ad D.L ℚ '' U) → (∀ b ∈ B, (∀ ε ∈ ℰ, ∀ b' ∈ B, (ε * π * b' * b).trace = 0) → π * b = 0) →
    (∀ α ∈ 𝒜, ∀ y ∈ S, ∀ x, HasComplexityBound D α y x → ∃ x', ∀ P : Polynomial ℚ, (α = Polynomial.aeval (ad D.L ℚ x) P →
      ρ α = p * Polynomial.aeval (ad D.L K x') P) ∧ (ad D.L ℚ x = Polynomial.aeval α P → p * ad D.L K x' = p * Polynomial.aeval (ρ α) P)) →
    (∀ ε ∈ ℰ, ∀ w : List (transform_compatible D.n ℚ), (∀ α ∈ w, α ∈ 𝒜) → w.length ≤ 3 * D.n ^ 2 → (ε.map (algebraMap F K) * δ' * p * (w.map ρ).prod).trace =
      algebraMap F K (ε * π * (δ * w.prod).map (algebraMap ℚ F)).trace) →
    ∃ u, N.ProductFieldAutomorphism D u ∧ u * p = p * u ∧ u * (1 - p) = 1 - p ∧ ∀ α ∈ 𝒜, ρ α * u = u * p * α.map (algebraMap ℚ K)
def eventual_transformed_matrix_identity : Prop := ∀ (D : IsHypersurfacePresentation) e (ι : Type) (𝓕 : Filter ι) (h : complex_coordinate_condition D.n ℝ → ι → transform_compatible D.n ℂ) c, admissible_transform D e → D.complex_matrix_function_condition c → ∀ U ∈ 𝓝[D.X] c, U ⊆ D.X →
  (∀ q ∈ U, Tendsto (h q) 𝓕 (𝓝 1) ∧ ∀ᶠ i in 𝓕, N.ProductFieldAutomorphism D (h q i) ∧ h q i * e.map ofReal = e.map ofReal * h q i) →
  (∀ g, rational_transform_condition_1 D g → ∀ q ∈ U, exists_positive_trace_ratio g *ᵥ q ∈ U → exists_positive_trace_ratio g *ᵥ c ∈ U → ∀ᶠ i in 𝓕,
    h (exists_positive_trace_ratio g *ᵥ q) i * intermediate_field_of_polynomial_hypotheses D g * (h q i)⁻¹ * e.map ofReal = h (exists_positive_trace_ratio g *ᵥ c) i * intermediate_field_of_polynomial_hypotheses D g * (h c i)⁻¹ * e.map ofReal) →
  ∃ u : ι → transform_compatible D.n ℂ, Tendsto u 𝓕 (𝓝 1) ∧ (∀ᶠ i in 𝓕, N.ProductFieldAutomorphism D (u i) ∧ u i * e.map ofReal = e.map ofReal * u i) ∧ ∀ g, rational_transform_condition_1 D g →
    U ∈ 𝓝[D.X] (exists_positive_trace_ratio g *ᵥ c) → ∀ᶠ i in 𝓕, h (exists_positive_trace_ratio g *ᵥ c) i * intermediate_field_of_polynomial_hypotheses D g * (h c i)⁻¹ * u i * e.map ofReal = u i * intermediate_field_of_polynomial_hypotheses D g * e.map ofReal
section
variable {D : IsHypersurfacePresentation} (K : ScaledLaurentMonomialData D) (k : ℕ) {r : ℕ} (θ : complex_coordinate_condition D.n ℝ → Fin r → ℂ)
structure LocalConjugateCompatibility (p : complex_coordinate_condition D.n ℝ) (U : Set (complex_coordinate_condition D.n ℝ)) (S : (ℂ ≃+* ℂ) → ℕ → differential_generation_condition D → differential_generation_condition D) (d : complex_coordinate_condition D.n ℝ → (ℂ ≃+* ℂ) → RationalAndLocalMatrixData D) : Prop where
  exists_extension_matrix_data : ∀ q ∈ U, (∀ᶠ σ in galois_valuation_estimate, (d q σ).σ = σ ∧ (d q σ).y = q ∧ K.lam (d q σ) ^ k = K.lam (d p σ) ^ k) ∧
    Tendsto (fun σ => (d q σ).y') galois_valuation_estimate (𝓝 q) ∧ Tendsto (fun σ => (d q σ).h) galois_valuation_estimate (𝓝 1) ∧
    (∀ w f, k ∣ w → FinitelyGeneratedRelAlgClosedBase D w f → ∀ᶠ σ in galois_valuation_estimate, K.J (d q σ) w f (S σ w f)) ∧
    ∃ O ∈ 𝓝[D.X] q, ∀ᶠ σ in galois_valuation_estimate, ∀ x ∈ O, ∀ x' ∈ O, HomogeneousEliminationData (fun i => S σ k (θ · i) x) (fun i => S σ k (θ · i) x') → x = x'
  all : ∀ (ι : Type) [Fintype ι] (j : ι → ℕ) (f : ι → differential_generation_condition D), (∀ i, FinitelyGeneratedRelAlgClosedBase D (k * j i) (f i)) → ∀ᶠ σ in galois_valuation_estimate, ∀ x ∈ U,
    ∃ c, EtaleSolution K k θ (fun y i => S σ k (θ · i) y) σ x c ∧ ∀ i, K.J c (k * j i) (f i) (S σ (k * j i) (f i))
def Eqv (d : RationalAndLocalMatrixData D) (θ' : complex_coordinate_condition D.n ℝ → Fin r → ℂ) {ι : Type} (j : ι → ℕ) (f f' : ι → differential_generation_condition D) (g : transform_compatible D.n ℚ) : Prop :=
  K.theta_pair_condition d k (analytic_coordinate_value D g k θ) (analytic_coordinate_value D g k θ') ∧ ∀ i, K.J d (k * j i) (height_estimate_of_quartic_duplication D (exists_positive_trace_ratio g) (k * j i) (f i)) (height_estimate_of_quartic_duplication D (exists_positive_trace_ratio g) (k * j i) (f' i))
end
def hypersurface_action_compatibility : Prop := holds_in_bounded_towers fun {D} K k {_} θ => ∀ p, D.complex_matrix_function_condition p → ∃ ρ S d, (D.n : ℝ) < ρ ∧ LocalConjugateCompatibility K k θ p (block_diagonal_adjoint D p ρ) S d
def analytic_polynomial_hypothesis_8 : Prop := ∀ D : IsHypersurfacePresentation, ∀ c ∈ D.X, ∀ ρ, NumberFieldGenerationBounds D (block_diagonal_adjoint D c ρ) ∧ ((D.n : ℝ) < ρ → c ∈ block_diagonal_adjoint D c ρ ∧ ContractibleSpace (block_diagonal_adjoint D c ρ)) ∧ (∀ g, analytic_on_complex_ball.differential_height_family_condition D g → g.mulVec '' block_diagonal_adjoint D c ρ = block_diagonal_adjoint D (g *ᵥ c) ρ) ∧
  (∀ ρ' > ρ, ∃ T, IsCompact T ∧ block_diagonal_adjoint D c ρ ⊆ T ∧ T ⊆ block_diagonal_adjoint D c ρ') ∧ (∀ y ∈ D.X, y ∈ block_diagonal_adjoint D c ρ ↔ c ∈ block_diagonal_adjoint D y ρ) ∧
  ∃ C : ℝ, ∀ y ∈ D.X, y ∈ block_diagonal_adjoint D c (C * (1 + ‖y‖) ^ 2) ∧ ∀ t, y ∈ block_diagonal_adjoint D c t → ‖y‖ ≤ C * t
def analytic_substitution_condition_2 : Prop := holds_in_bounded_towers fun {D} K k {_} θ => ∀ p, D.complex_matrix_function_condition p → ∃ U ∈ 𝓝[D.X] p, ∀ (ι : Type) [Fintype ι] (j : ι → ℕ) (f : ι → differential_generation_condition D)
  (𝒢 : Set (transform_compatible D.n ℚ)), (∀ i, FinitelyGeneratedRelAlgClosedBase D (k * j i) (f i)) → 𝒢.Finite → (∀ g ∈ 𝒢, rational_transform_condition_1 D g ∧ exists_positive_trace_ratio g *ᵥ p ∈ U) → ∀ Q ⊆ U, Q.Finite →
  (∀ q ∈ Q, D.complex_matrix_function_condition q) → ∀ᶠ σ in galois_valuation_estimate, ∃ θ' f', ∀ x ∈ U, ∃ d, EtaleSolution K k θ θ' σ x d ∧ (x ∈ Q → d.y = x) ∧
    (∀ i, K.J d (k * j i) (f i) (f' i)) ∧ (x = p → ∀ g ∈ 𝒢, Eqv K k θ d θ' j f f' g)
def global_etale_solution_extension : Prop := holds_in_bounded_towers fun {D} K k {_} θ => ∀ (c : RationalAndLocalMatrixData D) θ' (r₀ l : ℝ) (𝒜 : Set (transform_compatible D.n ℚ)), D.n < r₀ → 1 < l → 𝒜.Finite → 1 ∈ 𝒜 →
  K.theta_pair_condition c k θ θ' → (∀ a ∈ 𝒜, rational_transform_condition_1 D a ∧ exists_positive_trace_ratio a *ᵥ c.y' ∈ block_diagonal_adjoint D c.y' r₀ ∧ K.theta_pair_condition c k (analytic_coordinate_value D a k θ) (analytic_coordinate_value D a k θ')) →
  (∀ r ≥ r₀, block_diagonal_adjoint D c.y' (l * r) ⊆ ⋃ a ∈ 𝒜, (exists_positive_trace_ratio a).mulVec '' block_diagonal_adjoint D c.y' r) → (∀ x ∈ block_diagonal_adjoint D c.y' r₀, ∃ d, EtaleSolution K k θ θ' c.σ x d) →
  ∃ h_arg_7408, Set.EqOn h_arg_7408 θ' (block_diagonal_adjoint D c.y' r₀) ∧ (∀ i, (h_arg_7408 · i) ∈ D.affine_pullback_mem) ∧ ∀ x ∈ D.X, ∃ d, EtaleSolution K k θ h_arg_7408 c.σ x d
def analytic_polynomial_growth_condition_1 : Prop := holds_in_bounded_towers fun {D} K k {_} θ => ∀ (ι : Type) [Fintype ι] (j : ι → ℕ) (f : ι → differential_generation_condition D) (𝒢 : Set (transform_compatible D.n ℚ))
  (Q : Set (complex_coordinate_condition D.n ℝ)), (∀ i, FinitelyGeneratedRelAlgClosedBase D (k * j i) (f i)) → 𝒢.Finite → (∀ g ∈ 𝒢, rational_transform_condition_1 D g) → Q.Finite → (∀ q ∈ Q, D.complex_matrix_function_condition q) →
  ∀ᶠ σ in galois_valuation_estimate, ∃ θ' f', (∀ i, (θ' · i) ∈ D.affine_pullback_mem) ∧ (∀ i, f' i ∈ D.affine_pullback_mem) ∧ ∀ x ∈ D.X, (∃ d, EtaleSolution K k θ θ' σ x d ∧ (x ∈ Q → d.y = x) ∧
    ∀ i, K.J d (k * j i) (f i) (f' i)) ∧ ∃ d, EtaleSolution K k θ θ' σ x d ∧ (∀ i, K.J d (k * j i) (f i) (f' i)) ∧ ∀ g ∈ 𝒢, Eqv K k θ d θ' j f f' g

def analytic_coordinate_family_1 {D : IsHypersurfacePresentation} {r : ℕ} (η : complex_coordinate_condition D.n ℝ → Fin r → ℂ) : Prop := ∃ Q : Set (complex_coordinate_condition D.n ℝ), Q.Finite ∧ (∀ q ∈ Q, D.complex_matrix_function_condition q) ∧
  ∀ (σ : ℂ ≃+* ℂ) (A : Matrix (Fin r) (Fin r) ℂ), (∀ x ∈ D.X, ∃ y ∈ D.X, HomogeneousEliminationData (A *ᵥ η x) (σ ∘ η y) ∧ (x ∈ Q → y = x)) →
    (∀ j (P : MvPolynomial (Fin r) ℂ), P.IsHomogeneous j → ((∀ x ∈ D.X, MvPolynomial.eval (η x) P = 0) ↔
      ∀ x ∈ D.X, MvPolynomial.eval (A *ᵥ η x) (P.map (σ : ℂ →+* ℂ)) = 0)) → ∃ t : ℂ, t ≠ 0 ∧ A = t • 1
structure OrthogonalMatrixSplitting (D : IsHypersurfacePresentation) where
  w : ℕ → ℕ
  r : ℕ → ℕ
  η : ∀ M, complex_coordinate_condition D.n ℝ → Fin (r M) → ℂ
  bs : ∀ M, 0 < M → 3 ∣ M → w 3 ∣ w M ∧ AnalyticParametrization M (w M) (η M) ∧ analytic_coordinate_family_1 (η M)
def matrix_descent_1 : Prop := ∀ D : IsHypersurfacePresentation, Nonempty (OrthogonalMatrixSplitting D)
def PairedRepresentationBounds {D : IsHypersurfacePresentation} (K : ScaledLaurentMonomialData D) (Y : OrthogonalMatrixSplitting D) (N : ℕ) (c : RationalAndLocalMatrixData D) : Prop := K.theta_pair_condition c (Y.w 3) (Y.η 3) (Y.η 3) ∧ ∀ M, 3 ∣ M → M ∣ N → ∃ t : ℂ, t ≠ 0 ∧
  ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∀ i, K.J c (Y.w M) (analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ (Y.w M) (Y.η M · i)) (t • analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ (Y.w M) (Y.η M · i))
def eventually_exists_paired_representation_at_point : Prop := ∀ (D : IsHypersurfacePresentation) (K : ScaledLaurentMonomialData D) Y N, 0 < N → ∀ᶠ σ in galois_valuation_estimate, ∀ x ∈ D.X, ∃ c : RationalAndLocalMatrixData D, c.σ = σ ∧ c.y' = x ∧ PairedRepresentationBounds K Y N c
def even_theta_relations_condition_5 : Prop := ∀ (H : Subgroup (RingAut ℂ)) (b : Finset ℂ), (∀ σ : ℂ ≃+* ℂ, (∀ z ∈ b, σ z = z) → σ ∈ H) → (∀ᶠ σ in galois_valuation_estimate, σ ∈ H) →
  ∃ ζ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → σ ∈ H
def conjugate_point_condition {D : IsHypersurfacePresentation} (σ : ℂ ≃+* ℂ) (P : RationalAndLocalMatrixData D → Prop) : Prop :=
  ∀ y ∈ D.X, (∃ c : RationalAndLocalMatrixData D, c.σ = σ ∧ c.y = y ∧ P c) ∧ ∃ c : RationalAndLocalMatrixData D, c.σ = σ ∧ c.y' = y ∧ P c
def analytic_polynomial_extension_condition_3 : Prop := ∀ (D : IsHypersurfacePresentation) (K : ScaledLaurentMonomialData D) Y N, 0 < N → ∃ ζ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → conjugate_point_condition σ (PairedRepresentationBounds K Y N)

def local_valuation_hypothesis_2 : Prop := holds_in_bounded_towers fun {D} K k {_} θ => ∀ e (c : RationalAndLocalMatrixData D), admissible_transform D e → (∀ i j, c.σ (e i j) = e i j) → K.theta_pair_condition c k θ θ →
  conjugate_point_condition c.σ (K.theta_pair_condition · k θ θ) → (∀ j f, FinitelyGeneratedRelAlgClosedBase D (k * j) f → (∃ f', FinitelyGeneratedRelAlgClosedBase D (k * j) f' ∧ K.J c (k * j) f f') ∧ ∃ f', FinitelyGeneratedRelAlgClosedBase D (k * j) f' ∧ K.J c (k * j) f' f) ∧
  ∀ g (d : RationalAndLocalMatrixData D), rational_transform_condition_1 D g → d.σ = c.σ → d.y = exists_positive_trace_ratio g *ᵥ c.y → K.theta_pair_condition d k θ θ → ∃ a, rational_transform_condition_1 D a ∧ exists_positive_trace_ratio a *ᵥ c.y' = d.y' ∧
    intermediate_field_of_polynomial_hypotheses D a * c.h * e.map ofReal = d.h * intermediate_field_of_polynomial_hypotheses D g * e.map ofReal ∧
    ∀ j f f', K.J d (k * j) f f' → K.J c (k * j) (height_estimate_of_quartic_duplication D (exists_positive_trace_ratio g) (k * j) f) (height_estimate_of_quartic_duplication D (exists_positive_trace_ratio a) (k * j) f')
def valuation_condition_1 : Prop := holds_in_bounded_towers fun {D} K k {_} θ => ∀ e (c : RationalAndLocalMatrixData D), admissible_transform D e → (∀ i j, c.σ (e i j) = e i j) → K.theta_pair_condition c k θ θ →
  conjugate_point_condition c.σ (K.theta_pair_condition · k θ θ) → ∃ ν, CompatibleLevelOperators D e ν ∧ ∀ N j f f' g, 0 < N → 3 ∣ N → rational_transform_condition_1 D g → FinitelyGeneratedRelAlgClosedBase D (k * j) f → D.OrthogonalTripotentDecomposition N (k * j) f' →
    K.J c (k * j) f f' → K.J c (k * j) (height_estimate_of_quartic_duplication D (exists_positive_trace_ratio g) (k * j) f) (height_estimate_of_quartic_duplication D (exists_positive_trace_ratio (ν N g)) (k * j) f')
def splitting_analytic_polynomial_bound : Prop := ∀ D : IsHypersurfacePresentation, Nonempty D.LevelIndexedCoordinateFamily

end finite_scale_index.analytic_matrix_data
