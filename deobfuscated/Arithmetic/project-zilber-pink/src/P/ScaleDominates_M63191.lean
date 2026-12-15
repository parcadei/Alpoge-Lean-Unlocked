import P.InvariantSiegelFamily_M82902

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.IntegralValuations
open Matrix finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators
open integral_matrix_polynomial_bound (WeightedPullbackData Eqv Gal_100 root_coroot_compatibility ContainsSpecialLinear_1 pairing_condition_of_abs_det_le intermediate_field_of_polynomial_hypotheses trdeg_of_independent_coordinate_polynomials)

def ScaleDominates {G : Type} [Group G] (Γ : Subgroup G) (𝓗 : Set G) (p : ℕ) : Prop := (∀ β ∈ 𝓗, β⁻¹ ∈ 𝓗 ∧ (∀ γ ∈ Γ, γ * β ∈ 𝓗) ∧
  ∃ γ ∈ Γ, β⁻¹ * γ * β ∉ Γ) ∧ ∃ S : Finset G, S.card ≤ p + 1 ∧ ∀ β ∈ 𝓗, ∃ t ∈ S, t⁻¹ * β ∈ Γ
def analytic_derivative_condition_23 : Prop := holds_in_bounded_towers fun T m _ V p _ _ _ _ r _ => T.measure_compatibility → m.theta_family_condition V → ∀ 𝓗, ScaleDominates m.Γ 𝓗 p → ∀ δ ∈ 𝓗, ∀ (s : ℂˣ) x, s.1 ∈ Alg_100 →
  V.valuation (s.1 * p ^ T.k) = 1 → EvenHeightInequalities m m V s δ x → (∃ Φ φ, InseparableResidueComparison p s δ Φ r r φ) ∧ ∀ N ≤ m.Γ, (N.subgroupOf m.Γ).Normal →
    ¬ p ∣ N.relIndex m.Γ → ∀ β ∈ 𝓗, ∀ β' ∈ 𝓗, ∃ γ ∈ N, β⁻¹ * γ * β' ∈ m.Γ
def conjugate_period_lattice_of_rank_one_tests : Prop := ∀ (n p : ℕ) (κ B B' : transform_compatible n ℤ) (x : complex_coordinate_condition n (ZMod p)), p.Prime → p ≠ 2 → κᵀ = κ →
  (∀ A ∈ ({B, B'} : Set (transform_compatible n ℤ)), ConjugatePeriodLattice (p ^ 2) (Aᵀ * κ * A) 0 ∧ ∃ u, u ≠ 0 ∧ A.map Int.cast = vecMulVec x u) → ConjugatePeriodLattice (p ^ 2) (Bᵀ * κ * B') 0
def intermediate_field_lifting_condition_1 : Prop := ∀ (n p : ℕ) [Fact p.Prime] (κ : transform_compatible n (ZMod p)) (W : Submodule (ZMod p) (complex_coordinate_condition n (ZMod p))), p ≠ 2 → κᵀ = κ →
  Module.finrank (ZMod p) W ≤ 3 → (∀ x ∈ W, (∀ y ∈ W, x ⬝ᵥ κ *ᵥ y = 0) → x = 0) → (∀ x ∈ W, ∀ y ∈ W, x ≠ 0 → x ⬝ᵥ κ *ᵥ x = 0 →
    x ⬝ᵥ κ *ᵥ y = 0 → y ⬝ᵥ κ *ᵥ y = 0 → ∃ c : ZMod p, y = c • x) ∧ ∃ S : Finset (complex_coordinate_condition n (ZMod p)), S.card ≤ p + 1 ∧
      ∀ y ∈ W, y ⬝ᵥ κ *ᵥ y = 0 → y ≠ 0 → ∃ x ∈ S, ∃ c : ZMod p, y = c • x
structure ArithmeticProjectorData (D : IsHypersurfacePresentation) (𝔱 : RootCorootAxioms D.n) where
  r : ℕ
  e : Module.Basis (Fin r × Fin 3) ℂ (complex_coordinate_condition D.n ℂ)
  alg : ∀ i j, IsAlgebraic ℚ (e i j)
  tor : ∀ σ, e (σ, 1) ∈ exists_uniform_bound_of_small_sq_integral 𝔱
  wt : ∀ σ i, ad D.L ℂ (e (σ, 1)) *ᵥ e i = (if σ = i.1 then 1 - (i.2.1 : ℂ) else 0) • e i
  ω : transform_compatible D.n ℤ
  a : Fin r → ℂ
  exists_common_valuation_denominator : Function.Injective a ∧ (∀ x, ω * ad D.L ℤ x = ad D.L ℤ x * ω) ∧ ∀ i, ω.map Int.cast *ᵥ e i = a i.1 • e i
  J : Fin (mollify_support_and_fderiv D.L D.y₀) ↪ Fin r
  finite_criterion_of_specialization : Complex.I • block_mem_lie_algebra_iff D.y₀ = ∑ j, e (J j, 1)
def One (D : IsHypersurfacePresentation) (𝔱 : RootCorootAxioms D.n) : Prop := ContainsSpecialLinear_1 D D.y₀ 𝔱 ∧ root_coroot_compatibility D.y₀ 𝔱 ⊤
def analytic_regularity_1 : Prop := ∀ D 𝔱, One D 𝔱 → Nonempty (ArithmeticProjectorData D 𝔱)
def scale_valuation_extension_condition : Prop := ∀ (D : IsHypersurfacePresentation) M, 0 < M → 3 ∣ M → D.ultrafilter_bounded ⊤ D.y₀ → ∀ x, ad D.L ℚ x ∈ Submodule.span ℚ (inv_height_bound_iff_mul_mem '' (D.norm_kronecker_eq_mul M : Set (matrix_transformation_group D.n)))
def ArithmeticProjectorData.H {D : IsHypersurfacePresentation} {𝔱 : RootCorootAxioms D.n} (ρ : ArithmeticProjectorData D 𝔱) (V : ValuationSubring ℂ) (p M : ℕ) (σ : Fin ρ.r) : Set (transform_compatible D.n ℚ) :=
  {β | WeightedPullbackData D D p β ∧ Eqv p M β 1 ∧ Commute β (pairing_condition_of_abs_det_le ρ.ω) ∧ (∀ i j, ((ρ.ω.map Int.cast - ρ.a σ • 1) * intermediate_field_of_polynomial_hypotheses β : transform_compatible D.n ℂ) i j ∈ V) ∧ ∃ i j, intermediate_field_of_polynomial_hypotheses β i j ∉ V}
def mul_pair_matrix_eq_mul_single : Prop := ∀ D 𝔱 (ρ : ArithmeticProjectorData D 𝔱) M, 0 < M → 3 ∣ M → D.ultrafilter_bounded ⊤ D.y₀ → eventual_valuation_property fun p V => ∀ σ, (∀ (G : Type) [Group G]
    (μ : G →* transform_compatible D.n ℚ) (Γ : Subgroup G), (∀ g, g ∈ Γ ↔ ∃ γ ∈ D.norm_kronecker_eq_mul M, μ g = pairing_condition_of_abs_det_le γ.1) → (∀ γ ∈ D.norm_kronecker_eq_mul M, pairing_condition_of_abs_det_le γ.1 ∈ Set.range μ) →
      ScaleDominates Γ (μ ⁻¹' ρ.H V p M σ) p) ∧ ∀ (h : V.valuation p < 1) (d : ℕ) η η' δ, d.Coprime p → WeightedPullbackData D D d η → η * η' = 1 → Commute η (pairing_condition_of_abs_det_le ρ.ω) →
    Gal_100 ⟨V, h⟩ 𝔱 (M * d ^ 2) (ρ.e (σ, 1)) δ → η * δ * η' ∈ ρ.H V p M σ
def valuation_derivation_principle (P : ∀ (D : IsHypersurfacePresentation) (𝔱 : RootCorootAxioms D.n) (_ : ArithmeticProjectorData D 𝔱) (_ : ℕ) (T : CompatibleLevelOperators), ProjectiveRealization T D → T.PadicComplexRealization → Prop) : Prop :=
  ∀ D 𝔱 ρ (C : D.LevelIndexedCoordinateFamily) M T o m, One D 𝔱 → 0 < M → 3 ∣ M → Is o 1 C M m → P D 𝔱 ρ M T o m
def ultrafilter_weight_splitting_principle : Prop := valuation_derivation_principle fun _ _ _ _ _ _ m => eventual_valuation_property fun _ V => m.theta_family_condition V
def scale_intermediate_field_valuation_condition : Prop := valuation_derivation_principle fun D _ ρ _ T o m => ∃ x, o.pr x = D.y₀ ∧ m.cartier_image_condition Alg_100 x ∧ ∀ d f, T.ideal_tuple_condition d f →
  (∀ g, Commute (o.mat g) (pairing_condition_of_abs_det_le ρ.ω) → T.ev (g • x) f = 0) → f = 0
def number_field_absolute_value_condition_6 : Prop := valuation_derivation_principle fun D 𝔱 ρ _ T o m => ∀ x, o.pr x = D.y₀ → ∃ v, FiniteComparisonData m x v ∧ ∀ δ, (∀ a ∈ 𝔱, o.mat δ *ᵥ a = a) →
  ∃ (s : ℂˣ) (l : Fin ρ.r → ℂ), (∀ σ, intermediate_field_of_polynomial_hypotheses (o.mat δ) *ᵥ ρ.e (σ, 0) = l σ • ρ.e (σ, 0)) ∧ s.1 * (∏ j, l (ρ.J j)) ^ T.k = 1 ∧
    s • δ • x = x ∧ (∀ Φ, Int_100 s δ Φ → ∀ i f, v i (Φ f) = l (ρ.J (i.cast o.can.2)) * v i f) ∧
      ∀ δ', (∀ a ∈ 𝔱, o.mat δ' *ᵥ a = a) → Commute δ δ'
def exists_small_kernel_vector_3 : Prop := valuation_derivation_principle fun D 𝔱 ρ M T o m => ∃ (K : IntermediateField ℚ ℂ) (d : ℕ) (x : T.X), FiniteDimensional ℚ K ∧ 0 < d ∧
  o.pr x = D.y₀ ∧ m.cartier_image_condition K x ∧ eventual_valuation_property fun p V => PairedRepresentationBounds m V p ∧ m.theta_family_condition V ∧ m.WittCoordinateLift V x ∧ (∀ σ, ScaleDominates m.Γ (o.mat ⁻¹' ρ.H V p M σ) p) ∧
    ((∀ a ∈ K, a ∈ V → V.valuation (a ^ p - a) < 1) → ∀ (h : V.valuation p < 1) (κ : Type) [Field κ] (r : m.A V ⊤ →+* κ) (δ : Fin T.n → T.G), ReductionCompatible r →
      (∀ j, Gal_100 ⟨V, h⟩ 𝔱 (M * d) (ρ.e (ρ.J (j.cast o.can.2), 1)) (o.mat (δ j))) → ∃ s Φ φ, Inv_100 p r x s δ Φ φ ∧
        ∀ j l, (List.ofFn φ).prod (r (projective_filtration_family m V j) / r (projective_filtration_family m V l)) = (r (projective_filtration_family m V j) / r (projective_filtration_family m V l)) ^ p)
def small_kernel_vector_of_independence : Prop := intermediate_field_valuation_condition_14 → weighted_residue_transform → integral_valuation_descent_1 → field_valuation_bound → sized_presentation_condition → analytic_derivative_condition_23 → mul_pair_matrix_eq_mul_single → ultrafilter_weight_splitting_principle → scale_intermediate_field_valuation_condition → number_field_absolute_value_condition_6 → exists_small_kernel_vector_3

end finite_scale_index.IntegralValuations
