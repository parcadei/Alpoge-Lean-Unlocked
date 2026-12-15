module
public import P.AuxiliaryCondition_M10469
public import P.Bounded_M62184

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.Loc
open Polynomial NumberField Ari_102 Ari_102.Pri_101.PolynomialElimination_2 w_arith.exists_symplectic_action_with_shift.Core

def parametric_degree_condition (δ n isa_101 : ℕ) : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype η] [Fintype ζ] (𝒜 : NaturalScalarFamilyCondition γ (σ ⊕ ν) η ζ φ) (infinite_place_bounds_1 k M N : ℕ)
    (f : Option φ) (D' : MvPolynomial (γ ⊕ (σ ⊕ NilpotentPeriodMap ν ζ φ δ)) ℤ) (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ NilpotentPeriodMap ν ζ φ δ)) ℤ)
    (c : γ → ℤ) (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) Ω]
    (x : WittCoordinateLift p (σ ⊕ NilpotentPeriodMap ν ζ φ δ) Ω) (r : WittCoordinateLift p (Fin M) Ω) (Q₀ : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : σ => n)
    (R : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : η ⊕ ζ => n),
    0 < n → 0 < 𝒜.W.natDegree → (∀ i, (𝒜.prime_ideal_matrix_lift (f.getD 𝒜.inf) i).natDegree ≤ δ) →
    polynomial_list_bound (period_polynomial_bounds 𝒜 δ f) (isa_101 * infinite_place_bounds_1) (mul_106 isa_101 infinite_place_bounds_1 k) D' N b → 𝒜.PolynomialTraceRealization c →
    R ∈ weight_filtration_1 p _ _ 1 k → R ∈ weight_filtration_1 p _ _ (Sum.elim 0 1) infinite_place_bounds_1 → 𝒜.CommonFormallyEtaleHypersurfaceChart c p n (f.getD 𝒜.inf) Q₀ R →
    (normalized_residue_map c x D').coeff 0 ≠ 0 → (∀ a, normalized_residue_map c x D' ^ N * r a = normalized_residue_map c x (b a)) →
    ∃ R' ∈ weight_filtration_1 p (fun _ : Fin M => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (2 * mul_106 isa_101 infinite_place_bounds_1 k + 2 : ℕ),
      ev _ _ (fun l => x (.inl l)) Q₀ = (x (slice_intersection_dimension_bound f (.inr (.inr 1)))).coeff 0 ^ p ^ (n - 1) * ev _ _ r R'

def parametric_coefficient_condition {γ σ ν η ζ φ : Type} [Fintype η] [Fintype ζ] (𝒜 : NaturalScalarFamilyCondition γ (σ ⊕ ν) η ζ φ) (δ k : ℕ) (g : φ) (e : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L),
    ParametricSpecializationBounds 𝒜 δ k J c t L ϑ →
    ∃ (A : Type) (E : ζ → Type) (_ : Fintype A) (_ : ∀ i, Fintype (E i)) (_ : ∀ i, DecidableEq (E i))
      (S : (exists_finite_lie_representatives 𝒜 g c t).WeightFiltrationSplitting (algebraMap ℚ L) A E) (a₀ : A) (V : ℕ),
      S.Θ a₀ = ϑ ∧ Fintype.card A ≤ δ ∧ (∀ i, Fintype.card (E i) ≤ δ) ∧ 0 < V ∧ Real.log V ≤ e * J ∧
      (∀ (w : IntegralFieldRealization L) (q : ℕ), Over w q →
        let v : ℚ[X] → L → L := fun a x => aeval x a / ((exists_finite_lie_representatives 𝒜 g c t).D : L)
        Bounded_1 S.Θ w q (padicValNat q V) ∧ (∀ i, Bounded_1 (S.ρ i) w q (padicValNat q V)) ∧
        (∀ a, domain_vector_condition w q (-(padicValNat q V : ℤ)) (v (exists_finite_lie_representatives 𝒜 g c t).be (S.Θ a)) ∧
          ∀ j, domain_vector_condition w q (-(padicValNat q V : ℤ)) (v ((exists_finite_lie_representatives 𝒜 g c t).y j) (S.Θ a))) ∧
        (∀ i σ, domain_vector_condition w q (-(padicValNat q V : ℤ)) (v ((exists_finite_lie_representatives 𝒜 g c t).adjoint_conjugate_bracket_coordinates i) (S.ρ i σ))) ∧
        w.valuation L ((q : L) ^ padicValNat q V) ≤ w.valuation L (v (exists_finite_lie_representatives 𝒜 g c t).be (S.Θ a₀))) ∧
      ∀ τ : L →+* ℂ,
        let v : ℚ[X] → L → ℝ := fun a x => ‖τ (aeval x a / ((exists_finite_lie_representatives 𝒜 g c t).D : L))‖
        (∀ a, ‖τ (S.Θ a)‖ ≤ Real.exp (e * J) ∧ v (exists_finite_lie_representatives 𝒜 g c t).be (S.Θ a) ≤ Real.exp (e * J) ∧
          (∀ j, v ((exists_finite_lie_representatives 𝒜 g c t).y j) (S.Θ a) ≤ Real.exp (e * J)) ∧
          ∀ a' ≠ a, Real.exp (-(e * J)) ≤ ‖τ (S.Θ a - S.Θ a')‖) ∧
        (∀ i σ, ‖τ (S.ρ i σ)‖ ≤ Real.exp (e * J) ∧ v ((exists_finite_lie_representatives 𝒜 g c t).adjoint_conjugate_bracket_coordinates i) (S.ρ i σ) ≤ Real.exp (e * J) ∧
          ∀ σ' ≠ σ, Real.exp (-(e * J)) ≤ ‖τ (S.ρ i σ - S.ρ i σ')‖) ∧
        Real.exp (-(e * J)) ≤ v (exists_finite_lie_representatives 𝒜 g c t).be (S.Θ a₀)

def local_nilpotent_parameter_condition {γ σ ν η ζ φ : Type} (𝒜 : NaturalScalarFamilyCondition γ (σ ⊕ ν) η ζ φ) (δ k k₁ : ℕ) {M : ℕ} (N : ℕ) (g : φ)
    (D' : MvPolynomial (γ ⊕ (σ ⊕ NilpotentPeriodMap ν ζ φ δ)) ℤ) (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ NilpotentPeriodMap ν ζ φ δ)) ℤ) (e : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ)
      (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (Ps : Finset Nat.Primes) (w : Nat.Primes → IntegralFieldRealization L),
      ParametricSpecializationBounds 𝒜 δ k J c t L ϑ → ∑ q ∈ Ps, Real.log (q : ℕ) ≤ k * J →
      (∀ q ∈ Ps, Over (w q) q ∧ (∀ i, (w q).valuation L (𝒜.integer_constraint_entry c t ϑ g i) ≤ 1) ∧
        (∀ i, (w q).valuation L (𝒜.mixed_monomial_coordinate c t ϑ g i) ≤ 1) ∧
        (𝒜.ideal_multiplicity_le g = false → δ < (q : ℕ) ∧ ∀ i, mem_and_fixed_by_compatible_automorphisms (w q) (𝒜.definable_exists_coordinates c t ϑ g i))) →
      ∃ Y : upper_half_plane_quadruple ζ δ → ℚ, (∀ v, Height.logHeight₁ (Y v) ≤ e * J) ∧ Y (.inr (.inr 1)) ≠ 0 ∧
        (∀ q ∈ Ps, exists_invariant_of_bounded_degree (w q) q (𝒜.bilinear_map_mem_of_compatible c t ϑ g) - 1 - complex_structure_intertwine δ (𝒜.ideal_multiplicity_le g) * (k₁ + 1) ≤
          padicValRat q (Y (.inr (.inr 1)))) ∧
        ∀ t' : σ ⊕ NilpotentPeriodMap ν ζ φ δ → ℚ, t' ∘ padic_complex_valuation_partial_deriv = t → (∀ v, t' (slice_intersection_dimension_bound (some g) v) = Y v) →
          normalized_residue_map c t' D' ≠ 0 ∧ ∀ q ∈ Ps, ∀ a, 0 ≤ padicValRat q (normalized_residue_map c t' (b a) / normalized_residue_map c t' D' ^ N)

def nilpotent_parameter_condition {γ σ ν η ζ φ : Type} (𝒜 : NaturalScalarFamilyCondition γ (σ ⊕ ν) η ζ φ) (δ k : ℕ) {M : ℕ} (N : ℕ)
    (D' : MvPolynomial (γ ⊕ (σ ⊕ NilpotentPeriodMap ν ζ φ δ)) ℤ) (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ NilpotentPeriodMap ν ζ φ δ)) ℤ) (e : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ)
      (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (τ : L →+* ℂ) (h : ℝ),
      ParametricSpecializationBounds 𝒜 δ k J c t L ϑ → 0 ≤ h → (∀ i, ‖τ (𝒜.integer_constraint_entry c t ϑ 𝒜.inf i)‖ ≤ Real.exp h) →
      (∀ i, ‖τ (𝒜.mixed_monomial_coordinate c t ϑ 𝒜.inf i)‖ ≤ Real.exp h) →
      ∃ Y : upper_half_plane_quadruple ζ δ → ℚ, (∀ v, Height.logHeight₁ (Y v) ≤ e * J) ∧ Y (.inr (.inr 1)) ≠ 0 ∧
        |(Y (.inr (.inr 1)) : ℝ)| ≤ 2 * ‖τ (𝒜.bilinear_map_mem_of_compatible c t ϑ 𝒜.inf)‖ ∧
        ∀ t' : σ ⊕ NilpotentPeriodMap ν ζ φ δ → ℚ, t' ∘ padic_complex_valuation_partial_deriv = t → (∀ v, t' (slice_intersection_dimension_bound none v) = Y v) →
          normalized_residue_map c t' D' ≠ 0 ∧ ∀ a, |((normalized_residue_map c t' (b a) / normalized_residue_map c t' D' ^ N : ℚ) : ℝ)| ≤ Real.exp (e * (h + 1))

def admissible_exponent_sequence (e : ℕ → ℕ) : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] (𝒜 : NaturalScalarFamilyCondition γ (σ ⊕ ν) η ζ φ)
    (δ k G : ℕ) (g : φ), four_term_bounds.parametric_polynomial_condition_1 G 𝒜 →
    δ + k + Fintype.card γ + Fintype.card σ + Fintype.card ν + Fintype.card η + Fintype.card ζ ≤ G → parametric_coefficient_condition 𝒜 δ k g (e G)

def number_field_exponent_condition (e : ℕ → ℕ) : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] (𝒜 : NaturalScalarFamilyCondition γ (σ ⊕ ν) η ζ φ)
    (δ k k₁ k₂ M N G : ℕ) (g : φ) (D' : MvPolynomial (γ ⊕ (σ ⊕ NilpotentPeriodMap ν ζ φ δ)) ℤ)
    (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ NilpotentPeriodMap ν ζ φ δ)) ℤ), four_term_bounds.parametric_polynomial_condition_1 G 𝒜 →
    δ + k + k₁ + k₂ + Fintype.card γ + Fintype.card σ + Fintype.card ν + Fintype.card η + Fintype.card ζ ≤ G →
    0 < k₂ → polynomial_list_bound (period_polynomial_bounds 𝒜 δ (some g)) k₁ k₂ D' N b → local_nilpotent_parameter_condition 𝒜 δ k k₁ N g D' b (e G)

def polynomial_exponent_bound_1 (e : ℕ → ℕ) : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] (𝒜 : NaturalScalarFamilyCondition γ (σ ⊕ ν) η ζ φ)
    (δ k k₁ k₂ M N G : ℕ) (D' : MvPolynomial (γ ⊕ (σ ⊕ NilpotentPeriodMap ν ζ φ δ)) ℤ)
    (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ NilpotentPeriodMap ν ζ φ δ)) ℤ), four_term_bounds.parametric_polynomial_condition_1 G 𝒜 →
    δ + k + k₁ + k₂ + Fintype.card γ + Fintype.card σ + Fintype.card ν + Fintype.card η + Fintype.card ζ ≤ G →
    0 < k₂ → polynomial_list_bound (period_polynomial_bounds 𝒜 δ none) k₁ k₂ D' N b → nilpotent_parameter_condition 𝒜 δ k N D' b (e G)

def PolynomialListBounds.Bounded_1 {ι η ζ : Type} (𝒞 : PolynomialListBounds (MvPolynomial ι ℤ) η ζ) (G : ℕ) : Prop :=
  (four_term_bounds.Bounded_1 G 𝒞.D ∧ four_term_bounds.Bounded_1 G 𝒞.vp ∧ four_term_bounds.Bounded_1 G 𝒞.β) ∧
    (four_term_bounds.height_polynomial_bound G 𝒞.W ∧ four_term_bounds.height_polynomial_bound G 𝒞.be ∧ four_term_bounds.height_polynomial_bound G 𝒞.e) ∧ (∀ j, four_term_bounds.height_polynomial_bound G (𝒞.y j)) ∧
    ∀ i, four_term_bounds.height_polynomial_bound G (𝒞.exists_rational_intertwiner_of_weight_vanishing i) ∧ four_term_bounds.height_polynomial_bound G (𝒞.prime_ideal_matrix_lift i) ∧ four_term_bounds.height_polynomial_bound G (𝒞.adjoint_conjugate_bracket_coordinates i) ∧
      four_term_bounds.height_polynomial_bound G (𝒞.θ i) ∧ four_term_bounds.height_polynomial_bound G (𝒞.e' i)

def finite_family_growth_condition_1 (ce : ℕ → ℕ) : Prop :=
  ∀ (ι η ζ : Type) [Fintype η] [Fintype ζ] (𝒞 : PolynomialListBounds (MvPolynomial ι ℤ) η ζ) (k₁ k₂ G : ℕ), 𝒞.W.Monic →
    (∀ i, (𝒞.prime_ideal_matrix_lift i).Monic) → k₁ + k₂ + Fintype.card η + Fintype.card ζ ≤ G → 𝒞.Bounded_1 G →
    ∃ (D' : MvPolynomial ι ℤ) (M N : ℕ) (b : Fin M → MvPolynomial ι ℤ), polynomial_list_bound 𝒞 k₁ k₂ D' N b ∧ M ≤ ce G ∧ N ≤ ce G ∧
      four_term_bounds.Bounded_1 (ce G) D' ∧ ∀ a, four_term_bounds.Bounded_1 (ce G) (b a)

end w_arith.exists_symplectic_action_with_shift.Loc
