module
public import P.GeneralPosition_M20894

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.Loc
open Polynomial NumberField Ari_102 Ari_102.Pri_101.PolynomialElimination_2 w_arith.exists_symplectic_action_with_shift.Core

abbrev upper_half_plane_quadruple (ζ : Type) (δ : ℕ) : Type := (ζ × Fin 2 × Fin δ) ⊕ Fin δ ⊕ Fin 2

abbrev NilpotentPeriodMap (ν ζ φ : Type) (δ : ℕ) : Type := ν ⊕ Unit ⊕ Option φ × upper_half_plane_quadruple ζ δ

def slice_intersection_dimension_bound {σ ν ζ φ : Type} {δ : ℕ} (f : Option φ) (v : upper_half_plane_quadruple ζ δ) : σ ⊕ NilpotentPeriodMap ν ζ φ δ := .inr (.inr (.inr (f, v)))

def padic_complex_valuation_partial_deriv {σ ν ζ φ : Type} {δ : ℕ} : σ ⊕ ν → σ ⊕ NilpotentPeriodMap ν ζ φ δ := Sum.map id .inl

def period_polynomial_bounds {γ σ ν η ζ φ : Type} (𝒜 : NaturalScalarFamilyCondition γ (σ ⊕ ν) η ζ φ) (δ : ℕ) (f : Option φ) :
    PolynomialListBounds (MvPolynomial (γ ⊕ (σ ⊕ NilpotentPeriodMap ν ζ φ δ)) ℤ) η ζ :=
  let up := (MvPolynomial.rename (R := ℤ) (Sum.map id (padic_complex_valuation_partial_deriv (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom
  let g := f.getD 𝒜.inf
  let V := fun v => MvPolynomial.X (R := ℤ) (Sum.inr (slice_intersection_dimension_bound (σ := σ) (ν := ν) f v) : γ ⊕ _)
  { D := up 𝒜.D, W := 𝒜.W.map up, be := (𝒜.be g).map up, y := fun j => (𝒜.y g j).map up,
    exists_rational_intertwiner_of_weight_vanishing := fun i => (𝒜.exists_rational_intertwiner_of_weight_vanishing g i).map up, prime_ideal_matrix_lift := fun i => (𝒜.prime_ideal_matrix_lift g i).map up, adjoint_conjugate_bracket_coordinates := fun i => (𝒜.adjoint_conjugate_bracket_coordinates g i).map up,
    vp := V (.inr (.inr 0)), β := V (.inr (.inr 1)), e := ∑ k : Fin δ, C (V (.inr (.inl k))) * X ^ (k : ℕ),
    θ := fun i => ∑ k : Fin δ, C (V (.inl (i, 0, k))) * X ^ (k : ℕ),
    e' := fun i => ∑ k : Fin δ, C (V (.inl (i, 1, k))) * X ^ (k : ℕ) }

def exists_finite_lie_representatives {γ σ ν η ζ φ : Type} (𝒜 : NaturalScalarFamilyCondition γ (σ ⊕ ν) η ζ φ) (g : φ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) : PolynomialListBounds ℚ η ζ :=
  { D := normalized_residue_map c t 𝒜.D, W := 𝒜.W.map (normalized_residue_map c t), be := (𝒜.be g).map (normalized_residue_map c t), y := fun j => (𝒜.y g j).map (normalized_residue_map c t),
    exists_rational_intertwiner_of_weight_vanishing := fun i => (𝒜.exists_rational_intertwiner_of_weight_vanishing g i).map (normalized_residue_map c t), prime_ideal_matrix_lift := fun i => (𝒜.prime_ideal_matrix_lift g i).map (normalized_residue_map c t),
    adjoint_conjugate_bracket_coordinates := fun i => (𝒜.adjoint_conjugate_bracket_coordinates g i).map (normalized_residue_map c t), vp := 1, β := 1, e := 1, θ := fun _ => 1, e' := fun _ => 1 }

structure ParametricSpecializationBounds {γ σ ν η ζ φ : Type} (𝒜 : NaturalScalarFamilyCondition γ (σ ⊕ ν) η ζ φ) (δ k : ℕ) (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ)
    (L : Type) [Field L] [NumberField L] (ϑ : L) : Prop where
  deg : 𝒜.W.natDegree ≤ δ ∧ ∀ f i, (𝒜.prime_ideal_matrix_lift f i).natDegree ≤ δ
  size : 1 ≤ J ∧ (∀ g, derivation_finset_prod (c g) ≤ J) ∧ ∀ l, Height.logHeight₁ (t l) ≤ k * J
  statement_proved_2 : 𝒜.PolynomialTraceRealization c ∧ normalized_residue_map c t 𝒜.D ≠ 0 ∧ ∀ f i, ((𝒜.prime_ideal_matrix_lift f i).map (normalized_residue_map c t)).Separable
  field : Nat.card (L ≃ₐ[ℚ] L) ≤ δ ∧ (𝒜.W.map (normalized_residue_map c (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L))).Splits ∧
    (∀ f i, ((𝒜.prime_ideal_matrix_lift f i).map (normalized_residue_map c (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L))).Splits) ∧ residue_weighted_subobject c (NaturalScalarFamilyCondition.field_range_le_of_ratios_generate t L) ϑ 𝒜.W = 0
  ne : ∀ f, 𝒜.bilinear_map_mem_of_compatible c t ϑ f ≠ 0

def CommonModulusApproximation_1 : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] (𝒜 : NaturalScalarFamilyCondition γ (σ ⊕ ν) η ζ φ) (δ k : ℕ)
    (g : φ), ∃ e : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L),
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

def scaled_evaluation_identity_in_prime_power : Prop :=
  ∀ δ n : ℕ, ∃ isa_101 : ℕ, ∀ (γ σ ν η ζ φ : Type) [Fintype η] [Fintype ζ] (𝒜 : NaturalScalarFamilyCondition γ (σ ⊕ ν) η ζ φ) (infinite_place_bounds_1 k M N : ℕ)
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

def normalized_residue_ratio_padic_integrality : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] (𝒜 : NaturalScalarFamilyCondition γ (σ ⊕ ν) η ζ φ)
    (δ k k₁ k₂ M N : ℕ) (g : φ) (D' : MvPolynomial (γ ⊕ (σ ⊕ NilpotentPeriodMap ν ζ φ δ)) ℤ)
    (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ NilpotentPeriodMap ν ζ φ δ)) ℤ),
    0 < k₂ → polynomial_list_bound (period_polynomial_bounds 𝒜 δ (some g)) k₁ k₂ D' N b → ∃ e : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ)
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

def normalized_residue_ratio_abs_bound : Prop :=
  ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] (𝒜 : NaturalScalarFamilyCondition γ (σ ⊕ ν) η ζ φ)
    (δ k k₁ k₂ M N : ℕ) (D' : MvPolynomial (γ ⊕ (σ ⊕ NilpotentPeriodMap ν ζ φ δ)) ℤ) (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ NilpotentPeriodMap ν ζ φ δ)) ℤ),
    0 < k₂ → polynomial_list_bound (period_polynomial_bounds 𝒜 δ none) k₁ k₂ D' N b → ∃ e : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ)
      (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (τ : L →+* ℂ) (h : ℝ),
      ParametricSpecializationBounds 𝒜 δ k J c t L ϑ → 0 ≤ h → (∀ i, ‖τ (𝒜.integer_constraint_entry c t ϑ 𝒜.inf i)‖ ≤ Real.exp h) →
      (∀ i, ‖τ (𝒜.mixed_monomial_coordinate c t ϑ 𝒜.inf i)‖ ≤ Real.exp h) →
      ∃ Y : upper_half_plane_quadruple ζ δ → ℚ, (∀ v, Height.logHeight₁ (Y v) ≤ e * J) ∧ Y (.inr (.inr 1)) ≠ 0 ∧
        |(Y (.inr (.inr 1)) : ℝ)| ≤ 2 * ‖τ (𝒜.bilinear_map_mem_of_compatible c t ϑ 𝒜.inf)‖ ∧
        ∀ t' : σ ⊕ NilpotentPeriodMap ν ζ φ δ → ℚ, t' ∘ padic_complex_valuation_partial_deriv = t → (∀ v, t' (slice_intersection_dimension_bound none v) = Y v) →
          normalized_residue_map c t' D' ≠ 0 ∧ ∀ a, |((normalized_residue_map c t' (b a) / normalized_residue_map c t' D' ^ N : ℚ) : ℝ)| ≤ Real.exp (e * (h + 1))

end w_arith.exists_symplectic_action_with_shift.Loc
