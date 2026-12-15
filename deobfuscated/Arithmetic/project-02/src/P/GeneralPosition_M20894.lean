module
public import P.Bounded_M84184
public import P.MulEqOfComplexStructureCommutator_M56443

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.Loc
open Polynomial NumberField Ari_102.Pri_101.PolynomialElimination_2 w_arith.exists_symplectic_action_with_shift.Core

structure PolynomialListBounds (B : Type) [CommRing B] (η ζ : Type) where
  D : B
  vp : B
  β : B
  W : B[X]
  be : B[X]
  e : B[X]
  y : η → B[X]
  exists_rational_intertwiner_of_weight_vanishing : ζ → B[X]
  prime_ideal_matrix_lift : ζ → B[X]
  adjoint_conjugate_bracket_coordinates : ζ → B[X]
  θ : ζ → B[X]
  e' : ζ → B[X]

structure PolynomialListBounds.WeightFiltrationSplitting {B η ζ : Type} [CommRing B] (𝒞 : PolynomialListBounds B η ζ) {R : Type} [CommRing R] (χ : B →+* R) (A : Type)
    (E : ζ → Type) [Fintype A] [∀ i, Fintype (E i)] where
  Θ : A → R
  ρ : ∀ i, E i → R
  s : ∀ i, A → E i
  inj : Function.Injective Θ ∧ ∀ i, Function.Injective (ρ i)
  weighted_monomial_mem : 𝒞.W.map χ = ∏ a, (X - C (Θ a)) ∧ ∀ i, (𝒞.prime_ideal_matrix_lift i).map χ = ∏ σ, (X - C (ρ i σ))
  exists_rational_intertwiner_of_weight_vanishing : ∀ i a, (𝒞.exists_rational_intertwiner_of_weight_vanishing i).eval₂ χ (Θ a) = ρ i (s i a)

section
variable {B η ζ R A : Type} {E : ζ → Type} [CommRing B] [CommRing R] [Fintype A] [∀ i, Fintype (E i)]
  {𝒞 : PolynomialListBounds B η ζ} {χ : B →+* R} (S : 𝒞.WeightFiltrationSplitting χ A E)

def PolynomialListBounds.WeightFiltrationSplitting.AuxiliarySizeBounds (T : RootEnumerationCertificate R η ζ A E) : Prop :=
  T.s = S.s ∧ T.vp = χ 𝒞.vp ∧ T.β = χ 𝒞.β ∧
    (∀ i σ, T.exists_rational_intertwiner_of_weight_vanishing i σ = (𝒞.θ i).eval₂ χ (S.ρ i σ) ∧ T.ep' i σ = (𝒞.e' i).eval₂ χ (S.ρ i σ) ∧
      χ 𝒞.D * T.z i σ = (𝒞.adjoint_conjugate_bracket_coordinates i).eval₂ χ (S.ρ i σ)) ∧
    ∀ a, T.f670928 a = 𝒞.e.eval₂ χ (S.Θ a) ∧ χ 𝒞.D * T.be a = 𝒞.be.eval₂ χ (S.Θ a) ∧
      ∀ j, χ 𝒞.D * T.y j a = (𝒞.y j).eval₂ χ (S.Θ a)

def PolynomialListBounds.WeightFiltrationSplitting.GeneralPosition_1 (k₂ : ℕ) : Prop :=
  χ 𝒞.D ≠ 0 ∧ χ 𝒞.vp ≠ 0 ∧ χ 𝒞.β ≠ 0 ∧ (∀ i, Function.Injective fun σ => (𝒞.θ i).eval₂ χ (S.ρ i σ)) ∧
    (∀ i σ, (𝒞.e' i).eval₂ χ (S.ρ i σ) ≠ 0) ∧ ∑ a, 𝒞.e.eval₂ χ (S.Θ a) ^ k₂ ≠ 0
end

def polynomial_list_bound {B η ζ : Type} [CommRing B] [Fintype η] [Fintype ζ] (𝒞 : PolynomialListBounds B η ζ) (k₁ k₂ : ℕ) {M : ℕ} (D' : B) (N : ℕ)
    (b : Fin M → B) : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] (χ : B →+* R),
    (IsUnit (χ D') → IsUnit (χ 𝒞.D) ∧ IsUnit (χ 𝒞.vp) ∧ (𝒞.W.map χ).Separable ∧ ∀ i, ((𝒞.prime_ideal_matrix_lift i).map χ).Separable) ∧
    ∀ (A : Type) (E : ζ → Type) [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (S : 𝒞.WeightFiltrationSplitting χ A E),
      (S.GeneralPosition_1 k₂ → χ D' ≠ 0) ∧
      (IsUnit (χ D') → ∃ (T : RootEnumerationCertificate R η ζ A E) (r : Fin M → R), S.AuxiliarySizeBounds T ∧ T.AffineRelationSystem k₁ k₂ ∧
        (∀ a, χ D' ^ N * r a = χ (b a)) ∧ Set.range r = T.filtered_piece_le_homogeneous_image)

def ValuationOperatorBounds : Prop :=
  ∀ (B η ζ : Type) [CommRing B] [Fintype η] [Fintype ζ] (𝒞 : PolynomialListBounds B η ζ) (k₁ k₂ : ℕ), 𝒞.W.Monic → (∀ i, (𝒞.prime_ideal_matrix_lift i).Monic) →
    ∃ (D' : B) (M N : ℕ) (b : Fin M → B), polynomial_list_bound 𝒞 k₁ k₂ D' N b

def PolynomialListBounds.filtration_polynomial_data {B η ζ : Type} [CommRing B] (𝒞 : PolynomialListBounds B η ζ) (θ e' : ζ → B[X]) (e : B[X]) (vp β : B) : PolynomialListBounds B η ζ :=
  { 𝒞 with θ := θ, e' := e', e := e, vp := vp, β := β }

def PolynomialListBounds.WeightFiltrationSplitting.filtration_polynomial_data {B η ζ : Type} [CommRing B] {𝒞 : PolynomialListBounds B η ζ} {R : Type} [CommRing R] {χ : B →+* R} {A : Type}
    {E : ζ → Type} [Fintype A] [∀ i, Fintype (E i)] (S : 𝒞.WeightFiltrationSplitting χ A E) (θ e' : ζ → B[X]) (e : B[X]) (vp β : B) :
    (𝒞.filtration_polynomial_data θ e' e vp β).WeightFiltrationSplitting χ A E :=
  { Θ := S.Θ, ρ := S.ρ, s := S.s, inj := S.inj, weighted_monomial_mem := S.weighted_monomial_mem, exists_rational_intertwiner_of_weight_vanishing := S.exists_rational_intertwiner_of_weight_vanishing }

def projective_point_field_condition {ζ : Type} (δ : ℕ) (h : ℝ) (θ e' : ζ → ℚ[X]) (e : ℚ[X]) (vp β : ℚ) : Prop :=
  (∀ a ∈ Set.range θ ∪ Set.range e' ∪ {e}, a.degree < δ ∧ ∀ k, Height.logHeight₁ (a.coeff k) ≤ h) ∧
    Height.logHeight₁ vp ≤ h ∧ Height.logHeight₁ β ≤ h

def complex_structure_intertwine (δ : ℕ) (ideal_multiplicity_le : Bool) : ℕ := if ideal_multiplicity_le then δ * (δ + 1) ^ 4 else 0

def number_field_integral_estimate : Prop :=
  ∀ δ k₁ k₂ : ℕ, 0 < k₂ → ∃ cN : ℕ, ∀ (L η ζ A : Type) (E : ζ → Type) [Field L] [NumberField L] [IsGalois ℚ L]
    [Fintype η] [Fintype ζ] [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (𝒞 : PolynomialListBounds ℚ η ζ)
    (S : 𝒞.WeightFiltrationSplitting (algebraMap ℚ L) A E) (a₀ : A) (ideal_multiplicity_le : Bool) (Ps : Finset ℕ) (w : ℕ → IntegralFieldRealization L) (matrix_radius_condition : ℕ → ℕ),
    Nat.card (L ≃ₐ[ℚ] L) ≤ δ → Fintype.card A ≤ δ → (∀ i, Fintype.card (E i) ≤ δ) → 𝒞.D ≠ 0 →
    let v : ℚ[X] → L → L := fun a x => aeval x a / (𝒞.D : L)
    (∀ q ∈ Ps, Over (w q) q ∧ Bounded_1 S.Θ (w q) q (matrix_radius_condition q) ∧ (∀ i, Bounded_1 (S.ρ i) (w q) q (matrix_radius_condition q)) ∧
      (∀ a, domain_vector_condition (w q) q (-matrix_radius_condition q) (v 𝒞.be (S.Θ a)) ∧ ∀ j, domain_vector_condition (w q) q (-matrix_radius_condition q) (v (𝒞.y j) (S.Θ a))) ∧
      (∀ i σ, domain_vector_condition (w q) q (-matrix_radius_condition q) (v (𝒞.adjoint_conjugate_bracket_coordinates i) (S.ρ i σ))) ∧
      (∀ j, domain_vector_condition (w q) q 0 (v (𝒞.y j) (S.Θ a₀))) ∧ (∀ i, domain_vector_condition (w q) q 0 (v (𝒞.adjoint_conjugate_bracket_coordinates i) (S.ρ i (S.s i a₀)))) ∧
      (w q).valuation L ((q : L) ^ matrix_radius_condition q) ≤ (w q).valuation L (v 𝒞.be (S.Θ a₀)) ∧
      (ideal_multiplicity_le = false → δ < q ∧ ∀ i, mem_and_fixed_by_compatible_automorphisms (w q) (S.ρ i (S.s i a₀)))) →
    ∃ θ e' e vp β, projective_point_field_condition δ (cN * (1 + ∑ q ∈ Ps, (matrix_radius_condition q + 1) * Real.log q)) θ e' e vp β ∧
      (S.filtration_polynomial_data θ e' e vp β).GeneralPosition_1 k₂ ∧ ∀ q ∈ Ps,
        (∀ T, (S.filtration_polynomial_data θ e' e vp β).AuxiliarySizeBounds T → T.AffineRelationSystem k₁ k₂ → ∀ t ∈ T.filtered_piece_le_homogeneous_image, domain_vector_condition (w q) q 0 t) ∧
        exists_invariant_of_bounded_degree (w q) q (v 𝒞.be (S.Θ a₀)) - 1 - complex_structure_intertwine δ ideal_multiplicity_le * (k₁ + 1) ≤ padicValRat q β

def general_position_with_affine_size_bounds : Prop :=
  ∀ δ k₁ k₂ c : ℕ, 0 < k₂ → ∃ cN : ℕ, ∀ (L η ζ A : Type) (E : ζ → Type) [Field L] [NumberField L] [IsGalois ℚ L]
    [Fintype η] [Fintype ζ] [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (𝒞 : PolynomialListBounds ℚ η ζ)
    (S : 𝒞.WeightFiltrationSplitting (algebraMap ℚ L) A E) (a₀ : A) (τ : L →+* ℂ) (B h : ℝ),
    Fintype.card A ≤ δ → (∀ i, Fintype.card (E i) ≤ δ) → Fintype.card η + Fintype.card ζ ≤ c → 𝒞.D ≠ 0 →
    0 ≤ B → 0 ≤ h →
    let v : ℚ[X] → L → ℝ := fun a x => ‖τ (aeval x a / (𝒞.D : L))‖
    (∀ a, ‖τ (S.Θ a)‖ ≤ Real.exp B ∧ v 𝒞.be (S.Θ a) ≤ Real.exp B ∧ (∀ j, v (𝒞.y j) (S.Θ a) ≤ Real.exp B) ∧
      ∀ a' ≠ a, Real.exp (-B) ≤ ‖τ (S.Θ a - S.Θ a')‖) →
    (∀ i σ, ‖τ (S.ρ i σ)‖ ≤ Real.exp B ∧ v (𝒞.adjoint_conjugate_bracket_coordinates i) (S.ρ i σ) ≤ Real.exp B ∧
      ∀ σ' ≠ σ, Real.exp (-B) ≤ ‖τ (S.ρ i σ - S.ρ i σ')‖) →
    Real.exp (-B) ≤ v 𝒞.be (S.Θ a₀) → (∀ j, v (𝒞.y j) (S.Θ a₀) ≤ Real.exp h) →
    (∀ i, v (𝒞.adjoint_conjugate_bracket_coordinates i) (S.ρ i (S.s i a₀)) ≤ Real.exp h) →
    ∃ θ e' e vp β, projective_point_field_condition δ (cN * (B + 1)) θ e' e vp β ∧ (S.filtration_polynomial_data θ e' e vp β).GeneralPosition_1 k₂ ∧
      (∀ T, (S.filtration_polynomial_data θ e' e vp β).AuxiliarySizeBounds T → T.AffineRelationSystem k₁ k₂ → ∀ t ∈ T.filtered_piece_le_homogeneous_image, ‖τ t‖ ≤ Real.exp (cN * (h + 1))) ∧
      |(β : ℝ)| ≤ 2 * v 𝒞.be (S.Θ a₀)

def arithmetic_integral_bound : Prop :=
  ∀ (γ ι : Type) [Fintype γ] [Fintype ι] (m a : (MvPolynomial (γ ⊕ ι) ℤ)[X]) (k : ℕ), m.Monic → ∃ e : ℕ,
    ∀ (J : ℝ) (c : γ → ℤ) (t : ι → ℚ), 1 ≤ J → (∀ g, derivation_finset_prod (c g) ≤ J) → (∀ l, Height.logHeight₁ (t l) ≤ k * J) →
    ∃ V : ℕ, 0 < V ∧ Real.log V ≤ e * J ∧ ∀ (L : Type) [Field L] [NumberField L] (x : L),
      residue_weighted_subobject c (fun l => (t l : L)) x m = 0 → IsIntegral ℤ (V * residue_weighted_subobject c (fun l => (t l : L)) x a) ∧
        house (V * residue_weighted_subobject c (fun l => (t l : L)) x a) ≤ Real.exp (e * J)

def algebraic_integer_property : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (δ : ℕ) (x : L) (H : ℝ), Module.finrank ℚ L ≤ δ → IsIntegral ℤ x → x ≠ 0 →
    0 ≤ H → house x ≤ Real.exp H →
    ∃ N : ℕ, 0 < N ∧ Real.log N ≤ δ * H ∧ IsIntegral ℤ (N / x) ∧ ∀ τ : L →+* ℂ, Real.exp (-(δ * H)) ≤ ‖τ x‖

def domain_vector_of_integral_multiple : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : IntegralFieldRealization L) (q V : ℕ) (x : L), Over w q → 0 < V →
    IsIntegral ℤ ((V : L) * x) → domain_vector_condition w q (-(padicValNat q V : ℤ)) x

def prime_weight_threshold_condition : Prop :=
  ∀ (V : ℕ) (Ps : Finset ℕ), 0 < V → (∀ q ∈ Ps, q.Prime) → ∑ q ∈ Ps, (padicValNat q V : ℝ) * Real.log q ≤ Real.log V

def integral_comparison_condition : Prop :=
  ∀ (γ ι : Type) [Fintype γ] (F : MvPolynomial (γ ⊕ ι) ℤ), ∃ k, ∀ Q, ∃ J₀ Q' : ℕ, ∀ (J : ℝ) (c : γ → ℤ), J₀ ≤ J →
    (∀ g, Q' * derivation_finset_prod (c g) ≤ J) → has_negligible_height k Q J (normalized_residue_map c MvPolynomial.X F)

end w_arith.exists_symplectic_action_with_shift.Loc
