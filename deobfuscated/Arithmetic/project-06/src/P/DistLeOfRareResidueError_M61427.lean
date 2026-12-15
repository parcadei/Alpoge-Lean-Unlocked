module
public import P.ArithmeticAction_M68925
public import P.PrimeKernelExpansionData_M14444
public import P.ModularTorsionCoordinate_M25666

@[expose] public section

open Corollaries_1 AbcStatement_1 UpperHalfPlane Matrix Real NumberField IsDedekindDomain Module Filter Topology
open scoped MatrixGroups Classical

namespace PrimeValuations
noncomputable section

abbrev matrix_degree_condition_1 := Matrix (Fin 2) (Fin 2) ℤ
abbrev dist_le_of_rare_residue_error (N : ℕ) (X : matrix_degree_condition_1) : residue_ring_mod_nat N := X.map ((↑) : ℤ → ZMod N)
abbrev Sub (p : ℕ) := Submodule (ZMod p) (residue_ring_mod_nat p)

section h_arg_3759
variable {p : ℕ} [Fact p.Prime]

def tensor_subspace_condition (U : Sub p) (X : residue_ring_mod_nat p) : Prop := ∀ Y ∈ U, zmod_two_by_two_matrix_pairing X Y = 0
def aeval_preserves_congruence (g h : residue_ring_mod_nat p) (U : Sub p) : Sub p := U.map (LinearMap.mulLeftRight (ZMod p) (g, h))
def PolynomialListBounds (i : ℕ) (U : Sub p) : Prop := finrank (ZMod p) U = i ∧
  (i = 3 ∧ (∀ X, tensor_subspace_condition U X → X.det = 0) ∨ i = 2 ∧ ∃ X ∈ U, X.det ≠ 0)
def wt (i y : ℕ) (U : Sub p) (X : residue_ring_mod_nat p) (m : ℝ) : ℝ :=
  (if X ∈ U then exp (-2 * π * m / √y) else 0) +
    if tensor_subspace_condition U X then y / p ^ (4 - i) * exp (-2 * π * m * √y / p ^ 2) else 0

structure ResidueFourierExpansion (i y N m₀ : ℕ) (c : Sub p → ℤ → residue_ring_mod_nat p → ℤ) (F : Sub p → residue_ring_mod_nat p → ℍ → ℂ) (U : Sub p) : Prop where
  expansion : ∀ X, has_fourier_expansion_2 p m₀ (F U X) fun k => (c U ((k : ℤ) - m₀) X : ℂ)
  inversion : ∀ X τ, F U X (ModularGroup.S • τ) = ((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (zmod_two_by_two_matrix_pairing X Y) * F U Y τ
  dvd : ∀ m X, (2 * p : ℤ) ∣ c U m X
  low : ∀ m X, m < -(m₀ : ℤ) → c U m X = 0
  off : ∀ (m : ℤ) X, (m : ZMod p) ≠ -X.det → c U m X = 0
  const : ∀ X, X.det = 0 → X ≠ 0 → c U 0 X = N * wt i y U X 0
  polar : ∀ (m : ℕ) X, 0 < m → m ≤ m₀ → (m : ZMod p) = X.det →
    N * wt i y U X m / 2 ≤ c U (-(m : ℤ)) X ∧ c U (-(m : ℤ)) X ≤ 2 * N * wt i y U X m
  move : ∀ g h : residue_ring_mod_nat p, g.det * h.det = 1 → ∀ m X, c (aeval_preserves_congruence g h U) m (g * X * h) = c U m X
  adj : ∀ U' : Sub p, (∀ X, X.adjugate ∈ U' ↔ X ∈ U) → ∀ m X, c U' m X.adjugate = c U m X

def valuation_pow_degree_le_of_total_degree_le (f : ℍ → ℂ) (τ : ℍ) : ℕ∞ := analyticOrderAt (fun z => f (ofComplex z)) τ
def encard_ge_of_short_vector (i y : ℕ) (U : Sub p) (τ₁ τ₂ : ℍ) : ℝ := ∑' X : {X // PrescribedLocalFactors X τ₁ τ₂}, wt i y U (dist_le_of_rare_residue_error p X.1) X.1.det
def modular_subgroup_condition (y : ℕ) (U : Sub p) (X : matrix_degree_condition_1) : Prop := dist_le_of_rare_residue_error p X ≠ 0 ∧ dist_le_of_rare_residue_error p X ∈ U ∧ X.det ^ 2 ≤ y
def lo (y : ℕ) (U : Sub p) (τ₁ τ₂ : ℍ) : ℕ := {X | PrescribedLocalFactors X τ₁ τ₂ ∧ modular_subgroup_condition y U X}.ncard

structure Core (i N A r : ℕ) (b : Fin r → ℍ → ℂ) (β : Fin r → ℕ → prime_complex_subring p) (n : ℕ)
    (m : Sub p → Fin r → Fin r → prime_complex_subring p) (R : Sub p → ℍ → ℍ → ℂ) : Prop where
  pos : 0 < N ∧ 0 < n
  pole : A ≤ 10 ^ 8 * p * N
  expansion : ∀ k, has_fourier_expansion_2 p A (b k) fun e => β k e
  modular_reindex : ∀ (g : SL(2, ℤ)) k, ∃ k', ∀ τ, b k (g • τ) = b k' τ
  level : ∀ (g : SL(2, ℤ)) k, dist_le_of_rare_residue_error p g.1 = 1 → ∀ τ, b k (g • τ) = b k τ
  tensor : ∀ U τ₁ τ₂, PolynomialListBounds i U → n * R U τ₁ τ₂ = ∑ k, ∑ k', m U k k' * b k τ₁ * b k' τ₂
  twist : ∀ σ : prime_complex_subring p ≃+* prime_complex_subring p, ∃ u : Equiv.Perm (Fin r),
    (∀ k e, σ (β k e) = β (u k) e) ∧ ∀ U, PolynomialListBounds i U → ∃ U', PolynomialListBounds i U' ∧ ∀ τ₁ τ₂,
      n * R U' τ₁ τ₂ = ∑ k, ∑ k', (σ (m U k k') : ℂ) * b (u k) τ₁ * b (u k') τ₂
  filtration_transport_of_isometry : ∀ U (g h : SL(2, ℤ)) τ₁ τ₂, PolynomialListBounds i U →
    R (aeval_preserves_congruence (dist_le_of_rare_residue_error p g.1) (dist_le_of_rare_residue_error p h.1) U) τ₁ (g • τ₂) = R U (h • τ₁) τ₂
  integral : ∀ U, PolynomialListBounds i U → ∀ e e', (n : prime_complex_subring p) ∣ ∑ k, ∑ k', m U k k' * β k e * β k' e'

structure Lift (i y N A r : ℕ) (b : Fin r → ℍ → ℂ) (β : Fin r → ℕ → prime_complex_subring p) (n : ℕ)
    (m : Sub p → Fin r → Fin r → prime_complex_subring p) (R : Sub p → ℍ → ℍ → ℂ) : Prop
    extends Core i N A r b β n m R where
  order : ∀ U τ₁ τ₂, PolynomialListBounds i U → ∃ μ : ℕ, valuation_pow_degree_le_of_total_degree_le (R U τ₁) τ₂ = μ ∧ N * lo y U τ₁ τ₂ ≤ 100 * μ ∧
    μ ≤ 100 * N * encard_ge_of_short_vector i y U τ₁ τ₂
  size : ∀ U τ₁ τ₂, PolynomialListBounds i U → log ‖R U τ₁ τ₂‖ ≤ 10 ^ 30 * N * (log⁺ ‖modular_discriminant τ₁‖ + log⁺ ‖modular_discriminant τ₂‖ + log p ^ 3)
end h_arg_3759

def witt_discriminant_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (i y : ℕ), 37 ≤ p → 1 ≤ y → y ≤ p ^ (4 - i) →
  ∃ N m₀ c F, 0 < N ∧ p ^ 2 ≤ m₀ ∧ ∀ U : Sub p, PolynomialListBounds i U → ResidueFourierExpansion i y N m₀ c F U
def dedekind_prime_ideal_condition_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (i y : ℕ), 37 ≤ p → 1 ≤ y → y ≤ p ^ (4 - i) →
  ∃ N A r b β n m R, Lift (p := p) i y N A r b β n m R

structure DifferentialGeneratingSystem where
  τ : ℍ
  u : ℂ
  scaled_ball_mean_le_integral : u ^ 6 = upper_half_plane_value τ

def DifferentialGeneratingSystem.c₄ (P : DifferentialGeneratingSystem) : ℂ := upper_half_plane_function P.τ / P.u ^ 2
def DifferentialGeneratingSystem.c₆ (P : DifferentialGeneratingSystem) : ℂ := upper_half_plane_function_1 P.τ / P.u ^ 3
def DifferentialGeneratingSystem.x (P : DifferentialGeneratingSystem) (N : ℕ) (a : Fin 2 → ZMod N) : ℂ := modular_torsion_value N a P.τ / P.u
def WithoutComplexMultiplication_1 (τ : ℍ) : Prop := ∀ X, PrescribedLocalFactors X τ τ → ∃ k : ℤ, X = k • 1
def satisfies_hypersurface_equations (X : matrix_degree_condition_1) : Prop := ∀ (k : ℤ) (Y : matrix_degree_condition_1), X = k • Y → IsUnit k
def Bou_100 (σ : ℂ ≃+* ℂ) (P P' : DifferentialGeneratingSystem) (N : ℕ) (M : residue_ring_mod_nat N) : Prop :=
  σ P.c₄ = P'.c₄ ∧ σ P.c₆ = P'.c₆ ∧ IsUnit M.det ∧ ∀ a, a ≠ 0 → σ (P.x N a) = P'.x N (M *ᵥ a)
def SquareCornerBounds (O : ValuationSubring ℂ) (N : ℕ) (P P' : DifferentialGeneratingSystem) : Prop :=
  P.c₄ - P'.c₄ ∈ O.nonunits ∧ P.c₆ - P'.c₆ ∈ O.nonunits ∧ ∀ a, a ≠ 0 → P.x N a - P'.x N a ∈ O.nonunits

def FilteredValuationUnit : Prop := ∀ (O : ValuationSubring ℂ) (N : ℕ) (P : DifferentialGeneratingSystem), 1 < N → (6 * N : ℂ)⁻¹ ∈ O → P.c₄ ∈ O →
  ∀ a, a ≠ 0 → P.x N a ∈ O ∧ ∀ a', a' ≠ 0 → P.x N a - P.x N a' ∈ O.nonunits → a = a' ∨ a = -a'
def Loc : Prop := ∀ (O : ValuationSubring ℂ) (p A : ℕ) [Fact p.Prime] (f : ℍ → ℂ), 37 ≤ p → (6 * p : ℂ)⁻¹ ∈ O →
  (∀ g : SL(2, ℤ), (dist_le_of_rare_residue_error p g.1 = 1 → ∀ τ, f (g • τ) = f τ) ∧
    ∃ β, (∀ e, β e ∈ O) ∧ has_fourier_expansion_2 p A (fun τ => f (g • τ)) β) →
  ∀ (P : DifferentialGeneratingSystem) (s : Finset DifferentialGeneratingSystem) (m : DifferentialGeneratingSystem → ℕ) (δ : DifferentialGeneratingSystem → ℂ) (μ : ℕ) (ρ : ℂ), P.c₄ ∈ O → P ∉ s →
  (∀ Q ∈ insert P s, WithoutComplexMultiplication_1 Q.τ) → Set.InjOn (fun Q : DifferentialGeneratingSystem => (Q.c₄, Q.c₆)) (insert P s : Finset DifferentialGeneratingSystem) →
  (∀ Q ∈ s, SquareCornerBounds O p Q P ∧ m Q ≤ valuation_pow_degree_le_of_total_degree_le f Q.τ ∧ δ Q ≠ 0 ∧ (Q.c₄ - P.c₄) / δ Q ∈ O ∧ (Q.c₆ - P.c₆) / δ Q ∈ O) →
  Tendsto (fun τ => f τ / (modular_discriminant τ - modular_discriminant P.τ) ^ μ) (𝓝[≠] P.τ) (𝓝 ρ) →
  ρ * (modular_discriminant P.τ * (modular_discriminant P.τ - 1728)) ^ μ / ∏ Q ∈ s, δ Q ^ m Q ∈ O

section Field
variable {L : Type} [Field L] [NumberField L]
def weighted_idempotent_presentation (w : HeightOneSpectrum (𝓞 L)) : ℤ := finite_place_order w (ringChar (𝓞 L ⧸ w.asIdeal) : L)
def paired_frame_bound_of_det (b : HeightOneSpectrum (𝓞 L) → ℝ) : ℝ := (∑ᶠ w, b w * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L
def cont_diff_and_polynomial_of_linear_generators (p : ℕ) (j : L) : ℝ := paired_frame_bound_of_det fun w => if finite_place_order w j < 0 ∧ finite_place_order w (6 * p : L) = 0 then weighted_idempotent_presentation w else 0
def preserves_valuation_subring (w : HeightOneSpectrum (𝓞 L)) (σ : L ≃ₐ[ℚ] L) : Prop :=
  ∀ x : L, w.valuation L x ≤ 1 → w.valuation L (σ x - x) < 1
variable (L) in
def field_height_constant : ℝ := log |(discr L : ℝ)| / finrank ℚ L
def congruent_at_prime (ι : L →+* ℂ) (w : HeightOneSpectrum (𝓞 L)) (k : ℕ) (z z' : ℂ) : Prop :=
  ∃ a, ι a = z - z' ∧ w.valuation L a ≤ WithZero.exp (-k : ℤ)
end Field

def rational_matrix_bound_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (i y : ℕ) (U : Sub p), 37 ≤ p → 1 ≤ y → y ≤ p ^ (4 - i) → PolynomialListBounds i U →
  ∀ (L : Type) [Field L] [NumberField L] (ι : L →+* ℂ) (τ : ℍ) (P : DifferentialGeneratingSystem) (j j' : L), ι j = modular_discriminant τ → ι j' = modular_discriminant P.τ →
  WithoutComplexMultiplication_1 τ → WithoutComplexMultiplication_1 P.τ → ∀ (s : HeightOneSpectrum (𝓞 L) → Finset DifferentialGeneratingSystem) (k : HeightOneSpectrum (𝓞 L) → DifferentialGeneratingSystem → ℕ),
  (∀ w, P ∉ s w ∧ Set.InjOn (fun Q : DifferentialGeneratingSystem => (Q.c₄, Q.c₆)) (insert P (s w) : Finset DifferentialGeneratingSystem) ∧ ∀ Q ∈ s w,
    finite_place_order w (6 * p : L) = 0 ∧ 0 ≤ finite_place_order w j ∧ 0 ≤ finite_place_order w j' ∧ 1 ≤ k w Q ∧ congruent_at_prime ι w (k w Q) Q.c₄ P.c₄ ∧
      congruent_at_prime ι w (k w Q) Q.c₆ P.c₆ ∧ ∀ a, a ≠ 0 → congruent_at_prime ι w 1 (Q.x p a) (P.x p a)) →
  paired_frame_bound_of_det (fun w => ∑ Q ∈ s w, lo y U τ Q.τ * k w Q) ≤
    10 ^ 40 * (1 + encard_ge_of_short_vector i y U τ P.τ) * (ht j + ht j' + log p ^ 3 + cont_diff_and_polynomial_of_linear_generators p j + cont_diff_and_polynomial_of_linear_generators p j')

def FilteredMatrixExpansion : Prop := ∀ (σ : ℂ ≃+* ℂ) (P : DifferentialGeneratingSystem), (∃ P' : DifferentialGeneratingSystem, σ P.c₄ = P'.c₄ ∧ σ P.c₆ = P'.c₆) ∧
  ∀ P' : DifferentialGeneratingSystem, WithoutComplexMultiplication_1 P.τ → σ P.c₄ = P'.c₄ → σ P.c₆ = P'.c₆ → WithoutComplexMultiplication_1 P'.τ ∧ ∀ (N : ℕ) [NeZero N], 1 < N →
    ∃ M, Bou_100 σ P P' N M ∧ σ (prime_complex_parameter N) = prime_complex_parameter N ^ M.det.val
def elliptic_descent_condition : Prop := ∀ (σ : ℂ ≃+* ℂ) (P Q P' Q' : DifferentialGeneratingSystem) (X : matrix_degree_condition_1), WithoutComplexMultiplication_1 P.τ → PrescribedLocalFactors X P.τ Q.τ →
  σ (modular_discriminant P.τ) = modular_discriminant P'.τ → σ (modular_discriminant Q.τ) = modular_discriminant Q'.τ → ∃ X', PrescribedLocalFactors X' P'.τ Q'.τ ∧ X'.det = X.det ∧
    (satisfies_hypersurface_equations X → satisfies_hypersurface_equations X') ∧ ∀ N M M', 1 < N → Bou_100 σ P P' N M → Bou_100 σ Q Q' N M' →
      dist_le_of_rare_residue_error N X' * M = M' * dist_le_of_rare_residue_error N X ∨ dist_le_of_rare_residue_error N X' * M = -(M' * dist_le_of_rare_residue_error N X)

def Ext : Prop := ∀ (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ),
  (∀ ι' : K →+* ℂ, ∃ σ : ℂ ≃+* ℂ, ∀ x, σ (ι x) = ι' x) ∧
    ∀ z, (∀ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι x) → σ z = z) → z ∈ ι.range

def preserves_edge_data {p : ℕ} (σ : ℂ ≃+* ℂ) (τ : ℍ) (φ : residue_ring_mod_nat p) : Prop :=
  ∃ (P P' : DifferentialGeneratingSystem) (M : residue_ring_mod_nat p) (c : ZMod p), P.τ = τ ∧ P'.τ = τ ∧ Bou_100 σ P P' p M ∧ M * φ = c • (φ * M)
structure ComplexityInterpretation {p : ℕ} {K : Type} [Field K] (ι : K →+* ℂ) (τ : ℍ) (φ : residue_ring_mod_nat p) : Prop where
  cm : WithoutComplexMultiplication_1 τ
  ne : φ ≠ 0
  tr : φ.trace = 0
  fix : ∀ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι x) → preserves_edge_data σ τ φ
def coefficient_bound_of_algebraic_independence (p : ℕ) (X : matrix_degree_condition_1) : ℕ := ordCompl[p] X.det.natAbs
def admissible_field_set (p : ℕ) (τ : ℍ) : Prop := ∀ (t : Fin 3 → ℍ) (X Y Z : matrix_degree_condition_1), (∀ k, ∃ σ : ℂ ≃+* ℂ, σ (modular_discriminant τ) = modular_discriminant (t k)) →
  satisfies_hypersurface_equations X → satisfies_hypersurface_equations Y → satisfies_hypersurface_equations Z → PrescribedLocalFactors X (t 0) (t 1) → PrescribedLocalFactors Y (t 1) (t 2) → PrescribedLocalFactors Z (t 0) (t 2) →
  Squarefree (coefficient_bound_of_algebraic_independence p X) ∧ coefficient_bound_of_algebraic_independence p Z * (coefficient_bound_of_algebraic_independence p X).gcd (coefficient_bound_of_algebraic_independence p Y) ^ 2 = coefficient_bound_of_algebraic_independence p X * coefficient_bound_of_algebraic_independence p Y

def valuation_tuple_compatibility : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) τ (φ : residue_ring_mod_nat p),
  37 ≤ p → ComplexityInterpretation ι τ φ → ∃ (τ' : ℍ) (φ' : residue_ring_mod_nat p), ComplexityInterpretation ι τ' φ' ∧ φ'.det = φ.det ∧ admissible_field_set p τ'
def dedekind_weierstrass_condition_5 : Prop := ∀ s : Finset ℕ, (∀ a ∈ s, Squarefree a ∧ ∀ b ∈ s, a * b / a.gcd b ^ 2 ∈ s) →
  ∑ a ∈ s, (a : ℝ) ^ (-1 / 4 : ℝ) ≤ exp (2 * (1 + log s.card) ^ (3 / 4 : ℝ))
def Dual : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) τ (φ : residue_ring_mod_nat p),
  37 ≤ p → ComplexityInterpretation ι τ φ → φ.det = 0 → admissible_field_set p τ → ∃ (τ' : ℍ) (φ' : residue_ring_mod_nat p) (X : matrix_degree_condition_1), ComplexityInterpretation ι τ' φ' ∧ φ'.det = 0 ∧
    admissible_field_set p τ' ∧ PrescribedLocalFactors X τ τ' ∧ X.det = p

def valuation_restriction_condition : Prop := ∀ (L K : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field K] [NumberField K] [Algebra K L]
  (b : HeightOneSpectrum (𝓞 L) → ℝ), b.support.Finite →
  (∀ w, weighted_idempotent_presentation w * (1 + Nat.log (ringChar (𝓞 L ⧸ w.asIdeal)) (finrank ℚ K)) ≤ b w ∨ ∃ t : L, w.valuation L t ≤ 1 ∧
    (∀ σ, preserves_valuation_subring w σ → σ t = t → ∀ x : K, σ (algebraMap K L x) = algebraMap K L x) ∧
    ∑ᶠ t' ∈ {t' | ∃ σ, preserves_valuation_subring w σ ∧ σ t = t'}, (finite_place_order w (t' - t) : ℝ) ≤ b w) → field_height_constant K ≤ paired_frame_bound_of_det b
def valuation_subring_index_condition : Prop := ∀ (L K : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field K] [NumberField K] [Algebra K L],
  {w : HeightOneSpectrum (𝓞 L) | ∃ σ, preserves_valuation_subring w σ ∧ σ ≠ 1}.Finite ∧
  paired_frame_bound_of_det (fun w : HeightOneSpectrum (𝓞 L) => if ∃ σ, preserves_valuation_subring w σ ∧ ∃ x : K, σ (algebraMap K L x) ≠ algebraMap K L x
    then weighted_idempotent_presentation w else 0) ≤ 2 * field_height_constant K
def weierstrass_reduction_condition_6 : Prop := ∀ (L : Type) [Field L] [NumberField L], (∀ w : HeightOneSpectrum (𝓞 L), 1 ≤ weighted_idempotent_presentation w ∧ weighted_idempotent_presentation w ≤ finrank ℚ L) ∧
  (∀ l : ℕ, l.Prime → paired_frame_bound_of_det (fun w : HeightOneSpectrum (𝓞 L) => if finite_place_order w (l : L) = 0 then 0 else weighted_idempotent_presentation w) = log l) ∧
  (∀ (K : Type) [Field K] [NumberField K] (f : K →+* L) (p : ℕ) (j : K), cont_diff_and_polynomial_of_linear_generators p (f j) = cont_diff_and_polynomial_of_linear_generators p j) ∧
  ∀ (ι : L →+* ℂ) (w : HeightOneSpectrum (𝓞 L)), ∃ O : ValuationSubring ℂ, ∀ x,
    (ι x ∈ O ↔ w.valuation L x ≤ 1) ∧ (ι x ∈ O.nonunits ↔ w.valuation L x < 1)
def projective_residue_value : Prop := ∀ l : ℕ, l.Prime → ∃ Ψ : MvPolynomial (Fin 2) ℤ, (∀ k, Ψ.degreeOf k ≤ l) ∧ Ψ.totalDegree < 2 * l ∧
  ∀ (τ : ℍ) (z : ℂ), ∏ B, (z - modular_discriminant (hecke_translate l B τ)) =
    (z - modular_discriminant τ ^ l) * (z ^ l - modular_discriminant τ) + l * MvPolynomial.aeval ![modular_discriminant τ, z] Ψ
def idempotent_transform_condition : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) τ (j : K), 37 ≤ p →
  ι j = modular_discriminant τ → (∀ φ : residue_ring_mod_nat p, ComplexityInterpretation ι τ φ → φ.det ≠ 0 → p * cont_diff_and_polynomial_of_linear_generators p j ≤ finrank ℚ K * ht j) ∧
    ∀ τ' (j' : K) (X : matrix_degree_condition_1), ι j' = modular_discriminant τ' → PrescribedLocalFactors X τ τ' → X.det = p → p * cont_diff_and_polynomial_of_linear_generators p j ≤ finrank ℚ K * (ht j + ht j')

def exists_integral_regular_representation {p : ℕ} (φ : residue_ring_mod_nat p) : ℝ := (p : ℝ) ^ (if φ.det = 0 then 1 / 4 else 1 / 2 : ℝ)
def weierstrass_integrality_condition_18 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) (P : DifferentialGeneratingSystem) (φ : residue_ring_mod_nat p)
  (j : K), 37 ≤ p → ι j = modular_discriminant P.τ → ComplexityInterpretation ι P.τ φ → admissible_field_set p P.τ → finrank ℚ K ≤ p →
  (∀ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι x) ↔ preserves_edge_data σ P.τ φ ∧ σ P.c₄ = P.c₄ ∧ σ P.c₆ = P.c₆) →
  field_height_constant K ≤ 10 ^ 50 * (finrank ℚ K / exists_integral_regular_representation φ + exp (2 * (1 + log p) ^ (3 / 4 : ℝ)) / p ^ (1 / 80 : ℝ)) *
    (ht j + log p ^ 3 + cont_diff_and_polynomial_of_linear_generators p j) + 10 * log p * (1 + cont_diff_and_polynomial_of_linear_generators p j)
def Moc_101 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) τ (φ : residue_ring_mod_nat p)
  (j : K), 37 ≤ p → ι j = modular_discriminant τ → ComplexityInterpretation ι τ φ → admissible_field_set p τ →
  exists_integral_regular_representation φ ^ 2 ≤ 10 ^ 50 * (finrank ℚ K + exists_integral_regular_representation φ * √(finrank ℚ K)) * (ht j + log p ^ 3 + cont_diff_and_polynomial_of_linear_generators p j) + 100 * field_height_constant K
def zmod_finset_condition : Prop := ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic] (p : ℕ)
  [Fact p.Prime], 37 ≤ p → GaloisImages_1.WithoutComplexMultiplication_1 W → (GaloisImages_1.ContainsSpecialLinear_1 W p → ¬(p : ℤ) ∣ discr F → GaloisImages_1.Full_1 W p) ∧
  (¬GaloisImages_1.ContainsSpecialLinear_1 W p ∨ GaloisImages_1.is_surjective_mod_prime W p → ∃ (K : Type) (_ : Field K) (_ : NumberField K) (ι : K →+* ℂ) (τ : ℍ) (φ : residue_ring_mod_nat p),
    finrank ℚ K ≤ 60 * finrank ℚ F ∧ ComplexityInterpretation ι τ φ ∧ (φ.det = 0 → GaloisImages_1.serre_uniformity_at_prime W p ∧ ¬GaloisImages_1.is_surjective_mod_prime W p))
def siegel_family_valued_extension_condition : Prop := weierstrass_reduction_condition_6 → Ext → FilteredMatrixExpansion → zmod_finset_condition → valuation_tuple_compatibility → Dual → idempotent_transform_condition → weierstrass_integrality_condition_18 → Moc_101 → GaloisImages_1.PolynomialProjectionFamily

end
end PrimeValuations
