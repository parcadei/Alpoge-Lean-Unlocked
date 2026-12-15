import P.HomogeneousEliminationData_M64548

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace F
section
variable {A : Type} (X : Set A) (𝓕 : Set (A → ℂ)) (is_subalgebra_orbit_image : Set A → Prop)
def Closed_1 (W : Set A) : Prop := ∃ T ⊆ 𝓕, W = {τ ∈ X | ∀ f ∈ T, f τ = 0}
def matrix_domain_condition (W : Set A) : Prop :=
  Closed_1 X 𝓕 W ∧ W.Nonempty ∧ ∀ Y Z, Closed_1 X 𝓕 Y → Closed_1 X 𝓕 Z → W ⊆ Y ∪ Z → W ⊆ Y ∨ W ⊆ Z
def exists_convex_interpolation_data (W : Set A) : Set ℕ :=
  {n | ∃ c : Fin (n + 1) → Set A, StrictMono c ∧ ∀ i, matrix_domain_condition X 𝓕 (c i) ∧ c i ⊆ W}
def dim (W : Set A) : ℕ := sSup (exists_convex_interpolation_data X 𝓕 W)
def local_derivation_defect (W : Set A) : ℤ := (sInf {n | ∃ S, is_subalgebra_orbit_image S ∧ W ⊆ S ∧ dim X 𝓕 S = n} : ℕ) - (dim X 𝓕 W : ℤ)
def domain_pair_condition (V W : Set A) : Prop := matrix_domain_condition X 𝓕 W ∧ W ⊆ V ∧
  ∀ W', matrix_domain_condition X 𝓕 W' → W ⊂ W' → W' ⊆ V → local_derivation_defect X 𝓕 is_subalgebra_orbit_image W < local_derivation_defect X 𝓕 is_subalgebra_orbit_image W'
def coordinate_triple_condition (S V W : Set A) : Prop :=
  ∃ T, is_subalgebra_orbit_image T ∧ T ⊆ S ∧ Maximal (fun Y => matrix_domain_condition X 𝓕 Y ∧ Y ⊆ V ∩ T) W ∧
    dim X 𝓕 V + dim X 𝓕 T < dim X 𝓕 W + dim X 𝓕 S
def witt_lift_matrix_differential_condition : Prop := ∀ V, matrix_domain_condition X 𝓕 V → {W | domain_pair_condition X 𝓕 is_subalgebra_orbit_image V W}.Finite
def matrix_differential_condition_5 : Prop :=
  ∀ S V, is_subalgebra_orbit_image S → matrix_domain_condition X 𝓕 V → V ⊆ S → ∃ 𝒬 : Set (Set A), 𝒬.Finite ∧
    (∀ Q ∈ 𝒬, coordinate_triple_condition X 𝓕 is_subalgebra_orbit_image S V Q) ∧ ∀ W, coordinate_triple_condition X 𝓕 is_subalgebra_orbit_image S V W → ∃ Q ∈ 𝒬, W ⊆ Q
def zilber_pink_height_bound_2 : Prop := (∀ S, is_subalgebra_orbit_image S → matrix_domain_condition X 𝓕 S) ∧
  ∀ W, matrix_domain_condition X 𝓕 W → ∃ S, IsLeast {S | is_subalgebra_orbit_image S ∧ W ⊆ S} S
structure NoetherianHeightHypotheses : Prop where
  empty : Closed_1 X 𝓕 ∅
  union : ∀ Y Z, Closed_1 X 𝓕 Y → Closed_1 X 𝓕 Z → Closed_1 X 𝓕 (Y ∪ Z)
  wf : ∀ 𝒞 : Set (Set A), 𝒞.Nonempty → (∀ Y ∈ 𝒞, Closed_1 X 𝓕 Y) → ∃ Y, Minimal (· ∈ 𝒞) Y
  bdd : BddAbove (exists_convex_interpolation_data X 𝓕 X)
structure SubspaceCorrespondence (R : A → A → Prop) : Prop where
  mem : ∀ τ τ', R τ τ' → τ ∈ X ∧ τ' ∈ X
  left : ∀ τ ∈ X, ∃ τ', R τ τ'
  right : ∀ τ' ∈ X, ∃ τ, R τ τ'
  fwd : ∀ f ∈ 𝓕, ∃ f' ∈ 𝓕, ∀ τ τ', R τ τ' → (f τ = 0 ↔ f' τ' = 0)
  bwd : ∀ f' ∈ 𝓕, ∃ f ∈ 𝓕, ∀ τ τ', R τ τ' → (f τ = 0 ↔ f' τ' = 0)
def prime_degree_bounds_map_cast_int_matrix (R : A → A → Prop) (W : Set A) : Set A := {τ' | ∃ τ ∈ W, R τ τ'}
def exists_nsmul_mem_lattice_span {G : Type} [Group G] (a : G → A → A) (Γ : Subgroup G) (W : Set A) : Set A :=
  {τ | ∃ γ ∈ Γ, ∃ τ' ∈ W, τ = a γ τ'}
end

section
variable {A κ : Type} (X : Set A) (θ : A → κ → ℂ)
def complex_point_set (K : Set ℂ) : Set (A → ℂ) :=
  {f | ∃ (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k ∧ (∀ m, P.coeff m ∈ K) ∧ f = fun τ => eval (θ τ) P}
abbrev exists_valuation_comparison_family : Set (A → ℂ) := complex_point_set θ Set.univ
structure ProjectiveImageCriterion (𝒯 : Finset (Finset κ)) : Prop where
  ne : ∀ τ ∈ X, θ τ ≠ 0
  exists_bounded_eliminant_of_invariant_family : ∀ τ ∈ X, ∃ T ∈ 𝒯, ∏ i ∈ T, θ τ i ≠ 0
  image : ∀ x : κ → ℂ, x ≠ 0 → (∃ T ∈ 𝒯, ∏ i ∈ T, x i ≠ 0) →
    (∀ (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k → (∀ τ ∈ X, eval (θ τ) P = 0) → eval x P = 0) →
      ∃ τ ∈ X, HomogeneousEliminationData (θ τ) x
def exists_intermediate_field_with_indep_generators (c₀ : κ) (τ : A) (c : κ) : ℂ := θ τ c / θ τ c₀
def vanishing_of_homogeneous_saturation (c₀ : κ) (W : Set A) : Ideal (MvPolynomial κ ℂ) := vanishingIdeal ℂ (exists_intermediate_field_with_indep_generators θ c₀ '' {τ ∈ W | θ τ c₀ ≠ 0})
def exists_homogenization (P : Ideal (MvPolynomial κ ℂ)) : Set A :=
  {τ ∈ X | ∀ Q ∈ P, ∀ k, Q.IsHomogeneous k → eval (θ τ) Q = 0}
def exists_column_choice_for_det_product (K : Set ℂ) (p : A) : Set A := {τ ∈ X | ∀ f ∈ complex_point_set θ K, f p = 0 → f τ = 0}
def ideal_locus_condition (K : Set ℂ) (W : Set A) : Prop := ∀ (k : ℕ) (P : MvPolynomial κ ℂ), P.IsHomogeneous k →
  (∀ τ ∈ W, eval (θ τ) P = 0) → P ∈ Submodule.span ℂ
    {Q : MvPolynomial κ ℂ | Q.IsHomogeneous k ∧ (∀ m, Q.coeff m ∈ K) ∧ ∀ τ ∈ W, eval (θ τ) Q = 0}
def FilteredMatrixExpansion (σ : ℂ ≃+* ℂ) (p p' : A) : Prop := p ∈ X ∧ p' ∈ X ∧ HomogeneousEliminationData (fun i => σ (θ p i)) (θ p')
def theta_locus_at (sp : A → Set A) (V : Set A) (p : A) : Prop := ∃ W, matrix_domain_condition X (exists_valuation_comparison_family θ) W ∧ p ∈ W ∧ W ⊆ V ∧
  1 ≤ dim X (exists_valuation_comparison_family θ) W ∧ ∀ τ ∈ W, dim X (exists_valuation_comparison_family θ) (sp τ) ≤ dim X (exists_valuation_comparison_family θ) (sp p) + dim X (exists_valuation_comparison_family θ) W
end
def Alg_100 : Subfield ℂ := (algebraicClosure ℚ ℂ).toSubfield
def complex_polynomial_ideal_degree_condition {κ : Type} (E : Subfield ℂ) (d : ℕ) (x : κ → ℂ) : Prop :=
  ∃ L : IntermediateField E ℂ, FiniteDimensional E L ∧ Module.finrank E L ≤ d ∧ ∀ c₀ c, x c / x c₀ ∈ L
def ideal_coordinate_condition_1 {κ : Type} {r : ℕ} (P : Ideal (MvPolynomial κ ℂ)) (j : Fin r → κ) : Prop :=
  ∀ R : MvPolynomial (Fin r) ℂ, rename j R ∈ P → R = 0
def exists_primitive_element_over_basis {κ : Type} (P : Ideal (MvPolynomial κ ℂ)) : ℕ := sSup {r | ∃ j : Fin r → κ, ideal_coordinate_condition_1 P j}
def polynomial_relation_ideal {κ : Type} (K : Set ℂ) (x : κ → ℂ) : Ideal (MvPolynomial κ ℂ) :=
  Ideal.span {P | (∀ m, P.coeff m ∈ K) ∧ eval x P = 0}
section
variable {A κ : Type} (X : Set A) (θ : A → κ → ℂ) (is_subalgebra_orbit_image : Set A → Prop) (sp : A → Set A) (BoundedCoefficientFamily : Set A → ℕ → Prop)
structure Spec (ζ : ℂ) : Prop where
  top : is_subalgebra_orbit_image X
  sub : ∀ S, is_subalgebra_orbit_image S → matrix_domain_condition X (exists_valuation_comparison_family θ) S ∧ ideal_locus_condition θ Alg_100 S
  least : ∀ p ∈ X, IsLeast {S | is_subalgebra_orbit_image S ∧ p ∈ S} (sp p)
  exists_independent_descent : ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ p ∈ X, ∃ p', FilteredMatrixExpansion X θ σ p p' ∧ dim X (exists_valuation_comparison_family θ) (sp p') = dim X (exists_valuation_comparison_family θ) (sp p)
  fin : ∀ N, {S | is_subalgebra_orbit_image S ∧ BoundedCoefficientFamily S N}.Finite
def height_subfield_condition (E : Subfield ℂ) : Prop :=
  ∃ c k : ℕ, ∀ d : ℕ, ∀ p ∈ X, complex_polynomial_ideal_degree_condition E d (θ p) → ∃ N ≤ c * d ^ k, BoundedCoefficientFamily (sp p) N
def DistinctProjectiveOrbit : Prop := ∀ V, Closed_1 X (exists_valuation_comparison_family θ) V → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (r T : ℕ) (S : Finset A), 1 ≤ T →
  (∀ p ∈ S, p ∈ V ∧ dim X (exists_valuation_comparison_family θ) (sp p) = r ∧ ∃ N ≤ T, BoundedCoefficientFamily (sp p) N) →
  (∀ p ∈ S, ∀ q ∈ S, HomogeneousEliminationData (θ p) (θ q) → p = q) → C * (T : ℝ) ^ ε < S.card → ∃ p ∈ S, theta_locus_at X θ sp V p
end

theorem mollified_local_test_estimate (𝓕 : Set (WittCoordinateLift g → ℂ)) : SiegelGeometry.Closed_1 𝓕 = Closed_1 (exi_130 g) 𝓕 := rfl
theorem matrix_domain_transport (𝓕 : Set (WittCoordinateLift g → ℂ)) : SiegelGeometry.matrix_domain_condition 𝓕 = matrix_domain_condition (exi_130 g) 𝓕 := rfl
theorem interpolation_data_map (𝓕 : Set (WittCoordinateLift g → ℂ)) : SiegelGeometry.exists_convex_interpolation_data 𝓕 = exists_convex_interpolation_data (exi_130 g) 𝓕 := rfl
theorem trdeg_quotient_of_ker_aeval (𝓕 : Set (WittCoordinateLift g → ℂ)) : SiegelGeometry.dim 𝓕 = dim (exi_130 g) 𝓕 := rfl
theorem cone_polynomial_dyadic_condition (𝓕 : Set (WittCoordinateLift g → ℂ)) (Γ : Subgroup (GermExpressionBound g)) :
    SiegelGeometry.witt_lift_matrix_differential_condition 𝓕 Γ = witt_lift_matrix_differential_condition (exi_130 g) 𝓕 (dyadic_derivation_condition Γ) := rfl
theorem cone_polynomial_family_condition (𝓕 : Set (WittCoordinateLift g → ℂ)) (Γ : Subgroup (GermExpressionBound g)) :
    SiegelGeometry.matrix_differential_condition_5 𝓕 Γ = matrix_differential_condition_5 (exi_130 g) 𝓕 (dyadic_derivation_condition Γ) := rfl
theorem valuation_family_transport (M : ℕ) : (level_function_space M : Set (WittCoordinateLift g → ℂ)) = exists_valuation_comparison_family (number_field_evaluation_estimate M) := rfl
theorem saturation_eq_self_iff (Γ : Subgroup (GermExpressionBound g)) : mem_of_iterate_smul_relation Γ = exists_nsmul_mem_lattice_span (fun γ : GermExpressionBound g => arithmeticAction_1 γ.1) Γ := rfl
theorem ideal_degree_condition_transport (E : Subfield ℂ) (M d : ℕ) (τ : WittCoordinateLift g) : SiegelGeometry.complex_polynomial_ideal_degree_condition E M d τ = complex_polynomial_ideal_degree_condition E d (number_field_evaluation_estimate M τ) := rfl

def special_locus_height_condition : Prop := ∀ (B R : Type) [CommRing B] [CommRing R] [IsDomain R] [Algebra B R] [Algebra.FiniteType B R],
  Function.Injective (algebraMap B R) → ∀ h : R, h ≠ 0 → ∃ D : B, D ≠ 0 ∧
    ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (φ : B →+* Ω), φ D ≠ 0 →
      ∃ ψ : R →+* Ω, ψ h ≠ 0 ∧ ∀ b, ψ (algebraMap B R b) = φ b
def coordinate_field : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)), P.IsPrime →
  (∀ r, r ≤ exists_primitive_element_over_basis P ↔ ∃ j : Fin r → κ, ideal_coordinate_condition_1 P j) ∧ exists_primitive_element_over_basis P ≤ Fintype.card κ ∧
  (∀ P', P'.IsPrime → P < P' → exists_primitive_element_over_basis P' < exists_primitive_element_over_basis P) ∧
  ∀ h ∉ P, ∀ r, exists_primitive_element_over_basis P = r + 1 → ∃ P', P'.IsPrime ∧ P < P' ∧ h ∉ P' ∧ exists_primitive_element_over_basis P' = r
def scaled_corrections_mem_valuation_subring : Prop := ∀ (κ : Type) [Fintype κ] (K : Subfield ℂ) (x : κ → ℂ),
  (IsAlgClosed K → (polynomial_relation_ideal K x).IsPrime) ∧
  (∀ Q ∈ polynomial_relation_ideal K x, ∀ k, Q.IsHomogeneous k → Q ∈ Submodule.span ℂ
    {P : MvPolynomial κ ℂ | P.IsHomogeneous k ∧ (∀ m, P.coeff m ∈ K) ∧ eval x P = 0}) ∧
  ∀ (r : ℕ) (j : Fin r → κ), ideal_coordinate_condition_1 (polynomial_relation_ideal K x) j ↔ AlgebraicIndependent K (x ∘ j)
def zilber_pink_height_bound_13 : Prop := ∀ L : Subfield ℂ, Countable L →
  (∀ ι : L →+* ℂ, ∃ σ : ℂ ≃+* ℂ, ∀ y : L, σ y = ι y) ∧ ∀ r : ℕ, ∃ t : Fin r → ℂ, AlgebraicIndependent L t
def complex_automorphism_orbit_laws : Prop := ∀ E : Subfield ℂ, Countable E →
  (∀ (r : ℕ) (b t : Fin r → ℂ), AlgebraicIndependent E b → AlgebraicIndependent E t →
    ∃ σ : ℂ ≃+* ℂ, (∀ y ∈ E, σ y = y) ∧ ∀ i, σ (b i) = t i) ∧
  (∀ x : ℂ, {y | ∃ σ : ℂ ≃+* ℂ, (∀ e ∈ E, σ e = e) ∧ y = σ x}.Countable → IsAlgebraic E x) ∧
  ∀ (κ : Type) [Fintype κ] (x : κ → ℂ), x ≠ 0 → (∀ c₀ c, IsAlgebraic E (x c / x c₀)) →
    ∃ (d : ℕ) (σ : Fin d → ℂ ≃+* ℂ), (∀ i, ∀ y ∈ E, σ i y = y) ∧ (∀ i, complex_polynomial_ideal_degree_condition E d fun c => σ i (x c)) ∧
      complex_polynomial_ideal_degree_condition E d x ∧ ∀ i i', HomogeneousEliminationData (fun c => σ i (x c)) (fun c => σ i' (x c)) → i = i'
def frame_zilber_pink_height_bound : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)) (K : Set ℂ), P.IsPrime → K.Countable →
  ∃ x ∈ zeroLocus ℂ P, ∀ Q : MvPolynomial κ ℂ, (∀ m, Q.coeff m ∈ K) → eval x Q = 0 → Q ∈ P
def zilber_pink_height_bound : Prop := ∀ s : Finset ℂ, ∃ e : ℕ, ∀ (κ : Type) [Fintype κ] (x : κ → ℂ) (c₀ : κ) (d : ℕ)
  (G : MvPolynomial κ ℂ), x c₀ = 1 → complex_polynomial_ideal_degree_condition (Subfield.closure (s : Set ℂ)) d x → (∀ m, G.coeff m ∈ Alg_100) →
    eval x G ≠ 0 → ∃ x' ∈ zeroLocus ℂ (polynomial_relation_ideal Alg_100 x), eval x' G ≠ 0 ∧ complex_polynomial_ideal_degree_condition ⊥ (e * d) x'

def exists_symplectic_action_with_shift : Prop := ∀ (A : Type) (X : Set A) (𝓕 : Set (A → ℂ)), NoetherianHeightHypotheses X 𝓕 →
  (∀ Y Z, Closed_1 X 𝓕 Y → Closed_1 X 𝓕 Z → Closed_1 X 𝓕 (Y ∩ Z)) ∧
  (∀ W, Closed_1 X 𝓕 W → {Y | Maximal (fun Y => matrix_domain_condition X 𝓕 Y ∧ Y ⊆ W) Y}.Finite ∧
    W = ⋃₀ {Y | Maximal (fun Y => matrix_domain_condition X 𝓕 Y ∧ Y ⊆ W) Y}) ∧
  (∀ 𝒞 : Set (Set A), 𝒞.Finite → (∀ Y ∈ 𝒞, Closed_1 X 𝓕 Y) → Closed_1 X 𝓕 (⋃₀ 𝒞) ∧
    ∀ W, matrix_domain_condition X 𝓕 W → W ⊆ ⋃₀ 𝒞 → ∃ Y ∈ 𝒞, W ⊆ Y) ∧
  (∀ W W', W ⊆ W' → dim X 𝓕 W ≤ dim X 𝓕 W') ∧
  ∀ W, matrix_domain_condition X 𝓕 W → IsGreatest (exists_convex_interpolation_data X 𝓕 W) (dim X 𝓕 W) ∧
    ∀ W', matrix_domain_condition X 𝓕 W' → W ⊂ W' → dim X 𝓕 W < dim X 𝓕 W'
def complex_binary_matrix : Prop := ∀ (A : Type) (X : Set A) (𝓕 : Set (A → ℂ)) (is_subalgebra_orbit_image : Set A → Prop),
  NoetherianHeightHypotheses X 𝓕 → zilber_pink_height_bound_2 X 𝓕 is_subalgebra_orbit_image → witt_lift_matrix_differential_condition X 𝓕 is_subalgebra_orbit_image → matrix_differential_condition_5 X 𝓕 is_subalgebra_orbit_image
def monomial_parameter_count_condition : Prop := ∀ (A : Type) (X : Set A) (𝓕 : Set (A → ℂ)) (R : A → A → Prop), SubspaceCorrespondence X 𝓕 R →
  SubspaceCorrespondence X 𝓕 (flip R) ∧ ∀ W, Closed_1 X 𝓕 W → Closed_1 X 𝓕 (prime_degree_bounds_map_cast_int_matrix R W) ∧ (∀ τ τ', R τ τ' → (τ ∈ W ↔ τ' ∈ prime_degree_bounds_map_cast_int_matrix R W)) ∧
    prime_degree_bounds_map_cast_int_matrix (flip R) (prime_degree_bounds_map_cast_int_matrix R W) = W ∧ (matrix_domain_condition X 𝓕 W → matrix_domain_condition X 𝓕 (prime_degree_bounds_map_cast_int_matrix R W)) ∧
    exists_convex_interpolation_data X 𝓕 (prime_degree_bounds_map_cast_int_matrix R W) = exists_convex_interpolation_data X 𝓕 W
def zilber_pink_height_bound_8 : Prop := ∀ (A G : Type) [Group G] (a : G → A → A) (Γ : Subgroup G) (X : Set A) (𝓕 𝓕' : Set (A → ℂ))
  (is_subalgebra_orbit_image h_arg_2979 : Set A → Prop), NoetherianHeightHypotheses X 𝓕 →
  (∀ τ ∈ X, a 1 τ = τ ∧ ∀ γ ∈ Γ, a γ τ ∈ X ∧ ∀ δ ∈ Γ, a (δ * γ) τ = a δ (a γ τ)) →
  (∀ W, Closed_1 X 𝓕 W → {Y | ∃ γ ∈ Γ, Y = a γ '' W}.Finite ∧ ∀ γ ∈ Γ, Closed_1 X 𝓕 (a γ '' W)) →
  (∀ W, Closed_1 X 𝓕' W ↔ Closed_1 X 𝓕 W ∧ exists_nsmul_mem_lattice_span a Γ W = W) →
  (∀ S, is_subalgebra_orbit_image S → ∀ γ ∈ Γ, is_subalgebra_orbit_image (a γ '' S)) → (∀ S', h_arg_2979 S' ↔ ∃ S, is_subalgebra_orbit_image S ∧ S' = exists_nsmul_mem_lattice_span a Γ S) → zilber_pink_height_bound_2 X 𝓕 is_subalgebra_orbit_image →
  NoetherianHeightHypotheses X 𝓕' ∧ (∀ W, matrix_domain_condition X 𝓕 W → matrix_domain_condition X 𝓕' (exists_nsmul_mem_lattice_span a Γ W)) ∧ exists_convex_interpolation_data X 𝓕' X = exists_convex_interpolation_data X 𝓕 X ∧
    zilber_pink_height_bound_2 X 𝓕' h_arg_2979 ∧ (witt_lift_matrix_differential_condition X 𝓕 is_subalgebra_orbit_image → witt_lift_matrix_differential_condition X 𝓕' h_arg_2979)

def projective_image_homogenization_principle : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯, ProjectiveImageCriterion X θ 𝒯 →
  (∀ Y ⊆ X, Y.Nonempty → (∀ f ∈ exists_valuation_comparison_family θ, ∀ f' ∈ exists_valuation_comparison_family θ, (∀ τ ∈ Y, f τ * f' τ = 0) →
      (∀ τ ∈ Y, f τ = 0) ∨ ∀ τ ∈ Y, f' τ = 0) →
    matrix_domain_condition X (exists_valuation_comparison_family θ) {τ ∈ X | ∀ f ∈ exists_valuation_comparison_family θ, (∀ y ∈ Y, f y = 0) → f τ = 0}) ∧ ∀ c₀,
  (∀ W, matrix_domain_condition X (exists_valuation_comparison_family θ) W → (∃ τ ∈ W, θ τ c₀ ≠ 0) → (vanishing_of_homogeneous_saturation θ c₀ W).IsPrime ∧ exists_homogenization X θ (vanishing_of_homogeneous_saturation θ c₀ W) = W ∧
    ∃ T ∈ 𝒯, ∏ i ∈ T, MvPolynomial.X i ∉ vanishing_of_homogeneous_saturation θ c₀ W) ∧
  ∀ P : Ideal (MvPolynomial κ ℂ), vanishing_of_homogeneous_saturation θ c₀ X ≤ P →
    (∀ x ∈ zeroLocus ℂ P, (∃ T ∈ 𝒯, ∏ i ∈ T, x i ≠ 0) → ∃ τ ∈ exists_homogenization X θ P, θ τ c₀ ≠ 0 ∧ exists_intermediate_field_with_indep_generators θ c₀ τ = x) ∧
    (P.IsPrime → (∃ T ∈ 𝒯, ∏ i ∈ T, MvPolynomial.X i ∉ P) →
      matrix_domain_condition X (exists_valuation_comparison_family θ) (exists_homogenization X θ P) ∧ vanishing_of_homogeneous_saturation θ c₀ (exists_homogenization X θ P) = P)
def zilber_pink_height_conjecture : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯, ProjectiveImageCriterion X θ 𝒯 → NoetherianHeightHypotheses X (exists_valuation_comparison_family θ) ∧
  ∀ W c₀, matrix_domain_condition X (exists_valuation_comparison_family θ) W → (∃ τ ∈ W, θ τ c₀ ≠ 0) → dim X (exists_valuation_comparison_family θ) W = exists_primitive_element_over_basis (vanishing_of_homogeneous_saturation θ c₀ W)
def prime_level_subgroup_1 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ),
  (∀ W, Closed_1 X (exists_valuation_comparison_family θ) W → (∃ s : Finset ℂ, Closed_1 X (complex_point_set θ (Subfield.closure (s : Set ℂ))) W) ∧
    (∀ K, ideal_locus_condition θ K W → Closed_1 X (complex_point_set θ K) W) ∧
    ∀ E : Finset A, (∀ τ ∈ E, τ ∈ X ∧ τ ∉ W) → ∃ f ∈ exists_valuation_comparison_family θ, (∀ τ ∈ W, f τ = 0) ∧ ∀ τ ∈ E, f τ ≠ 0) ∧
  ∀ (K : Subfield ℂ) (W Y : Set A), Y ⊆ W → (∀ τ ∈ Y, θ τ ≠ 0 ∧ ∀ c₀ c, exists_intermediate_field_with_indep_generators θ c₀ τ c ∈ K) →
    (∀ f ∈ exists_valuation_comparison_family θ, (∀ τ ∈ Y, f τ = 0) → ∀ τ ∈ W, f τ = 0) → ideal_locus_condition θ K W
def BinaryPolynomial_1 : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯, ProjectiveImageCriterion X θ 𝒯 →
  (∀ (W : Set A) (K : Set ℂ), matrix_domain_condition X (exists_valuation_comparison_family θ) W → K.Countable → ∃ p ∈ W, W ⊆ exists_column_choice_for_det_product X θ K p) ∧
  (ideal_locus_condition θ Alg_100 X → ∀ K : Subfield ℂ, IsAlgClosed K → ∀ p ∈ X, matrix_domain_condition X (exists_valuation_comparison_family θ) (exists_column_choice_for_det_product X θ K p) ∧
    ∀ c₀, θ p c₀ ≠ 0 → vanishing_of_homogeneous_saturation θ c₀ (exists_column_choice_for_det_product X θ K p) = polynomial_relation_ideal K (exists_intermediate_field_with_indep_generators θ c₀ p) ∧
      ∀ r, r ≤ dim X (exists_valuation_comparison_family θ) (exists_column_choice_for_det_product X θ K p) ↔ ∃ j : Fin r → κ, AlgebraicIndependent K (exists_intermediate_field_with_indep_generators θ c₀ p ∘ j))
def finite_place_chordal_distance_properties : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 is_subalgebra_orbit_image sp BoundedCoefficientFamily ζ,
  ProjectiveImageCriterion X θ 𝒯 → Spec X θ is_subalgebra_orbit_image sp BoundedCoefficientFamily ζ → zilber_pink_height_bound_2 X (exists_valuation_comparison_family θ) is_subalgebra_orbit_image ∧
  (∀ K : Subfield ℂ, IsAlgClosed K → ∀ p ∈ X, exists_column_choice_for_det_product X θ K p ⊆ sp p ∧ ∀ W, p ∈ W → W ⊆ exists_column_choice_for_det_product X θ K p →
    local_derivation_defect X (exists_valuation_comparison_family θ) is_subalgebra_orbit_image W = dim X (exists_valuation_comparison_family θ) (sp p) - dim X (exists_valuation_comparison_family θ) W) ∧
  ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → SubspaceCorrespondence X (exists_valuation_comparison_family θ) (FilteredMatrixExpansion X θ σ) ∧ ∀ p p', FilteredMatrixExpansion X θ σ p p' →
    dim X (exists_valuation_comparison_family θ) (sp p') = dim X (exists_valuation_comparison_family θ) (sp p) ∧ ∀ K : Set ℂ, (∀ y ∈ K, σ y = y) →
      exists_column_choice_for_det_product X θ K p' = exists_column_choice_for_det_product X θ K p ∧ ∀ V, Closed_1 X (complex_point_set θ K) V →
        (p ∈ V ↔ p' ∈ V) ∧ (theta_locus_at X θ sp V p' → theta_locus_at X θ sp V p)
def height_condition_finitely_generated_subfield : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 is_subalgebra_orbit_image sp BoundedCoefficientFamily ζ,
  ProjectiveImageCriterion X θ 𝒯 → Spec X θ is_subalgebra_orbit_image sp BoundedCoefficientFamily ζ → height_subfield_condition X θ sp BoundedCoefficientFamily ⊥ →
    ∀ s : Finset ℂ, height_subfield_condition X θ sp BoundedCoefficientFamily (Subfield.closure (s : Set ℂ))
def exists_embedding_of_dvd_discr : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 is_subalgebra_orbit_image sp BoundedCoefficientFamily ζ,
  ProjectiveImageCriterion X θ 𝒯 → Spec X θ is_subalgebra_orbit_image sp BoundedCoefficientFamily ζ → DistinctProjectiveOrbit X θ sp BoundedCoefficientFamily → ∀ E : Subfield ℂ, Countable E → ζ ∈ E →
  height_subfield_condition X θ sp BoundedCoefficientFamily E → ∀ V, Closed_1 X (complex_point_set θ E) V →
    {S | ∃ p ∈ V, (∀ c₀ c, IsAlgebraic E (exists_intermediate_field_with_indep_generators θ c₀ p c)) ∧ ¬ theta_locus_at X θ sp V p ∧ S = sp p}.Finite
def is_admissible_complex_tuple : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 is_subalgebra_orbit_image sp BoundedCoefficientFamily ζ,
  ProjectiveImageCriterion X θ 𝒯 → Spec X θ is_subalgebra_orbit_image sp BoundedCoefficientFamily ζ → ∀ K : Subfield ℂ, Countable K → IsAlgClosed K →
  ∀ V, Closed_1 X (complex_point_set θ K) V → ∀ p ∈ X, domain_pair_condition X (exists_valuation_comparison_family θ) is_subalgebra_orbit_image V (exists_column_choice_for_det_product X θ K p) →
  ∀ (c₀ : κ) (j : Fin (dim X (exists_valuation_comparison_family θ) (exists_column_choice_for_det_product X θ K p)) → κ), θ p c₀ ≠ 0 → AlgebraicIndependent K (exists_intermediate_field_with_indep_generators θ c₀ p ∘ j) →
    ¬ theta_locus_at X θ sp {τ ∈ V | ∀ i, θ τ (j i) = exists_intermediate_field_with_indep_generators θ c₀ p (j i) * θ τ c₀} p
def zilber_pink_height_condition : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 is_subalgebra_orbit_image sp BoundedCoefficientFamily ζ,
  ProjectiveImageCriterion X θ 𝒯 → Spec X θ is_subalgebra_orbit_image sp BoundedCoefficientFamily ζ → height_subfield_condition X θ sp BoundedCoefficientFamily ⊥ → DistinctProjectiveOrbit X θ sp BoundedCoefficientFamily → witt_lift_matrix_differential_condition X (exists_valuation_comparison_family θ) is_subalgebra_orbit_image
end F

end SiegelGeometry
