import P.ConjugateProjectorIntertwining_M95955

set_option autoImplicit false
noncomputable section
namespace finite_scale_index
open Matrix

variable {n : ℕ} (L : IntegralLieBracket n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

def exists_polynomial_nonzero_on_subset : Prop :=
  ∀ V S, matrix_domain_condition L J₀ Γ V → IsLeast {S | dyadic_derivation_condition L J₀ Γ S ∧ V ⊆ S} S → ∃ W, Closed_1 L J₀ Γ W ∧ ¬ V ⊆ W ∧
    ∀ T, dyadic_derivation_condition L J₀ Γ T → T ⊆ S → dim L J₀ Γ V + dim L J₀ Γ T < dim L J₀ Γ S → V ∩ T ⊆ W

def dim_one_orbit_and_subgroup_growth : Prop :=
  ∀ V S, matrix_domain_condition L J₀ Γ V → dim L J₀ Γ V = 1 → IsLeast {S | dyadic_derivation_condition L J₀ Γ S ∧ V ⊆ S} S →
    ∃ F : Set (Fin n → ℝ), F.Finite ∧ ∀ T, dyadic_derivation_condition L J₀ Γ T → T ⊆ S → dim L J₀ Γ T + 2 ≤ dim L J₀ Γ S →
      ∀ J ∈ V ∩ T, ∃ γ ∈ Γ, arithmeticAction_1 γ J ∈ F

def PolynomialTraceRealization (U : Submodule ℚ (Fin n → ℚ)) (J : Fin n → ℝ) : Prop :=
  (∀ x ∈ U, ∀ y ∈ U, ad L ℚ x *ᵥ y ∈ U) ∧ J ∈ real_span_of_rational_subspace U

section
variable {m : ℕ} (L' : IntegralLieBracket m)

def rational_subspace_matrix_condition (U : Submodule ℚ (Fin m → ℚ)) (φ : Matrix (Fin n) (Fin m) ℚ) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, φ *ᵥ (ad L' ℚ x *ᵥ y) = ad L ℚ (φ *ᵥ x) *ᵥ (φ *ᵥ y)

def exists_pullback_evaluation (P : Fin m → ℝ) : Set (Fin n → ℝ) :=
  {J | ∃ U φ, PolynomialTraceRealization L' U P ∧ rational_subspace_matrix_condition L L' U φ ∧ J = φ.map (Rat.cast : ℚ → ℝ) *ᵥ P}

def parameter_fiber (P : Fin m → ℝ) : Set (Fin n → ℝ) :=
  {J | ∃ G : Submodule ℚ ((Fin m → ℚ) × (Fin n → ℚ)),
    (∀ x ∈ G, ∀ y ∈ G, (ad L' ℚ x.1 *ᵥ y.1, ad L ℚ x.2 *ᵥ y.2) ∈ G) ∧
    (P, J) ∈ Submodule.span ℝ {z | ∃ x ∈ G, z = (fun i => (x.1 i : ℝ), fun i => (x.2 i : ℝ))} ∧
    ∀ b, (0, b) ∈ G → (ad L ℝ J *ᵥ fun i => (b i : ℝ)) = 0}
end

def point_set_relation (A V : Set (Fin n → ℝ)) : Prop := ∀ W, Closed_1 L J₀ Γ W → A ∩ V ⊆ W → V ⊆ W

def zilber_pink_conjecture : Prop :=
  ∀ (m : ℕ) (L' : IntegralLieBracket m), ∀ P ∈ homogeneous_system_of_integral_extension L', ∀ V, matrix_domain_condition L J₀ Γ V →
    (point_set_relation L J₀ Γ (exists_pullback_evaluation L L' P) V → real_coordinate_set_condition L J₀ Γ V) ∧ (point_set_relation L J₀ Γ (parameter_fiber L L' P) V → real_coordinate_set_condition L J₀ Γ V)

def is_bounded_polynomial_ideal (δ : ℕ) (V : Set (Fin n → ℝ)) : Prop :=
  ∃ T : Set (DifferentialGeneratingSystem L J₀ → ℂ), (∀ f ∈ T, ∃ k ≤ δ, IsForm_1 L J₀ Γ k f) ∧
    V = {J ∈ prime_quotient_substitution_relations L J₀ | ∀ f ∈ T, ∀ B, IntegralDifferentialBasis L J₀ J B → f B = 0}

def Uniform_1 : Prop :=
  (∀ V, Closed_1 L J₀ Γ V → ∃ δ, is_bounded_polynomial_ideal L J₀ Γ δ V) ∧
    ∀ δ, ∃ C : ℕ, ∀ V, is_bounded_polynomial_ideal L J₀ Γ δ V → {W | domain_pair_condition L J₀ Γ V W}.encard ≤ C ∧
      ∀ W, domain_pair_condition L J₀ Γ V W → ∃ Z, is_bounded_polynomial_ideal L J₀ Γ C Z ∧ Maximal (fun Y => matrix_domain_condition L J₀ Γ Y ∧ Y ⊆ Z) W

structure uniform_derivation_property where
  r : ℕ
  k : ℕ
  f : Fin r → DifferentialGeneratingSystem L J₀ → ℂ
  form : ∀ i, IsForm_1 L J₀ Γ k (f i)
  ne : ∀ J B, IntegralDifferentialBasis L J₀ J B → ∃ i, f i B ≠ 0
  sep : ∀ J B J' B', IntegralDifferentialBasis L J₀ J B → IntegralDifferentialBasis L J₀ J' B' → (∀ i j, f i B * f j B' = f j B * f i B') →
    ∃ γ ∈ Γ, J' = arithmeticAction_1 γ J

variable {L J₀ Γ} in
def uniform_derivation_property.PolynomialGrowthFiltration (c : uniform_derivation_property L J₀ Γ) (s : Finset ℂ) (d : ℕ) (J : Fin n → ℝ) : Prop :=
  J ∈ prime_quotient_substitution_relations L J₀ ∧ ∃ E : IntermediateField (Subfield.closure (s : Set ℂ)) ℂ,
    FiniteDimensional (Subfield.closure (s : Set ℂ)) E ∧ Module.finrank (Subfield.closure (s : Set ℂ)) E ≤ d ∧
      ∀ B, IntegralDifferentialBasis L J₀ J B → ∀ i j, c.f i B / c.f j B ∈ E

def projective_point_field_condition (U : Submodule ℚ (Fin n → ℚ)) (N : ℕ) : Prop :=
  U ≤ Submodule.span ℚ {x ∈ U | ∃ a : Fin n → ℤ, (x = fun i => (a i : ℚ)) ∧ ∀ i, |a i| ≤ N}

def zilber_pink_height_condition_1 : Prop :=
  Nonempty (uniform_derivation_property L J₀ Γ) ∧ ∀ c : uniform_derivation_property L J₀ Γ, ∃ s, ∀ S, dyadic_derivation_condition L J₀ Γ S → dim L J₀ Γ S = 0 → ∀ J ∈ S, ∃ d, c.PolynomialGrowthFiltration s d J

def torsion_conjecture : Prop :=
  ∀ (c : uniform_derivation_property L J₀ Γ) s, ∃ e : ℕ, ∀ d J, c.PolynomialGrowthFiltration s d J → ∃ γ ∈ Γ, ∃ U, IsLeast {U | PolynomialTraceRealization L U (arithmeticAction_1 γ J)} U ∧
    projective_point_field_condition U ((d + 1) ^ e) ∧ IsLeast {S | dyadic_derivation_condition L J₀ Γ S ∧ J ∈ S} (conjugate_projector_intertwining L J₀ Γ U (arithmeticAction_1 γ J))

def zilber_pink_conjecture_1 : Prop :=
  ∀ (c : uniform_derivation_property L J₀ Γ) s, ∃ e : ℕ, ∀ d J U φ, IsLeast {U | PolynomialTraceRealization L U J} U → rational_subspace_matrix_condition L L U φ → c.PolynomialGrowthFiltration s d J →
    c.PolynomialGrowthFiltration s d (φ.map (Rat.cast : ℚ → ℝ) *ᵥ J) → ∃ N : ℕ, 0 < N ∧ N ≤ (d + 1) ^ e ∧ ∀ a : Fin n → ℤ,
      (fun i => (a i : ℚ)) ∈ U → ∃ b : Fin n → ℤ, ((N : ℚ) • φ *ᵥ fun i => (a i : ℚ)) = fun i => (b i : ℚ)

def integral_extension_absolute_height_bound : Prop :=
  ∀ (n : ℕ) (L : IntegralLieBracket n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)), J₀ ∈ homogeneous_system_of_integral_extension L → is_arithmetic_subgroup L J₀ Γ →
    exists_polynomial_nonzero_on_subset L J₀ Γ ∧ dim_one_orbit_and_subgroup_growth L J₀ Γ ∧ zilber_pink_conjecture L J₀ Γ ∧ Uniform_1 L J₀ Γ ∧ zilber_pink_height_condition_1 L J₀ Γ ∧ torsion_conjecture L J₀ Γ ∧
      zilber_pink_conjecture_1 L J₀ Γ

end finite_scale_index
