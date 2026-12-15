import Mathlib

noncomputable section
namespace finite_scale_index
open Matrix Complex

structure IntegralLieBracket (n : ℕ) where
  c : Fin n → Matrix (Fin n) (Fin n) ℤ
  alt : ∀ i j k, c i k j = - c j k i
  jac : ∀ i j, c i * c j - c j * c i = ∑ k, c i k j • c k

variable {n : ℕ} (L : IntegralLieBracket n)

def ad (R : Type) [CommRing R] (x : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  ∑ i, x i • (L.c i).map (Int.cast : ℤ → R)

def scaled_mul_mem_filtration (R : Type) [CommRing R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => (((L.c i * L.c j).trace : ℤ) : R)

def homogeneous_system_of_integral_extension : Set (Fin n → ℝ) :=
  {J | ad L ℝ J ^ 3 = - ad L ℝ J ∧ (-(scaled_mul_mem_filtration L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))).PosDef}

variable (J₀ : Fin n → ℝ)

def prime_quotient_substitution_relations : Set (Fin n → ℝ) := connectedComponentIn (homogeneous_system_of_integral_extension L) J₀

def mollify_support_and_fderiv : ℕ := (ad L ℝ J₀).rank / 2

abbrev DifferentialGeneratingSystem := Fin n → Fin (mollify_support_and_fderiv L J₀) → ℂ

def IntegralDifferentialBasis (J : Fin n → ℝ) (B : DifferentialGeneratingSystem L J₀) : Prop :=
  J ∈ prime_quotient_substitution_relations L J₀ ∧ (ad L ℝ J).map ofReal * Matrix.of B = I • Matrix.of B ∧ (Matrix.of B).rank = mollify_support_and_fderiv L J₀

def arithmeticAction_1 (γ : GL (Fin n) ℤ) (J : Fin n → ℝ) : Fin n → ℝ := (γ.1.map (Int.cast : ℤ → ℝ)) *ᵥ J

def real_matrix_condition (γ : GL (Fin n) ℤ) : Prop :=
  (∀ x, γ.1 * ad L ℤ x = ad L ℤ (γ.1 *ᵥ x) * γ.1) ∧ arithmeticAction_1 γ '' prime_quotient_substitution_relations L J₀ = prime_quotient_substitution_relations L J₀

def is_arithmetic_subgroup (Γ : Subgroup (GL (Fin n) ℤ)) : Prop :=
  (∀ γ ∈ Γ, real_matrix_condition L J₀ γ) ∧ ∃ T : Set (GL (Fin n) ℤ), T.Finite ∧
    ∀ γ, real_matrix_condition L J₀ γ → ∃ t ∈ T, t⁻¹ * γ ∈ Γ

variable (Γ : Subgroup (GL (Fin n) ℤ))

structure IsForm_1 (k : ℕ) (f : DifferentialGeneratingSystem L J₀ → ℂ) : Prop where
  holo : AnalyticOn ℂ f {B | ∃ J, IntegralDifferentialBasis L J₀ J B}
  wt : ∀ J B, IntegralDifferentialBasis L J₀ J B → ∀ g : Matrix (Fin (mollify_support_and_fderiv L J₀)) (Fin (mollify_support_and_fderiv L J₀)) ℂ, g.det ≠ 0 →
    f (Matrix.of B * g) * g.det ^ k = f B
  inv : ∀ γ ∈ Γ, ∀ J B, IntegralDifferentialBasis L J₀ J B →
    f (γ.1.map (Int.cast : ℤ → ℂ) * Matrix.of B) = f B
  bdd : ∃ C : ℝ, ∀ J B, IntegralDifferentialBasis L J₀ J B →
    ‖f B‖ ^ 2 * ‖((Matrix.of B)ᴴ * scaled_mul_mem_filtration L ℂ * Matrix.of B).det‖ ^ k ≤ C

def Closed_1 (W : Set (Fin n → ℝ)) : Prop :=
  ∃ T : Set (DifferentialGeneratingSystem L J₀ → ℂ), (∀ f ∈ T, ∃ k, IsForm_1 L J₀ Γ k f) ∧
    W = {J ∈ prime_quotient_substitution_relations L J₀ | ∀ f ∈ T, ∀ B, IntegralDifferentialBasis L J₀ J B → f B = 0}

def matrix_domain_condition (W : Set (Fin n → ℝ)) : Prop :=
  Closed_1 L J₀ Γ W ∧ W.Nonempty ∧
    ∀ A B, Closed_1 L J₀ Γ A → Closed_1 L J₀ Γ B → W ⊆ A ∪ B → W ⊆ A ∨ W ⊆ B

def exists_convex_interpolation_data (W : Set (Fin n → ℝ)) : Set ℕ :=
  {m | ∃ c : Fin (m + 1) → Set (Fin n → ℝ), StrictMono c ∧ ∀ i, matrix_domain_condition L J₀ Γ (c i) ∧ c i ⊆ W}

def dim (W : Set (Fin n → ℝ)) : ℕ := sSup (exists_convex_interpolation_data L J₀ Γ W)

def exists_uniform_specialization_bounds (U : Submodule ℚ (Fin n → ℚ)) : Set (Fin n → ℝ) :=
  {J ∈ prime_quotient_substitution_relations L J₀ | J ∈ Submodule.span ℝ ((fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) '' (U : Set (Fin n → ℚ)))}

def dyadic_derivation_condition (S : Set (Fin n → ℝ)) : Prop :=
  ∃ U : Submodule ℚ (Fin n → ℚ), (∀ x ∈ U, ∀ y ∈ U, ad L ℚ x *ᵥ y ∈ U) ∧
    (exists_uniform_specialization_bounds L J₀ U).Nonempty ∧ S = {J | ∃ γ ∈ Γ, ∃ J' ∈ exists_uniform_specialization_bounds L J₀ U, J = arithmeticAction_1 γ J'}

def local_derivation_defect (W : Set (Fin n → ℝ)) : ℤ :=
  (sInf {m | ∃ S, dyadic_derivation_condition L J₀ Γ S ∧ W ⊆ S ∧ dim L J₀ Γ S = m} : ℕ) - (dim L J₀ Γ W : ℤ)

def domain_pair_condition (V W : Set (Fin n → ℝ)) : Prop :=
  matrix_domain_condition L J₀ Γ W ∧ W ⊆ V ∧
    ∀ W', matrix_domain_condition L J₀ Γ W' → W ⊂ W' → W' ⊆ V → local_derivation_defect L J₀ Γ W < local_derivation_defect L J₀ Γ W'

def coordinate_triple_condition (S V W : Set (Fin n → ℝ)) : Prop :=
  ∃ T, dyadic_derivation_condition L J₀ Γ T ∧ T ⊆ S ∧ Maximal (fun Y => matrix_domain_condition L J₀ Γ Y ∧ Y ⊆ V ∩ T) W ∧
    dim L J₀ Γ V + dim L J₀ Γ T < dim L J₀ Γ W + dim L J₀ Γ S

def matrix_differential_condition_5 : Prop :=
  ∀ S V, dyadic_derivation_condition L J₀ Γ S → matrix_domain_condition L J₀ Γ V → V ⊆ S → ∃ 𝒬 : Set (Set (Fin n → ℝ)), 𝒬.Finite ∧
    (∀ Q ∈ 𝒬, coordinate_triple_condition L J₀ Γ S V Q) ∧ ∀ W, coordinate_triple_condition L J₀ Γ S V W → ∃ Q ∈ 𝒬, W ⊆ Q

def search_procedure_spec : Prop :=
  (∀ J ∈ prime_quotient_substitution_relations L J₀, matrix_domain_condition L J₀ Γ {J' | ∃ γ ∈ Γ, J' = arithmeticAction_1 γ J}) ∧
  (∀ S, dyadic_derivation_condition L J₀ Γ S → matrix_domain_condition L J₀ Γ S) ∧
  IsGreatest (exists_convex_interpolation_data L J₀ Γ (prime_quotient_substitution_relations L J₀)) (mollify_support_and_fderiv L J₀) ∧
  ∀ W, matrix_domain_condition L J₀ Γ W → ∃ S, IsLeast {S | dyadic_derivation_condition L J₀ Γ S ∧ W ⊆ S} S

def matrix_differential_hypothesis_1 : Prop :=
  ∀ (n : ℕ) (L : IntegralLieBracket n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)),
    J₀ ∈ homogeneous_system_of_integral_extension L → is_arithmetic_subgroup L J₀ Γ →
      search_procedure_spec L J₀ Γ ∧ (∀ V, matrix_domain_condition L J₀ Γ V → {W | domain_pair_condition L J₀ Γ V W}.Finite) ∧ matrix_differential_condition_5 L J₀ Γ

end finite_scale_index
