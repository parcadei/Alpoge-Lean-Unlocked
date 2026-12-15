import P.ArithmeticAction_M57602

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods
open finite_scale_index MvPolynomial

def exists_ring_maps_with_nilpotent_images : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ exists_ring_maps_with_nilpotent_images k x

variable {n : ℕ} (L : IntegralLieBracket n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

def projective_point_field_condition (s : ℕ) : Prop := n ≤ s ∧ ∀ i j k, |L.c i j k| ≤ s

def sta_100 (s : ℕ) : Prop := (∀ γ ∈ Γ, real_matrix_condition L J₀ γ) ∧
  ∃ T : Finset (GL (Fin n) ℤ), T.card ≤ s ∧ ∀ γ, real_matrix_condition L J₀ γ → ∃ t ∈ T, t⁻¹ * γ ∈ Γ

def ValuationExtensionWithFrame (W Z : Set (Fin n → ℝ)) : Prop := Maximal (fun Y => matrix_domain_condition L J₀ Γ Y ∧ Y ⊆ Z) W

def CutOutInWeight_1 (δ : ℕ) (V : Set (Fin n → ℝ)) : Prop :=
  ∃ T : Set (DifferentialGeneratingSystem L J₀ → ℂ), (∀ f ∈ T, ∃ k ≤ δ, IsForm_1 L J₀ Γ k f) ∧
    V = {J ∈ prime_quotient_substitution_relations L J₀ | ∀ f ∈ T, ∀ B, IntegralDifferentialBasis L J₀ J B → f B = 0}

def uniform_genus_bound (C : ℕ → ℕ) : Prop := ∀ V, Closed_1 L J₀ Γ V → (∃ δ, CutOutInWeight_1 L J₀ Γ δ V) ∧ ∀ δ, CutOutInWeight_1 L J₀ Γ δ V →
  {W | domain_pair_condition L J₀ Γ V W}.Finite ∧ {W | domain_pair_condition L J₀ Γ V W}.ncard ≤ C δ ∧
    ∀ W, domain_pair_condition L J₀ Γ V W → ∃ Z, CutOutInWeight_1 L J₀ Γ (C δ) Z ∧ ValuationExtensionWithFrame L J₀ Γ W Z

def norm_kronecker_eq_mul (M : ℕ) : Subgroup (GL (Fin n) ℤ) :=
  Subgroup.closure {γ | real_matrix_condition L J₀ γ ∧ ∀ i j, (M : ℤ) ∣ (γ.1 - 1) i j}

def PolynomialExpressionBound {κ : Type} (R : ℕ) (P : MvPolynomial κ ℤ) : Prop := P.totalDegree ≤ R ∧ ∀ m, |P.coeff m| ≤ R

variable {r : ℕ} (θ : Fin r → DifferentialGeneratingSystem L J₀ → ℂ)

def con_100 (W : Set (Fin n → ℝ)) : Set (Fin r → ℂ) :=
  {x | ∃ J ∈ W, ∃ B, IntegralDifferentialBasis L J₀ J B ∧ ∃ s : ℂ, s ≠ 0 ∧ x = fun i => s * θ i B}

structure ProjectiveImageCriterion (M R : ℕ) (ζ : ℂ) : Prop where
  card : r ≤ R
  form : ∃ k, 0 < k ∧ k ≤ R ∧ (∀ i, IsForm_1 L J₀ (norm_kronecker_eq_mul L J₀ M) k (θ i)) ∧
    ∀ j f, IsForm_1 L J₀ (norm_kronecker_eq_mul L J₀ M) (k * j) f → ∀ x ∈ con_100 L J₀ θ (prime_quotient_substitution_relations L J₀), ∃ (e : ℕ) (P Q : MvPolynomial (Fin r) ℂ),
      P.IsHomogeneous (e + j) ∧ Q.IsHomogeneous e ∧ eval x Q ≠ 0 ∧
        ∀ J B, IntegralDifferentialBasis L J₀ J B → f B * eval (θ · B) Q = eval (θ · B) P
  ne : 0 ∉ con_100 L J₀ θ (prime_quotient_substitution_relations L J₀)
  sep : ∀ J ∈ prime_quotient_substitution_relations L J₀, ∀ J' ∈ prime_quotient_substitution_relations L J₀, con_100 L J₀ θ {J} = con_100 L J₀ θ {J'} → ∃ γ ∈ norm_kronecker_eq_mul L J₀ M, J' = arithmeticAction_1 γ J
  alg : ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ PolynomialExpressionBound R P ∧ aeval (fun _ => ζ) P = 0
  eqn : ∃ 𝓔 𝓧 : Set (MvPolynomial (Option (Fin r)) ℤ), (∀ P ∈ 𝓔 ∪ 𝓧, PolynomialExpressionBound R P) ∧ con_100 L J₀ θ (prime_quotient_substitution_relations L J₀) =
    {x | (∀ P ∈ 𝓔, aeval (fun o => o.elim ζ x) P = 0) ∧ ∃ P ∈ 𝓧, aeval (fun o => o.elim ζ x) P ≠ 0}

def height_region_condition (K : Set ℂ) (δ : ℝ) (V : Set (Fin n → ℝ)) : Prop :=
  ∃ 𝒢 : Set (MvPolynomial (Fin r) ℂ), (∀ P ∈ 𝒢, (P.totalDegree : ℝ) ≤ δ ∧ ∀ m, P.coeff m ∈ K) ∧
    V = {J ∈ prime_quotient_substitution_relations L J₀ | ∀ P ∈ 𝒢, ∀ x ∈ con_100 L J₀ θ {J}, eval x P = 0}

def complex_intermediate_field_bound (D : ℕ) (K : IntermediateField ℚ ℂ) : Prop :=
  ∃ (m : ℕ) (t : Fin m → ℂ) (K₀ : IntermediateField (IntermediateField.adjoin ℚ (Set.range t)) ℂ),
    AlgebraicIndependent ℚ t ∧ FiniteDimensional (IntermediateField.adjoin ℚ (Set.range t)) K₀ ∧
      Module.finrank (IntermediateField.adjoin ℚ (Set.range t)) K₀ ≤ D ∧ K₀.restrictScalars ℚ = K

def subgroup_growth_condition_1 (ω : ℝ) (S : Set (Fin n → ℝ)) : Prop :=
  ∃ A : Set (Fin n → ℤ), (∀ a ∈ A, ∀ i, (|a i| : ℝ) ≤ ω) ∧
    let U := Submodule.span ℚ ((fun (a : Fin n → ℤ) i => (a i : ℚ)) '' A)
    (∀ x ∈ U, ∀ y ∈ U, Matrix.mulVec (ad L ℚ x) y ∈ U) ∧ S = {J | ∃ γ ∈ Γ, ∃ J' ∈ exists_uniform_specialization_bounds L J₀ U, J = arithmeticAction_1 γ J'}

def subgroup_growth_condition (K : Set ℂ) (ω ω' : ℝ) (V : Set (Fin n → ℝ)) : Prop :=
  {W | domain_pair_condition L J₀ Γ V W}.Finite ∧ ({W | domain_pair_condition L J₀ Γ V W}.ncard : ℝ) ≤ ω ∧
    ∀ W, domain_pair_condition L J₀ Γ V W → (∃ Z, height_region_condition L J₀ θ K ω Z ∧ ValuationExtensionWithFrame L J₀ Γ W Z) ∧
      ∃ S, IsLeast {S | dyadic_derivation_condition L J₀ Γ S ∧ W ⊆ S} S ∧ subgroup_growth_condition_1 L J₀ Γ ω' S

def derivation_scalar_integrality (M : ℕ) (ζ : ℂ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ Γ : Subgroup (GL (Fin n) ℤ), norm_kronecker_eq_mul L J₀ M ≤ Γ → Γ ≤ norm_kronecker_eq_mul L J₀ 1 → ∀ V, Closed_1 L J₀ Γ V →
    (∃ (δ D : ℕ) (K : IntermediateField ℚ ℂ), complex_intermediate_field_bound D K ∧ ζ ∈ K ∧ height_region_condition L J₀ θ K δ V) ∧
    ∀ (δ D e : ℕ) (K : IntermediateField ℚ ℂ), 0 < e → complex_intermediate_field_bound D K → ζ ∈ K → height_region_condition L J₀ θ K δ V →
      subgroup_growth_condition L J₀ Γ θ K (C δ e * (D : ℝ) ^ (1 / (e : ℝ))) ((C δ 1 * D : ℝ) ^ κ) V

def exists_integral_lift_of_integer (s : ℕ) : ℕ := ack 20 (s + 9)
def characteristic_locus (n κ δ e : ℕ) : ℕ := exists_ring_maps_with_nilpotent_images (n ^ 2 + 99) (δ + e + κ)

def box_parametrization_principle (P : ∀ {n : ℕ} (_ : IntegralLieBracket n) (_ : Fin n → ℝ) (_ _ : ℕ), Prop) : Prop :=
  ∀ (n : ℕ) (L : IntegralLieBracket n) (J₀ : Fin n → ℝ) (M s : ℕ), J₀ ∈ homogeneous_system_of_integral_extension L → projective_point_field_condition L s → 0 < M → 3 ∣ M → M ≤ s → P L J₀ M s

def Uniform_1 : Prop := box_parametrization_principle fun L J₀ M _ => ∃ (R r : ℕ) (θ : Fin r → DifferentialGeneratingSystem L J₀ → ℂ), ∃ ζ C κ,
  ProjectiveImageCriterion L J₀ θ M R ζ ∧ derivation_scalar_integrality L J₀ θ M ζ C κ
def ExplicitConstantsForm_1 : Prop := box_parametrization_principle fun {n} L J₀ M _ => ∃ (κ r : ℕ) (θ : Fin r → DifferentialGeneratingSystem L J₀ → ℂ), ∃ ζ,
  ProjectiveImageCriterion L J₀ θ M κ ζ ∧ derivation_scalar_integrality L J₀ θ M ζ (characteristic_locus n κ) κ
def RelativeForm_1 : Prop := box_parametrization_principle fun {n} L J₀ M s => ∀ (r : ℕ) (θ : Fin r → DifferentialGeneratingSystem L J₀ → ℂ) ζ,
  ProjectiveImageCriterion L J₀ θ M s ζ → derivation_scalar_integrality L J₀ θ M ζ (characteristic_locus n (exists_integral_lift_of_integer s)) (exists_integral_lift_of_integer s)
def zilber_pink_height_condition_1 : Prop := box_parametrization_principle fun L J₀ M s => ∃ (r : ℕ) (θ : Fin r → DifferentialGeneratingSystem L J₀ → ℂ), ∃ ζ, ProjectiveImageCriterion L J₀ θ M (exists_integral_lift_of_integer s) ζ
def residue_model_polynomial_vector_condition : Prop := box_parametrization_principle fun {n} L J₀ M s => ∃ (r : ℕ) (θ : Fin r → DifferentialGeneratingSystem L J₀ → ℂ), ∃ ζ,
  ProjectiveImageCriterion L J₀ θ M (exists_integral_lift_of_integer s) ζ ∧ derivation_scalar_integrality L J₀ θ M ζ (characteristic_locus n (exists_integral_lift_of_integer (exists_integral_lift_of_integer s))) (exists_integral_lift_of_integer (exists_integral_lift_of_integer s))
def genus_bound_core_condition : Prop := ∀ (n : ℕ) (L : IntegralLieBracket n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (s : ℕ),
  J₀ ∈ homogeneous_system_of_integral_extension L → projective_point_field_condition L s → sta_100 L J₀ Γ s → uniform_genus_bound L J₀ Γ fun δ => ack 22 (δ + s + 1)
def zilber_pink_height_condition_2 : Prop := ∀ (n : ℕ) (L : IntegralLieBracket n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)),
  J₀ ∈ homogeneous_system_of_integral_extension L → is_arithmetic_subgroup L J₀ Γ → ∃ C, uniform_genus_bound L J₀ Γ C

theorem le_integral_lift (s : ℕ) : s ≤ exists_integral_lift_of_integer s := (Nat.le_add_right s 9).trans (lt_ack_right 20 _).le

theorem polynomial_system_of_valuation_bounds (a : RelativeForm_1) (b : zilber_pink_height_condition_1) : residue_model_polynomial_vector_condition := fun n L J₀ M s h₀ h₁ h₂ h₃ h₄ => by
  obtain ⟨r, θ, ζ, h⟩ := b n L J₀ M s h₀ h₁ h₂ h₃ h₄
  exact ⟨r, θ, ζ, h, a n L J₀ M (exists_integral_lift_of_integer s) h₀ ⟨h₁.1.trans (le_integral_lift s), fun i j k => (h₁.2 i j k).trans (by exact_mod_cast le_integral_lift s)⟩
    h₂ h₃ (h₄.trans (le_integral_lift s)) r θ ζ h⟩

end PolynomialMethods
