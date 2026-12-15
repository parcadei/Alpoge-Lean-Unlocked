import P.HomogeneousEliminationData_M64548

set_option autoImplicit false
noncomputable section
namespace PolynomialMatrix_4
open SiegelGeometry MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def exists_ring_maps_with_nilpotent_images : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ exists_ring_maps_with_nilpotent_images k x

def CommonFormallyEtaleHypersurfaceChart {κ : Type} (K : Set ℂ) (δ : ℕ) (P : MvPolynomial κ ℂ) : Prop :=
  (∃ k ≤ δ, P.IsHomogeneous k) ∧ ∀ m, P.coeff m ∈ K

def is_bounded_polynomial_ideal (K : Set ℂ) (M δ : ℕ) (V : Set (WittCoordinateLift g)) : Prop :=
  ∃ 𝒢 : Set (MvPolynomial (FiniteRelationWitnesses g M) ℂ), (∀ P ∈ 𝒢, CommonFormallyEtaleHypersurfaceChart K δ P) ∧
    V = {τ ∈ exi_130 g | ∀ P ∈ 𝒢, eval (number_field_evaluation_estimate M τ) P = 0}

def complex_set_ideal_degree_condition (K : Set ℂ) (M w : ℕ) (ω : ℝ) (W : Set (WittCoordinateLift g)) : Prop :=
  ∀ c : Fin (w + 2) → FiniteRelationWitnesses g M, ∃ (e : ℕ) (P : MvPolynomial (Fin (w + 2)) ℂ), (e : ℝ) ≤ ω ∧ P ≠ 0 ∧ CommonFormallyEtaleHypersurfaceChart K e P ∧
    ∀ τ ∈ W, eval (number_field_evaluation_estimate M τ ∘ c) P = 0

def complex_intermediate_field_bound (D : ℕ) (K : IntermediateField ℚ ℂ) : Prop :=
  ∃ (r : ℕ) (t : Fin r → ℂ) (K₀ : IntermediateField (IntermediateField.adjoin ℚ (Set.range t)) ℂ),
    AlgebraicIndependent ℚ t ∧ FiniteDimensional (IntermediateField.adjoin ℚ (Set.range t)) K₀ ∧
      Module.finrank (IntermediateField.adjoin ℚ (Set.range t)) K₀ ≤ D ∧ K₀.restrictScalars ℚ = K

def subgroup_growth_condition_1 (Γ : Subgroup (GermExpressionBound g)) (ω : ℝ) (S : Set (WittCoordinateLift g)) : Prop :=
  ∃ (γ : GermExpressionBound g) (𝔥 : Lie g), S = mem_of_iterate_smul_relation Γ (arithmeticAction_1 γ.1 '' exists_uniform_specialization_bounds 𝔥) ∧
    ∀ A ∈ 𝔥, A ∈ Submodule.span ℚ {B | B ∈ 𝔥 ∧ ∃ Z : upper_half_plane_relation g ℤ, B = exists_derivation_over_algebraic_extension Z ∧ ∀ i j, (|Z i j| : ℝ) ≤ ω}

def subgroup_growth_condition (Γ : Subgroup (GermExpressionBound g)) (K : Set ℂ) (M : ℕ) (ω ω' : ℝ) (V : Set (WittCoordinateLift g)) : Prop :=
  {W | domain_pair_condition (filtered_piece_le_homogeneous_image Γ) Γ V W}.Finite ∧ ({W | domain_pair_condition (filtered_piece_le_homogeneous_image Γ) Γ V W}.ncard : ℝ) ≤ ω ∧
    ∀ W, domain_pair_condition (filtered_piece_le_homogeneous_image Γ) Γ V W → complex_set_ideal_degree_condition K M (dim (filtered_piece_le_homogeneous_image Γ) W) ω W ∧
      ∃ S, IsLeast {S | dyadic_derivation_condition Γ S ∧ W ⊆ S} S ∧ subgroup_growth_condition_1 Γ ω' S

def derivation_scalar_integrality (g M : ℕ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ Γ : Subgroup (GermExpressionBound g), (∀ γ : GermExpressionBound g, congruent_at_prime M γ.1 1 → γ ∈ Γ) → ∀ V, Closed_1 (filtered_piece_le_homogeneous_image Γ) V →
    (∃ δ D K, complex_intermediate_field_bound D K ∧ is_bounded_polynomial_ideal K M δ V) ∧
    ∀ δ D e K, 0 < e → complex_intermediate_field_bound D K → is_bounded_polynomial_ideal K M δ V →
      subgroup_growth_condition Γ K M (C δ e * (D : ℝ) ^ (1 / (e : ℝ))) ((C δ 1 * D : ℝ) ^ κ) V

def Uniform_1 : Prop := ∀ g, ThresholdIndexedPath fun M => ∃ C κ, derivation_scalar_integrality g M C κ

def norm_kronecker_eq_mul (g : ℕ) : ℕ := (ack 5 (g + 99)).factorial
def exists_integral_lift_of_integer (M : ℕ) : ℕ := ack 5 (M + 999)
def characteristic_locus (g M δ e : ℕ) : ℕ := exists_ring_maps_with_nilpotent_images (16 * g ^ 4 + 40) (δ + e + exists_integral_lift_of_integer M)

def residue_model_polynomial_vector_condition : Prop := ∀ g M, 0 < M → norm_kronecker_eq_mul g ∣ M → derivation_scalar_integrality g M (characteristic_locus g M) (exists_integral_lift_of_integer M)

theorem residue_model_polynomial_vector_condition.exists_uniform_eventual_bound (h : residue_model_polynomial_vector_condition) : Uniform_1 := fun g =>
  ⟨norm_kronecker_eq_mul g, Nat.factorial_pos _, fun M h₀ h₁ => ⟨_, _, h g M h₀ h₁⟩⟩

end PolynomialMatrix_4
