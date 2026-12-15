import P.RationalAdjointSpan_M32798

set_option autoImplicit false
noncomputable section
namespace GT
open MvPolynomial DynamicalSetting_1 analytic_matrix_condition_17

section filtered_piece_le_homogeneous_image
variable (k K : Type) [Field k] [Field K] [Algebra k K]
variable {k K} in
def Regular_1 {n : ℕ} (D : Fin n → Derivation k K K) (m : ℕ) (g : K) : Prop :=
  ∀ O : ValuationSubring K, IsDiscreteValuationRing O → (∀ c : k, algebraMap k K c ∈ O) →
    ∃ (a : O) (u : Fin n → O), g = a * (Matrix.of fun i j => D i (u j)).det ^ m
def GeneralType_1 : Prop := (⊤ : IntermediateField k K).FG ∧
  ∃ (n : ℕ) (z : Fin n → K) (D : Fin n → Derivation k K K) (m : ℕ) (g : K), IsTranscendenceBasis k z ∧
    (Matrix.of fun i j => D i (z j)) = 1 ∧ 0 < m ∧ g ≠ 0 ∧ Regular_1 D m g ∧ ∀ i, Regular_1 D m (g * z i)
end filtered_piece_le_homogeneous_image

section uniform_bound_of_projective_generators_1
variable {Ω : Type} [Field Ω] {N d n : ℕ}
def SamePowerClasses (x y : Fin (N + 1) → Ω) : Prop := ∃ c : Ω, c ≠ 0 ∧ x = c • y
abbrev WittCoordinateLift (N d n : ℕ) (Ω : Type) : Type := WeightedAutomorphyFactor N d ⊕ Fin n × Fin (N + 1) → Ω
def WittCoordinateLift.f (p : WittCoordinateLift N d n Ω) : WeightedAutomorphyFactor N d → Ω := fun i => p (.inl i)
def WittCoordinateLift.γ (p : WittCoordinateLift N d n Ω) (v : Fin n) : Fin (N + 1) → Ω := fun i => p (.inr (v, i))
def uniform_bound_of_projective_generators_1 (N d : ℕ) (Ω : Type) [Field Ω] (Φ : Fin n → Fin n) : Set (WittCoordinateLift N d n Ω) :=
  {p | p.f ∈ Moc_101 N d Ω ∧ (∀ v, p.γ v ≠ 0) ∧ (∀ v w, SamePowerClasses (p.γ v) (p.γ w) → v = w) ∧ ∀ v, SamePowerClasses (cont_diff_at_complex_linear_apply p.f (p.γ v)) (p.γ (Φ v))}
def algebraic_adjoin_of_dimension_gap (Φ : Fin n → Fin n) : Subgroup (Equiv.Perm (Fin n)) := Subgroup.closure {α | ∀ v, α (Φ v) = Φ (α v)}
def OrderedFamilyIso (A : Subgroup (Equiv.Perm (Fin n))) (p q : WittCoordinateLift N d n Ω) : Prop :=
  ∃ α ∈ A, ∃ g : (Fin (N + 1) → Ω) ≃ₗ[Ω] (Fin (N + 1) → Ω),
    (∀ x, cont_diff_at_complex_linear_apply q.f (g x) = g (cont_diff_at_complex_linear_apply p.f x)) ∧ ∀ v, SamePowerClasses (q.γ v) (g (p.γ (α v)))
variable (k : Type) [Field k] [Algebra k Ω]
def derivation_vanishes_on_generated_field (A : Subgroup (Equiv.Perm (Fin n))) (p : WittCoordinateLift N d n Ω) : IntermediateField k Ω :=
  IntermediateField.fixedField (Subgroup.closure {σ : Ω ≃ₐ[k] Ω | OrderedFamilyIso A p (σ ∘ p)})
def DifferentialCoordinateSystem (Φ : Fin n → Fin n) (p : WittCoordinateLift N d n Ω) : Prop :=
  p ∈ uniform_bound_of_projective_generators_1 N d Ω Φ ∧ ∀ P, aeval p P = 0 ↔ ∀ q ∈ uniform_bound_of_projective_generators_1 N d k Φ, eval q P = 0
def CubicSplittingHeightData (C μ : ℕ) (f : WeightedAutomorphyFactor N d → Ω) : Prop :=
  ∀ (n : ℕ) (Φ : Fin n → Fin n), ∀ A ≤ algebraic_adjoin_of_dimension_gap Φ, C ≤ {v : Fin n | (MulAction.orbit A v).ncard ≤ μ}.ncard →
    ∀ p ∈ uniform_bound_of_projective_generators_1 N d Ω Φ, p.f = f → ∀ K ≤ derivation_vanishes_on_generated_field k A p, K.relfinrank (derivation_vanishes_on_generated_field k A p) ∈ Set.Icc 1 μ → GeneralType_1 k K
end uniform_bound_of_projective_generators_1

def box_parametrization_principle (p : ∀ (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], Prop) : Prop :=
  ∀ (k Ω : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω], p k Ω

def shafarevich_finiteness : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (N d n : ℕ) (Φ : Fin n → Fin n), 1 ≤ N → 2 ≤ d →
  (uniform_bound_of_projective_generators_1 N d k Φ).Nonempty → Irred_1 (uniform_bound_of_projective_generators_1 N d k Φ) (uniform_bound_of_projective_generators_1 N d k Φ) ∧
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra k Ω) (p : WittCoordinateLift N d n Ω), DifferentialCoordinateSystem k Φ p ∧ AlgebraicIndependent k p.f
def polarized_shafarevich_conjecture : Prop := ∀ N d, 1 ≤ N → 2 ≤ d → ∃ C, box_parametrization_principle fun k Ω _ _ _ => ∀ n ≥ C, ∀ (Φ : Fin n → Fin n) (p : WittCoordinateLift N d n Ω),
  DifferentialCoordinateSystem k Φ p → GeneralType_1 k (derivation_vanishes_on_generated_field k ⊥ p) ∧ Algebra.trdeg k (derivation_vanishes_on_generated_field k ⊥ p) + (N + 1) ^ 2 = Fintype.card (WeightedAutomorphyFactor N d)
def bounded_reduction_finiteness : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (N d C : ℕ), 1 ≤ N → 2 ≤ d →
  ∃ n ≥ C, ∃ (Φ : Fin n → Fin n) (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra k Ω) (p : WittCoordinateLift N d n Ω),
    DifferentialCoordinateSystem k Φ p ∧ (derivation_vanishes_on_generated_field k (algebraic_adjoin_of_dimension_gap Φ) p).FG ∧ ¬ GeneralType_1 k (derivation_vanishes_on_generated_field k (algebraic_adjoin_of_dimension_gap Φ) p)
def Hyperbolic_1 : Prop := ∀ N d μ, 1 ≤ N → 2 ≤ d → ∃ (C : ℕ) (Ψ : MvPolynomial (WeightedAutomorphyFactor N d) ℤ), Ψ ≠ 0 ∧
  box_parametrization_principle fun k Ω _ _ _ => ∀ f : WeightedAutomorphyFactor N d → Ω, aeval f Ψ ≠ 0 → CubicSplittingHeightData k C μ f
def uniform_shafarevich_conjecture : Prop := ∀ d μ, 2 ≤ d → ∃ C, box_parametrization_principle fun k Ω _ _ _ => ∀ f : WeightedAutomorphyFactor 1 d → Ω, ¬ binary_form_condition f → CubicSplittingHeightData k C μ f
def discriminant_error_bound : Prop := ∀ d μ, 2 ≤ d → ∃ C, box_parametrization_principle fun k Ω _ _ _ => ∀ f : WeightedAutomorphyFactor 1 d → Ω, CubicSplittingHeightData k C μ f
def shafarevich_finiteness_condition : Prop := box_parametrization_principle fun k Ω _ _ _ => ∀ (q : Polynomial k) (x y : Ω), Squarefree q → Transcendental k x →
  y ^ 2 = Polynomial.aeval x q → (GeneralType_1 k (IntermediateField.adjoin k {x, y}) ↔ 5 ≤ q.natDegree)

def Quantitative_1 : Prop := shafarevich_finiteness ∧ polarized_shafarevich_conjecture ∧ bounded_reduction_finiteness ∧ Hyperbolic_1 ∧ uniform_shafarevich_conjecture

end GT
