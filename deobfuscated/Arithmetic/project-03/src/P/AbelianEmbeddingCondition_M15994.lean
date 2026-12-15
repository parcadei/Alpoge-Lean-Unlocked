import P.LiftOfValuationAndNonresonance_M38405
import P.TorsionActionOfFixedPoints_M99828
import P.ExistsUpperTriangularFactor_M27885
import P.BoundedDegreeRamificationEstimate_M05481

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
open int_106 PairedCoreHypotheses ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData finite_place_sum finite_place_sum.ControlledFiberMap NumberField Module Height

def polynomial_linear_map_condition {g : ℕ} (L : AddSubgroup (auxiliary_index_type (Fin g))) (φ : Fin 8 → auxiliary_index_type (Fin (8 * g)) →ₗ[ℚ] auxiliary_index_type (Fin g)) : Prop :=
  ∃ a : Matrix (Fin 4) (Fin 4) ℤ, ∀ b, b ∈ is_dependent_over_set.NondegenerateAdjointRepresentation _ ↔ ∀ i : Fin 4,
    IsTraceDualFrame L (φ (i.castAdd 4) b) ∧ φ (i.natAdd 4) b - ∑ j, a i j • φ (j.castAdd 4) b ∈ L

def abelian_embedding_condition : Prop := ∀ (K M : Equ_100) (A : Abe_100 K) (e : Alg_100 →+* ℂ) (ε : ℚ → Alg_100) (g : ℕ) (X : Ab M e ε (Fin g))
  (π : auxiliary_index_type (Fin g) →+ PairedCoreHypotheses.TranslatedThresholdFamily A), TorsionUniformization_1 A X π →
    ∃ W φ l, PeriodIsogenyData X π W φ l ∧ (∀ γ, ThetaLevelHypotheses A ε γ → AffineLieMorphism ε π φ γ) ∧ polynomial_linear_map_condition π.ker φ

def number_field_matrix_condition_17 : Prop := ∀ [Algebra base_field ℂ] (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) c ε θ,
  PadicComplexRealization (algebraMap base_field ℂ) Ω c ε θ → NonvanishingHolomorphicLift Ω

def exists_period_map_with_matching_kernel : Prop := ∀ [Algebra base_field ℂ] (K M : Equ_100) [NumberField K] (A : AbelianVariety_1 K) (ε : ℚ → Alg_100) (g : ℕ)
  (X : Ab M (algebraMap base_field ℂ) ε (Fin g)) π, TorsionUniformization_1 (⟨A.toOver, A.grp, A.proper, A.integral⟩ : Abe_100 K) X π →
    ∃ m u, 0 < m ∧ PeriodKernelBounds A (algebraMap K base_field) X.Ω m u ∧
      ∀ b : auxiliary_index_type (Fin g), Dual.eve_101 X.Ω (Sum.elim b.1 b.2) ∈ u.ker ↔ b ∈ π.ker

def period_lattice_equivalence_exists : Prop := ∀ (g l : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (W : Matrix (Fin (8 * g)) (Fin (8 * g)) ℂ)
  (L : AddSubgroup (auxiliary_index_type (Fin g))) (φ : Fin 8 → auxiliary_index_type (Fin (8 * g)) →ₗ[ℚ] auxiliary_index_type (Fin g)) (Λ : AddSubgroup (Fin g → ℂ)),
  Adj_101 Ω → Adj_101 W → OrderedFamilyIso W Ω φ l → (∀ x : Fin 8 → auxiliary_index_type (Fin g), ∃ b, ∀ i, φ i b = x i) → polynomial_linear_map_condition L φ →
  (∀ z ∈ Λ, FlatGradedFrame Ω 1 z) → (∀ b : auxiliary_index_type (Fin g), Dual.eve_101 Ω (Sum.elim b.1 b.2) ∈ Λ ↔ b ∈ L) → ∃ T, period_lattice_equivalence_condition Ω Λ W T

def number_field_matrix_condition_2 : Prop := ∀ (g R : ℕ) (W : Matrix (Fin g) (Fin g) ℂ) (L : Type) [Field L] [NumberField L] (i : L →+* ℂ)
  (y : Der_100 g R → L), theta_value_at_level R W ≠ 0 → embedded_coordinate_condition i (theta_value_at_level R W) y →
    theta_coordinate_height_bound W R (2 * logHeight y / finrank ℚ L)

def abelian_embedding_factorial_bound (R : ℕ → ℕ → ℕ) (C : ℕ → ℕ) (g n d : ℕ) : ℕ :=
  let D := IdealMatrices.number_field_degree_bound (g + R g n + d)
  (4 * g + 1) * (D.factorial + IdealMatrices.integral_degree_cutoff D) + C (8 * g + n + R g n + D)

def dedekind_bounds_of_embedding_data : Prop := number_field_fractional_ideal_condition → abelian_embedding_condition → number_field_matrix_condition_17 → exists_period_map_with_matching_kernel → period_lattice_equivalence_exists → number_field_matrix_condition_2 →
  ∀ (M₁ R : ℕ → ℕ → ℕ) (C : ℕ → ℕ), Monotone C → (GradedOperatorExpansion.uniform_matrix_bound M₁ fun g n M d => C (g + n + M + d)) →
    (∀ g n, 0 < R g n ∧ 8 ∣ R g n ∧ M₁ (8 * g) n ∣ R g n) → dedekind_uniform_bounds R (abelian_embedding_factorial_bound R C)

end w_arith.AbelianHeights_1.Dual
