module
public import P.ReconstructionMatrixData_M46326
public import P.ExistsLiftOfReduction_M59133

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.projective_chart_coordinate_regularity

open MvPolynomial valuation_level_condition Matrix w_arith.number_field_valuation_condition_1 PolynomialAlgebra_1

def model_coordinate {R K E : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : ProjectiveChartData R K g}
    {B : Type} [CommRing B] [Algebra R B] [Algebra B K] (π : CompatibleCoordinateModel F B) (ι : E → F.rank_condition_eq) (e : E)
    (a : Fin g) : B :=
  algebraMap R B (F.minor (Function.update π.base a (ι e))) * Ring.inverse (π.weighted_norm_mul_le a)

def polynomial_coefficient_condition_50 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : ProjectiveChartData R K g) (B : Type)
    [CommRing B] [Algebra R B] [Algebra B K] (π : CompatibleCoordinateModel F B), 0 < g → ∀ I : Fin g → F.rank_condition_eq,
      (Matrix.of fun i a => model_coordinate π id (I i) a).det = algebraMap R B (F.minor I)

def polynomial_elimination_condition_15 : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : ProjectiveChartData R K g) (B : Type)
    [CommRing B] [Algebra R B] [Algebra B K] [IsScalarTower R B K] (π : CompatibleCoordinateModel F B) (f : F.Frame)
    (i : F.Member) (d : Derivation ℤ K K), algebraMap R K (F.jacobian f) ≠ 0 →
    (∀ j, d (algebraMap R K (F.frame f j)) = if i = j then algebraMap R K (F.jacobian f) else 0) →
      ∀ b : B, d (algebraMap B K b) = algebraMap B K ((π.univariate_coordinate_grading f).part i b)

def polynomial_evaluation_condition_29 : Prop :=
  ∀ (R K E Θ : Type) [CommRing R] [Field K] [Algebra R K] [Fintype Θ] (g : ℕ)
    (F : ProjectiveChartData R K g) (ι : E → F.rank_condition_eq) (Λ : invariant_pair_family R E Θ g) (k : Type) [Field k]
    (ρ : F.ResidueFieldSpecialization k) (h : R) (T : Type) [CommRing T] [Algebra ρ.Red T] [Algebra k T]
    [IsScalarTower k ρ.Red T] (P : LocalizedReductionModel ρ h T), 0 < g → h ≠ 0 → (∃ o, F.den o ∣ h) → invariant_pair_chart_condition F ι Λ →
      ∃ c : PrescribedDeterminantFamily P.lifted_constraint_subspace Λ, c.η = model_coordinate P.patch ι

def polynomial_degree_condition_78 : Prop :=
  ∀ (R K E : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : ProjectiveChartData R K g)
    (ι : E → F.rank_condition_eq) (k : Type) [Field k] (ρ : F.ResidueFieldSpecialization k) (h h' : R) (T T' : Type)
    [CommRing T] [Algebra ρ.Red T] [Algebra k T] [IsScalarTower k ρ.Red T] [CommRing T']
    [Algebra ρ.Red T'] [Algebra k T'] [IsScalarTower k ρ.Red T'] (P : LocalizedReductionModel ρ h T)
    (P' : LocalizedReductionModel ρ h' T') (φ : P.lifted_constraint_subspace.ProjectivePresentationMap P'.lifted_constraint_subspace) (e : E),
      φ.matrix *ᵥ (fun i => φ.map_additive_coeffs (P.lifted_constraint_subspace.approximate_translations_of_small_range.base (model_coordinate P.patch ι e i))) =
        fun i => P'.lifted_constraint_subspace.approximate_translations_of_small_range.base (model_coordinate P'.patch ι e i)

def polynomial_ideal_condition_12 : Prop :=
  ∀ (R K E : Type) [CommRing R] [Field K] [Algebra R K] (g : ℕ) (F : ProjectiveChartData R K g)
    (ι : E → F.rank_condition_eq) (k : Type) [Field k] (ρ : F.ResidueFieldSpecialization k) (h : R)
    (P : LocalizedReductionModel ρ h (FractionRing ρ.Red)) (Γ : P.lifted_constraint_subspace.approximate_translations_of_small_range.CompatibleDegreeFamilies),
    (letI := P.algebra; degree_family_compatible (𝒟 := P.approximate_translations_of_small_range) Γ) → F.unit_value_1 = 1 →
    ∀ (t : kˣ) (φ : P.lifted_constraint_subspace.GradedScalingLift Γ t) (e : E),
      φ.matrix *ᵥ (fun i => φ.map_additive_coeffs (P.lifted_constraint_subspace.approximate_translations_of_small_range.base (model_coordinate P.patch ι e i))) =
        fun i => (t : k) • P.lifted_constraint_subspace.approximate_translations_of_small_range.base (model_coordinate P.patch ι e i)

end w_arith.AbelianHeights_1.GradedOperatorExpansion.projective_chart_coordinate_regularity
