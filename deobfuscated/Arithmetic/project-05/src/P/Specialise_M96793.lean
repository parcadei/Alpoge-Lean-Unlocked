module
public import P.Closed_M69270
public import P.CoordinateMinor_M82343
public import P.PolynomialSizeBounds_M51912
public import P.Sized_M66245

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1
open NumberField Height Module MvPolynomial

def specialise_1 {k : Type} [CommRing k] {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) : MvPolynomial (Fin (r + 1)) k :=
  aeval (fun o : Option (Fin (r + 1)) => o.elim (C θ) X) q

def effective_coset_condition_1 (g : ℕ) {k : Type} [Field k] [NumberField k] (θ : k) {r : ℕ} {ι : Type} [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k) (ω : HomogeneousMatrixFamily ρ) : Prop :=
  IntermediateField.adjoin ℚ {θ} = ⊤ ∧
  (∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ w_arith.V.EffectiveForm_1.Bounded_1 g μ ∧ aeval (fun _ => θ) μ = 0) ∧
  Fintype.card ι ≤ g ∧ r + 1 ≤ g ∧ ω.M ≤ g ∧ ω.g ≤ g ∧
  (∀ i, ∃ q, w_arith.V.EffectiveForm_1.Bounded_1 g q ∧ specialise_1 θ q = ρ i) ∧
  ∀ a b l, ∃ q, w_arith.V.EffectiveForm_1.Bounded_1 g q ∧ specialise_1 θ q = ω.c a b l

def effective_faltings_coset_bounds (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k) (deg : ι → ℕ), (∀ i, (ρ i).IsHomogeneous (deg i)) →
    ∀ ω : HomogeneousMatrixFamily ρ, effective_coset_condition_1 g θ ρ ω →
    ∀ (q : MvPolynomial (Option (Fin (r + 1))) ℤ) (e : ℕ), w_arith.V.EffectiveForm_1.Bounded_1 g q → 0 < e →
    e ≤ g → (specialise_1 θ q).IsHomogeneous e →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F),
      (∀ i, aeval z (ρ i) = 0) → aeval z (specialise_1 θ q) ≠ 0 →
      logHeight z ≤ A g * tuple_height_weight z (aeval z (specialise_1 θ q)) e +
        B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def effective_faltings_coset_bound_1 (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k) (deg : ι → ℕ), (∀ i, (ρ i).IsHomogeneous (deg i)) →
    ∀ ω : HomogeneousMatrixFamily ρ, ω.Closed_1 → effective_coset_condition_1 g θ ρ ω →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F), z ≠ 0 →
      (∀ i, aeval z (ρ i) = 0) → ¬ ω.dyadic_derivation_condition (fun l => algebraMap F (AlgebraicClosure F) (z l)) →
      logHeight z ≤ B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def effective_faltings_cosets_4 : Prop :=
  ∀ G G' : ℕ → ℕ, w_arith.V.EffectiveForm_1.theta_locus_at 4 G G' → w_arith.V.EffectiveForm_1.StableLiftFamily G w_arith.V.EffectiveForm_1.Pol_100.EquivariantRadialContraction →
    w_arith.V.EffectiveForm_1.Field.independent_specialization → w_arith.V.EffectiveForm_1.Field.coordinate_condition_of_specialization → w_arith.V.EffectiveForm_1.Field.uniform_polynomial_condition →
    w_arith.V.EffectiveForm_1.StableLiftFamily G w_arith.V.EffectiveForm_1.Field.log_height_bound_of_nonvanishing →
    w_arith.V.EffectiveForm_1.StableLiftFamily G w_arith.V.EffectiveForm_1.Field.absolute_height_condition_37 →
    w_arith.V.EffectiveForm_1.uniform_arithmetic_bounds_1 G (w_arith.V.EffectiveForm_1.faltings_coset_bound G) →
    effective_faltings_coset_bounds G' (w_arith.V.EffectiveForm_1.faltings_coset_bound G')

def faltings_coset_bound_transfer_2 : Prop :=
  ∀ G G' : ℕ → ℕ, w_arith.V.EffectiveForm_1.theta_locus_at 4 G G' → w_arith.V.EffectiveForm_1.StableLiftFamily G w_arith.V.EffectiveForm_1.Pol_100.EquivariantRadialContraction →
    w_arith.V.EffectiveForm_1.Field.coordinate_condition_of_specialization → w_arith.V.EffectiveForm_1.uniform_arithmetic_bounds_1 G (w_arith.V.EffectiveForm_1.faltings_coset_bound G) →
    effective_faltings_coset_bound_1 (w_arith.V.EffectiveForm_1.faltings_coset_bound G')

end Corollaries_1.GeneratedCotangent_1
