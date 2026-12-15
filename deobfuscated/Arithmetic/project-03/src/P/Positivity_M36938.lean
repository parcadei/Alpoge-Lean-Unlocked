module
public import P.UniformMatrixBound_M99167
public import P.GrowthDualityHypotheses_M86291
public import P.ReconstructionMatrixData_M46326
public import P.JacobianSystem_M69832
public import P.ArithmeticConditionOfMatrixBound_M97727

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.GradedOperatorExpansion
open MvPolynomial w_arith.V.EffectiveForm_1 NumberField Height Module Fintype Matrix PolynomialRelations_11
open scoped Nat

variable {g M : ℕ}

abbrev rank_condition_space (g M : ℕ) : Type := {e : Der_100 g M // ∀ j, Even (e.1 j : ℕ) ∧ Even (e.2 j : ℕ)}

def period_polynomial_coordinate (τ : Matrix (Fin g) (Fin g) ℂ) (e : rank_condition_space g M) (j : Fin g) : ℂ := theta_partial_derivative {j} M τ 0 e

def theta_polynomial_value (τ : Matrix (Fin g) (Fin g) ℂ) (c : Der_100 g M × Der_100 g M)
    (P : MvPolynomial (Fin g) ℂ) : ℂ := ∑' n : (Fin g → ℤ) × (Fin g → ℤ),
  let u : Fin g → ℝ := fun j => n.1 j + ((c.1.1 j : ℕ) : ℝ) / M
  let u' : Fin g → ℝ := fun j => n.2 j + ((c.2.1 j : ℕ) : ℝ) / M
  eval (fun j => u j + Complex.I * u' j) P * theta_series_lattice_term τ (fun j => ((c.1.2 j : ℕ) : ℂ) / M) u *
    theta_series_lattice_term τ (fun j => ((c.2.2 j : ℕ) : ℂ) / M) u'

def theta_coordinate_polynomial (τ : Matrix (Fin g) (Fin g) ℂ) (q : (Fin g → rank_condition_space g M) × Fin g) :
    MvPolynomial (Fin g) ℂ := ((Matrix.of fun i l => C (period_polynomial_coordinate τ (q.1 i) l)).updateRow q.2 X).det

def theta_derivative_coefficient (τ : Matrix (Fin g) (Fin g) ℂ) {s D : ℕ} (q : (Fin s → Der_100 g M × Der_100 g M) ×
    (Fin D → Fin s × (Fin g → rank_condition_space g M) × Fin g)) : ℂ :=
  ∏ j, theta_polynomial_value τ (q.1 j) (∏ i with (q.2 i).1 = j, theta_coordinate_polynomial τ (q.2 i).2)

def uniform_period_matrix_condition (M₀ : ℕ → ℕ → ℕ) (P : ∀ (g _ M : ℕ) (_ : Matrix (Fin g) (Fin g) ℂ) (L : Type) [Field L]
    [NumberField L], (L →+* ℂ) → (Der_100 g M → L) → Prop) : Prop :=
  ∀ g n, 2 ≤ g → 0 < M₀ g n ∧ ∀ M, 0 < M → M₀ g n ∣ M → ∀ τ, Siegel_1 τ → ∀ (L : Type) [Field L] [NumberField L]
    (i : L →+* ℂ) (y : Der_100 g M → L), embedded_coordinate_condition i (theta_value_at_level M τ) y → P g n M τ L i y

variable (M₀ : ℕ → ℕ → ℕ) (G : ℕ → ℕ)

def arithmetic_polynomial_degree_bound : Prop := uniform_period_matrix_condition M₀ fun g n M τ _ _ _ _ _ => ∀ P : MvPolynomial (Fin g) ℂ, P ≠ 0 →
  P.totalDegree ≤ n → ∃ c : Der_100 g M × Der_100 g M, theta_polynomial_value τ c P ≠ 0

def number_field_height_condition_16 : Prop := uniform_period_matrix_condition M₀ fun g n M τ L _ _ i y => ∀ s D, s + D ≤ n →
  ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (i' : L' →+* ℂ) (w : _ → L'),
    i'.comp (algebraMap L L') = i ∧ embedded_coordinate_condition i' (theta_derivative_coefficient (M := M) (s := s) (D := D) τ) w ∧
      relative_height L w ≤ (D * (g + 1) + 2 * s + 1) * logHeight y + G (g + n + M) * finrank ℚ L

def theta_matrix_log_height_comparison : Prop := uniform_period_matrix_condition M₀ fun g n M τ L _ _ i y =>
  let D := fun E : Fin g → rank_condition_space g M => theta_matrix_value M τ (Subtype.val ∘ E)
  D ≠ 0 ∧ ∀ w : _ → L, embedded_coordinate_condition i D w →
    (g + 2 - 1 / (n + 1 : ℝ)) * logHeight y ≤ logHeight w + G (g + n + M) * finrank ℚ L

def Positivity_1 : Prop := uniform_period_matrix_condition M₀ fun g n M τ L _ _ i y => ∀ (H : rank_condition_space g M → Fin g → L)
  (Λ : Matrix (Fin g) (Fin g) ℂ), (∀ e, period_polynomial_coordinate τ e = (i ∘ H e) ᵥ* Λ) → ∀ D ≤ 2 * g ^ 3,
    point_family_bound H D ((D - 1 / (n + 1 : ℝ)) * logHeight y - G (g + n + M) * finrank ℚ L)

def iterated_rank_relation (s : ℕ) (R : Der_100 g M → rank_condition_space g M → rank_condition_space g M → Der_100 g M →
    MvPolynomial (Option (Der_100 g M)) ℤ) : Prop := ∀ a e e',
  (∀ c, Bounded_1 s (R a e e' c) ∧ (R a e e' c).IsWeightedHomogeneous (fun o => o.elim 0 fun _ => 1) 3) ∧
  ∀ τ, Siegel_1 τ → let r := fun c => aeval (fun o : Option _ => o.elim (residue_character_component M) (theta_value_at_level M τ)) (R a e e' c)
    ∑ c, r c * theta_value_at_level M τ c = 0 ∧ ∀ j k, 2 ^ g * theta_value_at_level M τ a ^ 2 *
      (period_polynomial_coordinate τ e j * period_polynomial_coordinate τ e' k + period_polynomial_coordinate τ e k * period_polynomial_coordinate τ e' j) = ∑ c, r c * theta_partial_derivative {j, k} M τ 0 c

def positivity_number_field_polynomial_condition : Prop := ∀ g M, 0 < M → 2 ∣ M → ∃ R, iterated_rank_relation (g := g) (M := M) (G (g + M)) R

def framed_cone_polynomial_condition (T : FramedConeData g M) (R : Der_100 g M → rank_condition_space g M → rank_condition_space g M →
    Der_100 g M → MvPolynomial (Option (Der_100 g M)) ℤ)
    (U : T.cone.A → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) : ConePolynomialSystem T.cone g where
  E := rank_condition_space g M
  D E := T.D (Subtype.val ∘ E)
  R a e e' c := aeval (fun o : Option _ => o.elim T.root fun b => X (.inl (T.index_equiv_3.symm b))) (R (T.index_equiv_3 a) e e' (T.index_equiv_3 c))
  U := U

def cone_system_principle (P : ∀ (g M _ : ℕ) (T : FramedConeData g M), ConePolynomialSystem T.cone g → Prop) : Prop :=
  ∀ (g M s : ℕ) (T : FramedConeData g M) R U, polynomial_level_condition g M → FramedConeSizeBound T s → iterated_rank_relation s R →
    (∀ α, Bounded_1 s (U α) ∧ ∃ n a : ℕ, n ∣ s ! ^ a ∧ T.cone.Δ α = n • U α) → P g M s T (framed_cone_polynomial_condition T R U)

def positivity_number_field_polynomial_bound : Prop := cone_system_principle fun _ _ s _ 𝓗 => 𝓗.Sized_1 (G s)

def equivariant_radial_contraction_condition : Prop := cone_system_principle fun _ _ _ _ 𝓗 => 𝓗.EquivariantRadialContraction

def positivity_specialization_condition : Prop := cone_system_principle fun g M s T 𝓗 =>
  ∃ (N : ℕ) (F : ProjectiveChartData T.cone.generated_field_subalgebra (period_scalar_algebra g) g) (ι : 𝓗.E → F.rank_condition_eq), T.N₀ ∣ N ∧ N ∣ (G s)! ∧
    F.reduction_of_canonical_height_hypotheses ∣ (G s)! ∧ F.rank ≤ G s ∧ F.degree_growth_parameter_bound ≤ G s ∧ card F.index_type ≤ s ∧
    (∀ a, ∃ c, F.coord a = period_scalar_of_rank_data_1 M c) ∧ Nonempty (T.SmoothHomogeneousFamily N F) ∧
    invariant_pair_chart_condition F ι (𝓗.derivation_minor_term rfl (Ideal.Quotient.mk T.cone.I))

def number_field_polynomial_criterion_3 : Prop := cone_system_principle fun _ _ s _ 𝓗 => ∃ b ≤ G s, 𝓗.IndexedCoordinateData b (G s)

def intermediate_field_integrality_condition_3 : Prop := ∀ (g M : ℕ) (T : FramedConeData g M) (τ : Matrix (Fin g) (Fin g) ℂ) (κ : ℂ), Siegel_1 τ → κ ≠ 0 →
  (∃ E, theta_matrix_value M τ E ≠ 0) → ∃ x : T.cone.θ ⊕ T.cone.η → ℂ, (∀ P ∈ T.cone.I, aeval x P = 0) ∧
    (∀ a, x (.inl a) = κ * theta_value_at_level M τ (T.index_equiv_3 a)) ∧ aeval x T.root = residue_character_component M ∧
    (∀ f, aeval x (T.cone.W f) = T.c * κ ^ matrix_size_bound_3 g * derivation_divergence M τ (T.frame_equiv f)) ∧
    (∀ E, aeval x (T.D E) = T.c * κ ^ (g + 2) * theta_matrix_value M τ E) ∧ (∃ α, aeval x (T.cone.Δ α) ≠ 0) ∧
    ∀ v, ConePolynomialSystem.HomogeneousOppositeMap T.cone x v → ∃ (μ : ℂ) (B : Matrix (Fin g) (Fin g) ℂ), B.IsSymm ∧
      ∀ a, v (.inl a) = μ * x (.inl a) + ∑ j, ∑ k, B j k * theta_partial_derivative {j, k} M τ 0 (T.index_equiv_3 a)

def valuation_error_control : Prop := cone_system_principle fun g M s T 𝓗 => ∀ N, M₀ g N ∣ M → ∀ τ, Siegel_1 τ → ∀ (L : Type) [Field L]
  [NumberField L] (i : L →+* ℂ) (y : Der_100 g M → L) a₀, embedded_coordinate_condition i (theta_value_at_level M τ) y →
  y (T.index_equiv_3 a₀) = 1 → ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (x : _ → L') (E₀ : _),
    𝓗.Num_100 N (G (s + N + finrank ℚ L)) (y ∘ T.index_equiv_3) x a₀ E₀

def field_degree_bound_condition (M₁ : ℕ → ℕ) : Prop := ∀ g, 2 ≤ g → 0 < M₁ g ∧ ∀ M, 0 < M → M₁ g ∣ M →
  polynomial_level_condition g M ∧ ∀ s₀, ∃ s, s₀ ≤ s ∧ s ≤ G (g + M + s₀) ∧ ∃ T : FramedConeData g M, FramedConeSizeBound T s

def arithmetic_degree_bound_1 (g n : ℕ) : ℕ := 100 * (g + 1) ^ 8 * (n + 1)

def theta_locus_degree_and_height_conditions : Prop := arithmetic_polynomial_degree_bound M₀ ∧ ∀ G G', theta_locus_at 1 G G' → number_field_height_condition_16 M₀ G' ∧ theta_matrix_log_height_comparison M₀ G'
def skolem_bound_condition : Prop := ∀ M₁ G G', Lift G G' → arithmetic_polynomial_degree_bound M₁ → number_field_height_condition_16 M₁ G → theta_matrix_log_height_comparison M₁ G →
  Positivity_1 (fun g n => M₁ g (arithmetic_degree_bound_1 g n)) G'
def positivity_polynomial_height_condition : Prop := ∀ G G', Lift G G' → positivity_number_field_polynomial_condition G'
def positivity_arithmetic_degree_bound : Prop := ∀ G G', Lift G G' → positivity_number_field_polynomial_bound G'
def composite_growth_bound : Prop := ∀ G G', Lift G G' → polynomial_growth_condition_2 G → polynomial_specialization_condition_14 G → positivity_specialization_condition G'
def positivity_number_field_evaluation_condition : Prop := projective_chart_coordinate_regularity → polynomial_growth_bound_12 → cone_indexed_coordinates →
  ∀ G G', Lift G G' → polynomial_growth_condition_2 G → positivity_specialization_condition G → number_field_polynomial_criterion_3 G'
def lifted_complexity_bound : Prop := intermediate_field_integrality_condition_3 → ∀ M₁ M₂ M₃ G G', Lift G G' →
  (degree_bound_compatible M₁ fun g n M d => G (g + n + M) * d) → theta_matrix_log_height_comparison M₂ G → Positivity_1 M₃ G →
    valuation_error_control (fun g n => M₁ g n * M₂ g n * M₃ g n) G'
def uniform_matrix_bound_of_lift : Prop := theta_value_rank_two_factorization → equivariant_radial_contraction_condition → ∀ M₁ M₂ G G', Lift G G' → (∀ g n, 2 ≤ g → 0 < M₂ g n) →
  field_degree_bound_condition G M₁ → positivity_number_field_polynomial_condition G → positivity_number_field_polynomial_bound G → number_field_polynomial_criterion_3 G → valuation_error_control M₂ G → number_field_valuation_comparison_condition_1 G →
    uniform_matrix_bound (fun g n => M₁ (max g 2) * M₂ (max g 2) (height_margin_inequality (max g 2) n)) fun g n M d => G' (g + n + M + d)

end w_arith.AbelianHeights_1.GradedOperatorExpansion
