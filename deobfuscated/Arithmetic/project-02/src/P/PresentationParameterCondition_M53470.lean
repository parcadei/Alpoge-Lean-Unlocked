import P.AdditionLawBound_M14028
import P.NonarchimedeanPlaceBound_M37235

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField Height Module MvPolynomial w_arith.V.EffectiveForm_1

def SmoothHomogeneousPresentation.presentation_parameter_condition (S : SmoothHomogeneousPresentation) (g : ℕ) (θ : S.k) : Prop :=
  S.homogeneous_chart_data g θ ∧ ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra S.k K₀) (_ : Algebra S.E K₀) (_ : IsScalarTower S.k S.E K₀)
    (Z : S.G.FieldValuedPoint K₀) (h_loc_18639 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1))),
    S.field_point_coordinate_condition_1 g Z h_loc_18639 ζ T₀ ∧ S.binary_witt_polynomials Z = Set.univ

def SmoothHomogeneousPresentation.homogeneous_point_condition_1 (S : SmoothHomogeneousPresentation) (N : ℕ) (x : S.G.FieldValuedPoint S.E) : Prop :=
  ∀ O : ValuationSubring S.E, (N : S.E)⁻¹ ∈ O → S.Integral O x

variable (G : ℕ → ℕ)

def finite_place_bound : Prop :=
  ∀ (S : SmoothHomogeneousPresentation) (g : ℕ) (θ : S.k), S.presentation_parameter_condition g θ → ∀ O : ValuationSubring S.E, S.iterated_derivative_bound O →
    (∀ u : S.G.FieldValuedPoint S.E, IsOfFinAddOrder u → S.Integral O u) →
    ∀ (q : ℕ) (σ : S.E ≃ₐ[S.k] S.E), 2 ≤ q → q ≤ g → ramification_condition O q σ → ∃ Φ : Polynomial ℤ, integer_polynomial_valuation_condition Φ ∧
      TaylorValuationEstimates (G g) Φ ∧ ∀ u : S.G.FieldValuedPoint S.E, IsOfFinAddOrder u → S.congruent_mod_valuation O (Polynomial.aeval (S.arithmeticAction_1 σ) Φ u) 0

def finite_place_condition_7 : Prop :=
  ∀ (S : SmoothHomogeneousPresentation) (g : ℕ) (θ : S.k), S.presentation_parameter_condition g θ → ∃ V : Finset S.E, bounded_exceptional_finset (G g) V ∧
    ∀ (m : ℕ) (u : S.G.FieldValuedPoint S.E) y b, m ≠ 0 → m ≤ g → m • u = 0 → u.BaseChangeCompatibility y → y b = 1 → ∀ l, y l ∈ V

def local_order_condition : Prop :=
  ∀ (S : SmoothHomogeneousPresentation) (g : ℕ) (θ : S.k), S.presentation_parameter_condition g θ → ∃ V : Finset S.E, bounded_exceptional_finset (G g) V ∧
    ∀ O : ValuationSubring S.E, (∀ t ∈ V, t ∈ O) → S.iterated_derivative_bound O

def local_valuation_condition_16 : Prop :=
  ∀ (g N : ℕ) (k E : Type) [Field k] [NumberField k] [Field E] [Algebra k E] [IsAlgClosure k E] (V : Finset E),
    N ≠ 0 → N.primeFactors.card ≤ g → bounded_exceptional_finset g V → ∃ (p : ℕ) (O : ValuationSubring E), p.Prime ∧ ¬ p ∣ N ∧
      g < p ∧ p ≤ G g ∧ O.valuation (p : E) < 1 ∧
      (∀ t ∈ V, t ∈ O) ∧ ∀ F : IntermediateField k E, FiniteDimensional k F →
        (∃ σ ∈ F.fixingSubgroup, ∃ q, 2 ≤ q ∧ q ≤ p ^ (finrank ℚ k * finrank k F) ∧ ramification_condition O q σ) ∧
          {γ | O.valuation (p : E) ≤ γ ∧ γ ≤ 1 ∧ ∃ a, (∀ τ ∈ F.fixingSubgroup, ramification_condition O 1 τ → τ a = a) ∧
            O.valuation a = γ}.encard ≤ (finrank ℚ k * finrank k F + 1 : ℕ)

def global_valuation_condition_22 : Prop :=
  ∀ (S : SmoothHomogeneousPresentation) (g : ℕ) (θ : S.k), S.presentation_parameter_condition g θ →
    ∀ (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (δ : S.G.FieldValuedPoint L) o b T (H : AddSubgroup (S.G.FieldValuedPoint S.E)), S.field_point_coordinate_condition_1 g δ o b T → S.binary_witt_polynomials δ = H →
    ∀ (o : Fin (S.r + 1)) (e : Fin (S.r + 1) → S.E), S.ω.projective_chart_condition_1 o e → (0 : S.G.FieldValuedPoint S.E).BaseChangeCompatibility e →
    ∃ (n : ℕ) (f : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E) (V : Finset S.E), n ≠ 0 ∧ n ≤ G g ∧
      bounded_exceptional_finset (G g) V ∧ (∀ l, e l ∈ V ∧ ∀ α, (f l).coeff α ∈ V) ∧ (∀ l, eval e (f l) = e l) ∧
      ∀ (p : S.G.FieldValuedPoint S.E) x, p.BaseChangeCompatibility x → x o = 1 → eval x (f o) ≠ 0 → ∃ p' : S.G.FieldValuedPoint S.E,
        p'.BaseChangeCompatibility (fun l => eval x (f l)) ∧ p' - n • p ∈ H ∧
          ∀ s ∈ H, ∀ y, (p + s).BaseChangeCompatibility y → y o = 1 → eval y (f o) ≠ 0 → p'.BaseChangeCompatibility fun l => eval y (f l)

def number_field_valuation_bound_4 : Prop :=
  ∀ (S : SmoothHomogeneousPresentation) (g N : ℕ) (θ : S.k), S.presentation_parameter_condition g θ → N ≠ 0 → N.primeFactors.card ≤ g → S.G.addition_law_bound N →
    ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.FieldValuedPoint Ω) o ξ T (Ψ : S.PointSubgroupData g P o ξ T),
    ∀ F : IntermediateField S.k S.E, FiniteDimensional S.k F → finrank S.k F ≤ g →
    ∃ (V : Finset S.E) (σ : S.E ≃ₐ[S.k] S.E) (Φ : Polynomial ℤ), bounded_exceptional_finset (G g) V ∧ Ψ.V ⊆ V ∧
      σ ∈ F.fixingSubgroup ∧ (∀ t ∈ V, σ t = t) ∧ integer_polynomial_valuation_condition Φ ∧ TaylorValuationEstimates (G g) Φ ∧
      ∀ (x : S.G.FieldValuedPoint S.E) w (n : ℕ), x.BaseChangeCompatibility w → projective_valuation_matrix_condition (G g) ξ T w → n ≠ 0 → S.homogeneous_point_condition_1 N x →
        (∀ τ ∈ F.fixingSubgroup, S.arithmeticAction_1 τ (n • x) = n • x) → ∀ τ ∈ F.fixingSubgroup, (∀ t ∈ V, τ t = t) →
          Polynomial.aeval (S.arithmeticAction_1 σ) Φ (S.arithmeticAction_1 τ x - x) ∈ Ψ.H

def valuation_product_condition_6 : Prop :=
  ∀ (S : SmoothHomogeneousPresentation) (g N : ℕ) (θ : S.k), S.presentation_parameter_condition g θ → N ≠ 0 → N.primeFactors.card ≤ g → S.G.addition_law_bound N →
    ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.FieldValuedPoint Ω) o ξ T (Ψ : S.PointSubgroupData g P o ξ T),
    ∀ F : IntermediateField S.k S.E, FiniteDimensional S.k F → finrank S.k F ≤ g →
    ∃ (V : Finset S.E) (R : ℕ), bounded_exceptional_finset (G g) V ∧ Ψ.V ⊆ V ∧ R ≠ 0 ∧ R ≤ G g ∧
      ∀ (x : S.G.FieldValuedPoint S.E) w (n : ℕ), x.BaseChangeCompatibility w → projective_valuation_matrix_condition (G g) ξ T w → n ≠ 0 → S.homogeneous_point_condition_1 N x →
        (∀ τ ∈ F.fixingSubgroup, S.arithmeticAction_1 τ (n • x) = n • x) → ∀ τ ∈ F.fixingSubgroup, (∀ t ∈ V, τ t = t) →
          R • (S.arithmeticAction_1 τ x - x) ∈ Ψ.H

def number_field_valuation_condition_9 : Prop := rational_function_extension_degree_bound → finite_geometric_torsion → number_field_valuation_hypothesis_2 → witt_subtraction_valuation_condition →
  ∀ G G', theta_locus_at 1 G G' → exists_annihilator_with_taylor_bounds G → finite_place_bound G'
def finite_place_bound_condition_1 : Prop := ∀ G G' G'', theta_locus_at 1 G G' → theta_locus_at 1 G' G'' → GrowthDualityHypotheses G → growth_duality_valuation_comparison G G' → has_bounded_valuations G →
  is_finite_valuation G → finite_place_condition_7 G''
def valuation_extension_condition_7 : Prop := ∀ G G', theta_locus_at 1 G G' → GrowthDualityHypotheses G → finite_place_condition_7 G → local_order_condition G'
def local_height_condition_2 : Prop := ∀ G G', theta_locus_at 1 G G' → ramification_and_value_count_bounds G → local_valuation_condition_16 G'
def valuation_comparison_condition_11 : Prop :=
  ∀ G G', theta_locus_at 1 G G' → GrowthDualityHypotheses G → prime_ideal_bound_1 G → normalized_homogeneous_specialization G → galois_valuation_condition_1 G → global_valuation_condition_22 G'
def place_normalization_condition_1 : Prop := witt_subtraction_valuation_condition → WittLiftSubtractionCompatibility → valuation_product_condition → ∀ G G', theta_locus_at 1 G G' → GrowthDualityHypotheses G →
  finite_place_bound G → finite_place_condition_7 G → local_order_condition G → local_valuation_condition_16 G → is_finite_valuation G → global_valuation_condition_22 G → number_field_valuation_bound_4 G'
def global_valuation_condition_3 : Prop :=
  ∀ G G', theta_locus_at 1 G G' → number_field_valuation_bound_4 G → nonarchimedean_place_condition G → valuation_product_condition_6 G'
def number_field_place_condition_8 : Prop := witt_subtraction_valuation_condition → ∀ G G' G'', theta_locus_at 1 G G' → theta_locus_at 1 G' G'' → GrowthDualityHypotheses G →
  growth_duality_valuation_comparison G G' → full_locus_witness G → has_bounded_valuations G → number_field_local_bound_3 G → valuation_product_condition_6 G → local_arithmetic_condition_2 G →
  integral_coordinate_derivation_witnesses G → polynomial_growth_condition_4 G → local_order_condition G → global_valuation_bound_1 G → number_field_place_condition_4 G → valuation_growth_condition G''

end Corollaries_1.LogCotangent_1
