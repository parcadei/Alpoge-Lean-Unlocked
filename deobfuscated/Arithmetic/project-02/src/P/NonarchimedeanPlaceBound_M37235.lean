module
public import P.PointSubgroupData_M69911

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField Height Module MvPolynomial w_arith.V.EffectiveForm_1
variable (G G' : ℕ → ℕ)

def exists_annihilator_with_taylor_bounds : Prop :=
  ∀ (g : ℕ) (κ : Type) [Field κ] [IsAlgClosed κ] (r n : ℕ)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ) (V : Type) [AddCommGroup V]
    (c : ProjectiveLawRepresentation law V) (q : ℕ) (π : Module.End ℤ V), 2 ≤ q → r + q ≤ g → (∀ j l, (law j l).totalDegree ≤ g) →
    (∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) →
    ∀ (W : Type) [AddCommGroup W] (s : Module.End ℤ W) (f : W →+ V), (∀ w, f (s w) = π (f w)) →
      add_subgroup_condition (⊤ : AddSubgroup W) → (∀ w : W, IsOfFinAddOrder w) → (∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.Finite) →
      (∃ C : ℕ, ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.ncard ≤ C * m ^ g) →
      ∃ Φ : Polynomial ℤ, integer_polynomial_valuation_condition Φ ∧ TaylorValuationEstimates (G g) Φ ∧ ∀ w, Polynomial.aeval π Φ (f w) = 0

def number_field_valuation_condition_89 : Prop :=
  ∀ (S : SmoothHomogeneousPresentation) (g : ℕ) (θ : S.k), S.number_field_parameter_condition g θ → ∀ O : ValuationSubring S.E, S.iterated_derivative_bound O →
    ∀ (q : ℕ) (σ : S.E ≃ₐ[S.k] S.E), 2 ≤ q → q ≤ g → ramification_condition O q σ → ∃ Φ : Polynomial ℤ, integer_polynomial_valuation_condition Φ ∧
      TaylorValuationEstimates (G g) Φ ∧ ∀ u : S.G.FieldValuedPoint S.E, IsOfFinAddOrder u → S.congruent_mod_valuation O (Polynomial.aeval (S.arithmeticAction_1 σ) Φ u) 0

def finite_place_condition_41 : Prop :=
  ∀ (S : SmoothHomogeneousPresentation) (g : ℕ) (θ : S.k), S.number_field_parameter_condition g θ → ∃ V : Finset S.E, bounded_exceptional_finset (G g) V ∧
    ∀ (m : ℕ) (u : S.G.FieldValuedPoint S.E) y b, m ≠ 0 → m ≤ g → m • u = 0 → u.BaseChangeCompatibility y → y b = 1 → ∀ l, y l ∈ V

def local_height_condition_16 : Prop :=
  ∀ (S : SmoothHomogeneousPresentation) (g : ℕ) (θ : S.k), S.number_field_parameter_condition g θ → ∃ V : Finset S.E, bounded_exceptional_finset (G g) V ∧
    ∀ O : ValuationSubring S.E, (∀ t ∈ V, t ∈ O) → S.iterated_derivative_bound O

def ramification_and_value_count_bounds : Prop :=
  ∀ (g : ℕ) (k E : Type) [Field k] [NumberField k] [Field E] [Algebra k E] [IsAlgClosure k E] (V : Finset E),
    bounded_exceptional_finset g V → ∃ (p : ℕ) (O : ValuationSubring E), p.Prime ∧ g < p ∧ p ≤ G g ∧ O.valuation (p : E) < 1 ∧
      (∀ t ∈ V, t ∈ O) ∧ ∀ F : IntermediateField k E, FiniteDimensional k F →
        (∃ σ ∈ F.fixingSubgroup, ∃ q, 2 ≤ q ∧ q ≤ p ^ (finrank ℚ k * finrank k F) ∧ ramification_condition O q σ) ∧
          {γ | O.valuation (p : E) ≤ γ ∧ γ ≤ 1 ∧ ∃ a, (∀ τ ∈ F.fixingSubgroup, ramification_condition O 1 τ → τ a = a) ∧
            O.valuation a = γ}.encard ≤ (finrank ℚ k * finrank k F + 1 : ℕ)

def galois_valuation_condition_1 : Prop :=
  ∀ (g : ℕ) (ι τ E Ω : Type) [Fintype ι] [Fintype τ] [Field E] [CharZero E] [IsAlgClosed E] [Algebra.IsAlgebraic ℚ E]
    [Field Ω] [Algebra E Ω] (v : τ → Ω) (w : ι → Ω), Fintype.card ι + Fintype.card τ ≤ g → AlgebraicIndependent E v →
    (∀ l, Alg_102 g v (w l)) → ∃ (V : Finset E) (s : Finset (MvPolynomial ι E)), bounded_exceptional_finset (G g) V ∧ s.card ≤ G g ∧
      (∀ q ∈ s, q.totalDegree ≤ G g ∧ ∀ α, q.coeff α ∈ V) ∧
      ∀ (L : Type) [Field L] [Algebra E L] (x : ι → L), (∀ q ∈ s, aeval x q = 0) ↔ is_specialization_over E w x

def is_finite_valuation : Prop :=
  ∀ (S : SmoothHomogeneousPresentation) (g : ℕ) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    (Ω : Type) [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.FieldValuedPoint K) o ξ T,
    S.r + 1 ≤ g → S.field_point_coordinate_condition_1 g P o ξ T → ∀ (ι : Type) [Fintype ι] (W : ι → Ω) (T' : Finset ι) (w : ι → S.E),
    Fintype.card ι ≤ g → AlgebraicIndependent S.E (fun t : T' => W t) → projective_valuation_matrix_condition (G g) W T' w →
    ∀ (η : S.G.FieldValuedPoint Ω) (y : S.G.FieldValuedPoint S.E) (q : Fin (S.r + 1) → MvPolynomial ι S.E) (b : Fin (S.r + 1) → Ω),
      η.BaseChangeCompatibility (fun l => aeval W (q l)) → y.BaseChangeCompatibility (fun l => aeval w (q l)) → η.BaseChangeCompatibility b →
      (∀ l, Alg_102 g (fun t : T' => W t) (b l)) → y ∈ S.binary_witt_polynomials P → P.Specialises_1 S.E η

def number_field_local_bound_3 : Prop :=
  ∀ (S : SmoothHomogeneousPresentation) (g : ℕ) (θ : S.k), S.homogeneous_chart_data g θ → ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.FieldValuedPoint Ω) o ξ T,
    S.field_point_coordinate_condition_1 g P o ξ T → IsTranscendenceBasis S.E (fun t : T => ξ t) → Nonempty (S.PointSubgroupData (G g) P o ξ T)

def valuation_normalization_condition_12 : Prop :=
  ∀ (S : SmoothHomogeneousPresentation) (g : ℕ) (θ : S.k), S.number_field_parameter_condition g θ → ∀ (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (δ : S.G.FieldValuedPoint L) o b T (H : AddSubgroup (S.G.FieldValuedPoint S.E)), S.field_point_coordinate_condition_1 g δ o b T → S.binary_witt_polynomials δ = H →
    ∀ (o : Fin (S.r + 1)) (e : Fin (S.r + 1) → S.E), S.ω.projective_chart_condition_1 o e → (0 : S.G.FieldValuedPoint S.E).BaseChangeCompatibility e →
    ∃ (n : ℕ) (f : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E) (V : Finset S.E), n ≠ 0 ∧ n ≤ G g ∧
      bounded_exceptional_finset (G g) V ∧ (∀ l, e l ∈ V ∧ ∀ α, (f l).coeff α ∈ V) ∧ (∀ l, eval e (f l) = e l) ∧
      ∀ (p : S.G.FieldValuedPoint S.E) x, p.BaseChangeCompatibility x → x o = 1 → eval x (f o) ≠ 0 → ∃ p' : S.G.FieldValuedPoint S.E,
        p'.BaseChangeCompatibility (fun l => eval x (f l)) ∧ p' - n • p ∈ H ∧
          ∀ s ∈ H, ∀ y, (p + s).BaseChangeCompatibility y → y o = 1 → eval y (f o) ≠ 0 → p'.BaseChangeCompatibility fun l => eval y (f l)

def polynomial_action_difference_mem_subgroup : Prop :=
  ∀ (S : SmoothHomogeneousPresentation) (g : ℕ) (θ : S.k), S.number_field_parameter_condition g θ → ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.FieldValuedPoint Ω) o ξ T (Ψ : S.PointSubgroupData g P o ξ T),
    ∀ F : IntermediateField S.k S.E, FiniteDimensional S.k F → finrank S.k F ≤ g →
    ∃ (V : Finset S.E) (σ : S.E ≃ₐ[S.k] S.E) (Φ : Polynomial ℤ), bounded_exceptional_finset (G g) V ∧ Ψ.V ⊆ V ∧
      σ ∈ F.fixingSubgroup ∧ (∀ t ∈ V, σ t = t) ∧ integer_polynomial_valuation_condition Φ ∧ TaylorValuationEstimates (G g) Φ ∧
      ∀ (x : S.G.FieldValuedPoint S.E) w (n : ℕ), x.BaseChangeCompatibility w → projective_valuation_matrix_condition (G g) ξ T w → n ≠ 0 →
        (∀ τ ∈ F.fixingSubgroup, S.arithmeticAction_1 τ (n • x) = n • x) → ∀ τ ∈ F.fixingSubgroup, (∀ t ∈ V, τ t = t) →
          Polynomial.aeval (S.arithmeticAction_1 σ) Φ (S.arithmeticAction_1 τ x - x) ∈ Ψ.H

def factorial_iterate_preserves_submodule : Prop :=
  ∀ (E : Type) [Field E] [CharZero E] [IsAlgClosed E] (s : E ≃+* E), (∀ a, ∃ j : ℕ, j ≠ 0 ∧ (s ^ j) a = a) →
    ∀ (n : Type) [Fintype n] [DecidableEq n] (A : Matrix n n ℚ), IsUnit A → ∀ T : Submodule E (n → E),
      (∀ v ∈ T, ∃ u ∈ T, (fun i => s (v i)) = (A.map (algebraMap ℚ E)).mulVec u) →
        ∀ v ∈ T, (fun i => (s ^ (G (Fintype.card n)).factorial) (v i)) ∈ T

def nonarchimedean_place_condition : Prop :=
  ∀ (S : SmoothHomogeneousPresentation) (g : ℕ) (θ : S.k), S.homogeneous_chart_data g θ → ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.FieldValuedPoint Ω) o ξ T (Ψ : S.PointSubgroupData g P o ξ T),
    ∀ (σ : S.E ≃ₐ[S.k] S.E) (Φ : Polynomial ℤ) (x : S.G.FieldValuedPoint S.E) w, (∀ t ∈ Ψ.V, σ t = t) → Φ ≠ 0 → TaylorValuationEstimates g Φ →
      x.BaseChangeCompatibility w → projective_valuation_matrix_condition (G g) ξ T w → Polynomial.aeval (S.arithmeticAction_1 σ) Φ x ∈ Ψ.H →
        (S.arithmeticAction_1 σ ^ (G g).factorial) x - x ∈ Ψ.H

def has_bounded_valuations : Prop :=
  ∀ (S : SmoothHomogeneousPresentation) (g : ℕ) (θ : S.k), S.homogeneous_chart_data g θ → ∀ (Ω : Type) [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    (τ : Type) [Fintype τ] (v : τ → Ω) (n : ℕ) (η : Fin (n + 1) → S.G.FieldValuedPoint Ω)
    (b : Fin (n + 1) → Fin (S.r + 1) → Ω) (a : Fin (n + 1) → ℤ), Fintype.card τ + n ≤ g → AlgebraicIndependent S.E v →
    (∀ i, (η i).BaseChangeCompatibility (b i) ∧ (a i).natAbs ≤ g ∧ ∀ l, Alg_102 g v (b i l)) →
    ∃ o y, S.ω.projective_chart_condition_1 o y ∧ (∑ i, a i • η i).BaseChangeCompatibility y ∧ ∀ l, Alg_102 (G g) v (y l)

def number_field_place_condition_4 : Prop :=
  ∀ (g : ℕ) (F E : Type) [Field F] [NumberField F] [Field E] [Algebra F E] (V : Finset E), bounded_exceptional_finset g V →
    ∃ _ : NumberField (IntermediateField.adjoin F (V : Set E)), finrank F (IntermediateField.adjoin F (V : Set E)) ≤ G g ∧
      Real.log |(discr (IntermediateField.adjoin F (V : Set E)) : ℝ)| ≤
        G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def smul_action_difference_mem_subgroup : Prop :=
  ∀ (S : SmoothHomogeneousPresentation) (g : ℕ) (θ : S.k), S.number_field_parameter_condition g θ → ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.FieldValuedPoint Ω) o ξ T (Ψ : S.PointSubgroupData g P o ξ T),
    ∀ F : IntermediateField S.k S.E, FiniteDimensional S.k F → finrank S.k F ≤ g →
    ∃ (V : Finset S.E) (R : ℕ), bounded_exceptional_finset (G g) V ∧ Ψ.V ⊆ V ∧ R ≠ 0 ∧ R ≤ G g ∧
      ∀ (x : S.G.FieldValuedPoint S.E) w (n : ℕ), x.BaseChangeCompatibility w → projective_valuation_matrix_condition (G g) ξ T w → n ≠ 0 →
        (∀ τ ∈ F.fixingSubgroup, S.arithmeticAction_1 τ (n • x) = n • x) → ∀ τ ∈ F.fixingSubgroup, (∀ t ∈ V, τ t = t) →
          R • (S.arithmeticAction_1 τ x - x) ∈ Ψ.H

def has_finite_place : Prop := rational_function_extension_degree_bound → ∀ G G', theta_locus_at 1 G G' → exists_annihilator_with_taylor_bounds G'
def valuation_condition_of_theta_locus : Prop := rational_function_extension_degree_bound → finite_geometric_torsion → number_field_valuation_hypothesis_2 → witt_subtraction_valuation_condition →
  ∀ G G', theta_locus_at 1 G G' → exists_annihilator_with_taylor_bounds G → number_field_valuation_condition_89 G'
def finite_place_condition_of_bounded_valuations : Prop := ∀ G G' G'', theta_locus_at 1 G G' → theta_locus_at 1 G' G'' → GrowthDualityHypotheses G → growth_duality_valuation_comparison G G' → has_bounded_valuations G →
  is_finite_valuation G → finite_place_condition_41 G''
def number_field_finite_place_condition : Prop := ∀ G G', theta_locus_at 1 G G' → GrowthDualityHypotheses G → local_height_condition_16 G'
def place_compatibility_1 : Prop := ∀ G G', theta_locus_at 1 G G' → ramification_and_value_count_bounds G'
def finite_place_bound_2 : Prop := ∀ G G', theta_locus_at 1 G G' → GrowthDualityHypotheses G → Pol_100.siegel_family_integral_extension_condition G → prime_ideal_bound_1 G → galois_valuation_condition_1 G'
def number_field_valuation_hypothesis_8 : Prop := ∀ G G', theta_locus_at 1 G G' → GrowthDualityHypotheses G → galois_valuation_condition_1 G → is_finite_valuation G'
def has_normalized_valuation : Prop := number_field_valuation_hypothesis_2 → ∀ G G', theta_locus_at 1 G G' → GrowthDualityHypotheses G → local_arithmetic_condition_2 G → local_valuation_property G →
  galois_valuation_condition_1 G → number_field_local_bound_3 G'
def polynomial_bound_of_field_lift : Prop :=
  ∀ G G', theta_locus_at 1 G G' → GrowthDualityHypotheses G → prime_ideal_bound_1 G → normalized_homogeneous_specialization G → galois_valuation_condition_1 G → valuation_normalization_condition_12 G'
def nonarchimedean_valuation_condition : Prop := witt_subtraction_valuation_condition → WittLiftSubtractionCompatibility → valuation_product_condition → ∀ G G', theta_locus_at 1 G G' → GrowthDualityHypotheses G →
  number_field_valuation_condition_89 G → finite_place_condition_41 G → local_height_condition_16 G → ramification_and_value_count_bounds G → is_finite_valuation G → valuation_normalization_condition_12 G →
  polynomial_action_difference_mem_subgroup G'
def is_unramified_place : Prop := ∀ G G', theta_locus_at 1 G G' → factorial_iterate_preserves_submodule G'
def nonarchimedean_place_bound : Prop := theta_embedding_of_point_specialization → number_field_local_valuation_condition → ∀ G G' G'', theta_locus_at 1 G G' → theta_locus_at 1 G' G'' → GrowthDualityHypotheses G →
  growth_duality_valuation_comparison G G' → UltrafilterBoxFamily G → is_finite_valuation G → has_bounded_valuations G → factorial_iterate_preserves_submodule G → nonarchimedean_place_condition G''
def number_field_valuation_conclusion : Prop := ∀ G G', theta_locus_at 1 G G' → GrowthDualityHypotheses G → has_bounded_valuations G'
def nonarchimedean_valuation_growth_condition : Prop := ∀ G G', theta_locus_at 1 G G' → number_field_place_condition_4 G'
def is_finite_place : Prop :=
  ∀ G G', theta_locus_at 1 G G' → polynomial_action_difference_mem_subgroup G → nonarchimedean_place_condition G → smul_action_difference_mem_subgroup G'
def number_field_valuation_bound_8 : Prop := ∀ G G' G'', theta_locus_at 1 G G' → theta_locus_at 1 G' G'' → GrowthDualityHypotheses G → growth_duality_valuation_comparison G G' →
  full_locus_witness G → has_bounded_valuations G → number_field_local_bound_3 G → smul_action_difference_mem_subgroup G → local_arithmetic_condition_2 G → integral_coordinate_derivation_witnesses G →
  global_valuation_bound_1 G → number_field_place_condition_4 G → field_extension_growth_condition_1 G''

end Corollaries_1.LogCotangent_1
