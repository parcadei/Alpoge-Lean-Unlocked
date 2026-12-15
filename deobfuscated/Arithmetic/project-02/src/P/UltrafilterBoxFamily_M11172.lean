module
public import P.FinitePlaceHeight_M52505
public import P.GeneratingPointData_M79251
public import P.GrowthDualityHypotheses_M48503

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField Height Module MvPolynomial GeneratedCotangent_1 w_arith.V w_arith.V.EffectiveForm_1

def mv_polynomial_parameter_condition (g : ℕ) {γ k : Type} [Field k] (c : γ → k) {r : ℕ} (p : MvPolynomial (Fin (r + 1)) k) : Prop :=
  ∃ q : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ, Bounded_1 g q ∧ aeval (Sum.elim (fun j => C (c j)) X) q = p

def combine_selected_coordinates {γ k K : Type} [Field k] [Field K] [Algebra k K] (c : γ → k) (U : Finset γ) {r : ℕ}
    (ξ : Fin (r + 1) → K) (T : Finset (Fin (r + 1))) : U ⊕ T → K :=
  Sum.elim (fun j => algebraMap k K (c j)) fun t => ξ t

def HomogeneousCoefficientSystem.GeneratingPointData.homogeneous_chart_data {γ k : Type} [Fintype γ] [Field k] [CharZero k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : HomogeneousCoefficientSystem ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
    {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} (Φ : ω.GeneratingPointData o ξ) (g : ℕ) (c : γ → k) (U : Finset γ)
    (T : Finset (Fin (r + 1))) : Prop :=
  gen c = ⊤ ∧ Fintype.card γ + r + ω.g + 1 ≤ g ∧ (∀ a b l, mv_polynomial_parameter_condition g c (ω.c a b l)) ∧
    (∃ a : Fin Φ.n → Fin ω.g, ∀ i j, Φ.e i (a j) = if i = j then 1 else 0) ∧
    AlgebraicIndependent ℚ (combine_selected_coordinates c U ξ T) ∧ (∀ j, Alg_102 g (fun j : U => c j) (c j)) ∧
    ∀ l, Alg_102 g (combine_selected_coordinates c U ξ T) (ξ l) ∧ ∀ i, Alg_102 g (combine_selected_coordinates c U ξ T) (Φ.D i (ξ l))

def point_preserves_bounded_nonvanishing (g : ℕ) {τ K F : Type} [Field K] [Field F] (y : τ → K) (z : w_arith.V.FieldValuedPoint K F) : Prop :=
  ∀ a, Alg_102 g y a → a ∈ z.A ∧ (a ≠ 0 → z.val a ≠ 0)

variable (G G' : ℕ → ℕ)

def specialization_point_lifting : Prop :=
  ∀ (E : FinitelyIndexedField) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K), E.Inv_100 g w → gen w = ⊤ →
    ∃ h : MvPolynomial ι ℤ, Bounded_1 (G g) h ∧ aeval w h ≠ 0 ∧ ∀ (F : Type) [Field F] (w' : ι → F), Specialises_1 w w' →
      aeval w' h ≠ 0 → ∃ z : w_arith.V.FieldValuedPoint E.K F, point_preserves_bounded_nonvanishing g E.y z ∧ ∀ l, z.val (w l) = w' l

def UltrafilterBoxFamily : Prop :=
  ∀ (E : FinitelyIndexedField) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K), E.Inv_100 g w → ∀ (L : Type) [Field L] [CharZero L]
    (x : ι → L), (∀ h : MvPolynomial ι ℤ, Bounded_1 (G g) h → aeval w h = 0 → aeval x h = 0) → Specialises_1 w x

def specialization_absolute_value_bounds : Prop :=
  ∀ (E : FinitelyIndexedField) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (y : ι → E.K) (f : E.K), E.Inv_100 g c →
    E.Inv_100 g y → Alg_102 g E.y f → (∀ O : ValuationSubring E.K, (∀ a ∈ gen c, a ∈ O) → (∀ i, y i ∈ O) → f ∈ O) →
    ∀ (F : Type) [Field F] (z : w_arith.V.FieldValuedPoint E.K F), point_preserves_bounded_nonvanishing (G g) E.y z →
      ∀ (w : AbsoluteValue F ℝ) (μ ν : ℝ), 1 ≤ μ → 1 ≤ ν → (∀ i, w (z.val (y i)) ≤ μ) →
        (∀ a, Quo_100 (G g) c a → a ∈ z.A → w (z.val a) ≤ ν) →
        w (z.val f) ≤ G g * ν * μ ^ G g ∧ (IsNonarchimedean w → w (z.val f) ≤ ν * μ ^ G g)

def HomogeneousCoefficientSystem.system_height {γ k F : Type} [Fintype γ] [Field k] [Field F] [NumberField F] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : HomogeneousCoefficientSystem ρ) (G : ℕ → ℕ) (g : ℕ) (c : γ → F) (x : Fin (r + 1) → F) : ℝ :=
  (1 / (g + 1) : ℝ) * logHeight x + G g * (ω.filtered_finite_place_log_norm_sum x + ∑ j, logHeight₁ (c j)) +
    G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def archimedean_bound_condition_2 : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous_1 ρ → ∀ (ω : HomogeneousCoefficientSystem ρ) (_ : ω.CompleteProjectiveAdditionLaws), ω.IntegralSubsetMonomials →
    ω.Closed_1 → effective_coset_condition_1 g θ ρ ω → ∀ (K : Type) [Field K] [CharZero K] [Algebra k K] (o : Fin (r + 1))
      (ξ : Fin (r + 1) → K), ω.normalized_at o ξ →
      ∃ (Φ : ω.GeneratingPointData o ξ) (T : Finset (Fin (r + 1))), Φ.homogeneous_chart_data (G g) (fun _ : Unit => θ) ∅ T

def nonarchimedean_bound_condition_1 : Prop :=
  ∀ (g : ℕ) (γ k : Type) [Fintype γ] [Field k] [CharZero k] (c : γ → k) (r : ℕ) (ι : Type)
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous_1 ρ → ∀ (ω : HomogeneousCoefficientSystem ρ) (K : Type) [Field K] [CharZero K]
    [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (Φ : ω.GeneratingPointData o ξ) (U : Finset γ)
    (T : Finset (Fin (r + 1))), Φ.homogeneous_chart_data g c U T →
    ∀ (F : Type) [Field F] [NumberField F] (z : w_arith.V.FieldValuedPoint K F), point_preserves_bounded_nonvanishing (G g) (combine_selected_coordinates c U ξ T) z → ∀ a b,
      adelic_height (B := Option {β : K × Fin Φ.n // Alg_102 g (combine_selected_coordinates c U ξ T) β.1 ∧ Φ.D β.2 β.1 ≠ 0})
        (fun β => β.elim 1 fun β => z.val (Φ.D β.1.2 β.1.1 / β.1.1)) (fun β (_ : Unit) => β.elim 1 fun β => z.val β.1.1)
        a b ≤ ω.system_height G g (fun j => z.val (algebraMap k K (c j))) fun l => z.val (ξ l)

def global_height_condition_5 : Prop :=
  ∀ (g : ℕ) (γ k : Type) [Fintype γ] [Field k] [CharZero k] (c : γ → k) (r : ℕ) (ι : Type)
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous_1 ρ → ∀ (ω : HomogeneousCoefficientSystem ρ) (K : Type) [Field K] [CharZero K]
    [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (Φ : ω.GeneratingPointData o ξ) (U : Finset γ)
    (T : Finset (Fin (r + 1))), Φ.homogeneous_chart_data g c U T → ω.homogeneous_point_condition o ξ →
    ∀ (ι' : Type) (σ : ι' → MvPolynomial (Fin (r + 1)) k), (∀ i, mv_polynomial_parameter_condition g c (σ i)) → ω.pointed_polynomial_condition o ξ σ →
    ∀ (O : ValuationSubring K) (b : Fin (r + 1)), (∀ a, algebraMap k K a ∈ O) → ξ b ≠ 0 → (∀ l, ξ l / ξ b ∈ O) →
      (∀ i, O.valuation (aeval (fun l => ξ l / ξ b) (σ i)) < 1) →
      ∃ u i, Alg_102 (G g) (combine_selected_coordinates c U ξ T) u ∧ Φ.D i u / u ∉ O

def exists_unit_with_derivative_not_mem : Prop :=
  ∀ (g : ℕ) (γ k : Type) [Fintype γ] [Field k] [CharZero k] (c : γ → k) (r : ℕ) (ι : Type)
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous_1 ρ → ∀ (ω : HomogeneousCoefficientSystem ρ) (K : Type) [Field K] [CharZero K]
    [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (Φ : ω.GeneratingPointData o ξ) (U : Finset γ)
    (T : Finset (Fin (r + 1))), Φ.homogeneous_chart_data g c U T → ∀ b, ω.Λ b = ∅ → ξ b ≠ 0 →
    ∀ (ι' : Type) [Fintype ι'] (τ : ι' → MvPolynomial (Fin (r + 1)) k), Fintype.card ι' ≤ g →
    (∀ i, Alg_102 g (combine_selected_coordinates c U ξ T) (aeval (fun l => ξ l / ξ b) (τ i))) →
    (∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L), is_specialization_over k (fun l => ξ l / ξ b) x →
      (∀ i, aeval x (τ i) = 0) → Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Φ.n) →
    ∀ O : ValuationSubring K, (∀ a, algebraMap k K a ∈ O) → (∀ l, ξ l / ξ b ∈ O) →
      (∀ i, O.valuation (aeval (fun l => ξ l / ξ b) (τ i)) < 1) →
      ∃ u i, Alg_102 (G g) (combine_selected_coordinates c U ξ T) u ∧ u ∈ O ∧ u⁻¹ ∈ O ∧ Φ.D i u ∉ O

def finite_place_system_height_bound : Prop :=
  ∀ (g : ℕ) (γ k : Type) [Fintype γ] [Field k] [CharZero k] (c : γ → k) (r : ℕ) (ι : Type)
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous_1 ρ → ∀ (ω : HomogeneousCoefficientSystem ρ) (K : Type) [Field K] [CharZero K]
    [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (Φ : ω.GeneratingPointData o ξ) (U : Finset γ)
    (T : Finset (Fin (r + 1))), Φ.homogeneous_chart_data g c U T → ω.homogeneous_point_condition o ξ →
    ∀ (ι' : Type) [Fintype ι'] (σ : ι' → MvPolynomial (Fin (r + 1)) k) (e : ℕ), (∀ i, (σ i).IsHomogeneous e) →
    Fintype.card ι' ≤ g → (∀ i, mv_polynomial_parameter_condition g c (σ i)) → ω.pointed_polynomial_condition o ξ σ →
    ∀ (F : Type) [Field F] [NumberField F] (z : w_arith.V.FieldValuedPoint K F), point_preserves_bounded_nonvanishing (G g) (combine_selected_coordinates c U ξ T) z → ∀ V : Finset (FinitePlace F),
      finite_place_height e (fun l => z.val (ξ l)) (fun i => z.val (aeval ξ (σ i))) V ≤
        G g * ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) +
          ω.system_height G g (fun j => z.val (algebraMap k K (c j))) fun l => z.val (ξ l)

def sum_neg_log_eval_le_system_height : Prop :=
  ∀ (g : ℕ) (γ k : Type) [Fintype γ] [Field k] [CharZero k] (c : γ → k) (r : ℕ) (ι : Type)
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous_1 ρ → ∀ (ω : HomogeneousCoefficientSystem ρ) (K : Type) [Field K] [CharZero K]
    [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (Φ : ω.GeneratingPointData o ξ) (U : Finset γ)
    (T : Finset (Fin (r + 1))), Φ.homogeneous_chart_data g c U T → ∀ b, ω.Λ b = ∅ → ξ b ≠ 0 →
    ∀ (ι' : Type) [Fintype ι'] (τ : ι' → MvPolynomial (Fin (r + 1)) k), Fintype.card ι' ≤ g →
    (∀ i, Alg_102 g (combine_selected_coordinates c U ξ T) (aeval (fun l => ξ l / ξ b) (τ i))) →
    (∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L), is_specialization_over k (fun l => ξ l / ξ b) x →
      (∀ i, aeval x (τ i) = 0) → Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Φ.n) →
    ∀ (F : Type) [Field F] [NumberField F] (z : w_arith.V.FieldValuedPoint K F), point_preserves_bounded_nonvanishing (G g) (combine_selected_coordinates c U ξ T) z → ∀ V : Finset (FinitePlace F),
      (∀ w ∈ V, ∀ l, w (z.val (ξ l / ξ b)) ≤ 1) →
      ∑ w ∈ V, -Real.log (⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i)))) ≤
        ω.system_height G g (fun j => z.val (algebraMap k K (c j))) fun l => z.val (ξ l)

def system_height_local_lower_bound : Prop :=
  ∀ (g : ℕ) (γ k : Type) [Fintype γ] [Field k] [CharZero k] (c : γ → k) (r : ℕ) (ι : Type)
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous_1 ρ → ∀ (ω : HomogeneousCoefficientSystem ρ) (K : Type) [Field K] [CharZero K]
    [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (Φ : ω.GeneratingPointData o ξ) (U : Finset γ)
    (T : Finset (Fin (r + 1))), Φ.homogeneous_chart_data g c U T → ∀ b, ω.Λ b = ∅ → ξ b ≠ 0 →
    ∀ s : MvPolynomial (Fin (r + 1)) k, mv_polynomial_parameter_condition g c s → aeval (fun l => ξ l / ξ b) s ≠ 0 →
    (RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) ⊔ Ideal.span {s}).IsRadical →
    ∀ (F : Type) [Field F] [NumberField F] (z : w_arith.V.FieldValuedPoint K F), point_preserves_bounded_nonvanishing (G g) (combine_selected_coordinates c U ξ T) z → ∀ V : Finset (FinitePlace F),
      (∀ w ∈ V, ∀ l, w (z.val (ξ l / ξ b)) ≤ 1) →
      ∑ w ∈ V, (-Real.log (w (z.val (aeval (fun l => ξ l / ξ b) s))) -
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤
        ω.system_height G g (fun j => z.val (algebraMap k K (c j))) fun l => z.val (ξ l)

def projective_chart_derivation_formula : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous_1 ρ →
    ∀ (ω : HomogeneousCoefficientSystem ρ) (_ : ω.CompleteProjectiveAdditionLaws), ω.IntegralSubsetMonomials → ω.Closed_1 → ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1))
      (ζ : Fin (r + 1) → K), ω.normalized_at o ζ → ∀ b, ω.Λ b = ∅ →
      ∃ d : Fin ω.g → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k, ∀ (L : Type) [Field L] [Algebra k L]
        (x : Fin (r + 1) → L), ω.projective_chart_condition_1 b x → ∀ (D : Derivation k L L) l,
          D (x l) = ∑ a, ω.value_1 a b x D * aeval x (d a l)

def absolute_value_condition_4 : Prop := ∀ G G', theta_locus_at 1 G G' → GrowthDualityHypotheses G → specialization_point_lifting G'
def has_absolute_value : Prop := ∀ G G', theta_locus_at 1 G G' → GrowthDualityHypotheses G → Pol_100.siegel_family_integral_extension_condition G → UltrafilterBoxFamily G'
def absolute_value_bound_of_growth_duality : Prop := ∀ G G', theta_locus_at 1 G G' → GrowthDualityHypotheses G → specialization_absolute_value_bounds G'
def archimedean_bound_of_growth_duality : Prop := generating_point_data_of_normalized → ∀ G G', Num_100 G → GrowthDualityHypotheses G → growth_duality_valuation_comparison G G' → archimedean_bound_condition_2 G'
def growth_duality_lift : Prop := ∀ G G', theta_locus_at 1 G G' → GrowthDualityHypotheses G → nonarchimedean_bound_condition_1 G'
def ultrafilter_box_absolute_value_condition : Prop := ∀ G G' G'', theta_locus_at 1 G G' → theta_locus_at 1 G' G'' → GrowthDualityHypotheses G → UltrafilterBoxFamily G → growth_duality_valuation_comparison G G' → global_height_condition_5 G''
def is_bounded_abs_val : Prop := ∀ G G' G'', theta_locus_at 1 G G' → theta_locus_at 1 G' G'' → GrowthDualityHypotheses G → UltrafilterBoxFamily G → growth_duality_valuation_comparison G G' → exists_unit_with_derivative_not_mem G''
def is_equivalent_abs_val : Prop :=
  ∀ G G', theta_locus_at 1 G G' → GrowthDualityHypotheses G → specialization_absolute_value_bounds G → nonarchimedean_bound_condition_1 G → global_height_condition_5 G → finite_place_system_height_bound G'
def has_absolute_value_bound : Prop :=
  ∀ G G', theta_locus_at 1 G G' → GrowthDualityHypotheses G → specialization_absolute_value_bounds G → nonarchimedean_bound_condition_1 G → exists_unit_with_derivative_not_mem G → sum_neg_log_eval_le_system_height G'
def is_normalized_abs_val : Prop :=
  ∀ G G', theta_locus_at 1 G G' → GrowthDualityHypotheses G → nonarchimedean_bound_condition_1 G → sum_neg_log_eval_le_system_height G → system_height_local_lower_bound G'
def height_bound_of_growth_duality : Prop := ∀ G G', theta_locus_at 1 G G' → GrowthDualityHypotheses G → specialization_point_lifting G → archimedean_bound_condition_2 G → finite_place_system_height_bound G →
  sum_neg_log_eval_le_system_height G → system_height_local_lower_bound G → growth_comparison G (faltings_coset_bound G) →
  polynomial_degree_bounds G' (faltings_coset_bound G') ∧ polynomial_height_bounds G' (faltings_coset_bound G')
def absolute_value_comparison_condition : Prop := number_field_valuation_hypothesis_2 → generating_point_data_of_normalized → projective_chart_derivation_formula
def absolute_value_bound_1 : Prop := projective_chart_derivation_formula → ∀ G G' G'', theta_locus_at 1 G G' → theta_locus_at 1 G' G'' → GrowthDualityHypotheses G →
  growth_duality_valuation_comparison G G' → full_locus_witness G → local_arithmetic_condition_2 G → integral_coordinate_derivation_witnesses G → global_valuation_bound_1 G → specialization_point_lifting G →
  finite_place_system_height_bound G → finite_place_height_discriminant_bound G'' (faltings_coset_bound G'')
def is_multiplicative_abs_val : Prop := generating_point_data_of_normalized → uniform_polynomial_bounds_2

end Corollaries_1.LogCotangent_1
