module
public import P.NumberFieldCoordinateConditions_M32088
public import P.AuxiliaryRelationPolynomial_M00268
public import P.EffectiveResolutionBounds_M80188

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.GradedOperatorExpansion
open MvPolynomial w_arith.V.EffectiveForm_1 NumberField Height Module Fintype Matrix

def symmetric_span_nonsingularity : Prop := ∀ (F τ : Type) [Field F] [CharZero F] [Finite τ] (k : ℕ)
  (B : τ → Matrix (Fin k) (Fin k) F), (∀ t, (B t).IsSymm) → (∀ x, (∀ t, B t *ᵥ x = 0) → x = 0) →
    ∃ N ∈ Submodule.span F (Set.range B ∪ {N | ∃ t t' C, N = B t * C * B t' - B t' * C * B t}), N.det ≠ 0

def hilbert_growth_and_card_bound {E τ F : Type} [Fintype τ] [DecidableEq τ] [CommRing F] {g : ℕ} (B : τ → Matrix (Fin g) (Fin g) F)
    (H : E → Fin g → F) (q : τ → E × E) : F := (Matrix.of fun s t => H (q t).1 ⬝ᵥ B s *ᵥ H (q t).2).det

def independent_columns {E κ F : Type} [CommRing F] {k : ℕ} (N : E → κ → F) (col : Fin k → κ) : Prop :=
  factorial_smul_alternating_expansion N col ≠ 0 ∧ ∀ col' : Fin (k + 1) → κ, factorial_smul_alternating_expansion N col' = 0

variable (G : ℕ → ℕ)

def valuation_normalization_condition_11 : Prop := ∀ (s g : ℕ) (θ E τ F : Type) [Fintype θ] [Fintype E] [Fintype τ] [DecidableEq τ] [Field F]
  [NumberField F] (y : θ → F) (v : τ → θ → F) (H : E → Fin g → F) (B : τ → Matrix (Fin g) (Fin g) F)
  (r : θ × E × E × θ → F), card θ + card τ ≤ s → hilbert_growth_and_card_bound B H ≠ 0 → (∀ a e e', ∑ c, r (a, e, e', c) * y c = 0) →
  (∀ a e e' t, y a ^ 2 * (H e ⬝ᵥ B t *ᵥ H e') = ∑ c, r (a, e, e', c) * v t c) → y ≠ 0 →
    logHeight (hilbert_growth_and_card_bound B H) + (2 * card τ + 1) * logHeight y ≤
      logHeight (pow_dvd_of_mem_sup_span y v) + card τ * logHeight r + G s * finrank ℚ F

def valuation_extension_condition_70 : Prop := ∀ (s g k : ℕ) (E τ F : Type) [Fintype E] [Fintype τ] [DecidableEq τ] [Nonempty τ]
  [Field F] [NumberField F] (H : E → Fin g → F) (B : τ → Matrix (Fin g) (Fin g) F) (col : Fin k → τ × E) (A : ℝ),
  card E + g ≤ s → (∀ t, (B t).IsSymm) → LinearIndependent F B → Submodule.span F (Set.range H) = ⊤ →
  let N := fun e (q : τ × E) => H e ⬝ᵥ B q.1 *ᵥ H q.2
  independent_columns N col → point_family_bound H ((2 * card τ - 2) * k) A →
    hilbert_growth_and_card_bound B H ≠ 0 ∧ 2 * logHeight (factorial_smul_alternating_expansion N col) + A ≤ k * logHeight (hilbert_growth_and_card_bound B H) + G s * finrank ℚ F

def number_field_valuation_condition_159 : Prop := skolem_positivity_bound_2 fun N d n => G (N + d + n)

def integral_coordinate_ratios_and_cross_terms (p : ℕ) {α S : Type} [Field S] (O : ValuationSubring S) (x ξ : α → S) (a : α) : Prop :=
  x a ≠ 0 ∧ ∀ b, x b / x a ∈ O ∧ (x a ^ p * ξ b - x b ^ p * ξ a) / x a ^ (2 * p) ∈ O

def weighted_index_condition (s ρ b : ℕ) {ι α β γ K : Type} [Field K] [CharZero K] (w : ι → K) (θ : α → ι) (u : β → ι)
    (v : γ → ι) : Prop := ∀ (p : ℕ) [Fact p.Prime], s < p → ∀ (d : ℕ) (z : Fin d → ι → Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p),
  (∀ j, Specialises_1 w (z j)) → ∃ c : MvPolynomial ι (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p), (∀ j, aeval (z j) c ≠ 0) ∧
    ∀ (S : Type) [Field S] [Algebra (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) S] (O : ValuationSubring S) (x : ι → S) δ a,
      Specialises_1 w x → ideal_derivation_condition p (number_field_absolute_value_condition_33.witt_constraint_polynomials w) x δ → integral_coordinate_ratios_and_cross_terms p O (x ∘ θ) (fun b => δ (X (θ b))) a →
        ∀ j, ∃ i, O.valuation (aeval x c * x (v j) ^ p) ≤ O.valuation (x (u i) ^ p * x (θ a) ^ (p * ρ + b))

def scalar_tower_polynomial_relation_condition : Prop := ∀ (E : FinitelyIndexedField) (s ρ b : ℕ) (ι α β γ : Type) [Fintype ι] [Fintype α] [Fintype β] [Fintype γ]
  [Nonempty E.τ] (w : ι → E.K) (θ : α → ι) (u : β → ι) (v : γ → ι) (T : E.τ → α), E.Inv_100 s w →
  card α + card β + card γ + ρ + b ≤ s → w ∘ θ ∘ T = E.y → (∃ a, w (θ a) = 1) → w ∘ u ≠ 0 → w ∘ v ≠ 0 →
  weighted_index_condition s ρ b w θ u v → ∀ (F : Type) [Field F] [NumberField F] (x : ι → F), finrank ℚ F ≤ s →
    Specialises_1 w x → Exceptional_1 (G s) (x ∘ θ ∘ T) ∨ logHeight (x ∘ v) ≤ logHeight (x ∘ u) + ρ * logHeight (x ∘ θ) +
      (logHeight (x ∘ u) + logHeight (x ∘ θ) + Real.log |(discr F : ℝ)|) / (s + 1) + G s

structure DifferentialCoordinateSystem (s : ℕ) (E : FinitelyIndexedField) [DecidableEq E.τ] {ι F : Type} [Fintype ι] [Field F] (w : ι → E.K) (a₀ : ι)
    (T : E.τ → ι) (aev_100 : E.τ → Derivation ℚ E.K E.K) (x : ι → F) (v : E.τ → ι → F) : Prop where
  pro_100 : E.Inv_100 s w
  one : w a₀ = 1
  free : w ∘ T = E.y
  dual : ∀ t t', aev_100 t (E.y t') = if t = t' then 1 else 0
  derivation_minor_specialises : Specialises_1 (Sum.elim w fun q : E.τ × ι => aev_100 q.1 (w q.2)) (Sum.elim x fun q => v q.1 q.2)

def eventual_prime_scale_difference_bound : Prop := ∀ (s g b k : ℕ) (𝒞 : Cone) (𝓗 : ConePolynomialSystem 𝒞 g) (E : FinitelyIndexedField) [DecidableEq E.τ] [Nonempty E.τ]
  (F : Type) [Field F] [NumberField F] (w : 𝒞.θ ⊕ 𝒞.η → E.K) a₀ (T : E.τ → 𝒞.θ) aev_100 (x : 𝒞.θ ⊕ 𝒞.η → F) v E₀
  (col : Fin k → E.τ × 𝓗.E), 𝓗.Sized_1 s → 𝓗.EquivariantRadialContraction → b ≤ s → 𝓗.IndexedCoordinateData b s → finrank ℚ F ≤ s →
  DifferentialCoordinateSystem s E w (.inl a₀) (.inl ∘ T) aev_100 x v → 𝓗.parameter_solution_condition w → aeval w (𝓗.D E₀) ≠ 0 → (∃ f, aeval w (𝒞.W f) ≠ 0) →
  independent_columns (fun e q => 𝓗.conjugate_dual_list_criterion w a₀ (fun l => aev_100 q.1 (w l)) e q.2) col →
  let π := factorial_smul_alternating_expansion (fun e (q : E.τ × 𝓗.E) => 𝓗.conjugate_dual_list_criterion x a₀ (v q.1) e q.2) col
  Exceptional_1 (G s) (x ∘ .inl ∘ T) ∨ logHeight (fun E => aeval x (𝓗.D E)) +
    (g - k) * logHeight (fun f => aeval x (𝒞.W f)) ≤ logHeight π + (g - k) * (𝒞.k₁ + 1) * logHeight (x ∘ .inl) +
      (logHeight π + logHeight (x ∘ .inl) + Real.log |(discr F : ℝ)|) / (s + 1) + G s

def finite_place_condition_18 : Prop := ∀ (s : ℕ) (θ : Type) [Fintype θ] (E : FinitelyIndexedField) [DecidableEq E.τ] (L L' : Type) [Field L]
  [NumberField L] [Field L'] [NumberField L'] [Algebra L L'] (w : θ → E.K) a₀ T aev_100 (y : θ → L) (v : E.τ → θ → L'),
  finrank ℚ L ≤ s → DifferentialCoordinateSystem s E w a₀ T aev_100 (algebraMap L L' ∘ y) v → Exceptional_1 (G s) (y ∘ T) ∨
    relative_height L (pow_dvd_of_mem_sup_span (algebraMap L L' ∘ y) v) ≤
      (card E.τ + 1 + 1 / (s + 1 : ℝ)) * logHeight y + Real.log |(discr L : ℝ)| + G s

def valuation_comparison_condition_46 : Prop := ∀ (s : ℕ) (ι F : Type) [Fintype ι] [DecidableEq ι] [Field F] [CharZero F] (T : Finset ι)
  (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) (a₀ : ι), card ι ≤ s → (∀ i, Bounded_1 s (ρ i)) → polynomial_coordinate_family_condition T ρ x → x a₀ = 1 →
  Exceptional_1 (G s) (fun t : T => x t) ∨ ∃ (K : Type) (_ : Field K) (_ : CharZero K) (w : ι → K)
    (h : AlgebraicIndependent ℚ fun t : T => w t) (aev_100 : T → Derivation ℚ K K) (v : T → ι → F),
      DifferentialCoordinateSystem (G s) (FinitelyIndexedField.mk K T _ h) w a₀ Subtype.val aev_100 x v

def height_margin_inequality (g n : ℕ) : ℕ := 100 * (g + 1) ^ 2 * (n + 1)

def field_family_relation_condition (P : ∀ (_ _ _ : ℕ) (θ η L L' : Type) [Fintype θ] [Fintype η] [Field L] [NumberField L] [Field L'],
    (θ → L) → (θ ⊕ η → L') → Prop) : Prop :=
  ∀ (s g n b : ℕ) (𝒞 : Cone) (𝓗 : ConePolynomialSystem 𝒞 g) (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L']
    [Algebra L L'] (y : 𝒞.θ → L) (x : 𝒞.θ ⊕ 𝒞.η → L') a₀ E₀, 𝓗.Sized_1 s → 𝓗.EquivariantRadialContraction → b + n ≤ s → 𝓗.IndexedCoordinateData b s →
    𝓗.Num_100 (height_margin_inequality g n) s y x a₀ E₀ → P s g n 𝒞.θ 𝒞.η L L' y x

def rooted_direction_relation (g n C : ℕ) {θ L : Type} [Field L] [NumberField L] (y : θ → L) : Prop :=
  2 * logHeight y ≤ ((g : ℝ) / 2 + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| + C

def SiegelGeneratorStep : Prop := field_family_relation_condition fun s g n θ η _ _ _ _ _ _ _ y x => ∀ s', s ≤ s' → ∀ (T : Finset (θ ⊕ η))
  (ρ : θ ⊕ η → MvPolynomial (θ ⊕ η) ℤ), (∀ t ∈ T, t.isLeft) → (∀ i, Bounded_1 s' (ρ i)) → polynomial_coordinate_family_condition T ρ x →
    Exceptional_1 (G s') (fun t : T => x t) ∨ rooted_direction_relation g n (G s') y

def number_field_valuation_comparison_condition_1 : Prop := field_family_relation_condition fun s g n _ _ _ _ _ _ _ _ _ y _ => rooted_direction_relation g n (G s) y

def GrowthDualityHypotheses : Prop := number_field_absolute_value_condition_33.CommonModulusApproximation_1 G ∧ number_field_absolute_value_condition_33.polynomial_jet_compatibility G ∧ number_field_absolute_value_condition_33.ValuationRingParametrization G ∧ number_field_absolute_value_condition_33.bounded_linear_noether_normalization_1 G ∧
  number_field_absolute_value_condition_33.intermediate_field_lifting G ∧ number_field_absolute_value_condition_33.integral_descent_condition G

def global_valuation_condition_2 : Prop := ∀ G G', Lift G G' → valuation_normalization_condition_11 G'
def valuation_comparison_bound_2 : Prop := ∀ G G', Lift G G' → GrowthDualityHypotheses G → V.EffectiveHeightBounds.nat_function_growth_condition_1 G → finite_place_condition_18 G'
def local_valuation_condition_11 : Prop := ∀ G G', Lift G G' → GrowthDualityHypotheses G → valuation_comparison_condition_46 G'
def real_log_bound_of_vojta_and_ratio_bounds : Prop := ∀ G G', theta_locus_at 1 G G' → SiegelGeneratorStep G → number_field_valuation_comparison_condition_1 G'

end w_arith.AbelianHeights_1.GradedOperatorExpansion
