module
public import P.EffectiveResolutionBounds_M80188
public import P.CoordinateLogHeightOfIndependentRatios_M65484

@[expose] public section

namespace w_arith.NumberFieldProjectiveHeights
def weierstrass_scale : ℕ → ℕ := V.EffectiveForm_1.jump_1 V.EffectiveHeightBounds.field_computation_bound_1
def height_growth_bound : ℕ → ℕ := V.EffectiveForm_1.jump_1 V.EffectiveHeightBounds.field_computation_bound
end w_arith.NumberFieldProjectiveHeights

noncomputable section
namespace w_arith.NumberFieldProjectiveHeights
open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds

def analytic_frame_condition (P : Pair) (m k : ℕ) {t N : ℕ} (u : Fin t → P.K) (f : Fin N → P.K) : Prop :=
  ∀ (O : ValuationSubring P.K) (b : Fin (P.M + 1)), (∀ q : ℚ, (q : P.K) ∈ O) → (∀ i, P.x i / P.x b ∈ O) →
    ∃ I : Fin P.n → Fin t, P.der_117 (u ∘ I) ≠ 0 ∧ (∀ i, f i / (P.x b ^ k * P.der_117 (u ∘ I) ^ m) ∈ O) ∧
      ((∃ j, O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1) → ∀ l, O.valuation (u (I l)) = 1)

def height_pair_condition_1 (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) : Prop :=
  height_index_condition g P T ∧ m + k + N ≤ g ∧ ∀ i, Quo_100 g P.x (f i / P.der_117 (P.x ∘ T) ^ m)

def MatrixNormConvexity (g : ℕ) (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) : Prop :=
  ∃ t ≤ g, ∃ u : Fin t → P.K, (∀ l, Quo_100 g P.x (u l)) ∧ analytic_frame_condition P m k u f

def exponent_error_condition (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), height_pair_condition_1 g P T m k f → MatrixNormConvexity g P m k f →
    (∀ i, Bounded_1 g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises_1 P.x y →
      Exceptional_1 (e g (finrank ℚ F)) (y ∘ T) ∨ logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.projective_height_1 y +
        (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + err g m (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def uniform_height_error_bound (Q : ℕ → ∀ (P : Pair) (_ : ℕ), (Fin (P.n + 1) → P.K) → Prop) (A : ℕ → ℕ) (e : ℕ → ℕ → ℕ)
    (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K), height_pair_condition_1 g P T m 0 f →
    Q g P m f → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises_1 P.x y →
      Exceptional_1 (e g (finrank ℚ F)) (y ∘ T) ∨
        logHeight y / finrank ℚ F ≤ A g * P.projective_height_1 y + err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def Regular_1 (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) : Prop := (∃ j, P.g j = 1) ∧ ∀ i, P.is_regular_differential m k (f i)

variable (G : ℕ → ℕ)

def height_comparison_principle : Prop := exponent_error_condition (fun g _ => G g) fun g _ d L => G (g + d) * (1 + L)
def degree_height_condition_1 : Prop := exponent_error_condition (faltings_coset_bound G) fun g m d L => m * (L / d) + G (g + d)
def bombieri_lang_height_condition_5 : Prop :=
  uniform_height_error_bound (fun g P m f => MatrixNormConvexity g P m 0 f) G (fun g _ => G g) fun g d L => G (g + d) * (1 + L)
def bombieri_lang_height_condition_1 : Prop :=
  uniform_height_error_bound (fun g P m f => MatrixNormConvexity g P m 0 f) G (faltings_coset_bound G) fun g d L => G g * (L / d) + G (g + d)
def bombieri_lang_growth : Prop :=
  uniform_height_error_bound (fun _ P m f => Regular_1 P m 0 f) (fun _ => 0) (fun g _ => G g) fun g d L => G (g + d) * (1 + L)
def growth_envelope_condition : Prop :=
  ∀ (g b : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K), height_pair_condition_1 g P T m 0 f →
    MatrixNormConvexity g P m 0 f ∨ Regular_1 P m 0 f → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ b → |discr F| ≤ b →
      {y : Fin (P.M + 1) → F | Specialises_1 P.x y ∧ ¬ Exceptional_1 (G g) (y ∘ T) ∧ P.projective_height_1 y ≤ b}.encard ≤ G (g + b)

def bombieri_lang_height_condition_2 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K),
  f ≠ 0 → GeometricAuxiliaryHypotheses.admissible_multi_index P T → height_pair_condition_1 g P T m k f → MatrixNormConvexity g P m k f →
  ∃ (n R : ℕ) (u : Fin n → Fin P.n → P.K) (𝒢 : Finset P.K), n + R ≤ G g ∧ Field.subgroup_growth_condition (G g) (P.x ∘ T) 𝒢 ∧ (∀ i, f i ∈ 𝒢) ∧
    0 < R ∧ (∀ a i, Quo_100 g P.x (u a i)) ∧ (∀ a, P.der_117 (u a) ≠ 0) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : FieldValuedPoint P.K F), (∀ y ∈ 𝒢, y ∈ z.A) →
      (fun i => z.val (f i)) ≠ 0 ∧ (∀ a, z.val (P.der_117 (u a)) ≠ 0) ∧ (∀ a i, z.val (u a i) ≠ 0) ∧
      (∃ j, aeval (fun b => z.val (P.x b)) (P.g j) ≠ 0) ∧
      ∃ (local_derivative : Fin m → InfinitePlace F → Fin n) (h_arg_5162 : Fin m → FinitePlace F → Fin n),
        AffineRatioCover.PlacewiseCoordinateData k R (fun i => z.val (f i)) (fun b => z.val (P.x b)) (fun a => z.val (P.der_117 (u a)))
          (fun a i => z.val (u a i)) (AffineRatioCover.finite_place_point_condition_1 P fun b => z.val (P.x b)) local_derivative h_arg_5162

def uniform_bounded_height_cardinality_bound : Prop := ∀ (g M : ℕ) (F : Type) [Field F] [NumberField F], M + finrank ℚ F ≤ g →
  {y : Fin (M + 1) → F | y 0 = 1 ∧ logHeight y ≤ g}.encard ≤ G g

def bombieri_lang_height_bound_6 : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), Regular_1 P m k f →
  MatrixNormConvexity (2 * (P.M + 1) ^ 2) P m k f
def pole_bound_height_hypothesis : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.is_regular_differential m k (f i)) →
  ∃ g T, height_pair_condition_1 g P T m k f ∧ MatrixNormConvexity g P m k f
def bombieri_lang_height_condition_4 : Prop := ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → HeightTransfer_1.adapted_basis_valuation_condition G → HeightTransfer_1.arithmetic_period_condition G →
  bombieri_lang_height_condition_2 G'
def lifted_basis_number_field_valuation_condition : Prop := ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → Field.log_height_bound_of_nonvanishing G → bombieri_lang_height_condition_2 G →
  (GeometricAuxiliaryHypotheses.arithmetic_mv_polynomial_condition_2 G → height_comparison_principle G') ∧ (Moc_101.finite_log_bound_arithmetic_polynomial_condition G → degree_height_condition_1 G')
def lifted_basis_valuation_bound : Prop := ∀ G G', Lift G G' → Lang_1.prime_power_specialization_condition G →
  (height_comparison_principle G → bombieri_lang_height_condition_5 G') ∧ (degree_height_condition_1 G → bombieri_lang_height_condition_1 G')
def local_valuation_bound_4 : Prop := bombieri_lang_height_bound_6 → ∀ G G', Lift G G' → bombieri_lang_height_condition_5 G → bombieri_lang_growth G'
def has_continuous_derivative : Prop := ∀ G G', Lift G G' → uniform_bounded_height_cardinality_bound G'
def height_comparison_condition_7 : Prop := ∀ G G', Lift G G' → uniform_bounded_height_cardinality_bound G → bombieri_lang_height_condition_5 G → bombieri_lang_growth G → growth_envelope_condition G'
def uniform_bombieri_lang_height_bound : Prop := pole_bound_height_hypothesis → ∀ G, (height_comparison_principle G → parameter_fiber_height_bound_condition) ∧ (Num_100 G → degree_height_condition_1 G → chart_fiber_height_condition) ∧
  (bombieri_lang_height_condition_5 G → coordinate_log_height_of_independent_ratios)

def derivation_valuation_condition : Prop := Computable weierstrass_scale ∧ height_comparison_principle weierstrass_scale ∧ bombieri_lang_height_condition_5 weierstrass_scale ∧
  bombieri_lang_growth weierstrass_scale ∧ growth_envelope_condition weierstrass_scale
def weighted_order_bound : Prop := Computable height_growth_bound ∧ degree_height_condition_1 height_growth_bound ∧ bombieri_lang_height_condition_1 height_growth_bound
def PoleBoundData : Prop := HeightTransfer_1.arithmetic_field_condition_3 → HeightTransfer_1.field_absolute_bound → Lang_1.number_field_extension_condition_10 → bombieri_lang_height_conjecture →
  bombieri_lang_height_bound_6 → bombieri_lang_height_condition_4 → lifted_basis_number_field_valuation_condition → lifted_basis_valuation_bound → local_valuation_bound_4 → has_continuous_derivative → height_comparison_condition_7 →
    (computable_field_condition → derivation_valuation_condition) ∧ (computable_field_condition_1 → weighted_order_bound)

end w_arith.NumberFieldProjectiveHeights
