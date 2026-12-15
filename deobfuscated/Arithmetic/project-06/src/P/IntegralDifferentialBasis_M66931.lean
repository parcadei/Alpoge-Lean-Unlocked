module
public import P.ExplicitInequalities_M91314
public import P.UniformTestBounds_M41613

@[expose] public section

noncomputable section
namespace w_arith.polynomial_submodule_integrality_condition
open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.EffectiveHeightBounds.HeightTransfer_1
open w_arith.V.SchemeSetting_1 w_arith.MonotoneChainCompleteness w_arith.NumberFieldProjectiveHeights Real

def bounded_parameter_specialization (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e : ℕ) {s : ℕ} (t : Fin s → P.K) (b : P.K) : Prop :=
  height_index_condition g P T ∧ GeometricAuxiliaryHypotheses.admissible_multi_index P T ∧ s ≤ g ∧ e ≤ g ∧ (∀ j, Alg_102 g (P.x ∘ T) (t j)) ∧
    Alg_102 g (P.x ∘ T) b ∧ b ≠ 0 ∧ ∀ O : ValuationSubring P.K, IsDivisorial_1 ℚ P.n O → rationals_and_tuple_mem_valuation_subring O t →
      ∃ u : Fin P.n → P.K, (∀ l, O.valuation (u l) = 1) ∧ 1 ≤ O.valuation (b * P.der_117 u ^ e)

def IntegralDifferentialBasis (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (u : Fin P.n → P.K) : Prop :=
  (∀ l, Alg_102 g (P.x ∘ T) (u l)) ∧ P.der_117 u ≠ 0

open Classical in
def local_coordinate_height_1 (P : Pair) {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) (w : Place_1 F) : ℝ :=
  if ∃ v, w = .inr v ∧ AffineRatioCover.finite_place_point_condition_1 P y v then w.log_residue_norm else 0

variable (G : ℕ → ℕ)

def number_field_valuation_hypothesis_4 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e s : ℕ) (t : Fin s → P.K) (b : P.K)
  (O : ValuationSubring P.K) (u : Fin P.n → P.K), bounded_parameter_specialization g P T e t b → rationals_and_tuple_mem_valuation_subring O t → IntegralDifferentialBasis g P T u →
  (∀ l, O.valuation (u l) = 1) → 1 ≤ O.valuation (b * P.der_117 u ^ e) ∨ ∃ u', IntegralDifferentialBasis (G g) P T u' ∧
    (∀ l, O.valuation (u' l) = 1) ∧ O.valuation (P.der_117 u) < O.valuation (P.der_117 u')

def siegel_scale_estimate : Prop := ∀ (E : FinitelyIndexedField) (g : ℕ) (F : Type) [Field F] [NumberField F] (z : FieldValuedPoint E.K F) (w : FinitePlace F),
  Fintype.card E.τ ≤ g → point_complexity_bound (G g) E.y z → Place_1.bound (.inr w) (counting_profile_condition_factorial (G g)) = 1 →
    ∃ O : ValuationSubring E.K, (∀ q : ℚ, (q : E.K) ∈ O) ∧ ∀ x, Alg_102 g E.y x →
      (x ∈ O ↔ w (z.val x) ≤ 1) ∧ (O.valuation x < 1 ↔ w (z.val x) < 1)

def valuation_growth_principle (Q : ℕ → Prop) : Prop := ∀ (g L : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e s : ℕ) (t : Fin s → P.K)
  (b : P.K) (u : Fin P.n → P.K), Q L → L ≤ g → bounded_parameter_specialization g P T e t b → IntegralDifferentialBasis g P T u →
  ∀ (F : Type) [Field F] [NumberField F] (z : FieldValuedPoint P.K F) (w : FinitePlace F), point_complexity_bound (G g) (P.x ∘ T) z →
    Place_1.bound (.inr w) (counting_profile_condition_factorial (G g)) = 1 → (∀ j, w (z.val (t j)) ≤ 1) → (∀ l, w (z.val (u l)) = 1) →
      ∃ u', IntegralDifferentialBasis (G g) P T u' ∧ (∀ l, w (z.val (u' l)) = 1) ∧
        (1 ≤ w (z.val b) * w (z.val (P.der_117 u')) ^ e ∨
          exp (L * Place_1.log_residue_norm (.inr w)) * w (z.val (P.der_117 u)) ≤ w (z.val (P.der_117 u')))

def finite_place_valuation_bound : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e s : ℕ) (t : Fin s → P.K) (b : P.K),
  bounded_parameter_specialization g P T e t b → ∀ (F : Type) [Field F] [NumberField F] (z : FieldValuedPoint P.K F) (w : Place_1 F),
    point_complexity_bound (G g) (P.x ∘ T) z → (∀ j, w.norm (z.val (t j)) ≤ 1) → ∃ u, IntegralDifferentialBasis (G g) P T u ∧
      -log (w.norm (z.val b)) ≤ e * (log (w.norm (z.val (P.der_117 u))) - local_height_1 w (z.val ∘ u)) +
        log (w.bound (counting_profile_condition_factorial (G g))) +
          (log⁺ (w.norm (z.val b))⁻¹ + 2 * e * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (g + 1)

def local_height_bound_via_jacobian : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K),
  height_pair_condition_1 g P T m k f → GeometricAuxiliaryHypotheses.admissible_multi_index P T → (∀ i, height_pair_condition P m k (f i)) → f ≠ 0 →
  ∀ (F : Type) [Field F] [NumberField F] (z : FieldValuedPoint P.K F) (w : Place_1 F), point_complexity_bound (G g) (P.x ∘ T) z →
    ∃ u, IntegralDifferentialBasis (G g) P T u ∧ log (⨆ i, w.norm (z.val (f i))) - k * log (⨆ b, w.norm (z.val (P.x b))) ≤
      m * (log (w.norm (z.val (P.der_117 u))) - local_height_1 w (z.val ∘ u) + local_coordinate_height_1 P (z.val ∘ P.x) w) +
        log (w.bound (counting_profile_condition_factorial (G g))) +
          (∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (g + 1)

def exceptional_or_bounded_point_lift : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)), height_index_condition g P T →
  ∀ (F : Type) [Field F] (y : Fin (P.M + 1) → F), Specialises_1 P.x y → Exceptional_1 (G g) (y ∘ T) ∨
    ∃ z : FieldValuedPoint P.K F, point_complexity_bound g (P.x ∘ T) z ∧ z.val ∘ P.x = y

def finite_support_log_norm_sum_bound : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K),
  height_pair_condition_1 g P T m k f → GeometricAuxiliaryHypotheses.admissible_multi_index P T → (∀ i, Alg_102 (G g) (P.x ∘ T) (f i)) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : FieldValuedPoint P.K F), point_complexity_bound (G g) (P.x ∘ T) z →
      let c := fun w : Place_1 F =>
        ∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))
      c.support.Finite ∧ ∑ᶠ w, c w ≤ G g * (finrank ℚ F + logHeight (z.val ∘ P.x))

def exceptional_or_specialization_height_bound : Prop := ∀ e err, valuation_error_condition_1 e err → ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ)
  (f : Fin N → P.K), height_pair_condition_1 g P T m k f → GeometricAuxiliaryHypotheses.admissible_multi_index P T → (∀ i, height_pair_condition P m k (f i)) → f ≠ 0 →
  ∀ (F : Type) [Field F] [NumberField F] (z : FieldValuedPoint P.K F), point_complexity_bound (e (G g) (finrank ℚ F) + G g) (P.x ∘ T) z →
    Exceptional_1 (e (G g) (finrank ℚ F)) (z.val ∘ P.x ∘ T) ∨ logHeight (z.val ∘ f) / finrank ℚ F ≤
      m * P.projective_height_1 (z.val ∘ P.x) + (k + 1 / (g + 1) : ℝ) * (logHeight (z.val ∘ P.x) / finrank ℚ F) +
        (m * err (G g) (finrank ℚ F) (log |(discr F : ℝ)|) / finrank ℚ F + G g)

def valuation_bound_lift : Prop := polynomial_expansion_condition_2 → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → Sub_100 G → UniformTestBounds G → number_field_valuation_hypothesis_4 G'
def normalized_valuation_condition_1 : Prop := ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → adapted_basis_valuation_condition G → number_field_valuation_condition_174 G → siegel_scale_estimate G'
def valuation_integrality_condition_6 : Prop := ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → siegel_scale_estimate G → number_field_valuation_hypothesis_4 G → valuation_growth_principle G' (· = 1)
def integral_submodule_lift_1 : Prop := AbsoluteValueExtensionLaws → ∀ G G', theta_locus_at 1 G G' → valuation_growth_principle G (· = 1) → valuation_growth_principle G' fun _ => True
def finite_place_bound_of_valuation_growth : Prop := AbsoluteValueExtensionLaws → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → ArithmeticValuations.local_jacobian_norm_lower_bound G →
  valuation_growth_principle G (fun _ => True) → finite_place_valuation_bound G'
def local_valuation_bound_of_finite_place_bound : Prop := AbsoluteValueExtensionLaws → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → finite_support_log_norm_sum_bound G → ArithmeticValuations.local_jacobian_norm_lower_bound G →
  finite_place_valuation_bound G → local_height_bound_via_jacobian G'
def arithmetic_valuation_condition_4 : Prop := ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → adapted_basis_valuation_condition G → Field.log_height_bound_of_nonvanishing G →
  exceptional_or_bounded_point_lift G'
def lifted_basis_valuation_condition_1 : Prop := AbsoluteValueExtensionLaws → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → quot_of_size_height_bound G → finite_support_log_norm_sum_bound G'
def lifted_basis_valuation_condition_2 : Prop := AbsoluteValueExtensionLaws → AffineRatioCover.arithmetic_mv_polynomial_condition_1 → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → finite_support_log_norm_sum_bound G →
  local_height_bound_via_jacobian G → exceptional_or_specialization_height_bound G'
def lifted_basis_number_field_valuation_condition : Prop := ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → finite_support_log_norm_sum_bound G → exceptional_or_bounded_point_lift G → exceptional_or_specialization_height_bound G →
  (number_field_valuation_condition_13 G → height_comparison_principle G') ∧ (number_field_local_bound_10 G → degree_height_condition_1 G')
def lifted_basis_valuation_bound : Prop := ∀ G G', Lift G G' → Lang_1.prime_power_specialization_condition G →
  (height_comparison_principle G → bombieri_lang_height_condition_5 G') ∧ (degree_height_condition_1 G → bombieri_lang_height_condition_1 G')
def local_valuation_bound_4 : Prop := bombieri_lang_conjecture_17 → bombieri_lang_condition_4 → bombieri_lang_conjecture_15 → ArithmeticValuations.finite_place_condition →
  ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → bombieri_lang_height_condition_5 G → SchemeSetting_1.bombieri_lang_growth G'

end w_arith.polynomial_submodule_integrality_condition
