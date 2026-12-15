module
public import P.GenusBound_M70335
public import P.SublatticeShiftAndTailConditions_M90049

@[expose] public section

noncomputable section
namespace w_arith.LogarithmicHeights_1
open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.SchemeSetting_1 w_arith.MonotoneChainCompleteness
open w_arith.NumberFieldProjectiveHeights w_arith.polynomial_submodule_integrality_condition Real

structure PointTransferHypotheses (s : ℕ) (N : ℕ+) (E : ℝ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) {F : Type} [Field F] [NumberField F]
    (z : FieldValuedPoint P.K F) : Prop where
  tangent_finrank_eq_trdeg_of_adjoin_eq_top : point_complexity_bound s (P.x ∘ T) z
  transfer : ∀ A B : Set P.K, (∀ x ∈ A ∪ B, Alg_102 s (P.x ∘ T) x) →
    (∀ O : ValuationSubring P.K, rationals_and_tuple_mem_valuation_subring O (fun x : A => (x : P.K)) → ∃ b ∈ B, 1 ≤ O.valuation b) →
    ∀ w : Place_1 F, (∀ x ∈ A, w.norm (z.val x) ≤ 1) → ∃ b ∈ B, 1 ≤ w.bound N * w.norm (z.val b)
  frames : ∀ (N' : ℕ+) (ℓ : Place_1 F → ℝ), ℓ.support.Finite → (∀ w, ∃ u, IntegralDifferentialBasis s P T u ∧
    ℓ w ≤ log (w.norm (z.val (P.der_117 u))) - local_height_1 w (z.val ∘ u) + log (w.bound N')) →
      ∑ᶠ w, ℓ w ≤ 1 / (s + 1) * logHeight (z.val ∘ P.x) + E + 2 * finrank ℚ F * log (N' : ℕ)

variable (a : ℕ) (G : ℕ → ℕ)

def valuation_growth_principle : Prop := ∀ (g L s : ℕ) (N : ℕ+) (E : ℝ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e r : ℕ)
  (t : Fin r → P.K) (b : P.K) (u : Fin P.n → P.K), admissible_pair_indices a P T → bounded_parameter_specialization g P T e t b → IntegralDifferentialBasis g P T u →
  G^[L] g ≤ s → ∀ (F : Type) [Field F] [NumberField F] (z : FieldValuedPoint P.K F) (w : FinitePlace F), PointTransferHypotheses s N E P T z →
    Place_1.bound (.inr w) N = 1 → (∀ j, w (z.val (t j)) ≤ 1) → (∀ l, w (z.val (u l)) = 1) →
      ∃ u', IntegralDifferentialBasis s P T u' ∧ (∀ l, w (z.val (u' l)) = 1) ∧ (1 ≤ w (z.val b) * w (z.val (P.der_117 u')) ^ e ∨
        exp (L * Place_1.log_residue_norm (.inr w)) * w (z.val (P.der_117 u)) ≤ w (z.val (P.der_117 u')))

def exists_lifted_basis_jacobian_lower_bound : Prop := ∀ (g s : ℕ) (N : ℕ+) (E : ℝ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e r n : ℕ)
  (t : Fin r → P.K) (b : Fin n → P.K), admissible_pair_indices a P T → jacobian_coordinate_condition g P T e t b → G g ≤ s →
  ∀ (F : Type) [Field F] [NumberField F] (z : FieldValuedPoint P.K F) (w : Place_1 F), PointTransferHypotheses s N E P T z →
    (∀ j, w.norm (z.val (t j)) ≤ 1) → ∃ u i, IntegralDifferentialBasis s P T u ∧ z.val (b i) ≠ 0 ∧ z.val (P.der_117 u) ≠ 0 ∧
      1 ≤ w.bound N * (w.norm (z.val (b i)) * w.norm (z.val (P.der_117 u)) ^ e)

def finite_place_valuation_bound : Prop := ∀ (g j s : ℕ) (N : ℕ+) (E : ℝ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e r : ℕ)
  (t : Fin r → P.K) (b : P.K), admissible_pair_indices a P T → bounded_parameter_specialization g P T e t b → G^[j + 1] g ≤ s →
  ∀ (F : Type) [Field F] [NumberField F] (z : FieldValuedPoint P.K F) (w : Place_1 F), PointTransferHypotheses s N E P T z →
    (∀ i, w.norm (z.val (t i)) ≤ 1) → ∃ u, IntegralDifferentialBasis s P T u ∧
      -log (w.norm (z.val b)) ≤ e * (log (w.norm (z.val (P.der_117 u))) - local_height_1 w (z.val ∘ u)) +
        (e + 1) * log (w.bound N) +
          (log⁺ (w.norm (z.val b))⁻¹ + 2 * e * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (j + 1)

def local_height_bound_via_jacobian : Prop := ∀ (g j s : ℕ) (N : ℕ+) (E : ℝ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k r : ℕ)
  (f : Fin r → P.K), admissible_pair_indices a P T → height_pair_condition_1 g P T m k f → GeometricAuxiliaryHypotheses.admissible_multi_index P T →
  (∀ i, height_pair_condition P m k (f i)) → f ≠ 0 → G^[j + 1] g ≤ s →
  ∀ (F : Type) [Field F] [NumberField F] (z : FieldValuedPoint P.K F) (w : Place_1 F), PointTransferHypotheses s N E P T z →
    ∃ u, IntegralDifferentialBasis s P T u ∧ log (⨆ i, w.norm (z.val (f i))) - k * log (⨆ b, w.norm (z.val (P.x b))) ≤
      m * (log (w.norm (z.val (P.der_117 u))) - local_height_1 w (z.val ∘ u) + local_coordinate_height_1 P (z.val ∘ P.x) w) +
        (m + 1) * log (w.bound N) +
          (∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (j + 1)

def finite_support_log_norm_sum_bound : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k r : ℕ) (f : Fin r → P.K),
  admissible_pair_indices a P T → height_pair_condition_1 g P T m k f → GeometricAuxiliaryHypotheses.admissible_multi_index P T → (∀ i, Alg_102 (G g) (P.x ∘ T) (f i)) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : FieldValuedPoint P.K F), point_complexity_bound (G g) (P.x ∘ T) z →
      let c := fun w : Place_1 F =>
        ∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))
      c.support.Finite ∧ ∑ᶠ w, c w ≤ G g * (finrank ℚ F + logHeight (z.val ∘ P.x))

def global_place_condition_1 : Prop := ∀ (g j s : ℕ) (N : ℕ+) (E : ℝ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k r : ℕ)
  (f : Fin r → P.K), admissible_pair_indices a P T → height_pair_condition_1 g P T m k f → GeometricAuxiliaryHypotheses.admissible_multi_index P T →
  (∀ i, height_pair_condition P m k (f i)) → f ≠ 0 → G^[(j + 1) * G g] g ≤ s →
  ∀ (F : Type) [Field F] [NumberField F] (z : FieldValuedPoint P.K F), PointTransferHypotheses s N E P T z → logHeight (z.val ∘ f) / finrank ℚ F ≤
    m * P.projective_height_1 (z.val ∘ P.x) + (k + 1 / (j + 1) : ℝ) * (logHeight (z.val ∘ P.x) / finrank ℚ F) +
      (m * E / finrank ℚ F + (4 * m + 2) * log (N : ℕ) + 1)

def ApproximateInvariantBounds : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (f : Fin (P.n + 1) → P.K), admissible_pair_indices a P T →
  height_index_condition g P T → (∀ i, Alg_102 g (P.x ∘ T) (f i)) → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
  ∀ (F : Type) [Field F] [NumberField F] (z : FieldValuedPoint P.K F), point_complexity_bound (G g) (P.x ∘ T) z →
    logHeight (z.val ∘ P.x) ≤ G g * (finrank ℚ F + logHeight (z.val ∘ f))

def Core (g s : ℕ) : Prop := ∃ G, SublatticeShiftAndTailConditions (g + 1) G ∧ finite_support_log_norm_sum_bound (g + 1) G ∧ global_place_condition_1 (g + 1) G ∧ ApproximateInvariantBounds (g + 1) G ∧
  G^[(2 * G (G g) + 1) * G g] g ≤ s

def valuation_error_control (s : ℕ → ℕ) (N : ℕ → ℕ+) (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)), admissible_pair_indices (g + 1) P T → height_index_condition g P T → GeometricAuxiliaryHypotheses.admissible_multi_index P T →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises_1 P.x y →
      Exceptional_1 (e g (finrank ℚ F)) (y ∘ T) ∨ ∃ z : FieldValuedPoint P.K F, z.val ∘ P.x = y ∧
        PointTransferHypotheses (s g) (N g) (err g (finrank ℚ F) (log |(discr F : ℝ)|)) P T z

def integral_submodule_lift_1 : Prop := ∀ a G G', SiegelGeneratorStep a G G' → number_field_valuation_hypothesis_4 a G → valuation_growth_principle a G'
def valuation_equivalence_condition_1 : Prop := AbsoluteValueExtensionLaws → ∀ a G G', SiegelGeneratorStep a G G' → integral_valuation_condition a G → exists_lifted_basis_jacobian_lower_bound a G'
def finite_place_bound_of_valuation_growth : Prop := AbsoluteValueExtensionLaws → ∀ a G G', SiegelGeneratorStep a G G' → exists_lifted_basis_jacobian_lower_bound a G → valuation_growth_principle a G → finite_place_valuation_bound a G'
def local_valuation_bound_of_finite_place_bound : Prop := AbsoluteValueExtensionLaws → ∀ a G G', SiegelGeneratorStep a G G' → finite_support_log_norm_sum_bound a G → exists_lifted_basis_jacobian_lower_bound a G → finite_place_valuation_bound a G →
  local_height_bound_via_jacobian a G'
def lifted_basis_valuation_condition_1 : Prop := AbsoluteValueExtensionLaws → ∀ a G G', SiegelGeneratorStep a G G' → finite_support_log_norm_sum_bound a G'
def number_field_valuation_restriction_condition : Prop := AbsoluteValueExtensionLaws → AffineRatioCover.arithmetic_mv_polynomial_condition_1 → ∀ a G G', SiegelGeneratorStep a G G' → finite_support_log_norm_sum_bound a G →
  local_height_bound_via_jacobian a G → global_place_condition_1 a G'
def submodule_group_condition_2 : Prop := ∀ a G G', SiegelGeneratorStep a G G' → ApproximateInvariantBounds a G'
def lifted_basis_number_field_valuation_condition : Prop := CommonModulusApproximation_1 → ∀ s N e err, (∀ g, Core g (s g)) → (∀ g d L, 0 ≤ L → 0 ≤ err g d L) →
  valuation_error_control s N e err → height_bound_with_error e fun g m d L => m * err g d L / d + (4 * g + 2) * log (N g : ℕ) + 1
def lifted_basis_valuation_bound : Prop := CommonModulusApproximation_1 → ∀ s N e err, (∀ g, Core g (s g)) → (∀ g d L, 0 ≤ L → 0 ≤ err g d L) →
  valuation_error_control s N e err → uniform_height_error_bound (fun _ P m f => ∀ i, height_pair_condition P m 0 (f i)) s e
    fun g d L => s g * (err g d L / d + log (N g : ℕ) + 1)
def number_field_valuation_comparison_condition : Prop := bombieri_lang_conjecture_17 → bombieri_lang_condition_4 → bombieri_lang_conjecture_15 → ArithmeticValuations.finite_place_condition →
  ∀ A e err, uniform_height_error_bound (fun _ P m f => ∀ i, height_pair_condition P m 0 (f i)) A e err →
    exceptional_or_normalized_height_le_error (fun g => e ((g + 2) ^ 2)) fun g => err ((g + 2) ^ 2)

end w_arith.LogarithmicHeights_1
