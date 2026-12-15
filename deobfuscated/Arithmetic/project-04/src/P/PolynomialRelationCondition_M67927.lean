import P.PolynomialSizeBounds_M73592
import P.InvariantSiegelFamily_M53115
import P.ExistsChartForParameterFiber_M91011

noncomputable section

namespace w_arith.HeightTransfer_1

open MvPolynomial NumberField Module Height AbcStatement_1 V.SchemeSetting_1 V.EffectiveForm_1

variable (G G' : ℕ → ℕ)

def number_field_valuation_condition_36 : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K),
    ((P.M + P.r ≤ g ∧ AlgebraicIndependent ℚ (P.x ∘ T) ∧ (∀ b, Alg_102 g (P.x ∘ T) (P.x b)) ∧ ∀ j, Bounded_1 g (P.g j)) ∧
      m + k + N ≤ g ∧ ∀ i, Quo_100 g P.x (f i / P.der_117 (P.x ∘ T) ^ m)) →
    (∀ i (O : ValuationSubring P.K) (b : Fin (P.M + 1)), IsDivisorial_1 ℚ P.n O → (∀ i, P.x i / P.x b ∈ O) →
      ∃ u : Fin P.n → P.K, P.der_117 u ≠ 0 ∧ f i / (P.x b ^ k * P.der_117 u ^ m) ∈ O ∧
        ((∃ j, O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1) → ∀ l, O.valuation (u l) = 1)) →
    (∀ i, Bounded_1 g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises_1 P.x y →
      Exceptional_1 (G (g + finrank ℚ F)) (y ∘ T) ∨ logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤
        m * P.projective_height_1 y + (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) +
          (m * (Real.log |(discr F : ℝ)| / finrank ℚ F) + G (g + finrank ℚ F))

def number_field_local_bound_8 : Prop := ∀ (g d : ℕ) (F : Type) [Field F] [CharZero F] (y : Fin (d + 2) → F), d + 2 ≤ g →
  Function.Injective y → y 0 = 0 → y 1 = 1 → ∃ (s : ℕ) (X : PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition.CharZeroCoordinateData d), g ≤ s ∧ G^[9] s ≤ G' g ∧
    X.Inv_100 s X.y ∧ Specialises_1 X.y y ∧ ¬ Exceptional_1 (G^[9] s) (y ∘ X.T)

def polynomial_relation_condition_1 : Prop := ∀ (g M : ℕ) (F : Type) [Field F] [CharZero F] (y : Fin (M + 1) → F), M + 2 ≤ g → y 0 = 1 →
  ∃ (s : ℕ) (X : EquivariantResidueModel M), g ≤ s ∧ G^[9] s ≤ G' g ∧ X.Pol_100 s ∧ Specialises_1 X.x y ∧ ¬ Exceptional_1 (G^[9] s) (y ∘ X.T)

def arithmetic_valuation_condition_24 : Prop := ∀ (g M r N m k : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ) (X : EquivariantResidueModel M) (q : X.K), Data_1 g B e p → X.Pol_100 g → m + k ≤ g →
  (∃ j, aeval X.x (B j) ≠ 0) → q ≠ 0 → Alg_102 g (X.x ∘ X.T) q → (∀ i, X.Wei_100 B m k (aeval X.x (p i) * q)) →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), Specialises_1 X.x y →
    Exceptional_1 (G (g + finrank ℚ F)) (y ∘ X.T) ∨ logHeight (fun i => aeval y (p i)) ≤
      m * (count_1 B e y + Real.log |(discr F : ℝ)|) + (k + 1) * logHeight y + G (g + finrank ℚ F)

def integral_chart_condition : Prop := ∀ (g M r N m k : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ) (X : EquivariantResidueModel M) (q : X.K), Data_1 g B e p → X.Pol_100 g → m + k ≤ g →
  (∃ j, aeval X.x (B j) ≠ 0) → q ≠ 0 → (∀ i, X.Wei_100 B m k (aeval X.x (p i) * q)) →
    ∃ (L : ℕ) (q' : X.K), 0 < L ∧ L ≤ G g ∧ q' ≠ 0 ∧ Alg_102 (G g) (X.x ∘ X.T) q' ∧
      ∀ i, X.Wei_100 B (m * L) ((k + 1) * L) (aeval X.x (p i) ^ L * q')

def number_field_height_bound_condition : Prop := ∀ G G', number_field_local_bound_8 G G' → polynomial_relation_condition_1 G G'
def number_field_valuation_condition_82 : Prop := ∀ G₀ G G' : ℕ → ℕ, (∀ b, G₀ b ≤ G b) → Lift G G' → Pol_100.EquivariantRadialContraction G → number_field_valuation_condition_36 G₀ → arithmetic_valuation_condition_24 G'
def integral_chart_condition_of_cone_lift : Prop := ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → PolynomialLinearAlgebra_1.Cone.exists_bounded_compatible_element G → integral_chart_condition G'
def number_field_global_bound_1 : Prop := ∀ G G', Lift G G' → arithmetic_valuation_condition_24 G → integral_chart_condition G → height_bound_condition G'
def index_block_hypothesis : Prop := ∀ G G₁ G', Num_100 G → Lift G₁ G' → Pol_100.EquivariantRadialContraction G → polynomial_relation_condition_1 G G₁ → height_bound_condition G →
  polynomial_eval_log_height_bound G'

end w_arith.HeightTransfer_1
