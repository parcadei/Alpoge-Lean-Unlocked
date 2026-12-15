module
public import P.EtaleCoordinateChart_M09024

@[expose] public section

namespace w_arith.polynomial_submodule_integrality_condition
def field_computation_bound_1 : ℕ → ℕ := V.EffectiveForm_1.jump_1^[3] V.EffectiveHeightBounds.field_computation_bound_1
def iterated_degree_bound_2 : ℕ → ℕ := V.EffectiveForm_1.jump_1^[3] V.EffectiveHeightBounds.field_computation_bound
end w_arith.polynomial_submodule_integrality_condition

noncomputable section
namespace w_arith.polynomial_submodule_integrality_condition
open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.SchemeSetting_1 w_arith.NumberFieldProjectiveHeights

def height_pair_condition (P : Pair) (m k : ℕ) (f : P.K) : Prop :=
  ∀ (O : ValuationSubring P.K) (b : Fin (P.M + 1)), IsDivisorial_1 ℚ P.n O → (∀ i, P.x i / P.x b ∈ O) →
    ∃ u : Fin P.n → P.K, P.der_117 u ≠ 0 ∧ f / (P.x b ^ k * P.der_117 u ^ m) ∈ O ∧
      ((∃ j, O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1) → ∀ l, O.valuation (u l) = 1)

def height_bound_with_error (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), height_pair_condition_1 g P T m k f →
    (∀ i, height_pair_condition P m k (f i)) → (∀ i, Bounded_1 g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), Specialises_1 P.x y →
      Exceptional_1 (e g (finrank ℚ F)) (y ∘ T) ∨ logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.projective_height_1 y +
        (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + err g m (finrank ℚ F) (Real.log |(discr F : ℝ)|)

variable (G : ℕ → ℕ)

def height_comparison_principle : Prop := height_bound_with_error (fun g _ => G g) fun g _ d L => G (g + d) * (1 + L)
def degree_height_condition_1 : Prop := height_bound_with_error (faltings_coset_bound G) fun g m d L => m * (L / d) + G (g + d)
def bombieri_lang_height_condition_5 : Prop :=
  uniform_height_error_bound (fun _ P m f => ∀ i, height_pair_condition P m 0 (f i)) G (fun g _ => G g) fun g d L => G (g + d) * (1 + L)
def bombieri_lang_height_condition_1 : Prop :=
  uniform_height_error_bound (fun _ P m f => ∀ i, height_pair_condition P m 0 (f i)) G (faltings_coset_bound G) fun g d L => G g * (L / d) + G (g + d)

def ExplicitInequalities_1 : Prop :=
  (Computable field_computation_bound_1 ∧ height_comparison_principle field_computation_bound_1 ∧ bombieri_lang_height_condition_5 field_computation_bound_1 ∧ SchemeSetting_1.bombieri_lang_growth field_computation_bound_1) ∧
    Computable iterated_degree_bound_2 ∧ degree_height_condition_1 iterated_degree_bound_2 ∧ bombieri_lang_height_condition_1 iterated_degree_bound_2

end w_arith.polynomial_submodule_integrality_condition
