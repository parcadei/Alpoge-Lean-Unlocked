module
public import P.PolynomialSizeBounds_M88090
public import P.ExistsChartForParameterFiber_M56807

@[expose] public section

namespace w_arith.MonotoneChainCompleteness.ArithmeticValuations
def iterated_degree_bound_2 : ℕ → ℕ := V.EffectiveForm_1.jump_1^[3] V.EffectiveHeightBounds.field_computation_bound
def field_computation_bound_1 : ℕ → ℕ := V.EffectiveForm_1.jump_1^[3] V.EffectiveHeightBounds.field_computation_bound_1
end w_arith.MonotoneChainCompleteness.ArithmeticValuations

noncomputable section
namespace w_arith.MonotoneChainCompleteness.ArithmeticValuations
open AlgebraicGeometry NumberField Module IsLocalRing TopologicalSpace w_arith.V.EffectiveForm_1 w_arith.V.SchemeSetting_1 ProperIntegralVariety

section Defs
variable {k : Type} [Field k] {V : ProperIntegralVariety k} (Y : V.X.IdealSheafData)

def point_function_set (x : V.X) : Set V.K :=
  {f | ∃ (U : V.X.affineOpens) (hx : x ∈ U.1), ∃ a ∈ Y.ideal U, algebraMap _ V.K (V.X.presheaf.germ U.1 x hx a) = f}

def regular_on_affine_open (U : V.X.affineOpens) {n : ℕ} (h : Fin n → V.K) : Prop :=
  ∀ x ∈ U.1, ∀ f, f ∈ point_function_set Y x ↔ ∃ c : Fin n → V.K, (∀ i, formal_series_relation x (c i)) ∧ f = ∑ i, c i * h i

def divisor_place_condition (l : V.local_model) : Prop :=
  ∀ x : V.X, ∃ (U : V.X.affineOpens) (n : ℕ) (h : Fin n → V.K) (s : ℕ) (t : Fin s → V.K), x ∈ U.1 ∧
    regular_on_affine_open Y U h ∧ HomogeneousVanishingPoint U t ∧ ∀ N, ∃ N', ∀ (F : Type) [Field F] [NumberField F] [Algebra k F]
      (P : V.FieldValuedPoint F) (w : Place_1 F), P.pt ∈ U.1 → P.pt ∉ Y.support → (∀ j, w.norm (P.value_1 (t j)) ≤ w.bound N) →
        |l F P w + Real.log (⨆ i, w.norm (P.value_1 (h i)))| ≤ Real.log (w.bound N')

def complex_curve_relation (c : ℚ≥0) (W : V.X.IdealSheafData) : Prop := Y ≠ ⊥ ∧ W ≠ ⊥ ∧
  ∀ (x : V.X) (O : ValuationSubring V.K), IsDivisorial_1 k V.dim O → (∀ f, formal_series_relation x f → f ∈ O) →
  (∀ a ∈ maximalIdeal (V.X.presheaf.stalk x), O.valuation (algebraMap _ V.K a) < 1) →
  ∀ η, top_form_regular_at x η → ∀ j ∈ point_function_set W x, ∃ (u : Fin V.dim → V.K) (g : V.K), ∃ h ∈ point_function_set Y x, h ≠ 0 ∧
    η = (g / ∏ i, u i) • plucker_coordinates u ∧ (j * g) ^ c.den / h ^ c.num ∈ O

def rational_bound_condition (c : ℚ≥0) : Prop := complex_curve_relation Y c ⊤
end Defs

def height_place_sum_discriminant_inequality : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralVariety k) (K A : V.CartierDivisor) (p : ℕ) (Y W : Fin p → V.X.IdealSheafData)
    (c : Fin p → ℚ≥0), K.ExponentialIntegrabilityBounds → A.projective_measure_condition → (∀ i, complex_curve_relation (Y i) (c i) (W i)) → ∀ (r : ℕ) (ε : ℝ), 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (h_loc_24946 legendre_parameter : V.local_model) (prime_exponent has_lift : Fin p → V.local_model), K.divisor_place_condition h_loc_24946 →
    A.divisor_place_condition legendre_parameter → (∀ i, divisor_place_condition (Y i) (prime_exponent i)) → (∀ i, divisor_place_condition (W i) (has_lift i)) →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.FieldValuedPoint F, P.pt ∉ Z →
    ∀ (T : Finset (Place_1 F)) (j : T → Fin p),
      h_loc_24946.height_1 P + (∑ w : T, ((c (j w) : ℝ) * prime_exponent (j w) F P w - has_lift (j w) F P w - w.1.log_residue_norm)) / finrank k F ≤
        relative_discriminant_height k F + ε * legendre_parameter.height_1 P + C

def arithmetic_valuation_condition_31 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralVariety k) (K A : V.CartierDivisor) (p : ℕ) (Y W : Fin p → V.X.IdealSheafData)
    (c : Fin p → ℚ≥0), K.ExponentialIntegrabilityBounds → A.projective_measure_condition → (∀ i, complex_curve_relation (Y i) (c i) (W i)) → ∀ ε : ℝ, 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (h_loc_24946 legendre_parameter : V.local_model) (prime_exponent has_lift : Fin p → V.local_model), K.divisor_place_condition h_loc_24946 →
    A.divisor_place_condition legendre_parameter → (∀ i, divisor_place_condition (Y i) (prime_exponent i)) → (∀ i, divisor_place_condition (W i) (has_lift i)) → ∀ r : ℕ,
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.FieldValuedPoint F, P.pt ∉ Z →
    ∀ (T : Finset (Place_1 F)) (j : T → Fin p),
      h_loc_24946.height_1 P + (∑ w : T, ((c (j w) : ℝ) * prime_exponent (j w) F P w - has_lift (j w) F P w - w.1.log_residue_norm)) / finrank k F ≤
        ε * legendre_parameter.height_1 P + C * (1 + Real.log |(discr F : ℝ)|)

def weighted_divisor_discriminant_inequality : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : ProperIntegralVariety k) (K A : V.CartierDivisor) (p : ℕ) (Y : Fin p → V.X.IdealSheafData)
    (c : Fin p → ℚ≥0), K.ExponentialIntegrabilityBounds → A.projective_measure_condition → (∀ i, rational_bound_condition (Y i) (c i)) → ∀ (r : ℕ) (ε : ℝ), 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (h_loc_24946 legendre_parameter : V.local_model) (prime_exponent : Fin p → V.local_model),
    K.divisor_place_condition h_loc_24946 → A.divisor_place_condition legendre_parameter → (∀ i, divisor_place_condition (Y i) (prime_exponent i)) →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.FieldValuedPoint F, P.pt ∉ Z →
    ∀ (T : Finset (Place_1 F)) (j : T → Fin p),
      h_loc_24946.height_1 P + (∑ w : T, ((c (j w) : ℝ) * prime_exponent (j w) F P w - w.1.log_residue_norm)) / finrank k F ≤
        relative_discriminant_height k F + ε * legendre_parameter.height_1 P + C

def uniform_error_condition (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : ProperIntegralVariety k) (q s : ℕ) (𝒜 : V.PolynomialReconstructionConditions q s) (K A : V.CartierDivisor)
    (φ : V.K) (κ a : Fin (q + 1) → V.K) (m : ℕ) (σ : Fin (V.dim + 1) → V.K), 𝒜.Pol_100 g →
    K.is_admissible_volume_form (φ • plucker_coordinates 𝒜.τ) → Alg_102 g 𝒜.τ φ → (∀ i, 𝒜.IntegralMonicRelation g K i (κ i)) →
    A.divisor_coordinate_condition m σ → m ≤ g → (∀ l, Alg_102 g 𝒜.τ (σ l)) → (∀ i, 𝒜.IntegralMonicRelation g A i (a i)) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.FieldValuedPoint F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    Exceptional_1 (e g (finrank ℚ F)) (P.value_1 ∘ 𝒜.τ) ∨
    ∀ (b : Place_1 F → Fin (q + 1)) (T : Finset (Place_1 F)) (Y W : T → V.X.IdealSheafData) (c : T → ℚ≥0)
      (h j : T → Fin g → V.K), (∀ w, 𝒜.local_reconstruction_condition P w (b w)) → (∀ w, complex_curve_relation (Y w) (c w) (W w) ∧
        (c w).num + (c w).den ≤ g ∧ regular_on_affine_open (Y w) (𝒜.U (b w)) (h w) ∧ regular_on_affine_open (W w) (𝒜.U (b w)) (j w) ∧
        ∀ i, Alg_102 g 𝒜.τ (h w i) ∧ Alg_102 g 𝒜.τ (j w i)) →
      (∑ᶠ w : Place_1 F, -Real.log (w.norm (P.value_1 (κ (b w))))) +
          ∑ w : T, (-(c w : ℝ) * Real.log (⨆ i, w.1.norm (P.value_1 (h w i))) +
            Real.log (⨆ i, w.1.norm (P.value_1 (j w i))) - w.1.log_residue_norm) ≤
        1 / (g + 1) * (∑ᶠ w : Place_1 F, -Real.log (w.norm (P.value_1 (a (b w))))) +
          err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)

variable (G : ℕ → ℕ)

def algebraic_place_condition : Prop := uniform_error_condition (faltings_coset_bound G) fun g d L => L + G (g + d)
def number_field_place_criterion : Prop := uniform_error_condition (fun g _ => G g) fun g d L => G (g + d) * (1 + L)

def ExplicitInequalities_1 : Prop := (Computable iterated_degree_bound_2 ∧ algebraic_place_condition iterated_degree_bound_2) ∧
  Computable field_computation_bound_1 ∧ number_field_place_criterion field_computation_bound_1

end w_arith.MonotoneChainCompleteness.ArithmeticValuations
