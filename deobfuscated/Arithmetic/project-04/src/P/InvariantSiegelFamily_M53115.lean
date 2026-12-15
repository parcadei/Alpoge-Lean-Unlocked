import P.InvariantSiegelFamily_M40294

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Cone
open MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 residue_model_polynomial_vector_condition

structure Mie_100 (n : ℕ) : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  τ : Fin n → K
  D : Basis (Fin n) K (Derivation ℚ K K)
  basis : IsTranscendenceBasis ℚ τ
  dual : rational_derivation_coordinate_condition D τ
  fg : (⊤ : IntermediateField ℚ K).FG

attribute [instance] Mie_100.field Mie_100.charZero

namespace Mie_100
variable {n r : ℕ} (X : Mie_100 n)

def Inv_100 (s : ℕ) (e : Fin r → X.K) : Prop := r ≤ s ∧ ∀ i, Alg_102 s X.τ (e i)
def Le (O : ValuationSubring X.K) (m : ℕ) (f : X.K) (u : Fin n → X.K) : Prop :=
  O.valuation f ≤ O.valuation (derivation_height X.D u) ^ m
def valuation_subring_derivation_condition (t : Fin r → X.K) (m : ℕ) (f : X.K) : Prop := ∀ O, IsDivisorial_1 n O → rationals_and_tuple_mem_valuation_subring O t → ∃ u, X.Le O m f u
def bounded_frame_representation (t : Fin r → X.K) (m : ℕ) (f : X.K) : Prop :=
  ∀ O, IsDivisorial_1 n O → rationals_and_tuple_mem_valuation_subring O t → ∃ u, (∀ i, O.valuation (u i) = 1) ∧ X.Le O m f u
def derivation_place_condition (O : ValuationSubring X.K) (e : ℕ) (f : X.K) : Prop :=
  ∀ B, 1 ≤ B → (∀ l, O.valuation (X.τ l) ≤ B) → O.valuation f ≤ B ^ e
def local_function_bound_2 (O : ValuationSubring X.K) (L m : ℕ) (f : X.K) : Prop := ∃ u, (∀ i, O.valuation (u i) = 1) ∧
  (X.Le O m f u ∨ ∃ π, O.valuation π < 1 ∧ π ^ L * derivation_height X.D u ≠ 0 ∧ X.derivation_place_condition O (2 * n) (π ^ L * derivation_height X.D u)⁻¹)
def valuation_subrings_agree_at (s : ℕ) (b : X.K) (S : Set X.K) : Prop :=
  ∃ O l, ArithmeticChartSizeBound s X.τ O ∧ Alg_102 s X.τ l ∧ b * l ∉ O ∧ ∀ f ∈ S, f * l ∈ O
end Mie_100

structure AnalyticLocalSection {n : ℕ} (B : Mie_100 n) : Type 1 where
  Y : Mie_100 n
  ι : B.K →+* Y.K
  map : ι ∘ B.τ = Y.τ
  r : ℕ
  t : Fin r → Y.K
  a : Y.K

structure LieWordEvaluationData (n : ℕ) : Type 1 where
  B : Mie_100 n
  N : ℕ
  y : Fin N → B.K
  m : ℕ
  log : Set (AnalyticLocalSection B)
  reg : Set (AnalyticLocalSection B)
  one : ∃ i, y i = 1
  basis : ∀ l, ∃ i, y i = B.τ l
  sub : reg ⊆ log
  nonempty : reg.Nonempty
  ne : ∀ C ∈ log, C.a ≠ 0
  cover : ∀ O : ValuationSubring B.K, (∀ q : ℚ, (q : B.K) ∈ O) → ∃ C ∈ log, ∃ O', rationals_and_tuple_mem_valuation_subring O' C.t ∧ O'.comap C.ι = O

namespace LieWordEvaluationData
variable {n : ℕ} (P : LieWordEvaluationData n)

def Pol_100 (s : ℕ) : Prop := polynomial_direction_condition_1 s P.B.τ ∧ P.B.Inv_100 s P.y ∧ P.m ≤ s ∧
  ∀ C ∈ P.log, polynomial_direction_condition_1 s C.Y.τ ∧ C.Y.Inv_100 s C.t ∧ Alg_102 s C.Y.τ C.a
def pair_decomposition_compatible_1 (L : ℕ) (f : P.B.K) : Prop := (∀ C ∈ P.log, C.Y.valuation_subring_derivation_condition C.t (P.m * L) (C.a ^ L * C.ι f)) ∧
  ∀ C ∈ P.reg, C.Y.bounded_frame_representation C.t (P.m * L) (C.a ^ L * C.ι f)
def uniform_extension_property (L : ℕ) (f : P.B.K) : Prop := ∀ i, (∀ C ∈ P.log, C.Y.valuation_subring_derivation_condition C.t P.m (C.a * C.ι (P.y i * f))) ∧
  ∀ C ∈ P.reg, ∀ O, rationals_and_tuple_mem_valuation_subring O C.t → C.Y.local_function_bound_2 O L P.m (C.a * C.ι (P.y i * f))
end LieWordEvaluationData

def valuation_extension_property_3 : Prop := ∀ (n : ℕ) (Y : Mie_100 n), (∀ (X : Mie_100 n) (ι : X.K →+* Y.K), ι ∘ X.τ = Y.τ →
    (∀ j a, ι (X.D j a) = Y.D j (ι a)) ∧ (∀ u, ι (derivation_height X.D u) = derivation_height Y.D (ι ∘ u)) ∧
    (∀ s a, Alg_102 s Y.τ (ι a) ↔ Alg_102 s X.τ a) ∧ ∀ O, ∃ O' : ValuationSubring Y.K, O'.comap ι = O) ∧
  ∀ K : IntermediateField ℚ Y.K, (∀ l, Y.τ l ∈ K) → ∃ (X : Mie_100 n) (ι : X.K →+* Y.K), ι ∘ X.τ = Y.τ ∧ Set.range ι = K

def divisorial_derivation_height_criteria : Prop := ∀ (n : ℕ) (X : Mie_100 n) (O : ValuationSubring X.K),
  (∀ q : MvPolynomial (Fin n) ℚ, Prime q → rationals_and_tuple_mem_valuation_subring O X.τ → O.valuation (aeval X.τ q) < 1 →
    (∀ c : MvPolynomial (Fin n) ℚ, ¬ q ∣ c → O.valuation (aeval X.τ c) = 1) →
      IsDivisorial_1 n O ∧ ∀ u, aeval X.τ q * derivation_height X.D u ∈ O) ∧
  (∀ l, dominant_after_coordinate_inversion X.τ l O → IsDivisorial_1 n O ∧ ∀ u, derivation_height X.D u ∈ O) ∧
  ∀ π ≠ (0 : X.K), IsDivisorial_1 n O → O.valuation π < 1 →
    ∃ u₀, (∀ i, O.valuation (u₀ i) = 1) ∧ ∀ u, X.Le O 1 (π * derivation_height X.D u) u₀

def valuation_tower_extension_condition : Prop := ∀ (n e : ℕ) (P : LieWordEvaluationData n) (b Δ : P.B.K), P.uniform_extension_property (e + 2 * n * P.m + 1) b →
  (∀ C ∈ P.log, ∀ O, rationals_and_tuple_mem_valuation_subring O C.t → C.Y.derivation_place_condition O e (C.ι Δ) ∧ C.Y.derivation_place_condition O e (C.a * C.ι (Δ * b))) →
    P.pair_decomposition_compatible_1 (e + 2 * n * P.m + 1) (b ^ (e + 2 * n * P.m + 1) * Δ)

variable (G : ℕ → ℕ)

def absolute_height_condition_26 : Prop := ∀ (n : ℕ) (X : Mie_100 n), (∃ s, polynomial_direction_condition_1 s X.τ) ∧ ∀ s, polynomial_direction_condition_1 s X.τ →
  ∃ (d : ℕ) (y : Fin (d + 2) → X.K) (T : Fin n → Fin (d + 2)), Function.Injective y ∧ y 0 = 0 ∧ y 1 = 1 ∧ gen y = ⊤ ∧
    y ∘ T = X.τ ∧ X.Inv_100 (2 * s + 2) y

def bounded_derivation_and_chart_witnesses : Prop := ∀ (s n : ℕ) (X : Mie_100 n), polynomial_direction_condition_1 s X.τ →
  (∃ H : MvPolynomial (Fin n) ℤ, H ≠ 0 ∧ Bounded_1 (G s) H ∧ ∀ O : ValuationSubring X.K, rationals_and_tuple_mem_valuation_subring O X.τ →
    O.valuation (aeval X.τ H) = 1 → ∀ x, IsIntegral (ring X.τ) x → ∀ j, X.D j x ∈ O) ∧
  (∃ (N : ℕ) (e : Fin N → X.K), X.Inv_100 (G s) e ∧
    ∀ x, IsIntegral (ring X.τ) x → (∀ l O, dominant_after_coordinate_inversion X.τ l O → x / X.τ l ^ s ∈ O) → x ∈ is_unit_of_specialized_block_matrix e) ∧
  ∀ (N : ℕ) (w : Fin N → X.K) (O : ValuationSubring X.K), X.Inv_100 s w →
    ((∀ i, X.τ i ∈ gen w) → rationals_and_tuple_mem_valuation_subring O w → ∀ φ ∉ O, ∃ O', ArithmeticChartSizeBound (G s) X.τ O' ∧ rationals_and_tuple_mem_valuation_subring O' w ∧ φ ∉ O') ∧
    (ArithmeticChartSizeBound s X.τ O → (∃ l, w l ∉ O) → ∃ a : Fin N → ℤ, a ≠ 0 ∧ (∀ i, (a i).natAbs ≤ 2 ^ G s) ∧
      ∀ c : Fin N → ℚ, ∑ i, c i • w i ∈ O → ∑ i, c i * a i = 0)

def chart_good_locus : Prop := ∀ s n : ℕ, n ≤ s → ∃ H : MvPolynomial (Fin n) ℤ, H ≠ 0 ∧ Bounded_1 (G s) H ∧
  (∀ c : MvPolynomial (Fin n) ℤ, c ≠ 0 → Bounded_1 s c → ∃ c', Bounded_1 (G s) c' ∧ H = c * c') ∧
    ∀ (X : Mie_100 n) (O : ValuationSubring X.K) (x : X.K), Alg_102 s X.τ x → X.derivation_place_condition O (G s) (aeval X.τ H * x)

def valuation_descent_condition_30 : Prop :=
  ∀ (s n : ℕ) (X Y : Mie_100 n) (ι : X.K →+* Y.K), ι ∘ X.τ = Y.τ → polynomial_direction_condition_1 s Y.τ → polynomial_direction_condition_1 (G s) X.τ

def valuation_tower_restriction_condition : Prop := ∀ (s n : ℕ) (P : LieWordEvaluationData n), P.Pol_100 s → ∃ (N : ℕ) (e : Fin N → P.B.K), P.B.Inv_100 (G s) e ∧
  ∀ f, P.pair_decomposition_compatible_1 1 f → f ∈ is_unit_of_specialized_block_matrix e

def valuation_tower_bound : Prop := ∀ (s n m N r : ℕ) (X : Mie_100 n) (e : Fin N → X.K) (t : Fin r → X.K), polynomial_direction_condition_1 s X.τ → X.Inv_100 s e →
  X.Inv_100 s t → m ≤ s → ∀ f ∈ is_unit_of_specialized_block_matrix e, X.valuation_subring_derivation_condition t m f → ∀ O, rationals_and_tuple_mem_valuation_subring O t → ∃ u, X.Inv_100 (G s) u ∧ X.Le O m f u

def valuation_agreement_on_derivation_locus : Prop := ∀ (s n m N r : ℕ) (X : Mie_100 n) (e : Fin N → X.K) (t : Fin r → X.K) (b : X.K), polynomial_direction_condition_1 s X.τ →
  X.Inv_100 s e → X.Inv_100 s t → m ≤ s → ¬ X.valuation_subring_derivation_condition t m b → X.valuation_subrings_agree_at (G s) b {f | f ∈ is_unit_of_specialized_block_matrix e ∧ X.valuation_subring_derivation_condition t m f}

def valuation_tower_compatibility_2 : Prop := ∀ (s n m r : ℕ) (X : Mie_100 n) (t : Fin r → X.K) (b : X.K) (O : ValuationSubring X.K)
  (u : Fin n → X.K), polynomial_direction_condition_1 s X.τ → X.Inv_100 s t → m ≤ s → Alg_102 s X.τ b → rationals_and_tuple_mem_valuation_subring O t → X.Inv_100 s u →
  (∀ i, O.valuation (u i) = 1) → derivation_height X.D u ≠ 0 → X.Le O m b u ∨ (∃ u', X.Inv_100 (G s) u' ∧
    (∀ i, O.valuation (u' i) = 1) ∧ O.valuation (derivation_height X.D u) < O.valuation (derivation_height X.D u')) ∨
      X.valuation_subrings_agree_at (G s) b {f | X.bounded_frame_representation t m f}

def local_bound_or_frame_valuation_agreement : Prop := ∀ (s n L m r : ℕ) (X : Mie_100 n) (t : Fin r → X.K) (b : X.K) (O : ValuationSubring X.K),
  polynomial_direction_condition_1 s X.τ → X.Inv_100 s t → L ≤ s → m ≤ s → Alg_102 s X.τ b → rationals_and_tuple_mem_valuation_subring O t →
    X.local_function_bound_2 O L m b ∨ X.valuation_subrings_agree_at (G s) b {f | X.bounded_frame_representation t m f}

def logarithmic_height_condition : Prop := ∀ (s n L N : ℕ) (P : LieWordEvaluationData n) (e : Fin (N + 1) → P.B.K), P.Pol_100 s → P.B.Inv_100 s e → L ≤ s →
  (∃ l, ¬ P.uniform_extension_property L (e l)) → ∃ e' : Fin N → P.B.K, P.B.Inv_100 (G s) e' ∧ (∀ i, e' i ∈ is_unit_of_specialized_block_matrix e) ∧
    ∀ f ∈ is_unit_of_specialized_block_matrix e, (∀ i, P.pair_decomposition_compatible_1 1 (P.y i * f)) → f ∈ is_unit_of_specialized_block_matrix e'

def valuation_tower_normalization : Prop := ∀ (s n L N : ℕ) (P : LieWordEvaluationData n) (e : Fin N → P.B.K), P.Pol_100 s → P.B.Inv_100 s e → L ≤ s →
  ∀ f ∈ is_unit_of_specialized_block_matrix e, f ≠ 0 → (∀ i, P.pair_decomposition_compatible_1 1 (P.y i * f)) → ∃ b ∈ is_unit_of_specialized_block_matrix e, b ≠ 0 ∧ Alg_102 (G s) P.B.τ b ∧ P.uniform_extension_property L b

def exists_bounded_compatible_element : Prop := ∀ (s n : ℕ) (P : LieWordEvaluationData n) (f : P.B.K), P.Pol_100 s → f ≠ 0 → (∀ i, P.pair_decomposition_compatible_1 1 (P.y i * f)) →
  ∃ (L : ℕ) (F : P.B.K), 0 < L ∧ L ≤ G s ∧ F ≠ 0 ∧ Alg_102 (G s) P.B.τ F ∧ P.pair_decomposition_compatible_1 L F

def valued_field_condition_11 : Prop := FieldExtensionData.valuation_compatibility_with_absolute_values → FieldExtensionData.absolute_value_valuation_condition_1 → valuation_extension_property_3
def valuation_tower_condition_15 : Prop := absolute_height_condition_26 → valuation_integrality_condition_15 → rational_prime_weight_bound → divisorial_derivation_height_criteria
def valuation_tower_comparison : Prop := divisorial_derivation_height_criteria → valuation_tower_extension_condition
def valuation_tower_descent : Prop := absolute_height_condition_26 → ∀ G G', Lift G G' → valuation_integral_extension G → valuation_integral_reduction G → valuation_integral_comparison G → CutOutInWeight_1 G →
  bounded_derivation_and_chart_witnesses G'
def mv_polynomial_restriction : Prop := ∀ G G', Lift G G' → chart_good_locus G'
def valuation_specialization_condition_19 : Prop := valuation_extension_property_3 → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → valuation_extension_bound G → valuation_descent_condition_30 G'
def valuation_field_condition_24 : Prop := FieldExtensionData.valuation_unit_ratio_representation → valuation_extension_property_3 → divisorial_derivation_height_criteria → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G →
  bounded_derivation_and_chart_witnesses G → chart_good_locus G → valuation_tower_restriction_condition G'
def local_field_extension_condition : Prop := ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → adapted_basis_valuation_condition G → bounded_derivation_and_chart_witnesses G → valuation_tower_bound G → valuation_agreement_on_derivation_locus G'
def valued_extension_growth_lift : Prop := polynomial_expansion_condition_2 → exists_subtuple_with_unit_polynomial_values → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → Sub_100 G → UniformTestBounds G → valuation_tower_compatibility_2 G'
def intermediate_valuation_compatibility_3 : Prop := ∀ G G', theta_locus_at 1 G G' → valuation_tower_compatibility_2 G → local_bound_or_frame_valuation_agreement G'
def fixed_degree_log_reduction : Prop := valuation_extension_property_3 → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → bounded_derivation_and_chart_witnesses G → valuation_agreement_on_derivation_locus G → local_bound_or_frame_valuation_agreement G →
  logarithmic_height_condition G'
def valuation_restriction_condition_83 : Prop := ∀ G G', theta_locus_at 1 G G' → logarithmic_height_condition G → valuation_tower_normalization G'
def valuation_tower_lifting : Prop := valuation_extension_property_3 → valuation_tower_extension_condition → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → chart_good_locus G → valuation_tower_restriction_condition G →
  valuation_tower_normalization G → exists_bounded_compatible_element G'

end w_arith.PolynomialLinearAlgebra_1.Cone
