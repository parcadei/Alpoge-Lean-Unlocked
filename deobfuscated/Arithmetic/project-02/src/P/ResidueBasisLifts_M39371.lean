import P.Cone_M02834
import P.Place_M37035

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Cone
open MvPolynomial NumberField Height Module Real w_arith.V.EffectiveForm_1 residue_model_polynomial_vector_condition DenseRationalPlaceSystem

def Mie_100.ResidueBasisLifts {n : ℕ} (X : Mie_100 n) {E : Type} [Field E] (val : X.K → E) (s : ℕ) : Prop :=
  ∀ (L : Type) [Field L] (ρ : E →+* L) (x : L), Alg_102 s (ρ ∘ val ∘ X.τ) x → ∃ a, Alg_102 s X.τ a ∧ ρ (val a) = x

namespace System
variable (Q : System) {n : ℕ} (X : Mie_100 n)

def ArithmeticScaleConditions (s : ℕ) (x : Fin Q.N → X.K) : Prop := Q.Pol_100 s ∧ polynomial_direction_condition_1 s X.τ ∧ Q.integral_substitution_with_unit_det X s x ∧ ∀ z ∈ Q.filtered_piece_le_homogeneous_image x,
  X.Inv_100 s z.2 ∧ ∀ p ∈ Q.scaled_ball_mean_le_integral, ∃ a, Alg_102 s X.τ a ∧ a ^ Q.wt p = z.2 p

def Wei_100 (x : Fin Q.N → X.K) (s m j L : ℕ) (f : X.K) : Prop := ∀ p, ∀ a ≠ (0 : X.K), Q.pow x p ≠ 0 →
  Alg_102 s X.τ a → (∀ (r : ℕ) (t : Fin r → X.K), X.Inv_100 s t → (∀ O, rationals_and_tuple_mem_valuation_subring O t → Q.rooted_direction_relation x O a) →
    X.valuation_subring_derivation_condition t m (Q.pow x p ^ L * a ^ j * f)) ∧ ∀ z ∈ Q.filtered_piece_le_homogeneous_image x, ∀ l, aeval (Q.eval_weighted_homogeneous_scale a⁻¹ z.2) (Q.δ z.1 l) ≠ 0 →
      ∃ (Y : Mie_100 n) (ι : Y.K →+* X.K) (x' z' : Fin Q.N → Y.K) (b : Y.K), Q.system_coordinate_compatibility ι x a z l x' z' ∧
        gen (Fin.append x' z') = ⊤ ∧ ι b = Q.pow x p ^ L * a ^ j * f ∧
          Y.bounded_frame_representation (Fin.cons (aeval z' (Q.δ z.1 l))⁻¹ z') m b

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

def coordinate_specialization_2 (x : Fin Q.N → F) (x' : Fin Q.N → E) : Prop := Q.DifferentialGenericPoint x' ∧ Q.finite_lattice_configuration x' ∧
  ∃ (E₁ : Type) (_ : Field E₁) (_ : NumberField E₁) (_ : Algebra F E₁) (_ : Algebra E E₁) (_ : IsScalarTower F E E₁)
    (_ : IsGalois F E₁) (ν : E₁), ν ≠ 0 ∧ algebraMap F E₁ ∘ x = Q.eval_weighted_homogeneous_scale ν (algebraMap E E₁ ∘ x')

variable (F) in
def iterated_derivative_bound (x : Fin Q.N → E) (v : FinitePlace E) : Prop := ∃ z ∈ Q.filtered_piece_le_homogeneous_image x, ∃ p ∈ Q.scaled_ball_mean_le_integral, z.2 p ≠ 0 ∧
  ∀ a, a ^ Q.wt p = z.2 p → (∀ p', v (Q.eval_weighted_homogeneous_scale a⁻¹ z.2 p') ≤ 1) ∧ (∃ l, v (aeval (Q.eval_weighted_homogeneous_scale a⁻¹ z.2) (Q.δ z.1 l)) = 1) ∧
    adjoin_values_realized_in_base F v (Set.range (Fin.append (Q.eval_weighted_homogeneous_scale a⁻¹ x) (Q.eval_weighted_homogeneous_scale a⁻¹ z.2)))

def coordinate_height_bound (x : Fin Q.N → E) (h : ℝ) : Prop := ∃ (a : InfinitePlace E → E) (b : FinitePlace E → E),
  (∀ v, Q.UniformSectionFrameBounds x v.1 (a v)) ∧ (∀ v, Q.UniformSectionFrameBounds x v.1 (b v)) ∧ {v : FinitePlace E | v (b v) ≠ 1}.Finite ∧
    ∑ v : InfinitePlace E, v.mult * log (v (a v)) + ∑ᶠ v : FinitePlace E, log (v (b v)) ≤ h

end System

def polynomial_height_condition_20 : Prop := ∀ (Q : System) (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (x : Fin Q.N → F) (x' : Fin Q.N → E) (S : Set (FinitePlace F)), Q.EquivariantRadialContraction → Q.coordinate_specialization_2 x x' → Q.ThetaValueCompatibility x S →
    ∀ v ∉ exists_field_extension_of_integral E S, v (Q.W : E) = 1 → Q.iterated_derivative_bound F x' v

def coefficient_height_condition_3 : Prop := ∀ (Q : System) (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (x : Fin Q.N → F) (x' : Fin Q.N → E) (h : ℝ), Q.EquivariantRadialContraction → Q.coordinate_specialization_2 x x' → Q.coordinate_height_bound x' (finrank F E * h) →
    ∃ (E₁ : Type) (_ : Field E₁) (_ : NumberField E₁) (_ : Algebra F E₁), Q.coordinate_height_bound (algebraMap F E₁ ∘ x) (finrank F E₁ * h)

def PadicPlaceEmbedding : Prop := ∀ (n : ℕ) (K E : Type) [Field K] [CharZero K] [Field E] [CharZero E] [IsAlgClosed E]
  (τ : Fin n → K) (t : Fin n → E), AlgebraicIndependent ℚ τ → ∃ z : AbsoluteValueExtensionPoint K E, (∀ l, τ l ∈ z.A ∧ z.val (τ l) = t l) ∧
    ∀ e, ¬ Exceptional_1 e t → ∀ f, Alg_102 e τ f → f ∈ z.A

variable (G G' : ℕ → ℕ)

def intermediate_field_polynomial_condition_57 : Prop := ∀ (g N : ℕ) (F : Type) [Field F] [CharZero F] (y : Fin N → F), N ≤ g →
  ∃ (s n : ℕ) (T : Fin n → Fin N), g ≤ s ∧ n ≤ N ∧ G^[99] s ≤ G' g ∧ ¬ Exceptional_1 (G^[99] s) (y ∘ T) ∧
    ∀ p, Alg_102 s (y ∘ T) (y p)

def prime_local_ring : Prop := ∀ (s e n : ℕ) (F : Type) [Field F] [NumberField F] (t : Fin n → F), n < s → s ≤ e →
  ¬ Exceptional_1 (G e) t → ∃ (X : Mie_100 n) (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E) (z : AbsoluteValueExtensionPoint X.K E),
    IsGalois F E ∧ finrank F E ≤ G s ∧ X.Over z F (G s) ∧ X.DifferentialCoordinateSystem z e ∧ z.val ∘ X.τ = algebraMap F E ∘ t ∧
      X.ResidueBasisLifts id s ∧ X.ResidueBasisLifts z.val s

def alg_size_bound_of_pair_compatibility : Prop := ∀ (s n : ℕ) (Q : System) (L : Type) [Field L] [CharZero L] (t : Fin n → L) (x : Fin Q.N → L),
  Q.Pol_100 s → Q.EquivariantRadialContraction → n ≤ s → Q.DifferentialGenericPoint x → (∀ p, ∃ P : MvPolynomial (Option (Fin n)) ℤ, Bounded_1 s P ∧
    aeval (fun o : Option (Fin n) => o.elim (x p) t) P = 0 ∧
      aeval (fun o : Option (Fin n) => o.elim (x p) t) (pderiv none P) ≠ 0) →
    ∀ S b, Q.pair_decomposition_compatible_1 x S b → ∀ l, Alg_102 (G s) t (b l)

def evaluation_height_condition_1 : Prop := ∀ s : ℕ, ∃ s₁, s < s₁ ∧ s₁ ≤ G s ∧ ∀ (n : ℕ) (Q : System) (X : Mie_100 n) (E : Type) [Field E]
  [CharZero E] (z : AbsoluteValueExtensionPoint X.K E) (x : Fin Q.N → X.K), Q.Pol_100 s → Q.EquivariantRadialContraction → n ≤ s → X.Inv_100 s x → X.DifferentialCoordinateSystem z (G s) →
  X.ResidueBasisLifts id s₁ → X.ResidueBasisLifts z.val s₁ → Q.DifferentialGenericPoint (z.val ∘ x) → Q.DifferentialGenericPoint x ∧ Q.finite_lattice_configuration x ∧ Q.finite_lattice_configuration (z.val ∘ x) ∧
    (Q.filtered_piece_le_homogeneous_image x).encard ≤ G s ∧ Q.filtered_piece_le_homogeneous_image (z.val ∘ x) = (fun w => (w.1, z.val ∘ w.2)) '' Q.filtered_piece_le_homogeneous_image x ∧
      ∀ w ∈ Q.filtered_piece_le_homogeneous_image x, X.Inv_100 s₁ w.2 ∧ ∀ p ∈ Q.scaled_ball_mean_le_integral, ∃ a, Alg_102 s₁ X.τ a ∧ a ^ Q.wt p = w.2 p

def exponent_growth_condition : Prop := ∀ (s e n : ℕ) (Q : System) (F : Type) [Field F] [NumberField F] (x : Fin Q.N → F)
  (p₀ : Fin Q.N) (T : Fin n → Fin Q.N), Q.Pol_100 s → Q.EquivariantRadialContraction → Q.DifferentialGenericPoint x → 0 < Q.wt p₀ → x p₀ ≠ 0 → n ≤ s → s ≤ e →
  (¬ Exceptional_1 (G e) fun l => Q.pow x (T l) / Q.pow x p₀) →
  (∀ p, Alg_102 s (fun l => Q.pow x (T l) / Q.pow x p₀) (Q.pow x p / Q.pow x p₀)) →
  ∃ (X : Mie_100 n) (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E) (z : AbsoluteValueExtensionPoint X.K E) (x' : Fin Q.N → X.K),
    IsGalois F E ∧ finrank F E ≤ G s ∧ X.Over z F (G s) ∧ X.DifferentialCoordinateSystem z e ∧ Q.ArithmeticScaleConditions X (G s) x' ∧
      Q.coordinate_specialization_2 x (z.val ∘ x') ∧ Q.filtered_piece_le_homogeneous_image (z.val ∘ x') = (fun w => (w.1, z.val ∘ w.2)) '' Q.filtered_piece_le_homogeneous_image x'

def polynomial_lifting_property_2 : Prop := ∀ (s n : ℕ) (Q : System) (X : Mie_100 n) (x : Fin Q.N → X.K) (Γ : Type) [LinearOrder Γ]
  (v : X.K → Γ), Q.EquivariantRadialContraction → Q.ArithmeticScaleConditions X s x → ∃ (a : X.K) (r : ℕ) (c : Fin r → X.K), a ≠ 0 ∧ Alg_102 s X.τ a ∧
    X.Inv_100 s c ∧ (X.Inv_100 (G s) fun i => a / c i) ∧ (∀ i, c i ≠ 0 ∧ v a ≤ v (c i)) ∧
    (∀ O, (rationals_and_tuple_mem_valuation_subring O fun i => a / c i) → Q.rooted_direction_relation x O a) ∧ ∃ z ∈ Q.filtered_piece_le_homogeneous_image x, ∀ p ∈ Q.scaled_ball_mean_le_integral, z.2 p = 0 ∨
      ∃ a', Alg_102 s X.τ a' ∧ a' ^ Q.wt p = z.2 p ∧ v a' ≤ v a

def polynomial_degree_condition_5 : Prop := ∀ (s n : ℕ) (Q : System) (X : Mie_100 n) (x : Fin Q.N → X.K), Q.EquivariantRadialContraction → Q.DifferentialExactness → Q.ArithmeticScaleConditions X s x →
  ∃ (m j L : ℕ) (f : X.K), 0 < m ∧ 0 < j ∧ 0 < L ∧ m + j + L ≤ G s ∧ s * m ≤ (s + 1) * j ∧ f ≠ 0 ∧
    Alg_102 (G s) X.τ f ∧ Q.Wei_100 X x s m j L f

def polynomial_support_condition_17 : Prop := ∀ s : ℕ, ∃ s₁, s ≤ s₁ ∧ s₁ ≤ G s ∧ ∀ (s₂ n m j L : ℕ) (Q : System) (X : Mie_100 n) (F E : Type)
  [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (z : AbsoluteValueExtensionPoint X.K E) (x : Fin Q.N → X.K) (f : X.K)
  (p : Fin Q.N), Q.EquivariantRadialContraction → Q.ArithmeticScaleConditions X s x → Q.Wei_100 X x s₁ m j L f → s₁ + j + L ≤ s₂ → f ≠ 0 → Alg_102 s₂ X.τ f →
  X.DifferentialCoordinateSystem z (G s₂) → Q.filtered_piece_le_homogeneous_image (z.val ∘ x) = (fun w => (w.1, z.val ∘ w.2)) '' Q.filtered_piece_le_homogeneous_image x → Q.pow x p ≠ 0 →
    (∀ v : InfinitePlace E, ∃ a, Alg_102 s X.τ a ∧ Q.UniformSectionFrameBounds (z.val ∘ x) v.1 (z.val a) ∧
      X.EtaleSolution X.valuation_subring_derivation_condition z.val (.inl v) (G s₂) m (Q.pow x p ^ L * a ^ j * f)) ∧ ∀ v : FinitePlace E,
    (∃ a, Alg_102 s X.τ a ∧ Q.UniformSectionFrameBounds (z.val ∘ x) v.1 (z.val a) ∧
      X.EtaleSolution X.valuation_subring_derivation_condition z.val (.inr v) (G s₂) m (Q.pow x p ^ L * a ^ j * f)) ∧ (Q.iterated_derivative_bound F (z.val ∘ x) v →
    ∃ a, Alg_102 s X.τ a ∧ Q.UniformSectionFrameBounds (z.val ∘ x) v.1 (z.val a) ∧ X.local_vojta_condition z F v (G s₂) m (Q.pow x p ^ L * a ^ j * f))

def polynomial_specialization_condition_93 : Prop := ∀ (s n : ℕ) (Q : System) (X : Mie_100 n) (F E : Type) [Field F] [NumberField F] [Field E]
  [NumberField E] [Algebra F E] [IsGalois F E] (z : AbsoluteValueExtensionPoint X.K E) (x : Fin Q.N → X.K) (S : Set (FinitePlace F)), Q.EquivariantRadialContraction →
  Q.DifferentialExactness → Q.ArithmeticScaleConditions X s x → X.Over z F s → finrank ℚ E ≤ s → X.DifferentialCoordinateSystem z (G s) → S.Finite →
  Q.filtered_piece_le_homogeneous_image (z.val ∘ x) = (fun w => (w.1, z.val ∘ w.2)) '' Q.filtered_piece_le_homogeneous_image x →
  (∀ v ∉ exists_field_extension_of_integral E S, v (Q.W : E) = 1 → Q.iterated_derivative_bound F (z.val ∘ x) v) →
    Q.coordinate_height_bound (z.val ∘ x) (finrank F E * ((1 + 1 / (s + 1)) * (finite_place_set_weight S + log |(discr F : ℝ)|) + G s))

def polynomial_elimination_condition_10 : Prop := number_field_absolute_value_condition_12 → divisor_space_polynomial_system_condition → absolute_value_valuation_compatibility → insert_simple_root_preserves_height_condition → polynomial_height_condition_20
def number_field_polynomial_condition_79 : Prop := AbsoluteValueExtensionLaws → number_field_absolute_value_condition_12 → divisor_space_polynomial_system_condition → absolute_value_valuation_compatibility → coefficient_height_condition_3
def polynomial_relation_condition_11 : Prop := ∀ G, Num_100 G → intermediate_field_polynomial_condition_57 G (jump_1 G)
def polynomial_interpolation_condition_10 : Prop := V.FieldExtensionData.valuation_compatibility_with_absolute_values → V.FieldExtensionData.absolute_value_valuation_condition_1 → PadicPlaceEmbedding → ∀ G G', Lift G G' →
  Pol_100.EquivariantRadialContraction G → adapted_basis_valuation_condition G → ded_100 G → prime_local_ring G'
def polynomial_vanishing_condition_7 : Prop := ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → alg_size_bound_of_pair_compatibility G'
def polynomial_growth_condition_28 : Prop := ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → adapted_basis_valuation_condition G → ded_100 G → alg_size_bound_of_pair_compatibility G → evaluation_height_condition_1 G'
def is_defined_over_subfield : Prop := divisor_space_polynomial_system_condition → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → ded_100 G → prime_local_ring G →
  evaluation_height_condition_1 G → exponent_growth_condition G'
def polynomial_uniformity_condition_3 : Prop := ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → polynomial_lifting_property_2 G'
def arithmetic_polynomial_condition_33 : Prop := valuation_extension_property_3 → divisor_space_polynomial_system_condition → exists_nonzero_frame_multiplier → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → valuation_descent_condition_30 G →
  polynomial_lifting_property_2 G → exists_bounded_compatible_element G → polynomial_degree_condition_5 G'
def polynomial_height_estimate_1 : Prop := valuation_extension_property_3 → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → ded_100 G → polynomial_lifting_property_2 G → polynomial_support_condition_17 G'
def arithmetic_polynomial_condition_67 : Prop := AbsoluteValueExtensionLaws → number_field_absolute_value_condition_12 → ∀ G G', Lift G G' → Pol_100.EquivariantRadialContraction G → adapted_basis_valuation_condition G → ded_100 G →
  polynomial_degree_condition_5 G → polynomial_support_condition_17 G → vojta_amplitude_condition G → polynomial_specialization_condition_93 G'
def number_field_polynomial_condition_165 : Prop := number_field_absolute_value_condition_12 → polynomial_height_condition_20 → coefficient_height_condition_3 → ∀ G G', Num_100 G → intermediate_field_polynomial_condition_57 G G' →
  exponent_growth_condition G → polynomial_specialization_condition_93 G → function_field_height_of_differential_exactness G'

end w_arith.PolynomialLinearAlgebra_1.Cone
