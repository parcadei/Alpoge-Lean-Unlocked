import P.ValuativeRankOneBounds_M01964
import P.HomogeneousVanishingBound_M21158

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.valued_extension_condition

open Module IntermediateFieldIndependence_2 NumberField DynamicalSetting_1 Polynomial Val
open scoped NNReal Classical

def uniform_galois_plane_property (p : ∀ (F K : Type) [Field F] [NumberField F] [Algebra F base_field] [Field K] [Algebra base_field K] (n : ℕ),
    GaloisEquivariantPlaneData F K n → Prop) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Algebra F base_field] [Field K] [Algebra base_field K]
  [IsCurveFunctionField base_field K] (n : ℕ) (C : GaloisEquivariantPlaneData F K n), p F K n C

def uniform_frame_condition (p : ∀ (K : Type) [Field K] [Algebra base_field K] (_ : Frame base_field K) (s : ℕ), (Fin s → base_field) → Prop) : Prop :=
  ∀ (K : Type) [Field K] [Algebra base_field K] [IsCurveFunctionField base_field K] (X : Frame base_field K) (s : ℕ) (b : Fin s → base_field),
    PolynomialIdentityWitness X b → p K X s b

section

variable {F K : Type} [Field F] [Algebra F base_field] [Field K] [Algebra base_field K] {n : ℕ} (C : GaloisEquivariantPlaneData F K n)
  (β : Valuation base_field ℝ≥0) (X : Frame base_field K) {s : ℕ} (b : Fin s → base_field) (W : Finset ℕ) {g : ℕ}
  (G : ∀ w, Fin (dim g w) → K)

structure MarkedNodePair (N : ℕ) : Prop where
  branch : PolynomialIdentityWitness X b
  points : FieldPointFunctor F b
  rat : C.cartier_image_condition F X.x
  le : finrank_adjoin_le_card_of_galois_labels X + s ≤ N

def wit_100 : Prop := ∀ w ∈ W, ∀ j c, ∀ ρ > 0, ∀ μ, PowerSeriesFrobeniusLift β X.x c ρ μ → μ (G w j) * ρ ^ w ≤ 1

def complex_realization_condition (ν : ℕ) : Prop := ∀ i, ∃ Z : Finset ℝ, ∀ ρ > 0, ρ ∉ Z → ∀ μ, PowerSeriesFrobeniusLift β X.x (b i) ρ μ →
  (∀ w ∈ W, ∀ j j', μ (G w j * X.D (G w j') - G w j' * X.D (G w j)) * ρ ^ (2 * w + 1) < 1) ∧
    ∀ j : Fin (dim g 2), ν ≤ j → μ (G 2 j) * ρ ^ 2 < 1

structure Num_100 (ν : ℕ) : Prop where
  mab_100 : ∀ w ∈ W, SquareCornerBounds (hom_100 β) X b w (G w) 0
  low : wit_100 β X W G
  thin : complex_realization_condition β X b W G ν

abbrev aeval_preserves_congruence (c : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (w : ℕ) (i : Fin (dim g w)) : K :=
  ∑ j, up (c w i j) • G w j

variable (F) in
def ultrafilter_bounded [NumberField F] (N : ℕ) (B : ℝ) : Prop := ∃ κ : FinitePlace F → ℝ, 0 ≤ κ ∧
  (∀ S : Finset (FinitePlace F), ∑ l ∈ S, κ l ≤ B) ∧ ∀ l : FinitePlace F, l N.factorial = 1 →
    ∃ (v : AbsoluteValue base_field ℝ) (t : ℝ), IsNonarchimedean v ∧ 0 < t ∧ (∀ a : F, v (up a) = l a ^ t) ∧
      ∀ w ∈ W, SquareCornerBounds v X b w (G w) (t * κ l)

end

def galois_derivation_and_linear_descent : Prop := uniform_galois_plane_property fun F K _ _ _ _ _ _ C =>
  (∀ X : Frame base_field K, C.cartier_image_condition F X.x → ∀ γ φ, C.ρ γ (X.D φ) = X.D (C.ρ γ φ)) ∧
  (∀ (r : ℕ) (e : Fin r → K) (a : Fin r → base_field), LinearIndependent base_field e → (∀ i, C.cartier_image_condition F (e i)) →
    C.cartier_image_condition F (∑ i, a i • e i) → ∀ i, GeneratedFunctionAlgebra F (a i)) ∧
  ∀ (r : ℕ) (a : Fin r → base_field) (ψ : Fin r → K), LinearIndependent F a → (∀ i, C.cartier_image_condition F (ψ i)) →
    ∑ i, a i • ψ i = 0 → ∀ i, ψ i = 0
def absolute_height_comparison_1 : Prop := Bou_101 → AbsoluteValueExtensionLaws → galois_derivation_and_linear_descent

def galois_invariant_comap_height_bound : Prop := uniform_galois_plane_property fun F K _ _ _ _ _ _ C => ∀ (X : Frame base_field K) (s N : ℕ) (b : Fin s → base_field),
  MarkedNodePair C X b N → C.cartier_image_condition F (exists_real_invertible_intertwiner X b) ∧ ∀ φ, C.cartier_image_condition F φ → frame_function_condition X φ → ∀ γ : base_field ≃ₐ[F] base_field,
    (trdeg_of_independent_coordinate_polynomials X φ).map (γ : base_field →+* base_field) = trdeg_of_independent_coordinate_polynomials X φ
def finite_bound_of_radial_contraction_1 : Prop := Val.EquivariantRadialContraction → galois_invariant_comap_height_bound

def absolute_height_normalization : Prop := uniform_galois_plane_property fun F K _ _ _ _ _ _ C => ∀ (X : Frame base_field K) (s N : ℕ) (b u : Fin s → base_field),
  MarkedNodePair C X b N → (∀ (γ : base_field ≃ₐ[F] base_field) i j, γ (b i) = b j → γ (u i) = u j) →
    ∀ η ∈ X.R 2 0, C.cartier_image_condition F η → GeneratedFunctionAlgebra F (exi_114 X b u η)
def height_normalization_of_radial_contraction : Prop := AbsoluteValueExtensionLaws → Val.EquivariantRadialContraction → galois_invariant_comap_height_bound → absolute_height_normalization

def DifferentialExactnessHypotheses : Prop := ∀ (K : Type) [Field K] [Algebra base_field K] [IsCurveFunctionField base_field K] (X : Frame base_field K),
  (∀ g w : ℕ, prime_matrix_condition_of_siegel_geometry base_field K = g → 2 ≤ g → 2 ≤ w → finrank base_field (X.R w 0) = dim g w ∧ ∀ e : Fin (dim g w) → K,
    Submodule.span base_field (.range e) = X.R w 0 → LinearIndependent base_field e) ∧
  (∀ w i : ℕ, ∀ φ ∈ X.R w 0, φ ^ i ∈ X.R (w * i : ℕ) 0) ∧
  ∀ Y : Frame base_field K, Y.D X.x ≠ 0 ∧ (∀ u, Y.D u = Y.D X.x * X.D u) ∧ ∀ w : ℕ,
    (∀ φ, φ ∈ X.R w 0 ↔ φ * Y.D X.x ^ w ∈ Y.R w 0) ∧ (∀ A φ, weighted_membership_condition X A w φ → weighted_membership_condition Y A w (φ * Y.D X.x ^ w)) ∧
    ∀ (r : ℕ) (e : Fin r → K), Submodule.span base_field (.range e) = X.R w 0 →
      Submodule.span base_field (.range fun j => e j * Y.D X.x ^ w) = Y.R w 0
def polynomial_elimination_auxiliary_condition : Prop := Bou_101 → DifferentialExactnessHypotheses

def absolute_height_extension : Prop := uniform_galois_plane_property fun F K _ _ _ _ _ _ C => ∀ (X Y : Frame base_field K) (g ν : ℕ) (l : FinitePlace F),
  C.cartier_image_condition F X.x → C.cartier_image_condition F Y.x → finite_place_condition_at_indices C X g l ν → finite_place_condition_at_indices C Y g l ν
def absolute_height_restriction : Prop := galois_derivation_and_linear_descent → DifferentialExactnessHypotheses → absolute_height_extension

def local_height_condition_3 : Prop := ∀ (v : AbsoluteValue base_field ℝ) (e p : ℕ → base_field) (n : ℕ) (z : base_field) (t : ℝ), 0 ≤ t → e 0 = 1 →
  (∀ j : ℕ, j * e j = -∑ i ∈ Finset.range j, e i * p (j - i)) → ∑ j ∈ Finset.range (n + 1), e j * z ^ (n - j) = 0 →
  (∀ i < n, v (p (i + 1)) ≤ t ^ (i + 1)) →
    ((∀ j : ℕ, v j = j) → v z ≤ n * t) ∧ (IsNonarchimedean v → v n.factorial * v z ≤ t)
def absolute_height_lower_bound : Prop := local_height_condition_3

def global_absolute_value_condition : Prop := uniform_frame_condition fun K _ _ X _ b => ∀ w : ℕ, ∀ φ ∈ X.R w 0, ∀ Q : Place_1 base_field K, Q.finrank_le_sum_local_contributions 0 X.x →
  Q.val X.x ∉ Set.range b → Q.finrank_le_sum_local_contributions 0 φ ∧ ∃ e : ℕ → base_field, e 0 = 1 ∧
    (∀ j : ℕ, j * e j = -∑ i ∈ Finset.range j, e i * (trdeg_of_independent_coordinate_polynomials X ((φ * exists_real_invertible_intertwiner X b ^ w) ^ (j - i))).eval (Q.val X.x)) ∧
    ∑ j ∈ Finset.range (finrank_adjoin_le_card_of_galois_labels X + 1), e j * (Q.val φ * (∏ i, (Q.val X.x - b i)) ^ w) ^ (finrank_adjoin_le_card_of_galois_labels X - j) = 0
def absolute_height_upper_bound : Prop := Bou_101 → Val.EquivariantRadialContraction → absolute_value_compatibility → global_absolute_value_condition

def absolute_height_product_bound : Prop := ∀ (N : ℕ) (α : ℝ), 0 ≤ α → ∃ A > (0 : ℝ), ∀ (p : ℂ[X]) (c : ℂ) (ρ : ℝ), p.natDegree ≤ N → 0 < ρ →
  ENNReal.ofReal (A * ‖p.eval c‖ ^ α * ρ ^ 2) ≤ ∫⁻ T in Metric.ball c ρ, ENNReal.ofReal (‖p.eval T‖ ^ α)
def absolute_height_sum_bound : Prop := absolute_height_product_bound

def normalized_residue_ratio_abs_bound : Prop := ∀ N m : ℕ, 0 < m → ∃ A : ℝ, 0 ≤ A ∧ uniform_galois_plane_property fun _ K _ _ _ _ _ _ C => ∀ (X Y : Frame base_field K)
  (s : ℕ) (b : Fin s → base_field) (σ : base_field →+* ℂ), MarkedNodePair C Y b N → ∀ φ ∈ X.R m 0, embedding_order_condition C X σ m φ →
    ∀ Q : Place_1 base_field K, Q.finrank_le_sum_local_contributions 0 Y.x → ∀ ρ > (0 : ℝ), (∀ j, ρ ≤ ‖σ (Q.val Y.x - b j)‖) →
      ‖σ (Q.val (φ * Y.D X.x ^ m))‖ * ρ ^ m ≤ Real.exp A
def polynomial_degree_of_modulus_approximation : Prop := Val.EquivariantRadialContraction → DifferentialExactnessHypotheses → local_height_condition_3 → global_absolute_value_condition → absolute_height_product_bound → normalized_residue_ratio_abs_bound

def global_height_hypothesis_1 : Prop := uniform_frame_condition fun K _ _ X _ _ => ∀ (v : AbsoluteValue base_field ℝ) (β : Valuation base_field ℝ≥0) (N : ℕ),
  ⇑v = hom_100 β → finrank_adjoin_le_card_of_galois_labels X ≤ N → ∀ c, ∀ ρ > 0, ∀ μ, PowerSeriesFrobeniusLift β X.x c ρ μ → compatible_field_maps μ.valuationSubring v ∧
    (∀ a, μ (algebraMap base_field K a) = β a) ∧ ∀ (w : ℕ) (φ : K),
    (weighted_membership_condition X μ.valuationSubring w φ → v N.factorial ^ (N ^ 2 * w) * (μ φ * ρ ^ w) ≤ 1) ∧
    (weighted_membership_condition X μ.valuationSubring.nonunits w φ → v N.factorial ^ (N ^ 2 * w) * (μ φ * ρ ^ w) < 1)
def absolute_height_power_bound : Prop := Val.EquivariantRadialContraction → global_height_hypothesis_1

def normalized_residue_ratio_padic_integrality : Prop := uniform_frame_condition fun K _ _ X _ b => ∀ (v : AbsoluteValue base_field ℝ) (N m : ℕ), IsNonarchimedean v →
  finrank_adjoin_le_card_of_galois_labels X ≤ N → ∀ φ ∈ X.R m 0, (∀ V : ValuationSubring K, compatible_field_maps V v → weighted_membership_condition X V m φ) → ∀ Q : Place_1 base_field K, Q.finrank_le_sum_local_contributions 0 X.x → ∀ ρ > (0 : ℝ),
    (∀ j, ρ ≤ v (Q.val X.x - b j)) → v N.factorial ^ (N ^ 2 * m + 1) * (v (Q.val φ) * ρ ^ m) ≤ 1
def polynomial_height_of_modulus_approximation : Prop := Val.EquivariantRadialContraction → local_height_condition_3 → global_absolute_value_condition → global_height_hypothesis_1 → normalized_residue_ratio_padic_integrality

def finite_frobenius_lift_radii : Prop := uniform_galois_plane_property fun F K _ _ _ _ _ _ C => ∀ (X : Frame base_field K) (s N : ℕ) (b : Fin s → base_field)
  (β : Valuation base_field ℝ≥0) (p : ℕ) (T : Finset (Set K)) (i : Fin s), MarkedNodePair C X b N → p ≠ 0 → β p < 1 →
    {ρ | 0 < ρ ∧ ∃ μ, PowerSeriesFrobeniusLift β X.x (b i) ρ μ ∧ {φ ∈ μ.valuationSubring | C.cartier_image_condition F φ} ∈ T}.Finite
def absolute_height_inverse_bound : Prop := Val.EquivariantRadialContraction → galois_invariant_comap_height_bound → finite_frobenius_lift_radii

def wronskian_product_span_inclusion : Prop := uniform_frame_condition fun K _ _ X _ _ => ∀ (β : Valuation base_field ℝ≥0) (N w : ℕ), finrank_adjoin_le_card_of_galois_labels X ≤ N →
  β N.factorial = 1 → ∀ c, ∀ ρ > 0, ∀ μ, PowerSeriesFrobeniusLift β X.x c ρ μ → ∀ (θ φ ψ : K) (a a' : base_field), θ ≠ 0 → μ θ * ρ ≤ 1 →
    μ (φ / θ ^ w) ≤ 1 → μ (ψ / θ ^ w) ≤ 1 → μ (φ / θ ^ w - algebraMap base_field K a) < 1 →
    μ (ψ / θ ^ w - algebraMap base_field K a') < 1 → μ (φ * X.D ψ - ψ * X.D φ) * ρ ^ (2 * w + 1) < 1
def absolute_value_condition_of_radial_contraction_2 : Prop := Val.EquivariantRadialContraction → wronskian_product_span_inclusion

def square_corner_bounds_of_compatible_maps : Prop := uniform_frame_condition fun K _ _ X _ b => ∀ (v : AbsoluteValue base_field ℝ) (β : Valuation base_field ℝ≥0)
  (N w r p : ℕ) (e : Fin r → K), ⇑v = hom_100 β → finrank_adjoin_le_card_of_galois_labels X ≤ N → v N.factorial = 1 → p ≠ 0 → v p < 1 → 0 < w →
  LinearIndependent base_field e → Submodule.span base_field (.range e) = X.R w 0 →
  (∀ j c, ∀ ρ > 0, ∀ μ, PowerSeriesFrobeniusLift β X.x c ρ μ → μ (e j) * ρ ^ w ≤ 1) →
  (∀ (a : Fin r → base_field) (U : Finset K), (∀ j, v (a j) ≤ 1) → (∃ j, v (a j) = 1) → ∃ V, compatible_field_maps V v ∧
    ∀ u ∈ U, (X.D u / u) ^ w / ∑ j, a j • e j ∈ V) → SquareCornerBounds v X b w e 0
def absolute_height_local_bound : Prop := Val.EquivariantRadialContraction → square_corner_bounds_of_compatible_maps

def absolute_height_global_bound : Prop := uniform_galois_plane_property fun F K _ _ _ _ _ _ C => ∀ (X : Frame base_field K) (s N g ν : ℕ) (b : Fin s → base_field)
  (l : FinitePlace F) (W : Finset ℕ), MarkedNodePair C X b N → prime_matrix_condition_of_siegel_geometry base_field K = g → 2 ≤ g → (∀ w ∈ W, 2 ≤ w) →
  l N.factorial = 1 → finite_place_condition_at_indices C X g l ν → ∃ G : ∀ w, Fin (dim g w) → K, (∀ w ∈ W, ∀ j, C.cartier_image_condition F (G w j)) ∧
    ∀ v β, UniformSectionFrameBounds v l → ⇑v = hom_100 β → Num_100 β X b W G ν
def global_height_bound_of_place_comparisons : Prop := AbsoluteValueExtensionLaws → DifferentialExactnessHypotheses → global_height_hypothesis_1 → finite_frobenius_lift_radii → wronskian_product_span_inclusion → square_corner_bounds_of_compatible_maps → absolute_height_global_bound

def prime_power_window_of_small_perturbation : Prop := uniform_frame_condition fun K _ _ X _ b => ∀ (β : Valuation base_field ℝ≥0) (W : Finset ℕ) (g ν : ℕ)
  (G G' : ∀ w, Fin (dim g w) → K), 2 ∈ W → Num_100 β X b W G ν → (∀ w ∈ W, ∃ A : Matrix (Fin (dim g w)) (Fin (dim g w)) base_field,
    (∀ i j, β (A i j) < 1) ∧ ∀ i, G' w i = G w i + ∑ j, A i j • G w j) → Num_100 β X b W G' ν
def absolute_height_degree_bound : Prop := Val.EquivariantRadialContraction → prime_power_window_of_small_perturbation

def absolute_height_discriminant_bound : Prop := uniform_frame_condition fun K _ _ X _ b => ∀ (β : Valuation base_field ℝ≥0) (g ν n₀ n₁ : ℕ)
  (G : ∀ w, Fin (dim g w) → K) (q : base_field), 0 < n₀ → Odd n₁ → β q < 1 → Num_100 β X b (homogeneous_elimination_estimate n₀ n₁) G ν →
    ∀ η ∈ homogeneous_relations_of_aeval_kernel (hom_100 β) X n₀ n₁ G q ν, η ∈ X.R 2 0 ∧ ∀ i, {ρ | 0 < ρ ∧ 1 ≤ integral_and_residue_independent (hom_100 β) X b 2 η (b i) ρ}.Finite
def absolute_height_coefficient_bound : Prop := Val.EquivariantRadialContraction → DifferentialExactnessHypotheses → absolute_height_discriminant_bound

def absolute_height_coordinate_bound : Prop := uniform_galois_plane_property fun F K _ _ _ _ _ _ C => ∀ (X : Frame base_field K) (g ν n₀ n₁ : ℕ)
  (G : ∀ w, Fin (dim g w) → K) (q : F) (v : AbsoluteValue base_field ℝ) (l : FinitePlace F), C.cartier_image_condition F X.x → UniformSectionFrameBounds v l →
  (∀ w ∈ homogeneous_elimination_estimate n₀ n₁, ∀ j, C.cartier_image_condition F (G w j)) → ∀ η ∈ homogeneous_relations_of_aeval_kernel v X n₀ n₁ G (up q) ν,
    η ∈ exists_simultaneous_valuation_witness (k := base_field) v {η' ∈ homogeneous_relations_of_aeval_kernel v X n₀ n₁ G (up q) ν | C.cartier_image_condition F η'}
def absolute_height_field_bound : Prop := AbsoluteValueExtensionLaws → galois_derivation_and_linear_descent → absolute_height_coordinate_bound

def height_comparison_condition_1 : Prop := uniform_galois_plane_property fun F K _ _ _ _ _ _ C => ∀ (P : FinitePlaceParameters F) (X : Frame base_field K) (s r N g ν n₀ n₁ : ℕ)
  (b : Fin s → base_field) (u : Fin r → Fin s → base_field) (η : ℝ) (G : ∀ w, Fin (dim g w) → K) (q : F)
  (v : AbsoluteValue base_field ℝ) (β : Valuation base_field ℝ≥0) (l : FinitePlace F), MarkedNodePair C X b N → EquivariantHeightBounds F b u η →
  0 < n₀ → Odd n₁ → UniformSectionFrameBounds v l → ⇑v = hom_100 β → q ≠ 0 → l q < 1 → (∀ w ∈ homogeneous_elimination_estimate n₀ n₁, ∀ j, C.cartier_image_condition F (G w j)) →
  Num_100 β X b (homogeneous_elimination_estimate n₀ n₁) G ν → ValuationOperatorBounds v X b n₀ n₁ G (up q) ν u 0 (Real.log (v (up (P.π l / P.p l))))
def height_comparison_of_coordinate_bounds : Prop := Val.EquivariantRadialContraction → laurent_order_condition_2 → absolute_height_normalization → absolute_height_discriminant_bound → absolute_height_coordinate_bound → height_comparison_condition_1

def absolute_height_uniform_bound : Prop := uniform_galois_plane_property fun F K _ _ _ _ _ _ C => ∀ (X : Frame base_field K) (s N g ν : ℕ) (b : Fin s → base_field)
  (l : FinitePlace F) (W : Finset ℕ) (e : ∀ w, Fin (dim g w) → K) (v₀ : AbsoluteValue base_field ℝ) (t κ : ℝ),
  MarkedNodePair C X b N → prime_matrix_condition_of_siegel_geometry base_field K = g → 2 ≤ g → (∀ w ∈ W, 2 ≤ w) → 2 ∈ W → l N.factorial = 1 → finite_place_condition_at_indices C X g l ν →
  (∀ w ∈ W, ∀ j, C.cartier_image_condition F (e w j)) → IsNonarchimedean v₀ → 0 < t → 0 ≤ κ → (∀ a : F, v₀ (up a) = l a ^ t) →
  (∀ w ∈ W, SquareCornerBounds v₀ X b w (e w) (t * κ)) → ∃ c₀ : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F,
    (∀ w i j, l (c₀ w i j) ≤ Real.exp κ) ∧ ∀ c : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F,
      (∀ w ∈ W, ∀ i j, l (c w i j - c₀ w i j) < Real.exp (-κ)) →
        (∀ w ∈ W, (c w).det ≠ 0) ∧ ∀ v β, UniformSectionFrameBounds v l → ⇑v = hom_100 β → Num_100 β X b W (aeval_preserves_congruence e c) ν
def absolute_height_finiteness : Prop := Val.EquivariantRadialContraction → galois_derivation_and_linear_descent → DifferentialExactnessHypotheses → absolute_height_global_bound → prime_power_window_of_small_perturbation → absolute_height_uniform_bound

def prime_power_window_absolute_value_bound : Prop := ∀ d : ℕ, ∃ A : ℝ, 0 ≤ A ∧ uniform_galois_plane_property fun F K _ _ _ _ _ _ C => finrank ℚ F ≤ d → ∀ (P : FinitePlaceParameters F)
  (X : Frame base_field K) (s r N g n₀ n₁ : ℕ) (b : Fin s → base_field) (u : Fin r → Fin s → base_field) (η B : ℝ)
  (e : ∀ w, Fin (dim g w) → K) (S : Finset (FinitePlace F)) (ν : FinitePlace F → Fin g), MarkedNodePair C X b N →
  EquivariantHeightBounds F b u η → prime_matrix_condition_of_siegel_geometry base_field K = g → 2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → (∀ w ∈ homogeneous_elimination_estimate n₀ n₁, ∀ j, C.cartier_image_condition F (e w j)) →
  ultrafilter_bounded F X b (homogeneous_elimination_estimate n₀ n₁) e N B → (∀ l ∈ S, l N.factorial = 1 ∧ finite_place_condition_at_indices C X g l (ν l)) →
  ∃ (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (q : F), q ≠ 0 ∧
    ht (fun _ : Fin g => up q) ≤ A * (B + ∑ l ∈ S, sum_sq_norm_inner_matrix_mul_vec_eq l + algebraic_dependence_over_tower F + 1) ∧
    (∀ k, ∀ w ∈ homogeneous_elimination_estimate n₀ n₁, (c k w).det ≠ 0 ∧
      ∀ i, ht (fun j => up (c k w i j)) ≤ A * (B + ∑ l ∈ S, sum_sq_norm_inner_matrix_mul_vec_eq l + algebraic_dependence_over_tower F + 1)) ∧
    ∀ l ∈ S, l q = l (P.π l) ∧ ∀ v, UniformSectionFrameBounds v l →
      ValuationOperatorBounds v X b n₀ n₁ (aeval_preserves_congruence e (c (ν l))) (up q) (ν l) u 0 (Real.log (v (up (P.π l / P.p l))))
def absolute_value_bound_of_uniform_height_bound : Prop := AbsoluteValueExtensionLaws → Val.EquivariantRadialContraction → height_comparison_condition_1 → absolute_height_uniform_bound → prime_power_window_absolute_value_bound

structure ArchimedeanFormConditions : Prop where
  form : DifferentialExactnessHypotheses
  number_field_abs_value_condition_5 : absolute_height_extension
  eq : global_absolute_value_condition
  inf : normalized_residue_ratio_abs_bound
  fin : normalized_residue_ratio_padic_integrality
  matrix_condition_of_equivariant_contraction : prime_power_window_absolute_value_bound

end w_arith.ValuedFieldExtensions_5.valued_extension_condition
