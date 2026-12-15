import P.ConePolynomialSystem_M63603
import P.AbsoluteValueExtensionEstimate_M25365
import P.Closed_M25736

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ConePolynomialSystem

open Module IntermediateFieldIndependence_2 IntermediateField NumberField DynamicalSetting_1 valued_extension_condition Polynomial
open SmoothCurve_1 (embedding_pair_size is_curve_cover QuadraticAlgebraPresentation bivariate_height_1)
open scoped Classical

set_option linter.unusedVariables false

section

variable {k K : Type} [Field k] [Field K] [Algebra k K] (v : k → ℝ) (X : Frame k K) {s : ℕ} (b : Fin s → k)

def WittCoordinateLift (N w : ℕ) (φ : K) : Prop := ∀ Q, frame_place_condition X b N Q → v (Q.val φ) * (⨅ l, v (Q.val X.x - b l)) ^ w ≤ 1

def WeightedAutomorphyFactor (p : k[X]) (m : ℕ) (a A : ℝ) : Prop := ∀ i j, j ≠ i → a * pow_dvd_of_mem_sup_span v p (b i) (v (b i - b j)) ≤
  A * (∏ l ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l))) ^ m

def quadruple_pair_condition (r R : ℝ) : Prop := 0 < r ∧ ∀ i j, j ≠ i → r ≤ v (b i - b j) ∧ v (b i - b j) ≤ R

end

section

variable {E K : Type} [Field E] [NumberField E] [Algebra E base_field] [Field K] [Algebra base_field K] (A : Set K)
  (X : Frame base_field K) (m : ℕ)

structure LocalBasisMatrices {N : ℕ} (f : Fin N → K) (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E)
    (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E) : Prop where
  mem : ∀ j, f j ∈ A
  basis : LinearIndependent base_field f ∧ Submodule.span base_field (.range f) = X.R m 0
  inf : ∀ v, (γ v).det ≠ 0 ∧ ∀ i (σ : base_field →+* ℂ), (∀ a : E, ‖σ (up a)‖ = v a) →
    embedding_pair_size σ m (∑ j, up (γ v i j) • f j) X.x ≤ 1
  fin : ∀ v, (γ' v).det ≠ 0 ∧ ∀ i (v' : AbsoluteValue base_field ℝ) (V : ValuationSubring K), (∀ a : E, v' (up a) = v a) →
    compatible_field_maps V v' → ∃ c ∈ V, ∃ u ∈ A, ∑ j, up (γ' v i j) • f j = c * (X.D u / u) ^ m
  unit : {v : FinitePlace E | v (γ' v).det ≠ 1}.Finite

variable (E) in
def absolute_height_threshold (h : ℝ) : Prop := ∀ (N : ℕ) (f : Fin N → K) (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) γ',
  LocalBasisMatrices A X m f γ γ' → compact_chart_density_gluing γ γ' ≤ h

def ScaledFiltrationCompatibility (C : SmoothCurve_1 E) (j : C.field →+* K) : Prop :=
  (∀ a : E, j (algebraMap E _ a) = algebraMap base_field K (up a)) ∧ adjoin base_field (Set.range j) = ⊤

end

def uniform_place_condition_1 (N₀ N w : ℕ) (p : ∀ (K : Type) [Field K] [Algebra base_field K] (_ : Frame base_field K) (s : ℕ),
    (Fin s → base_field) → Prop) : Prop :=
  uniform_frame_condition fun K _ _ X s b => finrank_adjoin_le_card_of_galois_labels X + s ≤ N₀ → w * N₀ ^ 2 + N₀ ≤ N → 0 < w → p K X s b

def frame_place_transfer (p : ∀ (E K : Type) [Field E] [NumberField E] [Algebra E base_field] [Field K] [Algebra base_field K]
    (C : SmoothCurve_1 E), (C.field →+* K) → Prop) : Prop := ∀ (E K : Type) [Field E] [NumberField E] [Algebra E base_field]
  [Field K] [Algebra base_field K] [IsCurveFunctionField base_field K] (C : SmoothCurve_1 E) (j : C.field →+* K), ScaledFiltrationCompatibility C j → p E K C j

def FiniteSetWithZeroAndFinset : Prop := ∀ N₀ N w, uniform_place_condition_1 N₀ N w fun K _ _ X _ b => {Q | frame_place_condition X b N Q}.Finite ∧
  ∀ (r : ℕ) (f : Fin r → K), LinearIndependent base_field f → (∀ j, f j ∈ X.R w 0) → ∃ Q : Fin r → Place_1 base_field K,
    (∀ j, frame_place_condition X b N (Q j) ∧ (Q j).val X.x ∉ Set.range b) ∧ (Matrix.of fun i j => (Q j).val (f i)).det ≠ 0

def number_field_abs_bound_condition : Prop := ∀ (E P : Type) [Field E] [Finite P] (v : AbsoluteValue E ℝ) (r : ℕ) (a : Fin r → P → E),
  (∃ Q : Fin r → P, (Matrix.of fun i j => a i (Q j)).det ≠ 0) → ∃ γ : Matrix (Fin r) (Fin r) E,
    v γ.det * ⨆ Q : Fin r → P, v (Matrix.of fun i j => a i (Q j)).det = 1 ∧ ∀ i y, v (∑ j, γ i j * a j y) ≤ 1

def archimedean_bound_1 : Prop := ∀ (v : AbsoluteValue base_field ℝ) (p : base_field[X]) (c e : base_field) (N : ℕ) (Λ : Finset ℕ) (t : ℝ), e ≠ 0 →
  (∀ l ∈ Λ, l ≤ N ∧ v (p.eval (c + l * e)) ≤ t) → p.natDegree < Λ.card →
    (IsNonarchimedean v → v N.factorial ^ N * pow_dvd_of_mem_sup_span v p c (v e) ≤ t) ∧
      ((∀ j : ℕ, v j = j) → pow_dvd_of_mem_sup_span v p c (v e) ≤ (N + 1) ^ (N + 1) * t)

def nonarchimedean_bound_1 : Prop := ∀ N₀ N w, ∃ A : ℝ, uniform_place_condition_1 N₀ N w fun _ _ _ X _ b => ∀ (v : AbsoluteValue base_field ℝ), ∀ φ ∈ X.R w 0,
  WittCoordinateLift v X b N w φ → ∀ i, 0 < i → i ≤ N₀ →
    (IsNonarchimedean v → WeightedAutomorphyFactor v b (trdeg_of_independent_coordinate_polynomials X ((φ * exists_real_invertible_intertwiner X b ^ w) ^ i)) (w * i) (v N.factorial ^ N) 1) ∧
      ((∀ j : ℕ, v j = j) → WeightedAutomorphyFactor v b (trdeg_of_independent_coordinate_polynomials X ((φ * exists_real_invertible_intertwiner X b ^ w) ^ i)) (w * i) 1 A)

def place_comparison_condition_3 : Prop := ∀ N₀ N w, uniform_place_condition_1 N₀ N w fun K _ _ X _ b => ∀ (v : AbsoluteValue base_field ℝ), IsNonarchimedean v →
  ∀ φ ∈ X.R w 0, WittCoordinateLift v X b N w φ → ∀ V, compatible_field_maps V v →
    ∃ i, (N.factorial : K) ^ (N + 1) * φ * (X.x - algebraMap base_field K (b i)) ^ w ∈ V

def witt_growth_condition : Prop := uniform_frame_condition fun _ _ _ X _ b => ∀ w i : ℕ, 0 < w → 0 < i → ∀ φ ∈ X.R w 0, ∀ l,
  (trdeg_of_independent_coordinate_polynomials X ((φ * exists_real_invertible_intertwiner X b ^ w) ^ i)).eval (b l) = 0

def tag_angle_condition : Prop := ∀ (s m : ℕ) (b : Fin s → ℂ) (p : ℂ[X]) (A r R : ℝ) (T : ℂ) (i : Fin s), 2 ≤ s → 0 < m →
  quadruple_pair_condition (fun z : ℂ => ‖z‖) b r R → p.natDegree ≤ (s - 2) * m → p.eval (b i) = 0 → WeightedAutomorphyFactor (fun z : ℂ => ‖z‖) b p m 1 A →
  (∀ l, ‖T - b i‖ ≤ ‖T - b l‖) → ‖p.eval T‖ ≤ (s * m + 1) * 2 ^ (s * m) * A *
    (∏ l ∈ Finset.univ.erase i, ‖T - b l‖) ^ m * min 1 (min (‖T - b i‖ / r) (R / ‖T - b i‖))

def weighted_radial_decay_bound : Prop := ∀ N₀ N w, ∃ A : ℝ, uniform_place_condition_1 N₀ N w fun K _ _ X _ b => ∀ (χ : K →+* ℂ) (r R : ℝ), ∀ φ ∈ X.R w 0,
  WittCoordinateLift (fun a => ‖χ (algebraMap base_field K a)‖) X b N w φ → quadruple_pair_condition (fun a => ‖χ (algebraMap base_field K a)‖) b r R →
    ∃ i, ∀ ρ, ρ = ‖χ (X.x - algebraMap base_field K (b i))‖ →
      0 < ρ ∧ ‖χ φ‖ * ρ ^ w ≤ A * min 1 (min (ρ / r) (R / ρ)) ^ (1 / N₀ : ℝ)

def archimedean_bound : Prop := ∀ δ > (0 : ℝ), ∃ A : ℝ, ∀ (c : ℂ) (r R : ℝ), 0 < r → r ≤ R →
  ∫⁻ T : ℂ, ENNReal.ofReal (min (‖T - c‖ / r) (R / ‖T - c‖) ^ δ / ‖T - c‖ ^ 2) ≤ ENNReal.ofReal (A * (R / r) ^ δ)

def local_absolute_bound_1 : Prop := ∀ N₀ N w, ∀ δ > (0 : ℝ), ∃ A : ℝ, uniform_place_condition_1 N₀ N w fun K _ _ X _ b => ∀ (σ : base_field →+* ℂ) (r R : ℝ),
  ∀ φ ∈ X.R w 0, WittCoordinateLift (fun a => ‖σ a‖) X b N w φ → quadruple_pair_condition (fun a => ‖σ a‖) b r R → ∀ q : ℚ,
    |(q : ℝ)| * (A * (R / r) ^ δ) ≤ 1 → embedding_pair_size σ w ((q : base_field) • φ) X.x ≤ 1

def point_preserves_bounded_nonvanishing : Prop := uniform_galois_plane_property fun F K _ _ _ _ _ _ C => ∀ S : Finset K, ∃ Z : Finset base_field,
  number_field_descent fun E _ _ _ => (∀ a ∈ Z, GeneratedFunctionAlgebra E a) → ∀ φ ∈ S, C.cartier_image_condition E φ

def global_absolute_bound : Prop := ∀ N₀ : ℕ, ∃ A : ℝ, number_field_descent fun E _ _ _ => ∀ s ≤ N₀, ∀ b : Fin s → E, Function.Injective b →
  ∃ r R : InfinitePlace E → ℝ, (∀ v, r v ≤ R v ∧ quadruple_pair_condition v b (r v) (R v)) ∧
    ∑ v, v.mult * Real.log (R v / r v) ≤ finrank ℚ E * (A * (ht (fun i => up (b i)) + 1))

def arithmetic_abs_condition : Prop := ∀ N₀ N w, uniform_place_condition_1 N₀ N w fun K _ _ X _ b => ∀ (r : ℕ) (f : Fin r → K),
  LinearIndependent base_field f → (∀ j, f j ∈ X.R w 0) → ∃ Z : Finset base_field, number_field_descent fun E _ _ _ => (∀ a ∈ Z, GeneratedFunctionAlgebra E a) →
    (∀ T : Ext E, {v | weighted_coordinate_height (T.fin v) X b N w f ≠ 1}.Finite) ∧
    ∀ v : AbsoluteValue E ℝ, ∃ γ : Matrix (Fin r) (Fin r) E, ∀ v' : AbsoluteValue base_field ℝ, (∀ a, v' (up a) = v a) →
      v γ.det * weighted_coordinate_height v' X b N w f = 1 ∧ ∀ i, WittCoordinateLift v' X b N w (∑ j, up (γ i j) • f j)

def valuation_coefficient_bound : Prop := ∀ N₀ N w r : ℕ, ∀ ε > (0 : ℝ), w * N₀ ^ 2 + N₀ ≤ N → 0 < w → ∃ A : ℝ,
  uniform_galois_plane_property fun F K _ _ _ _ _ _ C => ∀ (X : Frame base_field K) (s : ℕ) (b : Fin s → base_field) (f : Fin r → K),
  MarkedNodePair C X b N₀ → LinearIndependent base_field f → Submodule.span base_field (.range f) = X.R w 0 → ∃ Z : Finset base_field,
    number_field_descent fun E _ _ _ => GeneratedFunctionAlgebra F ≤ GeneratedFunctionAlgebra E → (∀ a ∈ Z, GeneratedFunctionAlgebra E a) → ∀ T : Ext E,
      ∃ (γ : InfinitePlace E → Matrix (Fin r) (Fin r) E) (γ' : _), LocalBasisMatrices {y | C.cartier_image_condition E y} X w f γ γ' ∧
        T.lie_word_functional_of_graph_condition (fun v => -Real.log (weighted_coordinate_height v X b N w f)) ≤ compact_chart_density_gluing γ γ' + finrank ℚ E * (ε * ht b + A)

def absolute_product_condition : Prop := uniform_galois_plane_property fun _ K _ _ _ _ _ _ C =>
  ∃ (X : Frame base_field K) (s N₀ : ℕ) (b : Fin s → base_field), MarkedNodePair C X b N₀

def arithmetic_abs_bound_1 : Prop := frame_place_transfer fun E _ _ _ _ _ _ C j => ∀ (σ : base_field →+* ℂ) (m : ℕ) (φ t : C.field),
  embedding_pair_size σ m (j φ) (j t) = embedding_pair_size (σ.comp (algebraMap E base_field)) m φ t

def embedding_order_of_pair_size : Prop := frame_place_transfer fun E K _ _ _ _ _ C j => ∀ (F : Type) [Field F] [Algebra F base_field] (n : ℕ)
  (P : GaloisEquivariantPlaneData F K n) (X : Frame base_field K) (σ : base_field →+* ℂ) (m : ℕ), (∀ y, P.cartier_image_condition F y → y ∈ Set.range j) → P.cartier_image_condition F X.x →
  ∀ φ ∈ Set.range j, embedding_pair_size σ m φ X.x ≤ 1 → (2 ≤ m → embedding_order_condition P X σ m φ) ∧ (0 < m → embedding_order_condition P X σ (m * 2) (φ ^ 2))

def arithmetic_growth_condition : Prop := uniform_galois_plane_property fun F K _ _ _ _ _ _ P => ∀ (X : Frame base_field K) (s N₀ m : ℕ) (b : Fin s → base_field),
  MarkedNodePair P X b N₀ → 0 < m → ∃ B : ℝ, number_field_descent fun E _ _ _ => ∀ (C : SmoothCurve_1 E) (j : C.field →+* K), ScaledFiltrationCompatibility C j →
    (∀ y, P.cartier_image_condition F y → y ∈ Set.range j) → absolute_height_threshold E (Set.range j) X m (finrank ℚ E * B)

def intermediate_field_valuation_condition_1 : Prop := frame_place_transfer fun E K _ _ _ _ _ C j => ∀ (X : Frame base_field K) (m : ℕ) (h : ℝ), X.x ∈ Set.range j →
  0 < m → (number_field_height_condition_5 C m h ↔ absolute_height_threshold E (Set.range j) X m h)

def smooth_curve_quadratic_presentation : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve_1 F),
  ∃ (n : ℕ) (z : Fin 2 → C.field) (G : MvPolynomial (Fin 2) F), QuadraticAlgebraPresentation n z G

def Base : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve_1 F) (n : ℕ) (z : Fin 2 → C.field)
  (G : MvPolynomial (Fin 2) F), QuadraticAlgebraPresentation n z G → ∃ (K : Type) (_ : Field K) (_ : Algebra F base_field) (_ : Algebra base_field K)
    (_ : IsCurveFunctionField base_field K) (j : C.field →+* K) (P : GaloisEquivariantPlaneData F K n), ScaledFiltrationCompatibility C j ∧ prime_matrix_condition_of_siegel_geometry base_field K = C.prime_matrix_condition_of_siegel_geometry ∧
      finrank ℚ F * P.H ≤ bivariate_height_1 G ∧ 0 ≤ P.H ∧ ∀ y, P.cartier_image_condition F y ↔ y ∈ Set.range j

def absolute_sum_condition : Prop := frame_place_transfer fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : GaloisEquivariantPlaneData F K n) (X : Frame base_field K)
  (l : FinitePlace F) (ν : ℕ), 2 ≤ prime_matrix_condition_of_siegel_geometry base_field K → (∀ y, P.cartier_image_condition F y ↔ y ∈ Set.range j) → P.cartier_image_condition F X.x →
    exists_integral_model_at_level C (l.maximalIdeal.valuation F).valuationSubring ν → finite_place_condition_at_indices P X (prime_matrix_condition_of_siegel_geometry base_field K) l ν

def GermEmbedding : Prop := frame_place_transfer fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : GaloisEquivariantPlaneData F K n),
  (∀ y, P.cartier_image_condition F y ↔ y ∈ Set.range j) → number_field_descent fun E _ _ _ => ∀ [Algebra F E] (C' : SmoothCurve_1 E) (p : C'.X ⟶ C.X),
    (∀ a : F, up (algebraMap F E a) = up a) → is_curve_cover p →
      ∃ j' : C'.field →+* K, ScaledFiltrationCompatibility C' j' ∧ ∀ y, P.cartier_image_condition E y ↔ y ∈ Set.range j'

def operator_matrix_transport_and_adjoint : Prop := ∀ N₀ g : ℕ, ∀ ε > (0 : ℝ), ∃ A : ℝ, frame_place_transfer fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : GaloisEquivariantPlaneData F K n)
  (X : Frame base_field K) (s : ℕ) (b : Fin s → base_field) (V : ℝ), (∀ y, P.cartier_image_condition F y ↔ y ∈ Set.range j) → MarkedNodePair P X b N₀ →
    ValuedFieldExtensions_5.ConePolynomialSystem X b g ((N₀ + 1) ^ 2) V → ∀ h ∈ absolute_value_extension_estimate C 1, finrank ℚ F * V ≤ h + finrank ℚ F * (ε * ht b + A)

def global_height_condition_1 : Prop := Bou_101 → Val.EquivariantRadialContraction → FiniteSetWithZeroAndFinset
def number_field_abs_bound_hypothesis : Prop := number_field_abs_bound_condition
def local_norm_condition_1 : Prop := archimedean_bound_1
def nonarchimedean_bound_of_interpolation : Prop := Bou_101 → Val.EquivariantRadialContraction → global_absolute_value_condition → archimedean_bound_1 → nonarchimedean_bound_1
def place_comparison_of_nonarchimedean_bound : Prop := Val.EquivariantRadialContraction → Val.aeval_div_prod_pow_mem_valuation_subring → nonarchimedean_bound_1 → place_comparison_condition_3
def number_field_absolute_value_law : Prop := Bou_101 → Val.EquivariantRadialContraction → witt_growth_condition
def tag_angle_of_witt_and_residue : Prop := tag_angle_condition
def absolute_height_of_witt_growth : Prop := Val.EquivariantRadialContraction → nonarchimedean_bound_1 → witt_growth_condition → tag_angle_condition → weighted_radial_decay_bound
def number_field_abs_comparison_condition : Prop := archimedean_bound
def valuation_comparison_criterion : Prop := Val.EquivariantRadialContraction → weighted_radial_decay_bound → archimedean_bound → local_absolute_bound_1
def number_field_abs_extension_condition : Prop := point_preserves_bounded_nonvanishing
def absolute_value_lift : Prop := AbsoluteValueExtensionLaws → global_absolute_bound
def local_bound_of_norm_estimates : Prop := Bou_101 → global_absolute_value_condition → FiniteSetWithZeroAndFinset → number_field_abs_bound_condition → arithmetic_abs_condition
def global_norm_reduction : Prop := AbsoluteValueExtensionLaws → place_comparison_condition_3 → local_absolute_bound_1 → point_preserves_bounded_nonvanishing → global_absolute_bound → arithmetic_abs_condition → valuation_coefficient_bound
def absolute_product_of_interpolation : Prop := Bou_101 → galois_derivation_and_linear_descent → absolute_product_condition
def scheme_local_bound : Prop := Scheme.Ari_101 → arithmetic_abs_bound_1
def scheme_comparison_criterion : Prop := Bou_101 → Scheme.Ari_101 → Scheme.absolute_value_bound_condition_6 → Scheme.embedding_order_of_pair_size_le_one → arithmetic_abs_bound_1 → embedding_order_of_pair_size
def arithmetic_growth_of_local_bounds : Prop := Bou_101 → AbsoluteValueExtensionLaws → ArchimedeanFormConditions → global_absolute_value_condition_5 → FiniteSetWithZeroAndFinset → embedding_order_of_pair_size → arithmetic_growth_condition
def witt_relation_ring_hypothesis : Prop := Bou_101 → AbsoluteValueExtensionLaws → Scheme.Ari_101 → Scheme.absolute_value_bound_condition_6 → Scheme.torsion_conjecture → Scheme.absolute_value_bound_5 →
  Scheme.number_field_absolute_value_condition_9 → Scheme.compatible_valuation_subring_extension → Scheme.differential_parameter_change → arithmetic_abs_bound_1 → intermediate_field_valuation_condition_1
def number_field_abs_growth_condition : Prop := Scheme.Ari_101 → smooth_curve_quadratic_presentation
def iterate_field_degree_condition : Prop := Scheme.Ari_101 → Scheme.absolute_value_bound_condition_6 → Scheme.torsion_conjecture → Scheme.number_field_absolute_value_condition_9 → Scheme.cartier_image_on_subfield_closure →
  Scheme.Tow_100 → Base
def scheme_extension_criterion : Prop := Bou_101 → Scheme.Ari_101 → Scheme.absolute_value_bound_condition_6 → Scheme.AffineRatioCover → Scheme.finite_place_condition_of_smooth_atlas → absolute_sum_condition
def number_field_abs_height_condition : Prop := Scheme.Ari_101 → AbsoluteValueExtensionLaws → GermEmbedding
def admissibility_hypothesis : Prop := SmoothCurve_1.curve_base_change_condition → AbsoluteValueExtensionLaws → valuation_coefficient_bound → intermediate_field_valuation_condition_1 → GermEmbedding → operator_matrix_transport_and_adjoint
def arithmetic_height_reduction : Prop := Bou_101 → SmoothCurve_1.curve_base_change_condition → AbsoluteValueExtensionLaws → valuation_coefficient_bound → absolute_product_condition → arithmetic_growth_condition → intermediate_field_valuation_condition_1 →
  smooth_curve_quadratic_presentation → Base → GermEmbedding → number_field_ideal_condition_16
def genus_bound_criterion : Prop := AbsoluteValueExtensionLaws → Scheme.valuation_level_zero_of_frobenius_lift → embedding_order_of_pair_size → intermediate_field_valuation_condition_1 → Base → absolute_sum_condition → GermEmbedding →
  operator_matrix_transport_and_adjoint → number_field_ideal_condition_16 → (∀ g, 2 ≤ g → SmoothCurve_1.sharp_mordell_conjecture_for_genus g) → polynomial_height_condition_9 → curve_bound_with_log_norms

end w_arith.ValuedFieldExtensions_5.ConePolynomialSystem
