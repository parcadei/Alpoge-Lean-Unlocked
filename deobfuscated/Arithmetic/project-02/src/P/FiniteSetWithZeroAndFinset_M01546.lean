import P.Szpiro_M14091
import P.WittCoordinateLift_M05499
import P.RationalUltrascale_M62789

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.wit_100

open Module IntermediateFieldIndependence_2 NumberField DynamicalSetting_1 valued_extension_condition

def witt_minpoly_parameter_inequality : Prop := universal_witt_condition fun _ Ω F _ _ _ _ _ _ _ C => 4 * (prime_matrix_condition_of_siegel_geometry Ω F - 1) * C.la ≤ prime_matrix_condition_of_siegel_geometry Ω F * C.mem_level_three_of_related

def wronskian_product_span_inclusion : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (X : Frame k K), 2 ≤ prime_matrix_condition_of_siegel_geometry k K →
  X.R 32 0 ≤ Submodule.span k {φ | ∃ a ∈ X.R 7 0, ∃ a' ∈ X.R 7 0, ∃ c ∈ X.R 17 0, φ = (a * X.D a' - a' * X.D a) * c}

def sta_100 : Prop := universal_witt_condition fun L Ω F _ _ _ _ _ _ t C => ∀ (β : AbsoluteValueExtensionPoint L t) (r : ℕ) (e : Fin r → F), ∀ η > (0 : ℝ),
  Submodule.span Ω (.range e) = C.X.R 32 0 → valued_family_condition β.1 (C.ν 32 β) e → ∃ γ : Matrix (Fin r) (Fin r) Ω, γ.det ≠ 0 ∧
    eta_100 (β.1 γ.det) ≤ delta L C.X β.1 + η ∧
      ∀ i, ∑ j, γ i j • e j ∈ exists_simultaneous_valuation_witness (Val.hom_100 β.1) (Loc.prods_1 (Loc.valuation_bounded_set C.X β.1) (Loc.exists_ball_differentiable_scaled_chart C.X β.1 17))

section

variable {K : Type} [Field K] [Algebra base_field K] (g : ℕ) (v : AbsoluteValue base_field ℝ) (X : Frame base_field K) {s : ℕ}
  (b : Fin s → base_field) (N : ℕ)

def exists_auxiliary_polynomial_degree_bound (a : K × K × K) : K := (a.1 * X.D a.2.1 - a.2.1 * X.D a.1) * a.2.2

def triple_place_condition (p : ℕ → K → Prop) (a : K × K × K) : Prop :=
  (a.1 ∈ X.R 7 0 ∧ p 7 a.1) ∧ (a.2.1 ∈ X.R 7 0 ∧ p 7 a.2.1) ∧ a.2.2 ∈ X.R 17 0 ∧ p 17 a.2.2

def complex_realization_condition (y : ℝ) : Prop := ∀ a : Fin (dim g 32) → K × K × K, (∀ i, triple_place_condition X (ConePolynomialSystem.WittCoordinateLift v X b N) (a i)) →
  Real.exp y * weighted_coordinate_height v X b N 32 (fun i => exists_auxiliary_polynomial_degree_bound X (a i)) ≤ 1

def height_threshold (y : ℝ) : Prop := ∀ (a : Fin (dim g 32) → K × K × K) (U : Finset K),
  (∀ i, triple_place_condition X (fun w φ =>
    ∀ V : ValuationSubring K, compatible_field_maps V v → ∃ c ∈ V, ∃ u ∈ U, φ = c * (X.D u / u) ^ w) (a i)) →
    ∃ (e : Fin (dim g 32) → K) (γ : Matrix (Fin (dim g 32)) (Fin (dim g 32)) base_field),
      (∀ j, e j ∈ X.R 32 0 ∧ ∀ V : ValuationSubring K, compatible_field_maps V v → weighted_membership_condition X V 32 (e j)) ∧
      (∀ i, exists_auxiliary_polynomial_degree_bound X (a i) = ∑ j, γ i j • e j) ∧
        Real.exp y * v γ.det ≤ 1

def FiniteSetWithZeroAndFinset (w : ℕ) (V : ℝ) : Prop := ∃ (r : ℕ) (f : Fin r → K) (Z : Finset base_field), LinearIndependent base_field f ∧
  Submodule.span base_field (.range f) = X.R w 0 ∧ number_field_descent fun E _ _ _ => ∀ T : Ext E, (∀ a ∈ Z, GeneratedFunctionAlgebra E a) →
    T.lie_word_functional_of_graph_condition (fun v => -Real.log (weighted_coordinate_height v X b N w f)) = finrank ℚ E * V

end

def approximation_condition : Prop := ∀ g n : ℕ, 2 ≤ g → ∃ (N₀ : ℕ) (A₀ : ℝ), ∀ ε > (0 : ℝ), ∃ A : ℝ, ∀ (F K : Type) [Field F]
  [NumberField F] [Algebra F base_field] [Field K] [Algebra base_field K] [IsCurveFunctionField base_field K] (C : GaloisEquivariantPlaneData F K n), prime_matrix_condition_of_siegel_geometry base_field K = g →
  ∃ (X : Frame base_field K) (s : ℕ) (b : Fin s → base_field) (V₁ V₂ : ℝ) (Z : Finset base_field), MarkedNodePair C X b N₀ ∧
    ht b ≤ A₀ * (C.H + 1) ∧ FiniteSetWithZeroAndFinset X b (33 * N₀ ^ 2) 1 V₁ ∧ FiniteSetWithZeroAndFinset X b (33 * N₀ ^ 2) 2 V₂ ∧
    4 * (g - 1) * V₁ ≤ g * (V₂ - V₁) + ε * C.H + A ∧ number_field_descent fun E _ _ _ => ∀ (T : Ext E) (S : Finset (FinitePlace E))
      (y : FinitePlace E → ℝ), (∀ a ∈ Z, GeneratedFunctionAlgebra E a) → (∀ v ∈ S, complex_realization_condition g (T.fin v) X b (33 * N₀ ^ 2) (y v)) →
        (g - 1) * ∑ v ∈ S, y v ≤ finrank ℚ E * ((2 * g + 1) * (V₂ - V₁) + ε * C.H + A)

def marked_node_nonarchimedean_realization : Prop := ∀ g N₀ : ℕ, ∃ M : ℕ, M ≠ 0 ∧ uniform_galois_plane_property fun _ K _ _ _ _ _ _ C => ∀ (X : Frame base_field K) (s : ℕ)
  (b : Fin s → base_field) (v : AbsoluteValue base_field ℝ) (y : ℝ), MarkedNodePair C X b N₀ → IsNonarchimedean v → height_threshold g v X y →
    complex_realization_condition g v X b (33 * N₀ ^ 2) (y + Real.log (v M))

def frame_height_threshold_of_finite_place_index : Prop := ConePolynomialSystem.frame_place_transfer fun E K _ _ _ _ _ C j => ∀ (X : Frame base_field K) (l : FinitePlace E) (n : ℕ) (q : E)
  (v : AbsoluteValue base_field ℝ), 2 ≤ prime_matrix_condition_of_siegel_geometry base_field K → X.x ∈ Set.range j → valued_extension_condition.UniformSectionFrameBounds v l → q ≠ 0 → l q < 1 →
    (∀ a, l a < 1 → l a ≤ l q) →
    valuation_subring_index_condition_1 C (l.maximalIdeal.valuation E).valuationSubring n →
      height_threshold (prime_matrix_condition_of_siegel_geometry base_field K) v X (-(n * Real.log (v (up q))))

def degree_bound_le_of_le_genus : Prop := ∀ N₀ N w g : ℕ, ∀ ε > (0 : ℝ), w * N₀ ^ 2 + N₀ ≤ N → 0 < w → 2 ≤ g → ∃ A : ℝ,
  ConePolynomialSystem.frame_place_transfer fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : GaloisEquivariantPlaneData F K n) (X : Frame base_field K) (s : ℕ) (b : Fin s → base_field)
    (V : ℝ), prime_matrix_condition_of_siegel_geometry base_field K = g → (∀ y, P.cartier_image_condition F y ↔ y ∈ Set.range j) → MarkedNodePair P X b N₀ → FiniteSetWithZeroAndFinset X b N w V →
      finrank ℚ F * (V + A) ∈ absolute_value_extension_estimate C w ∧ ∀ h ∈ absolute_value_extension_estimate C w, finrank ℚ F * V ≤ h + finrank ℚ F * (ε * ht b + A)

end w_arith.ValuedFieldExtensions_5.wit_100
