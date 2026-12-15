import P.PadicComplexValuation_M58199
import P.Closed_M45727

set_option autoImplicit false
noncomputable section
namespace evaluation_unit_subgroup.PolynomialLocusMeasures
open MvPolynomial MeasureTheory Filter Topology DynamicalSetting_1 Ana_100.A
open scoped ENNReal
section
variable {k ι κ α : Type} [Field k]
def IsSymplecticLatticeComparison (T : Set (ι → k)) : Set (ι → k) := {x | ∀ P : MvPolynomial ι k, (∀ y ∈ T, eval y P = 0) → eval x P = 0}
def integral_matrix_candidates (q : α → MvPolynomial ι k) (w : MvPolynomial ι k) : Set (ι → k) := {x | (∀ a, eval x (q a) = 0) ∧ eval x w ≠ 0}
def exists_ball_eventually_regular (s : κ → MvPolynomial ι k) (x : ι → k) : κ → k := fun j => eval x (s j)
def has_normalized_inverse_data (C : ℕ) (T : Set (ι → k)) : Prop := ∀ x, (∀ A : MvPolynomial ι k, A.totalDegree ≤ C → (∀ y ∈ T, eval y A = 0) → eval x A = 0) → x ∈ IsSymplecticLatticeComparison T
def root_algebra_compatibility (T : Set (ι → k)) : Prop := T.Nonempty ∧ ∀ A B : MvPolynomial ι k, (∀ x ∈ T, eval x (A * B) = 0) → (∀ x ∈ T, eval x A = 0) ∨ ∀ x ∈ T, eval x B = 0
def coefficient_condition_2 (q : α → MvPolynomial ι k) : Prop := ∀ a, ∃ e, (q a).IsHomogeneous e
end
def weighted_polynomial_measure_condition : Prop := ∀ (O k σ : Type) [CommRing O] [IsNoetherianRing O] [Field k] [Finite σ] (m : MonomialOrder.{0, 0} σ) (J : Ideal (MvPolynomial σ O)), ∃ G : Finset (MvPolynomial σ O),
  ∀ (φ : O →+* k), ∀ p ∈ J, map φ p ≠ 0 → ∃ g ∈ G, g ∈ J ∧ map φ g ≠ 0 ∧ m.degree (map φ g) ≤ m.degree (map φ p)
def theta_stabilizer_action_norm_bound : Prop := ∀ (k ι κ : Type) [Field k] [IsAlgClosed k] [Fintype ι] [Fintype κ] (D : ℕ), ∃ C, ∀ (α : Type) (π : κ → ι) (q : α → MvPolynomial ι k) w,
  (∀ a, (q a).totalDegree ≤ D) → w.totalDegree ≤ D → has_normalized_inverse_data C ((· ∘ π) '' integral_matrix_candidates q w)
def polynomial_measure_condition_18 : Prop := ∀ (X : Type) [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P] (U : Ultrafilter ℕ), ↑U ≤ (atTop : Filter ℕ) →
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (τ : Ω → ℕ → X), IsProbabilityMeasure μ ∧ ∀ f : ℕ → X → ℝ≥0∞, (∀ i, Measurable (f i)) →
    Measurable (fun ω => liminf (fun i => f i (τ ω i)) U) ∧ ∫⁻ ω, liminf (fun i => f i (τ ω i)) U ∂μ ≤ liminf (fun i => ∫⁻ x, f i x ∂P) U
def finite_family_index_3 : Prop := ∀ (A : AutomorphismHeightMeasure) n (c : Fin (n + 1) → ℂ) (a : ℂ), c ≠ 0 → ∑ j, c j * a ^ (j : ℕ) = 0 → A.h ![1, a] ≤ A.h c + Real.log (n + 1)
def cubic_relation_height_bound : Prop := ∃ (A : AutomorphismHeightMeasure) (j : base_field →+* ℂ), ∀ (κ : Type) [Fintype κ] (x : κ → base_field), x ≠ 0 → height_1 x = A.h (j ∘ x)
structure UltrafilterFieldMaps where
  U : Ultrafilter ℕ
  r : ℕ → ℂ → base_field
  top : ↑U ≤ (atTop : Filter ℕ)
  hom : (∀ i, r i 0 = 0 ∧ r i 1 = 1) ∧ ∀ a b, ∀ᶠ i in U, r i (a + b) = r i a + r i b ∧ r i (a * b) = r i a * r i b
structure BoundedLieFiltration extends UltrafilterFieldMaps where
  exists_theta_mem_mul_with_smul_identity : ∀ y : ℕ → base_field, (∃ B, ∀ᶠ i in U, height_1 ![1, y i] ≤ B) ↔ ∃ a, ∀ᶠ i in U, r i a = y i
structure TwoPointTestFunction extends BoundedLieFiltration where
  A : AutomorphismHeightMeasure
  ht : ∀ (κ : Type) [Fintype κ] (x : κ → ℂ), x ≠ 0 → Tendsto (fun i => height_1 (r i ∘ x)) U (𝓝 (A.h x))
def UltrafilterFieldMaps.arithmetic_function_family_of_intertwining (L : UltrafilterFieldMaps) (i : ℕ) {ι : Type} (P : PadicComplexValuation ι) : MvPolynomial ι base_field := ∑ m ∈ P.support, monomial m (L.r i (P.coeff m))
def power_series_valuation_hypothesis : Prop := Nonempty BoundedLieFiltration
def derivation_rank_condition_1 : Prop := Nonempty TwoPointTestFunction
def polynomial_measure_condition_8 : Prop := cubic_relation_height_bound → automorphism_height_estimates → exists_automorphism_measure_with_same_law → polynomial_measure_condition_18 → power_series_valuation_hypothesis → derivation_rank_condition_1
def ideal_extension_condition : Prop := ∀ L : UltrafilterFieldMaps, (∀ a ≠ 0, ∀ᶠ i in L.U, L.r i a ≠ 0) ∧ ∀ (ι : Type) (P : PadicComplexValuation ι), (∀ i, (∀ m, (L.arithmetic_function_family_of_intertwining i P).coeff m = L.r i (P.coeff m)) ∧ (L.arithmetic_function_family_of_intertwining i P).totalDegree ≤ P.totalDegree ∧
    (∀ e, P.IsHomogeneous e → (L.arithmetic_function_family_of_intertwining i P).IsHomogeneous e) ∧ (∀ a, L.arithmetic_function_family_of_intertwining i (C a : PadicComplexValuation ι) = C (L.r i a)) ∧ ∀ j, L.arithmetic_function_family_of_intertwining i (X j : PadicComplexValuation ι) = X j) ∧
  (∀ Q, ∀ᶠ i in L.U, L.arithmetic_function_family_of_intertwining i (P + Q) = L.arithmetic_function_family_of_intertwining i P + L.arithmetic_function_family_of_intertwining i Q ∧ L.arithmetic_function_family_of_intertwining i (P - Q) = L.arithmetic_function_family_of_intertwining i P - L.arithmetic_function_family_of_intertwining i Q ∧ L.arithmetic_function_family_of_intertwining i (P * Q) = L.arithmetic_function_family_of_intertwining i P * L.arithmetic_function_family_of_intertwining i Q) ∧
  (∀ x, ∀ᶠ i in L.U, eval (L.r i ∘ x) (L.arithmetic_function_family_of_intertwining i P) = L.r i (eval x P)) ∧ ∀ (κ : Type) (s : ι → PadicComplexValuation κ), ∀ᶠ i in L.U, L.arithmetic_function_family_of_intertwining i (bind₁ s P) = bind₁ (L.arithmetic_function_family_of_intertwining i ∘ s) (L.arithmetic_function_family_of_intertwining i P)
def square_corner_polynomial_hypothesis : Prop := ∀ (L : UltrafilterFieldMaps) (c : Finset ℂ), ∃ e : ℂ ≃+* Germ (L.U : Filter ℕ) base_field, ∀ a ∈ c, e a = (↑fun i => L.r i a : Germ (L.U : Filter ℕ) base_field)
def even_theta_relations_condition_3 : Prop := ∀ (L : UltrafilterFieldMaps) (ι α γ : Type) (κ β : γ → Type) [Finite ι] [Finite α] [Finite γ] [∀ c, Finite (κ c)] [∀ c, Finite (β c)] (P : α → PadicComplexValuation ι) w (π : ∀ c, ι → κ c)
  (Q : ∀ c, β c → PadicComplexValuation (κ c)) (v : ∀ c, PadicComplexValuation (κ c)), integral_matrix_candidates P w ⊆ ⋃ c, (· ∘ π c) '' integral_matrix_candidates (Q c) (v c) →
    ∀ᶠ i in L.U, integral_matrix_candidates (L.arithmetic_function_family_of_intertwining i ∘ P) (L.arithmetic_function_family_of_intertwining i w) ⊆ ⋃ c, (· ∘ π c) '' integral_matrix_candidates (L.arithmetic_function_family_of_intertwining i ∘ Q c) (L.arithmetic_function_family_of_intertwining i (v c))
def irreducibility_polynomial_measure_condition : Prop := ∀ (L : UltrafilterFieldMaps) (ι κ α β μ ν : Type) [Fintype ι] [Fintype κ] [Finite α] [Finite β] [Fintype μ] [Finite ν] (P : α → PadicComplexValuation ι) w (Q : β → PadicComplexValuation κ) v
  (a : μ → ι) (b : ν → ι) (a' : μ → κ) (b' : ν → κ), (∀ x ∈ integral_matrix_candidates P w, x ∘ a ∈ IsSymplecticLatticeComparison ((· ∘ a') '' {z ∈ integral_matrix_candidates Q v | z ∘ b' = x ∘ b})) →
    ∀ᶠ i in L.U, ∀ x ∈ integral_matrix_candidates (L.arithmetic_function_family_of_intertwining i ∘ P) (L.arithmetic_function_family_of_intertwining i w), x ∘ a ∈ IsSymplecticLatticeComparison ((· ∘ a') '' {z ∈ integral_matrix_candidates (L.arithmetic_function_family_of_intertwining i ∘ Q) (L.arithmetic_function_family_of_intertwining i v) | z ∘ b' = x ∘ b})
def valuation_extension_condition_17 : Prop := ∀ (L : UltrafilterFieldMaps) (ι α : Type) [Fintype ι] [Finite α] (q : α → PadicComplexValuation ι) w, root_algebra_compatibility (integral_matrix_candidates q w) → ∀ᶠ i in L.U, root_algebra_compatibility (integral_matrix_candidates (L.arithmetic_function_family_of_intertwining i ∘ q) (L.arithmetic_function_family_of_intertwining i w))
def continuous_differential_condition_4 : Prop := ∀ (L : UltrafilterFieldMaps) (ι α : Type) [Fintype ι] [Finite α] (q : α → PadicComplexValuation ι) w, ∀ᶠ i in L.U, dim (integral_matrix_candidates (L.arithmetic_function_family_of_intertwining i ∘ q) (L.arithmetic_function_family_of_intertwining i w)) = dim (integral_matrix_candidates q w)
def polynomial_relation_condition_16 : Prop := ∀ (L : UltrafilterFieldMaps) (ι α : Type) [Fintype ι] [Finite α] (q : α → PadicComplexValuation ι) w (T : Set (ι → ℂ)) D, integral_matrix_candidates q w ⊆ IsSymplecticLatticeComparison T → ∃ S : Finset (ι → ℂ), ↑S ⊆ T ∧
  ∀ᶠ i in L.U, ∀ A : MvPolynomial ι base_field, A.totalDegree ≤ D → (∀ y ∈ S, eval (L.r i ∘ y) A = 0) → ∀ x ∈ integral_matrix_candidates (L.arithmetic_function_family_of_intertwining i ∘ q) (L.arithmetic_function_family_of_intertwining i w), eval x A = 0
def has_bounded_valuation_representation : Prop := ∀ (L : BoundedLieFiltration) (ι κ α : Type) [Fintype ι] [Fintype κ] [Finite α] (q : α → PadicComplexValuation ι) (s : κ → PadicComplexValuation ι) (e : ℕ), (∀ j, (s j).IsHomogeneous e) → ∃ c : ℝ, ∀ᶠ i in L.U,
  ∀ x : ι → base_field, x ≠ 0 → (exists_ball_eventually_regular (L.arithmetic_function_family_of_intertwining i ∘ s) x ≠ 0 → height_1 (exists_ball_eventually_regular (L.arithmetic_function_family_of_intertwining i ∘ s) x) ≤ e * height_1 x + c) ∧ (coefficient_condition_2 q → (∀ y ∈ integral_matrix_candidates q 1, exists_ball_eventually_regular s y = 0 → y = 0) → x ∈ integral_matrix_candidates (L.arithmetic_function_family_of_intertwining i ∘ q) 1 →
    exists_ball_eventually_regular (L.arithmetic_function_family_of_intertwining i ∘ s) x ≠ 0 ∧ e * height_1 x ≤ height_1 (exists_ball_eventually_regular (L.arithmetic_function_family_of_intertwining i ∘ s) x) + c)
def norm_kernel_descent {κ : Type} [Finite κ] (F : κ → MvPolynomial κ base_field) (d : ℕ) (x : κ → base_field) : ℝ := limUnder atTop fun l : ℕ => height_1 ((exists_ball_eventually_regular F)^[l] x) / (d : ℝ) ^ l
def norm_kernel_descent_scaling : Prop := ∀ (L : BoundedLieFiltration) (κ α : Type) [Fintype κ] [Finite α] d (q : α → PadicComplexValuation κ) (F : κ → PadicComplexValuation κ), 2 ≤ d → (∀ j, (F j).IsHomogeneous d) → coefficient_condition_2 q →
  (∀ y ∈ integral_matrix_candidates q 1, exists_ball_eventually_regular F y ∈ integral_matrix_candidates q 1 ∧ (exists_ball_eventually_regular F y = 0 → y = 0)) → ∃ c : ℝ, ∀ᶠ i in L.U, let G := L.arithmetic_function_family_of_intertwining i ∘ F; ∀ x ∈ integral_matrix_candidates (L.arithmetic_function_family_of_intertwining i ∘ q) 1, x ≠ 0 → exists_ball_eventually_regular G x ∈ integral_matrix_candidates (L.arithmetic_function_family_of_intertwining i ∘ q) 1 ∧ exists_ball_eventually_regular G x ≠ 0 ∧
    Tendsto (fun l : ℕ => height_1 ((exists_ball_eventually_regular G)^[l] x) / (d : ℝ) ^ l) atTop (𝓝 (norm_kernel_descent G d x)) ∧ |height_1 x - norm_kernel_descent G d x| ≤ c ∧ 0 ≤ norm_kernel_descent G d x ∧ norm_kernel_descent G d (exists_ball_eventually_regular G x) = d * norm_kernel_descent G d x ∧
      ∀ t : base_field, t ≠ 0 → norm_kernel_descent G d (t • x) = norm_kernel_descent G d x
def height_lower_bound_under_transport : Prop := ∀ (L : UltrafilterFieldMaps) (ι κ α : Type) [Fintype ι] [Fintype κ] [Finite α] (q : α → PadicComplexValuation ι) (s : κ → PadicComplexValuation ι) (e : ℕ), (∀ j, (s j).IsHomogeneous e) → ∀ᶠ i in L.U, ∃ c : ℝ,
  ∀ x : ι → base_field, x ≠ 0 → (exists_ball_eventually_regular (L.arithmetic_function_family_of_intertwining i ∘ s) x ≠ 0 → height_1 (exists_ball_eventually_regular (L.arithmetic_function_family_of_intertwining i ∘ s) x) ≤ e * height_1 x + c) ∧ (coefficient_condition_2 q → (∀ y ∈ integral_matrix_candidates q 1, exists_ball_eventually_regular s y = 0 → y = 0) → x ∈ integral_matrix_candidates (L.arithmetic_function_family_of_intertwining i ∘ q) 1 →
    exists_ball_eventually_regular (L.arithmetic_function_family_of_intertwining i ∘ s) x ≠ 0 ∧ e * height_1 x ≤ height_1 (exists_ball_eventually_regular (L.arithmetic_function_family_of_intertwining i ∘ s) x) + c)
def polynomial_measure_bound_1 : Prop := ∀ (L : UltrafilterFieldMaps) (κ α : Type) [Fintype κ] [Finite α] d (q : α → PadicComplexValuation κ) (F : κ → PadicComplexValuation κ), 2 ≤ d → (∀ j, (F j).IsHomogeneous d) → coefficient_condition_2 q →
  (∀ y ∈ integral_matrix_candidates q 1, exists_ball_eventually_regular F y ∈ integral_matrix_candidates q 1 ∧ (exists_ball_eventually_regular F y = 0 → y = 0)) → ∀ᶠ i in L.U, ∃ c : ℝ, let G := L.arithmetic_function_family_of_intertwining i ∘ F; ∀ x ∈ integral_matrix_candidates (L.arithmetic_function_family_of_intertwining i ∘ q) 1, x ≠ 0 → exists_ball_eventually_regular G x ∈ integral_matrix_candidates (L.arithmetic_function_family_of_intertwining i ∘ q) 1 ∧ exists_ball_eventually_regular G x ≠ 0 ∧
    Tendsto (fun l : ℕ => height_1 ((exists_ball_eventually_regular G)^[l] x) / (d : ℝ) ^ l) atTop (𝓝 (norm_kernel_descent G d x)) ∧ |height_1 x - norm_kernel_descent G d x| ≤ c ∧ 0 ≤ norm_kernel_descent G d x ∧ norm_kernel_descent G d (exists_ball_eventually_regular G x) = d * norm_kernel_descent G d x ∧
      ∀ t : base_field, t ≠ 0 → norm_kernel_descent G d (t • x) = norm_kernel_descent G d x
def WeightedIrreducibilityBounds (A : AutomorphismHeightMeasure) {N d : ℕ} (f : ProjectiveEndomorphismData ℂ N d) (Z : Set (Fin (N + 1) → ℂ)) : Prop := ∀ ε > (0 : ℝ), point_set_relation {x | ∀ᶠ l in atTop, A.h (f.cont_diff_at_complex_linear_apply^[l] x) ≤ ε * d ^ l} Z
def special_locus_height_condition : Prop := ∀ (L : UltrafilterFieldMaps) (A : AutomorphismHeightMeasure) N d (f : ProjectiveEndomorphismData ℂ N d) n (q : Fin n → PadicComplexValuation (Fin (N + 1))), 2 ≤ d → coefficient_condition_2 q → ProperIntegralVariety (integral_matrix_candidates q 1 \ {0}) →
  WeightedIrreducibilityBounds A f (integral_matrix_candidates q 1 \ {0}) → ∃ (w : _) (e : ℕ), 0 < e ∧ w.IsHomogeneous e ∧ (integral_matrix_candidates q w).Nonempty ∧ ∀ y ∈ integral_matrix_candidates q w, ∃ C : ℝ,
    ∀ᶠ i in L.U, ∀ δ > 0, integral_matrix_candidates (L.arithmetic_function_family_of_intertwining i ∘ q) (L.arithmetic_function_family_of_intertwining i w) ⊆ IsSymplecticLatticeComparison {z ∈ integral_matrix_candidates (L.arithmetic_function_family_of_intertwining i ∘ q) (L.arithmetic_function_family_of_intertwining i w) | norm_kernel_descent (L.arithmetic_function_family_of_intertwining i ∘ f.F) d z ≤ C * norm_kernel_descent (L.arithmetic_function_family_of_intertwining i ∘ f.F) d (L.r i ∘ y) + δ}
end evaluation_unit_subgroup.PolynomialLocusMeasures
