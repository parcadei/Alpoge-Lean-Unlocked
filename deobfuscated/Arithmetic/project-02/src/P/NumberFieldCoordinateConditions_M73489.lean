import P.SmallRangeSequence_M46378

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace
open Order FiniteGroupBounds Complex

def path_group_condition {B : Type} [TopologicalSpace B] (A : Tow_100 B) (x : ℝ → B) (g : A.G) : Prop :=
  ∃ γ : ℝ → A.Z, Continuous γ ∧ (∀ θ, A.π (γ θ) = x θ) ∧ γ (2 * Real.pi) = g • γ 0

def prime_power_window_differential_condition : Prop := ∀ (B : Type) [TopologicalSpace B] (A : Tow_100 B) (g : A.G),
  (∀ x : ℝ → B, Continuous x → (∀ γ : ℝ → A.Z, ContinuousOn γ (Icc 0 (2 * Real.pi)) →
      (∀ θ ∈ Icc 0 (2 * Real.pi), A.π (γ θ) = x θ) → γ (2 * Real.pi) = g • γ 0 → path_group_condition A x g) ∧
    (Function.Periodic x (2 * Real.pi) → path_group_condition A x g → ∀ (ω : ℝ) (n : ℕ), path_group_condition A (fun θ => x (ω + n * θ)) (g ^ n))) ∧
  ∀ x : ℝ × ℝ → B, Continuous x → (∀ t, x (2 * Real.pi, t) = x (0, t)) → path_group_condition A (fun θ => x (θ, 0)) g →
    path_group_condition A (fun θ => x (θ, 1)) g

def subadditive_functional_transfer : Prop := ∀ (B X : Type) [TopologicalSpace B] [TopologicalSpace X] (A : Tow_100 B) (y : X → B),
  Continuous y → ∃ A' : Tow_100 X, ∀ σ, (∀ m, A.MonotoneSubadditiveFunctional (y ∘ σ) (A.meromorphic_growth_condition_2 m) → A'.MonotoneSubadditiveFunctional σ (A'.meromorphic_growth_condition_2 m)) ∧
    ∀ p : Prop, (A.MonotoneSubadditiveFunctional (y ∘ σ) fun g => g = 1 ↔ p) → A'.MonotoneSubadditiveFunctional σ fun g => g = 1 ↔ p

abbrev Num_100 (k d : ℕ) : Type := {u : GaloisEquivariantPlaneData k d // u.Num_100}

variable {k d : ℕ}

def Num_100.exists_integral_polynomial_simple_root (u : Num_100 k d) : Isn_100 d := ⟨u.1.2, u.2.2⟩

open Classical in
def OrderedRootData.at (R : OrderedRootData d) (u : Num_100 k d) (O : Set ℂ) : Finset (Fin d) := {i | R.y u.exists_integral_polynomial_simple_root i ∈ O}

def prime_power_frame_condition (R : OrderedRootData d) (S : Frame k d) (u : Num_100 k d) (ε : Fin d → Sym2 (Fin k)) : Prop := edge_family_condition ε ∧
  (∀ i, ¬(u.1.F (R.y u.exists_integral_polynomial_simple_root i)).Separable) ∧ ∀ a b h v, SmallRangeSequence u.1 a b h →
    S.M u.1 a b h v = paired_branch_step ε v (card_le_of_derivative_lower_bound (R.at u {T | T.re ∈ Ioo a b ∧ T.im < h}))

def analytic_extension_condition_5 : Prop := ∀ (k d : ℕ) (R : OrderedRootData (d + 2)) (S : Frame k (d + 2)) (u : Num_100 k (d + 2)), 0 < k →
  ∃ ε, prime_power_frame_condition R S u ε

structure NormalLevelSubgroup (k d : ℕ) where
  R : OrderedRootData d
  S : Frame k d
  ε : Num_100 k d → Fin d → Sym2 (Fin k)
  edges : ∀ u, prime_power_frame_condition R S u (ε u)
  pos : 0 < k
  prime_matrix_condition_of_siegel_geometry : k ≤ d

def analytic_differential_condition_1 : Prop := ∀ (k d : ℕ) (Q : NormalLevelSubgroup k (d + 2)),
  (∀ u, ∀ᶠ u' in 𝓝 u, PrescribedLocalFactors (Q.R.K u.exists_integral_polynomial_simple_root u'.exists_integral_polynomial_simple_root) (Q.ε u) (Q.ε u')) ∧ ∀ (x : ℝ → Num_100 k (d + 2)) φ,
    Continuous x → DifferentiablePointGerm Q.R.K (fun θ => (x θ).exists_integral_polynomial_simple_root) φ → PrescribedLocalFactors φ (Q.ε (x 0)) (Q.ε (x (2 * Real.pi)))

def NormalLevelSubgroup.SignExponentEncoding (Q : NormalLevelSubgroup k d) (A : Tow_100 (Num_100 k d)) (Ω : Set (Num_100 k d)) (v : Fin k) : Prop := IsClopen Ω ∧
  ∀ (x : ℝ → Num_100 k d) φ g, Continuous x → x 0 ∈ Ω → DifferentiablePointGerm Q.R.K (fun θ => (x θ).exists_integral_polynomial_simple_root) φ → path_group_condition A x g →
    (g = 1 ↔ preserves_edge_data φ (Q.ε (x 0))) ∧ ∀ w (n : ℤ), uniform_polynomial_criterion (Q.ε (x 0)) .univ v w →
      φ w = (card_le_of_derivative_lower_bound .univ ^ (k * n))⁻¹ * w * card_le_of_derivative_lower_bound .univ ^ (k * n) → ∃ b, ∀ t, A.c t (g • b) = A.c t b - n

def analytic_differentiability_condition_7 : Prop := ∀ (k d : ℕ) (Q : NormalLevelSubgroup k (d + 2)) (u : Num_100 k (d + 2)) (v : Fin k),
  ∃ A Ω, u ∈ Ω ∧ Q.SignExponentEncoding A Ω v

def ValuedChartConditions (u : GaloisEquivariantPlaneData k d) (L : ℕ) (a : ℕ → ℝ) (β : ℕ → ℂ) : Prop := StrictMono a ∧
  (∀ t < L, (β t).re ∈ Ioo (a t) (a (t + 1))) ∧ ∀ T, ¬(u.F T).Separable ∨ (monic_of_monic_specializations u.2).IsRoot T → ∃ t < L, T = β t

def differential_extension_condition : Prop := ∀ (k d : ℕ) (u : GaloisEquivariantPlaneData k d), 0 < k → ∃ (η : ℝ) (L : ℕ) (a : ℕ → ℝ) (β : ℕ → ℂ),
  ValuedChartConditions (GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale (exp (η * I)) u) L a β

def prime_window_condition_2 (R : OrderedRootData d) (u : Num_100 k d) (L : ℕ) (a : ℕ → ℝ) (col : Fin d → ℕ) : Prop :=
  Monotone col ∧ ∀ i, col i < L ∧ (R.y u.exists_integral_polynomial_simple_root i).re ∈ Ioo (a (col i)) (a (col i + 1))

def analytic_growth_estimate_2 : Prop := ∀ (k d : ℕ) (Q : NormalLevelSubgroup k (d + 2)) (u₀ : GaloisEquivariantPlaneData k (d + 2)) L a β, ValuedChartConditions u₀ L a β →
  (∀ T, (∀ t < L, T ≠ β t) → u₀.leading_coordinate_condition_1 T) ∧ ∃ O ∈ 𝓝 u₀, ∀ u : Num_100 k (d + 2), u.1 ∈ O → ∃ col, prime_window_condition_2 Q.R u L a col ∧
    ∀ t < L, Finset.card {i | col i = t} = (monic_of_monic_specializations u₀.2).rootMultiplicity (β t) ∧
      u₀.analytic_order_condition_2 (β t) (selected_edge_count (Q.ε u) {i | col i = t}) ∧ (u₀.leading_coordinate_condition_1 (β t) ↔ ∀ v, Closed_1 (Q.ε u) {i | col i = t} v)

def analytic_derivative_bound_1 : Prop := ∀ (k d : ℕ) (R : OrderedRootData d) (x : ℝ → Num_100 k d) L (a : ℕ → ℝ) col φ, StrictMono a →
  Continuous x → (∀ θ, ∃ col', prime_window_condition_2 R (x θ) L a col') → prime_window_condition_2 R (x 0) L a col →
  DifferentiablePointGerm R.K (fun θ => (x θ).exists_integral_polynomial_simple_root) φ → ∀ t,
    φ (card_le_of_derivative_lower_bound {i | col i ≤ t}) = card_le_of_derivative_lower_bound {i | col i ≤ t} ∧ φ (card_le_of_derivative_lower_bound {i | col i = t}) = card_le_of_derivative_lower_bound {i | col i = t}

def analytic_regularity_hypothesis_2 : Prop := ∀ (k d : ℕ) (u : GaloisEquivariantPlaneData k d) (O : Set ℂ) (b : ℂ × ℂ → Fin k → ℂ) (e : ℂ × ℂ → ℂ) (c M : ℝ),
  0 < k → IsOpen O → 0 < c → u.Num_100 →
  (∀ z ∈ u.has_100 O, AnalyticAt ℂ b z ∧ ‖b z‖ ≤ M ∧ ‖e z‖ ≤ M ∧ ∀ᶠ z' in 𝓝[u.has_100 univ] z, e z' = e z) →
  (∀ T ∈ O, (u.F T).Separable → c * ‖(monic_of_monic_specializations u.2).eval T‖ ≤
    ‖(Matrix.of fun a a' => ((u.F T).roots.map fun Y => b (T, Y) a * b (T, Y) a').sum).det‖) →
    ∃ f : ℂ → Fin k → ℂ, DifferentiableOn ℂ f O ∧ ∀ z ∈ u.has_100 O, e z = ∑ a, f z.1 a * b z a

def dis_100 : Prop := ∀ (k d : ℕ) (Q : NormalLevelSubgroup k (d + 2)) (u : ℂ → GaloisEquivariantPlaneData k (d + 2)) L a β t b, ContinuousAt u 0 →
  ValuedChartConditions (u 0) L a β → t < L → GaloisEquivariantPlaneData.IntegralDifferentialBasis u (β t) b → (∃ᶠ s in 𝓝 (0 : ℂ), ∃ (w : Num_100 k (d + 2)) (col : _), w.1 = u s ∧
    prime_window_condition_2 Q.R w L a col ∧ ∀ v, ∀ g ∈ fg_adjoin_and_is_transcendence_basis {i | col i = t}, ∃ n : ℕ,
      paired_branch_step (Q.ε w) v g = paired_branch_step (Q.ε w) v (card_le_of_derivative_lower_bound {i | col i = t} ^ n)) →
  ∃ c > (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z ∈ (u 0).has_100 (ball (β t) r \ {β t}),
    ∀ z' ∈ (u 0).has_100 (ball (β t) r \ {β t}), z'.1 = z.1 →
      z' ∉ connectedComponentIn ((u 0).has_100 (ball (β t) r \ {β t})) z → c ≤ ‖b (0, z') - b (0, z)‖

def analytic_derivative_comparison : Prop := ∀ (k d : ℕ) (Q : NormalLevelSubgroup k (d + 2)) (u : ℂ → GaloisEquivariantPlaneData k (d + 2)) L a β v, ContinuousAt u 0 →
  ValuedChartConditions (u 0) L a β → ¬GaloisEquivariantPlaneData.analytic_curve_condition_1 u → ∀ᶠ s in 𝓝 (0 : ℂ), ∀ (w : Num_100 k (d + 2)) col, w.1 = u s →
    prime_window_condition_2 Q.R w L a col → ∃ n t : ℕ, uniform_polynomial_criterion (Q.ε w) .univ v (card_le_of_derivative_lower_bound .univ ^ n * card_le_of_derivative_lower_bound {j | col j ≤ t})

def uniform_tower_condition (P : ∀ {k d : ℕ}, Tow_100 (Num_100 k d) → Set (Num_100 k d) → Prop) : Prop :=
  ∀ (k d : ℕ) (Q : NormalLevelSubgroup k (d + 2)) A Ω v, Q.SignExponentEncoding A Ω v → P A Ω

def analytic_derivative_extension : Prop := uniform_tower_condition fun {k d} A Ω => ∀ u₀ : GaloisEquivariantPlaneData k d, u₀.RelatedMatrixImages → ∃ O ∈ 𝓝 u₀,
  ∀ x g, x 0 ∈ Ω → (∀ θ, (x θ).1 ∈ O) → path_group_condition A x g → g = 1

def analytic_derivative_identity_1 : Prop := uniform_tower_condition fun {k d} A Ω => ∀ (H : ℝ × ℂ → GaloisEquivariantPlaneData k d) x x' g, Continuous H → (∀ w, (H w).RelatedMatrixImages) →
  (∀ l, H (2 * Real.pi, l) = H (0, l)) → (∀ θ, {l | ¬(H (θ, l)).Num_100}.Finite ∧ (x θ).1 = H (θ, 0) ∧ (x' θ).1 = H (θ, 1)) →
    x 0 ∈ Ω → path_group_condition A x g → x' 0 ∈ Ω ∧ path_group_condition A x' g

def analytic_regularity_5 : Prop := uniform_tower_condition fun {k d} A Ω => ∀ (u : ℂ → GaloisEquivariantPlaneData k d) (e : ℤ), AnalyticAt ℂ u 0 → ¬GaloisEquivariantPlaneData.analytic_curve_condition_1 u →
  ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x g, x 0 ∈ Ω → (∀ θ, (x θ).1 = GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale (circleMap 0 r θ ^ e) (u (circleMap 0 r θ))) →
    path_group_condition A x g → ∃ b, ∀ t, A.c t (g • b) = A.c t b - e

def differentiability_condition_3 : Prop := uniform_tower_condition fun {k d} A Ω => ∀ u : ℂ → GaloisEquivariantPlaneData k d, AnalyticAt ℂ u 0 → ¬(u 0).RelatedMatrixImages →
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), (u s).Num_100) → ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x g, x 0 ∈ Ω → (∀ θ, (x θ).1 = u (circleMap 0 r θ)) →
    path_group_condition A x g → g ≠ 1

def analytic_derivative_regular : Prop := uniform_tower_condition fun {k d} A Ω => ∀ (y : ℂ → Num_100 k d) N e u,
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt y s ∧ y s ∈ Ω) → GaloisEquivariantPlaneData.IntegralProjectiveFamily (fun s => (y s).1) N e u → ¬GaloisEquivariantPlaneData.analytic_curve_condition_1 u →
    A.MonotoneSubadditiveFunctional y (A.meromorphic_growth_condition_2 (-(e / N))) ∧ A.MonotoneSubadditiveFunctional y fun g => g = 1 ↔ e = 0 ∧ (u 0).RelatedMatrixImages

end w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace
