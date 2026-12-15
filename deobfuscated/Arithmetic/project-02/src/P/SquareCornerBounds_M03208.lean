import P.EdgeEmbeddingCompatible_M87657
import P.NumberFieldCoordinateConditions_M16871
import P.ModelLiftingPrinciples_M96740

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility
open Order FiniteGroupBounds BoxMeasureSpace Complex

variable {k d n : ℕ}

def mem_and_valuation_lt_one_of_specialization (D : ℕ) (u : analytic_family_type k d n) (i : Fin D) : ℂ := (monic_of_monic_specializations u.1.2 * ∏ i, (X - C (u.2 i).1)).coeff i

abbrev InvariantPairApproximation (k d n : ℕ) : Type := {u : analytic_family_type k d n // u.Num_100}

def InvariantPairApproximation.has_100 (u : InvariantPairApproximation k d n) : BoxMeasureSpace.Num_100 k d := ⟨u.1.1, u.2.1⟩

def plane_branch_condition (S : Frame k d) (u : GaloisEquivariantPlaneData k d) (z : ℂ × ℂ) (v : Fin k) : Prop :=
  Tendsto (fun b => S.Y v (u, b, z.1.im)) (𝓝[>] z.1.re) (𝓝 z.2)

def weighted_scale_root_factorization : Prop := ∀ k d n D : ℕ, 0 < k → D = d + n → AnalyticOnNhd ℂ (mem_and_valuation_lt_one_of_specialization D : analytic_family_type k d n → _) univ ∧
  ∀ u : analytic_family_type k d n, monic_of_monic_specializations (mem_and_valuation_lt_one_of_specialization D u) = monic_of_monic_specializations u.1.2 * ∏ i, (X - C (u.2 i).1) ∧ (u.Num_100 → (monic_of_monic_specializations (mem_and_valuation_lt_one_of_specialization D u)).Separable) ∧
    ∀ (κ : ℂ) (y : Fin D → ℂ), monic_of_monic_specializations (mem_and_valuation_lt_one_of_specialization D u) = ∏ i, (X - C (y i)) →
      monic_of_monic_specializations (mem_and_valuation_lt_one_of_specialization D (u.eval_weighted_homogeneous_scale κ)) = ∏ i, (X - C (κ ^ k * y i))

def analytic_weighted_scaling_laws : Prop := ∀ k d n : ℕ, AnalyticOnNhd ℂ (fun w : ℂ × analytic_family_type k d n => w.2.eval_weighted_homogeneous_scale w.1) univ ∧
  ∀ (u : analytic_family_type k d n) (κ : ℂ), u.eval_weighted_homogeneous_scale 1 = u ∧ (∀ κ', u.eval_weighted_homogeneous_scale (κ' * κ) = (u.eval_weighted_homogeneous_scale κ).eval_weighted_homogeneous_scale κ') ∧
    (κ ≠ 0 → ((u.eval_weighted_homogeneous_scale κ).RelatedMatrixImages ↔ u.RelatedMatrixImages) ∧ ((u.eval_weighted_homogeneous_scale κ).Num_100 ↔ u.Num_100) ∧ ((u.eval_weighted_homogeneous_scale κ).projective_valuation_matrix_condition ↔ u.projective_valuation_matrix_condition)) ∧
    (‖κ‖ = 1 → ∀ v : ℂ → analytic_family_type k d n, analytic_family_type.analytic_curve_condition_1 (fun s => (v s).eval_weighted_homogeneous_scale κ) → analytic_family_type.analytic_curve_condition_1 v)

def unique_plane_branch_and_eventual_transport : Prop := ∀ (k d : ℕ) (S : Frame k d) (u : GaloisEquivariantPlaneData k d), 0 < k → ∀ z ∈ u.has_100 univ,
  (∃! v, plane_branch_condition S u z v) ∧ ∀ v, plane_branch_condition S u z v → ∀ᶠ b in 𝓝[>] z.1.re, ∀ᶠ w in 𝓝 (u, z), w.2 ∈ w.1.has_100 univ →
    ∀ v', plane_branch_condition S w.1 w.2 v' → ∀ᶠ b' in 𝓝[>] w.2.1.re, SmallRangeSequence w.1 b' b w.2.1.im ∧ S.M w.1 b' b w.2.1.im v' = v

structure ExtendedRootCoordinates (k d n : ℕ) extends NormalLevelSubgroup k (d + 2) where
  R' : OrderedRootData (d + n + 2)
  all : InvariantPairApproximation k (d + 2) n → Isn_100 (d + n + 2)
  all_eq : ∀ u, (all u).1 = mem_and_valuation_lt_one_of_specialization _ u.1
  j : InvariantPairApproximation k (d + 2) n → Fin (d + 2) ↪o Fin (d + n + 2)
  m : InvariantPairApproximation k (d + 2) n → Fin n → Fin (d + n + 2)
  ε' : InvariantPairApproximation k (d + 2) n → Fin (d + n + 2) → Sym2 (Fin k)
  branch : ∀ u i, R'.y (all u) (j u i) = R.y u.has_100.exists_integral_polynomial_simple_root i
  point : ∀ u i, R'.y (all u) (m u i) = (u.1.2 i).1 ∧ ∃ v, plane_branch_condition S u.1.1 (u.1.2 i) v ∧ ε' u (m u i) = s(v, v)
  cover : ∀ u p, p ∉ range (j u) ↔ p ∈ range (m u)
  extend : ∀ u, edge_embedding_compatible (j u) (ε u.has_100) (ε' u)

def nonempty_extended_root_coordinates : Prop := ∀ k d n : ℕ, 0 < k → k ≤ d + 2 → Nonempty (ExtendedRootCoordinates k d n)

open Classical in
def square_corner_extension_condition : Prop := ∀ (k d n : ℕ) (Q : ExtendedRootCoordinates k d n), Continuous Q.all ∧ ∀ u, edge_family_condition_1 (Q.ε' u) ∧
  (∀ v, ¬Closed_1 (Q.ε u.has_100) .univ v ∧ ¬Closed_1 (Q.ε' u) .univ v) ∧ ∀ a b h v, SmallRangeSequence u.1.1 a b h → Q.S.M u.1.1 a b h v =
    paired_branch_step (Q.ε' u) v (card_le_of_derivative_lower_bound {p | (Q.R'.y (Q.all u) p).re ∈ Ioo a b ∧ (Q.R'.y (Q.all u) p).im < h})

def endpoint_local_factors_of_germ : Prop := ∀ (k d n : ℕ) (Q : ExtendedRootCoordinates k d n),
  (∀ u, ∀ᶠ u' in 𝓝 u, PrescribedLocalFactors (Q.R'.K (Q.all u) (Q.all u')) (Q.ε' u) (Q.ε' u')) ∧ ∀ (x : ℝ → InvariantPairApproximation k (d + 2) n) φ,
    Continuous x → DifferentiablePointGerm Q.R'.K (Q.all ∘ x) φ → PrescribedLocalFactors φ (Q.ε' (x 0)) (Q.ε' (x (2 * Real.pi)))

def ExtendedRootCoordinates.SignExponentEncoding (Q : ExtendedRootCoordinates k d n) (A : Tow_100 (InvariantPairApproximation k (d + 2) n)) (Ω : Set (InvariantPairApproximation k (d + 2) n)) (v : Fin k) : Prop :=
  IsClopen Ω ∧ ∀ (x : ℝ → InvariantPairApproximation k (d + 2) n) φ g, Continuous x → x 0 ∈ Ω → DifferentiablePointGerm Q.R'.K (Q.all ∘ x) φ → path_group_condition A x g →
    (g = 1 ↔ preserves_edge_data φ (Q.ε' (x 0))) ∧ ∀ w (l : ℤ), uniform_polynomial_criterion (Q.ε' (x 0)) .univ v w →
      φ w = (card_le_of_derivative_lower_bound .univ ^ (k * l))⁻¹ * w * card_le_of_derivative_lower_bound .univ ^ (k * l) → ∃ b, ∀ t, A.c t (g • b) = A.c t b - l

def exists_sign_exponent_encoding : Prop := ∀ (k d n : ℕ) (Q : ExtendedRootCoordinates k d n) u v, ∃ A Ω, u ∈ Ω ∧ Q.SignExponentEncoding A Ω v

def analytic_sequence_condition (u : analytic_family_type k d n) (L : ℕ) (a : ℕ → ℝ) (β : ℕ → ℂ) : Prop := ValuedChartConditions u.1 L a β ∧ ∀ i, ∃ t < L, (u.2 i).1 = β t

def exists_rotation_satisfying_sequence_condition : Prop := ∀ (k d n : ℕ) (u : analytic_family_type k d n), 0 < k → ∃ (η : ℝ) (L : ℕ) (a : ℕ → ℝ) (β : ℕ → ℂ),
  analytic_sequence_condition (u.eval_weighted_homogeneous_scale (exp (η * I))) L a β

def colored_interpolation_condition (y : Fin d → ℂ) (L : ℕ) (a : ℕ → ℝ) (col : Fin d → ℕ) : Prop :=
  Monotone col ∧ ∀ i, col i < L ∧ (y i).re ∈ Ioo (a (col i)) (a (col i + 1))

def analytic_chart_condition_1 : Prop := ∀ (d : ℕ) (R : OrderedRootData d) (x : ℝ → Isn_100 d) L (a : ℕ → ℝ) col φ, StrictMono a → Continuous x →
  (∀ θ, ∃ col', colored_interpolation_condition (R.y (x θ)) L a col') → colored_interpolation_condition (R.y (x 0)) L a col → DifferentiablePointGerm R.K x φ → ∀ t,
    φ (card_le_of_derivative_lower_bound {i | col i ≤ t}) = card_le_of_derivative_lower_bound {i | col i ≤ t} ∧ φ (card_le_of_derivative_lower_bound {i | col i = t}) = card_le_of_derivative_lower_bound {i | col i = t}

def SquareCornerBounds (P : ∀ {k d n : ℕ}, ExtendedRootCoordinates k d n → analytic_family_type k (d + 2) n → ℕ → (ℕ → ℝ) → (ℕ → ℂ) → InvariantPairApproximation k (d + 2) n → Prop) :
    Prop := ∀ (k d n : ℕ) (Q : ExtendedRootCoordinates k d n) u₀ L a β, analytic_sequence_condition u₀ L a β → ∃ O ∈ 𝓝 u₀, ∀ u, u.1 ∈ O → P Q u₀ L a β u

def analytic_continuity_condition_2 : Prop := SquareCornerBounds fun Q u₀ L a β u => (∃ col, colored_interpolation_condition (Q.R'.y (Q.all u)) L a col) ∧
  ∀ col, colored_interpolation_condition (Q.R'.y (Q.all u)) L a col → prime_window_condition_2 Q.R u.has_100 L a (col ∘ Q.j u) ∧
    (∀ i, β (col (Q.m u i)) = (u₀.2 i).1) ∧
    ∀ t < L, (u₀.1.leading_coordinate_condition_1 (β t) ↔ ∀ v, Closed_1 (Q.ε u.has_100) {i | col (Q.j u i) = t} v)

def paired_branch_index_eq_condition : Prop := SquareCornerBounds fun Q u₀ L a _ u => ∀ col t i i', colored_interpolation_condition (Q.R'.y (Q.all u)) L a col → col (Q.m u i) = t →
  col (Q.m u i') = t → ∀ v ∈ Q.ε' u (Q.m u i), ∀ g ∈ fg_adjoin_and_is_transcendence_basis {p | col p = t}, paired_branch_step (Q.ε' u) v g ∈ Q.ε' u (Q.m u i') →
    u₀.2 i = u₀.2 i'

def analytic_local_bound_1 : Prop := SquareCornerBounds fun Q u₀ _ _ _ u => ∀ i i', (u₀.1.F (u₀.2 i).1).Separable → u₀.2 i = u₀.2 i' →
  Q.ε' u (Q.m u i) = Q.ε' u (Q.m u i')

def related_matrix_images_and_balanced_closedness : Prop := SquareCornerBounds fun Q u₀ L a _ u => ∀ col, colored_interpolation_condition (Q.R'.y (Q.all u)) L a col →
  (u₀.RelatedMatrixImages → ∀ p v, Closed_1 (Q.ε' u) (bal_100 col p) v) ∧ (u₀.projective_valuation_matrix_condition → (∀ p v, Closed_1 (Q.ε' u) (bal_100 col p) v) → u₀.RelatedMatrixImages)

def analytic_global_bound : Prop := ∀ (k d n : ℕ) (Q : ExtendedRootCoordinates k d n) (u : ℂ → analytic_family_type k (d + 2) n) L a β v, ContinuousAt u 0 →
  analytic_sequence_condition (u 0) L a β → ¬analytic_family_type.analytic_curve_condition_1 u → ∀ᶠ s in 𝓝 (0 : ℂ), ∀ w col, w.1 = u s → colored_interpolation_condition (Q.R'.y (Q.all w)) L a col →
    ∃ l t : ℕ, uniform_polynomial_criterion (Q.ε' w) .univ v (card_le_of_derivative_lower_bound .univ ^ l * card_le_of_derivative_lower_bound {p | col p ≤ t})

def pair_approximation_relation (P : ∀ {k d n : ℕ}, Tow_100 (InvariantPairApproximation k d n) → Set (InvariantPairApproximation k d n) → Prop) : Prop :=
  ∀ (k d n : ℕ) (Q : ExtendedRootCoordinates k d n) A Ω v, Q.SignExponentEncoding A Ω v → P A Ω

def analytic_continuation_property_2 : Prop := pair_approximation_relation fun {k d n} A Ω => ∀ u₀ : analytic_family_type k d n, u₀.RelatedMatrixImages → ∃ O ∈ 𝓝 u₀,
  ∀ x g, x 0 ∈ Ω → (∀ θ, (x θ).1 ∈ O) → path_group_condition A x g → g = 1

def analytic_extension_property_1 : Prop := pair_approximation_relation fun {k d n} A Ω => ∀ (H : ℝ × ℂ → analytic_family_type k d n) x x' g, Continuous H →
  (∀ w, (H w).RelatedMatrixImages) → (∀ l, H (2 * Real.pi, l) = H (0, l)) →
  (∀ θ, {l | ¬(H (θ, l)).Num_100}.Finite ∧ (x θ).1 = H (θ, 0) ∧ (x' θ).1 = H (θ, 1)) → x 0 ∈ Ω → path_group_condition A x g →
    x' 0 ∈ Ω ∧ path_group_condition A x' g

def path_action_exponent_shift : Prop := pair_approximation_relation fun {k d n} A Ω => ∀ (u : ℂ → analytic_family_type k d n) (e : ℤ), AnalyticAt ℂ u 0 →
  ¬analytic_family_type.analytic_curve_condition_1 u → ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x g, x 0 ∈ Ω →
    (∀ θ, (x θ).1 = (u (circleMap 0 r θ)).eval_weighted_homogeneous_scale (circleMap 0 r θ ^ e)) → path_group_condition A x g → ∃ b, ∀ t, A.c t (g • b) = A.c t b - e

def analytic_restriction_condition_1 : Prop := pair_approximation_relation fun {k d n} A Ω => ∀ u : ℂ → analytic_family_type k d n, AnalyticAt ℂ u 0 → (u 0).projective_valuation_matrix_condition →
  ¬(u 0).RelatedMatrixImages → (∀ᶠ s in 𝓝[≠] (0 : ℂ), (u s).Num_100) → ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x g, x 0 ∈ Ω →
    (∀ θ, (x θ).1 = u (circleMap 0 r θ)) → path_group_condition A x g → g ≠ 1

def analytic_convergence_condition : Prop := pair_approximation_relation fun {k d n} A Ω => ∀ (y : ℂ → InvariantPairApproximation k d n) N e u,
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt y s ∧ y s ∈ Ω) → analytic_family_type.IntegralProjectiveFamily (fun s => (y s).1) N e u →
    A.MonotoneSubadditiveFunctional y (A.meromorphic_growth_condition_2 (-(e / N))) ∧ A.MonotoneSubadditiveFunctional y fun g => g = 1 ↔ e = 0 ∧ (u 0).RelatedMatrixImages

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility
