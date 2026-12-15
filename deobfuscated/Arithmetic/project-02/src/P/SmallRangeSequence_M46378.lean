import P.NumberFieldCoordinateConditions_M81945
import P.TranslatedFrame_M48040
import P.ModelLiftingPrinciples_M72197

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace
open Order FiniteGroupBounds Complex

def kernel_compatibility {P B G : Type} [TopologicalSpace P] [Group G] (K : B → B → G) (x : P → B) (f : P → G) : Prop :=
  ∀ p, ∀ᶠ p' in 𝓝 p, f p' = K (x p) (x p') * f p

def DifferentiablePointGerm {B G : Type} [Group G] (K : B → B → G) (x : ℝ → B) (g : G) : Prop :=
  ∃ f, kernel_compatibility K x f ∧ f 0 = 1 ∧ f (2 * Real.pi) = g

def commute_and_diagonal_germ : Prop := ∀ (B G : Type) [TopologicalSpace B] [Group G] (K : B → B → G), kernel_continuity_condition K →
  (∀ x : ℝ → B, Continuous x → (∃! g, DifferentiablePointGerm K x g) ∧ ∀ g, Function.Periodic x (2 * Real.pi) → DifferentiablePointGerm K x g →
    ∀ n : ℤ, DifferentiablePointGerm K (fun θ => x (n * θ)) (g ^ n)) ∧ ∀ (x : ℝ × ℝ → B) g g', Continuous x →
  Function.Periodic x (2 * Real.pi, 0) → Function.Periodic x (0, 2 * Real.pi) → DifferentiablePointGerm K (fun θ => x (θ, 0)) g →
    DifferentiablePointGerm K (fun θ => x (0, θ)) g' → Commute g g' ∧ DifferentiablePointGerm K (fun θ => x (θ, θ)) (g' * g)

abbrev Isn_100 (d : ℕ) : Type := {b : Fin d → ℂ // (monic_of_monic_specializations b).Separable}

structure OrderedRootData (d : ℕ) where
  y : Isn_100 d → Fin d → ℂ
  π : Isn_100 d → Isn_100 d → Perm (Fin d)
  K : Isn_100 d → Isn_100 d → MulAut (Order.DirectionalValuationData d)
  prod : ∀ b, monic_of_monic_specializations b.1 = ∏ i, (X - C (y b i))
  sorted : ∀ b, StrictMono fun i => toLex ((y b i).re, (y b i).im)
  mab_100 : ∀ b p, Tendsto (fun b' => y b' (π b b' p)) (𝓝 b) (𝓝 (y b p))
  cocycle : kernel_continuity_condition K
  lift : ∀ b b', CompatibleReductionLift (π b b') (K b b')
  low : ∀ b b' (P : Finset (Fin d)), (∀ p ∈ P, ∀ q ∉ P, q < p → π b b' q < π b b' p) →
    K b b' (card_le_of_derivative_lower_bound P) = card_le_of_derivative_lower_bound (P.map (π b b').toEmbedding)

def dedekind_prime_ideal_condition_2 : Prop := ∀ d : ℕ, ∃ lift : Perm (Fin d) → MulAut (Order.DirectionalValuationData d), (∀ π, CompatibleReductionLift π (lift π)) ∧
  (∀ π π', perm_related π π' → lift (π' * π) = lift π' * lift π) ∧ ∀ (π : Perm (Fin d)) (P : Finset (Fin d)),
    (∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p) → lift π (card_le_of_derivative_lower_bound P) = card_le_of_derivative_lower_bound (P.map π.toEmbedding)

def analytic_differentiation_condition : Prop := ∀ (d : ℕ) (b : Fin d → ℂ), (monic_of_monic_specializations b).Monic ∧ (monic_of_monic_specializations b).natDegree = d ∧
  (∃ v : (Fin d → ℂ) → Fin d → ℂ, AnalyticOnNhd ℂ v univ ∧ ∀ y, monic_of_monic_specializations (v y) = ∏ i, (X - C (y i))) ∧
  (∀ b', monic_of_monic_specializations b' = monic_of_monic_specializations b → b' = b) ∧ ∀ y : Fin d → ℂ, monic_of_monic_specializations b = ∏ i, (X - C (y i)) → ∀ δ > (0 : ℝ),
    ∀ᶠ b' in 𝓝 b, ∃ y' : Fin d → ℂ, monic_of_monic_specializations b' = ∏ i, (X - C (y' i)) ∧ ‖y' - y‖ < δ

def analytic_function_condition_3 : Prop := ∀ d : ℕ, Nonempty (OrderedRootData d)

def IndexedCoordinateData : Prop := ∀ (d : ℕ) (R : OrderedRootData d) (x : ℝ → Isn_100 d) (a : ℝ) g, Continuous x →
  (∀ θ i, (R.y (x θ) i).re ≠ a) → DifferentiablePointGerm R.K x g → g (card_le_of_derivative_lower_bound .univ) = card_le_of_derivative_lower_bound .univ ∧
    g (card_le_of_derivative_lower_bound {i | (R.y (x 0) i).re < a}) = card_le_of_derivative_lower_bound {i | (R.y (x 0) i).re < a}

def rotating_roots_preserve_coloring : Prop := ∀ (d : ℕ) (R : OrderedRootData d) (x : ℝ → Isn_100 d) (col : Fin d → ℕ) (c : Fin d → ℂ) (m : ℕ) g,
  Continuous x → Monotone col → (∀ i j, col i = col j → c i = c j) → (∀ i j, col i < col j →
    (c i).re + ‖R.y (x 0) i - c i‖ < (c j).re - ‖R.y (x 0) j - c j‖) →
  (∀ θ : ℝ, monic_of_monic_specializations (x θ).1 = ∏ i, (X - C (c i + exp (m * θ * I) * (R.y (x 0) i - c i)))) → DifferentiablePointGerm R.K x g → preserves_valuation_coloring col m g

def analytic_splitting_after_power_substitution : Prop := ∀ (d : ℕ) (b : ℂ → Fin d → ℂ), AnalyticAt ℂ b 0 → (∀ᶠ s in 𝓝[≠] (0 : ℂ), (monic_of_monic_specializations (b s)).Separable) →
  ∃ (N : ℕ) (y : ℂ → Fin d → ℂ), 0 < N ∧ AnalyticAt ℂ y 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ), monic_of_monic_specializations (b (s ^ N)) = ∏ i, (X - C (y s i))

def differentiability_condition_4 : Prop := ∀ (d : ℕ) (R : OrderedRootData d) (y : ℂ → Fin d → ℂ), AnalyticAt ℂ y 0 →
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), Function.Injective (y s)) → (∀ i j, (y 0 i).re = (y 0 j).re → y 0 i = y 0 j) →
  ∃ ω : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (m : ℕ) (x : ℝ → Isn_100 d) g,
    (∀ θ, monic_of_monic_specializations (x θ).1 = ∏ i, (X - C (y (circleMap 0 r (ω + m * θ)) i))) → DifferentiablePointGerm R.K x g →
      ∃ (col : Fin d → ℕ) (φ : MulAut (Order.DirectionalValuationData d)) (l : List (MulAut (Order.DirectionalValuationData d))), g = l.prod * φ ∧ Monotone col ∧
        preserves_valuation_coloring col m φ ∧ (∀ ψ ∈ l, ∃ col', Monotone col' ∧ preserves_valuation_coloring col' m ψ) ∧ ∀ p q i j,
          R.y (x 0) p = y (circleMap 0 r ω) i → R.y (x 0) q = y (circleMap 0 r ω) j → (col p = col q ↔ y 0 i = y 0 j)

variable {k d : ℕ}

def EquivariantDomainMap (u : GaloisEquivariantPlaneData k d) (a h : ℝ) : Prop := (u.F ⟨a, h⟩).Separable

def SmallRangeSequence (u : GaloisEquivariantPlaneData k d) (a b h : ℝ) : Prop := a ≤ b ∧ (∀ t, EquivariantDomainMap u a t ∧ EquivariantDomainMap u b t) ∧ ∀ x ∈ Icc a b, EquivariantDomainMap u x h

def IndexedResidueComparison : Prop := ∀ k d : ℕ, 0 < k →
  IsCoveringMapOn (fun z : {z : (GaloisEquivariantPlaneData k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} => z.1.1)
    {w | (w.1.F w.2).Separable} ∧ IsOpen {w : GaloisEquivariantPlaneData k d × ℂ | (w.1.F w.2).Separable} ∧ ∀ u : GaloisEquivariantPlaneData k d,
  (∀ T, (u.F T).Monic ∧ (u.F T).natDegree = k) ∧ {T | ¬(u.F T).Separable}.Finite ∧
  (∃ ρ : ℝ, ∀ᶠ u' in 𝓝 u, ∀ T, ρ < ‖T‖ → (u'.F T).Separable) ∧ (∀ β, (u.F β).Separable → u.analytic_order_condition_2 β k) ∧
  ∀ (O : Set ℂ) (Y : ℂ → ℂ), IsOpen O → ContinuousOn Y O → (∀ T ∈ O, (T, Y T) ∈ u.has_100 O) → DifferentiableOn ℂ Y O

def analytic_derivative_condition_9 : Prop := ∀ k d : ℕ, 0 < k → ∃ (ρ : GaloisEquivariantPlaneData k d → ℝ) (W : GaloisEquivariantPlaneData k d × ℂ → ℂ), Continuous ρ ∧
  ContinuousOn W {w | ρ w.1 < ‖w.2‖} ∧ ∀ u t, ρ u < ‖t‖ → t ≠ 0 ∧ (u.F (t ^ k)).Separable ∧
    BijOn (fun t' => W (u, t')) {t' | t' ^ k = t ^ k} ((u.F (t ^ k)).rootSet ℂ)

structure Frame (k d : ℕ) where
  Y : Fin k → GaloisEquivariantPlaneData k d × ℝ × ℝ → ℂ
  M : GaloisEquivariantPlaneData k d → ℝ → ℝ → ℝ → Perm (Fin k)
  line : ∀ u a h, (∀ t, EquivariantDomainMap u a t) → BijOn (fun j => Y j (u, a, h)) univ ((u.F ⟨a, h⟩).rootSet ℂ) ∧
    (∀ j, ContinuousAt (Y j) (u, a, h)) ∧ ∀ᶠ w in 𝓝 (u, a), ∀ t, EquivariantDomainMap w.1 w.2 t
  cross : ∀ u a b h j, SmallRangeSequence u a b h → ∃ η : ℝ → ℂ, ContinuousOn η (Icc a b) ∧
    (∀ x ∈ Icc a b, (u.F ⟨x, h⟩).IsRoot (η x)) ∧ η a = Y j (u, a, h) ∧ η b = Y (M u a b h j) (u, b, h)
  low : ∀ u, ∀ᶠ h in atBot, ∀ a b, SmallRangeSequence u a b h → M u a b h = 1
  top : ∀ u, ∀ᶠ a in atTop, SmallRangeSequence u (-a) a a ∧ ∀ j j', (M u (-a) a a).SameCycle j j'

def frame_nonempty_of_pos : Prop := ∀ k d : ℕ, 0 < k → Nonempty (Frame k d)

def small_range_local_constancy : Prop := ∀ (k d : ℕ) (S : Frame k d) (u : GaloisEquivariantPlaneData k d) (a b h : ℝ), 0 < k → SmallRangeSequence u a b h →
  (∀ c, SmallRangeSequence u b c h → S.M u a c h = S.M u b c h * S.M u a b h) ∧
  (∀ h', h ≤ h' → (∀ x ∈ Icc a b, ∀ t ∈ Icc h h', EquivariantDomainMap u x t) → S.M u a b h' = S.M u a b h) ∧
  ∀ᶠ u' in 𝓝 u, SmallRangeSequence u' a b h ∧ S.M u' a b h = S.M u a b h

def same_cycle_connected_component : Prop := ∀ (k d : ℕ) (S : Frame k d) (u : GaloisEquivariantPlaneData k d) (a b h h' : ℝ) (β : ℂ), 0 < k → β.re ∈ Ioo a b →
  β.im ∈ Ioo h h' → (∀ x ∈ Icc a b, ∀ t, x ≠ β.re ∨ t ∈ Icc h h' \ {β.im} → EquivariantDomainMap u x t) →
  u.analytic_order_condition_2 β (Nat.card (Quot fun v w => (S.M u a b h' * (S.M u a b h)⁻¹) v = w)) ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ),
    ∀ x t j j', (⟨x, t⟩ : ℂ) ∈ ball β r → x ≠ β.re →
      (if x < β.re then (S.M u a b h)⁻¹ * S.M u a b h' else S.M u a b h' * (S.M u a b h)⁻¹).SameCycle j j' →
        (⟨x, t⟩, S.Y j' (u, x, t)) ∈ connectedComponentIn (u.has_100 (ball β r \ {β})) (⟨x, t⟩, S.Y j (u, x, t))

def exists_locally_constant_label_extension : Prop := ∀ (k d : ℕ) (S : Frame k d) (u : GaloisEquivariantPlaneData k d) (a b : ℝ) (l : Fin k → ℂ), 0 < k →
  (∀ a' b' h j, a < a' → b' < b → SmallRangeSequence u a' b' h → l (S.M u a' b' h j) = l j) → ∃ e : ℂ × ℂ → ℂ,
    (∀ z ∈ u.has_100 {T | T.re ∈ Ioo a b}, e z ∈ range l ∧ ∀ᶠ z' in 𝓝[u.has_100 univ] z, e z' = e z) ∧
    ∀ x ∈ Ioo a b, (∀ t, EquivariantDomainMap u x t) → ∀ t j, e (⟨x, t⟩, S.Y j (u, x, t)) = l j

def divisor_space_polynomial_system_condition : Prop := ∀ k d : ℕ, AnalyticOnNhd ℂ (fun w : ℂ × GaloisEquivariantPlaneData k d => GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale w.1 w.2) univ ∧
  ∀ (u : GaloisEquivariantPlaneData k d) (κ : ℂ), GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale 1 u = u ∧ (∀ κ', GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale (κ' * κ) u = GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale κ' (GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale κ u)) ∧
    (∀ y : Fin d → ℂ, monic_of_monic_specializations u.2 = ∏ i, (X - C (y i)) → monic_of_monic_specializations (GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale κ u).2 = ∏ i, (X - C (κ ^ k * y i))) ∧
    (κ ≠ 0 → (∀ T, ((GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale κ u).F (κ ^ k * T)).Separable ↔ (u.F T).Separable) ∧
      ((GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale κ u).RelatedMatrixImages ↔ u.RelatedMatrixImages) ∧ ((GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale κ u).Num_100 ↔ u.Num_100)) ∧
    (‖κ‖ = 1 → ∀ v : ℂ → GaloisEquivariantPlaneData k d, GaloisEquivariantPlaneData.analytic_curve_condition_1 (fun s => GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale κ (v s)) → GaloisEquivariantPlaneData.analytic_curve_condition_1 v)

end w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace
