import P.ValuationNormMeanHypotheses_M70465
import P.BoundedHeightInterpolation_M57357

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2

open IntermediateField Module
open scoped NNReal

def exists_adapted_valued_spanning_family : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0)
  (ν : V → ℝ≥0) (W W' : Submodule Ω V), PeriodPairCorrespondence b ν W → W' ≤ W → ∃ (r s : ℕ) (e : Fin r → V) (e' : Fin s → V),
    Submodule.span Ω (Set.range e) = W' ∧ Submodule.span Ω (Set.range (Fin.append e e')) = W ∧
      valued_family_condition b ν (Fin.append e e')

def valued_family_determinant_formula : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0)
  (ν : V → ℝ≥0) (r : ℕ) (e : Fin r → V) (g : Matrix (Fin r) (Fin r) Ω), valued_family_condition b ν e →
    compact_chart_density_gluing Ω ν (fun i => ∑ j, g i j • e j) = b g.det

def exists_common_scaled_family_with_drop : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0)
  (ν ν' : V → ℝ≥0) (W : Submodule Ω V), PeriodPairCorrespondence b ν W → PeriodPairCorrespondence b ν' W → ∃ (r : ℕ) (e : Fin r → V) (c : Fin r → Ω),
    Submodule.span Ω (Set.range e) = W ∧ valued_family_condition b ν e ∧ valued_family_condition b ν' (fun i => c i • e i) ∧
      drop ν ν' W = ∑ i, eta_100 (b (c i))

def valued_field_extension : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0)
  (ν ν' : V → ℝ≥0) (W : Submodule Ω V), PeriodPairCorrespondence b ν W → PeriodPairCorrespondence b ν' W → PeriodPairCorrespondence b (ν ⊔ ν') W

def valued_field_hypothesis : Prop := ∀ (Ω V V' : Type) [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V']
  [Module Ω V'] (b : Valuation Ω ℝ≥0) (ν : V → ℝ≥0) (f : V →ₗ[Ω] V') (W : Submodule Ω V),
    PeriodPairCorrespondence b ν W → PeriodPairCorrespondence b (exists_factor_cyclic_quotient ν f W) (W.map f) ∧ ∀ y ∈ W.map f, ∃ v ∈ W, f v = y ∧ ν v = exists_factor_cyclic_quotient ν f W y

def valued_field_restriction : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0)
  (ν ν' : V → ℝ≥0) (W W' : Submodule Ω V) (c : ℝ≥0), PeriodPairCorrespondence b ν W → PeriodPairCorrespondence b ν' W → W' ≤ W → 0 < c →
    (∀ v ∈ W, c * ν' v ≤ ν v) → drop ν ν' W - (finrank Ω W - finrank Ω W' : ℝ) * eta_100 c ≤ drop ν ν' W'

def valued_field_embedding : Prop := ∀ (Ω V : Type) [Field Ω] [AddCommGroup V] [Module Ω V] (b : Valuation Ω ℝ≥0)
  (ν ν' : V → ℝ≥0) (W : Submodule Ω V) (s : ℕ) (l : Fin s → V →ₗ[Ω] Ω) (c : Fin s → ℝ≥0) (σ : Fin s → V),
    PeriodPairCorrespondence b ν W → PeriodPairCorrespondence b ν' W → (∀ v ∈ W, ν v ≤ ν' v) → (∀ j, 0 < c j ∧ ∀ v ∈ W, b (l j v) ≤ c j * ν' v) →
    (∀ i, σ i ∈ W ∧ ν (σ i) ≤ 1) → (Matrix.of fun i j => l j (σ i)).det ≠ 0 →
      ∑ j, eta_100 (c j) - eta_100 (b (Matrix.of fun i j => l j (σ i)).det) ≤ drop ν ν' W

def exists_weighted_extension_realizing_place : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t →
  ∀ (N : IterateUpperBound L t) (P : Place_1 L N.1), ∃ b : AbsoluteValueExtensionPoint L t, ∀ a : N.1, b.1 a ≤ 1 ↔ a ∈ P.R

def place_projection_condition {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (N : IterateUpperBound L t)
    (π : AbsoluteValueExtensionPoint L t → Place_1 L N.1) : Prop :=
  Function.Surjective π ∧ (∀ b b', π b = π b' ↔ AbsoluteValueExtensionPoint.SamePowerClasses N b b') ∧
    ∀ b (a : N.1), eta_100 (b.1 a) = (π b).valuation_pow_degree_le_of_total_degree_le a * b.exists_adjoin_coeffs_of_valuation_cover N

def valuation_descent_condition_5 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t →
  ∀ N : IterateUpperBound L t, IsCurveFunctionField L N.1 ∧ ∃ π : AbsoluteValueExtensionPoint L t → Place_1 L N.1, place_projection_condition N π

def intermediate_field_valuation_condition_57 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t →
  ∀ (N : IterateUpperBound L t) (π : AbsoluteValueExtensionPoint L t → Place_1 L N.1), place_projection_condition N π → ∀ ψ : Place_1 L N.1 →₀ ℝ,
    Isn_100 (fun b => ψ (π b) * b.exists_adjoin_coeffs_of_valuation_cover N) ∧
      mul_volume_ball_le_lintegral_of_circle_average (fun b => ψ (π b) * b.exists_adjoin_coeffs_of_valuation_cover N) = ψ.sum (fun _ x => x) / finrank L⟮t⟯ N.1

def valued_field_tower : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t →
  ∀ (N : IterateUpperBound L t) (π : AbsoluteValueExtensionPoint L t → Place_1 L N.1), place_projection_condition N π → ∀ X : Frame L N.1, (X.x : Ω) = t →
    ∀ b, X.K (π b) * b.exists_adjoin_coeffs_of_valuation_cover N = 1 - b.exists_adjoin_coeffs_of_valuation_cover N + 2 * min 0 (eta_100 (b.1 t))

def positive_place_of_trivial_reduction : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t →
  PositivePlaceFunctional (mul_volume_ball_le_lintegral_of_circle_average (L := L) (t := t))

def compatible_valuations : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t →
  ∀ (f : ℝ → ℝ → ℝ) (φ ψ : AbsoluteValueExtensionPoint L t → ℝ), f 0 0 = 0 → Isn_100 φ → Isn_100 ψ → Isn_100 fun b => f (φ b) (ψ b)

def uniform_extension_property_and : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t →
  ∀ p q : AbsoluteValueExtensionPoint L t → Prop, uniform_extension_property p → uniform_extension_property q → uniform_extension_property fun b => p b ∧ q b

def valuation_restriction_condition_4 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t →
  ∀ (N : IterateUpperBound L t) (b : AbsoluteValueExtensionPoint L t), uniform_extension_property fun b' => ¬AbsoluteValueExtensionPoint.SamePowerClasses N b b'

def valuation_extension_condition_224 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t →
  ∀ (N : IterateUpperBound L t) (p : AbsoluteValueExtensionPoint L t → Prop), uniform_extension_property p →
    ∃ s : Finset (AbsoluteValueExtensionPoint L t), ∀ b, p b ∨ ∃ b' ∈ s, AbsoluteValueExtensionPoint.SamePowerClasses N b b'

def bounded_valuations : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t →
  ∀ a : Ω, a ≠ 0 → Isn_100 (fun b : AbsoluteValueExtensionPoint L t => eta_100 (b.1 a)) ∧ mul_volume_ball_le_lintegral_of_circle_average (fun b : AbsoluteValueExtensionPoint L t => eta_100 (b.1 a)) = 0

def exists_translated_weighted_extension : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t →
  ∀ (γ : Ω ≃ₐ[L⟮t⟯] Ω) (b : AbsoluteValueExtensionPoint L t), ∃ b', b.TranslatedFrame γ b'

def translated_frame_of_same_power_classes : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t →
  ∀ (N : IterateUpperBound L t) (b b' : AbsoluteValueExtensionPoint L t), AbsoluteValueExtensionPoint.SamePowerClasses N b b' → ∃ γ : Ω ≃ₐ[N.1] Ω, b.TranslatedFrame γ b'

def discrete_valuation_condition : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t →
  ∀ (γ : Ω ≃ₐ[L⟮t⟯] Ω) (φ ψ : AbsoluteValueExtensionPoint L t → ℝ), Isn_100 φ → (∀ b b', b.TranslatedFrame γ b' → ψ b = φ b') →
    Isn_100 ψ ∧ mul_volume_ball_le_lintegral_of_circle_average ψ = mul_volume_ball_le_lintegral_of_circle_average φ

def common_valuation_ring_condition : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t →
  ∀ (b : AbsoluteValueExtensionPoint L t) (a : Ω), b.1 a ≤ 1 → ∃ c : L, b.1 (a - algebraMap L Ω c) < 1

def positive_generator_of_restricted_values : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t →
  ∀ (N : IterateUpperBound L t) (b : AbsoluteValueExtensionPoint L t), 0 < b.exists_adjoin_coeffs_of_valuation_cover N ∧ (∃ w ∈ N.1, eta_100 (b.1 w) = b.exists_adjoin_coeffs_of_valuation_cover N) ∧
    ∀ a ∈ N.1, ∃ n : ℤ, eta_100 (b.1 a) = n * b.exists_adjoin_coeffs_of_valuation_cover N

def valuation_tower_compatibility_5 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t →
  ∀ (N : IterateUpperBound L t) (s : Finset Ω), ∃ N' : IterateUpperBound L t, N.1 ≤ N'.1 ∧ (∀ a ∈ s, a ∈ N'.1) ∧
    IsGalois L⟮t⟯ N'.1

def common_residue_field_condition : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t →
  ∀ (N N' : IterateUpperBound L t) (b : AbsoluteValueExtensionPoint L t) (w : Ω), w ∈ N.1 → eta_100 (b.1 w) = b.exists_adjoin_coeffs_of_valuation_cover N →
    ∃ (e : ℕ) (u : Ω) (ζ : L) (γ : Ω ≃ₐ[N.1] Ω), 0 < e ∧ u ^ e = w ∧ IsPrimitiveRoot ζ e ∧ b.TranslatedFrame γ b ∧
      γ u = algebraMap L Ω ζ * u ∧ (∀ a ∈ N'.1, (γ ^ e) a = a) ∧
      (∀ a ∈ N'.1, ∃ n : ℤ, eta_100 (b.1 a) = n * eta_100 (b.1 u)) ∧
      (∀ γ' : Ω ≃ₐ[N.1] Ω, b.TranslatedFrame γ' b → ∃ j : ℕ, ∀ a ∈ N'.1, γ' a = (γ ^ j) a) ∧
      ∀ a ∈ N'.1, γ a = a → ∀ s : ℝ≥0, 0 < s → ∃ a' ∈ N.1, b.1 (a - a') < s

def bounded_subspace_of_le : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) (W W' : Submodule Ω V), is_bounded_subspace ν W → W' ≤ W → is_bounded_subspace ν W'

def valuation_field_condition : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) (r : ℕ) (e : Fin r → V), is_bounded_subspace ν (.span Ω (Set.range e)) →
    LinearIndependent Ω e → Isn_100 (fun b => eta_100 (compact_chart_density_gluing Ω (ν b) e)) ∧
      weighted_subspace_height ν (.span Ω (Set.range e)) = mul_volume_ball_le_lintegral_of_circle_average (fun b => eta_100 (compact_chart_density_gluing Ω (ν b) e)) ∧ (∃ N, is_adapted_family N ν e) ∧
        uniform_extension_property fun b => valued_family_condition b.1 (ν b) e

def line_height_eq_size_of_mem_bounded_subspace : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) (W : Submodule Ω V) (v : V), is_bounded_subspace ν W → v ∈ W → v ≠ 0 →
    Isn_100 (fun b => eta_100 (ν b v)) ∧ weighted_subspace_height ν (Ω ∙ v) = bivariate_polynomial_size ν v

def weighted_subspace_height_sub_formula : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν ν' : AbsoluteValueExtensionPoint L t → V → ℝ≥0) (W : Submodule Ω V), is_bounded_subspace ν W → is_bounded_subspace ν' W →
    Isn_100 (fun b => drop (ν b) (ν' b) W) ∧ weighted_subspace_height ν W - weighted_subspace_height ν' W = mul_volume_ball_le_lintegral_of_circle_average fun b => drop (ν b) (ν' b) W

def frame_valuation_condition : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) (f : V →ₗ[Ω] V') (W : Submodule Ω V), is_bounded_subspace ν W →
    is_bounded_subspace (fun b => exists_factor_cyclic_quotient (ν b) f W) (W.map f) ∧
      weighted_subspace_height (fun b => exists_factor_cyclic_quotient (ν b) f W) (W.map f) = weighted_subspace_height ν W - weighted_subspace_height ν (W ⊓ LinearMap.ker f)

def valued_extension_law : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) (ν' : AbsoluteValueExtensionPoint L t → V' → ℝ≥0) (f : V →ₗ[Ω] V') (W : Submodule Ω V)
    (φ : AbsoluteValueExtensionPoint L t → ℝ≥0), is_bounded_subspace ν W → is_bounded_subspace ν' (W.map f) → (∀ b, 0 < φ b) → Isn_100 (fun b => eta_100 (φ b)) →
    (∀ b, ∀ v ∈ W, ν' b (f v) ≤ φ b * ν b v) →
      weighted_subspace_height ν W - weighted_subspace_height ν (W ⊓ LinearMap.ker f) + finrank Ω (W.map f) * mul_volume_ball_le_lintegral_of_circle_average (fun b => eta_100 (φ b)) ≤
        weighted_subspace_height ν' (W.map f)

def weighted_subspace_height_supermodular : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) (A B : Submodule Ω V), is_bounded_subspace ν (A ⊔ B) →
    weighted_subspace_height ν A + weighted_subspace_height ν B ≤ weighted_subspace_height ν (A ⊔ B) + weighted_subspace_height ν (A ⊓ B)

def intermediate_place_condition_2 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) (ν' : AbsoluteValueExtensionPoint L t → V' → ℝ≥0) (W : Submodule Ω V) (W' : Submodule Ω V'),
    is_bounded_subspace ν W → is_bounded_subspace ν' W' →
    is_bounded_subspace (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (W.prod W') ∧
      weighted_subspace_height (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (W.prod W') = weighted_subspace_height ν W + weighted_subspace_height ν' W'

def relative_valuation_bound_1 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) (W : Submodule Ω V) (ε : ℝ), is_bounded_subspace ν W → W ≠ ⊥ → 0 < ε →
    ∃ v ∈ W, v ≠ 0 ∧ weighted_subspace_height ν W / finrank Ω W - ε ≤ bivariate_polynomial_size ν v

def valued_extension_descent_condition : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) (W : Submodule Ω V), is_bounded_subspace ν W → ∃ a, subspace_norm_bound ν W a

def common_residue_extension_condition : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) (ν' : AbsoluteValueExtensionPoint L t → V' → ℝ≥0) (h_ge_6 : AbsoluteValueExtensionPoint L t → V'' → ℝ≥0)
    (f : V →ₗ[Ω] V' →ₗ[Ω] V'') (W : Submodule Ω V) (W' : Submodule Ω V') (a a' : ℝ), is_bounded_subspace ν W → is_bounded_subspace ν' W' →
    is_bounded_subspace h_ge_6 (Submodule.map₂ f W W') →
    (∀ b, ∀ v ∈ W, ∀ v' ∈ W', h_ge_6 b (f v v') ≤ ν b v * ν' b v') → subspace_norm_bound ν W a → subspace_norm_bound ν' W' a' →
      subspace_norm_bound h_ge_6 (Submodule.map₂ f W W') (a + a')

def intermediate_place_condition : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (N : IterateUpperBound L t) (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) (r : ℕ) (e : Fin r → V) (b : AbsoluteValueExtensionPoint L t),
    LinearIndependent Ω e → is_adapted_family N ν e → PeriodPairCorrespondence b.1 (ν b) (.span Ω (Set.range e)) →
      ∃ (g : Matrix (Fin r) (Fin r) Ω) (c : Fin r → Ω), (∀ i j, g i j ∈ N.1) ∧
        valued_family_condition b.1 (ν b) fun i => c i • ∑ j, g i j • e j

def residue_degree_bound_1 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (N : IterateUpperBound L t) (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) (r s : ℕ) (e : Fin r → V) (g : Fin s → Fin r → Ω),
    LinearIndependent Ω e → is_adapted_family N ν e → is_bounded_subspace ν (.span Ω (Set.range e)) → (∀ i j, g i j ∈ N.1) →
    LinearIndependent L g → (∀ b i, ν b (∑ j, g i j • e j) ≤ 1) → (∀ b j, ν b (e j) ≤ 1) →
      (s : ℝ) ≤ r + finrank L⟮t⟯ N.1 * weighted_subspace_height ν (.span Ω (Set.range e))

def weighted_basis_bound {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V] {t : Ω} {r : ℕ}
    (N : IterateUpperBound L t) (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) (e : Fin r → V) : Prop :=
  is_adapted_family N ν e ∧ ∀ b : AbsoluteValueExtensionPoint L t, ∃ g : Matrix (Fin r) (Fin r) Ω, (∀ i j, g i j ∈ N.1) ∧
    valued_family_condition b.1 (ν b) fun i => ∑ j, g i j • e j

def exists_larger_field_with_weighted_basis_bound : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (N : IterateUpperBound L t) (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) (r : ℕ) (e : Fin r → V), LinearIndependent Ω e →
    is_adapted_family N ν e → is_bounded_subspace ν (.span Ω (Set.range e)) → ∃ N' : IterateUpperBound L t, N.1 ≤ N'.1 ∧ weighted_basis_bound N' ν e

def exists_nonzero_span_vector_with_size_bound : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t →
  ∀ N : IterateUpperBound L t, ∃ h : ℝ, ∀ (V : Type) [AddCommGroup V] [Module Ω V] (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) (r : ℕ)
    (e : Fin r → V), 0 < r → LinearIndependent Ω e → weighted_basis_bound N ν e → is_bounded_subspace ν (.span Ω (Set.range e)) →
      ∃ v ∈ Submodule.span Ω (Set.range e), v ≠ 0 ∧ weighted_subspace_height ν (.span Ω (Set.range e)) / r - h ≤ bivariate_polynomial_size ν v

def valuation_ascent_condition : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t →
  ∀ (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V'']
    [Module Ω V''],
  ∀ (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) (W : Submodule Ω V) (ε : ℝ), is_bounded_subspace ν W → finrank Ω W = 2 → 0 < ε →
    ∃ v ∈ W, v ≠ 0 ∧ weighted_subspace_height ν W / 2 - ε ≤ bivariate_polynomial_size ν v


def valuation_extension_criterion : Prop := ∀ (Ω V V' : Type) [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
  (b : Valuation Ω ℝ≥0), ValuedSubspaceAxioms Ω V V' b

def valued_extension_principle : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t → ValuationActionHypotheses L t

def residue_matrix_relation : Prop := exists_adapted_valued_spanning_family

def ramification_index_bound : Prop := valued_family_determinant_formula

def invariant_pair_of_radial_contraction : Prop := exists_adapted_valued_spanning_family → valued_family_determinant_formula → exists_common_scaled_family_with_drop

def valued_extension_of_common_scaled_family : Prop := exists_common_scaled_family_with_drop → valued_field_extension

def valued_field_restriction_condition_1 : Prop := exists_adapted_valued_spanning_family → valued_field_hypothesis

def local_degree_formula : Prop := exists_adapted_valued_spanning_family → valued_family_determinant_formula → exists_common_scaled_family_with_drop → valued_field_hypothesis → valued_field_restriction

def common_intermediate_field_valuation_condition : Prop := valued_family_determinant_formula → exists_common_scaled_family_with_drop → valued_field_embedding

def finite_log_condition_2 : Prop := valuation_tower_compatibility_5

def valuation_finiteness_condition_1 : Prop := exists_translated_weighted_extension

def intermediate_field_condition_12 : Prop := Bou_101 → valuation_tower_compatibility_5 → exists_weighted_extension_realizing_place

def common_valuation_integrality_condition : Prop := Bou_101 → exists_weighted_extension_realizing_place → valuation_descent_condition_5

def valuation_divisibility_condition : Prop := Bou_101 → valuation_descent_condition_5 → positive_generator_of_restricted_values

def modular_independence_condition_2 : Prop := Bou_101 → valuation_descent_condition_5 → common_valuation_ring_condition

def filtered_matrix_expansion_of_valuation_norm_mean_1 : Prop := Bou_101 → valuation_tower_compatibility_5 → valuation_descent_condition_5 → translated_frame_of_same_power_classes

def common_valuation_comparison_condition : Prop := Bou_101 → valuation_tower_compatibility_5 → valuation_descent_condition_5 → positive_generator_of_restricted_values → uniform_extension_property_and

def common_valuation_approximation_condition : Prop := valuation_tower_compatibility_5 → uniform_extension_property_and → compatible_valuations

def valuation_separation_condition : Prop := Bou_101 → valuation_descent_condition_5 → positive_generator_of_restricted_values → valuation_restriction_condition_4

def common_valuation_normalization_condition : Prop := Bou_101 → valuation_tower_compatibility_5 → valuation_descent_condition_5 → valuation_extension_condition_224

def valuation_scaling_condition : Prop := Bou_101 → valuation_tower_compatibility_5 → valuation_descent_condition_5 → positive_generator_of_restricted_values → valuation_extension_condition_224 → valuation_restriction_condition_4 → positive_place_of_trivial_reduction

def is_sum_of_terms : Prop := Bou_101 → valuation_descent_condition_5 → positive_generator_of_restricted_values → valuation_restriction_condition_4 → positive_place_of_trivial_reduction → intermediate_field_valuation_condition_57

def valued_field_tower_of_restriction : Prop := Bou_101 → valuation_descent_condition_5 → positive_generator_of_restricted_values → valued_field_tower

def bounded_valuations_of_tower_hypotheses : Prop := Bou_101 → valuation_tower_compatibility_5 → valuation_descent_condition_5 → positive_generator_of_restricted_values → positive_place_of_trivial_reduction → intermediate_field_valuation_condition_57 → bounded_valuations

def valuation_invariance_condition : Prop := Bou_101 → valuation_tower_compatibility_5 → valuation_descent_condition_5 → positive_generator_of_restricted_values → exists_translated_weighted_extension → translated_frame_of_same_power_classes → valuation_extension_condition_224 → positive_place_of_trivial_reduction → intermediate_field_valuation_condition_57 → discrete_valuation_condition

def dedekind_extension_condition : Prop := Bou_101 → valuation_tower_compatibility_5 → valuation_descent_condition_5 → positive_generator_of_restricted_values → translated_frame_of_same_power_classes → common_residue_field_condition

def common_valuation_specialization_condition : Prop := valuation_extension_criterion → valued_extension_principle → bounded_subspace_of_le

def valued_subspace_condition : Prop := valuation_extension_criterion → valued_extension_principle → bounded_subspace_of_le → valuation_field_condition

def common_valuation_reduction_condition : Prop := valuation_extension_criterion → valued_extension_principle → bounded_subspace_of_le → valuation_field_condition → line_height_eq_size_of_mem_bounded_subspace

def common_valuation_lifting_condition : Prop := valuation_extension_criterion → valued_extension_principle → valuation_field_condition → weighted_subspace_height_sub_formula

def common_valuation_independence_condition : Prop := valuation_extension_criterion → valued_extension_principle → valuation_field_condition → intermediate_place_condition_2

def valued_field_hypothesis_1 : Prop := valuation_extension_criterion → valued_extension_principle → bounded_subspace_of_le → valuation_field_condition → weighted_subspace_height_sub_formula → frame_valuation_condition

def valuation_spanning_condition : Prop := valuation_extension_criterion → valued_extension_principle → bounded_subspace_of_le → valuation_field_condition → frame_valuation_condition → valued_extension_law

def valuation_chain_condition : Prop := valuation_extension_criterion → valued_extension_principle → bounded_subspace_of_le → valuation_field_condition → intermediate_place_condition_2 → frame_valuation_condition → valued_extension_law → weighted_subspace_height_supermodular

def valuation_dimension_bound_1 : Prop := valuation_extension_criterion → valued_extension_principle → bounded_subspace_of_le → valuation_field_condition → line_height_eq_size_of_mem_bounded_subspace → valued_extension_descent_condition

def common_valued_field_extension_condition : Prop := valuation_extension_criterion → valued_extension_principle → intermediate_place_condition

def adapted_valuation_condition : Prop := valuation_extension_criterion → valued_extension_principle → Bou_101 → bounded_subspace_of_le → valuation_field_condition → intermediate_place_condition → residue_degree_bound_1

def common_valuation_height_condition : Prop := valuation_extension_criterion → valued_extension_principle → bounded_subspace_of_le → valuation_field_condition → intermediate_place_condition → exists_larger_field_with_weighted_basis_bound

def valuation_conductor_bound : Prop := valuation_extension_criterion → valued_extension_principle → Bou_101 → bounded_subspace_of_le → valuation_field_condition → line_height_eq_size_of_mem_bounded_subspace → exists_nonzero_span_vector_with_size_bound

def valued_basis_extension_property : Prop := valuation_extension_criterion → valued_extension_principle → Bou_101 → bounded_subspace_of_le → valuation_field_condition → line_height_eq_size_of_mem_bounded_subspace → exists_larger_field_with_weighted_basis_bound → exists_nonzero_span_vector_with_size_bound → valuation_ascent_condition

def valuation_divisor_condition_1 : Prop := valuation_extension_criterion → valued_extension_principle → bounded_subspace_of_le → valuation_field_condition → line_height_eq_size_of_mem_bounded_subspace → frame_valuation_condition → valued_extension_descent_condition → weighted_subspace_height_supermodular → valuation_ascent_condition → relative_valuation_bound_1

def valuation_place_condition : Prop := valuation_extension_criterion → valued_extension_principle → bounded_subspace_of_le → valuation_field_condition → line_height_eq_size_of_mem_bounded_subspace → frame_valuation_condition → valued_extension_law → valued_extension_descent_condition → relative_valuation_bound_1 → common_residue_extension_condition

structure CommonValuationCriteria : Prop where
  sub : residue_matrix_relation
  intermediate_field_valuation_bound_18 : ramification_index_bound
  common : invariant_pair_of_radial_contraction
  inter : valued_extension_of_common_scaled_family
  valuation_extension_condition_128 : valued_field_restriction_condition_1
  valuation_restriction_condition_11 : local_degree_formula
  intermediate_field_valuation_compatibility : common_intermediate_field_valuation_condition
  level : finite_log_condition_2
  move : valuation_finiteness_condition_1
  extend : intermediate_field_condition_12
  restr : common_valuation_integrality_condition
  eventually_norm_sub_fderiv_le_second_variable : valuation_divisibility_condition
  residue : modular_independence_condition_2
  conj : filtered_matrix_expansion_of_valuation_norm_mean_1
  both : common_valuation_comparison_condition
  map₂ : common_valuation_approximation_condition
  off : valuation_separation_condition
  finite : common_valuation_normalization_condition
  valuation_extension_condition_77 : valuation_scaling_condition
  sum : is_sum_of_terms
  frame : valued_field_tower_of_restriction
  product : bounded_valuations_of_tower_hypotheses
  inv : valuation_invariance_condition
  inertia_action_of_finite_order : dedekind_extension_condition
  valuation_comparison_1 : common_valuation_specialization_condition
  valuation_transfer_condition_7 : valued_subspace_condition
  valuation_extension_bound_4 : common_valuation_reduction_condition
  valuation_restriction_bound_3 : common_valuation_lifting_condition
  dProd : common_valuation_independence_condition
  valuation_invariance_1 : valued_field_hypothesis_1
  base_valuation_condition : valuation_spanning_condition
  intermediate_field_place_condition : valuation_chain_condition
  valuation_transfer_bound : valuation_dimension_bound_1
  valuation_extension_compatibility_7 : common_valued_field_extension_condition
  valuation_restriction_compatibility : adapted_valuation_condition
  valuation_embedding_condition : common_valuation_height_condition
  field_valuation_condition_9 : valuation_conductor_bound
  valuation_comparison_bound_3 : valued_basis_extension_property
  valuation_transfer_compatibility : valuation_divisor_condition_1
  residue_differential : valuation_place_condition

end w_arith.IntermediateFieldIndependence_2
