import P.EtaleSolutionProductRatio_M16477
import P.ValuationPowDegreeLeOfTotalDegreeLe_M93737

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2

open IntermediateField Module
open scoped NNReal

structure ValuedSubspaceAxioms (Ω V V' : Type) [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
    (b : Valuation Ω ℝ≥0) : Prop where
  sub : ∀ (ν : V → ℝ≥0) W W', PeriodPairCorrespondence b ν W → W' ≤ W → ∃ (r s : ℕ) (e : Fin r → V) (e' : Fin s → V),
    Submodule.span Ω (Set.range e) = W' ∧ Submodule.span Ω (Set.range (Fin.append e e')) = W ∧
      valued_family_condition b ν (Fin.append e e')
  log_derivative_eq_derivative_mul_inv_prod : ∀ (ν : V → ℝ≥0) (r : ℕ) (e : Fin r → V) (g : Matrix (Fin r) (Fin r) Ω), valued_family_condition b ν e →
    compact_chart_density_gluing Ω ν (fun i => ∑ j, g i j • e j) = b g.det
  common : ∀ (ν ν' : V → ℝ≥0) W, PeriodPairCorrespondence b ν W → PeriodPairCorrespondence b ν' W → ∃ (r : ℕ) (e : Fin r → V) (c : Fin r → Ω),
    Submodule.span Ω (Set.range e) = W ∧ valued_family_condition b ν e ∧ valued_family_condition b ν' (fun i => c i • e i) ∧
      drop ν ν' W = ∑ i, eta_100 (b (c i))
  inter : ∀ (ν ν' : V → ℝ≥0) W, PeriodPairCorrespondence b ν W → PeriodPairCorrespondence b ν' W → PeriodPairCorrespondence b (ν ⊔ ν') W
  period_pair_map : ∀ (ν : V → ℝ≥0) (f : V →ₗ[Ω] V') W, PeriodPairCorrespondence b ν W → PeriodPairCorrespondence b (exists_factor_cyclic_quotient ν f W) (W.map f) ∧
    ∀ y ∈ W.map f, ∃ v ∈ W, f v = y ∧ ν v = exists_factor_cyclic_quotient ν f W y
  period_pair_comparison : ∀ (ν ν' : V → ℝ≥0) W W' (c : ℝ≥0), PeriodPairCorrespondence b ν W → PeriodPairCorrespondence b ν' W → W' ≤ W → 0 < c →
    (∀ v ∈ W, c * ν' v ≤ ν v) → drop ν ν' W - (finrank Ω W - finrank Ω W' : ℝ) * eta_100 c ≤ drop ν ν' W'
  linear_form_estimate : ∀ (ν ν' : V → ℝ≥0) W (s : ℕ) (l : Fin s → V →ₗ[Ω] Ω) (c : Fin s → ℝ≥0) (σ : Fin s → V),
    PeriodPairCorrespondence b ν W → PeriodPairCorrespondence b ν' W → (∀ v ∈ W, ν v ≤ ν' v) → (∀ j, 0 < c j ∧ ∀ v ∈ W, b (l j v) ≤ c j * ν' v) →
    (∀ i, σ i ∈ W ∧ ν (σ i) ≤ 1) → (Matrix.of fun i j => l j (σ i)).det ≠ 0 →
      ∑ j, eta_100 (c j) - eta_100 (b (Matrix.of fun i j => l j (σ i)).det) ≤ drop ν ν' W

variable (L : Type) {Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (t : Ω)

structure ValuationActionHypotheses : Prop where
  valuation_extension_condition_77 : PositivePlaceFunctional (mul_volume_ball_le_lintegral_of_circle_average (L := L) (t := t))
  map₂ : ∀ (f : ℝ → ℝ → ℝ) (φ ψ : AbsoluteValueExtensionPoint L t → ℝ), f 0 0 = 0 → Isn_100 φ → Isn_100 ψ → Isn_100 fun b => f (φ b) (ψ b)
  both : ∀ p q : AbsoluteValueExtensionPoint L t → Prop, uniform_extension_property p → uniform_extension_property q → uniform_extension_property fun b => p b ∧ q b
  off : ∀ (N : IterateUpperBound L t) (b : AbsoluteValueExtensionPoint L t), uniform_extension_property fun b' => ¬AbsoluteValueExtensionPoint.SamePowerClasses N b b'
  finite : ∀ (N : IterateUpperBound L t) (p : AbsoluteValueExtensionPoint L t → Prop), uniform_extension_property p →
    ∃ s : Finset (AbsoluteValueExtensionPoint L t), ∀ b, p b ∨ ∃ b' ∈ s, AbsoluteValueExtensionPoint.SamePowerClasses N b b'
  product : ∀ a : Ω, a ≠ 0 → Isn_100 (fun b : AbsoluteValueExtensionPoint L t => eta_100 (b.1 a)) ∧ mul_volume_ball_le_lintegral_of_circle_average (fun b : AbsoluteValueExtensionPoint L t => eta_100 (b.1 a)) = 0
  move : ∀ (γ : Ω ≃ₐ[L⟮t⟯] Ω) (b : AbsoluteValueExtensionPoint L t), ∃ b', b.TranslatedFrame γ b'
  conj : ∀ (N : IterateUpperBound L t) (b b' : AbsoluteValueExtensionPoint L t), AbsoluteValueExtensionPoint.SamePowerClasses N b b' → ∃ γ : Ω ≃ₐ[N.1] Ω, b.TranslatedFrame γ b'
  inv : ∀ (γ : Ω ≃ₐ[L⟮t⟯] Ω) (φ ψ : AbsoluteValueExtensionPoint L t → ℝ), Isn_100 φ → (∀ b b', b.TranslatedFrame γ b' → ψ b = φ b') →
    Isn_100 ψ ∧ mul_volume_ball_le_lintegral_of_circle_average ψ = mul_volume_ball_le_lintegral_of_circle_average φ
  residue : ∀ (b : AbsoluteValueExtensionPoint L t) (a : Ω), b.1 a ≤ 1 → ∃ c : L, b.1 (a - algebraMap L Ω c) < 1
  eventually_norm_sub_fderiv_le_second_variable : ∀ (N : IterateUpperBound L t) (b : AbsoluteValueExtensionPoint L t), 0 < b.exists_adjoin_coeffs_of_valuation_cover N ∧ (∃ w ∈ N.1, eta_100 (b.1 w) = b.exists_adjoin_coeffs_of_valuation_cover N) ∧
    ∀ a ∈ N.1, ∃ n : ℤ, eta_100 (b.1 a) = n * b.exists_adjoin_coeffs_of_valuation_cover N
  level : ∀ (N : IterateUpperBound L t) (s : Finset Ω), ∃ N' : IterateUpperBound L t, N.1 ≤ N'.1 ∧ (∀ a ∈ s, a ∈ N'.1) ∧ IsGalois L⟮t⟯ N'.1
  exists_finsupp_finite_place_exponents : ∀ N : IterateUpperBound L t, IsCurveFunctionField L N.1 ∧ ∃ π : AbsoluteValueExtensionPoint L t → Place_1 L N.1, Function.Surjective π ∧
    (∀ b b', π b = π b' ↔ AbsoluteValueExtensionPoint.SamePowerClasses N b b') ∧ (∀ b (a : N.1), eta_100 (b.1 a) = (π b).valuation_pow_degree_le_of_total_degree_le a * b.exists_adjoin_coeffs_of_valuation_cover N) ∧
    (∀ ψ : Place_1 L N.1 →₀ ℝ, Isn_100 (fun b => ψ (π b) * b.exists_adjoin_coeffs_of_valuation_cover N) ∧
      mul_volume_ball_le_lintegral_of_circle_average (fun b => ψ (π b) * b.exists_adjoin_coeffs_of_valuation_cover N) = ψ.sum (fun _ x => x) / finrank L⟮t⟯ N.1) ∧
    ∀ X : Frame L N.1, (X.x : Ω) = t → ∀ b, X.K (π b) * b.exists_adjoin_coeffs_of_valuation_cover N = 1 - b.exists_adjoin_coeffs_of_valuation_cover N + 2 * min 0 (eta_100 (b.1 t))
  inertia_action_of_finite_order : ∀ (N N' : IterateUpperBound L t) (b : AbsoluteValueExtensionPoint L t) (w : Ω), w ∈ N.1 → eta_100 (b.1 w) = b.exists_adjoin_coeffs_of_valuation_cover N →
    ∃ (e : ℕ) (u : Ω) (ζ : L) (γ : Ω ≃ₐ[N.1] Ω), 0 < e ∧ u ^ e = w ∧ IsPrimitiveRoot ζ e ∧ b.TranslatedFrame γ b ∧
      γ u = algebraMap L Ω ζ * u ∧ (∀ a ∈ N'.1, (γ ^ e) a = a) ∧ (∀ a ∈ N'.1, ∃ n : ℤ, eta_100 (b.1 a) = n * eta_100 (b.1 u)) ∧
      (∀ γ' : Ω ≃ₐ[N.1] Ω, b.TranslatedFrame γ' b → ∃ j : ℕ, ∀ a ∈ N'.1, γ' a = (γ ^ j) a) ∧
      ∀ a ∈ N'.1, γ a = a → ∀ s : ℝ≥0, 0 < s → ∃ a' ∈ N.1, b.1 (a - a') < s

structure ValuedSubspaceLaws (V V' V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
    [AddCommGroup V''] [Module Ω V''] : Prop where
  sub : ∀ (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) W W', is_bounded_subspace ν W → W' ≤ W → is_bounded_subspace ν W'
  basis : ∀ (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) (r : ℕ) (e : Fin r → V), is_bounded_subspace ν (.span Ω (Set.range e)) →
    LinearIndependent Ω e → Isn_100 (fun b => eta_100 (compact_chart_density_gluing Ω (ν b) e)) ∧
      weighted_subspace_height ν (.span Ω (Set.range e)) = mul_volume_ball_le_lintegral_of_circle_average (fun b => eta_100 (compact_chart_density_gluing Ω (ν b) e)) ∧ (∃ N, is_adapted_family N ν e) ∧
        uniform_extension_property fun b => valued_family_condition b.1 (ν b) e
  line : ∀ (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) W v, is_bounded_subspace ν W → v ∈ W → v ≠ 0 →
    Isn_100 (fun b => eta_100 (ν b v)) ∧ weighted_subspace_height ν (Ω ∙ v) = bivariate_polynomial_size ν v
  drop_eq : ∀ (ν ν' : AbsoluteValueExtensionPoint L t → V → ℝ≥0) W, is_bounded_subspace ν W → is_bounded_subspace ν' W →
    Isn_100 (fun b => drop (ν b) (ν' b) W) ∧ weighted_subspace_height ν W - weighted_subspace_height ν' W = mul_volume_ball_le_lintegral_of_circle_average fun b => drop (ν b) (ν' b) W
  derivation_ratio_eq_shift : ∀ (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) (f : V →ₗ[Ω] V') W, is_bounded_subspace ν W →
    is_bounded_subspace (fun b => exists_factor_cyclic_quotient (ν b) f W) (W.map f) ∧
      weighted_subspace_height (fun b => exists_factor_cyclic_quotient (ν b) f W) (W.map f) = weighted_subspace_height ν W - weighted_subspace_height ν (W ⊓ LinearMap.ker f)
  map_le : ∀ (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) (ν' : AbsoluteValueExtensionPoint L t → V' → ℝ≥0) (f : V →ₗ[Ω] V') W (φ : AbsoluteValueExtensionPoint L t → ℝ≥0),
    is_bounded_subspace ν W → is_bounded_subspace ν' (W.map f) → (∀ b, 0 < φ b) → Isn_100 (fun b => eta_100 (φ b)) →
    (∀ b, ∀ v ∈ W, ν' b (f v) ≤ φ b * ν b v) →
      weighted_subspace_height ν W - weighted_subspace_height ν (W ⊓ LinearMap.ker f) + finrank Ω (W.map f) * mul_volume_ball_le_lintegral_of_circle_average (fun b => eta_100 (φ b)) ≤ weighted_subspace_height ν' (W.map f)
  matrix_relation_of_intertwining : ∀ (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) A B, is_bounded_subspace ν (A ⊔ B) → weighted_subspace_height ν A + weighted_subspace_height ν B ≤ weighted_subspace_height ν (A ⊔ B) + weighted_subspace_height ν (A ⊓ B)
  prod : ∀ (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) (ν' : AbsoluteValueExtensionPoint L t → V' → ℝ≥0) W W', is_bounded_subspace ν W → is_bounded_subspace ν' W' →
    is_bounded_subspace (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (W.prod W') ∧
      weighted_subspace_height (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (W.prod W') = weighted_subspace_height ν W + weighted_subspace_height ν' W'
  small : ∀ (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) W (ε : ℝ), is_bounded_subspace ν W → W ≠ ⊥ → 0 < ε →
    ∃ v ∈ W, v ≠ 0 ∧ weighted_subspace_height ν W / finrank Ω W - ε ≤ bivariate_polynomial_size ν v
  bounded : ∀ (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) W, is_bounded_subspace ν W → ∃ a, subspace_norm_bound ν W a
  tensor : ∀ (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) (ν' : AbsoluteValueExtensionPoint L t → V' → ℝ≥0) (h_ge_6 : AbsoluteValueExtensionPoint L t → V'' → ℝ≥0)
    (f : V →ₗ[Ω] V' →ₗ[Ω] V'') W W' a a', is_bounded_subspace ν W → is_bounded_subspace ν' W' → is_bounded_subspace h_ge_6 (Submodule.map₂ f W W') →
    (∀ b, ∀ v ∈ W, ∀ v' ∈ W', h_ge_6 b (f v v') ≤ ν b v * ν' b v') → subspace_norm_bound ν W a → subspace_norm_bound ν' W' a' →
      subspace_norm_bound h_ge_6 (Submodule.map₂ f W W') (a + a')
  exists_supported_symplectic_reduction : ∀ (N : IterateUpperBound L t) (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) (r : ℕ) (e : Fin r → V) (b : AbsoluteValueExtensionPoint L t),
    LinearIndependent Ω e → is_adapted_family N ν e → PeriodPairCorrespondence b.1 (ν b) (.span Ω (Set.range e)) →
      ∃ (g : Matrix (Fin r) (Fin r) Ω) (c : Fin r → Ω), (∀ i j, g i j ∈ N.1) ∧
        valued_family_condition b.1 (ν b) fun i => c i • ∑ j, g i j • e j
  sections : ∀ (N : IterateUpperBound L t) (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) (r s : ℕ) (e : Fin r → V) (g : Fin s → Fin r → Ω),
    LinearIndependent Ω e → is_adapted_family N ν e → is_bounded_subspace ν (.span Ω (Set.range e)) → (∀ i j, g i j ∈ N.1) →
    LinearIndependent L g → (∀ b i, ν b (∑ j, g i j • e j) ≤ 1) → (∀ b j, ν b (e j) ≤ 1) →
      (s : ℝ) ≤ r + finrank L⟮t⟯ N.1 * weighted_subspace_height ν (.span Ω (Set.range e))

structure ValuationNormMeanHypotheses : Prop where
  norm : ∀ (Ω V V' : Type) [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
    (b : Valuation Ω ℝ≥0), ValuedSubspaceAxioms Ω V V' b
  mean : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t → ValuationActionHypotheses L t
  degree : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), TrivialPolynomialReduction L t → ∀ (V V' V'' : Type)
    [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] [AddCommGroup V''] [Module Ω V''],
      ValuedSubspaceLaws L t V V' V''

end w_arith.IntermediateFieldIndependence_2
