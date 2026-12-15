import P.WeightedIrreducibilityBounds_M71291

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.integer_exponent_data
open Matrix MvPolynomial finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators
open SiegelGeometry (HomogeneousEliminationData)
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials pairing_condition_of_abs_det_le intermediate_field_of_polynomial_hypotheses)

structure AnalyticDomainData where
  Y : Type
  H : Type
  [ring : CommRing H]
  [dom : IsDomain H]
  [alg : Algebra ℂ H]
  [isi_100 : IsIntegrallyClosed H]
  ev : Y → H →ₐ[ℂ] ℂ
  cm : Set Y
  den : ∀ f, (∀ y ∈ cm, ev y f = 0) → f = 0
  n : ℕ
  d : Fin n → Derivation ℂ H H
  G : Type
  [grp : Group G]
  [act : MulAction G Y]
  π : G →* (H ≃ₐ[ℂ] H)
  eval_smul_1 : ∀ g f y, ev (g • y) (π g f) = ev y f
  smul_mem_1 : ∀ g : G, ∀ y ∈ cm, g • y ∈ cm
  j : G → H
  ch : ∀ g, ∃ A : Matrix (Fin n) (Fin n) H, A.det = j g ∧ ∀ f p, d p (π g f) = ∑ q, A p q * π g (d q f)
  Op : Set (Subgroup G)
  up : ∀ A ∈ Op, (∀ B, A ≤ B → B ∈ Op) ∧ (∀ B ∈ Op, A ⊓ B ∈ Op) ∧ ∀ g, A.map (MulAut.conj g).toMonoidHom ∈ Op
attribute [instance] AnalyticDomainData.ring AnalyticDomainData.dom AnalyticDomainData.alg AnalyticDomainData.isi_100 AnalyticDomainData.grp AnalyticDomainData.act
namespace AnalyticDomainData
variable (a : AnalyticDomainData)
def OrthogonalTripotentDecomposition (A : Subgroup a.G) (w : ℕ) (f : a.H) : Prop := ∀ g ∈ A, a.j g ^ w * a.π g f = f
def exists_auxiliary_polynomial_degree_bound (f : Fin (a.n + 1) → a.H) : a.H :=
  (Matrix.of fun i => Fin.cons (f i) fun p => a.d p (f i) : Matrix (Fin (a.n + 1)) (Fin (a.n + 1)) a.H).det
structure AnalyticParametrization (Γ : Subgroup a.G) (w : ℕ) {κ : Type} (θ : κ → a.H) : Prop where
  op : Γ ∈ a.Op ∧ 0 < w
  full : ∀ i f, a.OrthogonalTripotentDecomposition Γ (w * i) f ↔ ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous i ∧ f = aeval θ P
  alg : ∀ y ∈ a.cm, ∀ i l, a.ev y (θ i) / a.ev y (θ l) ∈ Alg_100
  exists_homogeneous_auxiliary_family : ∀ I, ∃ Q : MvPolynomial κ Alg_100, Q.IsHomogeneous ((a.n + 1) * w + 1) ∧ a.exists_auxiliary_polynomial_degree_bound (θ ∘ I) ^ w = aeval θ (map (algebraMap Alg_100 ℂ) Q)
  wz : ∀ y, ∃ I, a.ev y (θ (I 0) * a.exists_auxiliary_polynomial_degree_bound (θ ∘ I)) ≠ 0
def FiniteIndexStabilizerSubgroup (k : ℕ) : Prop := (∃ (Γ : _) (w r e : ℕ) (θ : Fin r → a.H), a.AnalyticParametrization Γ w θ ∧ k = w * (e + 1)) ∧ ∀ A ∈ a.Op,
  (∃ Γ ≤ A, ∃ (w r : ℕ) (θ : Fin r → a.H), a.AnalyticParametrization Γ w θ) ∧ ∀ w (f : Option (Fin (a.n + 1)) → a.H), (∀ o, a.OrthogonalTripotentDecomposition A w (f o)) →
    ∃ (i : ℕ) (P : MvPolynomial _ ℂ), P ≠ 0 ∧ P.IsHomogeneous i ∧ aeval f P = 0
structure LevelEliminationConditions (Γ : Subgroup a.G) (w : ℕ) {κ : Type} [Fintype κ] (θ : κ → a.H) (𝒯 : Finset (Finset κ)) : Prop
    extends a.AnalyticParametrization Γ w θ where
  idx : ∀ A ∈ a.Op, A.relIndex Γ ≠ 0
  free : ∀ g ∈ Γ, ∀ y : a.Y, g • y = y → g = 1
  zero_free_polydisc_iff_ring_bifiltration : ∀ A ≤ Γ, ∀ y y' : a.Y, (∀ g ∈ A, y' ≠ g • y) → ∃ i f, a.OrthogonalTripotentDecomposition A i f ∧ a.ev y' f ≠ 0 ∧ a.ev y f = 0
  model : SiegelGeometry.F.ProjectiveImageCriterion Set.univ (fun y i => a.ev y (θ i)) 𝒯
structure CompatibleLevelCorrespondences (σ : ℂ ≃+* ℂ) (Γ : ℕ → Subgroup a.G) (ℛ : ℕ → a.Y → a.Y → Prop) : Prop where
  cof : ∀ A ∈ a.Op, ∃ N, 0 < N ∧ Γ N ≤ A
  tot : ∀ N, 0 < N → (∀ y, ∃ y', ℛ N y y') ∧ (∀ y', ∃ y, ℛ N y y') ∧
    ∀ y y', ℛ N y y' → (y ∈ a.cm ↔ y' ∈ a.cm) ∧ ∀ L, L ∣ N → ℛ L y y'
  lin : ∀ N, 0 < N → ∃ (w r : ℕ) (θ : Fin r → a.H) (B : Matrix (Fin r) (Fin r) ℂ), a.AnalyticParametrization (Γ N) w θ ∧ B.det ≠ 0 ∧
    ∀ y y', ℛ N y y' → HomogeneousEliminationData (fun i => σ (a.ev y (θ i))) (B *ᵥ fun i => a.ev y' (θ i))
structure ProjectiveBoxChart (T : CompatibleLevelOperators) where
  pt : ℂˣ × a.Y ≃ T.X
  g : a.G ≃* T.G
  sc : ∀ (s t : ℂˣ) y, s • pt (t, y) = pt (s * t, y)
  act : ∀ γ y, ∃ s : ℂˣ, pt (1, γ • y) = s • g γ • pt (1, y) ∧ s.1 = a.ev (γ • y) (a.j γ) ^ T.k
  op : ∀ A, A ∈ T.Op ↔ A.comap g.toMonoidHom ∈ a.Op
  can : T.measure_compatibility ∧ T.n = a.n
  integral_of_derivation_valuation_bounds : ∀ b, ∃ f, ∀ y, a.ev y f = T.ev (pt (1, y)) b
  exists_valuation_comparison_family : ∀ A ∈ a.Op, ∀ i f, a.OrthogonalTripotentDecomposition A (T.k * i) f → ∃ (l : ℕ) (c : Fin l → ℂ) (b : Fin l → T.R),
    (∀ e, T.ideal_tuple_condition i (b e) ∧ ∀ γ ∈ A, T.ρ (g γ) (b e) = b e) ∧ ∀ y, a.ev y f = ∑ e, c e * T.ev (pt (1, y)) (b e)
  dyadic_quadratic_valuation_bound : ∀ Γ w (κ : Type) [Fintype κ] (θ : κ → a.H) 𝒯 e, a.LevelEliminationConditions Γ w θ 𝒯 → T.k = w * (e + 1) →
    ∃ (m : T.PadicComplexRealization) (ε : m.κ ≃ (Fin (e + 1) → κ)), (∀ γ, g γ ∈ m.Γ ↔ γ ∈ Γ) ∧
      (∀ y i, T.ev (pt (1, y)) (m.z i) = ∏ l, a.ev y (θ (ε i l))) ∧ (∀ A ∈ 𝒯, A.card ≤ m.e) ∧
      (∀ c, c ∈ m.χ ↔ c.degree = m.e ∧ ∃ A ∈ 𝒯, ∀ l ∈ A, ∃ i ∈ c.support, ∃ j, ε i j = l) ∧
      ∃ E : Finset Alg_100, ∀ (σ : ℂ ≃+* ℂ) Λ ℛ, (∀ c ∈ E, σ c.1 = c.1) → a.CompatibleLevelCorrespondences σ Λ ℛ → (∀ N, Λ N ≤ Γ) →
        (∀ y y', ℛ 1 y y' → HomogeneousEliminationData (fun i => σ (a.ev y (θ i))) fun i => a.ev y' (θ i)) → ∃ Φ, T.compatible_automorphisms σ Φ ∧ (∀ i, Φ (m.z i) = m.z i) ∧
          ∀ N (A : Subgroup T.G), 0 < N → (∀ γ ∈ Λ N, g γ ∈ A) → ∀ y y' t t', ℛ N y y' →
            ∃ s : ℂˣ, T.orbit_approximation σ Φ A (pt (t, y)) (s • pt (t', y'))
end AnalyticDomainData
def intermediate_field_valuation_extension_condition_4 : Prop := ∀ (a : AnalyticDomainData) (k : ℕ), a.FiniteIndexStabilizerSubgroup k → ∃ T : CompatibleLevelOperators, T.k = k ∧ Nonempty (a.ProjectiveBoxChart T)
def analytic_integral_condition : Prop := ∀ (n : ℕ) (Ω : Set (Fin n → ℂ)) (f b : (Fin n → ℂ) → ℂ), IsOpen Ω → IsPreconnected Ω → AnalyticOnNhd ℂ f Ω →
  AnalyticOnNhd ℂ b Ω → (∃ v ∈ Ω, b v ≠ 0) → (∀ v ∈ Ω, ∃ C : ℝ, ∀ᶠ u in nhds v, ‖f u‖ ≤ C * ‖b u‖) →
    ∃ h, AnalyticOnNhd ℂ h Ω ∧ ∀ v ∈ Ω, f v = b v * h v
def polynomial_method_condition_1 : Prop := ∀ (D D' : IsHypersurfacePresentation) d α, WeightedPullbackData D D' d α → ∃ j ∈ D.affine_pullback_mem, j⁻¹ ∈ D.affine_pullback_mem ∧ (∀ y ∈ D.X, j y ≠ 0) ∧ (D = D' → α ≍ (1 : transform_compatible D.n ℚ) → j = 1) ∧
  (∀ f ∈ D'.affine_pullback_mem, (fun y => f (trdeg_of_independent_coordinate_polynomials α y)) ∈ D.affine_pullback_mem) ∧ (∀ g g', D.OrderedFamilyIso D g → D'.OrderedFamilyIso D' g' → α * g = g' * α → ∀ y ∈ D.X,
    D'.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses g') (trdeg_of_independent_coordinate_polynomials α y) * j y = j (trdeg_of_independent_coordinate_polynomials g y) * D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses g) y) ∧ ∀ (c : holds_after_finite_extension.HomogeneousConePresentation D) (c' : holds_after_finite_extension.HomogeneousConePresentation D'), ∃ (e : c'.N + 1 = c.N + 1) (s : ℂ),
      s ≠ 0 ∧ ∀ f, (∀ i, f i ∈ D'.affine_pullback_mem) → ∀ y ∈ D.X, fib_100.exists_auxiliary_polynomial_degree_bound c (fun i x => f i (trdeg_of_independent_coordinate_polynomials α x)) y * j y = s * fib_100.exists_auxiliary_polynomial_degree_bound c' (f ∘ Fin.cast e) (trdeg_of_independent_coordinate_polynomials α y)
def analytic_integrality_condition : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) M, 0 < M → 3 ∣ M → ∃ (T : CompatibleLevelOperators) (o : ProjectiveRealization T D) (m : T.PadicComplexRealization), Is o 1 C M m ∧
  RationalBoxApproximation.DifferentialHeightData D M (C.θ M) T.k ∧ ∃ (ε : m.κ ≃ Fin (C.r M)) (s : ℂ), ∀ y ∈ D.X, ∀ i, T.ev (o.sec y) (m.z i) = s * C.θ M y (ε i)
def analytic_integrality_condition_1 : Prop := intermediate_field_valuation_extension_condition_4 → analytic_integral_condition → polynomial_method_condition_1 → simultaneous_projective_realization ∧ analytic_integrality_condition

def analytic_integral_condition_1 : Prop := IntegralValuations.bounded_product_principle fun T m V _ => ∀ A ∈ T.Op, A ≤ m.Γ → m.SplitInvariantFrame V A → ∀ h ∈ m.A V ⊤, (∃ x, m.WittCoordinateLift V x ∧ V.valuation (T.ev x h) = 1) →
  ∀ (l : ℕ) (a : Fin l → ℂ) (f : Fin l → T.R), (∀ i, f i ∈ T.exists_base_coordinates_of_galois_stable_line A) →
    (∀ x, m.WittCoordinateLift V x → m.cartier_image_condition Alg_100 x → V.valuation (T.ev x h) = 1 → ∑ i, a i * T.ev x (f i) ∈ V) → ∀ c ∈ m.χ,
      ∃ (N r : ℕ) (a' : Fin r → V) (b : Fin r → m.B V A), ∀ x,
        T.ev x (m.compare_compatible_matrix_images c) ^ N * ∑ i, a i * T.ev x (f i) = ∑ i, (a' i).1 * T.ev x (b i).1
def analytic_differential_condition_101 : Prop := ∀ (T : CompatibleLevelOperators) (D D' : IsHypersurfacePresentation) (o : ProjectiveRealization T D) α (C : D'.LevelIndexedCoordinateFamily) M₀ m M w, (∃ d, WeightedPullbackData D D' d α) → 0 < M₀ → 3 ∣ M₀ → Is o α C M₀ m →
  0 < M → 3 ∣ M → RationalBoxApproximation.DifferentialHeightData D' M (C.θ M) w → ∀ A : Subgroup T.G, (∀ g, g ∈ A ↔ ∃ γ ∈ D'.norm_kronecker_eq_mul M, α * o.mat g = pairing_condition_of_abs_det_le γ.1 * α) →
    ∃ (b : (Fin T.k → Fin (C.r M)) → T.R) (s : T.X → ℂ),
    (∀ I, T.ideal_tuple_condition w (b I) ∧ b I ∈ T.exists_base_coordinates_of_galois_stable_line A ∧ ∀ x, s x ≠ 0 ∧ T.ev x (b I) = s x * ∏ l, C.θ M (trdeg_of_independent_coordinate_polynomials α (o.pr x)) (I l)) ∧
    ∀ j, ∀ f ∈ T.exists_base_coordinates_of_galois_stable_line A, T.ideal_tuple_condition (w * j) f → ∃ P : MvPolynomial _ Alg_100, P.IsHomogeneous j ∧ f = aeval b P

end finite_scale_index.integer_exponent_data
