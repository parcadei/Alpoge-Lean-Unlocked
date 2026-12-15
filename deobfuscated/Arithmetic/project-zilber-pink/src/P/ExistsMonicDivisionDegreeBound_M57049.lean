import P.CompatibleLevelOperators_M65533
import P.RationalAdjointSpan_M57200
import P.DifferentialHeightData_M91580
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_matrix_data
open Matrix Complex Filter Topology
open SiegelGeometry (HomogeneousEliminationData)
open analytic_on_complex_ball (local_parameter)

section
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (V : ι → E → E)
def exists_monic_division_degree_bound (x : ι) (F : E → ℂ) : E → ℂ := fun p => fderiv ℂ F p (V x p)
def tendsto_diagonal_of_uniform (w : List ι) (F : E → ℂ) : E → ℂ := w.foldr (exists_monic_division_degree_bound V) F
def conjugate_function_germs (σ : ℂ ≃+* ℂ) (τ : ι → ι) (p p' : E) (F F' : E → ℂ) : Prop :=
  AnalyticAt ℂ F p ∧ AnalyticAt ℂ F' p' ∧ ∀ w, σ (tendsto_diagonal_of_uniform V w F p) = tendsto_diagonal_of_uniform V (w.map τ) F' p'
def InseparableResidueComparison (p : E) (F : E → ℂ) : Prop := ∃ (m : ℕ) (u : E → Fin m → ℂ) (i₀ : Fin m), F =ᶠ[𝓝 p] (u · i₀) ∧ ∀ i,
  AnalyticAt ℂ (u · i) p ∧ ∀ x, ∃ P : MvPolynomial (Fin m) ℂ, exists_monic_division_degree_bound V x (u · i) =ᶠ[𝓝 p] fun q => MvPolynomial.eval (u q) P
end
def uniform_analytic_principle (P : ∀ {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E], (ι → E → E) → Prop) : Prop :=
  ∀ (E ι : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] (V : ι → E → E),
    (∀ x p, AnalyticAt ℂ (V x) p) → P V
structure ScaledLaurentMonomialData (D : IsHypersurfacePresentation) extends holds_after_finite_extension.HomogeneousConePresentation D where
  A : Matrix (Fin N) (Fin D.n) ℂ
  norm_bound_operator_action : A * B = 1 ∧ B * A = D.pm D.y₀
section
variable {D : IsHypersurfacePresentation} (K : ScaledLaurentMonomialData D)
def ScaledLaurentMonomialData.V (x : ℂ × complex_coordinate_condition D.n ℂ) (p : ℂ × (Fin K.N → ℂ)) : ℂ × (Fin K.N → ℂ) :=
  (p.1 * (x.1 - (D.exi_101 D.y₀ * ad D.L ℂ (D.e2 (-(K.B *ᵥ p.2)) *ᵥ x.2)).trace), K.A *ᵥ (D.e2 (-(K.B *ᵥ p.2)) *ᵥ x.2))
def ScaledLaurentMonomialData.hat (k : ℕ) (f : differential_generation_condition D) (p : ℂ × (Fin K.N → ℂ)) : ℂ := p.1 ^ k * f (K.pt p.2)
def ScaledLaurentMonomialData.scaled_product_le (k : ℕ) (x : complex_coordinate_condition D.n ℂ) (f : differential_generation_condition D) : differential_generation_condition D := fun y => exists_monic_division_degree_bound K.V (0, x) (K.hat k f) (1, K.cd y)
def RationalAndLocalMatrixData.τ (c : RationalAndLocalMatrixData D) (x : ℂ × complex_coordinate_condition D.n ℂ) : ℂ × complex_coordinate_condition D.n ℂ := (c.σ x.1, c.h *ᵥ (c.σ ∘ x.2))
def ScaledLaurentMonomialData.G (c : RationalAndLocalMatrixData D) := conjugate_function_germs K.V c.σ c.τ (1, K.cd c.y) (c.s, K.cd c.y')
def ScaledLaurentMonomialData.J (c : RationalAndLocalMatrixData D) (k : ℕ) (f f' : differential_generation_condition D) : Prop := K.G c (K.hat k f) (K.hat k f')
def ScaledLaurentMonomialData.theta_pair_condition (c : RationalAndLocalMatrixData D) {κ : Type} (k : ℕ) (θ θ' : complex_coordinate_condition D.n ℝ → κ → ℂ) : Prop := ∀ i, K.J c k (θ · i) (θ' · i)
def ScaledLaurentMonomialData.lam (c : RationalAndLocalMatrixData D) : ℂ := c.s * (K.A.map star * c.h * (D.e2 (D.co D.y₀ c.y) * K.B.map star).map c.σ).det
variable (D)
def aeval_preserves_congruence (h : transform_compatible D.n ℂ) (y : complex_coordinate_condition D.n ℝ) : complex_coordinate_condition D.n ℝ := Classical.epsilon (N.real_pair_transform_condition D h y)
def exists_homogeneous_block_restriction (h : transform_compatible D.n ℂ) (k : ℕ) (f : differential_generation_condition D) : differential_generation_condition D := fun y => f (aeval_preserves_congruence D h y) / D.automorphy_factor_pow_ne_zero_and_continuous h y ^ k
def analytic_coordinate_value {κ : Type} (g : transform_compatible D.n ℚ) (k : ℕ) (f : complex_coordinate_condition D.n ℝ → κ → ℂ) (y : complex_coordinate_condition D.n ℝ) (i : κ) : ℂ := height_estimate_of_quartic_duplication D (exists_positive_trace_ratio g) k (f · i) y
def intermediate_field_of_polynomial_hypotheses (g : transform_compatible D.n ℚ) : transform_compatible D.n ℂ := (exists_positive_trace_ratio g).map ofReal
def EmbeddingParameters (k : ℕ) (G : complex_coordinate_condition D.n ℝ → transform_compatible D.n ℂ) : Prop := (∀ i j, (G · i j) ∈ D.affine_pullback_mem) ∧ ∀ y ∈ D.X,
  (1 - D.exi_101 y) * G y * D.exi_101 D.y₀ = 0 ∧ ∀ γ ∈ D.norm_kronecker_eq_mul 3, G (arithmeticAction_1 γ y) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) y ^ k • (local_parameter D γ * G y)
def NumberFieldGenerationBounds (S : Set (complex_coordinate_condition D.n ℝ)) : Prop := ∀ x ∈ S, x ∈ D.X ∧ S ∈ 𝓝[D.X] x
def double_block_equiv (α : transform_compatible D.n ℚ) (y : complex_coordinate_condition D.n ℝ) (x : complex_coordinate_condition D.n ℚ) : Prop := rational_transform_condition_1 D α ∧ exists_positive_trace_ratio α *ᵥ y = y ∧ α ∈ Algebra.adjoin ℚ {ad D.L ℚ x}
end
def holds_in_bounded_towers (P : ∀ {D : IsHypersurfacePresentation} (_ : ScaledLaurentMonomialData D) (_ : ℕ) {r : ℕ}, (complex_coordinate_condition D.n ℝ → Fin r → ℂ) → Prop) : Prop :=
  ∀ (D : IsHypersurfacePresentation) K k r θ, AnalyticParametrization (D := D) 3 k θ → @P D K k r θ

def conjugate_germs_of_intertwining_derivative : Prop := uniform_analytic_principle fun {E ι} _ _ V => ∀ σ τ p p', (∃ S : Subring ((E → ℂ) × (E → ℂ)), ∀ a, a ∈ S ↔ conjugate_function_germs V σ τ p p' a.1 a.2) ∧
  (∀ a, conjugate_function_germs V σ τ p p' (fun _ => a) fun _ => σ a) ∧ (∀ F F', conjugate_function_germs V σ τ p p' F F' → (∀ x, conjugate_function_germs V σ τ p p' (exists_monic_division_degree_bound V x F) (exists_monic_division_degree_bound V (τ x) F')) ∧
    (F p ≠ 0 → conjugate_function_germs V σ τ p p' F⁻¹ F'⁻¹) ∧ (∀ G G', F =ᶠ[𝓝 p] G → F' =ᶠ[𝓝 p'] G' → conjugate_function_germs V σ τ p p' G G') ∧
    ((Function.Surjective fun x => V (τ x) p') → F =ᶠ[𝓝 p] 0 → F' =ᶠ[𝓝 p'] 0)) ∧
  (∀ T : Set ((E → ℂ) × (E → ℂ)), (∀ a ∈ T, AnalyticAt ℂ a.1 p ∧ AnalyticAt ℂ a.2 p' ∧ σ (a.1 p) = a.2 p' ∧ ∀ x,
    ∃ b ∈ Subring.closure T, exists_monic_division_degree_bound V x a.1 =ᶠ[𝓝 p] b.1 ∧ exists_monic_division_degree_bound V (τ x) a.2 =ᶠ[𝓝 p'] b.2) → ∀ a ∈ T, conjugate_function_germs V σ τ p p' a.1 a.2) ∧
  ∀ Φ : E → E, AnalyticAt ℂ Φ p → Φ p = p' → (∀ x, ∀ᶠ q in 𝓝 p, fderiv ℂ Φ q (V x q) = V (τ x) (Φ q)) →
    ∀ F, AnalyticAt ℂ F p' → conjugate_function_germs V (.refl ℂ) τ p p' (F ∘ Φ) F
def valuation_tuple_number_field_condition : Prop := uniform_analytic_principle fun {_ ι} _ _ V => ∀ p F, InseparableResidueComparison V p F → ∀ s : Finset ι, ∃ b : Finset ℂ,
  (∀ w, (∀ x ∈ w, x ∈ s) → tendsto_diagonal_of_uniform V w F p ∈ Subring.closure (b : Set ℂ)) ∧ ∀ R : ℝ, ∃ C : ℝ, ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ b, ‖σ z‖ ≤ R) →
    ∀ w, (∀ x ∈ w, x ∈ s) → ‖σ (tendsto_diagonal_of_uniform V w F p)‖ ≤ C ^ (w.length + 1) * w.length.factorial
def monic_division_continuity_condition : Prop := ∀ D, Nonempty (ScaledLaurentMonomialData D)
def arithmetic_dedekind_domain_condition : Prop := ∀ (D : IsHypersurfacePresentation) (K : ScaledLaurentMonomialData D), (∀ x p, AnalyticAt ℂ (K.V x) p) ∧ (∀ p, IsLinearMap ℂ (K.V · p) ∧ ∀ v, K.V (0, K.B *ᵥ v) p = (0, v)) ∧
  (∀ x z p F, AnalyticAt ℂ F p → exists_monic_division_degree_bound K.V x (exists_monic_division_degree_bound K.V z F) p - exists_monic_division_degree_bound K.V z (exists_monic_division_degree_bound K.V x F) p = -exists_monic_division_degree_bound K.V (0, ad D.L ℂ x.2 *ᵥ z.2) F p) ∧
  (∀ k x, ∀ f ∈ D.affine_pullback_mem, K.scaled_product_le k x f ∈ D.affine_pullback_mem) ∧ ∀ y ∈ D.X, (∀ g, D.automorphy_factor_pow_ne_zero_and_continuous g y = (K.A.map star * g * D.e2 (D.co D.y₀ y) * K.B.map star).det) ∧
    ∀ s, (∀ x, D.pm y *ᵥ x = 0 → K.V (0, x) (s, K.cd y) = K.V (-(D.exi_101 y * ad D.L ℂ x).trace, 0) (s, K.cd y)) ∧
    ∀ k f, (s ≠ 0 → (analytic_at_point D f y ↔ AnalyticAt ℂ (K.hat k f) (s, K.cd y))) ∧ (analytic_at_point D f y → ∀ x,
      exists_monic_division_degree_bound K.V x (K.hat k f) =ᶠ[𝓝 (s, K.cd y)] K.hat k ((k * x.1) • f + K.scaled_product_le k x.2 f))
def theta_relations_field_condition : Prop := ∀ (D : IsHypersurfacePresentation) (K : ScaledLaurentMonomialData D) h, N.ProductFieldAutomorphism D h → ∀ y ∈ D.X, ∀ y', N.real_pair_transform_condition D h y y' → aeval_preserves_congruence D h y = y' ∧
  (∀ O ∈ 𝓝[D.X] y', ∀ᶠ a in 𝓝 h ×ˢ 𝓝[D.X] y, N.ProductFieldAutomorphism D a.1 → N.real_pair_transform_condition D a.1 a.2 (aeval_preserves_congruence D a.1 a.2) ∧ aeval_preserves_congruence D a.1 a.2 ∈ O) ∧
  Tendsto (fun a : transform_compatible D.n ℂ × complex_coordinate_condition D.n ℝ => D.automorphy_factor_pow_ne_zero_and_continuous a.1 a.2) (𝓝 h ×ˢ 𝓝[D.X] y) (𝓝 (D.automorphy_factor_pow_ne_zero_and_continuous h y)) ∧
  ∀ k f, analytic_at_point D f y' → analytic_at_point D (exists_homogeneous_block_restriction D h k f) y ∧ ∀ x, K.scaled_product_le k x (exists_homogeneous_block_restriction D h k f) y = exists_homogeneous_block_restriction D h k (K.scaled_product_le k (h *ᵥ x) f) y
def analytic_continuity_condition_9 : Prop := ∀ (D : IsHypersurfacePresentation) (K : ScaledLaurentMonomialData D) (c : RationalAndLocalMatrixData D), K.lam c ≠ 0 ∧ Function.Bijective c.τ ∧
  (∀ x, (D.pm c.y *ᵥ x = 0 ↔ D.pm c.y' *ᵥ (c.τ (0, x)).2 = 0) ∧ (D.pm c.y *ᵥ x = 0 →
    c.σ (D.exi_101 c.y * ad D.L ℂ x).trace = (D.exi_101 c.y' * ad D.L ℂ (c.τ (0, x)).2).trace)) ∧
  (∀ k f f', K.J c k f f' → analytic_at_point D f c.y ∧ analytic_at_point D f' c.y' ∧ c.σ (f c.y) = c.s ^ k * f' c.y' ∧
    (∀ f'', K.J c k f f'' ↔ f' =ᶠ[𝓝[D.X] c.y'] f'') ∧ ∀ l g g' a, K.J c l g g' → K.J c (k + l) (f * g) (f' * g') ∧
      (k = l → K.J c k (a • f + g) (c.σ a • f' + g'))) ∧
  (∀ (κ : Type) k j (θ θ' : complex_coordinate_condition D.n ℝ → κ → ℂ) (P : MvPolynomial κ ℂ), K.theta_pair_condition c k θ θ' → P.IsHomogeneous j →
    K.J c (k * j) (fun y => MvPolynomial.eval (θ y) P) fun y => MvPolynomial.eval (θ' y) (P.map (c.σ : ℂ →+* ℂ))) ∧
  (∀ t ≠ 0, ∃ d : RationalAndLocalMatrixData D, d.σ = c.σ ∧ d.y = c.y ∧ d.y' = c.y' ∧ d.h = c.h ∧ d.s = c.s * t ∧ ∀ k f f', K.J d k f f' ↔ K.J c k f (t ^ k • f')) ∧
  (∃ d : RationalAndLocalMatrixData D, d.σ = c.σ.symm ∧ d.y = c.y' ∧ d.y' = c.y ∧ d.h = c.h⁻¹.map c.σ.symm ∧ c.σ (K.lam d) * K.lam c = 1 ∧
    ∀ k f f', K.J c k f f' ↔ K.J d k f' f) ∧
  (∀ d : RationalAndLocalMatrixData D, d.y = c.y' → ∃ e : RationalAndLocalMatrixData D, e.σ = c.σ.trans d.σ ∧ e.y = c.y ∧ e.y' = d.y' ∧ e.h = d.h * c.h.map d.σ ∧
    e.s = d.σ c.s * d.s ∧ K.lam e = d.σ (K.lam c) * K.lam d ∧ ∀ k f f' f'', K.J c k f f' → K.J d k f' f'' → K.J e k f f'') ∧
  (c.σ = .refl ℂ → N.real_pair_transform_condition D c.h c.y c.y' ∧ ∀ k f f', K.J c k f f' ↔
    analytic_at_point D f' c.y' ∧ f =ᶠ[𝓝[D.X] c.y] K.lam c ^ k • exists_homogeneous_block_restriction D c.h k f') ∧
  ∀ h, N.ProductFieldAutomorphism D h → ∀ y ∈ D.X, ∀ y', N.real_pair_transform_condition D h y y' → ∃ d : RationalAndLocalMatrixData D, d.σ = .refl ℂ ∧ d.y = y ∧ d.y' = y' ∧ d.h = h ∧ K.lam d = 1
def analytic_continuity_condition_6 : Prop := ∀ (D : IsHypersurfacePresentation) e, admissible_transform D e → e * e = e ∧ (∀ x, e.map ofReal * ad D.L ℂ x = ad D.L ℂ (e.map ofReal *ᵥ x) ∧
    ad D.L ℂ x * e.map ofReal = ad D.L ℂ (e.map ofReal *ᵥ x)) ∧
  (∀ c : RationalAndLocalMatrixData D, (∀ i j, c.σ (e i j) = e i j) → c.h * e.map ofReal = e.map ofReal * c.h) ∧ ∀ y ∈ D.X,
    (∀ h h', h * e.map ofReal = h' * e.map ofReal → aeval_preserves_congruence D h y = aeval_preserves_congruence D h' y ∧ D.automorphy_factor_pow_ne_zero_and_continuous h y = D.automorphy_factor_pow_ne_zero_and_continuous h' y) ∧
    ∀ h, N.ProductFieldAutomorphism D h → (∀ᶠ x in 𝓝[D.X] y, N.real_pair_transform_condition D h x x) → h * e.map ofReal = e.map ofReal
def analytic_differentiability_condition_5 : Prop := ∀ (D : IsHypersurfacePresentation) f, (D.DifferentiablePointGerm f ↔ ∀ y ∈ D.X, analytic_at_point D f y) ∧ (∀ y ∈ D.X, analytic_at_point D f y → ContinuousWithinAt f D.X y ∧
    (∀ᶠ x in 𝓝[D.X] y, analytic_at_point D f x) ∧ ∀ g, analytic_at_point D g y → f * g =ᶠ[𝓝[D.X] y] 0 → f =ᶠ[𝓝[D.X] y] 0 ∨ g =ᶠ[𝓝[D.X] y] 0) ∧
  ∀ g S, NumberFieldGenerationBounds D S → IsPreconnected S → (∀ y ∈ S, analytic_at_point D f y ∧ analytic_at_point D g y) → ∀ y ∈ S, f =ᶠ[𝓝[D.X] y] g → Set.EqOn f g S

def etale_solution_power_invariance : Prop := holds_in_bounded_towers fun {D} _ k {r} θ => (∀ j f, (FinitelyGeneratedRelAlgClosedBase D (k * j) f → ∀ g, rational_transform_condition_1 D g → FinitelyGeneratedRelAlgClosedBase D (k * j) (height_estimate_of_quartic_duplication D (exists_positive_trace_ratio g) (k * j) f)) ∧
    ∀ P : Polynomial (MvPolynomial (Fin r) ℂ), P.Monic → D.DifferentiablePointGerm f →
      (∀ s, ∀ x ∈ D.X, (P.map (MvPolynomial.eval (s • θ x))).eval (s ^ j * f x) = 0) → FinitelyGeneratedRelAlgClosedBase D (k * j) f) ∧
  ∀ (ι : Type) [Fintype ι] (j : ι → ℕ) (f : ι → differential_generation_condition D), (∀ i, FinitelyGeneratedRelAlgClosedBase D (k * j i) (f i)) → ∀ y ∈ D.X, ∃ (j₁ : ℕ) (f₁ : differential_generation_condition D)
    (𝒪 : Finset (matrix_transformation_group D.n)) (P : Polynomial (MvPolynomial (Fin r) ℂ)) (Q R : ι → Polynomial (MvPolynomial (Fin r) ℂ)),
    FinitelyGeneratedRelAlgClosedBase D (k * j₁) f₁ ∧ 1 ∈ 𝒪 ∧ (∀ β ∈ 𝒪, β ∈ D.norm_kronecker_eq_mul 3) ∧ Set.InjOn (analytic_on_complex_ball.height_estimate_of_quartic_duplication D · (k * j₁) f₁ y) 𝒪 ∧
    (∀ γ ∈ D.norm_kronecker_eq_mul 3, ∃ β ∈ 𝒪, ∀ x ∈ D.X, analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ (k * j₁) f₁ x = analytic_on_complex_ball.height_estimate_of_quartic_duplication D β (k * j₁) f₁ x ∧
      ∀ i, analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ (k * j i) (f i) x = analytic_on_complex_ball.height_estimate_of_quartic_duplication D β (k * j i) (f i) x) ∧ (∀ i, (R i).Monic) ∧ ∀ s, ∀ x ∈ D.X,
    P.map (MvPolynomial.eval (s • θ x)) = ∏ β ∈ 𝒪, (Polynomial.X - Polynomial.C (s ^ j₁ * analytic_on_complex_ball.height_estimate_of_quartic_duplication D β (k * j₁) f₁ x)) ∧ ∀ i,
      ((R i).map (MvPolynomial.eval (s • θ x))).eval (s ^ j i * f i x) = 0 ∧
      s ^ j i * f i x * (P.derivative.map (MvPolynomial.eval (s • θ x))).eval (s ^ j₁ * f₁ x) =
        ((Q i).map (MvPolynomial.eval (s • θ x))).eval (s ^ j₁ * f₁ x)
def valuative_matrix_condition_2 : Prop := holds_in_bounded_towers fun {D} K k {r} θ => (∃ 𝒢 : Set (ℕ × (complex_coordinate_condition D.n ℝ → transform_compatible D.n ℂ)), 𝒢.Finite ∧ (∀ a ∈ 𝒢, EmbeddingParameters D (k * a.1) a.2) ∧
    ∀ y ∈ D.X, ∃ a ∈ 𝒢, (a.2 y).det ≠ 0) ∧ ∀ m G, EmbeddingParameters D (k * m) G →
  let H := fun j (f : differential_generation_condition D) => ∃ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous j ∧ ∀ y ∈ D.X, f y = MvPolynomial.eval (θ y) P
  H (m * D.n) (fun y => (G y).det) ∧ H (k * m * K.N + 1) (fun y => (K.A.map star * G y * K.B.map star).det ^ k) ∧ ∀ a,
    (∀ i, H (m + 1) fun y => ∑ l, G y l a * K.scaled_product_le k (Pi.single l 1) (θ · i) y) ∧ ∀ i j,
    H (m * (D.n + 1)) (fun y => ((G y).adjugate * of fun i j => ∑ l, G y l a * K.scaled_product_le (k * m) (Pi.single l 1) (G · i j) y) i j) ∧
    H (m * (D.n + 1)) (fun y => ((G y).adjugate * ad D.L ℂ (fun l => G y l a) * G y) i j) ∧
    ∀ m' G', EmbeddingParameters D (k * m') G' → H (m * (D.n - 1) + m') fun y => ((G y).adjugate * G' y) i j
def indexed_substitution_condition : Prop := holds_in_bounded_towers fun {D} K k {_} _ => ∀ y ∈ D.X, ∀ j, (∀ f, FinitelyGeneratedRelAlgClosedBase D (k * j) f → InseparableResidueComparison K.V (1, K.cd y) (K.hat (k * j) f)) ∧
  ∀ G, EmbeddingParameters D (k * j) G → ∀ a b, InseparableResidueComparison K.V (1, K.cd y) (K.hat (k * j) (G · a b))
def admissible_growth : Prop := ∀ (D : IsHypersurfacePresentation) (K : ScaledLaurentMonomialData D) k f, ∀ y ∈ D.X, InseparableResidueComparison K.V (1, K.cd y) (K.hat k f) → (∀ c : RationalAndLocalMatrixData D, c.y = y → ∃ f', K.J c k f f') ∧
  (∃ b : Finset ℂ, ∀ c : RationalAndLocalMatrixData D, c.y = y → c.y' = y → c.h = 1 → c.s = 1 → (∀ z ∈ b, c.σ z = z) → K.J c k f f) ∧
  ∀ c : (ℂ ≃+* ℂ) → RationalAndLocalMatrixData D, (∀ᶠ σ in galois_valuation_estimate, (c σ).σ = σ ∧ (c σ).y = y ∧ (c σ).y' = y ∧ (c σ).s = 1) → Tendsto (fun σ => (c σ).h) galois_valuation_estimate (𝓝 1) →
    ∃ O ∈ 𝓝[D.X] y, ∃ f', (∀ᶠ σ in galois_valuation_estimate, K.J (c σ) k f (f' σ) ∧ ∀ x ∈ O, analytic_at_point D (f' σ) x) ∧ TendstoUniformlyOn f' f galois_valuation_estimate O
def ScaledLaurentMonomialData.projection_inverse_identities {D : IsHypersurfacePresentation} (K : ScaledLaurentMonomialData D) (p : ℂ × (Fin K.N → ℂ)) := D.e2 (K.B *ᵥ p.2) * K.B.map star
def ComplexMatrixHypotheses : Prop := ∀ (D : IsHypersurfacePresentation) (K : ScaledLaurentMonomialData D) (c : RationalAndLocalMatrixData D), let n := fun p => (K.A.map star).map c.σ * c.h⁻¹ * K.projection_inverse_identities p
  (n (c.s, K.cd c.y')).det ≠ 0 ∧ (∀ i a, K.G c (K.projection_inverse_identities · i a) fun p => (c.h⁻¹ * K.projection_inverse_identities p * (n p)⁻¹) i a) ∧
    K.G c Prod.fst fun p => p.1 / ((n p).det * K.lam c)
def local_coordinate_bound_of_large_subset : Prop := holds_in_bounded_towers fun {D} K k {_} θ => ∀ (c : RationalAndLocalMatrixData D) θ' m G (G' : complex_coordinate_condition D.n ℝ → transform_compatible D.n ℂ) S, EmbeddingParameters D (k * m) G → K.theta_pair_condition c k θ θ' →
  (∀ a b, K.J c (k * m) (G · a b) (G' · a b)) → NumberFieldGenerationBounds D S → IsPreconnected S → c.y' ∈ S →
  (∀ x ∈ S, (∀ i, analytic_at_point D (θ' · i) x) ∧ ∀ a b, analytic_at_point D (G' · a b) x) → ∀ x ∈ S,
    (∀ 𝒯, D.Base 3 θ 𝒯 → (∃ T ∈ 𝒯, ∏ i ∈ T, θ' x i ≠ 0) → θ' x ≠ 0 → ∃ y ∈ D.X, HomogeneousEliminationData (θ' x) (c.σ ∘ θ y)) ∧
    ∀ y ∈ D.X, (G' x).det ≠ 0 → HomogeneousEliminationData (θ' x) (c.σ ∘ θ y) → ∃ d : RationalAndLocalMatrixData D, d.σ = c.σ ∧ d.y = y ∧ d.y' = x ∧ K.theta_pair_condition d k θ θ' ∧
      d.h * (G y).map c.σ = d.s ^ (k * m) • (c.h * G' x) ∧ K.lam d ^ k = K.lam c ^ k
def differential_measure_bound_by_function : Prop := holds_in_bounded_towers fun {D} K _ {r} θ => ∀ y ∈ D.X, ∃ I : Fin (K.N + 1) → Fin r,
  Function.Injective (fderiv ℂ (fun p a => K.hat 1 (θ · (I a)) p) (1, K.cd y)) ∧ ∀ i, ∃ (j : ℕ) (P : MvPolynomial (Option (Fin (K.N + 1))) ℂ),
    P.IsHomogeneous j ∧ (∀ x ∈ D.X, MvPolynomial.eval (fun a => θ x (a.elim i I)) P = 0) ∧
      ∃ x ∈ D.X, MvPolynomial.eval (fun a => θ x (a.elim i I)) (MvPolynomial.pderiv none P) ≠ 0
def siegel_family_polynomial_condition : Prop := holds_in_bounded_towers fun {D} K k {_} θ => ∀ e (c d : RationalAndLocalMatrixData D) θ', admissible_transform D e → K.theta_pair_condition c k θ θ' → d.σ = c.σ → d.y' = c.y' → K.theta_pair_condition d k θ θ' →
  K.lam d ^ k = K.lam c ^ k ∧ ∃ β ∈ D.norm_kronecker_eq_mul 3, d.y = arithmeticAction_1 β c.y ∧ c.h * (e.map ofReal).map c.σ = d.h * local_parameter D β * (e.map ofReal).map c.σ ∧
    ∀ j f f', K.J d (k * j) f f' ↔ K.J c (k * j) (analytic_on_complex_ball.height_estimate_of_quartic_duplication D β (k * j) f) f'
def EtaleSolution {D : IsHypersurfacePresentation} (K : ScaledLaurentMonomialData D) (k : ℕ) {r : ℕ} (θ θ' : complex_coordinate_condition D.n ℝ → Fin r → ℂ) (σ : ℂ ≃+* ℂ) (x : complex_coordinate_condition D.n ℝ) (d : RationalAndLocalMatrixData D) : Prop :=
  d.σ = σ ∧ d.y' = x ∧ K.theta_pair_condition d k θ θ'
def compatible_etale_solutions_in_towers : Prop := holds_in_bounded_towers fun {D} K k {_} θ => ∀ (c : RationalAndLocalMatrixData D) θ' S (ι : Type) [Fintype ι] (j : ι → ℕ) (f : ι → differential_generation_condition D), NumberFieldGenerationBounds D S →
  ContractibleSpace S → (∀ x ∈ S, ∃ d, EtaleSolution K k θ θ' c.σ x d) → c.y' ∈ S → K.theta_pair_condition c k θ θ' → (∀ i, FinitelyGeneratedRelAlgClosedBase D (k * j i) (f i)) →
  ∃ f' : ι → differential_generation_condition D, (∀ i, K.J c (k * j i) (f i) (f' i)) ∧ ∀ x ∈ S, ∃ d, EtaleSolution K k θ θ' c.σ x d ∧ ∀ i, K.J d (k * j i) (f i) (f' i)
def analytic_continuation_hypothesis : Prop := holds_in_bounded_towers fun {D} K k {_} θ => ∀ σ θ', (∀ x ∈ D.X, ∃ d, EtaleSolution K k θ θ' σ x d) → ∀ x d x' d',
  EtaleSolution K k θ θ' σ x d → EtaleSolution K k θ θ' σ x' d' → K.lam d ^ k = K.lam d' ^ k

end finite_scale_index.analytic_matrix_data
