import P.ExistsRingMapsWithNilpotentImages_M75305
import P.GradedFractionGenerators_M58596
import P.MatrixBoundsOfEntrywiseApprox_M26085
import P.ExistsUniformTraceBound_M45529

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.weight_submonoid
open Matrix Complex MvPolynomial finite_scale_index.IsHypersurfacePresentation finite_scale_index.H
open SiegelGeometry.scalar_extension_condition_1 (polynomial_valuation_bound_3 eval_int_mv_polynomial)
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
open finite_scale_index.holds_after_finite_extension.AnalyticContinuation_1 (eval_sum_elim_eq_algebra_map_mul)
open finite_scale_index.analytic_on_complex_ball.P (intertwining_condition)
open finite_scale_index.N (PolynomialExpressionBound)
open finite_scale_index.fib_100 (exists_auxiliary_polynomial_degree_bound centralizes_rational_vector)

structure PointedDifferentialAlgebra (A : Type) [CommRing A] [Algebra ℂ A] (N : ℕ) where
  d : Fin N → Derivation ℂ A A
  ev : A →ₐ[ℂ] ℂ
namespace PointedDifferentialAlgebra
variable {A : Type} [CommRing A] [Algebra ℂ A] {N : ℕ} (R : PointedDifferentialAlgebra A N)
def exists_glued_residue_data : List (Fin N) → A → ℂ
  | [], f => R.ev f
  | a :: w, f => exists_glued_residue_data w (R.d a f)
def exists_nonsingular_derivative_matrix {ι : Type} (G : ι → A) (M : ℕ) : Set ℂ := {z | ∃ t w, w.length ≤ M ∧ z = R.exists_glued_residue_data w (G t)}
def Flat (M : ℕ) (f : A) : Prop := ∀ w, w.length ≤ M → R.exists_glued_residue_data w f = 0
def wei_130 (f : Fin (N + 1) → A) : Matrix (Fin (N + 1)) (Fin (N + 1)) A := of fun i => Fin.cons (f i) fun p => R.d p (f i)
def Loc : Prop := ∀ a, R.ev a ≠ 0 → IsUnit a
def Sub (ψ : A →ₐ[ℂ] A) (T : transform_compatible N ℂ) : Prop := ∀ x, R.ev (ψ x) = R.ev x ∧ ∀ a, R.d a (ψ x) = ∑ b, T b a • ψ (R.d b x)
end PointedDifferentialAlgebra
def padic_representation_condition (P : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (N : ℕ), PointedDifferentialAlgebra A N → Prop) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℂ A] (N : ℕ) (R : PointedDifferentialAlgebra A N), P A N R
abbrev is_dependent_over_set (z : ℂ) : Prop := IsAlgebraic ℚ z
def coefficient_condition_2 {σ S : Type} [CommRing S] (j : ℕ) (p : Polynomial (MvPolynomial σ S)) : Prop :=
  ∀ e, (p.coeff e).IsHomogeneous (j * (p.natDegree - e))

def polynomial_valuation_condition_23 : Prop := padic_representation_condition fun A _ _ N R => ∀ (ι : Type) [Fintype ι] (n : ℕ) (G : ι → A) (b b' : Fin n → ι) (P : MvPolynomial ι ℂ)
  (Q : ι → Fin n → MvPolynomial ι ℂ) (l : ℂ) (Λ : Fin N → ℂ), (∀ ν, is_dependent_over_set (P.coeff ν) ∧ ∀ t r, is_dependent_over_set ((Q t r).coeff ν)) → is_dependent_over_set l →
  (∀ a, is_dependent_over_set (Λ a) ∧ ∀ r, is_dependent_over_set (R.exists_glued_residue_data [a] (G (b r)))) → (∀ t, is_dependent_over_set (R.ev (G t))) → R.ev (aeval G P) = 1 →
  (∀ a t, aeval G P * R.d a (G t) = ∑ r, aeval G (Q t r) * R.d a (G (b r))) →
  (∀ w r, R.exists_glued_residue_data w (G (b' r)) = l * (w.map Λ).prod * R.exists_glued_residue_data w (G (b r))) →
  (∀ w : List (Fin N), 2 ≤ w.length →
    ((l * (w.map Λ).prod) • (1 : transform_compatible n ℂ) - of fun r s => R.ev (aeval G (Q (b' r) s))).det ≠ 0) →
  ∃ (K : Equ_100) (c : ℕ), FiniteDimensional ℚ K ∧ ∀ M, PolynomialExpressionBound K (R.exists_nonsingular_derivative_matrix G M) (2 ^ (M + 2) ^ c)
def homogeneous_vanishing_of_flatness : Prop := padic_representation_condition fun A _ _ N R => IsDomain A → R.Loc → ∀ (κ : Type) [Fintype κ] (φ : κ → A) (I : Fin (N + 1) → κ),
  R.ev (R.wei_130 (φ ∘ I)).det ≠ 0 → (∀ a, ∃ (e : ℕ) (P : MvPolynomial (Option (Fin (N + 1))) ℂ), P ≠ 0 ∧ P.IsHomogeneous e ∧
    aeval (fun o : Option _ => φ (o.elim a I)) P = 0) →
  ∃ c : ℕ, ∀ e (P : MvPolynomial κ ℂ), P.IsHomogeneous e → R.Flat (c * e) (aeval φ P) → aeval φ P = 0
def bounded_integral_flat_relation : Prop := ∀ (K : Equ_100) (r : ℕ), FiniteDimensional ℚ K → ∃ c : ℕ, padic_representation_condition fun A _ _ _ R => ∀ (ι : Type) (t : Fin r → A) (f : ι → A)
  (j d M H : ℕ) (p : Polynomial (MvPolynomial (Fin r) ℂ)), PolynomialExpressionBound K (R.exists_nonsingular_derivative_matrix t M ∪ R.exists_nonsingular_derivative_matrix f M) (2 ^ H) → p.Monic → p.natDegree ≤ d →
  coefficient_condition_2 j p → (∀ a, p.eval₂ (aeval t).toRingHom (f a) = 0) → ∃ (n : ℕ) (p' : Polynomial (MvPolynomial (Fin r) ℤ)), 0 < n ∧
    polynomial_valuation_bound_3 p' ((M + H + j + d + 2) ^ c) ∧ p'.natDegree ≤ c * d ∧ coefficient_condition_2 j p' ∧
    ∀ a, R.Flat M (p'.eval₂ (eval₂Hom (Int.castRingHom A) t) (n * f a))
def coefficient_valuation_condition : Prop := ∀ (K : Equ_100) (N k : ℕ), ∃ c : ℕ, ∀ (A : Type) [CommRing A] [Algebra ℂ A] (R : PointedDifferentialAlgebra A N) (κ ι : Type) (φ : κ → A)
  (ψ : ι → A →ₐ[ℂ] A) (T : ι → transform_compatible N ℂ) (z : ℂ) (M H : ℕ), (∀ g, R.Sub (ψ g) (T g)) →
  PolynomialExpressionBound K (R.exists_nonsingular_derivative_matrix φ (M + 1) ∪ {x | x = z ∨ ∃ g a b, x = T g a b}) (2 ^ H) →
  PolynomialExpressionBound K (R.exists_nonsingular_derivative_matrix φ M ∪ R.exists_nonsingular_derivative_matrix (fun p : ι × (Fin (N + 1) → κ) × Fin (N + 1) × κ => z •
    ((R.wei_130 (Function.update (φ ∘ p.2.1) p.2.2.1 ((T p.1).det ^ k • ψ p.1 (φ p.2.2.2)))).det * (R.wei_130 (φ ∘ p.2.1)).det ^ (k - 1))) M)
      (2 ^ (M + H + 2) ^ c)
def prime_ideal_condition_9 : Prop := ∀ (N : ℕ) (J W : transform_compatible (N + 1) ℂ) (T : transform_compatible N ℂ), (∀ i j, is_dependent_over_set (J i j)) → (∀ i, is_dependent_over_set (W i 0)) → W.det ≠ 0 →
  J * W = W * eval_sum_elim_eq_algebra_map_mul 1 0 T → ⨆ μ, Module.End.eigenspace T.mulVecLin μ = ⊤ → (T - 1).det ≠ 0 →
  ∃ (P : transform_compatible N ℂ) (Λ : Fin N → ℂ), P.det ≠ 0 ∧ T * P = P * diagonal Λ ∧ (∀ a, is_dependent_over_set (Λ a)) ∧ ∀ i j, is_dependent_over_set ((W * eval_sum_elim_eq_algebra_map_mul 1 0 P) i j)

abbrev intermediate_field_of_polynomial_hypotheses {n : ℕ} (α : transform_compatible n ℚ) : transform_compatible n ℂ := α.map Rat.cast
def DomainScaleBound (D : IsHypersurfacePresentation) (q : ℕ) (α : transform_compatible D.n ℚ) : Prop := BoundedPolynomialData D q α ∧ BoundedPolynomialData D q α⁻¹ ∧ ∀ a, (∀ x ∈ D.X, centralizes_rational_vector D x a) → α *ᵥ a = a
def complexity_derivative_condition : Prop := ∀ (D : IsHypersurfacePresentation) y, D.complex_matrix_function_condition y → (∀ i j, is_dependent_over_set (D.exi_101 y i j)) ∧ ∀ N₀ : ℕ, 0 < N₀ → ∃ c : ℕ, ∀ Z N : ℕ, 2 ≤ Z → 0 < N → N ≤ 2 ^ Z →
  ∃ (l q : ℕ) (O : ValuationSubring ℂ), l.Prime ∧ Z < l ∧ ¬ l ∣ N ∧ l ∣ q ∧ 0 < q ∧ q ≤ Z ^ c ∧ O.valuation (l : ℂ) < 1 ∧
    O.valuation (N₀ : ℂ) = 1 ∧ ∀ σ : ℂ ≃+* ℂ, ∃ g, DomainScaleBound D q g ∧ aeval_preserves_congruence D g y = y ∧ ∀ i j,
      O.valuation ((intermediate_field_of_polynomial_hypotheses g * (D.exi_101 y).map σ : transform_compatible D.n ℂ) i j) < 1 ∧ ((1 - (D.exi_101 y).map σ) * intermediate_field_of_polynomial_hypotheses g⁻¹ : transform_compatible D.n ℂ) i j ∈ O
def valued_polynomial_hypothesis : Prop := ∀ (D : IsHypersurfacePresentation) y, D.complex_matrix_function_condition y → ∃ g, D.OrderedFamilyIso D g ∧ aeval_preserves_congruence D g y = y ∧ ⨆ μ, Module.End.eigenspace (intermediate_field_of_polynomial_hypotheses g).mulVecLin μ = ⊤ ∧
  ∃ (O : ValuationSubring ℂ) (γ : O.ValueGroup), 1 < γ ∧ ∀ v μ, v ≠ 0 → D.pm y *ᵥ v = v → intermediate_field_of_polynomial_hypotheses g *ᵥ v = μ • v → O.valuation μ = γ

def analytic_parameter_condition_3 : Prop := ∀ (D : IsHypersurfacePresentation) (q : ℕ), 0 < q → ∃ T : Finset (transform_compatible D.n ℚ), T.card ≤ (3 * q ^ 3) ^ D.n ^ 2 ∧ (∀ t ∈ T, DomainScaleBound D q t) ∧
  ∀ α, DomainScaleBound D q α → (∃ t ∈ T, ∃ δ ∈ D.norm_kronecker_eq_mul 3, α = inv_height_bound_iff_mul_mem δ * t) ∧ ∀ γ ∈ D.norm_kronecker_eq_mul 3, DomainScaleBound D q (α * inv_height_bound_iff_mul_mem γ)
def multivariate_polynomial_valuation_condition : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) σ x x' u y y' v α β q, C.GaloisLevelCompatibility σ x x' u → C.GaloisLevelCompatibility σ y y' v → ScaledFiltrationCompatibility u v α β → D.OrderedFamilyIso D β →
  DomainScaleBound D q α → DomainScaleBound D q β
variable {D : IsHypersurfacePresentation}
structure RationalMatrixFamilyBounds (C : D.LevelIndexedCoordinateFamily) (ζ : ℂ) (l q j Y : ℕ) (𝒜 : Set (transform_compatible D.n ℚ)) {m : ℕ} (b : transform_compatible D.n ℚ → Fin m → complex_coordinate_condition D.n ℝ → ℂ) : Prop where
  exists_monic_division_degree_bound : 0 < q ∧ l ∣ q ∧ (3 * q ^ 3) ^ D.n ^ 2 ≤ Y
  den : ∀ α ∈ 𝒜, DomainScaleBound D q α ∧ ∀ a, b α a ∈ D.affine_pullback_mem
  eventually_analytic_orbit_relation : ∀ α ∈ 𝒜, ∀ γ ∈ D.norm_kronecker_eq_mul 3, α * inv_height_bound_iff_mul_mem γ ∈ 𝒜 ∧ ∀ a, ∀ x ∈ D.X, b (inv_height_bound_iff_mul_mem γ * α) a x = b α a x ∧
    ∀ i, b α a (arithmeticAction_1 γ x) * C.θ 3 x i ^ j = b (α * inv_height_bound_iff_mul_mem γ) a x * C.θ 3 (arithmeticAction_1 γ x) i ^ j
  exists_independent_descent : ∀ σ x x' u, σ ζ = ζ → C.GaloisLevelCompatibility σ x x' u → ∀ α ∈ 𝒜, ∃ β ∈ 𝒜, (∃ y y' v, C.GaloisLevelCompatibility σ y y' v ∧ ScaledFiltrationCompatibility u v α β) ∧
    ∀ i a, σ (b α a x / C.θ 3 x i ^ j) = b β a x' / C.θ 3 x' i ^ j
  small : ∃ p, polynomial_valuation_bound_3 p Y ∧ ∀ α ∈ 𝒜, ∀ i, ∀ x ∈ D.X, C.θ 3 x i ≠ 0 → ∀ a,
    p.eval₂ (eval_int_mv_polynomial (SiegelGeometry.F.exists_intermediate_field_with_indep_generators (C.θ 3) i x)) (b α a x / C.θ 3 x i ^ j) = 0
  sep : ∀ α ∈ 𝒜, ∀ β ∈ 𝒜, ∀ x ∈ D.X, (∀ a, b α a x = b β a x) → ∃ δ ∈ D.norm_kronecker_eq_mul 3, β = inv_height_bound_iff_mul_mem δ * α
  core : ∀ w : transform_compatible D.n ℤ, IsCoprime w.det q → (∀ a, ConjugatePeriodLattice q (w * ad D.L ℤ a) (ad D.L ℤ (w *ᵥ a) * w)) →
    (∀ a, (∀ x ∈ D.X, centralizes_rational_vector D x (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a)) → ∀ i, (q : ℤ) ∣ (w *ᵥ a - a) i) → (∀ α ∈ 𝒜, ∃ s, α * differential_coefficient_eval w = differential_coefficient_eval s * α) → ConjugatePeriodLattice l w 1
def coefficient_valuation_condition_3 : Prop := ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) ζ l q j Y 𝒜 m (b : _ → Fin m → _), RationalMatrixFamilyBounds C ζ l q j Y 𝒜 b → Nonempty (iterated_ratio_closure C ζ m l Y)

def sq_le_sum_norm_pow_sq (α : transform_compatible D.n ℚ) (k : ℕ) (f : complex_coordinate_condition D.n ℝ → ℂ) (x : complex_coordinate_condition D.n ℝ) : ℂ := f (aeval_preserves_congruence D α x) / D.automorphy_factor_pow_ne_zero_and_continuous (intermediate_field_of_polynomial_hypotheses α) x ^ k
def evaluation_valuation_condition : Prop := ∀ (D : IsHypersurfacePresentation) (c : HomogeneousConePresentation D), ∀ y ∈ D.X, ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (R : PointedDifferentialAlgebra A c.N) (τ : intertwining_condition D →ₐ[ℂ] A)
  (e : A) (B : Matrix (Fin D.n) (Fin c.N) ℂ) (G : Matrix (Fin c.N) (Fin D.n) ℂ), IsDomain A ∧ R.Loc ∧ G * B = 1 ∧ B * G = D.pm y ∧
  R.ev e ≠ 0 ∧ (∀ f, R.ev (τ f) = f.1 y ∧ (τ f = 0 ↔ ∀ x ∈ D.X, f.1 x = 0)) ∧
  (∀ k (f : Fin (c.N + 1) → intertwining_condition D) (w : intertwining_condition D), w.1 = exists_auxiliary_polynomial_degree_bound c (fun i => (f i).1) →
    e ^ ((c.N + 1) * k + 1) * τ w = (R.wei_130 fun i => e ^ k * τ (f i)).det) ∧
  ∀ g, D.OrderedFamilyIso D g → aeval_preserves_congruence D g y = y → ∃ ψ, R.Sub ψ (G * intermediate_field_of_polynomial_hypotheses g * B) ∧
    ∀ k (f f' : intertwining_condition D), f'.1 = sq_le_sum_norm_pow_sq g k f.1 → e ^ k * τ f' = (G * intermediate_field_of_polynomial_hypotheses g * B).det ^ k • ψ (e ^ k * τ f)
def substitution_intermediate_valuation_condition : Prop := ∀ (D : IsHypersurfacePresentation) (M k j : ℕ) (κ : Type) (θ : complex_coordinate_condition D.n ℝ → κ → ℂ) (S : Finset (D.X → ℂ)), RationalBoxApproximation.DifferentialHeightData D M θ k →
  (∀ f ∈ S, ∃ F ∈ D.affine_pullback_mem, f = D.X.restrict F ∧ ∀ γ ∈ D.norm_kronecker_eq_mul M, D.X.restrict (analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ (k * j) F) ∈ S) →
  ∃ p : Polynomial (MvPolynomial κ ℂ), p.Monic ∧ p.natDegree = S.card ∧ coefficient_condition_2 j p ∧
    ∀ (x : D.X) (Y : ℂ), p.eval₂ (eval (θ x)) Y = ∏ f ∈ S, (Y - f x)
section
variable (C : D.LevelIndexedCoordinateFamily) (c : HomogeneousConePresentation D) (k : ℕ)
abbrev FiniteRelationWitnesses := (Fin (c.N + 1) → Fin (C.r 3)) × Fin (c.N + 1) × Fin (C.r 3)
def exists_rational_intertwiner_of_weight_vanishing (i : Fin (C.r 3)) (x : complex_coordinate_condition D.n ℝ) : ℂ := C.θ 3 x i
def map_polynomial_family_comp (α : transform_compatible D.n ℚ) (a : FiniteRelationWitnesses C c) (x : complex_coordinate_condition D.n ℝ) : ℂ :=
  exists_auxiliary_polynomial_degree_bound c (Function.update (exists_rational_intertwiner_of_weight_vanishing C ∘ a.1) a.2.1 (sq_le_sum_norm_pow_sq α k (exists_rational_intertwiner_of_weight_vanishing C a.2.2))) x * exists_auxiliary_polynomial_degree_bound c (exists_rational_intertwiner_of_weight_vanishing C ∘ a.1) x ^ (k - 1)
def chart_arithmetic_condition (ζ z : ℂ) : Prop := complex_valuation_condition C ζ ∧ z ≠ 0 ∧ ∀ σ u α β M, σ ζ = ζ → D.OrderedFamilyIso D α → D.OrderedFamilyIso D β → 0 < M →
  (∀ x x', C.conjugate_orbit_condition σ u M x x' → ∃ v, C.GaloisLevelCompatibility σ (aeval_preserves_congruence D α x) (aeval_preserves_congruence D β x') v) → ∀ x x', C.conjugate_orbit_condition σ u M x x' → ∃ s : ℂ, s ≠ 0 ∧
    (∀ i, exists_rational_intertwiner_of_weight_vanishing C i x' = s * σ (exists_rational_intertwiner_of_weight_vanishing C i x) ∧ sq_le_sum_norm_pow_sq β k (exists_rational_intertwiner_of_weight_vanishing C i) x' = s * σ (sq_le_sum_norm_pow_sq α k (exists_rational_intertwiner_of_weight_vanishing C i) x)) ∧
    ∀ a, z * map_polynomial_family_comp C c k β a x' = s ^ ((c.N + 1) * k + 1) * σ (z * map_polynomial_family_comp C c k α a x)
end
def graded_presentation_condition (P : ∀ (D : IsHypersurfacePresentation) (_ : D.LevelIndexedCoordinateFamily) (_ : HomogeneousConePresentation D), ℕ → Prop) : Prop := ∀ D C c k, RationalBoxApproximation.DifferentialHeightData D 3 (C.θ 3) k → P D C c k
def hypersurface_data : Prop := graded_presentation_condition fun _ C c k => ∃ ζ z, chart_arithmetic_condition C c k ζ z
def entries_mem_product_coordinate_model : Prop := graded_presentation_condition fun D C c k => ∀ α, D.OrderedFamilyIso D α → ∀ a, map_polynomial_family_comp C c k α a ∈ D.affine_pullback_mem ∧ ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∀ x ∈ D.X,
  map_polynomial_family_comp C c k (inv_height_bound_iff_mul_mem γ * α) a x = map_polynomial_family_comp C c k α a x ∧ map_polynomial_family_comp C c k (α * inv_height_bound_iff_mul_mem γ) a x = analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ (k * ((c.N + 1) * k + 1)) (map_polynomial_family_comp C c k α a) x
def integer_polynomial_root_and_separation_bounds : Prop := graded_presentation_condition fun D C c k => ∀ q α β, DomainScaleBound D q α → DomainScaleBound D q β → ∀ x ∈ D.X, (∀ a, map_polynomial_family_comp C c k α a x = map_polynomial_family_comp C c k β a x) →
  ∃ δ ∈ D.norm_kronecker_eq_mul 3, β = inv_height_bound_iff_mul_mem δ * α
def mv_polynomial_valuation_condition : Prop := graded_presentation_condition fun D C c k => ∀ ζ z y, chart_arithmetic_condition C c k ζ z → D.complex_matrix_function_condition y → ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (R : PointedDifferentialAlgebra A c.N)
  (τ : intertwining_condition D →ₐ[ℂ] A) (e : A) (K : Equ_100) (c₀ : ℕ) (t : Fin (C.r 3) → intertwining_condition D), IsDomain A ∧ R.Loc ∧ e ≠ 0 ∧ FiniteDimensional ℚ K ∧
  (∀ f, τ f = 0 ↔ ∀ x ∈ D.X, f.1 x = 0) ∧ (∀ i, (t i).1 = exists_rational_intertwiner_of_weight_vanishing C i) ∧ (∃ I, R.ev (R.wei_130 ((fun i => e * τ (t i)) ∘ I)).det ≠ 0) ∧
  ∀ q M, 0 < q → PolynomialExpressionBound K (R.exists_nonsingular_derivative_matrix (fun i => e * τ (t i)) M ∪ R.exists_nonsingular_derivative_matrix (fun f : {f : intertwining_condition D // ∃ g a, BoundedPolynomialData D q g ∧ aeval_preserves_congruence D g y = y ∧
    f.1 = z • map_polynomial_family_comp C c k g a} => e ^ ((c.N + 1) * k + 1) * τ f.1) M) (2 ^ (M + q + 2) ^ c₀)
def number_field_absolute_value_condition_17 : Prop := graded_presentation_condition fun D C c k => ∀ ζ z y, chart_arithmetic_condition C c k ζ z → D.complex_matrix_function_condition y → ∃ c₀ : ℕ, ∀ q, 0 < q → ∃ (n : ℕ) (p : Polynomial _), 0 < n ∧
  polynomial_valuation_bound_3 p ((q + 2) ^ c₀) ∧ coefficient_condition_2 ((c.N + 1) * k + 1) p ∧ ∀ g, DomainScaleBound D q g → aeval_preserves_congruence D g y = y → ∀ a, ∀ x ∈ D.X,
    p.eval₂ (eval_int_mv_polynomial (C.θ 3 x)) (n * (z * map_polynomial_family_comp C c k g a x)) = 0
def valuation_polynomial_condition : Prop := N.analytic_matrix_condition_17 → F.CanonicalHeights_1 → F.lie_trace_nondegeneracy → F.differentiability_continuity_condition_3 → analytic_on_complex_ball.analytic_matrix_hypothesis → analytic_on_complex_ball.smooth_continuity_condition_2 → homogeneous_vanishing_of_flatness → bounded_integral_flat_relation → analytic_parameter_condition_3 → substitution_intermediate_valuation_condition → entries_mem_product_coordinate_model → mv_polynomial_valuation_condition → number_field_absolute_value_condition_17
def stabilizer_lift_compatibility_of_local_data : Prop := F.CanonicalHeights_1 → F.polynomial_continuity_condition_4 → holds_after_finite_extension.differential_continuity_condition_36 → analytic_on_complex_ball.smooth_continuity_condition_2 → fib_100.integer_exponent_data → fib_100.joint_weight_filtration → fib_100.siegel_uniformization_of_galois_compatibility → bounded_hypersurface_condition_2 → complexity_derivative_condition → analytic_parameter_condition_3 → multivariate_polynomial_valuation_condition → coefficient_valuation_condition_3 → hypersurface_data → entries_mem_product_coordinate_model → integer_polynomial_root_and_separation_bounds → number_field_absolute_value_condition_17 →
  ∀ S, even_theta_root_of_unity_witnesses S
end finite_scale_index.weight_submonoid
