import P.ComputableRingEnumeration_M81157

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.valuation_polynomial_data_1
open Matrix MvPolynomial
open scoped Classical

abbrev Alg_100 := algebraicClosure ℚ ℂ
def SurjectiveParabolicLieEndomorphism {X : Type} [MulAction ℂˣ X] (j : ℕ) (f : X → ℂ) : Prop := ∀ (s : ℂˣ) x, f (s • x) = s.1 ^ j * f x
structure CompatibleLevelOperators where
  X : Type
  [sc : MulAction ℂˣ X]
  R : Type
  [ring : CommRing R]
  [dom : IsDomain R]
  [alg : Algebra Alg_100 R]
  [isi_100 : IsIntegrallyClosed R]
  ev : X → R →ₐ[Alg_100] ℂ
  transfer_invariant_valuation_predicate : ∀ f : R, ∃ (N : ℕ) (g : ℕ → R), (∀ j, SurjectiveParabolicLieEndomorphism j (ev · (g j))) ∧ f = ∑ j ∈ Finset.range N, g j
  ind : ∀ s : Set R, LinearIndepOn Alg_100 id s → LinearIndepOn ℂ (fun f x => ev x f) s
  Ω : Type
  [exists_bounded_conjugate_fields : Field Ω]
  [h_arg_11166 : Algebra R Ω]
  [exists_valuation_extension_adjoin : IsFractionRing R Ω]
  F : Type
  [arithmetic_parameter_bound_3 : Field F]
  φ : F →+* Ω
  mem_range_iff_exists_quotient : ∀ a, a ∈ φ.range ↔ ∃ (j : ℕ) (f g : R), SurjectiveParabolicLieEndomorphism j (ev · f) ∧ SurjectiveParabolicLieEndomorphism j (ev · g) ∧ a = algebraMap R Ω f / algebraMap R Ω g
  G : Type
  [grp : Group G]
  [act : MulAction G X]
  adjoint_commutator_estimate : ∀ (g : G) (s : ℂˣ) (x : X), g • s • x = s • g • x
  ρ : G →* (R ≃ₐ[Alg_100] R)
  eval_smul_transform : ∀ g f x, ev (g • x) (ρ g f) = ev x f
  Op : Set (Subgroup G)
  up : ∀ A ∈ Op, (∀ B, A ≤ B → B ∈ Op) ∧ (∀ B ∈ Op, A ⊓ B ∈ Op) ∧ ∀ g, A.map (MulAut.conj g).toMonoidHom ∈ Op
  exists_finite_valuation_neighborhood : ∀ f, ∃ A ∈ Op, ∀ g ∈ A, ρ g f = f
  n : ℕ
  k : ℕ
  kpos : 0 < k
  d : Module.Basis (Fin n) F (Derivation ℤ F F)
  ν : R
  denominator_ne_zero_and_spec : ν ≠ 0 ∧ SurjectiveParabolicLieEndomorphism 1 (ev · ν)
  h : Fˣ
attribute [instance] CompatibleLevelOperators.sc CompatibleLevelOperators.ring CompatibleLevelOperators.dom CompatibleLevelOperators.alg CompatibleLevelOperators.isi_100 CompatibleLevelOperators.exists_bounded_conjugate_fields CompatibleLevelOperators.h_arg_11166 CompatibleLevelOperators.exists_valuation_extension_adjoin CompatibleLevelOperators.arithmetic_parameter_bound_3 CompatibleLevelOperators.grp CompatibleLevelOperators.act
namespace CompatibleLevelOperators
variable (T : CompatibleLevelOperators)
abbrev ι : T.R →+* T.Ω := algebraMap _ _
abbrev ideal_tuple_condition (j : ℕ) (f : T.R) : Prop := SurjectiveParabolicLieEndomorphism j (T.ev · f)
def compact_chart_density_gluing (t : Fin T.n → T.F) : T.Ω := T.ι T.ν * T.φ (T.h * (Matrix.of fun a b => T.d a (t b)).det ^ T.k)
def ext (Φ : T.R ≃+* T.R) : T.Ω ≃+* T.Ω := IsFractionRing.ringEquivOfRingEquiv Φ
def compatible_automorphisms (σ : ℂ ≃+* ℂ) (Φ : T.R ≃+* T.R) : Prop := (∀ (a : Alg_100) x, T.ev x (Φ (algebraMap Alg_100 _ a)) = σ a) ∧
  (∀ j f, T.ideal_tuple_condition j f → T.ideal_tuple_condition j (Φ f)) ∧ ∀ t t' : Fin T.n → T.F, (∀ b, T.φ (t' b) = T.ext Φ (T.φ (t b))) → T.compact_chart_density_gluing t' = T.ext Φ (T.compact_chart_density_gluing t)
def measure_compatibility : Prop := ∀ g, T.compatible_automorphisms (.refl ℂ) (T.ρ g).toRingEquiv
def exists_base_coordinates_of_galois_stable_line (A : Subgroup T.G) : Set T.R := {f | ∀ g ∈ A, T.ρ g f = f}
def orbit_approximation (σ : ℂ ≃+* ℂ) (Φ : T.R ≃+* T.R) (A : Subgroup T.G) (x x' : T.X) : Prop := ∀ f ∈ T.exists_base_coordinates_of_galois_stable_line A, T.ev x' (Φ f) = σ (T.ev x f)
def DifferentialTaylorMap (x : T.X) (t₀ : T.R) (t : Fin T.n → T.R) (τ : T.R →ₐ[Alg_100] MvPowerSeries (Fin T.n) ℂ) : Prop :=
  (∀ f, MvPowerSeries.constantCoeff (τ f) = T.ev x f) ∧ τ t₀ = .C (T.ev x t₀) ∧ ∀ b, τ (t b) = .C (T.ev x (t b)) + .X b
structure PadicComplexRealization where
  κ : Type
  [fin : Fintype κ]
  z : κ → T.R
  map_zeta_ratio_inv_action : ∀ i, T.ideal_tuple_condition 1 (z i)
  Γ : Subgroup T.G
  op : Γ ∈ T.Op ∧ ∀ A ∈ T.Op, A.relIndex Γ ≠ 0
  full : ∀ f, f ∈ T.exists_base_coordinates_of_galois_stable_line Γ ↔ f ∈ Algebra.adjoin Alg_100 (Set.range z)
  free : ∀ g ∈ Γ, ∀ (x : T.X) (s : ℂˣ), g • x = s • x → g = 1
  sep : ∀ A ∈ T.Op, A ≤ Γ → ∀ x x', T.orbit_approximation (.refl ℂ) (.refl _) A x x' → ∃ g ∈ A, x' = g • x
  e : ℕ
  χ : Finset (κ →₀ ℕ)
  common_positive_degree : 0 < e ∧ ∀ c ∈ χ, c.degree = e
  homogeneous_system_of_integral_extension : ∀ w : κ → ℂ, (∃ x, w = fun i => T.ev x (z i)) ↔ (∃ c ∈ χ, ∀ i ∈ c.support, w i ≠ 0) ∧
    ∀ P : MvPolynomial κ Alg_100, aeval z P = 0 → aeval w P = 0
  J : (Fin (T.n + 1) → κ) → T.R
  jac : ∀ I (t : Fin T.n → T.F), (∀ b, T.φ (t b) = T.ι (z (I b.succ)) / T.ι (z (I 0))) →
    T.ι (J I) = T.ι (z (I 0)) ^ (T.k * (T.n + 1)) * T.compact_chart_density_gluing t
  lift_period_matrix : ∀ I, J I ∈ T.exists_base_coordinates_of_galois_stable_line Γ
  scalar_eq_zero_of_tangent_relation : ∀ x, ∃ I, T.ev x (z (I 0) * J I) ≠ 0 ∧ ∃! τ, T.DifferentialTaylorMap x (z (I 0)) (fun b => z (I b.succ)) τ
attribute [instance] PadicComplexRealization.fin
variable {T} (m : T.PadicComplexRealization) (V : ValuationSubring ℂ) (K : IntermediateField ℚ ℂ)
def PadicComplexRealization.compare_compatible_matrix_images (c : m.κ →₀ ℕ) : T.R := c.prod fun i j => m.z i ^ j
def algebraic_relation_of_cofinite_specializations (T : CompatibleLevelOperators) (V : ValuationSubring ℂ) (K : IntermediateField ℚ ℂ) : Subring T.R :=
  ((V.toSubring ⊓ K.toSubalgebra.toSubring).comap (algebraMap Alg_100 ℂ)).map (algebraMap Alg_100 T.R)
def PadicComplexRealization.A : Subring T.R := .closure ((T.algebraic_relation_of_cofinite_specializations V K : Set T.R) ∪ Set.range m.z)
def PadicComplexRealization.theta_family_condition : Prop := ∀ i, ∃ (N : ℕ) (a : (m.κ →₀ ℕ) → m.A V ⊤), m.z i ^ N = ∑ c ∈ m.χ, (a c).1 * m.compare_compatible_matrix_images c
def PadicComplexRealization.map_aeval_eq_zero_of_ker_le : Ideal (m.A V K) := .span {a | ∃ b : Alg_100, V.valuation (b : ℂ) < 1 ∧ a.1 = algebraMap Alg_100 T.R b}
def PadicComplexRealization.B (A : Subgroup T.G) : Subring T.R := .closure {f | f ∈ T.exists_base_coordinates_of_galois_stable_line A ∧ IsIntegral (m.A V ⊤) f}
def PadicComplexRealization.WittCoordinateLift (x : T.X) : Prop := (∀ i, T.ev x (m.z i) ∈ V) ∧ ∃ c ∈ m.χ, V.valuation (T.ev x (m.compare_compatible_matrix_images c)) = 1
def PadicComplexRealization.ConjugatePeriodLattice (A : Subgroup T.G) (x x' : T.X) : Prop := m.WittCoordinateLift V x ∧ m.WittCoordinateLift V x' ∧ ∀ f ∈ m.B V A, V.valuation (T.ev x f - T.ev x' f) < 1
def PadicComplexRealization.SplitInvariantFrame (A : Subgroup T.G) : Prop := ∃ l : m.A V ⊤ ≤ m.B V A, ∀ c ∈ m.χ, ∀ a : m.A V ⊤, a.1 = m.compare_compatible_matrix_images c →
  (Localization.awayMap (Subring.inclusion l) a).Etale ∧ (Localization.awayMap (Subring.inclusion l) a).Finite
def PadicComplexRealization.ValuationIntegralityCriterion (w : ValuationSubring T.Ω) : Prop := ∀ a : m.A V ⊤, T.ι a.1 ∈ w ∧ (w.valuation (T.ι a.1) < 1 ↔ a ∈ m.map_aeval_eq_zero_of_ker_le V ⊤)
def PadicComplexRealization.matrix_abs_value : Prop := FiniteDimensional ℚ K ∧ ∀ s : Set T.R, s ⊆ m.A ⊤ K → LinearIndepOn (T.algebraic_relation_of_cofinite_specializations ⊤ K) id s → LinearIndepOn Alg_100 id s
def PadicComplexRealization.cartier_image_condition (x : T.X) : Prop := ∀ i, T.ev x (m.z i) ∈ K
structure PadicComplexRealization.Num_100 (π : Matrix (Fin (T.n + 1)) m.κ ℤ) (s : m.κ → ℤ) (p : ℕ) : Prop where
  derivation_of_leibniz_1 : V.valuation p < 1 ∧ ∀ a ∈ K, V.valuation a < 1 → a / p ∈ V
  linear_dependence_of_minpoly_degree_bound : (m.map_aeval_eq_zero_of_ker_le V ⊤).IsPrime
  cont_diff_at_smul_fderiv_apply : ∀ K', K ≤ K' → ∀ c ∈ m.χ, ∀ (a : m.A V K') (l : T.algebraic_relation_of_cofinite_specializations V K' ≤ m.A V K'), a.1 = m.compare_compatible_matrix_images c →
    ((algebraMap (m.A V K') (Localization.Away a)).comp (Subring.inclusion l)).Smooth
  gen : (∀ I, m.J I ∈ m.A V K) ∧ ∀ c ∈ m.χ, ∃ (N : ℕ) (a : (Fin (T.n + 1) → m.κ) → m.A V K), m.compare_compatible_matrix_images c ^ N = ∑ I, (a I).1 * (m.z (I 0) * m.J I)
  exists_bounded_eliminant_of_invariant_family : ∃ x, m.WittCoordinateLift V x
  exists_unique_adic_variable_lift : ∀ K', K ≤ K' → ∀ c ∈ m.χ, ∀ I (a : m.A V K') (l : T.algebraic_relation_of_cofinite_specializations V K' ≤ m.A V K') (y : Fin (T.n + 1) → m.A V K'),
    a.1 = m.compare_compatible_matrix_images c * (m.z (I 0) * m.J I) → (∀ b, (y b).1 = m.z (I b)) →
    ((algebraMap (m.A V K') (Localization.Away a)).comp (eval₂Hom (Subring.inclusion l) y)).Etale
  homogeneous_relation_of_graded_vanishing : ∃ S, LinearIndepOn Alg_100 id S ∧ ∀ K', K ≤ K' → ∀ f, f ∈ m.A V K' ↔ f ∈ Submodule.span (T.algebraic_relation_of_cofinite_specializations V K') S
  exists_injective_aeval_in_adjoin : let x := π.map (Int.cast : ℤ → T.R) *ᵥ m.z
    let A₀ := Subring.closure ((T.algebraic_relation_of_cofinite_specializations V K : Set T.R) ∪ Set.range x)
    AlgebraicIndependent Alg_100 x ∧ (∀ i, IsIntegral A₀ (m.z i)) ∧ ∀ D : m.A V ⊤,
      D.1 = Polynomial.aeval (∑ i, s i • m.z i) (minpoly A₀ (∑ i, s i • m.z i)).derivative →
        D ∉ m.map_aeval_eq_zero_of_ker_le V ⊤ ∧ ∀ i, D.1 * m.z i ∈ Algebra.adjoin A₀ {∑ i, s i • m.z i}
def eventual_valuation_property (P : ℕ → ValuationSubring ℂ → Prop) : Prop :=
  ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N₀ → ∀ V : ValuationSubring ℂ, V.valuation p < 1 → P p V
def PadicComplexRealization.OrderedFamilyIso (m' : T.PadicComplexRealization) (g : T.G) : Prop := (∀ f, T.ρ g f ∈ m'.B V ⊥ ↔ f ∈ m.B V ⊥) ∧ ∀ x, m'.WittCoordinateLift V (g • x) ↔ m.WittCoordinateLift V x
def PadicComplexRealization.ApproximateInvariantBounds (m' : T.PadicComplexRealization) (p : ℕ) (g : T.G) (x : T.X) (w : ℤ) : Prop :=
  m.WittCoordinateLift V x ∧ ∃ s : ℂˣ, V.valuation s.1 = V.valuation p ^ (-w) ∧ m'.WittCoordinateLift V (s • g • x)
end CompatibleLevelOperators

structure ProjectiveRealization (T : CompatibleLevelOperators) (D : IsHypersurfacePresentation) where
  pr : T.X → complex_coordinate_condition D.n ℝ
  mat : T.G →* transform_compatible D.n ℚ
  im : Set.range pr = D.X ∧ ∀ x x', pr x = pr x' ↔ ∃ s : ℂˣ, x' = s • x
  inj : Function.Injective mat ∧ ∀ α, α ∈ Set.range mat ↔ ∃ d, integral_matrix_polynomial_bound.WeightedPullbackData D D d α
  eqv : ∀ g x, pr (g • x) = integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials (mat g) (pr x)
  op : ∀ A, A ∈ T.Op ↔ ∃ M, 0 < M ∧ ∀ g, ∀ γ ∈ D.norm_kronecker_eq_mul M, mat g = integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le γ.1 → g ∈ A
  can : T.measure_compatibility ∧ T.n = mollify_support_and_fderiv D.L D.y₀
  sec : complex_coordinate_condition D.n ℝ → T.X
  sc : ∀ y ∈ D.X, pr (sec y) = y ∧ ∀ g, ∃ s : ℂˣ, sec (integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials (mat g) y) = s • g • sec y ∧ s.1 = D.automorphy_factor_pow_ne_zero_and_continuous (integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses (mat g)) y ^ T.k
  exists_valuation_comparison_family : ∀ M j (f : complex_coordinate_condition D.n ℝ → ℂ), 0 < M → (D.OrthogonalTripotentDecomposition M (T.k * j) f ↔ ∃ (l : ℕ) (c : Fin l → ℂ) (g : Fin l → T.R), (∀ i, T.ideal_tuple_condition j (g i) ∧
    ∀ a, ∀ γ ∈ D.norm_kronecker_eq_mul M, mat a = integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le γ.1 → T.ρ a (g i) = g i) ∧ ∀ y ∈ D.X, f y = ∑ i, c i * T.ev (sec y) (g i))
structure Is {T : CompatibleLevelOperators} {D D' : IsHypersurfacePresentation} (o : ProjectiveRealization T D) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (C : D'.LevelIndexedCoordinateFamily) (M : ℕ) (m : T.PadicComplexRealization) : Prop where
  norm_kronecker_eq_mul : ∀ g, g ∈ m.Γ ↔ ∃ γ ∈ D'.norm_kronecker_eq_mul M, α * o.mat g = integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le γ.1 * α
  exists_veronese_factorization : ∃ (a : ℕ) (e : m.κ ≃ (Fin (a + 1) → Fin (C.r M))), (∀ x, ∃ s : ℂ, ∀ i, T.ev x (m.z i) = s * ∏ j, C.θ M (integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials α (o.pr x)) (e i j)) ∧
    (∀ A ∈ C.𝒯 M, A.card ≤ m.e) ∧ ∀ c, c ∈ m.χ ↔ c.degree = m.e ∧ ∃ A ∈ C.𝒯 M, ∀ l ∈ A, ∃ i ∈ c.support, ∃ j, e i j = l
  compatible_correspondences_of_level : ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ σ y y' u, σ ζ = ζ → C.GaloisLevelCompatibility σ y y' u → ConjugatePeriodLattice M (u M) 1 → ∃ Φ, T.compatible_automorphisms σ Φ ∧ (∀ i, Φ (m.z i) = m.z i) ∧
    ∀ N (A : Subgroup T.G), 0 < N → (∀ g, ∀ γ ∈ D'.norm_kronecker_eq_mul N, α * o.mat g = integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le γ.1 * α → g ∈ A) → ∀ x x' v,
      C.GaloisLevelCompatibility σ (integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials α (o.pr x)) (integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials α (o.pr x')) v → ConjugatePeriodLattice (M * N) (v (M * N)) (u (M * N)) → ∃ s : ℂˣ, T.orbit_approximation σ Φ A x (s • x')
def simultaneous_projective_realization : Prop := ∀ (D : IsHypersurfacePresentation) (l : ℕ) (D' : Fin l → IsHypersurfacePresentation) (C : ∀ i, (D' i).LevelIndexedCoordinateFamily) (α : ∀ i, Matrix (Fin (D' i).n) (Fin D.n) ℚ) (M : Fin l → ℕ),
  0 < l → (∀ i, (∃ d, integral_matrix_polynomial_bound.WeightedPullbackData D (D' i) d (α i)) ∧ 0 < M i ∧ 3 ∣ M i) → ∃ (T : CompatibleLevelOperators) (o : ProjectiveRealization T D), ∀ i, ∃ m, Is o (α i) (C i) (M i) m

open CompatibleLevelOperators
def intermediate_field_valuation_condition_14 : Prop := ∀ (T : CompatibleLevelOperators) (m : T.PadicComplexRealization), ∃ K₀ π s, m.matrix_abs_value K₀ ∧ ∀ K, K₀ ≤ K → FiniteDimensional ℚ K →
  m.matrix_abs_value K ∧ eventual_valuation_property fun p V => m.Num_100 V K π s p
def valuation_field_compatibility_1 : Prop := ∀ (T : CompatibleLevelOperators) (m : T.PadicComplexRealization) V K π s (p : ℕ), p.Prime → m.matrix_abs_value K → m.Num_100 V K π s p → ∀ A ∈ T.Op, A ≤ m.Γ →
  (A.subgroupOf m.Γ).Normal → (¬ p ∣ A.relIndex m.Γ ∨ ∃ x I τ, m.WittCoordinateLift V x ∧ m.cartier_image_condition Alg_100 x ∧ V.valuation (T.ev x (m.z (I 0) * m.J I)) = 1 ∧
    T.DifferentialTaylorMap x (m.z (I 0)) (fun b => m.z (I b.succ)) τ ∧ ∀ f ∈ m.B V A, ∀ a, MvPowerSeries.coeff a (τ f) ∈ V) → m.SplitInvariantFrame V A
def valuation_extension_principle : Prop := ∀ (T : CompatibleLevelOperators) (m m' : T.PadicComplexRealization) V K π s π' s' (p : ℕ) g, T.measure_compatibility → p.Prime → m.matrix_abs_value K → m'.matrix_abs_value K → m.Num_100 V K π s p →
  m'.Num_100 V K π' s' p → ∀ A ∈ T.Op, A ≤ m.Γ → A.map (MulAut.conj g).toMonoidHom ≤ m'.Γ → m.SplitInvariantFrame V A →
    m'.SplitInvariantFrame V (A.map (MulAut.conj g).toMonoidHom) → (∀ x, (∃ s : ℂˣ, m.WittCoordinateLift V (s • x)) ↔ ∃ s : ℂˣ, m'.WittCoordinateLift V (s • g • x)) → m.OrderedFamilyIso V m' g
def cocharacter_continuation_condition : Prop := ∀ (T : CompatibleLevelOperators) (m : T.PadicComplexRealization) V K π s (p : ℕ), p.Prime → m.matrix_abs_value K → m.Num_100 V K π s p → m.theta_family_condition V → ∀ A ∈ T.Op, A ≤ m.Γ →
  m.SplitInvariantFrame V A → ∀ w w', m.ValuationIntegralityCriterion V w → m.ValuationIntegralityCriterion V w' → ∀ f ∈ m.B V A, w.valuation (T.ι f) < 1 → w'.valuation (T.ι f) < 1

end finite_scale_index.valuation_polynomial_data_1
