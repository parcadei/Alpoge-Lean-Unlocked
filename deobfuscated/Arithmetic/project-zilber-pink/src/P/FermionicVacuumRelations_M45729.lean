import P.PowerSeriesEvaluationCondition_M24435
import P.WeightPairingOfTwistedConjugacy_M52665
import P.WittCoordinateLift_M56061
import P.ExistsMonicDivisionDegreeBound_M93332

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.Z
open finite_scale_index finite_scale_index.Z finite_scale_index.H Matrix MvPolynomial Filter Topology Metric
open SiegelGeometry.F (Alg_100 polynomial_relation_ideal exists_intermediate_field_with_indep_generators)
open SiegelGeometry.scalar_extension_condition_1 (ClosedProjectiveEmbedding Indep)
open finite_scale_index.analytic_on_complex_ball (differential_height_family_condition sum_100)
open finite_scale_index.holds_after_finite_extension (HomogeneousConePresentation)
open is_admissible_matrix.galois_equivariant_correspondence_growth (complex_vector_height field_height_constant)
open Module (finrank)
section
variable {s : ℕ} {κ K : Type} [Field K] (R : ℕ)
def MonicPlaneModel (w : Fin s → K) (z : K) : Prop := ∃ Q : MvPolynomial (Option (Fin s)) ℤ, ClosedProjectiveEmbedding Q R (2 ^ R) ∧
  aeval (fun o : Option _ => o.elim z w) Q = 0 ∧ aeval (fun o : Option _ => o.elim z w) (pderiv none Q) ≠ 0
variable (η : κ → ℂ) (I : Fin s → κ)
def FermionicVacuumRelations : Prop := AlgebraicIndependent ℚ (η ∘ I) ∧ ∀ j, MonicPlaneModel R (η ∘ I) (η j)
def CompatibleRingLift (a b : MvPolynomial κ ℂ) (S : Set κ) (Q : Polynomial (MvPolynomial S ℂ)) : Prop := Q.Monic ∧
  ∀ y ∈ upper_half_plane_quadruple η, eval y b ≠ 0 → Q.eval₂ (eval fun j : S => y j) (eval y a / eval y b) = 0
def absolute_value_index_condition [Fintype κ] {ι : Type} (J : ι → κ) : Prop :=
  ∃ (h : MvPolynomial κ ℂ) (Ξ : (BoundedProjectionData s → κ → ℂ) → BoundedProjectionData s → ℂ) (m i e : ℕ) (C : ℝ), m + i + e ≤ R ∧ eval η h ≠ 0 ∧
    (∀ β w, FilteredRationalSection η I β w → eval (β w) h ≠ 0 → (∀ β', β =ᶠ[𝓝 w] β' → Ξ β' w = Ξ β w) ∧ AnalyticAt ℂ (Ξ β) w ∧
      ∀ A (x : ℝ), AnalyticAt ℂ A w → 1 ≤ x → (∀ j, ‖β w j‖ ≤ 1 → projection_growth_bound A i (fun w => β w j) w x) →
        ∀ c, ‖(of (A w)).det ^ m * Ξ β w * β w (J c)‖ ≤ C * x ^ e) ∧
    ∀ β, FilteredRationalSection η I β (η ∘ I) → β (η ∘ I) = η → Ξ β (η ∘ I) ≠ 0
end
def derivation_bound_principle (P : ∀ {s : ℕ} {κ : Type} [Fintype κ], (κ → ℂ) → (Fin s → κ) → ℕ → Prop) : Prop :=
  ∀ (s : ℕ) (κ : Type) [Fintype κ] (η : κ → ℂ) (I : Fin s → κ) (R : ℕ), ContainsSpecialLinear_1 R → Fintype.card κ ≤ R → FermionicVacuumRelations R η I → P η I R

def exists_compatible_level_operators : Prop := ∀ (κ : Type) [Fintype κ] (x : κ → ℂ) (f : ℕ → ℕ) (R : ℕ), ContainsSpecialLinear_1 R → (∀ j, IsAlgebraic ℚ (x j)) → (∀ n, A 1 n ≤ f n) →
  ∃ i ≤ 2 ^ Fintype.card κ, ∃ (s : ℕ) (I : Fin s → κ) (η : κ → ℂ), FermionicVacuumRelations (A 1 (f^[i] R)) η I ∧ x ∈ upper_half_plane_quadruple η ∧ Indep (x ∘ I) (f^[i + 1] R)
def absolute_value_condition_2 : Prop := derivation_bound_principle fun η I R => ∀ z : ℂ, ArithmeticProjectorData ℂ R η z → MonicPlaneModel (A 5 R) (η ∘ I) z
def boolean_condition : Prop := derivation_bound_principle fun {s κ} _ η I R => ∀ (ι : Type) [Fintype ι] (π : ι → κ) (I' : Fin s → ι), π ∘ I' = I →
  ∀ x ∈ upper_half_plane_quadruple (η ∘ π), Indep (x ∘ I') (A 1 R) → ∃ y ∈ upper_half_plane_quadruple η, y ∘ π = x
def polynomial_support_condition_2 : Prop := derivation_bound_principle fun η I R => ∀ x ∈ upper_half_plane_quadruple η, Indep (x ∘ I) (A 9 R) → Eqv period_point_functional R () x () η
def theta_stabilizer_action_norm_bound : Prop := derivation_bound_principle fun η _ R => ∃ τ : ℂ ≃+* ℂ, (∀ a ∈ Alg_100, τ a = a) ∧ ∀ j, ‖τ (η j)‖ ≤ A 1 R
def relation_ideal_span_zero_free_polydisc : Prop := derivation_bound_principle fun η _ R => polynomial_relation_ideal Alg_100 η = Ideal.span {f ∈ polynomial_relation_ideal Alg_100 η | ZeroFreePolydisc (A 11 R) f}

def relation_path_condition : Prop := derivation_bound_principle fun η _ R => ∀ a b (C : ℝ), b ∉ polynomial_relation_ideal Alg_100 η →
  (∀ y ∈ upper_half_plane_quadruple η, eval y b ≠ 0 → ‖eval y a / eval y b‖ ≤ C * (1 + ‖y‖) ^ R) →
  ∃ a' b', a'.totalDegree ≤ A 2 R ∧ b'.totalDegree ≤ A 2 R ∧ b' ∉ polynomial_relation_ideal Alg_100 η ∧ a * b' - a' * b ∈ polynomial_relation_ideal Alg_100 η
def compatible_ring_lift_degree_bounds : Prop := derivation_bound_principle fun η _ R => ∀ a b S Q, a.totalDegree ≤ R → b.totalDegree ≤ R → CompatibleRingLift η a b S Q →
  ∃ Q', CompatibleRingLift η a b S Q' ∧ Q'.natDegree ≤ A 20 R ∧ ∀ i, (Q'.coeff i).totalDegree ≤ A 20 R
def archimedean_height_bound : Prop := derivation_bound_principle fun {_ κ} _ η _ R => ∀ (τ : Type) [Fintype τ] a b (g : τ → MvPolynomial κ ℂ) (S : τ → Set κ),
  Fintype.card τ ≤ R → a.totalDegree ≤ R → b.totalDegree ≤ R → a * b ∉ polynomial_relation_ideal Alg_100 η →
  (∀ t, ZeroFreePolydisc R (g t) ∧ ∃ Q, CompatibleRingLift η (a * g t) b (S t) Q) → ∃ a' b', ZeroFreePolydisc (A 40 R) a' ∧ ZeroFreePolydisc (A 40 R) b' ∧ a' * b' ∉ polynomial_relation_ideal Alg_100 η ∧
    ∀ t, ∃ Q, CompatibleRingLift η (a' * g t) b' (S t) Q ∧ Q.natDegree ≤ A 40 R ∧ ∀ i, ZeroFreePolydisc (A 40 R) (Q.coeff i)
def saturation_equivalence_for_tripotent_data : Prop := ∀ (k : Equ_100) (σ : Type) [Fintype σ] (R : ℕ) (Q : Polynomial (MvPolynomial σ ℂ)) (v : AbsoluteValue k ℝ) (s : ℝ)
  (y : σ → k) (ω : k), ContainsSpecialLinear_1 R → Fintype.card σ ≤ R → (∀ z : ℂ, is_dependent_over_set R z → z ∈ k) → Q.Monic → Q.natDegree ≤ R → (∀ i, ZeroFreePolydisc R (Q.coeff i)) →
  0 ≤ s → (∀ p q, v (p + q) ≤ Real.exp s * max (v p) (v q)) → (∀ j, v (y j) ≤ 1) → Q.eval₂ (eval fun j => (y j : ℂ)) ω = 0 →
    v (R.factorial * ω) ≤ Real.exp (A 1 R * s)
def iterated_ratio_polynomial_fraction_bounds : Prop := ∀ (K κ : Type) [Field K] [CharZero K] [Fintype κ] (s R : ℕ) (δ : Fin s → Derivation ℚ K K) (e : κ → K) (I : Fin s → κ),
  ContainsSpecialLinear_1 R → Fintype.card κ ≤ R → polynomial_ideal_degree_condition.RationalBoxApproximation δ (Set.range e ∪ Set.range e⁻¹) (e ∘ I) → (∀ j, MonicPlaneModel R (e ∘ I) (e j)) → ∀ n ≤ R,
  let L := polynomial_ideal_degree_condition.iterated_ratio_closure δ (Set.range e ∪ Set.range e⁻¹) n
  L.ncard ≤ A 1 R ∧ ∀ q ∈ L, ∃ a b : MvPolynomial κ ℤ, ZeroFreePolydisc (A 1 R) a ∧ ZeroFreePolydisc (A 1 R) b ∧ aeval e b ≠ 0 ∧ q * aeval e b = aeval e a
def projection_valuation_condition : Prop := derivation_bound_principle fun {_ κ} _ η I R => ∀ (ι : Type) [Fintype ι] (J : ι → κ) (k : Equ_100) [NumberField k] (y : κ → k),
  Fintype.card ι ≤ R → (∀ a, I a ∈ Set.range J) → (∃ c, η (J c) = 1) → absolute_value_index_condition R η I J → (fun j => (y j : ℂ)) ∈ upper_half_plane_quadruple η →
  Indep (y ∘ I) (A 70 R) → (∀ z : ℂ, is_dependent_over_set (A 60 R) z → z ∈ k) → complex_vector_height (fun c => (y (J c) : ℂ)) ≤ A 70 R * (field_height_constant k + finrank ℚ k)
def number_field_valuation_condition_86 : Prop := differentiable_function_integral_estimate.H.absolute_value_growth_function_condition (PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images 20) → differentiable_function_integral_estimate.H.number_field_absolute_value_condition_48 → absolute_value_condition_2 → boolean_condition → relation_path_condition → archimedean_height_bound → saturation_equivalence_for_tripotent_data → iterated_ratio_polynomial_fraction_bounds → projection_valuation_condition

def differential_span_height_comparison : Prop := ∀ (ι : Type) (b : ι → ℂ) (i₀ : ι) (S : ℕ), Summable b → b i₀ ≠ 0 → ∑' i, ‖b i‖ ≤ S * ‖b i₀‖ →
  ∃ j, 0 < j ∧ j ≤ 8 * S ^ 2 ∧ ∑' i, b i ^ j ≠ 0
def number_field_absolute_value_condition_49 : Prop := ∀ s N ρ (e : Fin ρ → BoundedProjectionData s → ℂ) (z : BoundedProjectionData s → BoundedProjectionData N) p, (∀ a, AnalyticAt ℂ (e a) p) → AnalyticAt ℂ z p →
  Function.Injective (fderiv ℂ z p) → (∀ c : Fin ρ → ℂ, (∀ᶠ w in 𝓝 p, ∑ a, c a * e a w = 0) → c = 0) →
  ∃ᶠ q in 𝓝 p, ∃ (ρ' : ℕ) (σ : LabelledRowArray s ρ ≃ Fin ρ ⊕ Fin ρ') (P : Fin ρ' → MvPolynomial (Fin N) ℂ),
    exists_auxiliary_polynomial_degree_bound (exists_uniformization_lattice s) (fun μ => Sum.elim e (fun b w => eval (z w) (P b)) (σ μ)) q ≠ 0
def absolute_value_extension_condition_25 : Prop := ∀ s i, ∃ m ≤ A 1 (s + i), ∀ (A : BoundedProjectionData s → Fin s → BoundedProjectionData s) (h : BoundedProjectionData s → ℂ) (f : LabelledRowArray s i → BoundedProjectionData s → ℂ) p, AnalyticAt ℂ A p →
  AnalyticAt ℂ h p → (∀ μ, AnalyticAt ℂ (f μ) p) →
    exists_auxiliary_polynomial_degree_bound A (fun μ w => h w * f μ w) p = (of (A p)).det ^ m * h p ^ Fintype.card (LabelledRowArray s i) * exists_auxiliary_polynomial_degree_bound (exists_uniformization_lattice s) f p
def number_field_absolute_condition_1 : Prop := ∀ (D : IsHypersurfacePresentation) (c : HomogeneousConePresentation D) U y₁, D.lie_subspace_compatible U y₁ → ∃ ρ ≤ A 1 D.n, ∃ g : Fin ρ → transform_compatible D.n ℂ,
  (∀ b : Fin ρ → ℂ, (∀ x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y₁, ∑ a, b a * D.automorphy_factor_pow_ne_zero_and_continuous (g a) x = 0) → b = 0) ∧ ∀ y₂ ∈ D.analytic_sequence_of_auxiliary_hypotheses U y₁,
    ∀ s i ρ' (σ : LabelledRowArray s i ≃ Fin ρ ⊕ Fin ρ') P, ∃ C : ℝ, ∃ e ≤ A 2 (s + i + D.n), ∀ y ∈ D.analytic_sequence_of_auxiliary_hypotheses U y₁, ∃ t, differential_height_family_condition D t ∧ t * t = 1 ∧ t *ᵥ y₂ = y ∧
      ∀ z w A (x : ℝ), AnalyticAt ℂ z w → AnalyticAt ℂ A w → z w = c.cd y → (∀ᶠ w' in 𝓝 w, c.pt (z w') ∈ D.analytic_sequence_of_auxiliary_hypotheses U y₁) → 1 ≤ x →
        (∀ j, projection_growth_bound A i (fun w' => c.cd (t *ᵥ c.pt (z w')) j - c.cd y₂ j) w x) → ‖exists_auxiliary_polynomial_degree_bound A (exists_complementary_rank_minor c g P σ z) w‖ ^ 2 ≤ C * sum_100 D y * x ^ e
section
variable {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily)
def theta_height_comparison (M M' : ℕ) (α : transform_compatible D.n ℚ) (u : (Fin (C.r M) → ℂ) × (Fin (C.r M') → ℂ)) : Prop :=
  ∃ x ∈ D.X, SiegelGeometry.HomogeneousEliminationData (C.θ M x) u.1 ∧ SiegelGeometry.HomogeneousEliminationData (C.θ M' (aeval_preserves_congruence D α x)) u.2
structure BoundedSignedLevelModel (b M : ℕ) {a : ℕ} (𝒜 : Fin (a + 1) → transform_compatible D.n ℚ) : Prop where
  lv : Sig_100 M 𝒜 ∧ 𝒜 0 = 1
  sz : M + a + C.r M + C.r 3 + D.n ≤ b ∧ is_dependent_over_set b (C.ζ M) ∧ is_dependent_over_set b (C.ζ 3)
  transfer_definable_iff_from_distinguished_model : (∀ i, bounded_automorphy_condition b (theta_height_comparison C M 3 (𝒜 i))) ∧ ∀ γ ∈ D.norm_kronecker_eq_mul 3, bounded_automorphy_condition b (theta_height_comparison C M M (inv_height_bound_iff_mul_mem γ))
structure PolynomialMatrixComplexityBounds (c : HomogeneousConePresentation D) (F : ℕ → ℕ) (R : ℕ) : Prop where
  sz : ContainsSpecialLinear_1 R ∧ D.n + C.r 3 ≤ R ∧ ∃ k ≤ R, ∀ i, D.OrthogonalTripotentDecomposition 3 k fun y => C.θ 3 y i
  con : ∀ y ∈ D.X, 1 ≤ R * (1 + ‖y‖) ^ R * sum_100 D y ∧ ∃ γ ∈ D.norm_kronecker_eq_mul 3, theta_family_height D (C.θ 3) (C.𝒯 3) y * ‖arithmeticAction_1 γ y‖ ≤ R
  mul : ∃ e ≤ R, ∃ u : D.norm_kronecker_eq_mul 3 → ℝ, Summable u ∧ ∑' γ, u γ ≤ R ∧ ∀ y ∈ D.X, ∀ γ : D.norm_kronecker_eq_mul 3, sum_100 D (arithmeticAction_1 γ.1 y) ^ e ≤ (1 + ‖y‖) ^ e * u γ
  weighted_norm_sq_invariant : ∃ v₁ ∈ c.Ω, ∃ ε > (0 : ℝ), ∃ e ≤ R, ∀ t r, differential_height_family_condition D t → r = ε * theta_family_height D (C.θ 3) (C.𝒯 3) (t *ᵥ c.pt v₁) ^ e →
    ∃ i₀, ∃ I : Fin c.N → _, r ≤ 1 ∧ (∀ i, ‖exists_intermediate_field_with_indep_generators (C.θ 3) i₀ (t *ᵥ c.pt v₁) i‖ ≤ 1) ∧
      AnalyticOnNhd ℂ (fun v => exists_intermediate_field_with_indep_generators (C.θ 3) i₀ (t *ᵥ c.pt v) ∘ I) (ball v₁ r) ∧ (∀ v ∈ ball v₁ r, ‖exists_intermediate_field_with_indep_generators (C.θ 3) i₀ (t *ᵥ c.pt v)‖ ≤ 3) ∧
      r ≤ ‖(fderiv ℂ (fun v => exists_intermediate_field_with_indep_generators (C.θ 3) i₀ (t *ᵥ c.pt v) ∘ I) v₁).det‖
  dep : ∀ m, ∃ q ≤ F (R + m), ∃ a > (0 : ℝ), 0 < q ∧ ∀ y ∈ D.X, ∃ α, BoundedPolynomialData D q α ∧
    a * theta_family_height D (C.θ 3) (C.𝒯 3) y ≤ theta_family_height D (C.θ 3) (C.𝒯 3) (aeval_preserves_congruence D α y) ^ m
  fin : ∀ q, 0 < q → ∃ (M a : ℕ) (𝒜 : Fin (a + 1) → transform_compatible D.n ℚ), BoundedSignedLevelModel C (F (R + q)) M 𝒜 ∧
    ∀ α, BoundedPolynomialData D q α → ∃ i, ∃ δ ∈ D.norm_kronecker_eq_mul 3, α = inv_height_bound_iff_mul_mem δ * 𝒜 i
end
def uniform_certificate_property (P : ∀ {D : IsHypersurfacePresentation}, D.LevelIndexedCoordinateFamily → HomogeneousConePresentation D → (ℕ → ℕ) → ℕ → Prop) : Prop :=
  ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) c F R, GradedFractionGenerators F → PolynomialMatrixComplexityBounds C c F R → P C c F R
def absolute_value_comparison_condition_15 : Prop := uniform_certificate_property fun {D} C c F R => ∀ v₁ ∈ c.Ω, ∀ i m : ℕ, ∃ (q e : ℕ) (B : ℝ), 0 < q ∧ q + e ≤ F^[3] (R + i + m) ∧ ∀ t, differential_height_family_condition D t →
  ∃ (α : transform_compatible D.n ℚ) (i₀ : _), BoundedPolynomialData D q α ∧ (∀ j, ‖exists_intermediate_field_with_indep_generators (C.θ 3) i₀ (aeval_preserves_congruence D α (t *ᵥ c.pt v₁)) j‖ ≤ 1) ∧
    ∀ s (A : BoundedProjectionData s → Fin s → BoundedProjectionData s) (v : BoundedProjectionData s → BoundedProjectionData c.N) w (x : ℝ), AnalyticAt ℂ A w → AnalyticAt ℂ v w → v w = v₁ → 1 ≤ x →
      (∀ j, projection_growth_bound A i (fun w' => exists_intermediate_field_with_indep_generators (C.θ 3) i₀ (aeval_preserves_congruence D α (t *ᵥ c.pt (v w'))) j) w x) → ∃ x' : ℝ, 1 ≤ x' ∧
        (∀ j, projection_growth_bound A i (fun w' => v w' j - v₁ j) w x') ∧ theta_family_height D (C.θ 3) (C.𝒯 3) (t *ᵥ c.pt v₁) * x' ^ m ≤ B * x ^ e
def uniform_weight_pairing_certificate : Prop := uniform_certificate_property fun {D} C _ F R => ∀ p₁ ∈ D.X, ∀ (c₁ : _) (s X : ℕ) (I : Fin s → _), C.θ 3 p₁ c₁ ≠ 0 → ‖p₁‖ ≤ X →
  GaloisRigidEquations (exists_intermediate_field_with_indep_generators (C.θ 3) c₁ p₁) I → ∃ p ∈ D.X, C.θ 3 p c₁ ≠ 0 ∧ polynomial_relation_ideal Alg_100 (exists_intermediate_field_with_indep_generators (C.θ 3) c₁ p) = polynomial_relation_ideal Alg_100 (exists_intermediate_field_with_indep_generators (C.θ 3) c₁ p₁) ∧
    ∃ (M a : ℕ) (𝒜 : Fin (a + 1) → transform_compatible D.n ℚ) (c₀ : _), BoundedSignedLevelModel C (F^[9] R) M 𝒜 ∧ C.θ M p c₀ ≠ 0 ∧
      absolute_value_index_condition (F^[9] (R + X)) (weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) fun c => .inr (0, c₁, c)
def absolute_value_of_comparison_and_extension : Prop := differential_span_height_comparison → number_field_absolute_value_condition_49 → absolute_value_extension_condition_25 → number_field_absolute_condition_1 → absolute_value_comparison_condition_15 → uniform_weight_pairing_certificate

def tagged_matrix_family_condition (P : ∀ {D : IsHypersurfacePresentation} (_ : D.LevelIndexedCoordinateFamily) (_ _ : ℕ) {a : ℕ}, (Fin (a + 1) → transform_compatible D.n ℚ) → Prop) : Prop :=
  ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) b M a (𝒜 : Fin (a + 1) → transform_compatible D.n ℚ), ContainsSpecialLinear_1 b → BoundedSignedLevelModel C b M 𝒜 → P C b M 𝒜
def residue_specialization_mem_principle : Prop := tagged_matrix_family_condition fun {D} C b M _ 𝒜 => ∀ c₁, (bounded_automorphy_condition (A 3 b) fun u => ∃ x ∈ D.X, C.θ 3 x c₁ ≠ 0 ∧ exists_intermediate_field_with_indep_generators (C.θ 3) c₁ x = u) ∧
  ∀ p ∈ D.X, C.θ 3 p c₁ ≠ 0 → ∀ c₀ j, ArithmeticProjectorData ℂ (A 7 b) (exists_intermediate_field_with_indep_generators (C.θ 3) c₁ p) (weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ p j)
def level_membership_of_coordinate_closeness : Prop := tagged_matrix_family_condition fun {D} C b M _ _ => Ab (A 30 b) fun _ O => ∀ x ∈ D.X, ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∀ c₀, ¬ CoprimeTripleSequence C x O → C.θ M x c₀ ≠ 0 →
  C.θ M (arithmeticAction_1 γ x) c₀ ≠ 0 → (∀ i, exists_intermediate_field_with_indep_generators (C.θ M) c₀ x i ∈ O ∧ O.valuation (exists_intermediate_field_with_indep_generators (C.θ M) c₀ (arithmeticAction_1 γ x) i - exists_intermediate_field_with_indep_generators (C.θ M) c₀ x i) < 1) → γ ∈ D.norm_kronecker_eq_mul M
def absolute_value_height_condition_9 : Prop := tagged_matrix_family_condition fun {D} C b M _ 𝒜 => ∀ y (k : Equ_100) [NumberField k] (r : ℝ), C.GeneratedFunctionAlgebra k y → measure_regular_on C k y r → ∀ x ∈ D.X,
  SiegelGeometry.HomogeneousEliminationData (C.θ 3 y) (C.θ 3 x) → ∀ c₀, ∃ (k' : Equ_100) (_ : NumberField k'), (∀ j, weight_pairing_of_twisted_conjugacy C M 𝒜 c₀ x j ∈ k') ∧ (∀ z : ℂ, is_dependent_over_set b z → z ∈ k') ∧
    field_height_constant k' + finrank ℚ k' ≤ (finrank ℚ k + 2) ^ A 33 b * (r + 1)
def even_theta_relations_valuation_condition : Prop := uniform_certificate_property fun C _ F R => ∃ c ≤ derivation_finset_prod (mem_succ_of_bounded_iteration F) R, ∀ y (k : Equ_100) [NumberField k] (r : ℝ), C.GeneratedFunctionAlgebra k y → measure_regular_on C k y r →
  C.arithmetic_point_condition k y ((finrank ℚ k + 2) ^ c * (r + 1))
def theta_valuation_of_finite_variable_family : Prop := exists_compatible_level_operators → absolute_value_condition_2 → boolean_condition → polynomial_support_condition_2 → theta_stabilizer_action_norm_bound → projection_valuation_condition → uniform_weight_pairing_certificate → residue_specialization_mem_principle → absolute_value_height_condition_9 → even_theta_relations_valuation_condition
end PolynomialMethods.Z
