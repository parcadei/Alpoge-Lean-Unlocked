import P.GradedFractionGenerators_M27729

set_option autoImplicit false
noncomputable section
namespace Ana_100.G
open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped Matrix.Norms.Elementwise
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def ex (X : upper_half_plane_relation ι) : upper_half_plane_relation ι := ∑ i ∈ Finset.range (Fintype.card ι + 1), ((i.factorial : ℝ)⁻¹) • X ^ i
def eta_100 (g : upper_half_plane_relation ι) : upper_half_plane_relation ι := ∑ i ∈ Finset.range (Fintype.card ι), ((-1) ^ i / (i + 1) : ℝ) • (g - 1) ^ (i + 1)
def NaturalScalarFamilyCondition (w : ι → ℝ) (l : Submodule ℝ (upper_half_plane_relation ι)) : Prop :=
  ∀ X ∈ l, Moc_103 w X ∧ (∀ t, finitary_rank_one_update w t * X * finitary_rank_one_update w (-t) ∈ l) ∧ ∀ X' ∈ l, X * X' - X' * X ∈ l
def rel_index_bound_and_finite_cover (l : Submodule ℝ (upper_half_plane_relation ι)) : Set (upper_half_plane_relation ι) := ex '' l
def exists_alg_equiv_of_fixed_values (A : upper_half_plane_relation ι) (l : Submodule ℝ (upper_half_plane_relation ι)) : Submodule ℝ (upper_half_plane_relation ι) := l.map (LinearMap.mulLeftRight ℝ (A, A⁻¹))
def symplectic_similitude_restriction (A g : upper_half_plane_relation ι) : upper_half_plane_relation ι := A * g * A⁻¹
def bounded_correspondence_of_common_source : EuclideanSpace ℝ (ι × ι) →ₗ[ℝ] upper_half_plane_relation ι where
  toFun u := Matrix.of fun i j => u (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def le_pow_of_le_exponent (l : Submodule ℝ (upper_half_plane_relation ι)) : Measure (upper_half_plane_relation ι) :=
  (volume.withDensity fun u => ENNReal.ofReal (Real.exp (-Real.pi * ‖u - (l.comap bounded_correspondence_of_common_source).starProjection u‖ ^ 2))).map
    fun u => bounded_correspondence_of_common_source ((l.comap bounded_correspondence_of_common_source).starProjection u)
def measure_estimate_of_continuous_graph (l : Submodule ℝ (upper_half_plane_relation ι)) (φ : upper_half_plane_relation ι → ENNReal) (g : upper_half_plane_relation ι) : ENNReal := ∫⁻ X, φ (g * ex X) ∂le_pow_of_le_exponent l
def option_equiv_left_rename_some (k h : Submodule ℝ (upper_half_plane_relation ι)) : Submodule ℝ (upper_half_plane_relation ι) := k ⊓ ((h.comap bounded_correspondence_of_common_source)ᗮ).map bounded_correspondence_of_common_source
def lo (w : ι → ℝ) : Submodule ℝ (upper_half_plane_relation ι) := Submodule.span ℝ {X | Moc_103 w X}
def proj_comp_smul_add (l : Submodule ℝ (upper_half_plane_relation ι)) (X : upper_half_plane_relation ι) : upper_half_plane_relation ι := bounded_correspondence_of_common_source ((l.comap bounded_correspondence_of_common_source).starProjection (WithLp.toLp 2 fun a => X a.1 a.2))
def local_component_lifting (w : ι → ℝ) (l : Submodule ℝ (upper_half_plane_relation ι)) (g : upper_half_plane_relation ι) : upper_half_plane_relation ι := Classical.epsilon fun t => t ∈ option_equiv_left_rename_some (lo w) l ∧ ∃ X ∈ l, g = ex t * ex X
def CompatibleThetaPair (f : upper_half_plane_relation ι → ℝ) : Prop := ∃ p : MvPolynomial (ι × ι) ℝ, ∀ g, f g = MvPolynomial.eval (fun i => g i.1 i.2) p
def subspace_compatibility (l : ℕ → Submodule ℝ (upper_half_plane_relation ι)) (l' : Submodule ℝ (upper_half_plane_relation ι)) : Prop := ∀ X, Tendsto (fun n => proj_comp_smul_add (l n) X) atTop (𝓝 (proj_comp_smul_add l' X))
def has_scaled_derivative_denominators (φ : upper_half_plane_relation ι → ℝ) : Prop := Continuous φ ∧ HasCompactSupport φ
def measure_convergence_on (μ : ℕ → Measure (upper_half_plane_relation ι)) (μ' : Measure (upper_half_plane_relation ι)) : Prop := ∀ φ, has_scaled_derivative_denominators φ → Tendsto (fun n => ∫ g, φ g ∂μ n) atTop (𝓝 (∫ g, φ g ∂μ'))
def domain_vector_condition (w : ι → ℝ) (a : ℝ) (X : upper_half_plane_relation ι) : Prop := ∀ i j, X i j ≠ 0 → a ≤ w i - w j
def MonodromySubspaceConditions (w : ι → ℝ) (l : Submodule ℝ (upper_half_plane_relation ι)) : Prop := ∀ X ∈ l, ∀ t, finitary_rank_one_update w t * X * finitary_rank_one_update w (-t) ∈ l
def LieGeneratingWeights (l : Submodule ℝ (upper_half_plane_relation ι)) (m : Measure (upper_half_plane_relation ι)) : Prop := m (rel_index_bound_and_finite_cover l)ᶜ = 0 ∧ ∀ φ : upper_half_plane_relation ι → ℝ, AnalyticAt ℝ φ 1 →
  (∃ O ∈ 𝓝 (1 : upper_half_plane_relation ι), ∀ᵐ g ∂m, g ∈ O → φ g = 0) → ∀ᶠ g in 𝓝[rel_index_bound_and_finite_cover l] 1, φ g = 0

def analytic_domain_condition_3 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ), (∀ X, X ∈ lo w ↔ Moc_103 w X) ∧ NaturalScalarFamilyCondition w (lo w) ∧
  (∀ X, Moc_103 w X → X ^ Fintype.card ι * X = 0 ∧ Moc_103 w (ex X - 1) ∧ eta_100 (ex X) = X ∧ (ex X)⁻¹ = ex (-X) ∧ (∀ s t : ℝ, ex ((s + t) • X) = ex (s • X) * ex (t • X)) ∧
    ∀ t : ℝ, HasDerivAt (fun s : ℝ => ex (s • X)) (ex (t • X) * X) t) ∧
  (∀ g, Moc_103 w (g - 1) → IsUnit g ∧ Moc_103 w (eta_100 g) ∧ ex (eta_100 g) = g ∧ ∀ g', Moc_103 w (g' - 1) → Moc_103 w (g * g' - 1)) ∧
  (∀ A X : upper_half_plane_relation ι, IsUnit A → symplectic_similitude_restriction A (ex X) = ex (symplectic_similitude_restriction A X) ∧ symplectic_similitude_restriction A (eta_100 X) = eta_100 (symplectic_similitude_restriction A X)) ∧ (∀ i j : ι, CompatibleThetaPair (ex · i j) ∧ CompatibleThetaPair (eta_100 · i j)) ∧
  (∀ A l, ideal_tuple_condition w A → ideal_tuple_condition w A⁻¹ ∧ (∀ t, A * finitary_rank_one_update w t = finitary_rank_one_update w t * A) ∧ (NaturalScalarFamilyCondition w l → NaturalScalarFamilyCondition w (exists_alg_equiv_of_fixed_values A l)))
def analytic_differentiability_condition_18 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ), ∃ c > (0 : ℝ), (∀ X, Moc_103 w X ↔ domain_vector_condition w c X) ∧
  (∀ a X X' Z Z', Moc_103 w X → Moc_103 w X' → Moc_103 w Z → Moc_103 w Z' → domain_vector_condition w a (X - X') → domain_vector_condition w a (Z - Z') →
    domain_vector_condition w (a + c) (eta_100 (ex X * ex Z) - X - Z - (eta_100 (ex X' * ex Z') - X' - Z'))) ∧
  ∀ l, MonodromySubspaceConditions w l → (∀ X ∈ l, ∀ a, (Matrix.of fun i j => if w i - w j = a then X i j else 0) ∈ l) ∧ (∀ a X, domain_vector_condition w a X → domain_vector_condition w a (proj_comp_smul_add l X)) ∧
    (∀ X t, proj_comp_smul_add l (finitary_rank_one_update w t * X * finitary_rank_one_update w (-t)) = finitary_rank_one_update w t * proj_comp_smul_add l X * finitary_rank_one_update w (-t)) ∧ ∀ k, MonodromySubspaceConditions w k → MonodromySubspaceConditions w (option_equiv_left_rename_some k l)
def analytic_chart_condition_5 : Prop := ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  (μ : Measure F) [μ.IsAddHaarMeasure] (k : ℕ) (V : ℕ → Submodule ℝ F) (N : F → F), V 0 = ⊤ → V k = ⊥ → Antitone V →
    (∀ i x y, x - y ∈ V i → N x - N y ∈ V (i + 1)) → (∀ x y, x + N x = y ↔ x = (fun z => y - N z)^[k] 0) ∧
      (Measurable N → MeasurePreserving (fun x => x + N x) μ μ)
def analytic_continuation_hypothesis_2 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], (∀ l : Submodule ℝ (upper_half_plane_relation ι), le_pow_of_le_exponent l = (volume : Measure (l.comap bounded_correspondence_of_common_source)).map fun u => bounded_correspondence_of_common_source u.1) ∧
  (∀ h k : Submodule ℝ (upper_half_plane_relation ι), h ≤ k → ((le_pow_of_le_exponent (option_equiv_left_rename_some k h)).prod (le_pow_of_le_exponent h)).map (fun z => z.1 + z.2) = le_pow_of_le_exponent k ∧ ∀ X, proj_comp_smul_add (option_equiv_left_rename_some k h) X = proj_comp_smul_add k X - proj_comp_smul_add h X) ∧
  ∀ (Y : Type) [MeasurableSpace Y] (l : Y → Submodule ℝ (upper_half_plane_relation ι)), (submodule_family_condition l ↔ ∀ X, Measurable fun y => proj_comp_smul_add (l y) X) ∧
    (submodule_family_condition l → (∃ K : Kernel Y (upper_half_plane_relation ι), IsSFiniteKernel K ∧ ∀ y, K y = le_pow_of_le_exponent (l y)) ∧ Measurable fun y => Module.finrank ℝ (l y))
def continuous_parameter_condition_1 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (S : Set (upper_half_plane_relation ι → ℝ)) (V : Submonoid (upper_half_plane_relation ι)), (∀ f ∈ S, CompatibleThetaPair f) →
  (∀ g, g ∈ V ↔ Moc_103 w (g - 1) ∧ ∀ f ∈ S, f g = 0) → (∀ g ∈ V, ∀ t, finitary_rank_one_update w t * g * finitary_rank_one_update w (-t) ∈ V) → ∃ l, NaturalScalarFamilyCondition w l ∧ rel_index_bound_and_finite_cover l = V
def even_theta_relations_condition_5 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (l : Submodule ℝ (upper_half_plane_relation ι)), NaturalScalarFamilyCondition w l →
  IsClosed (rel_index_bound_and_finite_cover l) ∧ ∀ g ∈ rel_index_bound_and_finite_cover l, exists_alg_equiv_of_fixed_values g l = l ∧ ∀ g' ∈ rel_index_bound_and_finite_cover l, g * g' ∈ rel_index_bound_and_finite_cover l
def analytic_parameter_condition_1 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (l : Submodule ℝ (upper_half_plane_relation ι)), NaturalScalarFamilyCondition w l → (le_pow_of_le_exponent l).map Neg.neg = le_pow_of_le_exponent l ∧
  ∀ g ∈ rel_index_bound_and_finite_cover l, ((le_pow_of_le_exponent l).map ex).map (g * ·) = (le_pow_of_le_exponent l).map ex ∧ ((le_pow_of_le_exponent l).map ex).map (· * g) = (le_pow_of_le_exponent l).map ex
def analytic_family_condition_10 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (h k : Submodule ℝ (upper_half_plane_relation ι)), NaturalScalarFamilyCondition w h → NaturalScalarFamilyCondition w k → h ≤ k →
  ((le_pow_of_le_exponent (option_equiv_left_rename_some k h)).prod (le_pow_of_le_exponent h)).map (fun z => ex z.1 * ex z.2) = (le_pow_of_le_exponent k).map ex ∧ ∀ c, MonodromySubspaceConditions w c → c ⊓ h = ⊥ → c ⊔ h = k →
    ∃ θ : upper_half_plane_relation ι → upper_half_plane_relation ι, (∀ i j, CompatibleThetaPair (θ · i j)) ∧ (∀ g ∈ rel_index_bound_and_finite_cover k, θ g ∈ c ∧ ex (-θ g) * g ∈ rel_index_bound_and_finite_cover h) ∧ ∀ v ∈ c, ∀ g ∈ rel_index_bound_and_finite_cover h, θ (ex v * g) = v
def continuous_analytic_bound_1 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ), ∃ θ : (upper_half_plane_relation ι →L[ℝ] upper_half_plane_relation ι) → upper_half_plane_relation ι → upper_half_plane_relation ι,
  Continuous (Function.uncurry θ) ∧ (∀ i j, ∃ D, ∀ P, ∃ p : MvPolynomial (ι × ι) ℝ, p.totalDegree ≤ D ∧ ∀ g, θ P g i j = MvPolynomial.eval (fun a => g a.1 a.2) p) ∧
  ∀ l (P : upper_half_plane_relation ι →L[ℝ] upper_half_plane_relation ι), NaturalScalarFamilyCondition w l → (∀ X, P X = proj_comp_smul_add l X) →
    ∀ g, Moc_103 w (g - 1) → local_component_lifting w l g = θ P g ∧ local_component_lifting w l g ∈ option_equiv_left_rename_some (lo w) l ∧ ex (-local_component_lifting w l g) * g ∈ rel_index_bound_and_finite_cover l ∧ (∀ k ∈ rel_index_bound_and_finite_cover l, local_component_lifting w l (g * k) = local_component_lifting w l g) ∧
      (∀ t, local_component_lifting w l (finitary_rank_one_update w t * g * finitary_rank_one_update w (-t)) = finitary_rank_one_update w t * local_component_lifting w l g * finitary_rank_one_update w (-t)) ∧ (eta_100 g ∈ option_equiv_left_rename_some (lo w) l → local_component_lifting w l g = eta_100 g) ∧
      ∀ m, NaturalScalarFamilyCondition w m → l ≤ m → g ∈ rel_index_bound_and_finite_cover m → local_component_lifting w l g ∈ m
def polynomial_boundedness : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ j : upper_half_plane_relation ι → Submodule ℝ (upper_half_plane_relation ι) → NNReal,
  (∀ B l, IsUnit B → 0 < j B l ∧ (le_pow_of_le_exponent l).map (symplectic_similitude_restriction B) = j B l • le_pow_of_le_exponent (exists_alg_equiv_of_fixed_values B l)) ∧
  ∀ (Y : Type) [MeasurableSpace Y] (B : Y → upper_half_plane_relation ι) l, Measurable B → (∀ y, IsUnit (B y)) → submodule_family_condition l → submodule_family_condition (fun y => exists_alg_equiv_of_fixed_values (B y) (l y)) ∧ Measurable fun y => j (B y) (l y)
def analytic_function_continuity_condition : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ),
  (∀ R : ℝ, ∃ C : NNReal, ∀ l, NaturalScalarFamilyCondition w l → ∀ g, Moc_103 w (g - 1) → measure_estimate_of_continuous_graph l ((ball 0 R).indicator 1) g ≤ C) ∧
  (∀ l l' φ, (∀ n, NaturalScalarFamilyCondition w (l n)) → NaturalScalarFamilyCondition w l' → subspace_compatibility l l' → has_scaled_derivative_denominators φ → ContinuousOn (fun g => ∫ X, φ (g * ex X) ∂le_pow_of_le_exponent l') (rel_index_bound_and_finite_cover (lo w)) ∧
    TendstoLocallyUniformlyOn (fun n g => ∫ X, φ (g * ex X) ∂le_pow_of_le_exponent (l n)) (fun g => ∫ X, φ (g * ex X) ∂le_pow_of_le_exponent l') atTop (rel_index_bound_and_finite_cover (lo w))) ∧
  ∀ l, NaturalScalarFamilyCondition w l → (∃ ρ : upper_half_plane_relation ι → NNReal, Continuous ρ ∧ (∀ g, 0 < ρ g) ∧ ∀ g, Moc_103 w (g - 1) → measure_estimate_of_continuous_graph l (ρ ·) g = 1) ∧
    ∀ (μ : Measure (upper_half_plane_relation ι)) [SFinite μ] F φ, (∀ X ∈ l, μ.map (· * ex X) = μ) → Measurable F → Measurable φ →
      ∫⁻ g, F g * measure_estimate_of_continuous_graph l φ g ∂μ = ∫⁻ g, measure_estimate_of_continuous_graph l F g * φ g ∂μ
def analytic_continuation_condition_36 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ), ∃ (O : Set (upper_half_plane_relation ι)) (l d : upper_half_plane_relation ι → upper_half_plane_relation ι), IsOpen O ∧
  AnalyticOnNhd ℝ l O ∧ AnalyticOnNhd ℝ d O ∧ (∀ g : upper_half_plane_relation ι, g.PosDef → g ∈ O) ∧
  (∀ g ∈ O, ∃ u, Moc_103 w (l g - 1) ∧ ideal_tuple_condition w (d g) ∧ Moc_103 (-w) (u - 1) ∧ g = l g * d g * u) ∧
  ∀ a b u, Moc_103 w (a - 1) → ideal_tuple_condition w b → Moc_103 (-w) (u - 1) → a * b * u ∈ O ∧ l (a * b * u) = a ∧ d (a * b * u) = b
def analytic_extension_condition_22 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ φ : ℕ → upper_half_plane_relation ι → ℝ, (∀ i, has_scaled_derivative_denominators (φ i) ∧ 0 ≤ φ i) ∧
  (∀ ψ, has_scaled_derivative_denominators ψ → 0 ≤ ψ → ∃ j, ∀ ε > (0 : ℝ), ∃ i, ∀ g, |ψ g - φ i g| ≤ ε * φ j g) ∧
  (∀ (μ : ℕ → Measure (upper_half_plane_relation ι)) μ', (∀ n, IsLocallyFiniteMeasure (μ n)) → IsLocallyFiniteMeasure μ' →
    (∀ i, Tendsto (fun n => ∫ g, φ i g ∂μ n) atTop (𝓝 (∫ g, φ i g ∂μ'))) → measure_convergence_on μ μ') ∧
  ∀ μ μ' : Measure (upper_half_plane_relation ι), IsLocallyFiniteMeasure μ' → (∀ i, ∫⁻ g, ENNReal.ofReal (φ i g) ∂μ ≤ ∫⁻ g, ENNReal.ofReal (φ i g) ∂μ') → μ ≤ μ'
def eventual_vanishing_along_polynomial_ode : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ φ : ℕ → upper_half_plane_relation ι → ℝ, (∀ i, ContDiff ℝ 1 (φ i) ∧ HasCompactSupport (φ i)) ∧
  ∀ μ : Measure (upper_half_plane_relation ι), IsLocallyFiniteMeasure μ → (∀ ξ : upper_half_plane_relation ι → upper_half_plane_relation ι, Continuous ξ → (∀ i, ∫ g, fderiv ℝ (φ i) g (ξ g) ∂μ = 0) →
      ∀ ψ : upper_half_plane_relation ι → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → ∫ g, fderiv ℝ ψ g (ξ g) ∂μ = 0) ∧
    ∀ (w : ι → ℝ) X, Moc_103 w X → ((∀ t : ℝ, μ.map (· * ex (t • X)) = μ) ↔ ∀ i, ∫ g, fderiv ℝ (φ i) g (g * X) ∂μ = 0)

def DifferentialTaylorMap {𝕜 κ : Type} [RCLike 𝕜] [Fintype κ] (f : (κ → 𝕜) → 𝕜) (D : ℕ) (p : MvPolynomial κ 𝕜) : Prop :=
  p.totalDegree ≤ D ∧ (fun x => f x - MvPolynomial.eval x p) =O[𝓝 0] fun x => ‖x‖ ^ (D + 1)
def intermediate_field_ideal_condition_2 : Prop := ∀ (𝕜 κ : Type) [RCLike 𝕜] [Fintype κ] (f : (κ → 𝕜) → 𝕜), (∀ D p q, DifferentialTaylorMap f D p → DifferentialTaylorMap f D q → p = q) ∧
  (AnalyticAt 𝕜 f 0 → (∀ D, ∃ p, DifferentialTaylorMap f D p) ∧ ((∀ D, DifferentialTaylorMap f D 0) → f =ᶠ[𝓝 0] 0)) ∧
  ∀ D D' p q m, DifferentialTaylorMap f D p → DifferentialTaylorMap f D' q → m.degree ≤ D → m.degree ≤ D' → p.coeff m = q.coeff m
def continuous_extension_condition_6 : Prop := ∀ (𝕜 κ : Type) [RCLike 𝕜] [Fintype κ] (u : κ → ℝ) (f : (κ → 𝕜) → 𝕜) (χ : ℝ), (∀ i, 0 < u i) → AnalyticAt 𝕜 f 0 →
  List.TFAE [∀ x : κ → 𝕜, Tendsto (fun t : ℝ => Real.exp (χ * t) • f fun i => Real.exp (-(u i * t)) • x i) atTop (𝓝 0),
    TendstoLocallyUniformly (fun (t : ℝ) (x : κ → 𝕜) => Real.exp (χ * t) • f fun i => Real.exp (-(u i * t)) • x i) 0 atTop,
    ∀ D p, DifferentialTaylorMap f D p → ∀ m ∈ p.support, χ < m.sum fun i k => k * u i]
def analytic_continuity_criterion : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (l : Submodule ℝ (upper_half_plane_relation ι)) (m : Measure (upper_half_plane_relation ι)), NaturalScalarFamilyCondition w l → LieGeneratingWeights l m →
  (∀ O ∈ 𝓝 (1 : upper_half_plane_relation ι), m O ≠ 0) ∧ (∀ f, CompatibleThetaPair f → (∀ᶠ g in 𝓝[rel_index_bound_and_finite_cover l] 1, f g = 0) → ∀ g ∈ rel_index_bound_and_finite_cover l, f g = 0) ∧
  (∀ O ∈ 𝓝 (1 : upper_half_plane_relation ι), ∀ᶠ g in 𝓝[rel_index_bound_and_finite_cover l] 1, ∀ φ : upper_half_plane_relation ι → ℝ, AnalyticOnNhd ℝ φ O → (∀ᵐ g ∂m, g ∈ O → φ g = 0) → φ g = 0) ∧
  ∀ A, ideal_tuple_condition w A → LieGeneratingWeights (exists_alg_equiv_of_fixed_values A l) (m.map (symplectic_similitude_restriction A))

end Ana_100.G
