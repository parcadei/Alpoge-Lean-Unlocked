import P.TrdegOfIndependentCoordinatePolynomial_M61239

noncomputable section
open Filter Topology Complex
open scoped ContDiff
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector

namespace ProjectiveVarieties_1.centralizes_rational_vector.ContinuousDifferentiation
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : ExteriorOperatorData n V} {Z : CompactChartedSpace n} {K : ProjectiveImageCriterion G Z}
  {X Y : K.S →L[ℂ] K.S} {a b : Z.M → V →L[ℂ] V}

theorem continuous_automorphism_lift_descent (h : ∃ X, K.ContinuousAutomorphismLift X a) : K.ContinuousAutomorphismLift (K.frobenius_descent_of_stable a) a := by
  rw [ProjectiveImageCriterion.frobenius_descent_of_stable, dif_pos h]
  exact h.choose_spec
theorem lift_unique_of_jacobian (h : K.ContinuousAutomorphismLift X a) (h' : K.ContinuousAutomorphismLift Y a) : X = Y :=
  ContinuousLinearMap.ext fun s => K.inj (funext fun x => (h s x).trans (h' s x).symm)
theorem add (h : K.ContinuousAutomorphismLift X a) (h' : K.ContinuousAutomorphismLift Y b) : K.ContinuousAutomorphismLift (X + Y) (a + b) := fun s x => by simp [h s x, h' s x]
theorem fg_adjoin_and_is_transcendence_basis (h : K.ContinuousAutomorphismLift X a) (h' : K.ContinuousAutomorphismLift Y b) : K.ContinuousAutomorphismLift (X - Y) (a - b) := fun s x => by simp [h s x, h' s x]
theorem smul (c : ℂ) (h : K.ContinuousAutomorphismLift X a) : K.ContinuousAutomorphismLift (c • X) (c • a) := fun s x => by simp [h s x]
theorem mul (h : K.ContinuousAutomorphismLift X a) (h' : K.ContinuousAutomorphismLift Y b) : K.ContinuousAutomorphismLift (X * Y) (a * b) := fun s x =>
  (h (Y s) x).trans (congrArg (a x) (h' s x))
theorem algebraic_relation_of_cofinite_specializations (c : ℂ) : K.ContinuousAutomorphismLift (algebraMap ℂ _ c) (c • 1) := fun s x => by simp [Algebra.algebraMap_eq_smul_one]
theorem polynomial_intertwine_of_linear (f : Polynomial ℂ) (h : K.ContinuousAutomorphismLift X a) : K.ContinuousAutomorphismLift (Polynomial.aeval X f) fun x => Polynomial.aeval (a x) f := by
  induction f using Polynomial.induction_on with
  | C c => exact fun s x => by simp [Algebra.algebraMap_eq_smul_one]
  | add p q u v => simp only [map_add]; exact add u v
  | monomial k c u => simp only [pow_succ, ← mul_assoc, map_mul _ _ Polynomial.X, Polynomial.aeval_X]; exact mul u h
theorem extend_frame_evaluation (h : K.ContinuousAutomorphismLift X a) : K.ContinuousAutomorphismLift (exists_combined_theta_data n X) fun x => exists_combined_theta_data n (a x) := by
  simpa only [map_sum, map_smul, exists_combined_theta_data, thi_100] using polynomial_intertwine_of_linear (∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k • Lagrange.basis (Finset.range (n + 1)) (prime_ideal_extension_step n) k) h

theorem mk (h : ∀ s, locally_smooth_in_sections (G.rep fun x => a x (K.ι s x))) {ε : ℝ} (k : ∀ s s', (K.ι s' = fun x => a x (K.ι s x)) → ‖s'‖ ≤ ε * ‖s‖) : ∃ X, K.ContinuousAutomorphismLift X a := by
  choose f e using fun s => (K.range _).2 (h s)
  exact ⟨LinearMap.mkContinuous ⟨⟨f, fun s t => K.inj (funext fun x => by simp [e])⟩, fun c s => K.inj (funext fun x => by simp [e])⟩ ε fun s => k s _ (e s),
    fun s => congrFun (e s)⟩

theorem exists_finite_valuation_cover_2 {M ι : Type} [TopologicalSpace M] [CompactSpace M] {f g : ι → M → ℝ} (symmetric_shear_conjugation : ∀ u x, 0 ≤ g u x)
    (h : ∀ x₀, ∃ ε, ∀ᶠ x in 𝓝 x₀, ∀ u, f u x ≤ ε * g u x) : ∃ ε ≥ (0 : ℝ), ∀ u x, f u x ≤ ε * g u x := by
  choose ε h using h
  obtain ⟨t, e⟩ := finite_cover_nhds h
  refine ⟨∑ x ∈ t, |ε x|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun u x => ?_⟩
  obtain ⟨y, m, k⟩ := Set.mem_iUnion₂.1 (e.ge (Set.mem_univ x))
  exact (k u).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Finset.single_le_sum (f := fun x => |ε x|) (fun _ _ => abs_nonneg _) m)) (symmetric_shear_conjugation u x))

theorem ev {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {R : AnalyticLocalSection n Z.M → E n → F} (R' : AnalyticLocalSection n Z.M → E n → F) (hs : ∀ x : Z.M, is_regular_section (chartAt (E n) x))
    (h : ∀ c, is_regular_section c → ∀ y ∈ c.target, ContDiffAt ℝ ∞ (R' c) y ∧ R c y = R' c y) (x : Z.M) : ∃ c, is_regular_section c ∧ x ∈ c.source ∧ ContDiffAt ℝ ∞ (R c) (c x) :=
  ⟨_, hs x, mem_chart_source _ x, (h _ (hs x) _ (mem_chart_target _ x)).1.congr_of_eventuallyEq
    (mem_of_superset (chart_target_mem_nhds _ x) fun y m => (h _ (hs x) y m).2)⟩

theorem cont_diff_at_complex_linear_apply {A : E n → V →L[ℂ] V} {f : E n → V} {y : E n} (h : ContDiffAt ℝ ∞ A y) (k : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (fun y => A y (f y)) y :=
  ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := V) (F := V)).contDiff.restrict_scalars ℝ).contDiffAt.comp y (h.prodMk k)
theorem coeff_mul_sub_extremes_mem {A B : E n → V →L[ℂ] V} {y : E n} (h : ContDiffAt ℝ ∞ A y) (k : ContDiffAt ℝ ∞ B y) : ContDiffAt ℝ ∞ (fun y => A y * B y) y := h.mul k
theorem section_operator_add_left (c : AnalyticLocalSection n Z.M) (y : E n) : G.section_operator_1 (a + b) c y = G.section_operator_1 a c y + G.section_operator_1 b c y := by simp only [ExteriorOperatorData.section_operator_1, Pi.add_apply, mul_add, add_mul]
theorem residue_map_monomial_mul (r : ℂ) (c : AnalyticLocalSection n Z.M) (y : E n) : G.section_operator_1 (r • a) c y = r • G.section_operator_1 a c y := by simp only [ExteriorOperatorData.section_operator_1, Pi.smul_apply, mul_smul_comm, smul_mul_assoc]

theorem faithful_killing_representation (w : ∀ j, DifferentialHeightData G.N (G.a j) 1 ∧ DifferentialHeightData G.N (G.b j) (-1)) {f g : E n → V} {y : E n} (h : DifferentiableAt ℝ f y) (e : g =ᶠ[𝓝 y] fun z => G.N (f z)) :
    G.N (G.deriv_adjoint_exponential f y) - G.deriv_adjoint_exponential g y = G.transform_function_at f y - G.extend_finsupp_equiv f y := by
  have d : ∀ v, fderiv ℝ g y v = G.N (fderiv ℝ f y v) := fun v =>
    DFunLike.congr_fun (e.fderiv_eq.trans ((G.N.restrictScalars ℝ).hasFDerivAt.comp y h.hasFDerivAt).fderiv) v
  have z : ∀ j, dependent_pair_germ_bound j g y = G.N (dependent_pair_germ_bound j f y) ∧ exists_simple_lie_algebra_realization j g y = G.N (exists_simple_lie_algebra_realization j f y) := fun j => by simp [dependent_pair_germ_bound, exists_simple_lie_algebra_realization, d]
  have u : ∀ j v, G.N (G.a j v) = G.a j v + G.a j (G.N v) ∧ G.N (G.b j v) = -G.b j v + G.b j (G.N v) := fun j v =>
    ⟨eq_add_of_sub_eq ((DFunLike.congr_fun (w j).1 v).trans (one_smul _ _)), eq_add_of_sub_eq ((DFunLike.congr_fun (w j).2 v).trans (neg_one_smul ℂ (G.b j v)))⟩
  simp only [ExteriorOperatorData.deriv_adjoint_exponential, ExteriorOperatorData.transform_function_at, ExteriorOperatorData.extend_finsupp_equiv, map_add, map_sum, z, u, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  abel

theorem mat_110 (c : AnalyticLocalSection n Z.M) (s : K.S) (y : E n) {p q : V} (h : G.rep (K.ι (K.d s)) c y = p + q)
    (k : G.rep (K.ι (K.P.N (K.d s))) c y - G.rep (K.ι (K.d (K.P.N s))) c y = p - q) : G.rep (K.ι (K.P.disjoint_average_norm_dist_bounds s)) c y = q ∧ G.rep (K.ι (K.P.exists_real_invertible_intertwiner s)) c y = p := by
  have e1 : K.P.disjoint_average_norm_dist_bounds s = (1 / 2 : ℂ) • (K.d s - (K.P.N (K.d s) - K.d (K.P.N s))) := rfl
  have e2 : K.P.exists_real_invertible_intertwiner s = (1 / 2 : ℂ) • (K.d s + (K.P.N (K.d s) - K.d (K.P.N s))) := rfl
  simp only [e1, e2, ExteriorOperatorData.rep, map_smul, map_sub, map_add, Pi.smul_apply, Pi.sub_apply, Pi.add_apply] at h k ⊢
  rw [h, k]
  constructor <;> module

end ProjectiveVarieties_1.centralizes_rational_vector.ContinuousDifferentiation
