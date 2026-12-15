import P.IsIntegralOfPrimeLocalTests_M62199
set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex MeasureTheory
open scoped ContDiff
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector

namespace ProjectiveVarieties_1.centralizes_rational_vector

namespace complex_block_matrix
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem exists_uniform_lattice_bound_1 {A : Set (E n)} {α : E n → V →L[ℂ] V} (h : supported_on A α) : ∃ a ≥ (0 : ℝ), ∀ y, ‖α y‖ ≤ a := by
  obtain ⟨a, ha⟩ := h.1.exists_bound_of_continuousOn h.2.1.continuous.continuousOn
  refine ⟨max a 0, le_max_right _ _, fun y => ?_⟩
  by_cases m : y ∈ A
  · exact (ha y m).trans (le_max_left _ _)
  · rw [h.2.2 y m, norm_zero]
    exact le_max_right _ _

theorem square_integral_bound_smul {A : Set (E n)} {α : E n → V →L[ℂ] V} (h : supported_on A α) {a : ℝ} (a0 : 0 ≤ a) (ha : ∀ y, ‖α y‖ ≤ a) {f : E n → V}
    (hf : ContinuousOn f A) {b : ℝ} (exi_122 : 0 ≤ b) (hb : ∫ y in A, ‖f y‖ ^ 2 ≤ b ^ 2) : exists_square_decomposition_of_quartic (fun y => α y (f y)) ≤ a * b := by
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg a0 exi_122, ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := A) fun y m => by simp [h.2.2 y m], mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (sq_nonneg a))
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun y => sq_nonneg _)
    (Integrable.const_mul ((hf.norm.pow 2).integrableOn_compact h.1) _) (Eventually.of_forall fun y => ?_)
  show ‖α y (f y)‖ ^ 2 ≤ a ^ 2 * ‖f y‖ ^ 2
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((α y).le_of_opNorm_le (ha y) _) 2

theorem absolute_value_parts_le_one {A A' : Set (E n)} {f : E n → V} (h : supported_on A' f) : ∫ y in A, ‖f y‖ ^ 2 ≤ exists_square_decomposition_of_quartic f ^ 2 := by
  have i : Integrable fun y => ‖f y‖ ^ 2 := (h.2.1.continuous.norm.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.intro h.1 fun y m => by simp [h.2.2 y m])
  exact (setIntegral_le_integral i (Eventually.of_forall fun y => sq_nonneg _)).trans
    (Real.sq_sqrt (integral_nonneg fun y => sq_nonneg _)).ge

theorem line_estimate_of_local_max (valuation_bound_polynomial_eval : smooth_continuation_condition) {A U : Set (E n)} {α : E n → V →L[ℂ] V} (h : supported_on A α) (o : IsOpen U) (s : A ⊆ U) {f : E n → V}
    (hf : ContDiffOn ℝ ∞ f U) : supported_on A fun y => α y (f y) :=
  (valuation_bound_polynomial_eval.2 n V A U f h.1 o s hf).2 (V →L[ℂ] V) V (ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ) α h

end complex_block_matrix

open complex_block_matrix in
theorem continuous_differential_of_valued_subspace : AnalyticHypotheses → chart_representation_and_extension_laws → smooth_continuation_condition → ValuedSubspaceAxioms → smooth_cutoff_condition := by
  intro _ partial_derivative_relations valuation_bound_polynomial_eval padic_value_prime_zpow n V _ _ _ G Z K c A α β sc sub tα tβ
  obtain ⟨a, a0, ha⟩ := exists_uniform_lattice_bound_1 tα
  obtain ⟨b, exi_122, hb⟩ := exists_uniform_lattice_bound_1 tβ
  obtain ⟨C, C0, hC⟩ := (padic_value_prime_zpow n V G Z K).2.2.1 c A sc tα.1 sub
  obtain ⟨-, -, add_le_mul_add_div, mul_pow_add_sq_le⟩ := partial_derivative_relations n V G Z
  refine ⟨C * a * (b * √C), by positivity, fun F M M0 hF => ?_⟩
  have cont_diff_at_smul_fderiv_apply : ∀ s, ContDiffOn ℝ ∞ (G.rep (K.ι s) c) c.target := fun s y m =>
    ((add_le_mul_add_div _ ((K.range _).1 ⟨s, rfl⟩)).2 c sc y m).1.contDiffWithinAt
  have t1 : ∀ s, supported_on A fun z => β z (G.rep (K.ι s) c z) := fun s => line_estimate_of_local_max valuation_bound_polynomial_eval tβ c.open_target sub (cont_diff_at_smul_fderiv_apply s)
  have t2 : ∀ s, supported_on A fun y => α y (F (fun z => β z (G.rep (K.ι s) c z)) y) := fun s => by
    obtain ⟨A', t⟩ := (hF A _ (t1 s)).1
    exact line_estimate_of_local_max valuation_bound_polynomial_eval tα isOpen_univ (Set.subset_univ _) t.2.1.contDiffOn
  have ex : ∀ s, ∃ s', K.ι s' = paired_representation_product_bound G c α F β (K.ι s) := fun s => (K.range _).2 (mul_pow_add_sq_le c A _ sc sub (t2 s)).1
  choose T hT using ex
  have lin : ∀ (k : ℂ) s s', T (k • s + s') = k • T s + T s' := fun k s s' => K.inj (by
    have e : (fun z => β z (G.rep (K.ι (k • s + s')) c z)) =
        k • (fun z => β z (G.rep (K.ι s) c z)) + fun z => β z (G.rep (K.ι s') c z) := by
      funext z
      simp only [ExteriorOperatorData.rep, map_add, map_smul, Pi.add_apply, Pi.smul_apply]
    rw [map_add, map_smul, hT, hT, hT, paired_representation_product_bound, paired_representation_product_bound, paired_representation_product_bound, e, (hF A _ (t1 s)).2.2 A _ k (t1 s')]
    funext x
    by_cases m : x ∈ c.source
    · simp only [ExteriorOperatorData.ext, Pi.add_apply, Pi.smul_apply, Set.indicator_of_mem m, map_add, map_smul]
    · simp only [ExteriorOperatorData.ext, Pi.add_apply, Pi.smul_apply, Set.indicator_of_notMem m, smul_zero, add_zero])
  have z : T 0 = 0 := by
    have := lin (-1) 0 0
    rwa [smul_zero, add_zero, neg_one_smul, neg_add_cancel] at this
  let L : K.S →ₗ[ℂ] K.S :=
    { toFun := T
      map_add' := fun s s' => by simpa only [one_smul] using lin 1 s s'
      map_smul' := fun k s => by simpa only [add_zero, z, RingHom.id_apply] using lin k s 0 }
  have norm_sq_mul_pow_le_sum_of_squares : ∀ s, ‖L s‖ ≤ C * a * (b * √C) * M * ‖s‖ := fun s => by
    obtain ⟨⟨A', t⟩, h2, -⟩ := hF A _ (t1 s)
    have h1 := (hC (T s)).2 _ (t2 s) (hT s)
    have h3 := square_integral_bound_smul tα a0 ha t.2.1.continuous.continuousOn (Real.sqrt_nonneg _) (absolute_value_parts_le_one t)
    have h4 := square_integral_bound_smul tβ exi_122 hb ((cont_diff_at_smul_fderiv_apply s).continuousOn.mono sub) (b := √C * ‖s‖) (by positivity)
      (by rw [mul_pow, Real.sq_sqrt C0]; exact (hC s).1)
    refine (h1.trans (mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left
      (h2.trans (mul_le_mul_of_nonneg_left h4 M0)) a0)) C0)).trans_eq ?_
    ring
  exact ⟨L.mkContinuous _ norm_sq_mul_pow_le_sum_of_squares, L.mkContinuous_norm_le (by positivity) norm_sq_mul_pow_le_sum_of_squares, hT⟩

end ProjectiveVarieties_1.centralizes_rational_vector
