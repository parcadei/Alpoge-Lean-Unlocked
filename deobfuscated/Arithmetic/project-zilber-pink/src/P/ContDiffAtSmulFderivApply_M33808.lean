import P.FieldRangeLeOfRatiosGenerate_M36557
import P.ExistsRightInverseMinorBound_M65089
import P.MatrixBoundsOfEntrywiseApprox_M26085
import P.LinearFactorPowDvdOfWeightGap_M69060

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differential_condition_15.K
open Matrix MvPolynomial W Filter Topology

section
variable {e : ℕ} {R : Type} [CommRing R]
def det_scaled_evaluations_eq_smul (x : Fin (e + 1) → R) (l : Fin (e + 1) → Fin e → R) : R := (of fun j => (Fin.cons (x j) (l j) : Fin (e + 1) → R)).det
theorem linear_coeff_eq_mul_det (x : Fin (e + 1) → R) (l : Fin (e + 1) → Fin e → R) (h : ∀ a, l 0 a = 0) :
    det_scaled_evaluations_eq_smul x l = x 0 * (of fun j => l j.succ).det := by
  rw [det_scaled_evaluations_eq_smul, det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun a _ => by simp [h], add_zero, Fin.val_zero, pow_zero, one_mul]
  rfl
theorem linear_coeff_vector_transform (g : R) (μ : Fin e → R) (x : Fin (e + 1) → R) (l : Fin (e + 1) → Fin e → R) :
    det_scaled_evaluations_eq_smul (fun j => g * x j) (fun j a => g * l j a + x j * μ a) = g ^ (e + 1) * det_scaled_evaluations_eq_smul x l := by
  have h : det_scaled_evaluations_eq_smul (Fin.cons g μ) (Fin.cons 0 (g • (1 : Matrix (Fin e) (Fin e) R))) = g * (g • (1 : Matrix (Fin e) (Fin e) R)).det :=
    linear_coeff_eq_mul_det _ _ fun _ => rfl
  rw [det_smul, det_one, mul_one, Fintype.card_fin, ← pow_succ'] at h
  rw [← h, mul_comm]
  refine Eq.trans (congrArg det (Matrix.ext fun j a => ?_)) ((det_mul _ _).trans (congrArg _ (det_transpose _)))
  rw [mul_apply, Fin.sum_univ_succ]
  cases a using Fin.cases with
  | zero => exact ((add_eq_left.2 (Finset.sum_eq_zero fun i _ => mul_zero _)).trans (mul_comm _ _)).symm
  | succ a =>
    show g * l j a + x j * μ a = x j * μ a + ∑ i, l j i * (g * (1 : Matrix (Fin e) (Fin e) R) a i)
    simp only [one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
theorem linear_coeff_vector_expansion {κ : Type} [Fintype κ] (A : Fin (e + 1) → κ → R) (x : κ → R) (l : κ → Fin e → R) :
    det_scaled_evaluations_eq_smul (fun j => ∑ i, A j i * x i) (fun j a => ∑ i, A j i * l i a) = ∑ J : Fin (e + 1) → κ, (∏ j, A j (J j)) * det_scaled_evaluations_eq_smul (x ∘ J) (l ∘ J) := by
  classical
  have h := (detRowAlternating (n := Fin (e + 1)) (R := R)).toMultilinearMap.map_sum
    fun j i => A j i • (Fin.cons (x i) (l i) : Fin (e + 1) → R)
  simp only [MultilinearMap.map_smul_univ, smul_eq_mul] at h
  refine Eq.trans (congrArg det (Matrix.ext fun j a => ?_)) h
  cases a using Fin.cases <;> simp
theorem differentiable_eval_and_fderiv {σ : Type} [Fintype σ] {z : ℂ → σ → ℂ} {s : ℂ} {z' : σ → ℂ} (h : ∀ o, HasDerivAt (z · o) (z' o) s)
    (F : MvPolynomial σ ℂ) : HasDerivAt (fun s => eval (z s) F) (∑ o, eval (z s) (pderiv o F) * z' o) s := by
  classical
  induction F using MvPolynomial.induction_on with
  | C r => simpa using hasDerivAt_const s r
  | add p q hp hq => simpa only [map_add, add_mul, Finset.sum_add_distrib] using hp.fun_add hq
  | mul_X p o hp =>
    simp only [map_mul, eval_X]
    refine (hp.fun_mul (h o)).congr_deriv ?_
    simp only [pderiv_mul, map_add, map_mul, eval_X, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    refine congrArg₂ _ (Finset.sum_congr rfl fun _ _ => by ring) ?_
    rw [Finset.sum_eq_single o (fun i _ h => by rw [pderiv_X_of_ne h.symm]; simp) (by simp)]
    simp
end

variable {D : IsHypersurfacePresentation} {M M' k k' : ℕ} {f g : complex_coordinate_condition D.n ℝ → ℂ} {y : complex_coordinate_condition D.n ℝ}
theorem tripotent_decomposition_congr (h : D.OrthogonalTripotentDecomposition M k f) (e : ∀ y ∈ D.X, g y = f y) : D.OrthogonalTripotentDecomposition M k g := by
  refine ⟨analytic_on_complex_ball.P.mem_of_eq_on_domain h.1 e, fun γ hγ y hy => ?_⟩
  rw [e y hy, e _ (analytic_on_complex_ball.P.matrix_action_mem_of_maps_le (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level hγ) hy), h.2 γ hγ y hy]
theorem algebraic_const_mem (c : ℂ) : D.OrthogonalTripotentDecomposition M 0 fun _ => c := by
  exact ⟨(analytic_on_complex_ball.P.intertwining_condition D).algebraMap_mem c, fun _ _ _ _ => by simp⟩
theorem tripotent_decomposition_mul (h : D.OrthogonalTripotentDecomposition M k f) (h' : D.OrthogonalTripotentDecomposition M k' g) : D.OrthogonalTripotentDecomposition M (k + k') fun y => f y * g y := by
  exact ⟨(analytic_on_complex_ball.P.intertwining_condition D).mul_mem h.1 h'.1, fun γ hγ y hy => by simp only [h.2 γ hγ y hy, h'.2 γ hγ y hy]; ring⟩
theorem tripotent_decomposition_const_mul_1 (c : ℂ) (h : D.OrthogonalTripotentDecomposition M k f) : D.OrthogonalTripotentDecomposition M k fun y => c * f y := by
  simpa using tripotent_decomposition_mul (algebraic_const_mem c) h
theorem tripotent_decomposition_sum {ι : Type} (s : Finset ι) {F : ι → complex_coordinate_condition D.n ℝ → ℂ} (h : ∀ i ∈ s, D.OrthogonalTripotentDecomposition M k (F i)) : D.OrthogonalTripotentDecomposition M k fun y => ∑ i ∈ s, F i y := by
  refine ⟨Finset.sum_fn s F ▸ (analytic_on_complex_ball.P.intertwining_condition D).sum_mem fun i hi => (h i hi).1, fun γ hγ y hy => ?_⟩
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => (h i hi).2 γ hγ y hy
theorem orthogonal_decomposition_mul {ι : Type} (s : Finset ι) {F : ι → complex_coordinate_condition D.n ℝ → ℂ} {a : ι → ℕ} (h : ∀ i ∈ s, D.OrthogonalTripotentDecomposition M (a i) (F i)) :
    D.OrthogonalTripotentDecomposition M (∑ i ∈ s, a i) fun y => ∏ i ∈ s, F i y := by
  refine ⟨Finset.prod_fn s F ▸ (analytic_on_complex_ball.P.intertwining_condition D).prod_mem fun i hi => (h i hi).1, fun γ hγ y hy => ?_⟩
  simp only [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i hi => (h i hi).2 γ hγ y hy
theorem orthogonal_decomposition_pow (h : D.OrthogonalTripotentDecomposition M k f) (n : ℕ) : D.OrthogonalTripotentDecomposition M (n * k) fun y => f y ^ n := by
  simpa using orthogonal_decomposition_mul (Finset.range n) fun _ _ => h
theorem homogeneous_eval_tripotent_decomposition {σ : Type} {wt : σ → ℕ} {u : complex_coordinate_condition D.n ℝ → σ → ℂ} (h : ∀ o, D.OrthogonalTripotentDecomposition M (k * wt o) (u · o)) {P : MvPolynomial σ ℂ} {j : ℕ}
    (hP : IsWeightedHomogeneous wt P j) : D.OrthogonalTripotentDecomposition M (k * j) fun y => eval (u y) P := by
  simp only [eval_eq]
  refine tripotent_decomposition_sum _ fun μ hμ => tripotent_decomposition_const_mul_1 _ ?_
  rw [← hP (mem_support_iff.1 hμ), Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  exact orthogonal_decomposition_mul _ fun o _ => by rw [smul_eq_mul, mul_left_comm]; exact orthogonal_decomposition_pow (h o) _
theorem orthogonal_decomposition_of_dvd (h : D.OrthogonalTripotentDecomposition M k f) (d : M ∣ M') : D.OrthogonalTripotentDecomposition M' k f := by
  refine ⟨h.1, fun γ hγ => h.2 γ (Subgroup.closure_mono ?_ hγ)⟩
  rintro _ ⟨a, b⟩
  exact ⟨a, fun i j => (Int.natCast_dvd_natCast.2 d).trans (b i j)⟩

variable (D) in
def period_comparison_family : Subalgebra ℂ (complex_coordinate_condition D.n ℝ → ℂ) where
  carrier := {f | D.DifferentiablePointGerm f}
  mul_mem' := fun ⟨φ, a, b⟩ ⟨φ', a', b'⟩ => ⟨φ * φ', a.mul a', fun y hy => congrArg₂ (· * ·) (b y hy) (b' y hy)⟩
  add_mem' := fun ⟨φ, a, b⟩ ⟨φ', a', b'⟩ => ⟨φ + φ', a.add a', fun y hy => congrArg₂ (· + ·) (b y hy) (b' y hy)⟩
  algebraMap_mem' := fun r => ⟨fun _ => r, differentiableOn_const r, fun _ _ => rfl⟩
theorem differentiable_germ_eval {σ K : Type} [CommRing K] (φ : K →+* ℂ) {u : complex_coordinate_condition D.n ℝ → σ → ℂ} (h : ∀ o, D.DifferentiablePointGerm (u · o)) (P : MvPolynomial σ K) :
    D.DifferentiablePointGerm fun y => eval₂ φ (u y) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simpa using (show D.DifferentiablePointGerm fun _ => φ r from (period_comparison_family D).algebraMap_mem _)
  | add p q hp hq => simp only [eval₂_add]; exact (period_comparison_family D).add_mem hp hq
  | mul_X p o hp => simp only [eval₂_mul, eval₂_X]; exact (period_comparison_family D).mul_mem hp (h o)

variable (D) in
structure ConvexCoordinateChart (β : Fin (differential_anticommutes_with_action D) → complex_coordinate_condition D.n ℂ) (cd : complex_coordinate_condition D.n ℝ → Fin (differential_anticommutes_with_action D) → ℂ) : Prop where
  bs : AnalyticParametrization D β
  op : IsOpen (characteristic_locus D β)
  commuting_span_involution_bound : Convex ℝ (characteristic_locus D β)
  cp : ContinuousOn (field_range_le_of_ratios_generate D β) (characteristic_locus D β)
  cc : ContinuousOn cd D.X
  co : ∀ y ∈ D.X, ∑ i, cd y i • β i = D.co D.y₀ y
  mem : ∀ v ∈ characteristic_locus D β, field_range_le_of_ratios_generate D β v ∈ D.X ∧ cd (field_range_le_of_ratios_generate D β v) = v
  inv : ∀ y ∈ D.X, cd y ∈ characteristic_locus D β ∧ field_range_le_of_ratios_generate D β (cd y) = y
variable {β : Fin (differential_anticommutes_with_action D) → complex_coordinate_condition D.n ℂ} {cd : complex_coordinate_condition D.n ℝ → Fin (differential_anticommutes_with_action D) → ℂ}
theorem ex (h : unit_valuation_locus_realization) (hβ : AnalyticParametrization D β) : ∃ cd, ConvexCoordinateChart D β cd := by
  obtain ⟨-, inj, h1⟩ := h D
  obtain ⟨a, b, -, c, cd, d, e⟩ := h1 β hβ
  refine ⟨cd, hβ, a, b, c, d, e, fun v wed_100 => ?_, fun y hy => ⟨⟨y, hy, (e y hy).symm⟩, ?_⟩⟩
  · obtain ⟨h2, h3⟩ := Function.invFunOn_pos (f := D.co D.y₀) (s := D.X) wed_100
    exact ⟨h2, hβ.1.fintypeLinearCombination_injective ((e _ h2).trans h3)⟩
  · rw [field_range_le_of_ratios_generate, e y hy]
    exact inj.leftInvOn_invFunOn hy
variable (c : ConvexCoordinateChart D β cd)
include c
theorem ConvexCoordinateChart.integral_of_derivation_valuation_bounds : D.DifferentiablePointGerm f ↔ DifferentiableOn ℂ (fun v => f (field_range_le_of_ratios_generate D β v)) (characteristic_locus D β) := by
  refine ⟨fun ⟨φ, a, b⟩ => ?_, fun h => ?_⟩
  · refine (a.comp (f := fun v : Fin (differential_anticommutes_with_action D) → ℂ => ∑ i, v i • β i) (by fun_prop) fun v wed_100 => wed_100).congr fun v wed_100 => ?_
    rw [b _ (c.mem v wed_100).1, ← c.co _ (c.mem v wed_100).1, (c.mem v wed_100).2]
    rfl
  · obtain ⟨l, e⟩ := (Fintype.linearCombination ℂ β).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 c.bs.1.fintypeLinearCombination_injective)
    have e' : ∀ y ∈ D.X, l (D.co D.y₀ y) = cd y := fun y hy => by
      rw [← c.co y hy]; exact LinearMap.congr_fun e _
    exact ⟨fun ξ => f (field_range_le_of_ratios_generate D β (l ξ)), h.comp l.toContinuousLinearMap.differentiableOn (by
      rintro _ ⟨y, hy, rfl⟩; exact (e' y hy).symm ▸ (c.inv y hy).1), fun y hy => by simp only [e' y hy, (c.inv y hy).2]⟩
theorem ConvexCoordinateChart.ana_103 (h : D.DifferentiablePointGerm f) : AnalyticOnNhd ℂ (fun v => f (field_range_le_of_ratios_generate D β v)) (characteristic_locus D β) := by
  exact fun v wed_100 => Sym_100.AnalyticDerivatives_1.ana_103 (c.integral_of_derivation_valuation_bounds.1 h) (c.op.mem_nhds wed_100)
theorem ConvexCoordinateChart.continuous_at_gram_of_coordinates (h : D.DifferentiablePointGerm f) : ContinuousOn f D.X := by
  exact ((c.integral_of_derivation_valuation_bounds.1 h).continuousOn.comp c.cc fun y hy => (c.inv y hy).1).congr fun y hy => congrArg f (c.inv y hy).2.symm
theorem ConvexCoordinateChart.coordinate_derivative_eq_chart_deriv (hy : y ∈ D.X) (i : Fin (differential_anticommutes_with_action D)) (f : complex_coordinate_condition D.n ℝ → ℂ) :
    deriv_eval_eq_sum_linear_coeff_mul_deriv D (β i) f y = deriv (fun s : ℂ => f (field_range_le_of_ratios_generate D β (cd y + s • Pi.single i 1))) 0 := by
  simp [deriv_eval_eq_sum_linear_coeff_mul_deriv, field_range_le_of_ratios_generate, add_smul, Finset.sum_add_distrib, c.co y hy, Pi.single_apply, ite_smul]
theorem ConvexCoordinateChart.fderiv_coordinate_change (hy : y ∈ D.X) (i : Fin (differential_anticommutes_with_action D)) (h : DifferentiableAt ℂ (fun v => f (field_range_le_of_ratios_generate D β v)) (cd y)) :
    HasDerivAt (fun s : ℂ => f (field_range_le_of_ratios_generate D β (cd y + s • Pi.single i 1)))
      (fderiv ℂ (fun v => f (field_range_le_of_ratios_generate D β v)) (cd y) (Pi.single i 1)) 0 := by
  exact h.hasFDerivAt.hasLineDerivAt (Pi.single i 1)
theorem ConvexCoordinateChart.fderiv_block_component (h : D.DifferentiablePointGerm f) (hy : y ∈ D.X) (i : Fin (differential_anticommutes_with_action D)) :
    deriv_eval_eq_sum_linear_coeff_mul_deriv D (β i) f y = fderiv ℂ (fun v => f (field_range_le_of_ratios_generate D β v)) (cd y) (Pi.single i 1) := by
  rw [c.coordinate_derivative_eq_chart_deriv hy, (c.fderiv_coordinate_change hy i (c.ana_103 h _ (c.inv y hy).1).differentiableAt).deriv]
theorem ConvexCoordinateChart.is_unit_of_invertible_change (h : D.DifferentiablePointGerm f) (hy : y ∈ D.X) (i : Fin (differential_anticommutes_with_action D)) :
    HasDerivAt (fun s : ℂ => f (field_range_le_of_ratios_generate D β (cd y + s • Pi.single i 1))) (deriv_eval_eq_sum_linear_coeff_mul_deriv D (β i) f y) 0 := by
  exact c.fderiv_block_component h hy i ▸ c.fderiv_coordinate_change hy i (c.ana_103 h _ (c.inv y hy).1).differentiableAt
theorem ConvexCoordinateChart.directional_derivative_congr (e : ∀ y ∈ D.X, f y = g y) (hy : y ∈ D.X) (i : Fin (differential_anticommutes_with_action D)) : deriv_eval_eq_sum_linear_coeff_mul_deriv D (β i) f y = deriv_eval_eq_sum_linear_coeff_mul_deriv D (β i) g y := by
  rw [c.coordinate_derivative_eq_chart_deriv hy, c.coordinate_derivative_eq_chart_deriv hy]
  refine EventuallyEq.deriv_eq ?_
  have : Tendsto (fun s : ℂ => cd y + s • (Pi.single i 1 : Fin (differential_anticommutes_with_action D) → ℂ)) (𝓝 0) (𝓝 (cd y)) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [this.eventually (c.op.mem_nhds (c.inv y hy).1)] with s hs
  exact e _ (c.mem _ hs).1
theorem ConvexCoordinateChart.directional_derivative_eval_eq_sum {σ : Type} [Fintype σ] {u : complex_coordinate_condition D.n ℝ → σ → ℂ} (h : ∀ o, D.DifferentiablePointGerm (u · o)) (P : MvPolynomial σ ℂ) (hy : y ∈ D.X)
    (i : Fin (differential_anticommutes_with_action D)) : deriv_eval_eq_sum_linear_coeff_mul_deriv D (β i) (fun x => eval (u x) P) y = ∑ o, eval (u y) (pderiv o P) * deriv_eval_eq_sum_linear_coeff_mul_deriv D (β i) (u · o) y := by
  rw [c.coordinate_derivative_eq_chart_deriv hy, (differentiable_eval_and_fderiv (z := fun s => u (field_range_le_of_ratios_generate D β (cd y + s • Pi.single i 1))) (fun o => c.is_unit_of_invertible_change (h o) hy i) P).deriv,
    zero_smul, add_zero, (c.inv y hy).2]
theorem ConvexCoordinateChart.coordinate_derivative_product_rule (h : D.DifferentiablePointGerm f) (h' : D.DifferentiablePointGerm g) (hy : y ∈ D.X) (i : Fin (differential_anticommutes_with_action D)) :
    deriv_eval_eq_sum_linear_coeff_mul_deriv D (β i) (fun x => f x * g x) y = f y * deriv_eval_eq_sum_linear_coeff_mul_deriv D (β i) g y + g y * deriv_eval_eq_sum_linear_coeff_mul_deriv D (β i) f y := by
  rw [c.coordinate_derivative_eq_chart_deriv hy, ((c.is_unit_of_invertible_change h hy i).fun_mul (c.is_unit_of_invertible_change h' hy i)).deriv, zero_smul, add_zero, (c.inv y hy).2]
  ring
theorem ConvexCoordinateChart.deriv_eval_sum_mul {σ : Type} [Fintype σ] {u : complex_coordinate_condition D.n ℝ → σ → ℂ} (h : ∀ o, D.DifferentiablePointGerm (u · o)) (a : σ → ℂ) (hy : y ∈ D.X)
    (i : Fin (differential_anticommutes_with_action D)) : deriv_eval_eq_sum_linear_coeff_mul_deriv D (β i) (fun x => ∑ o, a o * u x o) y = ∑ o, a o * deriv_eval_eq_sum_linear_coeff_mul_deriv D (β i) (u · o) y := by
  rw [c.coordinate_derivative_eq_chart_deriv hy, (HasDerivAt.fun_sum fun o _ => (c.is_unit_of_invertible_change (h o) hy i).const_mul (a o)).deriv]
theorem ConvexCoordinateChart.differentiable_germ_directional_derivative (h : D.DifferentiablePointGerm f) (i : Fin (differential_anticommutes_with_action D)) : D.DifferentiablePointGerm (deriv_eval_eq_sum_linear_coeff_mul_deriv D (β i) f) := by
  refine c.integral_of_derivation_valuation_bounds.2 ((((c.ana_103 h).fderiv.differentiableOn).clm_apply (differentiableOn_const (Pi.single i 1))).congr fun v wed_100 => ?_)
  rw [c.fderiv_block_component h (c.mem v wed_100).1, (c.mem v wed_100).2]
theorem ConvexCoordinateChart.expand_product_linear_forms {κ : Type} [Fintype κ] {z : complex_coordinate_condition D.n ℝ → κ → ℂ} (h : ∀ i, D.DifferentiablePointGerm (z · i)) (A : Fin (differential_anticommutes_with_action D + 1) → κ → ℂ)
    (hy : y ∈ D.X) : exists_auxiliary_polynomial_degree_bound D β (fun x j => ∑ i, A j i * z x i) y =
      ∑ J : Fin (differential_anticommutes_with_action D + 1) → κ, (∏ j, A j (J j)) * exists_auxiliary_polynomial_degree_bound D β (fun x => z x ∘ J) y := by
  refine Eq.trans ?_ (linear_coeff_vector_expansion A (z y) fun i a => deriv_eval_eq_sum_linear_coeff_mul_deriv D (β a) (z · i) y)
  simp only [exists_auxiliary_polynomial_degree_bound, det_scaled_evaluations_eq_smul, c.deriv_eval_sum_mul h _ hy]
theorem ConvexCoordinateChart.det_scaled_derivations {s : complex_coordinate_condition D.n ℝ → Fin (differential_anticommutes_with_action D + 1) → ℂ} (h : ∀ j, D.DifferentiablePointGerm (s · j)) (hg : D.DifferentiablePointGerm g) (hy : y ∈ D.X) :
    exists_auxiliary_polynomial_degree_bound D β (fun x j => g x * s x j) y = g y ^ (differential_anticommutes_with_action D + 1) * exists_auxiliary_polynomial_degree_bound D β s y := by
  refine Eq.trans ?_ (linear_coeff_vector_transform (g y) (fun a => deriv_eval_eq_sum_linear_coeff_mul_deriv D (β a) g y) (s y) fun j a => deriv_eval_eq_sum_linear_coeff_mul_deriv D (β a) (s · j) y)
  simp only [exists_auxiliary_polynomial_degree_bound, det_scaled_evaluations_eq_smul, c.coordinate_derivative_product_rule hg (h _) hy]
theorem ConvexCoordinateChart.eq_of_power_products_eq {ι : Type} [Countable ι] (F : ι → complex_coordinate_condition D.n ℝ → ℂ) (h : ∀ i, D.DifferentiablePointGerm (F i)) :
    ∃ y ∈ D.X, ∀ i, F i y = 0 → ∀ x ∈ D.X, F i x = 0 := by
  have := c.op.locallyCompactSpace
  have : Nonempty (characteristic_locus D β) := ⟨⟨_, (c.inv _ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients).1⟩⟩
  obtain ⟨v, wed_100⟩ := (dense_iInter_of_isOpen (f := fun i : {i // ¬∀ x ∈ D.X, F i x = 0} => {v : characteristic_locus D β | F i (field_range_le_of_ratios_generate D β v) ≠ 0})
    (fun i => isOpen_ne_fun (c.integral_of_derivation_valuation_bounds.1 (h i)).continuousOn.restrict continuous_const) fun i v => by_contra fun hn => i.2 fun x hx => by
      rw [mem_closure_iff_frequently, not_frequently] at hn
      have h1 : ∀ᶠ w in 𝓝 v.1, F i (field_range_le_of_ratios_generate D β w) = 0 := by
        rw [← c.op.isOpenEmbedding_subtypeVal.map_nhds_eq]
        exact hn.mono fun w hw => not_not.1 hw
      rw [← (c.inv x hx).2]
      exact (c.ana_103 (h i)).eqOn_zero_of_preconnected_of_eventuallyEq_zero c.commuting_span_involution_bound.isPreconnected v.2 h1 (c.inv x hx).1).nonempty
  exact ⟨_, (c.mem _ v.2).1, fun i h0 => by_contra fun hn => Set.mem_iInter.1 wed_100 ⟨i, hn⟩ h0⟩
theorem ConvexCoordinateChart.det_pow_mul_prod_det_eq (h : D.DifferentiablePointGerm f) (h' : D.DifferentiablePointGerm g) (e : ∀ y ∈ D.X, f y * g y = 0) : (∀ y ∈ D.X, f y = 0) ∨ ∀ y ∈ D.X, g y = 0 := by
  obtain ⟨y, hy, h1⟩ := c.eq_of_power_products_eq (fun b : Bool => cond b f g) fun b => by cases b <;> assumption
  exact (mul_eq_zero.1 (e y hy)).imp (h1 true) (h1 false)
theorem ConvexCoordinateChart.cont_diff_at_smul_fderiv_apply {r w Δ : ℕ} {z : complex_coordinate_condition D.n ℝ → Fin r → ℂ} (E : TaggedMatrixPreservation D M w z Δ) (M0 : 0 < M') (com_109 : 0 < k) {σ : Type} {wt : σ → ℕ}
    {u : complex_coordinate_condition D.n ℝ → σ → ℂ} (h : ∀ o, D.OrthogonalTripotentDecomposition M' (k * wt o) (u · o)) {Q Q' : ℕ} {S : Set _} (hS : coordinate_set_bound_1 D M' Q' S) (hQ : k * Q ≤ Q')
    {B : ℝ} (hB : ∀ y ∈ S, ∃ l : ℂ, l ≠ 0 ∧ ∀ i, BoundedAlgebraicInteger B (l ^ wt i * u y i)) {Δ' : ℕ} (hΔ : Δ * M' ^ D.n ^ 2 * k ^ differential_anticommutes_with_action D ≤ Δ') :
    WeightedIrreducibilityBounds D.X wt u (differential_anticommutes_with_action D) Δ' Q B := by
  refine ⟨fun j j' P P' a b e => c.det_pow_mul_prod_det_eq (homogeneous_eval_tripotent_decomposition h a).1.1 (homogeneous_eval_tripotent_decomposition h b).1.1 fun y hy => (map_mul _ _ _).symm.trans (e y hy),
    fun j n P a b => (E.dim M' _ n _ M0 (fun i => homogeneous_eval_tripotent_decomposition h (a i)) b).trans (le_trans ?_ (Nat.mul_le_mul_right _ hΔ)),
    S, hS.1, hB, fun j hj P a => hS.2 _ ((Nat.mul_le_mul_left k hj).trans hQ) _ (homogeneous_eval_tripotent_decomposition h a)⟩
  rw [mul_assoc _ (k ^ _), ← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by rw [mul_add]; omega) _)

end finite_scale_index.polynomial_differential_condition_15.K
