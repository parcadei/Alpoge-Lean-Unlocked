import P.HomogeneousEliminationData_M21129

set_option autoImplicit false
noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder

namespace ProjectiveVarieties_1.centralizes_rational_vector.first_variable_not_mem_ideal
variable {n N : ℕ}
theorem bilinear_transform_identity (x u v : E N) : matrix_family_bilinear_form x (u + v) = matrix_family_bilinear_form x u + matrix_family_bilinear_form x v := dotProduct_add _ _ _
theorem bilinear_form_smul_invariant (x : E N) (a : ℂ) (u : E N) : matrix_family_bilinear_form x (a • u) = a * matrix_family_bilinear_form x u := dotProduct_smul _ _ _
theorem star_bilinear_form_eq_swap (x y : E N) : star (matrix_family_bilinear_form x y) = matrix_family_bilinear_form y x := by simp [matrix_family_bilinear_form, dotProduct, mul_comm]
theorem matrix_family_form_add_left (x u v : E N) : matrix_family_bilinear_form (u + v) x = matrix_family_bilinear_form u x + matrix_family_bilinear_form v x := by rw [← star_bilinear_form_eq_swap, bilinear_transform_identity, star_add, star_bilinear_form_eq_swap, star_bilinear_form_eq_swap]
theorem matrix_smul_left (x : E N) (a : ℂ) (u : E N) : matrix_family_bilinear_form (a • u) x = star a * matrix_family_bilinear_form u x := by rw [← star_bilinear_form_eq_swap, bilinear_form_smul_invariant, star_mul', star_bilinear_form_eq_swap]
theorem bilinear_self_pos {x : E N} (h : x ≠ 0) : 0 < matrix_family_bilinear_form x x := dotProduct_star_self_pos_iff.2 h
def OrthogonalTripotentDecomposition (x₀ x u' : E N) : E N →ₗ[ℂ] ℂ where
  toFun u := matrix_family_bilinear_form u' u / matrix_family_bilinear_form x₀ x - matrix_family_bilinear_form x₀ u * matrix_family_bilinear_form u' x / matrix_family_bilinear_form x₀ x ^ 2
  map_add' u v := by rw [bilinear_transform_identity, bilinear_transform_identity]; ring
  map_smul' a u := by rw [bilinear_form_smul_invariant, bilinear_form_smul_invariant, RingHom.id_apply, smul_eq_mul]; ring
theorem orthogonal_projection_self_eq_zero {x₀ x : E N} (h : matrix_family_bilinear_form x₀ x ≠ 0) (u' : E N) : OrthogonalTripotentDecomposition x₀ x u' x = 0 := by
  show matrix_family_bilinear_form u' x / matrix_family_bilinear_form x₀ x - matrix_family_bilinear_form x₀ x * matrix_family_bilinear_form u' x / matrix_family_bilinear_form x₀ x ^ 2 = 0
  field_simp
  ring
theorem tripotent_component_eq_sum (x₀ x u' : E N) (D : E n →L[ℂ] E N) (w : E n) : OrthogonalTripotentDecomposition x₀ x u' (D w) = ∑ j, w j * OrthogonalTripotentDecomposition x₀ x u' (D (Pi.single j 1)) := by
  conv_lhs => rw [pi_eq_sum_univ' w]
  simp only [map_sum, map_smul, smul_eq_mul]
theorem tripotent_decomposition_sum_1 {x₀ x : E N} (h : matrix_family_bilinear_form x₀ x ≠ 0) (u' : E N) (D : E n →L[ℂ] E N) (a : ℂ) (w : E n) :
    OrthogonalTripotentDecomposition x₀ x u' (a • x + D w) = ∑ j, w j * OrthogonalTripotentDecomposition x₀ x u' (D (Pi.single j 1)) := by
  rw [map_add, map_smul, orthogonal_projection_self_eq_zero h, smul_zero, zero_add, tripotent_component_eq_sum]
theorem star_analytic_pairing (x u u' : E N) : star (analytic_pairing_at x u u') = analytic_pairing_at x u' u := by
  simp only [analytic_pairing_at, star_sub, star_div₀, star_mul', star_pow, star_bilinear_form_eq_swap]
  ring
theorem analytic_pairing_basis_expansion (x v : E N) (D : E n →L[ℂ] E N) (u : E n) : analytic_pairing_at x v (D u) = ∑ l, analytic_pairing_at x v (D (Pi.single l 1)) * star (u l) := by
  rw [← star_analytic_pairing, show analytic_pairing_at x (D u) v = _ from tripotent_component_eq_sum x x v D u, star_sum]
  exact Finset.sum_congr rfl fun l _ => (star_mul _ _).trans (congrArg (· * star (u l)) (star_analytic_pairing x _ v))
theorem addition_formula_derivatives (p : E n → E N) (y w u : E n) : analytic_pairing_at (p y) (fderiv ℂ p y w) (fderiv ℂ p y u) = w ⬝ᵥ exists_local_analytic_test p y *ᵥ star u :=
  (tripotent_component_eq_sum _ _ _ _ w).trans (Finset.sum_congr rfl fun j _ => congrArg (w j * ·) (analytic_pairing_basis_expansion (p y) _ _ u))
theorem exi_104 {s : ℂ} (s0 : s ≠ 0) {x : E N} (x0 : x ≠ 0) (u u' : E N) (a b : ℂ) : analytic_pairing_at (s • x) (s • u + a • x) (s • u' + b • x) = analytic_pairing_at x u u' := by
  have r := (bilinear_self_pos x0).ne'
  have t : star s ≠ 0 := star_ne_zero.2 s0
  simp only [analytic_pairing_at, bilinear_transform_identity, matrix_family_form_add_left, bilinear_form_smul_invariant, matrix_smul_left]
  generalize star s = s' at t
  field_simp
  ring
theorem localized_indicator_weight_sub_eq {x u : E N} (x0 : x ≠ 0) (h : ∀ a : ℂ, a • x + u ≠ 0) : 0 < analytic_pairing_at x u u := by
  have r := bilinear_self_pos x0
  obtain ⟨a, z⟩ : ∃ a : ℂ, matrix_family_bilinear_form x (u + a • x) = 0 := ⟨-(matrix_family_bilinear_form x u / matrix_family_bilinear_form x x), by rw [bilinear_transform_identity, bilinear_form_smul_invariant, neg_mul, div_mul_cancel₀ _ r.ne', add_neg_cancel]⟩
  have e := exi_104 one_ne_zero x0 u u a a
  rw [one_smul, one_smul] at e
  rw [← e, analytic_pairing_at, z, zero_mul, zero_div, sub_zero, div_eq_mul_inv]
  exact mul_pos (bilinear_self_pos ((add_comm _ _).trans_ne (h a))) (RCLike.inv_pos_of_pos r)
theorem homogeneous_eval_ne_zero_and_place {M : transform_compatible n} (h : M.det ≠ 0) (b w : E n) : b ᵥ* M⁻¹ = w ↔ b = w ᵥ* M :=
  ⟨fun e => by rw [← e, vecMul_vecMul, nonsing_inv_mul _ h.isUnit, vecMul_one], fun e => by rw [e, vecMul_vecMul, mul_nonsing_inv _ h.isUnit, vecMul_one]⟩

section
variable {𝕜 X : Type} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] [NormedAddCommGroup X] [NormedSpace 𝕜 X] {k : WithTop ℕ∞} {y : X} {M : X → transform_compatible n}
theorem cont_diff_at_det (h : ∀ i j, ContDiffAt 𝕜 k (M · i j) y) : ContDiffAt 𝕜 k (fun z => (M z).det) y := by
  simp only [det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => h _ _)
theorem cont_diff_at_vec_mul_inv (h : ∀ i j, ContDiffAt 𝕜 k (M · i j) y) (d : (M y).det ≠ 0) {b : X → E n} (hb : ∀ i, ContDiffAt 𝕜 k (b · i) y) (j : Fin n) :
    ContDiffAt 𝕜 k (fun z => (b z ᵥ* (M z)⁻¹) j) y := by
  show ContDiffAt 𝕜 k (fun z => ∑ i, b z i * (M z)⁻¹ i j) y
  refine ContDiffAt.sum fun i _ => (hb i).mul ?_
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
  refine ((cont_diff_at_det h).inv d).mul (cont_diff_at_det fun i' j' => ?_)
  simp only [updateRow_apply]
  split_ifs
  · exact contDiffAt_const
  · exact h _ _
theorem cont_diff_at_orthogonal_projection {x₀ x u u' : X → E N} (h : ∀ a ∈ [x₀, u'], ∀ b ∈ [x, u], ContDiffAt 𝕜 k (fun z => matrix_family_bilinear_form (a z) (b z)) y) (r : matrix_family_bilinear_form (x₀ y) (x y) ≠ 0) :
    ContDiffAt 𝕜 k (fun z => OrthogonalTripotentDecomposition (x₀ z) (x z) (u' z) (u z)) y := by
  have a := (h x₀ (by simp) x (by simp)).inv r
  have e : (fun z => OrthogonalTripotentDecomposition (x₀ z) (x z) (u' z) (u z)) = fun z => matrix_family_bilinear_form (u' z) (u z) * (matrix_family_bilinear_form (x₀ z) (x z))⁻¹ - matrix_family_bilinear_form (x₀ z) (u z) * matrix_family_bilinear_form (u' z) (x z) * (matrix_family_bilinear_form (x₀ z) (x z))⁻¹ ^ 2 :=
    funext fun z => by rw [inv_pow, ← div_eq_mul_inv, ← div_eq_mul_inv]; rfl
  rw [e]
  exact ((h u' (by simp) u (by simp)).mul a).sub (((h x₀ (by simp) u (by simp)).mul (h u' (by simp) x (by simp))).mul (a.pow 2))
end

variable {p Y f g : E n → E N} {y : E n}
theorem smooth_bilinear_pairing (hf : ContDiffAt ℝ ∞ f y) (hg : ContDiffAt ℝ ∞ g y) : ContDiffAt ℝ ∞ (fun z => matrix_family_bilinear_form (f z) (g z)) y :=
  ContDiffAt.sum (s := Finset.univ) (f := fun i z => conjCLE (f z i) * g z i) fun i _ =>
    (conjCLE.contDiff.contDiffAt.comp y (contDiffAt_pi.1 hf i)).mul (contDiffAt_pi.1 hg i)
theorem cont_diff_at_bilinear_form (x : E N) (hg : AnalyticAt ℂ g y) : ContDiffAt ℂ ω (fun z => matrix_family_bilinear_form x (g z)) y :=
  ContDiffAt.sum (s := Finset.univ) (f := fun i z => star (x i) * g z i) fun i _ => contDiffAt_const.mul (contDiffAt_pi.1 hg.contDiffAt i)
theorem analytic_implies_real_smooth (h : AnalyticAt ℂ f y) : ContDiffAt ℝ ∞ f y := h.contDiffAt.restrict_scalars ℝ
theorem analytic_at_coordinate_derivative (h : AnalyticAt ℂ p y) (j : Fin n) : AnalyticAt ℂ (exists_polynomial_eval_sum_det p · j) y :=
  ((ContinuousLinearMap.apply ℂ (E N) (Pi.single j 1 : E n)).analyticAt _).comp h.fderiv
theorem smooth_analytic_pairing_component (hp : AnalyticAt ℂ p y) (p0 : p y ≠ 0) (hf : ContDiffAt ℝ ∞ f y) (l : Fin n) : ContDiffAt ℝ ∞ (fun z => analytic_pairing_at (p z) (f z) (exists_polynomial_eval_sum_det p z l)) y := by
  have a := analytic_implies_real_smooth hp
  have b := analytic_implies_real_smooth (analytic_at_coordinate_derivative hp l)
  refine cont_diff_at_orthogonal_projection (x₀ := p) (x := p) (u := f) (u' := (exists_polynomial_eval_sum_det p · l)) ?_ (bilinear_self_pos p0).ne'
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨smooth_bilinear_pairing a a, smooth_bilinear_pairing a hf⟩, smooth_bilinear_pairing b a, smooth_bilinear_pairing b hf⟩
theorem cont_diff_at_tripotent_component (hp : AnalyticAt ℂ p y) (p0 : p y ≠ 0) (hf : AnalyticAt ℂ f y) (u' : E N) : ContDiffAt ℂ ω (fun z => OrthogonalTripotentDecomposition (p y) (p z) u' (f z)) y := by
  refine cont_diff_at_orthogonal_projection (x₀ := fun _ => p y) (x := p) (u := f) (u' := fun _ => u') ?_ (bilinear_self_pos p0).ne'
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨cont_diff_at_bilinear_form _ hp, cont_diff_at_bilinear_form _ hf⟩, cont_diff_at_bilinear_form _ hp, cont_diff_at_bilinear_form _ hf⟩
theorem fderiv_matrix_bilinear_form (hf : AnalyticAt ℂ f y) (hg : AnalyticAt ℂ g y) : ∃ L : E n →L[ℝ] ℂ, HasFDerivAt (fun z => matrix_family_bilinear_form (f z) (g z)) L y ∧
    ∀ v, L v = matrix_family_bilinear_form (fderiv ℂ f y v) (g y) + matrix_family_bilinear_form (f y) (fderiv ℂ g y v) := by
  have a := hasFDerivAt_pi'.1 (hf.differentiableAt.hasFDerivAt.restrictScalars ℝ)
  have b := hasFDerivAt_pi'.1 (hg.differentiableAt.hasFDerivAt.restrictScalars ℝ)
  refine ⟨_, HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (conjCLE.hasFDerivAt.comp y (a i)).fun_mul (b i), fun v => ?_⟩
  rw [_root_.sum_apply, matrix_family_bilinear_form, matrix_family_bilinear_form, dotProduct, dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  show star (f y i) * fderiv ℂ g y v i + g y i * star (fderiv ℂ f y v i) = star (fderiv ℂ f y v i) * g y i + star (f y i) * fderiv ℂ g y v i
  ring
theorem exists_germ_determinant_bound (hp : AnalyticAt ℂ p y) (p0 : p y ≠ 0) (hg : AnalyticAt ℂ g y) (l : Fin n) :
    exists_simple_lie_algebra_realization l (fun z => matrix_family_bilinear_form (p z) (g z) / matrix_family_bilinear_form (p z) (p z)) y = analytic_pairing_at (p y) (g y) (exists_polynomial_eval_sum_det p y l) ∧
    dependent_pair_germ_bound l (fun z => matrix_family_bilinear_form (p z) (g z) / matrix_family_bilinear_form (p z) (p z)) y = matrix_family_bilinear_form (p y) (exists_polynomial_eval_sum_det g y l) / matrix_family_bilinear_form (p y) (p y) - matrix_family_bilinear_form (p y) (g y) * matrix_family_bilinear_form (p y) (exists_polynomial_eval_sum_det p y l) / matrix_family_bilinear_form (p y) (p y) ^ 2 := by
  have r := (bilinear_self_pos p0).ne'
  obtain ⟨A, hA, eA⟩ := fderiv_matrix_bilinear_form hp hg
  obtain ⟨R, hR, projection_relations_vanish⟩ := fderiv_matrix_bilinear_form hp hp
  have h := (hA.fun_mul ((hasDerivAt_inv r).comp_hasFDerivAt y hR)).fderiv
  have e : ∀ v, fderiv ℝ (fun z => matrix_family_bilinear_form (p z) (g z) / matrix_family_bilinear_form (p z) (p z)) y v = matrix_family_bilinear_form (p y) (g y) * (-(matrix_family_bilinear_form (p y) (p y) ^ 2)⁻¹ * R v) + (matrix_family_bilinear_form (p y) (p y))⁻¹ * A v := fun v => by
    simp only [div_eq_mul_inv]
    exact congrArg (· v) h
  have s : (Pi.single l I : E n) = I • (Pi.single l 1 : E n) := funext fun i => by simp [Pi.single_apply]
  have e1 := e (Pi.single l 1)
  have e2 := e (Pi.single l I)
  rw [eA, projection_relations_vanish] at e1 e2
  conv_rhs at e2 => rw [s, map_smul, map_smul, matrix_smul_left, matrix_smul_left, bilinear_form_smul_invariant, bilinear_form_smul_invariant, show star I = -I from conj_I]
  constructor
  · refine (congrArg₂ (fun a b : ℂ => 1 / 2 * (a + I * b)) e1 e2).trans ?_
    simp only [analytic_pairing_at, exists_polynomial_eval_sum_det]
    linear_combination (matrix_family_bilinear_form (p y) (g y) * (matrix_family_bilinear_form (p y) (p y) ^ 2)⁻¹ * (matrix_family_bilinear_form (fderiv ℂ p y (Pi.single l 1)) (p y) - matrix_family_bilinear_form (p y) (fderiv ℂ p y (Pi.single l 1))) +
      (matrix_family_bilinear_form (p y) (p y))⁻¹ * (matrix_family_bilinear_form (p y) (fderiv ℂ g y (Pi.single l 1)) - matrix_family_bilinear_form (fderiv ℂ p y (Pi.single l 1)) (g y))) / 2 * I_mul_I
  · refine (congrArg₂ (fun a b : ℂ => 1 / 2 * (a - I * b)) e1 e2).trans ?_
    simp only [exists_polynomial_eval_sum_det]
    linear_combination -(matrix_family_bilinear_form (p y) (g y) * (matrix_family_bilinear_form (p y) (p y) ^ 2)⁻¹ * (matrix_family_bilinear_form (fderiv ℂ p y (Pi.single l 1)) (p y) - matrix_family_bilinear_form (p y) (fderiv ℂ p y (Pi.single l 1))) +
      (matrix_family_bilinear_form (p y) (p y))⁻¹ * (matrix_family_bilinear_form (p y) (fderiv ℂ g y (Pi.single l 1)) - matrix_family_bilinear_form (fderiv ℂ p y (Pi.single l 1)) (g y))) / 2 * I_mul_I
theorem exists_continuous_polynomial_divided_difference (hp : AnalyticAt ℂ p y) (j k : Fin n) : exists_polynomial_eval_sum_det (exists_polynomial_eval_sum_det p · j) y k = exists_polynomial_eval_sum_det (exists_polynomial_eval_sum_det p · k) y j := by
  have e : ∀ j k : Fin n, exists_polynomial_eval_sum_det (exists_polynomial_eval_sum_det p · j) y k = fderiv ℂ (fderiv ℂ p) y (Pi.single k 1) (Pi.single j 1) := fun j k =>
    congrArg (· (Pi.single k 1)) ((ContinuousLinearMap.apply ℂ (E N) (Pi.single j 1 : E n)).hasFDerivAt.comp y hp.fderiv.differentiableAt.hasFDerivAt).fderiv
  rw [e, e]
  exact hp.contDiffAt.isSymmSndFDerivAt_of_omega _ _

variable (h : parametrized_analytic_family_condition p y)
include h
theorem nz : p y ≠ 0 := fun z => one_ne_zero (h.2 1 0 (by rw [z, smul_zero, map_zero, add_zero])).1
theorem deriv_eval_eq_sum_linear_coeff_mul_deriv : (exists_local_analytic_test p y).PosDef := by
  refine posDef_iff_dotProduct_mulVec.2 ⟨Matrix.ext fun i j => star_analytic_pairing _ _ _, fun w wei_121 => ?_⟩
  have := localized_indicator_weight_sub_eq (nz h) (u := fderiv ℂ p y (star w)) fun a z => wei_121 (star_eq_zero.1 (h.2 a _ z).2)
  rwa [addition_formula_derivatives, star_star] at this
theorem det_eq_vandermonde_sum : (exists_local_analytic_test p y).det ≠ 0 := ((isUnit_iff_isUnit_det _).1 (deriv_eval_eq_sum_linear_coeff_mul_deriv h).isUnit).ne_zero
theorem smooth_local_analytic_entry (i j : Fin n) : ContDiffAt ℝ ∞ (exists_local_analytic_test p · i j) y := smooth_analytic_pairing_component h.1 (nz h) (analytic_implies_real_smooth (analytic_at_coordinate_derivative h.1 i)) j
theorem ev : ∀ᶠ z in 𝓝 y, parametrized_analytic_family_condition p z := by
  filter_upwards [h.1.eventually_analyticAt, h.1.continuousAt.eventually_ne (nz h), (cont_diff_at_det (smooth_local_analytic_entry h)).continuousAt.eventually_ne (det_eq_vandermonde_sum h)] with z a b c
  refine ⟨a, fun t w e => ?_⟩
  have : (0 : E n) = w ᵥ* exists_local_analytic_test p z := funext fun l => (map_zero _).symm.trans ((congrArg (OrthogonalTripotentDecomposition (p z) (p z) (exists_polynomial_eval_sum_det p z l)) e).symm.trans (tripotent_decomposition_sum_1 (bilinear_self_pos b).ne' _ _ t w))
  have wei_121 : w = 0 := ((homogeneous_eval_ne_zero_and_place c 0 w).2 this).symm.trans (zero_vecMul _)
  rw [wei_121, map_zero, add_zero] at e
  exact ⟨(smul_eq_zero.1 e).resolve_right b, wei_121⟩
theorem exists_product_coeff_of_bounded_degree (Y : E n → E N) (w : E n) : eval_and_directional_vanish_of_mem_span p Y y = w ↔ ∀ u, analytic_pairing_at (p y) (Y y - fderiv ℂ p y w) (fderiv ℂ p y u) = 0 := by
  have e : ∀ l, analytic_pairing_at (p y) (Y y - fderiv ℂ p y w) (exists_polynomial_eval_sum_det p y l) = analytic_pairing_at (p y) (Y y) (exists_polynomial_eval_sum_det p y l) - (w ᵥ* exists_local_analytic_test p y) l := fun l =>
    (map_sub (OrthogonalTripotentDecomposition (p y) (p y) (exists_polynomial_eval_sum_det p y l)) _ _).trans (congrArg (analytic_pairing_at (p y) (Y y) (exists_polynomial_eval_sum_det p y l) - ·) (tripotent_component_eq_sum _ _ _ _ w))
  refine (homogeneous_eval_ne_zero_and_place (det_eq_vandermonde_sum h) _ w).trans ⟨fun a u => ?_, fun a => funext fun l => sub_eq_zero.1 ((e l).symm.trans (a _))⟩
  rw [analytic_pairing_basis_expansion]
  exact Finset.sum_eq_zero fun l _ => mul_eq_zero_of_left ((e l).trans (sub_eq_zero.2 (congrFun a l))) _
theorem directional_vanishing_map_analytic_at (hY : AnalyticAt ℂ Y y) (t : ∀ᶠ z in 𝓝 y, ∃ (a : ℂ) (u : E n), Y z = a • p z + fderiv ℂ p z u) : AnalyticAt ℂ (eval_and_directional_vanish_of_mem_span p Y) y := by
  let M : E n → transform_compatible n := fun z => Matrix.of fun j l => OrthogonalTripotentDecomposition (p y) (p z) (exists_polynomial_eval_sum_det p y l) (exists_polynomial_eval_sum_det p z j)
  have hM : ∀ i j, ContDiffAt ℂ ω (M · i j) y := fun i j => cont_diff_at_tripotent_component h.1 (nz h) (analytic_at_coordinate_derivative h.1 i) _
  have d : (M y).det ≠ 0 := det_eq_vandermonde_sum h
  have a : ContDiffAt ℂ ω (fun z => (fun l => OrthogonalTripotentDecomposition (p y) (p z) (exists_polynomial_eval_sum_det p y l) (Y z)) ᵥ* (M z)⁻¹) y :=
    contDiffAt_pi.2 (cont_diff_at_vec_mul_inv hM d (b := fun z l => OrthogonalTripotentDecomposition (p y) (p z) (exists_polynomial_eval_sum_det p y l) (Y z)) fun l => cont_diff_at_tripotent_component h.1 (nz h) hY _)
  refine a.analyticAt.congr ?_
  filter_upwards [t, ev h, (cont_diff_at_det hM).continuousAt.eventually_ne d, (cont_diff_at_bilinear_form (p y) h.1).continuousAt.eventually_ne (bilinear_self_pos (nz h)).ne'] with z ⟨c, u, e⟩ i d r
  refine ((homogeneous_eval_ne_zero_and_place d _ u).2 (funext fun l => ?_)).trans ((homogeneous_eval_ne_zero_and_place (det_eq_vandermonde_sum i) _ u).2 (funext fun l => ?_)).symm
  · rw [e]
    exact tripotent_decomposition_sum_1 r _ _ c u
  · rw [e]
    exact tripotent_decomposition_sum_1 (bilinear_self_pos (nz i)).ne' _ _ c u
theorem trdeg_of_independent_coordinate_polynomials (p' Y' : E n → E N) (τ : E n → E n) (s : E n → ℂ) (a : ℂ) (h' : parametrized_analytic_family_condition p' (τ y)) (hτ : AnalyticAt ℂ τ y) (hs : AnalyticAt ℂ s y)
    (e : ∀ᶠ z in 𝓝 y, p' (τ z) = s z • p z) : exists_local_analytic_test p y = pull (fderiv ℝ τ y) (exists_local_analytic_test p' (τ y)) ∧
      (Y' (τ y) = s y • Y y + a • p y → eval_and_directional_vanish_of_mem_span p' Y' (τ y) = fderiv ℝ τ y (eval_and_directional_vanish_of_mem_span p Y y)) := by
  have e0 := e.self_of_nhds
  have s0 : s y ≠ 0 := fun z => nz h' (by rw [e0, z, zero_smul])
  have d1 := h'.1.differentiableAt.hasFDerivAt.comp y hτ.differentiableAt.hasFDerivAt
  have d2 := hs.differentiableAt.hasFDerivAt.fun_smul h.1.differentiableAt.hasFDerivAt
  have d : ∀ w, fderiv ℂ p' (τ y) (fderiv ℂ τ y w) = s y • fderiv ℂ p y w + fderiv ℂ s y w • p y := fun w =>
    congrArg (· w) (d1.unique (d2.congr_of_eventuallyEq e))
  rw [(hτ.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  refine ⟨Matrix.ext fun j l => ?_, fun split_variable_equiv => (exists_product_coeff_of_bounded_degree h' Y' (fderiv ℂ τ y (eval_and_directional_vanish_of_mem_span p Y y))).2 fun u => ?_⟩
  · have := addition_formula_derivatives p' (τ y) (fderiv ℂ τ y (Pi.single j 1)) (fderiv ℂ τ y (Pi.single l 1))
    rw [d, d, e0, exi_104 s0 (nz h)] at this
    rw [pull, Matrix.mul_assoc]
    exact this
  · have i : Function.Injective (fderiv ℂ τ y : E n →ₗ[ℂ] E n) := (injective_iff_map_eq_zero _).2 fun w z => by
      have := d w
      rw [show fderiv ℂ τ y w = 0 from z, map_zero, ← map_smul, add_comm] at this
      exact (smul_eq_zero.1 (h.2 _ _ this.symm).2).resolve_left s0
    obtain ⟨u, rfl⟩ : ∃ v, fderiv ℂ τ y v = u := LinearMap.surjective_of_injective i u
    rw [d, d, e0, split_variable_equiv, add_sub_add_comm, ← smul_sub, ← sub_smul, exi_104 s0 (nz h)]
    exact (exists_product_coeff_of_bounded_degree h Y _).1 rfl u
end ProjectiveVarieties_1.centralizes_rational_vector.first_variable_not_mem_ideal

namespace ProjectiveVarieties_1.centralizes_rational_vector
open first_variable_not_mem_ideal
theorem proof_of_analytic_regularity : elimination_analytic_regularity := by
  intro n N p Y y h
  refine ⟨first_variable_not_mem_ideal.ev h, deriv_eval_eq_sum_linear_coeff_mul_deriv h, (first_variable_not_mem_ideal.ev h).mono fun z i => ⟨contDiffAt_pi.2 fun j => ?_, fun j k => ⟨(exists_germ_determinant_bound i.1 (nz i) (analytic_at_coordinate_derivative i.1 j) k).1, ?_⟩⟩, fun w => congrArg re (addition_formula_derivatives p y w w).symm, exists_product_coeff_of_bounded_degree h Y,
    fun hY => contDiffAt_pi.2 (cont_diff_at_vec_mul_inv (smooth_local_analytic_entry h) (det_eq_vandermonde_sum h) (b := fun z l => analytic_pairing_at (p z) (Y z) (exists_polynomial_eval_sum_det p z l)) (smooth_analytic_pairing_component h.1 (nz h) hY)),
    fun hY => ⟨fun l => (exists_germ_determinant_bound h.1 (nz h) hY l).1.trans (congrFun ((homogeneous_eval_ne_zero_and_place (det_eq_vandermonde_sum h) _ _).1 (rfl : eval_and_directional_vanish_of_mem_span p Y y = _)) l), directional_vanishing_map_analytic_at h hY⟩, first_variable_not_mem_ideal.trdeg_of_independent_coordinate_polynomials h⟩
  · simp only [wedge_derivative_formula, div_eq_mul_inv]
    exact (smooth_bilinear_pairing (analytic_implies_real_smooth i.1) (analytic_implies_real_smooth (analytic_at_coordinate_derivative i.1 j))).mul ((smooth_bilinear_pairing (analytic_implies_real_smooth i.1) (analytic_implies_real_smooth i.1)).inv (bilinear_self_pos (nz i)).ne')
  · refine (exists_germ_determinant_bound i.1 (nz i) (analytic_at_coordinate_derivative i.1 j) k).2.trans (Eq.trans ?_ (exists_germ_determinant_bound i.1 (nz i) (analytic_at_coordinate_derivative i.1 k) j).2.symm)
    rw [exists_continuous_polynomial_divided_difference i.1 j k, mul_comm]
end ProjectiveVarieties_1.centralizes_rational_vector
