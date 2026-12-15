import P.AlgebraicIndependentOfAdjoinEqTop_M13512

set_option autoImplicit false

noncomputable section
namespace finite_scale_index.N.A
open Module Submodule
variable {G : Type} [LieRing G] [LieAlgebra ℝ G]

structure LocalProjectiveCoordinates (κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) (θ : G →ₗ[ℝ] G) : Prop where
  tr : ∀ x y, κ x y = LinearMap.trace ℝ G (ad x * ad y)
  sq : ∀ x, θ (θ x) = x
  lie : ∀ x y, θ ⁅x, y⁆ = ⁅θ x, θ y⁆
  iso : ∀ x y, κ (θ x) y = κ x (θ y)
  pos : ∀ x, x ≠ 0 → κ x (θ x) < 0
def ApproximateQuadraticForm (κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) (θ : G →ₗ[ℝ] G) : G →ₗ[ℝ] G →ₗ[ℝ] ℝ := -κ.compl₂ θ

namespace LocalProjectiveCoordinates
variable {κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ} {θ : G →ₗ[ℝ] G}
theorem quotient_mk_eq_of_eventually_eq (x y : G) : ApproximateQuadraticForm κ θ x y = -κ x (θ y) := rfl
variable (C : LocalProjectiveCoordinates κ θ)
include C
theorem symm (x y : G) : κ x y = κ y x := by rw [C.tr, C.tr, LinearMap.trace_mul_comm]
theorem exi_104 (a x y : G) : κ ⁅a, x⁆ y = -κ x ⁅a, y⁆ := by
  rw [C.tr, C.tr]
  exact LieModule.traceForm_apply_lie_apply' ℝ G G a x y
theorem approximate_quadratic_form_comm (x y : G) : ApproximateQuadraticForm κ θ x y = ApproximateQuadraticForm κ θ y x := by rw [quotient_mk_eq_of_eventually_eq, quotient_mk_eq_of_eventually_eq, C.symm, C.iso]
theorem approximate_quadratic_form_invariant (x y : G) : ApproximateQuadraticForm κ θ (θ x) (θ y) = ApproximateQuadraticForm κ θ x y := by rw [quotient_mk_eq_of_eventually_eq, quotient_mk_eq_of_eventually_eq, C.iso, C.sq]
theorem adjoint_complexity_bound (a x y : G) : ApproximateQuadraticForm κ θ ⁅a, x⁆ y = -ApproximateQuadraticForm κ θ x ⁅θ a, y⁆ := by rw [quotient_mk_eq_of_eventually_eq, quotient_mk_eq_of_eventually_eq, C.exi_104, C.lie, C.sq]
theorem quadratic_form_pos {x : G} (h : x ≠ 0) : 0 < ApproximateQuadraticForm κ θ x x := neg_pos.2 (C.pos x h)
theorem dot_mul_vec_nonneg_of_mem (x : G) : 0 ≤ ApproximateQuadraticForm κ θ x x := (eq_or_ne x 0).elim (fun e => by simp [e]) fun h => (C.quadratic_form_pos h).le
theorem scalar_eq_zero_of_zero_map {x : G} (h : ApproximateQuadraticForm κ θ x x = 0) : x = 0 := by_contra fun n => (C.quadratic_form_pos n).ne' h
theorem exists_uniform_bound_of_small_sq_integral (x y : G) : ApproximateQuadraticForm κ θ x y ^ 2 ≤ ApproximateQuadraticForm κ θ x x * ApproximateQuadraticForm κ θ y y := by
  have := discrim_le_zero (a := ApproximateQuadraticForm κ θ x x) (b := 2 * ApproximateQuadraticForm κ θ x y) (c := ApproximateQuadraticForm κ θ y y) fun t => by
    have := C.dot_mul_vec_nonneg_of_mem (t • x + y)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, C.approximate_quadratic_form_comm y x] at this
    linarith
  rw [discrim] at this
  linarith
theorem bracket_involution_eigenvector {h x : G} {c : ℝ} (p : θ h = -h) (e : ⁅h, x⁆ = c • x) : ⁅h, θ x⁆ = -c • θ x := by
  have := congrArg θ e
  rw [C.lie, p, neg_lie, map_smul] at this
  rw [neg_smul, ← this, neg_neg]
theorem ske_100 {h x y : G} {a b : ℝ} (p : θ h = -h) (hx : ⁅h, x⁆ = a • x) (hy : ⁅h, y⁆ = b • y) (n : a ≠ b) :
    ApproximateQuadraticForm κ θ x y = 0 := by
  have := C.adjoint_complexity_bound h x y
  simp only [p, hx, hy, neg_lie, map_neg, map_smul, LinearMap.smul_apply, smul_eq_mul, neg_neg] at this
  exact (mul_eq_mul_right_iff.1 this).resolve_left n
theorem quadratic_bracket_nonneg {e u : G} (h : ⁅e, u⁆ = 0) : 0 ≤ ApproximateQuadraticForm κ θ ⁅(-4 : ℝ) • ⁅e, θ e⁆, u⁆ u := by
  rw [smul_lie, lie_lie, h, lie_zero, sub_zero, map_smul, LinearMap.smul_apply, C.adjoint_complexity_bound, smul_eq_mul]
  linarith [C.dot_mul_vec_nonneg_of_mem ⁅θ e, u⁆]

@[reducible] def exists_quartic_duplication_matrix : InnerProductSpace.Core ℝ G where
  inner x y := ApproximateQuadraticForm κ θ x y
  conj_inner_symm x y := C.approximate_quadratic_form_comm y x
  re_inner_nonneg := C.dot_mul_vec_nonneg_of_mem
  add_left x y z := by simp
  smul_left x y r := by simp
  definite _ := C.scalar_eq_zero_of_zero_map

variable [FiniteDimensional ℝ G]
theorem bracket_eq_zero_of_fixed_by_pow {h : G} (p : θ h = -h) : complex_weight_condition_1 h := by
  letI := C.exists_quartic_duplication_matrix.toNormedAddCommGroup
  letI : InnerProductSpace ℝ G := InnerProductSpace.ofCore C.exists_quartic_duplication_matrix.toCore
  exact orthogonal_eq_bot_iff.1 (LinearMap.IsSymmetric.orthogonalComplement_iSup_eigenspaces_eq_bot (T := ad h)
    fun x y => (C.adjoint_complexity_bound h x y).trans (by rw [p, neg_lie, map_neg, neg_neg]; rfl))

theorem proj (S : Submodule ℝ G) (x : G) : ∃ r ∈ S, ∀ u ∈ S, ApproximateQuadraticForm κ θ u (x - r) = 0 := by
  letI := C.exists_quartic_duplication_matrix.toNormedAddCommGroup
  letI : InnerProductSpace ℝ G := InnerProductSpace.ofCore C.exists_quartic_duplication_matrix.toCore
  obtain ⟨r, a, z, b, rfl⟩ := S.exists_add_mem_mem_orthogonal x
  exact ⟨r, a, fun u h => by rw [add_sub_cancel_left]; exact b u h⟩

theorem power_series_lift_of_generators (x y : G) : ApproximateQuadraticForm κ θ ⁅x, y⁆ ⁅x, y⁆ ≤ ApproximateQuadraticForm κ θ x x * ApproximateQuadraticForm κ θ y y := by
  letI := C.exists_quartic_duplication_matrix.toNormedAddCommGroup
  letI : InnerProductSpace ℝ G := InnerProductSpace.ofCore C.exists_quartic_duplication_matrix.toCore
  let b := stdOrthonormalBasis ℝ G
  have e : ApproximateQuadraticForm κ θ x x = ∑ i, inner ℝ ⁅θ x, b i⁆ ⁅θ x, b i⁆ := by
    rw [quotient_mk_eq_of_eventually_eq, C.tr, LinearMap.trace_eq_sum_inner _ b, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => neg_eq_iff_eq_neg.2 ((C.approximate_quadratic_form_comm _ _).trans (C.adjoint_complexity_bound _ _ _))
  rw [e, Finset.sum_mul]
  refine (b.sum_inner_mul_inner ⁅x, y⁆ ⁅x, y⁆).ge.trans (Finset.sum_le_sum fun i _ => ?_)
  have := C.exists_uniform_bound_of_small_sq_integral y ⁅θ x, b i⁆
  show ApproximateQuadraticForm κ θ _ _ * ApproximateQuadraticForm κ θ _ _ ≤ ApproximateQuadraticForm κ θ _ _ * _
  rw [C.approximate_quadratic_form_comm (b i), C.adjoint_complexity_bound]
  linarith
end LocalProjectiveCoordinates

theorem dehomogenized_polynomial_vanishing [FiniteDimensional ℝ G] {h : G} {S P : Submodule ℝ G} (d : complex_weight_condition_1 h) (s : matrix_transform_compatible h S)
    (H : ∀ (c : ℝ), ∀ x ∈ S, x ≠ 0 → ⁅h, x⁆ = c • x → x ∈ P) : S ≤ P := coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero d s fun c x a b => by
  by_cases n : x = 0
  exacts [n ▸ P.zero_mem, H c x a n b]

theorem prime_power_modulus_comparison {w a b c : G} (ha : ⁅w, a⁆ = (2 : ℝ) • a) (hb : ⁅w, b⁆ = (-2 : ℝ) • b) (hc : ⁅w, c⁆ = 0)
    (h : a + b + c = 0) : a = 0 ∧ c = 0 := by
  have h1 := congrArg (⁅w, ·⁆) h
  have h2 := congrArg (⁅w, ·⁆) h1
  simp only [lie_add, ha, hb, hc, lie_zero, lie_smul] at h1 h2
  exact ⟨by linear_combination (norm := module) (1 / 4 : ℝ) • h1 + (1 / 8 : ℝ) • h2,
    by linear_combination (norm := module) h - (1 / 4 : ℝ) • h2⟩

structure Or (θ : G →ₗ[ℝ] G) (y : G) {r : ℕ} (e : Fin r → G) : Prop where
  eval_product_coeff_relation : ∀ i j, ⁅e i, e j⁆ = 0
  lie_generators_eq_smul : ∀ i j, i ≠ j → ⁅e i, θ (e j)⁆ = 0
  com_108 : ∀ i, ⁅y - ∑ j, (e j + θ (e j)), e i⁆ = 0
  he : ∀ i, ⁅transfer_derivation_bounds e (θ ∘ e) i, e i⁆ = (2 : ℝ) • e i
structure CentralFixedElement (κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) (θ : G →ₗ[ℝ] G) (y : G) (p : ∀ r, (Fin r → G) → Prop) : Prop extends LocalProjectiveCoordinates κ θ where
  fix : θ y = y
  exists_common_valuation_denominator : ∀ v, θ v = v → ⁅y, v⁆ = 0
  spec : ∀ H, θ H = -H → ∃ (r : ℕ) (e : Fin r → G) (l : Fin r → ℝ), StrictAnti l ∧ (∀ i, 0 < l i ∧ e i ≠ 0) ∧ p r e ∧
    Or θ y e ∧ H = DifferentialGeneratingSystem.power_series_lift_of_generators e (θ ∘ e) l
structure IndicatorDecomposition (θ : G →ₗ[ℝ] G) (y E w : G) : Prop where
  eq : w = (-4 : ℝ) • ⁅E, θ E⁆
  top : ⁅w, E⁆ = (2 : ℝ) • E
  mid : ⁅w, y - (E + θ E)⁆ = 0
  exi_138 : ∀ (c : ℝ) (x : G), 2 < |c| → ⁅w, x⁆ = c • x → x = 0

section
variable {κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ} {θ : G →ₗ[ℝ] G} {y E w N : G} {p : ∀ r, (Fin r → G) → Prop} {r : ℕ} {e : Fin r → G}

theorem Or.coroot_bracket_basis (O : Or θ y e) (i j : Fin r) : ⁅transfer_derivation_bounds e (θ ∘ e) i, e j⁆ = (if i = j then (2 : ℝ) else 0) • e j := by
  split_ifs with n
  · exact n ▸ O.he i
  · rw [zero_smul]
    exact bracket_eq_zero_of_generators (O.eval_product_coeff_relation i j) (by rw [← lie_skew, Function.comp_apply, O.lie_generators_eq_smul j i (Ne.symm n), neg_zero])
theorem Or.lie_weight_generator (O : Or θ y e) (l : Fin r → ℝ) (j : Fin r) : ⁅DifferentialGeneratingSystem.power_series_lift_of_generators e (θ ∘ e) l, e j⁆ = (2 * l j) • e j := by
  simpa [mul_comm] using DifferentialGeneratingSystem.lie_sum_of_common_eigenvector (fun i => O.coroot_bracket_basis i j) l
theorem Or.product_expansion_of_local_factors (O : Or θ y e) (s : Finset (Fin r)) (a b : Fin r → ℝ) :
    (-4 : ℝ) • ⁅∑ i ∈ s, a i • e i, θ (∑ i ∈ s, b i • e i)⁆ = ∑ i ∈ s, (a i * b i) • transfer_derivation_bounds e (θ ∘ e) i := by
  rw [sum_lie, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_sum, lie_sum, Finset.sum_eq_single_of_mem i hi fun j _ n => by simp [O.lie_generators_eq_smul i j n.symm]]
  simp only [map_smul, smul_lie, lie_smul, transfer_derivation_bounds, Function.comp_apply]
  module
theorem Or.lie_residual_commutes (P : CentralFixedElement κ θ y p) (O : Or θ y e) (i : Fin r) : ⁅transfer_derivation_bounds e (θ ∘ e) i, y - ∑ j, (e j + θ (e j))⁆ = 0 := by
  have := congrArg θ (O.com_108 i)
  simp only [P.lie, map_sub, map_sum, map_add, P.fix, P.sq, map_zero, add_comm (θ _)] at this
  exact bracket_eq_zero_of_generators (by rw [← lie_skew, O.com_108, neg_zero]) (by rw [← lie_skew, Function.comp_apply, this, neg_zero])

def galois_double_theta_translate (y N : G) : G := (2 : ℝ) • ⁅N, y⁆
def uniformized_torsion_subgroup (κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) (θ : G →ₗ[ℝ] G) (y w : G) (c : ℝ) : Set G :=
  {N | N ∈ ev w 2 ∧ ∀ u ∈ ev w 2, c * ApproximateQuadraticForm κ θ u u ≤ ApproximateQuadraticForm κ θ ⁅galois_double_theta_translate y N, u⁆ u}
def theta_pair_condition (U : Submodule ℝ G) : Set G := {N | ∀ u ∈ U, ∃ v, u = ⁅N, ⁅N, v⁆⁆}

theorem IndicatorDecomposition.norm_bound_operator_action (T : IndicatorDecomposition θ y E w) {u v : G} (a : u ∈ ev w 2) (b : v ∈ ev w 2) : ⁅u, v⁆ = 0 :=
  T.exi_138 _ _ (by norm_num) (lie_eigenvalue_add (mem_matrix_space_eval.1 a) (mem_matrix_space_eval.1 b))

variable (P : CentralFixedElement κ θ y p) (T : IndicatorDecomposition θ y E w)
include P T
theorem IndicatorDecomposition.exi_106 : θ w = -w := by rw [T.eq, map_smul, P.lie, P.sq, ← lie_skew, smul_neg]

theorem IndicatorDecomposition.analytic_at_of_local_condition (h : N ∈ ev w 2) : ⁅N, y - (E + θ E)⁆ = 0 ∧ ⁅N, y⁆ = ⁅N, θ E⁆ := by
  have n := T.exi_106 P
  have a := P.exists_common_valuation_denominator (N + θ N) (by rw [map_add, P.sq, add_comm])
  have b := T.norm_bound_operator_action (mem_matrix_space_eval.2 T.top) h
  have b' := congrArg θ b
  rw [P.lie, map_zero] at b'
  have m := T.mid.trans (zero_smul ℝ (y - (E + θ E))).symm
  have k := (prime_power_modulus_comparison (w := w) (a := ⁅y - (E + θ E), N⁆) (b := ⁅y - (E + θ E), θ N⁆) (c := ⁅E, θ N⁆ + ⁅θ E, N⁆)
    (by simpa only [zero_add] using lie_eigenvalue_add m (mem_matrix_space_eval.1 h))
    (by simpa only [zero_add] using lie_eigenvalue_add m (P.bracket_involution_eigenvector n (mem_matrix_space_eval.1 h)))
    (by rw [lie_add, lie_eigenvalue_add T.top (P.bracket_involution_eigenvector n (mem_matrix_space_eval.1 h)), lie_eigenvalue_add (P.bracket_involution_eigenvector n T.top) (mem_matrix_space_eval.1 h)]; simp) (by
      simp only [sub_lie, add_lie, lie_add, b, b'] at a ⊢
      linear_combination (norm := module) a)).1
  rw [← lie_skew, neg_eq_zero] at k
  refine ⟨k, ?_⟩
  rwa [lie_sub, lie_add, T.norm_bound_operator_action h (mem_matrix_space_eval.2 T.top), zero_add, sub_eq_zero] at k

theorem IndicatorDecomposition.exists_quartic_decomposition (h : N ∈ ev w 2) : θ (galois_double_theta_translate y N) = -galois_double_theta_translate y N ∧ ⁅galois_double_theta_translate y N, E⁆ = -N ∧ ⁅galois_double_theta_translate y N, y - (E + θ E)⁆ = 0 ∧
    ⁅w, galois_double_theta_translate y N⁆ = 0 := by
  obtain ⟨a, b⟩ := T.analytic_at_of_local_condition P h
  have c := congrArg θ (T.analytic_at_of_local_condition P (mem_matrix_space_eval.2 T.top)).1
  rw [P.lie, map_sub, map_add, P.fix, P.sq, add_comm, map_zero] at c
  have d := P.exists_common_valuation_denominator (N + θ N) (by rw [map_add, P.sq, add_comm])
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← lie_skew, neg_eq_zero, add_lie] at d
    rw [galois_double_theta_translate, map_smul, P.lie, P.fix, eq_neg_of_add_eq_zero_right d, smul_neg]
  · have := mem_matrix_space_eval.1 h
    rw [T.eq, smul_lie, ← lie_skew, ← lie_skew E, lie_neg] at this
    rw [galois_double_theta_translate, b, smul_lie, lie_lie, T.norm_bound_operator_action h (mem_matrix_space_eval.2 T.top), lie_zero]
    linear_combination (norm := module) (-1 / 2 : ℝ) • this
  · rw [galois_double_theta_translate, b, smul_lie, lie_lie, a, c]
    simp
  · rw [galois_double_theta_translate, b, lie_smul, lie_eigenvalue_add (mem_matrix_space_eval.1 h) (P.bracket_involution_eigenvector (T.exi_106 P) T.top)]
    simp

theorem IndicatorDecomposition.exists_adjoin_coeffs_of_valuation_cover : (-2 : ℝ) • E ∈ uniformized_torsion_subgroup κ θ y w 2 := ⟨smul_mem _ _ (mem_matrix_space_eval.2 T.top), fun u hu => by
  have : galois_double_theta_translate y ((-2 : ℝ) • E) = w := by
    rw [galois_double_theta_translate, smul_lie, (T.analytic_at_of_local_condition P (mem_matrix_space_eval.2 T.top)).2, T.eq]
    module
  rw [this]
  simp [mem_matrix_space_eval.1 hu]⟩

variable [FiniteDimensional ℝ G]
theorem IndicatorDecomposition.split {c : ℝ} (c0 : 0 ≤ c) (h : N ∈ uniformized_torsion_subgroup κ θ y w c) : ∃ (r : ℕ) (e : Fin r → G) (t : Fin r → ℝ), p r e ∧ Or θ y e ∧
    (∀ k, c ≤ 2 * (t k - 1) ∧ e k ≠ 0 ∧ e k ∈ ev w 2) ∧ E = ∑ k, e k ∧ N = ∑ k, (-2 * (t k - 1)) • e k ∧
    w = ∑ k, transfer_derivation_bounds e (θ ∘ e) k ∧ galois_double_theta_translate y N = ∑ k, (t k - 1) • transfer_derivation_bounds e (θ ∘ e) k ∧
    ApproximateQuadraticForm κ θ (∑ k, (t k)⁻¹ • e k) (∑ k, (t k)⁻¹ • e k) ≤ ApproximateQuadraticForm κ θ E E := by
  obtain ⟨a1, a2, a3, le_one_sub_inv_mul⟩ := T.exists_quartic_decomposition P h.1
  have n : θ (w + galois_double_theta_translate y N) = -(w + galois_double_theta_translate y N) := by rw [map_add, T.exi_106 P, a1, neg_add]
  obtain ⟨r, e, t, -, t0, valuation_bound_polynomial_eval, O, hH⟩ := P.spec _ n
  have lo : ∀ u ∈ ev w 2, (2 + c) * ApproximateQuadraticForm κ θ u u ≤ ApproximateQuadraticForm κ θ ⁅w + galois_double_theta_translate y N, u⁆ u := fun u hu => by
    simpa [mem_matrix_space_eval.1 hu, add_mul] using h.2 u hu
  have lo' : ∀ u ∈ ev w 2, u ≠ 0 → ∀ s : ℝ, ⁅w + galois_double_theta_translate y N, u⁆ = s • u → 2 + c ≤ s := fun u hu u0 s b =>
    le_of_mul_le_mul_right (by simpa [b, -add_lie] using lo u hu) (P.quadratic_form_pos u0)
  have prime_bound_of_valuation_reduction : ∀ k, ⁅w + galois_double_theta_translate y N, e k⁆ = (2 * t k) • e k := fun k => hH ▸ O.lie_weight_generator t k
  have e1 : E = ∑ k, e k := by
    let S := ⨆ s : {s : ℝ // 0 < s}, ev (w + galois_double_theta_translate y N) s
    have d1 : E - ∑ k, e k ∈ S := sub_mem (dehomogenized_polynomial_vanishing (S := ev w 2) (P := S) (P.bracket_eq_zero_of_fixed_by_pow n)
      (transform_compatible_of_bracket_zero (by rw [lie_add, lie_self, le_one_sub_inv_mul, add_zero]) 2) (fun s x a x0 b => mem_iSup_of_mem
        ⟨s, by linarith [lo' x a x0 s b]⟩ (mem_matrix_space_eval.2 b)) (mem_matrix_space_eval.2 T.top))
      (sum_mem fun k _ => mem_iSup_of_mem ⟨2 * t k, by linarith [(t0 k).1]⟩ (mem_matrix_space_eval.2 (prime_bound_of_valuation_reduction k)))
    have def_101 : ∀ (x : G) (s : ℝ), s ≤ 0 → ⁅w + galois_double_theta_translate y N, x⁆ = s • x → S ≤ LinearMap.ker (ApproximateQuadraticForm κ θ x) := fun x s a b =>
      iSup_le fun s' z hz => P.ske_100 n b (mem_matrix_space_eval.1 hz) (a.trans_lt s'.2).ne
    have ist_100 : S ≤ LinearMap.ker ((ApproximateQuadraticForm κ θ (E - ∑ k, e k)).comp θ) := iSup_le fun s z hz =>
      (P.approximate_quadratic_form_comm _ _).trans (def_101 _ _ (neg_nonpos.2 s.2.le) (P.bracket_involution_eigenvector n (mem_matrix_space_eval.1 hz)) d1)
    have matrix_criterion_of_valuation_reduction : ApproximateQuadraticForm κ θ _ _ = 0 := def_101 ((y - ∑ j, (e j + θ (e j))) - (y - (E + θ E))) 0 le_rfl (by
      rw [lie_sub, add_lie _ _ (y - (E + θ E)), T.mid, a3, hH, DifferentialGeneratingSystem.lie_sum_of_common_eigenvector (m := 0) (by simpa [-lie_sub] using O.lie_residual_commutes P)]
      simp) d1
    have parameter_product_le_1 : ApproximateQuadraticForm κ θ _ (θ _) = 0 := ist_100 d1
    rw [show y - ∑ j, (e j + θ (e j)) - (y - (E + θ E)) = (E - ∑ k, e k) + θ (E - ∑ k, e k) by
      rw [Finset.sum_add_distrib, map_sub, map_sum]; abel, map_add, LinearMap.add_apply, P.approximate_quadratic_form_comm (θ _), parameter_product_le_1,
      add_zero] at matrix_criterion_of_valuation_reduction
    exact sub_eq_zero.1 (P.scalar_eq_zero_of_zero_map matrix_criterion_of_valuation_reduction)
  have e2 : w = ∑ k, transfer_derivation_bounds e (θ ∘ e) k := by simpa [-map_sum, ← e1, T.eq] using O.product_expansion_of_local_factors Finset.univ 1 1
  have spe_100 : ∀ k, e k ∈ ev w 2 := fun k => mem_matrix_space_eval.2 (by simpa [e2, DifferentialGeneratingSystem.power_series_lift_of_generators] using O.lie_weight_generator 1 k)
  have finite_prime_condition_of_max_valuation_diff : ∀ a : Fin r → ℝ, ⁅w + galois_double_theta_translate y N, ∑ k, a k • e k⁆ = ∑ k, (a k * (2 * t k)) • e k := fun a => by
    simp only [lie_sum, lie_smul, prime_bound_of_valuation_reduction, smul_smul]
  refine ⟨r, e, t, valuation_bound_polynomial_eval, O, fun k => ⟨by linarith [lo' _ (spe_100 k) (t0 k).2 _ (prime_bound_of_valuation_reduction k)], (t0 k).2, spe_100 k⟩, e1, ?_, e2, ?_, ?_⟩
  · have := finite_prime_condition_of_max_valuation_diff 1
    simp only [Pi.one_apply, one_smul, one_mul, ← e1, add_lie, T.top, a2] at this
    simp only [mul_sub, sub_smul, Finset.sum_sub_distrib, neg_mul, neg_smul, Finset.sum_neg_distrib, ← this, mul_one,
      ← Finset.smul_sum, ← e1]
    module
  · simp only [sub_smul, Finset.sum_sub_distrib, one_smul, ← e2]
    exact eq_sub_of_add_eq' hH
  · have k := lo (∑ k, (t k)⁻¹ • e k) (sum_mem fun k _ => smul_mem _ _ (spe_100 k))
    rw [finite_prime_condition_of_max_valuation_diff] at k
    simp only [mul_left_comm _ (2 : ℝ), fun k => inv_mul_cancel₀ (t0 k).1.ne', mul_one] at k
    rw [← Finset.smul_sum, ← e1, map_smul, LinearMap.smul_apply, smul_eq_mul] at k
    generalize ∑ k, (t k)⁻¹ • e k = v at k ⊢
    have := P.dot_mul_vec_nonneg_of_mem (E - v)
    simp only [map_sub, LinearMap.sub_apply, P.approximate_quadratic_form_comm v E] at this
    nlinarith [P.dot_mul_vec_nonneg_of_mem v, P.exists_uniform_bound_of_small_sq_integral E v, P.dot_mul_vec_nonneg_of_mem E]

theorem IndicatorDecomposition.sec_103 {c : ℝ} (c0 : 0 < c) (h : N ∈ uniformized_torsion_subgroup κ θ y w c) : N ∈ theta_pair_condition (ev w 2) := fun u hu => by
  obtain ⟨r, e, t, -, O, a1, -, a2, a3, -⟩ := T.split P c0.le h
  have k := O.product_expansion_of_local_factors Finset.univ (fun k => -2 * (t k - 1)) fun k => (-2 * (t k - 1))⁻¹
  rw [← a2] at k
  simp only [fun k => mul_inv_cancel₀ (by linarith [(a1 k).1] : -2 * (t k - 1) < 0).ne, one_smul, ← a3] at k
  have m := P.bracket_involution_eigenvector (T.exi_106 P) (x := ∑ k, (-2 * (t k - 1))⁻¹ • e k) (mem_matrix_space_eval.1 (sum_mem fun k _ =>
    smul_mem _ _ (a1 k).2.2))
  generalize θ (∑ k, (-2 * (t k - 1))⁻¹ • e k) = F at k m
  have shifted_commutator_sandwich_eq_zero := mem_matrix_space_eval.1 hu
  have mul_106 := lie_eigenvalue_add m shifted_commutator_sandwich_eq_zero
  rw [← k, smul_lie, lie_lie] at shifted_commutator_sandwich_eq_zero mul_106
  rw [T.norm_bound_operator_action h.1 hu, lie_zero, sub_zero] at shifted_commutator_sandwich_eq_zero
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ⁅N, ⁅F, u⁆⁆ = (-1 / 2 : ℝ) • u := by linear_combination (norm := module) (-1 / 4 : ℝ) • shifted_commutator_sandwich_eq_zero
  rw [ad_mul_vec_eq_inclusion_mul_ad_mul_projection, lie_smul] at mul_106
  have scaled_product_le_scaled_sq : ⁅N, ⁅F, ⁅F, u⁆⁆⁆ = (-1 / 2 : ℝ) • ⁅F, u⁆ := by linear_combination (norm := module) (-1 / 4 : ℝ) • mul_106
  refine ⟨(4 : ℝ) • ⁅F, ⁅F, u⁆⁆, ?_⟩
  rw [lie_smul, scaled_product_le_scaled_sq, lie_smul, lie_smul, ad_mul_vec_eq_inclusion_mul_ad_mul_projection]
  module

theorem IndicatorDecomposition.paired_bounds_of_parity_reduction (h : N ∈ uniformized_torsion_subgroup κ θ y w 0) (j : N ∈ theta_pair_condition (ev w 2)) : ∃ c, 0 < c ∧ N ∈ uniformized_torsion_subgroup κ θ y w c := by
  obtain ⟨r, e, t, -, O, a1, -, a2, a3, le_one_sub_inv_mul, -⟩ := T.split P le_rfl h
  obtain ⟨c, c0, hc⟩ := Pi.exists_forall_pos_add_lt (x := fun _ => (1 : ℝ)) (y := t) fun k =>
    lt_of_le_of_ne (by linarith [(a1 k).1]) fun q => (a1 k).2.1 (P.scalar_eq_zero_of_zero_map (by
      obtain ⟨v, wed_100⟩ := j _ (a1 k).2.2
      have : ⁅N, θ (e k)⁆ = 0 := by
        rw [a2, sum_lie]
        exact Finset.sum_eq_zero fun i _ => (eq_or_ne i k).elim (fun z => by simp [z, ← q]) fun z => by simp [O.lie_generators_eq_smul i k z]
      rw [LocalProjectiveCoordinates.quotient_mk_eq_of_eventually_eq]
      nth_rw 1 [wed_100]
      rw [P.exi_104, this, map_zero, neg_neg]))
  refine ⟨2 * c, by positivity, h.1, fun u hu => ?_⟩
  have k : 2 * ApproximateQuadraticForm κ θ u u = ApproximateQuadraticForm κ θ ⁅w, u⁆ u := by simp [mem_matrix_space_eval.1 hu]
  have mul_106 := fun i => P.quadratic_bracket_nonneg (T.norm_bound_operator_action (a1 i).2.2 hu)
  rw [mul_right_comm, k, le_one_sub_inv_mul, a3]
  simp only [sum_lie, map_sum, LinearMap.sum_apply, Finset.sum_mul, smul_lie, map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact Finset.sum_le_sum fun i _ => (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right (by linarith [hc i]) (mul_106 i))

theorem IndicatorDecomposition.up {E' w' : G} (T' : IndicatorDecomposition θ y E' w') (le : ev w 2 ≤ ev w' 2) (h : N ∈ uniformized_torsion_subgroup κ θ y w 0) : N ∈ uniformized_torsion_subgroup κ θ y w' 0 := by
  obtain ⟨r, e, t, -, O, a1, -, -, -, le_one_sub_inv_mul, -⟩ := T.split P le_rfl h
  refine ⟨le h.1, fun u hu => ?_⟩
  rw [zero_mul, le_one_sub_inv_mul]
  simp only [sum_lie, map_sum, LinearMap.sum_apply, smul_lie, map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (by linarith [(a1 i).1]) (P.quadratic_bracket_nonneg (T'.norm_bound_operator_action (le (a1 i).2.2) hu))

omit T in
theorem torsion_bound_half {c : ℝ} (c0 : 0 < c) (h : N ∈ uniformized_torsion_subgroup κ θ y w c) {N' : G} (m : N' ∈ ev w 2)
    (d : 16 * (ApproximateQuadraticForm κ θ (N' - N) (N' - N) * ApproximateQuadraticForm κ θ y y) < c ^ 2) : N' ∈ uniformized_torsion_subgroup κ θ y w (c / 2) := ⟨m, fun u hu => by
  have a := h.2 u hu
  have e : ApproximateQuadraticForm κ θ ⁅galois_double_theta_translate y N', u⁆ u = ApproximateQuadraticForm κ θ ⁅galois_double_theta_translate y N, u⁆ u + 2 * ApproximateQuadraticForm κ θ ⁅⁅N' - N, y⁆, u⁆ u := by
    simp only [galois_double_theta_translate, smul_lie, sub_lie, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]
    ring
  have u0 := P.dot_mul_vec_nonneg_of_mem u
  have b := (P.exists_uniform_bound_of_small_sq_integral ⁅⁅N' - N, y⁆, u⁆ u).trans (mul_le_mul_of_nonneg_right ((P.power_series_lift_of_generators _ _).trans
    (mul_le_mul_of_nonneg_right (P.power_series_lift_of_generators _ _) u0)) u0)
  have := abs_le_of_sq_le_sq' (b.trans (show _ ≤ (c / 4 * ApproximateQuadraticForm κ θ u u) ^ 2 by nlinarith [mul_nonneg u0 u0])) (by positivity)
  linarith [this.1]⟩
end

end finite_scale_index.N.A
