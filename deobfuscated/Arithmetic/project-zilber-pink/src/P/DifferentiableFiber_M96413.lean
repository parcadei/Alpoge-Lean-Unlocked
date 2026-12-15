import Mathlib
import P.ExistsIntegralCommutatorExpansion_M20025
import P.BoundedProductMem_M76668
import P.DirectionalDerivativeEqChartFderiv_M70275

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.IntegralFieldExtensions_4
open MvPolynomial Classical
open indexed_polynomial_row (is_weight_form Sig_100)
open W (AnalyticLocalSection AnalyticParametrization exists_auxiliary_polynomial_degree_bound deriv_eval_eq_sum_linear_coeff_mul_deriv differential_anticommutes_with_action BoundedArithmeticTheta TaggedMatrixPreservation BoundedAlgebraicInteger integral_matrix_candidates bounded_complex_family)

section h_arg_8634
variable {D : IsHypersurfacePresentation}

theorem weight_form_linear_combination {ι : Type} (Γ : Subgroup (matrix_transformation_group D.n)) {k : ℕ} (s : Finset ι) (c : ι → ℂ)
    (g : ι → complex_coordinate_condition D.n ℝ → ℂ) (hg : ∀ i, is_weight_form D Γ k (g i)) : is_weight_form D Γ k (fun y => ∑ i ∈ s, c i * g i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact weight_form_zero Γ k
  | @insert a s ha ih =>
    have e : (fun y => ∑ i ∈ insert a s, c i * g i y) = c a • g a + fun y => ∑ i ∈ s, c i * g i y := by
      funext y; simp [Finset.sum_insert ha]
    rw [e]; exact weight_form_add Γ (weight_form_smul Γ _ (hg a)) ih

theorem eval_homogeneous_smul_7 {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} {n : ℕ} (hP : P.IsHomogeneous n) (t : ℂ)
    (v : ι → ℂ) : eval (fun i => t * v i) P = t ^ n * eval v P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i, e i = n := by
    have := hP (mem_support_iff.1 he)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
  ring

def differential_matrix (s : complex_coordinate_condition D.n ℝ → fin_succ_index D → ℂ) (β : Fin (differential_anticommutes_with_action D) → complex_coordinate_condition D.n ℂ) (y : complex_coordinate_condition D.n ℝ) : Matrix (fin_succ_index D) (fin_succ_index D) ℂ :=
  Matrix.of fun j => (Fin.cons (s y j) fun a => deriv_eval_eq_sum_linear_coeff_mul_deriv D (β a) (s · j) y : fin_succ_index D → ℂ)

theorem row_update_det_formula (s : complex_coordinate_condition D.n ℝ → fin_succ_index D → ℂ) (β : Fin (differential_anticommutes_with_action D) → complex_coordinate_condition D.n ℂ) (i : fin_succ_index D) (k : ℕ) (f : complex_coordinate_condition D.n ℝ → ℂ)
    (y : complex_coordinate_condition D.n ℝ) : exists_integral_commutator_expansion β s i k f y = ((differential_matrix s β y).updateRow i (Fin.cons (k * f y) fun a => deriv_eval_eq_sum_linear_coeff_mul_deriv D (β a) f y)).det :=
  rfl

theorem commutator_expansion_diagonal (s : complex_coordinate_condition D.n ℝ → fin_succ_index D → ℂ) (β : Fin (differential_anticommutes_with_action D) → complex_coordinate_condition D.n ℂ) (i : fin_succ_index D) (y : complex_coordinate_condition D.n ℝ) :
    exists_integral_commutator_expansion β s i 1 (s · i) y = exists_auxiliary_polynomial_degree_bound D β s y := by
  rw [row_update_det_formula]
  have : (Fin.cons (((1 : ℕ) : ℂ) * s y i) fun a => deriv_eval_eq_sum_linear_coeff_mul_deriv D (β a) (s · i) y : fin_succ_index D → ℂ) = differential_matrix s β y i := by
    simp only [Nat.cast_one, one_mul]; rfl
  rw [this, Matrix.updateRow_eq_self]; rfl

theorem commutator_expansion_off_diagonal (s : complex_coordinate_condition D.n ℝ → fin_succ_index D → ℂ) (β : Fin (differential_anticommutes_with_action D) → complex_coordinate_condition D.n ℂ) {i l : fin_succ_index D} (hl : l ≠ i)
    (y : complex_coordinate_condition D.n ℝ) : exists_integral_commutator_expansion β s i 1 (s · l) y = 0 := by
  rw [row_update_det_formula]
  have : (Fin.cons (((1 : ℕ) : ℂ) * s y l) fun a => deriv_eval_eq_sum_linear_coeff_mul_deriv D (β a) (s · l) y : fin_succ_index D → ℂ) = differential_matrix s β y l := by
    simp only [Nat.cast_one, one_mul]; rfl
  rw [this]; exact Matrix.det_updateRow_eq_zero hl

def local_polynomial_functional (β : Fin (differential_anticommutes_with_action D) → complex_coordinate_condition D.n ℂ) (F : D.X × ℂ → ℂ) (p : D.X × ℂ) : fin_succ_index D → ℂ :=
  Fin.cons (p.2 * deriv (fun u => F (p.1, u)) p.2) fun a => deriv_eval_eq_sum_linear_coeff_mul_deriv D (β a) (complex_slice_value F p.2) p.1

def section_differential (s : complex_coordinate_condition D.n ℝ → fin_succ_index D → ℂ) (β : Fin (differential_anticommutes_with_action D) → complex_coordinate_condition D.n ℂ) (h : complex_coordinate_condition D.n ℝ → ℂ) (d : ℕ) (i : fin_succ_index D)
    (F : D.X × ℂ → ℂ) : D.X × ℂ → ℂ :=
  fun p => p.2 ^ d * h p.1 * ((differential_matrix s β p.1).updateRow i (local_polynomial_functional β F p)).det

def coordinate_frame_condition_1 (D : IsHypersurfacePresentation) (β : Fin (differential_anticommutes_with_action D) → complex_coordinate_condition D.n ℂ) : Prop := ∀ a f g (c : ℂ), D.DifferentiablePointGerm f → D.DifferentiablePointGerm g → ∀ y ∈ D.X,
  deriv_eval_eq_sum_linear_coeff_mul_deriv D (β a) (f * g) y = f y * deriv_eval_eq_sum_linear_coeff_mul_deriv D (β a) g y + g y * deriv_eval_eq_sum_linear_coeff_mul_deriv D (β a) f y ∧
    ∀ u, Set.EqOn u (c • f + g) D.X → deriv_eval_eq_sum_linear_coeff_mul_deriv D (β a) u y = c * deriv_eval_eq_sum_linear_coeff_mul_deriv D (β a) f y + deriv_eval_eq_sum_linear_coeff_mul_deriv D (β a) g y

theorem differential_scalar_identity {β : Fin (differential_anticommutes_with_action D) → complex_coordinate_condition D.n ℂ} (hc : coordinate_frame_condition_1 D β) {f g : complex_coordinate_condition D.n ℝ → ℂ} (hf : D.DifferentiablePointGerm f)
    (hg : D.DifferentiablePointGerm g) {y : complex_coordinate_condition D.n ℝ} (hy : y ∈ D.X) (a : Fin (differential_anticommutes_with_action D)) (c : ℂ) (u : complex_coordinate_condition D.n ℝ → ℂ)
    (hu : Set.EqOn u (c • f + g) D.X) : deriv_eval_eq_sum_linear_coeff_mul_deriv D (β a) u y = c * deriv_eval_eq_sum_linear_coeff_mul_deriv D (β a) f y + deriv_eval_eq_sum_linear_coeff_mul_deriv D (β a) g y :=
  (hc a f g c hf hg y hy).2 u hu

theorem directional_derivative_const_3 (v : complex_coordinate_condition D.n ℂ) (c : ℂ) (y : complex_coordinate_condition D.n ℝ) : deriv_eval_eq_sum_linear_coeff_mul_deriv D v (fun _ => c) y = 0 := by simp [deriv_eval_eq_sum_linear_coeff_mul_deriv]

theorem complex_slice_value_add (F G : D.X × ℂ → ℂ) (t : ℂ) : complex_slice_value (F + G) t = complex_slice_value F t + complex_slice_value G t := by
  funext y; by_cases hy : y ∈ D.X <;> simp [complex_slice_value, hy]

theorem complex_slice_value_mul (F G : D.X × ℂ → ℂ) (t : ℂ) : complex_slice_value (F * G) t = complex_slice_value F t * complex_slice_value G t := by
  funext y; by_cases hy : y ∈ D.X <;> simp [complex_slice_value, hy]

theorem complex_slice_value_smul (c : ℂ) (F : D.X × ℂ → ℂ) (t : ℂ) : complex_slice_value (c • F) t = c • complex_slice_value F t := by
  funext y; by_cases hy : y ∈ D.X <;> simp [complex_slice_value, hy]

theorem complex_slice_value_apply (F : D.X × ℂ → ℂ) (y : D.X) (t : ℂ) : complex_slice_value F t y = F (y, t) := by
  simp [complex_slice_value, y.2]

theorem differentiable_fiber {F : D.X × ℂ → ℂ} (hF : fiberwise_analytic_condition D F) (y : D.X) : Differentiable ℂ (fun u => F (y, u)) := by
  obtain ⟨ι, _, e, g, -, hF⟩ := hF
  have : (fun u => F (y, u)) = fun u => ∑ i, u ^ e i * g i y := funext fun u => hF (y, u)
  rw [this]
  have h' := Differentiable.sum (u := Finset.univ) (A := fun i (u : ℂ) => u ^ e i * g i y)
    fun i _ => ((differentiable_pow (e i) : Differentiable ℂ fun u : ℂ => u ^ e i)).mul_const (g i y)
  convert h' using 1
  funext u; simp [Finset.sum_apply]

theorem differentiable_germ_slice {F : D.X × ℂ → ℂ} (hF : fiberwise_analytic_condition D F) (t : ℂ) : D.DifferentiablePointGerm (complex_slice_value F t) := (slice_mem_affine_pullback hF t).1

variable (s : complex_coordinate_condition D.n ℝ → fin_succ_index D → ℂ) {β : Fin (differential_anticommutes_with_action D) → complex_coordinate_condition D.n ℂ} (h : complex_coordinate_condition D.n ℝ → ℂ) (d : ℕ)

theorem coordinate_derivative_add (hc : coordinate_frame_condition_1 D β) {F G : D.X × ℂ → ℂ} (hF : fiberwise_analytic_condition D F) (hG : fiberwise_analytic_condition D G) (i : fin_succ_index D) :
    section_differential s β h d i (F + G) = section_differential s β h d i F + section_differential s β h d i G := by
  funext ⟨y, t⟩
  have wed_100 : local_polynomial_functional β (F + G) (y, t) = local_polynomial_functional β F (y, t) + local_polynomial_functional β G (y, t) := by
    funext j
    refine Fin.cases ?_ (fun a => ?_) j
    · simp only [local_polynomial_functional, Fin.cons_zero, Pi.add_apply]
      first
        | rw [deriv_fun_add ((differentiable_fiber hF y) _) ((differentiable_fiber hG y) _)]
        | rw [show (fun u => (F + G) (y, u)) = fun u => F (y, u) + G (y, u) from rfl,
            deriv_fun_add ((differentiable_fiber hF y) _) ((differentiable_fiber hG y) _)]
      ring
    · simp only [local_polynomial_functional, Fin.cons_succ, Pi.add_apply]
      have := differential_scalar_identity hc (differentiable_germ_slice hF t) (differentiable_germ_slice hG t) y.2 a 1 (complex_slice_value (F + G) t)
        (by intro z _; simp [complex_slice_value_add])
      rw [this, one_mul]
  simp only [section_differential, Pi.add_apply, wed_100, Matrix.det_updateRow_add]
  ring

end h_arg_8634

section h_arg_10457
variable {D : IsHypersurfacePresentation} {M w : ℕ} (s : complex_coordinate_condition D.n ℝ → fin_succ_index D → ℂ) {β : Fin (differential_anticommutes_with_action D) → complex_coordinate_condition D.n ℂ} (h : complex_coordinate_condition D.n ℝ → ℂ) (d : ℕ)

theorem slice_operator_smul (hc : coordinate_frame_condition_1 D β) {F : D.X × ℂ → ℂ} (hF : fiberwise_analytic_condition D F) (c : ℂ) (i : fin_succ_index D) :
    section_differential s β h d i (c • F) = c • section_differential s β h d i F := by
  funext ⟨y, t⟩
  have wed_100 : local_polynomial_functional β (c • F) (y, t) = c • local_polynomial_functional β F (y, t) := by
    funext j
    refine Fin.cases ?_ (fun a => ?_) j
    · simp only [local_polynomial_functional, Fin.cons_zero, Pi.smul_apply, smul_eq_mul]
      first
        | rw [deriv_const_mul c ((differentiable_fiber hF y) _)]
        | rw [show (fun u => (c • F) (y, u)) = fun u => c * F (y, u) from rfl,
            deriv_const_mul c ((differentiable_fiber hF y) _)]
      ring
    · simp only [local_polynomial_functional, Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
      have := differential_scalar_identity hc (differentiable_germ_slice hF t) (differentiable_germ_const (D := D) 0) y.2 a c (complex_slice_value (c • F) t)
        (by intro z _; simp [complex_slice_value_smul])
      rw [this]; simp [directional_derivative_const_3]
  simp only [section_differential, Pi.smul_apply, wed_100, Matrix.det_updateRow_smul, smul_eq_mul]
  ring

theorem coordinate_derivative_mul (hc : coordinate_frame_condition_1 D β) {F G : D.X × ℂ → ℂ} (hF : fiberwise_analytic_condition D F) (hG : fiberwise_analytic_condition D G) (i : fin_succ_index D) :
    section_differential s β h d i (F * G) = F * section_differential s β h d i G + G * section_differential s β h d i F := by
  funext ⟨y, t⟩
  have wed_100 : local_polynomial_functional β (F * G) (y, t) = F (y, t) • local_polynomial_functional β G (y, t) + G (y, t) • local_polynomial_functional β F (y, t) := by
    funext j
    refine Fin.cases ?_ (fun a => ?_) j
    · simp only [local_polynomial_functional, Fin.cons_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      first
        | rw [deriv_fun_mul ((differentiable_fiber hF y) _) ((differentiable_fiber hG y) _)]
        | rw [show (fun u => (F * G) (y, u)) = fun u => F (y, u) * G (y, u) from rfl,
            deriv_fun_mul ((differentiable_fiber hF y) _) ((differentiable_fiber hG y) _)]
      ring
    · simp only [local_polynomial_functional, Fin.cons_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [complex_slice_value_mul, (hc a _ _ 0 (differentiable_germ_slice hF t) (differentiable_germ_slice hG t) y y.2).1, complex_slice_value_apply, complex_slice_value_apply]
  simp only [section_differential, Pi.add_apply, Pi.mul_apply, wed_100, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
  ring

theorem slice_operator_const (hc : coordinate_frame_condition_1 D β) (c : ℂ) (i : fin_succ_index D) : section_differential s β h d i (fun _ => c) = 0 := by
  funext ⟨y, t⟩
  have wed_100 : local_polynomial_functional β (fun _ => c) (y, t) = 0 := by
    funext j
    refine Fin.cases ?_ (fun a => ?_) j
    · simp [local_polynomial_functional]
    · simp only [local_polynomial_functional, Fin.cons_succ, Pi.zero_apply]
      have := differential_scalar_identity hc (differentiable_germ_const (D := D) 0) (differentiable_germ_const (D := D) c) y.2 a 0
        (complex_slice_value (fun _ => c) t) (by intro z hz; simp [complex_slice_value, hz])
      rw [this]; simp [directional_derivative_const_3]
  simp only [section_differential, wed_100, Pi.zero_apply]
  rw [Matrix.det_eq_zero_of_row_eq_zero i (fun j => by simp), mul_zero]

theorem hat_derivative_weight_shift (hc : coordinate_frame_condition_1 D β) {k : ℕ} {g : complex_coordinate_condition D.n ℝ → ℂ} (hg : D.DifferentiablePointGerm g) (i : fin_succ_index D) :
    section_differential s β h d i (hat D k g) = hat D (k + d) (fun y => h y * exists_integral_commutator_expansion β s i k g y) := by
  funext ⟨y, t⟩
  have wed_100 : local_polynomial_functional β (hat D k g) (y, t) = t ^ k • (Fin.cons (k * g y) fun a => deriv_eval_eq_sum_linear_coeff_mul_deriv D (β a) g y : fin_succ_index D → ℂ) := by
    funext j
    refine Fin.cases ?_ (fun a => ?_) j
    · simp only [local_polynomial_functional, Fin.cons_zero, Pi.smul_apply, smul_eq_mul, hat]
      rw [deriv_mul_const ((differentiable_pow k : Differentiable ℂ fun u : ℂ => u ^ k) t), deriv_pow_field]
      rcases k with _ | k
      · simp
      · simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one]; ring
    · simp only [local_polynomial_functional, Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
      have := differential_scalar_identity hc hg (differentiable_germ_const (D := D) 0) y.2 a (t ^ k) (complex_slice_value (hat D k g) t)
        (by intro z hz; simp [complex_slice_value, hz, hat])
      rw [this]; simp [directional_derivative_const_3]
  simp only [section_differential, wed_100, Matrix.det_updateRow_smul, hat, row_update_det_formula]
  ring

theorem slice_operator_mem_bounded_product_ring (hc : coordinate_frame_condition_1 D β) (i : fin_succ_index D)
    (complex_function_pairing : ∀ k f, D.OrthogonalTripotentDecomposition M (w * k) f → D.OrthogonalTripotentDecomposition M (w * (k + d)) (fun y => h y * exists_integral_commutator_expansion β s i k f y))
    {F : D.X × ℂ → ℂ} (hF : F ∈ BoundedProductRing D M w) : section_differential s β h d i F ∈ BoundedProductRing D M w := by
  unfold BoundedProductRing at hF
  induction hF using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨k, f, hf, rfl⟩ := hx
    rw [hat_derivative_weight_shift s h d hc hf.1.1]
    exact hat_mem_bounded_product (complex_function_pairing k f hf)
  | algebraMap c =>
    have e : algebraMap ℂ (D.X × ℂ → ℂ) c = fun _ => c := by funext _; simp
    rw [e, slice_operator_const s h d hc]
    exact zero_mem _
  | add x y hx hy ihx ihy =>
    rw [coordinate_derivative_add s h d hc (bounded_product_mem hx) (bounded_product_mem hy)]; exact add_mem ihx ihy
  | mul x y hx hy ihx ihy =>
    rw [coordinate_derivative_mul s h d hc (bounded_product_mem hx) (bounded_product_mem hy)]
    exact add_mem (mul_mem hx ihy) (mul_mem hy ihx)

def bounded_product_derivation (hc : coordinate_frame_condition_1 D β) (i : fin_succ_index D)
    (complex_function_pairing : ∀ k f, D.OrthogonalTripotentDecomposition M (w * k) f → D.OrthogonalTripotentDecomposition M (w * (k + d)) (fun y => h y * exists_integral_commutator_expansion β s i k f y)) :
    Derivation ℂ (BoundedProductRing D M w) (BoundedProductRing D M w) :=
  Derivation.mk'
    { toFun := fun r => ⟨section_differential s β h d i r.1, slice_operator_mem_bounded_product_ring s h d hc i complex_function_pairing r.2⟩
      map_add' := fun a b => Subtype.ext (coordinate_derivative_add s h d hc (bounded_product_mem a.2) (bounded_product_mem b.2) i)
      map_smul' := fun c a => Subtype.ext (slice_operator_smul s h d hc (bounded_product_mem a.2) c i) }
    fun a b => Subtype.ext (coordinate_derivative_mul s h d hc (bounded_product_mem a.2) (bounded_product_mem b.2) i)

theorem bounded_product_map_fst (hc : coordinate_frame_condition_1 D β) (i : fin_succ_index D)
    (complex_function_pairing : ∀ k f, D.OrthogonalTripotentDecomposition M (w * k) f → D.OrthogonalTripotentDecomposition M (w * (k + d)) (fun y => h y * exists_integral_commutator_expansion β s i k f y)) (r : BoundedProductRing D M w) :
    (bounded_product_derivation s h d hc i complex_function_pairing r).1 = section_differential s β h d i r.1 := rfl

theorem aeval_bounded_product_apply {σ : Type} (x : σ → BoundedProductRing D M w) (P : MvPolynomial σ ℂ) (p : D.X × ℂ) :
    (aeval x P : BoundedProductRing D M w).1 p = eval (fun j => (x j).1 p) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [MvPolynomial.aeval_C]
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P j hP => simp [hP]

end h_arg_10457

variable (S : DerivationEmbeddingInvariance)

theorem finite_type_of_tuple_condition (h5 : F.lie_trace_nondegeneracy) (hB : valuation_extension_neighborhood_principle)
    (hint : ∀ (D : IsHypersurfacePresentation) Γ M w Ξ Y s 𝔇 β h, ScaledLaurentMonomialData S D Γ M w Ξ Y s 𝔇 β h → ∀ x : fin_succ_index D → BoundedProductRing D M w,
      (∀ i, (x i).1 = hat D 1 (s · i)) → ∀ r, complex_scalar_tuple_condition x ⊤ r) : differential_valuation_polynomial_condition S := by
  intro D Γ M w Ξ Y s 𝔇 β h hch
  have h_loc_9530 := hch
  obtain ⟨⟨r, Δ, z, -, h_loc_6245, -, h_loc_84⟩, ⟨hbs, ⟨m, h_le_3312, hm⟩, hWr⟩, ⟨⟨-, -, h_arg_4942, h_le_6858⟩, -, -, h_loc_23822, b, hb, -⟩⟩ := hch
  obtain ⟨⟨A, -, hsA⟩, -, -, hhom, h_loc_9833, eva_108, -⟩ := h_loc_84
  have hM3 : D.norm_kronecker_eq_mul M ≤ D.norm_kronecker_eq_mul 3 := h_arg_4942.trans h_le_6858
  set T := 𝔇.totalDegree with hT
  set d := T - 1 with hd
  have T1 : T = d + 1 := by
    rcases Nat.eq_zero_or_pos T with h0 | h0
    · rw [h0, mul_zero] at hm; simp at hm
    · omega
  have h_le_7763 : ∀ j, is_weight_form D (D.norm_kronecker_eq_mul 3) w (s · j) := by
    intro j
    have e : (s · j) = fun y => ∑ i, ((A j i : ℤ) : ℂ) * z y i := by
      funext y; rw [hsA y]; simp [Matrix.mulVec, dotProduct]
    rw [e]; exact weight_form_linear_combination (D.norm_kronecker_eq_mul 3) Finset.univ (fun i => ((A j i : ℤ) : ℂ)) (fun i y => z y i) h_loc_6245.exists_valuation_comparison_family
  have h_loc_8368 : is_weight_form D (D.norm_kronecker_eq_mul 3) m h := h_le_3312
  have hw : ∀ k, m + (w * (k + differential_anticommutes_with_action D) + 1) = w * (k + d) := by
    intro k; rw [T1] at hm; simp only [mul_add, mul_one] at hm ⊢; first | omega | linarith
  have complex_function_pairing : ∀ (Γ' : Subgroup (matrix_transformation_group D.n)), Γ' ≤ D.norm_kronecker_eq_mul 3 → ∀ i k f, is_weight_form D Γ' (w * k) f →
      is_weight_form D Γ' (w * (k + d)) (fun y => h y * exists_integral_commutator_expansion β s i k f y) := by
    intro Γ' h_loc_25132 i k f hf
    rw [← hw k]
    exact weight_form_mul Γ' (is_weight_form_mono _ h_loc_25132 h_loc_8368)
      ((hB D β hbs).2 Γ' h_loc_25132 w k s f i (fun j => is_weight_form_mono _ h_loc_25132 (h_le_7763 j)) hf)
  have hc : coordinate_frame_condition_1 D β := fun a f g c hf hg => ((hB D β hbs).1 a f g c hf hg).2
  let x : fin_succ_index D → BoundedProductRing D M w := fun i => ⟨hat D 1 (s · i), hat_mem_bounded_product (by rw [mul_one]; exact is_weight_form_mono _ hM3 (h_le_7763 i))⟩
  let δ : fin_succ_index D → Derivation ℂ (BoundedProductRing D M w) (BoundedProductRing D M w) := fun i => bounded_product_derivation s h d hc i (complex_function_pairing _ hM3 i)
  have hx : ∀ j (p : D.X × ℂ), (x j).1 p = p.2 * s p.1 j := fun j p => by simp [x, hat]
  refine ⟨x, δ, fun i => ⟨rfl, fun k r hr y hy => ?_⟩, ⟨⟨bounded_product_is_domain (root_algebra_compatibility_of_nondegeneracy h5 D), hint D Γ M w Ξ Y s 𝔇 β h h_loc_9530 x
      fun i => rfl⟩, ⟨one_mem_invariant_forms Γ, fun i => mem_invariant_forms_iff.2 ⟨(s · i), by rw [mul_one]; exact is_weight_form_mono _ h_le_6858 (h_le_7763 i), rfl⟩,
      fun j k a ha b hb => invariant_forms_mul_mem ha hb⟩, fun s' v wed_100 h0 => invariant_components_eq_zero s' v wed_100 h0, fun i => ⟨?_, ?_, ?_⟩, ?_⟩⟩
  · obtain ⟨hfm, h_loc_5812⟩ := (exists_weight_form_representation hM3 k r).1 hr
    show complex_slice_value (section_differential s β h d i r.1) 1 y = _
    rw [h_loc_5812, hat_derivative_weight_shift s h d hc hfm.1.1]
    simp [complex_slice_value, hy, hat]
  · intro k r hr
    obtain ⟨f, hf, e⟩ := mem_invariant_forms_iff.1 hr
    refine mem_invariant_forms_iff.2 ⟨_, complex_function_pairing Γ h_le_6858 i k f hf, ?_⟩
    show section_differential s β h d i r.1 = _
    rw [e, hat_derivative_weight_shift s h d hc hf.1.1]
  · apply Subtype.ext
    show section_differential s β h d i (hat D 1 (s · i)) = _
    rw [hat_derivative_weight_shift s h d hc (h_le_7763 i).1.1]
    funext ⟨y, t⟩
    rw [aeval_bounded_product_apply]
    have e1 : (fun j => (x j).1 (y, t)) = fun j => t * s y j := funext fun j => hx j (y, t)
    rw [e1, eval_homogeneous_smul_7 hhom, hWr y y.2]
    simp only [hat, commutator_expansion_diagonal]
    rw [T1]; ring
  · intro l hl
    apply Subtype.ext
    show section_differential s β h d i (hat D 1 (s · l)) = _
    rw [hat_derivative_weight_shift s h d hc (h_le_7763 l).1.1]
    funext ⟨y, t⟩
    simp [hat, commutator_expansion_off_diagonal s β hl]
  · refine ⟨by rw [← T1]; exact hhom, fun h0 => ?_, fun μ => ?_⟩
    · have hb' : b ∈ D.X := h_loc_23822 (Finset.mem_coe.2 hb)
      have := congrArg (fun q : BoundedProductRing D M w => q.1 (⟨b, hb'⟩, 1)) h0
      simp only [aeval_bounded_product_apply, hx, one_mul, ZeroMemClass.coe_zero, Pi.zero_apply] at this
      exact eva_108 b hb this
    · exact Subalgebra.mem_toSubring.2 ((mem_integralClosure_iff ℤ ℂ).2 (h_loc_9833 μ).1)

theorem polynomial_relation_of_coordinate_family {D : IsHypersurfacePresentation} {M w : ℕ} {κ : Type} [Fintype κ] {k : ℕ} (P : Polynomial (MvPolynomial κ ℂ))
    (hP : ∀ m, (P.coeff m).IsHomogeneous ((P.natDegree - m) * k)) (a : complex_coordinate_condition D.n ℝ → ℂ) (map_polynomial_family_comp : complex_coordinate_condition D.n ℝ → κ → ℂ)
    (hrel : ∀ y ∈ D.X, P.eval₂ (eval (map_polynomial_family_comp y)) (a y) = 0) (B : κ → BoundedProductRing D M w)
    (hB : ∀ j (p : D.X × ℂ), (B j).1 p = p.2 * map_polynomial_family_comp p.1 j) (a' : BoundedProductRing D M w) (ha : ∀ p, a'.1 p = p.2 ^ k * a p.1) :
    P.eval₂ (aeval B : MvPolynomial κ ℂ →ₐ[ℂ] BoundedProductRing D M w).toRingHom a' = 0 := by
  apply Subtype.ext
  funext ⟨y, t⟩
  let ψ : BoundedProductRing D M w →+* ℂ := (eval_inv_action (M := M) (w := w) y t).toRingHom
  have exi_115 : ∀ r : BoundedProductRing D M w, r.1 (y, t) = ψ r := fun r => rfl
  rw [exi_115, exi_115 0, map_zero, Polynomial.hom_eval₂]
  have hc : ψ.comp (aeval B : MvPolynomial κ ℂ →ₐ[ℂ] BoundedProductRing D M w).toRingHom =
      eval (fun j => t * map_polynomial_family_comp y j) := by
    refine RingHom.ext fun q => ?_
    show (aeval B q : BoundedProductRing D M w).1 (y, t) = _
    rw [aeval_bounded_product_apply]
    have hBf : (fun j => (B j).1 (y, t)) = fun j => t * map_polynomial_family_comp y j := funext fun j => hB j (y, t)
    rw [hBf]
  rw [hc, ← exi_115 a', ha, Polynomial.eval₂_eq_sum_range]
  have e := hrel y y.2
  rw [Polynomial.eval₂_eq_sum_range] at e
  calc ∑ m ∈ Finset.range (P.natDegree + 1), eval (fun j => t * map_polynomial_family_comp y j) (P.coeff m) * (t ^ k * a y) ^ m
      = t ^ (P.natDegree * k) * ∑ m ∈ Finset.range (P.natDegree + 1), eval (map_polynomial_family_comp y) (P.coeff m) * a y ^ m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm' : m ≤ P.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
        rw [eval_homogeneous_smul_7 (hP m), mul_pow, ← pow_mul]
        have : P.natDegree * k = (P.natDegree - m) * k + k * m := by
          rw [mul_comm k m, ← add_mul, Nat.sub_add_cancel hm']
        rw [this, pow_add]; ring
    _ = 0 := by rw [e, mul_zero]

theorem tuple_condition_of_hat_coordinates : ∀ (D : IsHypersurfacePresentation) Γ M w Ξ Y s 𝔇 β h, ScaledLaurentMonomialData S D Γ M w Ξ Y s 𝔇 β h → ∀ x : fin_succ_index D → BoundedProductRing D M w,
    (∀ i, (x i).1 = hat D 1 (s · i)) → ∀ r, complex_scalar_tuple_condition x ⊤ r := by
  intro D Γ M w Ξ Y s 𝔇 β h hch x hx0
  obtain ⟨⟨tendsto_inv_pow_at_top_zero, Δ, z, -, h_loc_6245, -, h_loc_84⟩, -, ⟨⟨M0, -, h_arg_4942, h_le_6858⟩, -⟩⟩ := hch
  obtain ⟨-, ⟨exists_continuous_polynomial_divided_difference, h_arg_11160, -, hdom⟩, -⟩ := h_loc_84
  have hM3 : D.norm_kronecker_eq_mul M ≤ D.norm_kronecker_eq_mul 3 := h_arg_4942.trans h_le_6858
  have hx : ∀ j (p : D.X × ℂ), (x j).1 p = p.2 * s p.1 j := fun j p => by rw [hx0]; simp [hat]
  letI : Algebra (MvPolynomial (fin_succ_index D) (⊤ : Subring ℂ)) (BoundedProductRing D M w) := (automorphy_factor_norm_bounds x ⊤).toAlgebra
  have hC : ∀ c : ℂ, algebraMap ℂ (BoundedProductRing D M w) c =
      algebraMap (MvPolynomial (fin_succ_index D) (⊤ : Subring ℂ)) (BoundedProductRing D M w) (C ⟨c, Subring.mem_top c⟩) := by
    intro c; show _ = automorphy_factor_norm_bounds x ⊤ _; simp [automorphy_factor_norm_bounds]
  have h_loc_17455 : ∀ c : ℂ, IsIntegral (MvPolynomial (fin_succ_index D) (⊤ : Subring ℂ)) (algebraMap ℂ (BoundedProductRing D M w) c) := fun c => by
    rw [hC]; exact isIntegral_algebraMap
  let e : ℂ →+* (⊤ : Subring ℂ) := (RingHom.id ℂ).codRestrict ⊤ fun c => Subring.mem_top c
  have he : ∀ c, ((e c : (⊤ : Subring ℂ)) : ℂ) = c := fun c => rfl
  have h_loc_6635 : (automorphy_factor_norm_bounds x ⊤).comp (MvPolynomial.map e) =
      (aeval x : MvPolynomial (fin_succ_index D) ℂ →ₐ[ℂ] BoundedProductRing D M w).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [automorphy_factor_norm_bounds, he]
    · intro i; simp [automorphy_factor_norm_bounds]
  let Z : Fin tendsto_inv_pow_at_top_zero → BoundedProductRing D M w := fun i =>
    ⟨hat D 1 (z · i), hat_mem_bounded_product (by rw [mul_one]; exact is_weight_form_mono _ hM3 (h_loc_6245.exists_valuation_comparison_family i))⟩
  have int_109 : ∀ j (p : D.X × ℂ), (Z j).1 p = p.2 * z p.1 j := fun j p => by simp [Z, hat]
  have h_loc_5685 : ∀ i, IsIntegral (MvPolynomial (fin_succ_index D) (⊤ : Subring ℂ)) (Z i) := by
    intro i
    obtain ⟨Q, h_monic_31, h_loc_6632, h_loc_16921, -⟩ := hdom i
    have e0 := polynomial_relation_of_coordinate_family Q (fun m => (h_loc_6632 m).1) (fun y => exists_continuous_polynomial_divided_difference * z y i) s h_loc_16921 x hx (exists_continuous_polynomial_divided_difference • Z i)
      (fun p => by simp [int_109]; try ring)
    have hI : IsIntegral (MvPolynomial (fin_succ_index D) (⊤ : Subring ℂ)) (exists_continuous_polynomial_divided_difference • Z i) := by
      refine ⟨Q.map (MvPolynomial.map e), h_monic_31.map _, ?_⟩
      rw [Polynomial.eval₂_map,
        show algebraMap (MvPolynomial (fin_succ_index D) (⊤ : Subring ℂ)) (BoundedProductRing D M w) = automorphy_factor_norm_bounds x ⊤ from rfl, h_loc_6635]
      exact e0
    have e : Z i = algebraMap ℂ (BoundedProductRing D M w) exists_continuous_polynomial_divided_difference⁻¹ * (exists_continuous_polynomial_divided_difference • Z i) := by
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul, inv_mul_cancel₀ h_arg_11160, one_smul]
    rw [e]; exact (h_loc_17455 _).mul hI
  let even_theta_relations_valuation_condition := Algebra.adjoin (MvPolynomial (fin_succ_index D) (⊤ : Subring ℂ)) (Set.range Z)
  haveI : Algebra.IsIntegral (MvPolynomial (fin_succ_index D) (⊤ : Subring ℂ)) even_theta_relations_valuation_condition :=
    Algebra.IsIntegral.adjoin (by rintro _ ⟨i, rfl⟩; exact h_loc_5685 i)
  have h_mem_1565 : ∀ q : MvPolynomial (Fin tendsto_inv_pow_at_top_zero) ℂ, aeval Z q ∈ even_theta_relations_valuation_condition := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.aeval_C, hC]; exact Subalgebra.algebraMap_mem _ _
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p j hp => rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp (Algebra.subset_adjoin ⟨j, rfl⟩)
  have hgen : ∀ k f (hf : D.OrthogonalTripotentDecomposition M (w * k) f),
      IsIntegral (MvPolynomial (fin_succ_index D) (⊤ : Subring ℂ)) (⟨hat D k f, hat_mem_bounded_product hf⟩ : BoundedProductRing D M w) := by
    intro k f hf
    obtain ⟨P, h_loc_542, h_loc_15897, h_le_7967⟩ := h_loc_6245.int M k f M0 hf
    have e0 := polynomial_relation_of_coordinate_family P (fun m => (h_loc_15897 m).1) f z h_le_7967 Z int_109 ⟨hat D k f, hat_mem_bounded_product hf⟩ (fun p => rfl)
    let φ : MvPolynomial (Fin tendsto_inv_pow_at_top_zero) ℂ →+* even_theta_relations_valuation_condition :=
      (aeval Z : MvPolynomial (Fin tendsto_inv_pow_at_top_zero) ℂ →ₐ[ℂ] BoundedProductRing D M w).toRingHom.codRestrict even_theta_relations_valuation_condition h_mem_1565
    have hI : IsIntegral even_theta_relations_valuation_condition (⟨hat D k f, hat_mem_bounded_product hf⟩ : BoundedProductRing D M w) := by
      refine ⟨P.map φ, h_loc_542.map _, ?_⟩
      rw [Polynomial.eval₂_map, show (algebraMap even_theta_relations_valuation_condition (BoundedProductRing D M w)).comp φ =
        (aeval Z : MvPolynomial (Fin tendsto_inv_pow_at_top_zero) ℂ →ₐ[ℂ] BoundedProductRing D M w).toRingHom from RingHom.ext fun q => rfl]
      exact e0
    exact isIntegral_trans _ hI
  have key : ∀ (F : D.X × ℂ → ℂ) (hF : F ∈ BoundedProductRing D M w),
      IsIntegral (MvPolynomial (fin_succ_index D) (⊤ : Subring ℂ)) (⟨F, hF⟩ : BoundedProductRing D M w) := by
    intro F hF
    unfold BoundedProductRing at hF
    induction hF using Algebra.adjoin_induction with
    | mem u hu =>
      obtain ⟨k, f, hf, rfl⟩ := hu
      exact hgen k f hf
    | algebraMap c => exact h_loc_17455 c
    | add u v _ _ hu wed_100 => exact hu.add wed_100
    | mul u v _ _ hu wed_100 => exact hu.mul wed_100
  intro r
  exact key r.1 r.2

theorem finite_family_of_trace_nondegeneracy_1 (h5 : F.lie_trace_nondegeneracy) (hB : valuation_extension_neighborhood_principle) : differential_valuation_polynomial_condition S := finite_type_of_tuple_condition S h5 hB (tuple_condition_of_hat_coordinates S)

theorem finite_type_of_trace_nondegenerate (h5 : F.lie_trace_nondegeneracy) : differential_valuation_polynomial_condition S := finite_family_of_trace_nondegeneracy_1 S h5 valuation_extension_principle_holds_2

end finite_scale_index.IntegralFieldExtensions_4
