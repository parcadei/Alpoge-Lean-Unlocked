import P.RationalAdjointSpan_M57200
import P.DirectionalDerivativeComp_M95539

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.holds_after_finite_extension
open Matrix Complex Filter Topology Metric SiegelGeometry.holds_for_admissible_forms is_admissible_matrix.holds_for_admissible_forms Kronecker
open SiegelGeometry.holds_for_admissible_forms (analytic_linear_map_matrix fderiv_matrix_linear_form mem_submodule_of_annihilator_vanishes directional_derivative_comp_1 directional_derivative_congr_2)

namespace matrices_over_subring
theorem one_le_integral_lift {u : ℂ} (h : u ∈ matrix_point_compatibility) : 1 ≤ exists_integral_lift_of_integer u := by
  have h0 : 0 < u.im := h
  rw [exists_integral_lift_of_integer, le_div_iff₀ h0, Complex.sq_norm, normSq_apply]
  simp only [add_re, add_im, I_re, I_im]
  nlinarith [mul_self_nonneg (u.re + 0), mul_self_nonneg u.im]

theorem log_analytic_growth {F : ℂ → ℝ} {C : ℝ} {c : ℕ} (h : ∀ u ∈ matrix_point_compatibility, 0 < F u ∧ F u ≤ C * exists_integral_lift_of_integer u ^ c) :
    analytic_weight_condition_3 fun u => Real.log (F u) := fun ε hε => by
  obtain ⟨Y, hY⟩ := eventually_atTop.1 ((((Asymptotics.isLittleO_const_id_atTop (Real.log (C * 5 ^ c))).add
    (Real.isLittleO_log_id_atTop.const_mul_left c)).bound hε).and (eventually_ge_atTop 1))
  refine ⟨Y, fun u h1 h2 => ?_⟩
  obtain ⟨h3, h4⟩ := hY _ h2
  have h0 : 0 < u.im := zero_lt_one.trans_le h4
  obtain ⟨h5, abv_100⟩ := h u h0
  have com_109 := zero_lt_one.trans_le (one_le_integral_lift (u := u) h0)
  have h7 : 0 < C := (mul_pos_iff_of_pos_right (pow_pos com_109 c)).1 (h5.trans_le abv_100)
  have h_loc_9582 : exists_integral_lift_of_integer u ≤ 5 * u.im := by
    rw [exists_integral_lift_of_integer, div_le_iff₀ h0, Complex.sq_norm, normSq_apply]
    simp only [add_re, add_im, I_re, I_im, add_zero]
    nlinarith [abs_le.1 h1, mul_self_nonneg (u.im - 1)]
  refine (Real.log_le_log h5 (abv_100.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ com_109.le h_loc_9582 c) h7.le))).trans ?_
  rw [mul_pow, ← mul_assoc, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  exact (le_abs_self _).trans (h3.trans_eq (by rw [id, Real.norm_of_nonneg h0.le]))

variable {g : TranslatedThresholdFamily} {p q : Type} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]

theorem analytic_at_orbit_coordinates (R : IntegralMatrixAction g p) {β : ℂ → invariant_forms_submodule g} {u : ℂ} (h : AnalyticAt ℂ β u) (h' : ∀ᶠ t in 𝓝 u, β t ∈ g.X) :
    matrix_analytic_on ℝ (fun t => R.H (β t)) {u} ∧ matrix_analytic_on ℝ (fun t => R.K (β t)) {u} ∧ ∀ᶠ t in 𝓝 u, (R.H (β t)).PosDef ∧
      ∀ w : ℂ, matrix_directional_derivative ℝ (fun t => R.H (β t)) t w = R.H (β t) * matrix_directional_derivative ℝ (fun t => R.K (β t)) t (I * w) := by
  refine ⟨fun i j t ht => ?_, fun i j t ht => ?_, (h'.and h.eventually_analyticAt).mono fun t ⟨h1, h2⟩ =>
    ⟨(R.pos _ h1).1, fun w => ?_⟩⟩
  · rw [ht]; exact (R.ana_103.2 i j _ h'.self_of_nhds).comp h.restrictScalars
  · rw [ht]; exact (R.ana_103.1 i j _ h'.self_of_nhds).comp h.restrictScalars
  · have h3 := h2.differentiableAt
    rw [directional_derivative_comp_1 (fun i j => (R.ana_103.2 i j _ h1).differentiableAt) (h3.restrictScalars ℝ),
      directional_derivative_comp_1 (fun i j => (R.ana_103.1 i j _ h1).differentiableAt) (h3.restrictScalars ℝ), (R.pos _ h1).2,
      h3.fderiv_restrictScalars ℝ]
    exact congrArg (fun z => _ * matrix_directional_derivative ℝ R.K _ z) ((fderiv ℂ β t).map_smul I w).symm

theorem cast_mul_vec (A B : Matrix p p ℤ) : projective_line_zero_count (A * B) = projective_line_zero_count A * projective_line_zero_count B := Matrix.map_mul (f := Int.castRingHom ℝ)
theorem realification_identity_matrix : projective_line_zero_count (1 : Matrix p p ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
omit [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] in
theorem coordinate_map_kronecker (A : Matrix p p ℤ) (B : Matrix q q ℤ) : projective_line_zero_count (A ⊗ₖ B) = projective_line_zero_count A ⊗ₖ projective_line_zero_count B :=
  Matrix.ext fun _ _ => Int.cast_mul _ _

section
omit [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {f f' : E → Matrix p p ℝ} {k : E → Matrix q q ℝ}
theorem matrix_analytic_on_const (A : Matrix p p ℝ) : matrix_analytic_on ℝ (fun _ : E => A) s := fun _ _ => analyticOnNhd_const
theorem directional_derivative_const (A : Matrix p p ℝ) (x w : E) : matrix_directional_derivative ℝ (fun _ : E => A) x w = 0 := Matrix.ext fun i j => by simp [matrix_directional_derivative]
theorem matrix_analytic_on_kronecker (h : matrix_analytic_on ℝ f s) (h' : matrix_analytic_on ℝ k s) : matrix_analytic_on ℝ (fun x => f x ⊗ₖ k x) s := fun i j => (h i.1 j.1).mul (h' i.2 j.2)
theorem directional_derivative_tensor (h : matrix_analytic_on ℝ f s) (h' : matrix_analytic_on ℝ k s) {x : E} (hx : x ∈ s) (w : E) :
    matrix_directional_derivative ℝ (fun x => f x ⊗ₖ k x) x w = matrix_directional_derivative ℝ f x w ⊗ₖ k x + f x ⊗ₖ matrix_directional_derivative ℝ k x w := Matrix.ext fun i j => by
  show fderiv ℝ (fun y => f y i.1 j.1 * k y i.2 j.2) x w = _ * _ + _ * _
  rw [fderiv_fun_mul (h _ _ x hx).differentiableAt (h' _ _ x hx).differentiableAt, add_comm, mul_comm]
  rfl
theorem directional_derivative_add_1 (h : matrix_analytic_on ℝ f s) (h' : matrix_analytic_on ℝ f' s) {x : E} (hx : x ∈ s) (w : E) :
    matrix_directional_derivative ℝ (fun x => f x + f' x) x w = matrix_directional_derivative ℝ f x w + matrix_directional_derivative ℝ f' x w := Matrix.ext fun i j => by
  show fderiv ℝ (fun y => f y i j + f' y i j) x w = _
  rw [fderiv_fun_add (h _ _ x hx).differentiableAt (h' _ _ x hx).differentiableAt]
  rfl
end

def exists_pos_of_local_eval_bounds (R : IntegralMatrixAction g p) (R' : IntegralMatrixAction g q) : IntegralMatrixAction g (p × q) where
  ρ := ⟨⟨fun γ => R.ρ γ ⊗ₖ R'.ρ γ, by simp⟩, fun γ δ => by simp only [map_mul, mul_kronecker_mul]⟩
  K v := R.K v ⊗ₖ (1 : Matrix q q ℝ) + (1 : Matrix p p ℝ) ⊗ₖ R'.K v
  H v := R.H v ⊗ₖ R'.H v
  ana_103 := ⟨fun i j => (matrix_analytic_on_kronecker R.ana_103.1 (matrix_analytic_on_const 1) i j).add (matrix_analytic_on_kronecker (matrix_analytic_on_const 1) R'.ana_103.1 i j), matrix_analytic_on_kronecker R.ana_103.2 R'.ana_103.2⟩
  pos v wed_100 := ⟨(R.pos v wed_100).1.kronecker (R'.pos v wed_100).1, fun w => by
    rw [directional_derivative_tensor R.ana_103.2 R'.ana_103.2 wed_100, directional_derivative_add_1 (matrix_analytic_on_kronecker R.ana_103.1 (matrix_analytic_on_const 1)) (matrix_analytic_on_kronecker (matrix_analytic_on_const 1) R'.ana_103.1) wed_100,
      directional_derivative_tensor R.ana_103.1 (matrix_analytic_on_const 1) wed_100, directional_derivative_tensor (matrix_analytic_on_const 1) R'.ana_103.1 wed_100, directional_derivative_const, directional_derivative_const, kronecker_zero,
      zero_kronecker, add_zero, zero_add, mul_add, ← mul_kronecker_mul, ← mul_kronecker_mul, mul_one, mul_one,
      (R.pos v wed_100).2, (R'.pos v wed_100).2]⟩
  inv γ v wed_100 := by
    show (projective_line_zero_count (R.ρ γ ⊗ₖ R'.ρ γ))ᵀ * _ * projective_line_zero_count (R.ρ γ ⊗ₖ R'.ρ γ) = _
    rw [coordinate_map_kronecker, ← kroneckerMap_transpose, ← mul_kronecker_mul, ← mul_kronecker_mul, R.inv γ v wed_100, R'.inv γ v wed_100]
  scaled_span_pow_mul_mem β h h' := by
    obtain ⟨C, c, h1⟩ := R.scaled_span_pow_mul_mem β h h'
    obtain ⟨C', c', h2⟩ := R'.scaled_span_pow_mul_mem β h h'
    refine ⟨C * C', c + c', fun u hu i j => ?_⟩
    rw [inv_kronecker, pow_add, mul_mul_mul_comm]
    have h0 := (abs_nonneg _).trans (h1 u hu i.1 j.1).1
    exact ⟨(abs_mul _ _).trans_le (mul_le_mul (h1 u hu _ _).1 (h2 u hu _ _).1 (abs_nonneg _) h0),
      (abs_mul _ _).trans_le (mul_le_mul (h1 u hu _ _).2 (h2 u hu _ _).2 (abs_nonneg _) h0)⟩

def triv (g : TranslatedThresholdFamily) (q : Type) [Fintype q] [DecidableEq q] : IntegralMatrixAction g q where
  ρ := 1
  K _ := 0
  H _ := 1
  ana_103 := ⟨matrix_analytic_on_const 0, matrix_analytic_on_const 1⟩
  pos v _ := ⟨PosDef.one, fun w => by rw [directional_derivative_const, directional_derivative_const, mul_zero]⟩
  inv γ v _ := by rw [MonoidHom.one_apply, realification_identity_matrix, transpose_one, mul_one, mul_one]
  scaled_span_pow_mul_mem β _ _ := ⟨1, 0, fun u _ i j => by
    rw [inv_one, and_self_iff, one_apply]
    split_ifs <;> simp⟩

def exists_dual_coordinate_expansion (u1 : dedekind_valuation_condition_1) (mem_subfield_of_algebraic_sequence : matrix_inv_and_det_derivative_formulas) (R : IntegralMatrixAction g p) : IntegralMatrixAction g p where
  ρ := ⟨⟨fun γ => (R.ρ γ⁻¹)ᵀ, by simp⟩, fun γ δ => by simp only [_root_.mul_inv_rev, map_mul, transpose_mul]⟩
  K v := -(R.K v)ᵀ
  H v := (R.H v)⁻¹
  ana_103 := ⟨fun i j => (R.ana_103.1 j i).neg, ((u1 ℝ _ g.X).2.2 p R.H R.ana_103.2).2.2 fun v wed_100 => (R.pos v wed_100).1.det_pos.ne'⟩
  pos v wed_100 := ⟨(R.pos v wed_100).1.inv, fun w => by
    have h0 := (R.pos v wed_100).1.det_pos.ne'
    have h1 : ∀ v ∈ g.X, (R.H v)ᵀ = R.H v := fun v wed_100 => (R.pos v wed_100).1.1
    have h2 : matrix_directional_derivative ℝ R.H v w = (matrix_directional_derivative ℝ R.H v w)ᵀ :=
      (directional_derivative_congr_2 (f := fun v => (R.H v)ᵀ) (Eventually.mono (g.op.mem_nhds wed_100) h1) w).symm
    have h3 : matrix_directional_derivative ℝ (fun v => -(R.K v)ᵀ) v (I • w) = -(matrix_directional_derivative ℝ R.K v (I • w))ᵀ := Matrix.ext fun i j => by
      show fderiv ℝ (fun y => -R.K y j i) v _ = _
      rw [fderiv_fun_neg]
      rfl
    rw [(mem_subfield_of_algebraic_sequence ℝ _ p R.H v w (fun i j t ht => ht ▸ R.ana_103.2 i j v wed_100) h0).1, h2, (R.pos v wed_100).2, transpose_mul, h1 v wed_100, h3,
      mul_assoc, mul_nonsing_inv_cancel_right _ _ h0.isUnit, mul_neg]⟩
  inv γ v wed_100 := by
    have h1 : projective_line_zero_count (R.ρ γ) * projective_line_zero_count (R.ρ γ⁻¹) = 1 := by rw [← cast_mul_vec, ← map_mul, mul_inv_cancel, map_one, realification_identity_matrix]
    show projective_line_zero_count (R.ρ γ⁻¹) * _ * (projective_line_zero_count (R.ρ γ⁻¹))ᵀ = _
    rw [← R.inv γ v wed_100, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← transpose_nonsing_inv, inv_eq_right_inv h1, mul_assoc]
  scaled_span_pow_mul_mem β h h' := by
    obtain ⟨C, c, h1⟩ := R.scaled_span_pow_mul_mem β h h'
    refine ⟨C, c, fun u hu i j => ?_⟩
    rw [nonsing_inv_nonsing_inv _ (R.pos _ (h' hu)).1.det_pos.ne'.isUnit]
    exact (h1 u hu i j).symm

theorem kronecker_mul_vec_eq_mul {R : Type} [CommRing R] (A B M : Matrix p p R) (x : p × p) :
    ((A ⊗ₖ Bᵀ) *ᵥ fun y : p × p => M y.1 y.2) x = (A * M * B) x.1 x.2 := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type_right, kroneckerMap_apply, Matrix.mul_apply, Finset.sum_mul,
    transpose_apply, mul_right_comm]
end matrices_over_subring

open matrices_over_subring in
theorem addition_formula_derivatives : polynomial_specialization_of_degree_and_identity := by
  intro u1 shifted_commutator_sandwich_eq_zero norm_continuity_condition analytic_derivative_bound_holds derivation_eq_on_transcendence_basis g d e _ _ h S Γ hcov hconn p _ _ R Λ hΛ q hq q' hq' b hb
  obtain ⟨r, B, hB, hinj, hC⟩ := norm_continuity_condition p Λ
  have hX : ∀ x ∈ S, x.2.1 ∈ g.X := fun x hx => (hcov.mem x hx).2 1 (one_mem _)
  have pr : ∀ {f : invariant_forms_submodule g → ℝ} (x : conjugate_point_condition g d e), AnalyticAt ℝ f x.2.1 → AnalyticAt ℝ (fun x : conjugate_point_condition g d e => f x.2.1) x :=
    fun x h => h.comp (f := fun x : conjugate_point_condition g d e => x.2.1) (analyticAt_fst.comp analyticAt_snd)
  have pc : ∀ {β : ℂ → conjugate_point_condition g d e} {u}, AnalyticAt ℂ β u → AnalyticAt ℂ (fun t => (β t).2.1) u := fun h =>
    analyticAt_fst.comp (analyticAt_snd.comp h)
  have bounded_rename_monomial_mul_var : ∀ c : Fin r → ℝ, B.map (Int.cast : ℤ → ℝ) *ᵥ c ∈
      Submodule.span ℝ ((fun (b : p → ℤ) i => (b i : ℝ)) '' (Λ : Set (p → ℤ))) := fun c => by
    rw [pi_eq_sum_univ' c, mulVec_sum]
    refine sum_mem fun k _ => ?_
    rw [mulVec_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (hB _).2 ⟨Pi.single k 1, rfl⟩, funext fun i => by simp⟩)
  have inv : ∀ γ ∈ Γ, ∀ v ∈ g.X, matrix_pair_invariant (R.H (act_on_analytic_coordinates γ v)) (B.map (Int.cast : ℤ → ℝ)) =
      matrix_pair_invariant (R.H v) (B.map (Int.cast : ℤ → ℝ)) := fun γ hγ v wed_100 => by
    obtain ⟨C, h1, h2⟩ := hC (R.ρ γ) (R.ρ γ⁻¹) (by rw [← map_mul, mul_inv_cancel, map_one])
      fun b hb => ⟨hΛ γ hγ b hb, hΛ _ (inv_mem hγ) b hb⟩
    have h3 : projective_line_zero_count (R.ρ γ) * B.map (Int.cast : ℤ → ℝ) = B.map (Int.cast : ℤ → ℝ) * projective_line_zero_count C :=
      (Matrix.map_mul (f := Int.castRingHom ℝ)).symm.trans (h1 ▸ Matrix.map_mul (f := Int.castRingHom ℝ))
    have h4 : (projective_line_zero_count C).det * (projective_line_zero_count C).det = 1 := by
      rw [projective_line_zero_count, ← Int.cast_det, ← sq]; exact_mod_cast h2
    rw [matrix_pair_invariant, matrix_pair_invariant, ← R.inv γ v wed_100, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul,
      Matrix.mul_assoc _ (projective_line_zero_count (R.ρ γ)), h3, transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (projective_line_zero_count C)ᵀ,
      Matrix.mul_assoc (projective_line_zero_count C)ᵀ, det_mul, det_mul, det_transpose, mul_right_comm, h4, one_mul]
  obtain ⟨c, rfl⟩ := (hB b).1 hb
  rw [show (fun i => ((B *ᵥ c) i : ℝ)) = B.map (Int.cast : ℤ → ℝ) *ᵥ fun k => (c k : ℝ) from
    funext fun i => RingHom.map_mulVec (Int.castRingHom ℝ) B c i]
  clear hB hC hb hΛ
  generalize B.map (Int.cast : ℤ → ℝ) = A at *
  have pos : ∀ v ∈ g.X, 0 < (Aᵀ * R.H v * A).det := fun v wed_100 =>
    ((R.pos v wed_100).1.conjTranspose_mul_mul_same hinj).det_pos
  have ana_103 := ((u1 ℝ _ g.X).2.2 _ _ ((u1 ℝ _ g.X).1 _ _ _ _ (fun _ => A) ((u1 ℝ _ g.X).1 _ _ _ (fun _ => Aᵀ) _
    (fun _ _ => analyticOnNhd_const) R.ana_103.2).1 fun _ _ => analyticOnNhd_const).1).1
  have algebraic_relation_of_cofinite_specializations := analytic_derivative_bound_holds g d e h S Γ hcov hconn.2 (fun x => matrix_pair_invariant (R.H x.2.1) A) (fun x hx =>
    pr (f := fun v => matrix_pair_invariant (R.H v) A) x ((analyticAt_log (pos _ (hX x hx))).comp
      (f := fun v => (Aᵀ * R.H v * A).det) (ana_103 _ (hX x hx)))) (fun γ hγ x hx => inv γ hγ _ (hX x hx)) (fun β u h1 h2 => by
      obtain ⟨a1, a2, a3⟩ := analytic_at_orbit_coordinates R (pc h1) (h2.mono fun t => hX _)
      exact (shifted_commutator_sandwich_eq_zero p _ _ _ A u a1 a2 a3 hinj).1) fun β hβ => by
    obtain ⟨C, n, h1⟩ := R.scaled_span_pow_mul_mem (fun u => (β u).2.1) (fun u hu => pc (hβ.ana_103 u hu)) fun u hu => hX _ (hβ.mem u hu)
    obtain ⟨a, ha⟩ := Finite.exists_le fun x : Fin r × Fin r => ∑ l, ∑ k, |A k x.1| * |A l x.2|
    refine log_analytic_growth (C := (Fintype.card (Fin r)).factorial * (a * |C|) ^ Fintype.card (Fin r))
      (c := n * Fintype.card (Fin r)) fun u hu => ⟨pos _ (hX _ (hβ.mem u hu)), (le_abs_self _).trans
        ((det_le (abv := AbsoluteValue.abs) (x := a * (|C| * exists_integral_lift_of_integer u ^ n)) fun i j => ?_).trans_eq (by
          rw [nsmul_eq_mul, pow_mul, mul_assoc _ (_ ^ _), ← mul_pow, mul_assoc a]))⟩
    have com_109 := pow_nonneg (zero_le_one.trans (one_le_integral_lift hu)) n
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (ha (i, j)) (mul_nonneg (abs_nonneg C) com_109))
    simp only [AbsoluteValue.abs_apply, Matrix.mul_apply, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_))
    rw [abs_mul, abs_mul, mul_right_comm]
    exact mul_le_mul_of_nonneg_left ((h1 u hu k l).1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) com_109))
      (by positivity)
  refine mem_submodule_of_annihilator_vanishes _ _ fun l hl => ?_
  rw [sub_mulVec, map_sub, sub_eq_zero]
  obtain ⟨l', hl'⟩ : ∃ l' : Matrix p p ℝ →ₗ[ℝ] ℝ, ∀ M, l' M = l (M *ᵥ A *ᵥ fun k => (c k : ℝ)) :=
    ⟨⟨⟨fun M => l (M *ᵥ A *ᵥ fun k => (c k : ℝ)), fun M N => by rw [add_mulVec, map_add]⟩,
      fun t M => (congrArg l (smul_mulVec ..)).trans (map_smul l _ _)⟩, fun _ => rfl⟩
  rw [← hl', ← hl']
  refine derivation_eq_on_transcendence_basis g d e h S Γ hcov hconn.2 (fun x => l' (R.K x.2.1)) (fun x hx =>
    pr (f := fun v => l' (R.K v)) x (analytic_linear_map_matrix l' fun i j => R.ana_103.1 i j _ (hX x hx))) (fun β h1 h2 => ?_) q hq q' hq'
  obtain ⟨a1, a2, a3⟩ := analytic_at_orbit_coordinates R (pc h1) (h2.mono fun t => hX _)
  obtain ⟨C, hC⟩ := (shifted_commutator_sandwich_eq_zero p _ _ _ A 0 a1 a2 a3 hinj).2 (by
    have le_one_sub_inv_mul : (fun t => matrix_pair_invariant (R.H (β t).2.1) A) =ᶠ[𝓝 0] fun _ => matrix_pair_invariant (R.H q.2.1) A := h2.mono fun t ht => algebraic_relation_of_cofinite_specializations _ ht q hq
    have iterate_two_pow_le_ack : ∀ w, fderiv ℝ (fun z => fderiv ℝ (fun t => matrix_pair_invariant (R.H (β t).2.1) A) z w) 0 w = 0 := fun w => by
      rw [Filter.EventuallyEq.fderiv_eq (f := fun _ => (0 : ℝ)) ((le_one_sub_inv_mul.fderiv (𝕜 := ℝ)).mono fun t ht => by simp [ht])]
      simp
    rw [etale_solution_det, iterate_two_pow_le_ack, iterate_two_pow_le_ack, add_zero])
  rw [fderiv_matrix_linear_form l' fun i j => (a2 i j 0 rfl).differentiableAt, hl', mulVec_mulVec, hC, ← mulVec_mulVec]
  exact hl _ (bounded_rename_monomial_mul_var _)

namespace matrices_over_subring
variable {p : Type} [Fintype p] [DecidableEq p]
theorem real_span_of_integral_matrix_span {Γ : Type} (s : Set Γ) (ρ : Γ → Matrix p p ℤ) {M : Matrix p p ℝ} (h : (fun y : p × p => M y.1 y.2) ∈
    Submodule.span ℝ ((fun (b : p × p → ℤ) i => (b i : ℝ)) ''
      (Submodule.span ℤ ((fun γ (y : p × p) => ρ γ y.1 y.2) '' s) : Set (p × p → ℤ)))) :
    M ∈ Submodule.span ℝ ((fun γ => projective_line_zero_count (ρ γ)) '' s) := by
  let φ : (p × p → ℝ) →ₗ[ℝ] Matrix p p ℝ := ⟨⟨fun x => of fun i j => x (i, j), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine (Submodule.span_le (p := (Submodule.span ℝ ((fun γ => projective_line_zero_count (ρ γ)) '' s)).comap φ)).2 ?_ h
  rintro _ ⟨b, hb, rfl⟩
  show (fun i => (b i : ℝ)) ∈ (Submodule.span ℝ ((fun γ => projective_line_zero_count (ρ γ)) '' s)).comap φ
  induction hb using Submodule.span_induction with
  | mem b hb => obtain ⟨γ, hγ, rfl⟩ := hb; exact Submodule.subset_span ⟨γ, hγ, rfl⟩
  | zero => rw [show (fun i => ((0 : p × p → ℤ) i : ℝ)) = 0 from funext fun _ => Int.cast_zero]; exact zero_mem _
  | add a b _ _ ha hb =>
    rw [show (fun i => ((a + b) i : ℝ)) = (fun i => (a i : ℝ)) + fun i => (b i : ℝ) from funext fun i => Int.cast_add _ _]
    exact add_mem ha hb
  | smul t a _ ha =>
    rw [show (fun i => ((t • a) i : ℝ)) = (t : ℝ) • fun i => (a i : ℝ) from funext fun i => Int.cast_mul _ _]
    exact Submodule.smul_mem _ _ ha

theorem connected_invariant_open_comparison (key : arithmetic_family_specialization_condition) {g : TranslatedThresholdFamily} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (conjugate_point_condition g d e)}
    {Γ : Subgroup (GermExpressionBound g)} (hcov : InvariantPrincipalOpenData h S Γ) (hconn : IsConnected S) (R : IntegralMatrixAction g p) {q q' : conjugate_point_condition g d e} (hq : q ∈ S)
    (hq' : q' ∈ S) : R.K q.2.1 - R.K q'.2.1 ∈ Submodule.span ℝ ((fun γ => projective_line_zero_count (R.ρ γ)) '' Γ) := by
  have e1 : ∀ {T : Type} [CommRing T] (A M : Matrix p p T), (A ⊗ₖ (1 : Matrix p p T)) *ᵥ (fun y => M y.1 y.2) =
      fun y => (A * M) y.1 y.2 := fun A M => funext fun y => by rw [← transpose_one, kronecker_mul_vec_eq_mul, mul_one]
  obtain ⟨R', r1, r2⟩ : ∃ R' : IntegralMatrixAction g (p × p), (∀ γ, R'.ρ γ = R.ρ γ ⊗ₖ (1 : Matrix p p ℤ)) ∧
      ∀ v, R'.K v = R.K v ⊗ₖ (1 : Matrix p p ℝ) := ⟨exists_pos_of_local_eval_bounds R (triv g p), fun _ => rfl, fun v =>
    (congrArg (_ + ·) (kronecker_zero (1 : Matrix p p ℝ))).trans (add_zero _)⟩
  have := key g d e h S Γ hcov hconn _ R' (Submodule.span ℤ ((fun γ (y : p × p) => R.ρ γ y.1 y.2) '' Γ))
    (fun γ hγ b hb => (Submodule.span_le (p := (Submodule.span ℤ ((fun γ (y : p × p) => R.ρ γ y.1 y.2) '' Γ)).comap
      (R'.ρ γ).mulVecLin)).2 (by
        rintro _ ⟨δ, hδ, rfl⟩
        refine Submodule.subset_span ⟨γ * δ, mul_mem hγ hδ, ?_⟩
        rw [mulVecLin_apply, r1, e1, ← map_mul]) hb) q hq q' hq' _ (Submodule.subset_span ⟨1, one_mem Γ, rfl⟩)
  have e2 : ∀ A : Matrix p p ℝ, (A ⊗ₖ (1 : Matrix p p ℝ)) *ᵥ (fun y => (R.ρ 1 y.1 y.2 : ℝ)) = fun y => A y.1 y.2 :=
    fun A => (e1 A (projective_line_zero_count (R.ρ 1))).trans (by rw [map_one, realification_identity_matrix, mul_one])
  rw [sub_mulVec, r2, r2, e2, e2] at this
  exact real_span_of_integral_matrix_span _ _ this
end matrices_over_subring

open matrices_over_subring in
theorem comp_add_vector : continuity_of_differential_and_specialization := by
  intro u1 mem_subfield_of_algebraic_sequence key g d e _ _ h S Γ hcov hconn p _ _ R q hq q' hq'
  obtain ⟨R', r1, r2⟩ : ∃ R' : IntegralMatrixAction g (p × p), (∀ γ, projective_line_zero_count (R'.ρ γ) = projective_line_zero_count (R.ρ γ) ⊗ₖ (projective_line_zero_count (R.ρ γ⁻¹))ᵀ) ∧
      ∀ v, R'.K v = R.K v ⊗ₖ (1 : Matrix p p ℝ)ᵀ + (1 : Matrix p p ℝ) ⊗ₖ (-R.K v)ᵀ :=
    ⟨exists_pos_of_local_eval_bounds R (exists_dual_coordinate_expansion u1 mem_subfield_of_algebraic_sequence R), fun γ => coordinate_map_kronecker (R.ρ γ) (R.ρ γ⁻¹)ᵀ, fun v => by rw [transpose_one]; rfl⟩
  obtain ⟨l, hl, h1⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).1 (connected_invariant_open_comparison key hcov hconn R' hq hq')
  have h2 : ∀ b, (R.K q.2.1 - R.K q'.2.1) * b - b * (R.K q.2.1 - R.K q'.2.1) =
      ∑ γ ∈ l.support, l γ • (projective_line_zero_count (R.ρ γ) * b * projective_line_zero_count (R.ρ γ⁻¹)) := fun b => Matrix.ext fun i j => by
    have e2 := congrArg (fun M => (M *ᵥ fun y : p × p => b y.1 y.2) (i, j)) h1
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_mulVec, smul_mulVec, sub_mulVec, add_mulVec,
      Pi.sub_apply, Pi.add_apply, r1, r2, kronecker_mul_vec_eq_mul, Finset.sum_apply, Pi.smul_apply, mul_one, one_mul, mul_neg,
      Matrix.neg_apply] at e2
    simp only [sub_mul, mul_sub, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, e2]
    ring
  refine ⟨l.support, l, fun γ hγ => hl hγ, fun b => ?_⟩
  have h3 := congrArg (· * b) (h2 1)
  simp only [mul_one, one_mul, sub_self, zero_mul, ← cast_mul_vec, ← map_mul, mul_inv_cancel, map_one, realification_identity_matrix,
    Finset.sum_mul, smul_mul_assoc] at h3
  simp only [h2, smul_sub, Finset.sum_sub_distrib, ← h3, sub_zero]

end finite_scale_index.holds_after_finite_extension
