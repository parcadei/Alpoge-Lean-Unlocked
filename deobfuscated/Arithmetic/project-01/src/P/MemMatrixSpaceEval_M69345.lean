import P.ComplexStructureFactorIdentities_M98114

set_option autoImplicit false
noncomputable section
namespace MatrixSubmoduleGeometry
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem trace_transpose_mul_pos_1 {Q P x : Matrix ι ι ℝ} (hQ : Q.PosDef) (hP : P.PosDef) (hx : x ≠ 0) : 0 < (xᵀ * Q * x * P).trace := by
  have := (hP.transpose.kronecker hQ).dotProduct_mulVec_pos (x := x.vec) (by rwa [Ne, vec_eq_zero_iff])
  rwa [kronecker_mulVec_vec, star_trivial, vec_dotProduct_vec, transpose_transpose, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc] at this

omit [DecidableEq ι] in
theorem map_mul_lift_both_sides (f : ℝ →ₗ[ℚ] ℚ) (Y : Matrix ι ι ℝ) (x : Matrix ι ι ℚ) :
    (Y * exists_positive_trace_ratio x).map f = Y.map f * x ∧ (exists_positive_trace_ratio x * Y).map f = x * Y.map f := by
  have : ∀ (q : ℚ) r, f (q * r) = q * f r := fun q r => by rw [← Rat.smul_def, map_smul, smul_eq_mul]
  constructor <;> ext i j <;> simp only [mul_apply, map_apply, exists_positive_trace_ratio, map_sum, mul_comm (Y _ _), this, mul_comm (f _)]

theorem mem_residue_pow_iff (U : Submodule ℚ (Matrix ι ι ℚ)) (Y : Matrix ι ι ℝ) :
    Y ∈ residue_pow (U : Set (Matrix ι ι ℚ)) ↔ ∀ f : ℝ →ₗ[ℚ] ℚ, Y.map f ∈ U := by
  have e : ∀ (f : ℝ →ₗ[ℚ] ℚ) B, f (exists_positive_trace_ratio B * Y).trace = (B * Y.map f).trace := fun f B => by
    rw [← (map_mul_lift_both_sides f Y B).2]
    simp [Matrix.trace]
  rw [mem_real_span_of_rational_projections]
  exact ⟨fun h f => (double_annihilator U).le fun B hB => by rw [trace_mul_comm, ← e, h B hB, map_zero],
    fun h B hB => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun f => (e f B).trans (hB _ (h f))⟩

omit [Fintype ι] [DecidableEq ι] in
theorem ext_map_witt_lift {Y Z : Matrix ι ι ℝ} (h : ∀ f : ℝ →ₗ[ℚ] ℚ, Y.map f = Z.map f) : Y = Z :=
  Matrix.ext fun i j => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun f =>
    (map_sub f _ _).trans (sub_eq_zero.2 (congrFun (congrFun (h f) i) j)))

theorem residue_pow_mul_mem (C : Subalgebra ℚ (Matrix ι ι ℚ)) {Y Z : Matrix ι ι ℝ} (hY : Y ∈ residue_pow (C : Set (Matrix ι ι ℚ)))
    (int_109 : Z ∈ residue_pow (C : Set (Matrix ι ι ℚ))) : Y * Z ∈ residue_pow (C : Set (Matrix ι ι ℚ)) := by
  have := Submodule.mul_mem_mul hY int_109
  rw [residue_pow, Submodule.span_mul_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
  exact ⟨a * b, C.mul_mem ha hb, matrix_transform_mul_1 a b⟩

theorem GeneratedDegreeBound.gram_form_eq_quadratic_of_sum {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} (h : GeneratedDegreeBound E J) :
    Jᵀ * exists_positive_trace_ratio (pairing_condition_of_abs_det_le E) = -(exists_positive_trace_ratio (pairing_condition_of_abs_det_le E) * J) ∧ (Jᵀ * exists_positive_trace_ratio (pairing_condition_of_abs_det_le E)).PosDef := by
  have e : ∀ x y, exists_integral_adjoint_separator E (J *ᵥ x) y = x ⬝ᵥ (Jᵀ * exists_positive_trace_ratio (pairing_condition_of_abs_det_le E)) *ᵥ y := fun x y => by
    rw [← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose, exists_integral_adjoint_separator]
    congr 2
  have s : (Jᵀ * exists_positive_trace_ratio (pairing_condition_of_abs_det_le E))ᵀ = Jᵀ * exists_positive_trace_ratio (pairing_condition_of_abs_det_le E) := by
    ext i j
    have := h.sym (Pi.single j 1) (Pi.single i 1)
    rw [e, e] at this
    simp only [mulVec_single_one, single_dotProduct, one_mul] at this
    exact this
  refine ⟨?_, .of_dotProduct_mulVec_pos s fun x hx => (h.pos x hx).trans_eq (e x x)⟩
  rw [← s, transpose_mul, transpose_transpose, show (exists_positive_trace_ratio (pairing_condition_of_abs_det_le E))ᵀ = exists_positive_trace_ratio (pairing_condition_of_abs_det_le Eᵀ) from rfl, h.ad_kernel_stable, matrix_bound_neg,
    show exists_positive_trace_ratio (-pairing_condition_of_abs_det_le E) = -exists_positive_trace_ratio (pairing_condition_of_abs_det_le E) from map_neg rational_matrix_to_real_1 (pairing_condition_of_abs_det_le E), neg_mul]

abbrev ev (J : Matrix ι ι ℝ) : Subalgebra ℚ (Matrix ι ι ℚ) :=
  Algebra.adjoin ℚ (Set.range fun f : ℝ →ₗ[ℚ] ℚ => J.map f)

theorem mem_matrix_space_eval (J : Matrix ι ι ℝ) : J ∈ residue_pow (ev J : Set (Matrix ι ι ℚ)) :=
  (mem_residue_pow_iff (Subalgebra.toSubmodule (ev J)) J).2 fun f => Algebra.subset_adjoin ⟨f, rfl⟩

omit [Fintype ι] [DecidableEq ι] in
theorem real_matrix_mem_base_change {U : Set (Matrix ι ι ℚ)} {x} (h : x ∈ U) : exists_positive_trace_ratio x ∈ residue_pow U := Submodule.subset_span ⟨x, h, rfl⟩

theorem period_endomorphism_algebra_eq (J : Matrix ι ι ℝ) : period_endomorphism_algebra J = transcendental_div_of_algebraic_independent (ev J) {0} := by
  refine Set.ext fun x => ⟨fun h y hy => sub_eq_zero.2 (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hy ?_),
    fun h => ext_map_witt_lift fun f => ?_⟩
  · rintro _ ⟨f, rfl⟩
    exact (map_mul_lift_both_sides f J x).2.symm.trans ((congrArg (Matrix.map · f) h).symm.trans (map_mul_lift_both_sides f J x).1)
  · rw [(map_mul_lift_both_sides f J x).1, (map_mul_lift_both_sides f J x).2]
    exact (sub_eq_zero.1 (h _ (Algebra.subset_adjoin ⟨f, rfl⟩))).symm

theorem matrix_condition_of_degree_bound {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} (cont_diff_and_polynomial_of_linear_generators : GeneratedDegreeBound E J) : rational_matrix_set_condition (ev J : Set (Matrix ι ι ℚ)) := by
  intro x hx h
  obtain ⟨p1, p2⟩ := cont_diff_and_polynomial_of_linear_generators.gram_form_eq_quadratic_of_sum
  obtain ⟨y, hy, e⟩ : ∃ y ∈ ev J, xᵀ * pairing_condition_of_abs_det_le E = pairing_condition_of_abs_det_le E * y := by
    clear h
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      refine ⟨_, neg_mem (Algebra.subset_adjoin hx), ?_⟩
      obtain ⟨f, rfl⟩ := hx
      have := congrArg (Matrix.map · f) p1
      beta_reduce at this ⊢
      rw [(map_mul_lift_both_sides f _ _).1, Matrix.map_neg _ (map_neg f), (map_mul_lift_both_sides f _ _).2] at this
      exact this.trans (mul_neg _ _).symm
    | algebraMap r => exact ⟨_, algebraMap_mem _ r, by simp [Algebra.algebraMap_eq_smul_one]⟩
    | add a b _ _ p q =>
      obtain ⟨c, hc, p⟩ := p
      obtain ⟨d, hd, q⟩ := q
      exact ⟨_, add_mem hc hd, by rw [transpose_add, add_mul, mul_add, p, q]⟩
    | mul a b _ _ p q =>
      obtain ⟨c, hc, p⟩ := p
      obtain ⟨d, hd, q⟩ := q
      exact ⟨_, mul_mem hd hc, by rw [transpose_mul, mul_assoc, p, ← mul_assoc, q, mul_assoc]⟩
  have t := (mem_real_span_of_rational_projections (Subalgebra.toSubmodule (ev J)) _).1 (residue_pow_mul_mem _ (mem_matrix_space_eval J) (residue_pow_mul_mem _ (real_matrix_mem_base_change hy) (mem_matrix_space_eval J))) x h
  have e' : (exists_positive_trace_ratio x)ᵀ * exists_positive_trace_ratio (pairing_condition_of_abs_det_le E) = exists_positive_trace_ratio (pairing_condition_of_abs_det_le E) * exists_positive_trace_ratio y := (matrix_transform_mul_1 _ _).symm.trans ((congrArg exists_positive_trace_ratio e).trans (matrix_transform_mul_1 _ _))
  have e2 : (exists_positive_trace_ratio x)ᵀ * (Jᵀ * exists_positive_trace_ratio (pairing_condition_of_abs_det_le E)) = -(Jᵀ * exists_positive_trace_ratio (pairing_condition_of_abs_det_le E) * (J * (exists_positive_trace_ratio y * J))) := by
    rw [p1, mul_neg, ← mul_assoc, e', neg_mul, mul_assoc _ J, ← mul_assoc J, cont_diff_and_polynomial_of_linear_generators.sq, neg_one_mul, mul_neg,
      neg_neg, mul_assoc]
  by_contra x0
  have := trace_transpose_mul_pos_1 p2 p2.inv fun h : exists_positive_trace_ratio x = 0 => x0 (mul_add_eq_iff_of_lt (h.trans rational_matrix_to_real_1.map_zero.symm))
  rw [e2, trace_mul_comm, neg_mul, mul_neg, mul_assoc _ _ (exists_positive_trace_ratio x), nonsing_inv_mul_cancel_left _ _
    ((isUnit_iff_isUnit_det _).1 p2.isUnit), trace_neg, trace_mul_comm, t, neg_zero] at this
  exact this.false

def matrix_entries_linear : Matrix ι ι ℝ →ₗ[ℝ] ι × ι → ℝ := ⟨⟨valuation_nat_eq_one_of_comap_eq, fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem matrix_entries_mem_fiber (J : Matrix ι ι ℝ) : (residue_pow (ev J : Set (Matrix ι ι ℚ))).map matrix_entries_linear ∈
    FiberDegreeCompatibility (norm_sq_mul_pow_le_sum_of_squares J) (mixed_monomial_coordinate (valuation_nat_eq_one_of_comap_eq (2 • (1 : Matrix ι ι ℤ)))) := by
  refine ⟨Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_), ?_, _, real_matrix_mem_base_change ?_, (mixed_monomial_matrix_identity _).symm⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨e, z, e0, hz⟩ := exists_common_denominator_of_transcendental y
    refine (Submodule.smul_mem_iff _ (show (e : ℝ) ≠ 0 by positivity)).1 (Submodule.subset_span
      ⟨Submodule.mem_map_of_mem (Submodule.smul_mem _ _ (real_matrix_mem_base_change hy)), valuation_nat_eq_one_of_comap_eq z, ?_⟩)
    rw [mixed_monomial_matrix_identity, ← hz]
    ext p
    change (e : ℝ) * (y p.1 p.2 : ℝ) = ((e * y p.1 p.2 : ℚ) : ℝ)
    simp
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, residue_pow_mul_mem _ (mem_matrix_space_eval J) hx, (mul_vec_flatten J x).symm⟩
  · rw [two_smul, determinant_bound_add, det_bound_one]
    exact add_mem (one_mem _) (one_mem _)

theorem matrix_entries_le (J : Matrix ι ι ℝ) {W} (h : W ∈ FiberDegreeCompatibility (norm_sq_mul_pow_le_sum_of_squares J) (mixed_monomial_coordinate (valuation_nat_eq_one_of_comap_eq (2 • (1 : Matrix ι ι ℤ))))) :
    (residue_pow (ev J : Set (Matrix ι ι ℚ))).map matrix_entries_linear ≤ W := by
  obtain ⟨tez_100, twm_100, analytic_tensor_entry⟩ := h
  obtain ⟨U, hU⟩ : ∃ U : Submodule ℚ (Matrix ι ι ℚ), ∀ y, y ∈ U ↔ valuation_nat_eq_one_of_comap_eq (exists_positive_trace_ratio y) ∈ W :=
    ⟨((W.comap matrix_entries_linear).restrictScalars ℚ).comap (Algebra.linearMap ℚ ℝ).mapMatrix, fun _ => Iff.rfl⟩
  have r : W ≤ (residue_pow (U : Set (Matrix ι ι ℚ))).map matrix_entries_linear := tez_100.trans (Submodule.span_le.2 (by
    rintro _ ⟨h, a, rfl⟩
    have e : mixed_monomial_coordinate a = _ := mixed_monomial_matrix_identity (of fun i j => a (i, j))
    exact ⟨_, real_matrix_mem_base_change ((hU _).2 (e ▸ h)), e.symm⟩))
  have k : ∀ c ∈ ev J, ∀ y ∈ U, c * y ∈ U := by
    intro c hc
    induction hc using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨f, rfl⟩ := hx
      intro y hy
      obtain ⟨Y, h1, h2⟩ := r (twm_100 _ ((hU y).1 hy))
      rw [mul_vec_flatten] at h2
      obtain rfl : Y = J * exists_positive_trace_ratio y := Matrix.ext fun i j => congrFun h2 (i, j)
      exact (map_mul_lift_both_sides f J y).1 ▸ (mem_residue_pow_iff U _).1 h1 f
    | algebraMap r => exact fun y hy => Algebra.smul_def r y ▸ U.smul_mem r hy
    | add a b _ _ p q => exact fun y hy => add_mul a b y ▸ add_mem (p y hy) (q y hy)
    | mul a b _ _ p q => exact fun y hy => mul_assoc a b y ▸ p _ (q y hy)
  refine Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_)
  rintro _ ⟨y, hy, rfl⟩
  rw [mixed_monomial_matrix_identity] at analytic_tensor_entry
  have := k y hy _ ((hU _).2 analytic_tensor_entry)
  rw [two_smul, determinant_bound_add, det_bound_one, ← two_smul ℚ, Matrix.mul_smul, mul_one] at this
  exact (hU y).1 ((U.smul_mem_iff two_ne_zero).1 this)

theorem e2 : double_block_equiv := fun _ _ _ _ J cont_diff_and_polynomial_of_linear_generators => ⟨ev J, fun _ hx => hx (lieSubalgebraOfSubalgebra ℚ _ (ev J)) (mem_matrix_space_eval J), period_endomorphism_algebra_eq J,
  matrix_condition_of_degree_bound cont_diff_and_polynomial_of_linear_generators, _, ⟨matrix_entries_mem_fiber J, fun _ => matrix_entries_le J⟩, fun x => ⟨fun ⟨y, h, e⟩ =>
    (Matrix.ext fun i j => congrFun e (i, j) : y = x) ▸ h, fun h => ⟨x, h, rfl⟩⟩⟩

end MatrixSubmoduleGeometry
