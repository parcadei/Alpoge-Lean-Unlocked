import P.RationalBoxApproximation_M68904

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition.BoundedArithmeticTheta
open Matrix Finset valuative_approximation RootCorootAxioms
open L (ad_mul_vec_eq_neg_swap ad_mul_vec_eq_commutator ad_smul_of_comm_ring ad_zero_2 matrix_to_derivation_polynomial)
variable {n : ℕ} {L : IntegralLieBracket n} {K : Type} [Field K] {T : Submodule K (complex_coordinate_condition n K)} (R : EquivariantProjection L T) {e : transform_compatible n K} {s y : complex_coordinate_condition n K} {i : ℤ}
  {k β : Fin R.m}

theorem eval_complexity_bound (a b c : complex_coordinate_condition n K) : ad L K a *ᵥ ad L K b *ᵥ c = ad L K (ad L K a *ᵥ b) *ᵥ c + ad L K b *ᵥ ad L K a *ᵥ c := by
  rw [ad_mul_vec_eq_commutator, sub_mulVec, mulVec_mulVec, mulVec_mulVec, sub_add_cancel]
include R in
theorem wei_121 (t : s ∈ T) (m : y ∈ T) : y ∈ wt L s 0 := fixed_or_fixed_iff_ad_eigenvalue.2 (by rw [(R.isolate_weight_component s t).1 y m, Int.cast_zero, zero_smul])
theorem siegel_geometry_of_local_estimates (t : s ∈ T) (h : R.α k s = i) : R.z k ∈ wt L s i := fixed_or_fixed_iff_ad_eigenvalue.2 (h ▸ ((R.isolate_weight_component s t).2 k).1)
theorem conjugate_matrix_action_bound (t : s ∈ T) {c : ℕ} : IntegralMatrixRealization L c s ↔ ∀ k, ∃ i : ℤ, |i| ≤ c ∧ R.α k s = i :=
  ⟨fun z k => by
    by_contra! o
    exact (R.proj_comp_smul_add k).1 ((R.proj_comp_smul_add k).2.1.symm.trans (Adj_101.integral_realization_induction z (R.π k *ᵥ · = 0) (mulVec_zero _)
      (fun x y a b => by rw [mulVec_add, a, b, add_zero]) (fun j m y b => projection_vanishes_on_other_weight R k t b (o j (abs_le.2 m))) _)),
  fun h => top_unique fun y _ => pow_mul_mem_of_span_mul_le R _ (le_biSup (wt L s) (i := 0) (by simp) (wei_121 R t (R.dec y).1)) fun k _ =>
    let ⟨_, a, b⟩ := h k; le_biSup (wt L s) (abs_le.1 a) (siegel_geometry_of_local_estimates R t b)⟩
theorem exists_maximal_ideal_of_valuation (h : WeightedIrreducibilityBounds L e) (w : e *ᵥ y = y) (z : ad L K y * e = 0) : y = 0 := by
  obtain v | v := h.2.2.2.2 (_ ⊓ LinearMap.ker (LinearMap.mulRight K e ∘ₗ matrix_to_derivation_polynomial L K)) inf_le_left fun b y m => by
    rw [ad_mul_vec_eq_neg_swap, mulVec_mulVec, show ad L K y * e = 0 from m.2, zero_mulVec, neg_zero]; exact zero_mem _
  · exact v.le ⟨⟨y, w⟩, z⟩
  · obtain ⟨b, o⟩ := h.2.2.2.1
    exact (o (v.ge ⟨b, rfl⟩).2).elim
theorem exists_integral_commutator_expansion (h : WeightedIrreducibilityBounds L e) (w : e *ᵥ s = s) (w' : e *ᵥ y = y) : e *ᵥ ad L K s *ᵥ y = ad L K s *ᵥ y := by
  rw [mulVec_mulVec, ← h.2.2.1 s w, ← mulVec_mulVec, w']
theorem eq_zero_of_forall_lie_eq_zero (k : Fin R.m) : R.c k ∈ T := (R.co k).1
theorem isa_101 (k j : Fin R.m) : R.α j (R.c k) = R.A k j := ((R.co k).2.2 j).1
structure IrreducibleChartCriterion (e : transform_compatible n K) : Prop where
  cont_diff_at_smul_fderiv_apply : WeightedIrreducibilityBounds L e
  sl : R.EvenHeightInequalities e
  specialize_integer_variables : BoundedThetaHom R e
  polynomial_family_relation_of_det_bound : ∀ k, e *ᵥ R.z k = R.z k → e *ᵥ R.z (R.polynomial_family_relation_of_det_bound k) = R.z (R.polynomial_family_relation_of_det_bound k) ∧ IntegralMatrixRealization L 2 (R.c k) ∧ ∀ j, j ≠ k → j ≠ R.polynomial_family_relation_of_det_bound k → |R.A k j| ≤ 1
open Classical in
def H (e : transform_compatible n K) : Finset (Fin R.m) := univ.filter fun k => e *ᵥ R.z k = R.z k
def M (e : transform_compatible n K) (β : Fin R.m) : ℕ := ∑ j ∈ H R e, (R.A β j).natAbs ^ 2
variable {R}
theorem mem_iff_mul_vec_eq : k ∈ H R e ↔ e *ᵥ R.z k = R.z k := by simp [H]
theorem fiber_card_le : (H R e).card ≤ n := (card_le_univ _).trans ((Fintype.card_fin _).trans_le (RootCorootAxioms.card R))
theorem positive_and_le_of_fixed_vector (w : e *ᵥ R.z β = R.z β) : 0 < M R e β ∧ M R e β ≤ n * n ^ 2 :=
  ⟨sum_pos' (fun _ _ => zero_le) ⟨β, mem_iff_mul_vec_eq.2 w, by rw [(R.co β).2.1]; norm_num⟩, (sum_le_card_nsmul _ _ (n ^ 2) fun j _ =>
    Nat.pow_le_pow_left (by have := abs_le.1 ((R.co β).2.2 j).2; omega) 2).trans (Nat.mul_le_mul_right _ fiber_card_le)⟩
variable [CharZero K] (h : IrreducibleChartCriterion R e)
theorem analytic_on_complex_ball (k j : Fin R.m) : R.A (R.polynomial_family_relation_of_det_bound k) j = -R.A k j ∧ R.A j (R.polynomial_family_relation_of_det_bound k) = -R.A j k :=
  ⟨Int.cast_injective (α := K) (by rw [Int.cast_neg, ← isa_101, ← isa_101, EquivariantProjection.c, derivation_transform_involutive, ad_mul_vec_eq_neg_swap, map_neg, EquivariantProjection.c]),
    Int.cast_injective (α := K) (by rw [Int.cast_neg, ← isa_101, ← isa_101, ((R.isolate_weight_component _ (eq_zero_of_forall_lie_eq_zero R j)).2 k).2])⟩
include h
theorem IrreducibleChartCriterion.definable_coordinate_bounds (w : e *ᵥ y = y) (o : R.π k *ᵥ y ≠ 0) : e *ᵥ R.z k = R.z k := (h.specialize_integer_variables.2 k).resolve_right fun z => o (by
  obtain ⟨c, q⟩ := exists_smul_eq_projection R k y
  rw [← w, mulVec_mulVec, map_coefficients_of_algebra_compatibility R k (A := R.π k * e) fun a m => by
    rw [mul_assoc, ← h.sl.1 a m, ← mul_assoc, root_projection_commutator R k m, smul_mul_assoc], ← mulVec_mulVec, ← q, mulVec_smul, ← mulVec_mulVec, z,
    mulVec_zero, smul_zero])
theorem IrreducibleChartCriterion.ex (t : s ∈ T) (w : e *ᵥ y = y) (m : y ∈ wt L s i) (frame_residual : y ≠ 0) (i0 : i ≠ 0) : ∃ k, e *ᵥ R.z k = R.z k ∧
    ∀ s ∈ T, ∀ i j : ℤ, y ∈ wt L s i → R.α k s = j → i = j := by
  obtain ⟨k, o⟩ : ∃ k, R.π k *ᵥ y ≠ 0 := by
    by_contra! o
    exact smul_ne_zero (Int.cast_ne_zero.2 i0) frame_residual ((fixed_or_fixed_iff_ad_eigenvalue.1 m).symm.trans
      ((R.isolate_weight_component s t).1 y (pow_mul_mem_of_span_mul_le R T (R.dec y).1 fun k z => (z (o k)).elim)))
  exact ⟨k, h.definable_coordinate_bounds w o, fun s t i j m q => by_contra fun z => o (projection_vanishes_on_other_weight R k t m fun p => z (Int.cast_injective (p.symm.trans q)))⟩
omit [CharZero K] in
theorem IrreducibleChartCriterion.aeval_option_map_of_fixed (w : e *ᵥ R.z k = R.z k) (t : s ∈ T) : R.α k (e *ᵥ s) = R.α k s := by
  have := congrArg (· *ᵥ s) (h.cont_diff_at_smul_fderiv_apply.2.2.1 _ w)
  simp only [← mulVec_mulVec] at this
  rw [ad_mul_vec_eq_neg_swap, ((R.isolate_weight_component _ (h.specialize_integer_variables.1 s t)).2 k).1, ad_mul_vec_eq_neg_swap (R.z k), ((R.isolate_weight_component s t).2 k).1, mulVec_neg, mulVec_smul, w, neg_inj] at this
  exact smul_left_injective K (R.proj_comp_smul_add k).1 this
omit [CharZero K] in
theorem IrreducibleChartCriterion.annihilate_creation_prod_of_vanish (t : s ∈ T) (q : ∀ k, e *ᵥ R.z k = R.z k → R.α k s = 0) : ad L K s * e = 0 := matrix_ext_of_eval_eq fun y => by
  rw [← mulVec_mulVec, zero_mulVec]
  exact rational_matrix_bound_base R h.specialize_integer_variables (LinearMap.ker (ad L K s).mulVecLin) (R.isolate_weight_component s t).1
    (fun k w => ((R.isolate_weight_component s t).2 k).1.trans (by rw [q k w, zero_smul])) y
theorem IrreducibleChartCriterion.up (w : e *ᵥ R.z β = R.z β) (o : ad L K (R.z β) *ᵥ R.z k ≠ 0) (d : k ≠ R.polynomial_family_relation_of_det_bound β) : ∃ δ,
    (∀ s ∈ T, R.α δ s = R.α k s + R.α β s) ∧ (e *ᵥ R.z k = R.z k → e *ᵥ R.z δ = R.z δ) := by
  have a : ∀ s ∈ T, ad L K s *ᵥ ad L K (R.z β) *ᵥ R.z k = (R.α k s + R.α β s) • ad L K (R.z β) *ᵥ R.z k := fun s t => by
    rw [eval_complexity_bound, ((R.isolate_weight_component s t).2 k).1, ((R.isolate_weight_component s t).2 β).1, ad_smul_of_comm_ring, smul_mulVec, mulVec_smul, add_smul, add_comm]
  obtain ⟨δ, z⟩ : ∃ δ, R.π δ *ᵥ ad L K (R.z β) *ᵥ R.z k ≠ 0 := by
    by_contra! z
    exact d (R.inj _ _ fun s t => (eq_neg_of_add_eq_zero_left ((smul_eq_zero.1 ((a s t).symm.trans ((R.isolate_weight_component s t).1 _
      (pow_mul_mem_of_span_mul_le R T (R.dec _).1 fun k w => (w (z k)).elim)))).resolve_right o)).trans ((R.isolate_weight_component s t).2 β).2.symm)
  exact ⟨δ, fun s t => smul_left_injective K z ((theta_polynomial_criterion R t δ _).symm.trans (by rw [a s t, mulVec_smul])),
    fun w' => h.definable_coordinate_bounds (exists_integral_commutator_expansion h.cont_diff_at_smul_fderiv_apply w w') z⟩
theorem IrreducibleChartCriterion.up' (w : e *ᵥ R.z β = R.z β) (a : R.A β k = -1) : ∃ δ,
    (∀ s ∈ T, R.α δ s = R.α k s + R.α β s) ∧ (e *ᵥ R.z k = R.z k → e *ᵥ R.z δ = R.z δ) := by
  have d : k ≠ R.polynomial_family_relation_of_det_bound β := fun q => by rw [q, (analytic_on_complex_ball β β).2, (R.co β).2.1] at a; omega
  refine h.up w (fun o => (R.proj_comp_smul_add k).1 ?_) d
  have c : ad L K (R.c β) *ᵥ R.z k = -R.z k := by rw [((R.isolate_weight_component _ (eq_zero_of_forall_lie_eq_zero R β)).2 k).1, isa_101, a]; simp
  have b : ad L K (R.z β) *ᵥ ad L K (R.z (R.polynomial_family_relation_of_det_bound β)) *ᵥ R.z k = -R.z k := by rw [eval_complexity_bound, o, mulVec_zero, add_zero, ← c, EquivariantProjection.c]
  have := congrArg (ad L K (R.z β) *ᵥ ·) (h.sl.2.1 _ k (h.polynomial_family_relation_of_det_bound β w).1 d fun q => by rw [q, derivation_transform_involutive, (R.co β).2.1] at a; omega)
  rw [eval_complexity_bound, b, ← EquivariantProjection.c, eval_complexity_bound, c, ((R.isolate_weight_component _ (eq_zero_of_forall_lie_eq_zero R β)).2 _).1, ((R.isolate_weight_component _ (eq_zero_of_forall_lie_eq_zero R β)).2 _).2, exists_rescaled_parameter_bounds, ad_smul_of_comm_ring, smul_mulVec, mulVec_neg,
    mulVec_zero] at this
  have : (4 : K) • ad L K (R.z (R.polynomial_family_relation_of_det_bound β)) *ᵥ R.z k = 0 := by linear_combination (norm := module) -this
  rwa [(smul_eq_zero.1 this).resolve_left (by norm_num), mulVec_zero, zero_eq_neg] at b
theorem IrreducibleChartCriterion.cusp_norm_bounds (w : e *ᵥ R.z β = R.z β) (k : Fin R.m) : ∃ δ, (∀ s ∈ T, R.α δ s = R.α k s - R.A β k * R.α β s) ∧
    (e *ᵥ R.z k = R.z k → e *ᵥ R.z δ = R.z δ) := by
  obtain rfl | d := eq_or_ne k β
  · exact ⟨R.polynomial_family_relation_of_det_bound k, fun s t => by rw [((R.isolate_weight_component s t).2 k).2, (R.co k).2.1]; push_cast; ring, fun _ => (h.polynomial_family_relation_of_det_bound k w).1⟩
  obtain rfl | d' := eq_or_ne k (R.polynomial_family_relation_of_det_bound β)
  · exact ⟨β, fun s t => by rw [((R.isolate_weight_component s t).2 β).2, (analytic_on_complex_ball β β).2, (R.co β).2.1]; push_cast; ring, fun _ => w⟩
  obtain a | a | a : R.A β k = -1 ∨ R.A β k = 0 ∨ R.A β k = 1 := by have := abs_le.1 ((h.polynomial_family_relation_of_det_bound β w).2.2 k d d'); omega
  · exact (h.up' w a).imp fun δ q => ⟨fun s t => by rw [q.1 s t, a]; push_cast; ring, q.2⟩
  · exact ⟨k, fun s t => by rw [a]; simp, id⟩
  · exact (h.up' (h.polynomial_family_relation_of_det_bound β w).1 (by rw [(analytic_on_complex_ball β k).1, a])).imp fun δ q =>
      ⟨fun s t => by rw [q.1 s t, a, ((R.isolate_weight_component s t).2 β).2]; push_cast; ring, q.2⟩
theorem IrreducibleChartCriterion.addition_formula_derivatives (w : e *ᵥ R.z β = R.z β) (t : s ∈ T) {v : Fin R.m → ℤ} (q : ∀ k, R.α k s = v k) :
    2 * ∑ j ∈ H R e, R.A β j * v j = v β * M R e β := by
  choose σ a b using h.cusp_norm_bounds w
  have c : ∀ j, R.A β (σ j) = -R.A β j := fun j => Int.cast_injective (α := K) (by
    rw [← isa_101, a j _ (eq_zero_of_forall_lie_eq_zero R β), isa_101, exists_rescaled_parameter_bounds]; push_cast; ring)
  have d : ∀ j, v (σ j) = v j - R.A β j * v β := fun j => Int.cast_injective (α := K) (by rw [← q, a j s t, q, q]; push_cast; rfl)
  have := sum_involution (s := H R e) (f := fun j => R.A β j * (2 * v j - R.A β j * v β)) (fun j _ => σ j)
    (fun j _ => by simp only [c, d]; ring) (fun j _ o z => o (by
      have := c j; rw [z] at this; simp only [show R.A β j = 0 by omega, zero_mul])) (fun j m => mem_iff_mul_vec_eq.2 (b j (mem_iff_mul_vec_eq.1 m)))
    fun j _ => R.inj _ _ fun s t => by rw [a _ s t, a j s t, c]; push_cast; ring
  rw [← sub_eq_zero, ← this, M, Nat.cast_sum, mul_sum, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by rw [Nat.cast_pow, Int.natAbs_sq]; ring
theorem IrreducibleChartCriterion.continuous_symplectic_family_aux (P : Fin R.m → Prop) (w : e *ᵥ R.z k = R.z k) (p : P k) (q : ∀ β γ, e *ᵥ R.z β = R.z β → e *ᵥ R.z γ = R.z γ →
    ¬ P β → P γ → ad L K (R.z β) *ᵥ R.z γ = 0) (w' : e *ᵥ R.z β = R.z β) : P β := by_contra fun o => by
  have m : ∀ y, y ∈ ⨅ β, ⨅ _ : e *ᵥ R.z β = R.z β ∧ ¬ P β, LinearMap.ker (ad L K (R.z β)).mulVecLin ↔
      ∀ β, e *ᵥ R.z β = R.z β ∧ ¬ P β → ad L K y *ᵥ R.z β = 0 := fun y => by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply, ad_mul_vec_eq_neg_swap y, neg_eq_zero]
  obtain v | v := h.cont_diff_at_smul_fderiv_apply.2.2.2.2 (_ ⊓ _) inf_le_left fun b y ⟨⟨x, u⟩, z⟩ => ⟨⟨_, exists_integral_commutator_expansion h.cont_diff_at_smul_fderiv_apply (by rw [mulVec_mulVec, h.cont_diff_at_smul_fderiv_apply.1])
      (by rw [← u, mulVecLin_apply, mulVec_mulVec, h.cont_diff_at_smul_fderiv_apply.1])⟩, (m _).2 fun β p => by
    replace z := (m y).1 z
    have : ∀ x, (ad L K (R.z β) * ad L K y).mulVecLin x = ad L K y *ᵥ ad L K (R.z β) *ᵥ x := fun x => by
      rw [eval_complexity_bound, z β p, ad_zero_2, zero_mulVec, zero_add, mulVec_mulVec, mulVecLin_apply]
    rw [ad_mul_vec_eq_neg_swap, ad_mul_vec_eq_neg_swap _ y, mulVec_neg, neg_neg, mulVec_mulVec]
    refine rational_matrix_bound_base R h.specialize_integer_variables (LinearMap.ker (mulVecLin _)) (fun s t => (this s).trans ?_) (fun γ w => ?_) b
    · rw [ad_mul_vec_eq_neg_swap _ s, ((R.isolate_weight_component s t).2 β).1, mulVec_neg, mulVec_smul, z β p, smul_zero, neg_zero]
    · by_cases c : P γ
      · exact (this _).trans (by rw [q β γ p.1 w p.2 c, mulVec_zero])
      · rw [LinearMap.mem_ker, mulVecLin_apply, ← mulVec_mulVec, z γ ⟨w, c⟩, mulVec_zero]⟩
  · exact (R.proj_comp_smul_add k).1 (v.le ⟨⟨_, w⟩, (m _).2 fun β c => by rw [ad_mul_vec_eq_neg_swap, q β k c.1 w c.2 p, neg_zero]⟩)
  · have := (m _).1 (v.ge ⟨_, exists_integral_commutator_expansion h.cont_diff_at_smul_fderiv_apply w' (h.polynomial_family_relation_of_det_bound β w').1⟩).2 β ⟨w', o⟩
    rw [((R.isolate_weight_component _ (R.co β).1).2 β).1, smul_eq_zero] at this
    exact this.elim (fun z => two_ne_zero ((exists_rescaled_parameter_bounds R β).symm.trans z)) (R.proj_comp_smul_add β).1
theorem IrreducibleChartCriterion.projective_line_zero_count (w : e *ᵥ R.z k = R.z k) (t : s ∈ T) {u : Fin R.m → ℤ} (q : ∀ k, |u k| ≤ 1 ∧ R.α k s = u k) :
    ∃ β, e *ᵥ R.z β = R.z β ∧ u β = 0 := by
  by_contra! o
  have a := fun β => h.continuous_symplectic_family_aux (β := β) (fun j => j = k ∨ j = R.polynomial_family_relation_of_det_bound k) w (.inl rfl) fun β γ b c p p' => by_contra fun z => by
    obtain ⟨δ, d, d'⟩ := h.up b z fun r => p (by
      rw [← derivation_transform_involutive R β, ← r]; exact p'.elim (fun x => .inr (by rw [x])) fun x => .inl (by rw [x, derivation_transform_involutive]))
    have : u δ = u γ + u β := Int.cast_injective (α := K) (by rw [Int.cast_add, ← (q δ).2, d s t, (q γ).2, (q β).2])
    have := abs_le.1 (q δ).1; have := abs_le.1 (q γ).1; have := abs_le.1 (q β).1
    have := o δ (d' c); have := o γ c; have := o β b
    omega
  have := LinearMap.finrank_le_finrank_of_injective (f := R.α k ∘ₗ (LinearMap.range e.mulVecLin ⊓ T).subtype)
    ((injective_iff_map_eq_zero _).2 fun ⟨x, ⟨b, m⟩, t⟩ z => Subtype.ext (exists_maximal_ideal_of_valuation h.cont_diff_at_smul_fderiv_apply
      (show e *ᵥ x = x by rw [← m, mulVecLin_apply, mulVec_mulVec, h.cont_diff_at_smul_fderiv_apply.1]) (h.annihilate_creation_prod_of_vanish t fun j w => (a j w).elim (· ▸ z) fun r => by
        rw [r, ((R.isolate_weight_component x t).2 k).2, neg_eq_zero]; exact z)))
  have := h.sl.2.2.trans this
  simp at this
theorem IrreducibleChartCriterion.top {μ a : complex_coordinate_condition n K} (t : μ ∈ T) (z : IntegralMatrixRealization L 1 μ) (o : e *ᵥ μ ≠ 0) (ta : a ∈ T) {v : Fin R.m → ℤ} (q : ∀ k, R.α k a = v k) :
    ∃ x ∈ T, ∃ u : Fin R.m → ℤ, x - e *ᵥ x = μ - e *ᵥ μ ∧ (∀ k, |u k| ≤ 1 ∧ R.α k x = u k) ∧
      (∃ k, e *ᵥ R.z k = R.z k ∧ u k ≠ 0) ∧ ∀ k, e *ᵥ R.z k = R.z k → 0 ≤ v k * u k := by
  obtain ⟨u, ⟨x, t, a1, a2, a3⟩, m⟩ := Set.exists_max_image {u : Fin R.m → ℤ | ∃ x ∈ T, x - e *ᵥ x = μ - e *ᵥ μ ∧
      (∀ k, |u k| ≤ 1 ∧ R.α k x = u k) ∧ ∃ k, e *ᵥ R.z k = R.z k ∧ u k ≠ 0} (fun u => ∑ j ∈ H R e, u j * v j)
    ((Set.finite_Icc (fun _ => -1) fun _ => 1).subset fun u ⟨_, _, _, a, _⟩ =>
      ⟨fun k => (abs_le.1 (a k).1).1, fun k => (abs_le.1 (a k).1).2⟩) (by
      choose u a using (conjugate_matrix_action_bound R t).1 z
      refine ⟨u, μ, t, rfl, a, ?_⟩
      by_contra! w
      exact o (exists_maximal_ideal_of_valuation h.cont_diff_at_smul_fderiv_apply (by rw [mulVec_mulVec, h.cont_diff_at_smul_fderiv_apply.1]) (h.annihilate_creation_prod_of_vanish (h.specialize_integer_variables.1 μ t) fun k p => by
        rw [h.aeval_option_map_of_fixed p t, (a k).2, w k p, Int.cast_zero])))
  refine ⟨x, t, u, a1, a2, a3, fun β w => by_contra fun l => ?_⟩
  have := m (fun j => u j - R.A β j * u β) ⟨x - (u β : K) • R.c β, sub_mem t (T.smul_mem _ (eq_zero_of_forall_lie_eq_zero R β)), by
    rw [mulVec_sub, mulVec_smul, EquivariantProjection.c, exists_integral_commutator_expansion h.cont_diff_at_smul_fderiv_apply w (h.polynomial_family_relation_of_det_bound β w).1, sub_sub_sub_cancel_right, a1], fun k => ⟨by
      obtain ⟨δ, d, -⟩ := h.cusp_norm_bounds w k
      have : u δ = u k - R.A β k * u β := Int.cast_injective (α := K) (by
        rw [← (a2 δ).2, d x t, (a2 k).2, (a2 β).2]; push_cast; rfl)
      exact (congrArg abs this).ge.trans (a2 δ).1, by rw [map_sub, map_smul, (a2 k).2, isa_101, smul_eq_mul]; push_cast; ring⟩, β, w, fun z => l (by
      simp only [(R.co β).2.1] at z; rw [show u β = 0 by omega, mul_zero])⟩
  simp only [sub_mul, sum_sub_distrib, mul_right_comm _ (u β), ← sum_mul] at this
  have k := congrArg (· * u β) (h.addition_formula_derivatives w ta q)
  have p := mul_neg_of_neg_of_pos (not_le.1 l) (Int.natCast_pos.2 (positive_and_le_of_fixed_vector w).1)
  nlinarith
theorem IrreducibleChartCriterion.mul (t : s ∈ T) {u : Fin R.m → ℤ} (q : ∀ k, |u k| ≤ 1 ∧ R.α k s = u k) : ∃ g ∈ T, e *ᵥ g = g ∧
    IntegralMatrixRealization L (n * (2 * (n * n ^ 2).factorial * n)) g ∧ ∀ k, e *ᵥ R.z k = R.z k → R.α k g = ((n * n ^ 2).factorial * u k : ℤ) := by
  choose! w hw using fun β (m : β ∈ H R e) => Nat.dvd_factorial (positive_and_le_of_fixed_vector (mem_iff_mul_vec_eq.1 m)).1 (positive_and_le_of_fixed_vector (mem_iff_mul_vec_eq.1 m)).2
  have g : ∑ β ∈ H R e, ((2 * w β * u β : ℤ) : K) • R.c β ∈ T := sum_mem fun β _ => T.smul_mem _ (eq_zero_of_forall_lie_eq_zero R β)
  have a : ∀ k, R.α k (∑ β ∈ H R e, ((2 * w β * u β : ℤ) : K) • R.c β) = (∑ β ∈ H R e, 2 * w β * u β * R.A β k : ℤ) := fun k => by
    simp only [map_sum, map_smul, isa_101, smul_eq_mul, Int.cast_sum, Int.cast_mul]
  refine ⟨_, g, by
    rw [mulVec_sum]
    exact sum_congr rfl fun β m => by rw [mulVec_smul, EquivariantProjection.c, exists_integral_commutator_expansion h.cont_diff_at_smul_fderiv_apply (mem_iff_mul_vec_eq.1 m) (h.polynomial_family_relation_of_det_bound β (mem_iff_mul_vec_eq.1 m)).1], (conjugate_matrix_action_bound R g).2 fun k => ⟨_,
      (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2 * (n * n ^ 2).factorial * 1 * n : ℤ) fun β m => ?_).trans ?_), a k⟩,
    fun k p => (a k).trans (congrArg _ (mul_right_cancel₀ (Int.natCast_pos.2 (positive_and_le_of_fixed_vector p).1).ne' ?_))⟩
  · rw [abs_mul, abs_mul, abs_mul, abs_two, Nat.abs_cast]
    gcongr
    exacts [Nat.le_of_dvd (Nat.factorial_pos _) (Dvd.intro_left _ (hw β m).symm), (q β).1, ((R.co β).2.2 k).2]
  · rw [nsmul_eq_mul, mul_one]; push_cast; gcongr; exact fiber_card_le
  · rw [← h.addition_formula_derivatives p g a, mul_assoc, ← h.addition_formula_derivatives p t fun k => (q k).2]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun β m => ?_
    have := congrArg (2 * w β * u β * ·) (h.addition_formula_derivatives (mem_iff_mul_vec_eq.1 m) (eq_zero_of_forall_lie_eq_zero R k) (isa_101 R k))
    simp only [mul_sum] at this
    rw [hw β m, Nat.cast_mul]
    exact ((sum_congr rfl fun j _ => by ring).trans this).trans (by ring)
omit h

theorem prime_quotient_substitution_relations (quadratic_form_eq_neg_trace : differential_regularity) : local_conjugate_weight_compatibility := fun n => ⟨n * (2 * (n * n ^ 2).factorial * n), fun c hc L K _ _ T R e μ a d cont_diff_at_smul_fderiv_apply sl t z o ta a0 complex_linear_part_basis norm_sub_real_le_one_add_im => by
  have := (quadratic_form_eq_neg_trace n n L L K T R e e e d d ⟨cont_diff_at_smul_fderiv_apply, cont_diff_at_smul_fderiv_apply, cont_diff_at_smul_fderiv_apply.1, rfl, fun a => (cont_diff_at_smul_fderiv_apply.2.2.1 _ (by rw [mulVec_mulVec, cont_diff_at_smul_fderiv_apply.1])).symm⟩ sl).2.2
  have h : IrreducibleChartCriterion R e := ⟨cont_diff_at_smul_fderiv_apply, sl, ⟨this.1, fun k => (this.2 k).1⟩, fun k => (this.2 k).2.2⟩
  have id : e * e = e ∧ eᵀ * scaled_mul_mem_filtration L K = scaled_mul_mem_filtration L K * e ∧ ∀ a, e *ᵥ a = a → ad L K a * e = e * ad L K a ∧ (ad L K a * e = 0 → a = 0) :=
    ⟨cont_diff_at_smul_fderiv_apply.1, cont_diff_at_smul_fderiv_apply.2.1, fun a w => ⟨cont_diff_at_smul_fderiv_apply.2.2.1 a w, exists_maximal_ideal_of_valuation cont_diff_at_smul_fderiv_apply w⟩⟩
  choose v _ q using (conjugate_matrix_action_bound R ta).1 norm_sub_real_le_one_add_im
  obtain ⟨x, exists_nonarchimedean_product_approximation, u, ex, le_pow_of_exponent_le, ⟨k, w, h_loc_6929⟩, mollify_support_and_fderiv⟩ := h.top t z o ta q
  have polynomial_family_relation_of_det_bound : ∀ s ∈ T, ∀ (u : Fin R.m → ℤ), (∀ k, R.α k s = u k) → ∀ k, u (R.polynomial_family_relation_of_det_bound k) = -u k := fun s t u q k =>
    Int.cast_injective (α := K) (by rw [Int.cast_neg, ← q, ← q, ((R.isolate_weight_component s t).2 k).2])
  by_cases A : ∃ β, e *ᵥ R.z β = R.z β ∧ v β = 0 ∧ u β = 1
  · obtain ⟨β, b, exi_122, evr_100⟩ := A
    have m := siegel_geometry_of_local_estimates R ta (exi_122 ▸ q β)
    refine ⟨a, x, _, _, False, ⟨⟨id, ⟨complex_linear_part_basis, b, b, h.annihilate_creation_prod_of_vanish (sub_mem exists_nonarchimedean_product_approximation (h.specialize_integer_variables.1 x exists_nonarchimedean_product_approximation)) fun k p => by rw [map_sub, h.aeval_option_map_of_fixed p exists_nonarchimedean_product_approximation, sub_self], a0,
      (R.proj_comp_smul_add β).1⟩, ⟨norm_sub_real_le_one_add_im, (conjugate_matrix_action_bound R exists_nonarchimedean_product_approximation).2 fun k => ⟨_, (le_pow_of_exponent_le k).1.trans (by norm_num), (le_pow_of_exponent_le k).2⟩, wei_121 R ta exists_nonarchimedean_product_approximation, m, m⟩,
      fun y i j p p1 p2 frame_residual i0 => ?_, fun _ => siegel_geometry_of_local_estimates R exists_nonarchimedean_product_approximation (evr_100 ▸ (le_pow_of_exponent_le β).2), False.elim⟩, ⟨ta, exists_nonarchimedean_product_approximation, ⟨β, rfl⟩, ⟨β, rfl⟩, .inl ex⟩,
      ta, complex_linear_part_basis, a0, norm_sub_real_le_one_add_im⟩, fun i y m _ => ⟨fun z => z ▸ m, fun l => mem_lo_of_mem_wt_of_le l m⟩⟩
    obtain ⟨k, w, f⟩ := h.ex ta p p1 frame_residual i0
    rw [f a ta i _ p1 (q k), f x exists_nonarchimedean_product_approximation j _ p2 (le_pow_of_exponent_le k).2]
    exact ⟨(le_pow_of_exponent_le k).1, fun _ => mollify_support_and_fderiv k w⟩
  have B : ∀ β, e *ᵥ R.z β = R.z β → v β = 0 → u β = 0 := fun β b exi_122 => by
    have : u β ≠ 1 := fun z => A ⟨β, b, exi_122, z⟩
    have : -u β ≠ 1 := fun z => A ⟨_, (h.polynomial_family_relation_of_det_bound β b).1, by rw [polynomial_family_relation_of_det_bound a ta v q, exi_122, neg_zero], (polynomial_family_relation_of_det_bound x exists_nonarchimedean_product_approximation u (fun k => (le_pow_of_exponent_le k).2) β).trans z⟩
    have := abs_le.1 (le_pow_of_exponent_le β).1
    omega
  obtain ⟨β, b, exi_122⟩ := h.projective_line_zero_count w exists_nonarchimedean_product_approximation le_pow_of_exponent_le
  obtain ⟨g, tg, eg, padic_group_element, h_le_4179⟩ := h.mul exists_nonarchimedean_product_approximation le_pow_of_exponent_le
  have N : (0 : ℤ) < (n * n ^ 2).factorial := Int.natCast_pos.2 (Nat.factorial_pos _)
  have symmetric_shear_conjugation : g ≠ 0 := fun z => mul_ne_zero N.ne' h_loc_6929 (Int.cast_eq_zero.1 ((h_le_4179 k w).symm.trans (by rw [z, map_zero])))
  have b' := h.polynomial_family_relation_of_det_bound β b
  have evr_100 : u (R.polynomial_family_relation_of_det_bound β) = 0 := by rw [polynomial_family_relation_of_det_bound x exists_nonarchimedean_product_approximation u fun k => (le_pow_of_exponent_le k).2, exi_122, neg_zero]
  have aeval_tower_eq_eval_map : e *ᵥ R.c β = R.c β := exists_integral_commutator_expansion cont_diff_at_smul_fderiv_apply b b'.1
  have z0 : ∀ k, e *ᵥ R.z k = R.z k → u k = 0 → R.z k ∈ wt L g 0 := fun k w z => siegel_geometry_of_local_estimates R tg (by rw [h_le_4179 k w, z, mul_zero])
  replace padic_group_element := Adj_101.integral_matrix_realization_mono_2 padic_group_element hc
  refine ⟨g, R.c β, _, _, True, ⟨⟨id, ⟨eg, b, b'.1, by rw [aeval_tower_eq_eval_map, sub_self, ad_zero_2, zero_mul], symmetric_shear_conjugation, (R.proj_comp_smul_add β).1⟩,
    ⟨padic_group_element, b'.2.1, wei_121 R tg (eq_zero_of_forall_lie_eq_zero R β), z0 β b exi_122, z0 _ b'.1 evr_100⟩, fun y i j p p1 p2 frame_residual i0 => ⟨?_, fun o => (o trivial).elim⟩,
    fun o => (o trivial).elim, fun _ => ⟨aeval_tower_eq_eval_map, siegel_geometry_of_local_estimates R (eq_zero_of_forall_lie_eq_zero R β) ((R.co β).2.1 ▸ isa_101 R β β), siegel_geometry_of_local_estimates R (eq_zero_of_forall_lie_eq_zero R β) (by
      rw [isa_101, (analytic_on_complex_ball β β).2, (R.co β).2.1]), rfl, (n * n ^ 2).factorial, fun y i p p1 frame_residual => or_iff_not_imp_left.2 fun i0 => ?_⟩⟩,
    ⟨tg, eq_zero_of_forall_lie_eq_zero R β, ⟨β, rfl⟩, ⟨_, rfl⟩, .inr aeval_tower_eq_eval_map⟩, tg, eg, symmetric_shear_conjugation, padic_group_element⟩, fun i y m p => ?_⟩
  · obtain ⟨k, w, f⟩ := h.ex tg p p1 frame_residual i0
    rw [f g tg i _ p1 (h_le_4179 k w)] at i0
    rw [f _ (eq_zero_of_forall_lie_eq_zero R β) j _ p2 (isa_101 R β k)]
    exact b'.2.2 k (fun r => i0 (by rw [r, exi_122, mul_zero])) fun r => i0 (by rw [r, evr_100, mul_zero])
  · obtain ⟨k, w, f⟩ := h.ex tg p p1 frame_residual i0
    rw [f g tg i _ p1 (h_le_4179 k w)] at i0 ⊢
    rw [abs_mul, abs_of_pos N, (le_pow_of_exponent_le k).1.antisymm (Int.one_le_abs (right_ne_zero_of_mul i0)), mul_one]
  · have f : ∀ k, R.π k *ᵥ y ≠ 0 → v k = i := fun k o => by_contra fun z =>
      o (projection_vanishes_on_other_weight R k ta m fun r => z (Int.cast_injective ((q k).symm.trans r)))
    exact ⟨fun z => pow_mul_mem_of_span_mul_le R _ (wei_121 R tg (R.dec y).1) fun k o => z0 k (h.definable_coordinate_bounds p o) (B k (h.definable_coordinate_bounds p o) ((f k o).trans z)),
      fun l => pow_mul_mem_of_span_mul_le R _ (mem_lo_of_mem_wt_of_le le_rfl (wei_121 R tg (R.dec y).1)) fun k o => mem_lo_of_mem_wt_of_le (mul_nonpos_of_nonneg_of_nonpos N.le
        (((f k o).trans_le l).eq_or_lt.elim (fun z => (B k (h.definable_coordinate_bounds p o) z).le)
          (nonpos_of_mul_nonneg_right (mollify_support_and_fderiv k (h.definable_coordinate_bounds p o))))) (siegel_geometry_of_local_estimates R tg (h_le_4179 k (h.definable_coordinate_bounds p o)))⟩⟩
end finite_scale_index.finitary_prime_condition.BoundedArithmeticTheta
