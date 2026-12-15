import P.ScaledMulMemFiltration_M32929
import P.AlgebraicIndependentOfAdjoinEqTop_M73942

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.L
open Matrix Finset
variable {n : ℕ} {L : IntegralLieBracket n} {y H b u v w : Fin n → ℝ} {m μ : ℝ}

variable (L) in
def finite_type_of_open_fiber_point (y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := -(scaled_mul_mem_filtration L ℝ * affine_map_intertwines L y)
variable (L) in
def subset_polynomial (y H : Fin n → ℝ) : Prop := affine_map_intertwines L y *ᵥ H = -H
theorem adjoint_bracket_weight_add (a : ad L ℝ H *ᵥ u = m • u) (c : ad L ℝ H *ᵥ v = μ • v) :
    ad L ℝ H *ᵥ ad L ℝ u *ᵥ v = (m + μ) • ad L ℝ u *ᵥ v := by rw [exists_section_derivative_matrix, a, c, ad_smul_of_comm_ring, smul_mulVec, mulVec_smul, add_smul]
theorem mat_110 {M : Type} [AddCommGroup M] [Module ℝ M] {x : M} (h : x = -x) : x = 0 := by
  rw [eq_neg_iff_add_eq_zero, ← two_smul ℝ] at h
  exact (smul_eq_zero.1 h).resolve_left two_ne_zero
theorem adjoint_condition_iff : subset_polynomial L y H ↔ ad L ℝ y *ᵥ ad L ℝ y *ᵥ H = -H := by
  rw [subset_polynomial, affine_map_intertwines, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, one_mulVec]
  exact ⟨fun h => by linear_combination (norm := module) (2 : ℝ)⁻¹ • h, fun h => by rw [h]; module⟩
variable (h : y ∈ homogeneous_system_of_integral_extension L)
include h
theorem fiber_matrix_pos_def : (finite_type_of_open_fiber_point L y).PosDef := h.2
theorem hom_200 (v : Fin n → ℝ) : affine_map_intertwines L y *ᵥ affine_map_intertwines L y *ᵥ v = v := by rw [mulVec_mulVec, intertwiner_mul_self h.1, one_mulVec]
theorem transpose_intertwining_identity : (affine_map_intertwines L y)ᵀ * scaled_mul_mem_filtration L ℝ = scaled_mul_mem_filtration L ℝ * affine_map_intertwines L y := by
  linear_combination (norm := noncomm_ring) (parabolic_lie_automorphism_affine h.1).scaled_mul_mem_filtration (intertwiner_mul_self h.1) * affine_map_intertwines L y - (affine_map_intertwines L y)ᵀ * scaled_mul_mem_filtration L ℝ * intertwiner_mul_self h.1
theorem adjoint_zero_of_fixed (e : affine_map_intertwines L y *ᵥ w = w) : ad L ℝ y *ᵥ w = 0 := mat_110 (by rw [← neg_mulVec, ← ad_mul_affine_map h.1, ← mulVec_mulVec, e])
theorem adjoint_mul_vec_condition (w : Fin n → ℝ) : subset_polynomial L y (ad L ℝ y *ᵥ w) := by rw [subset_polynomial, mulVec_mulVec, affine_map_mul_ad h.1, neg_mulVec]
theorem subset_polynomial.dist_le_of_approximates_linear (p : subset_polynomial L y H) : affine_map_intertwines L y * ad L ℝ H = -(ad L ℝ H * affine_map_intertwines L y) := by rw [parabolic_lie_automorphism_affine h.1, p, ad_neg_2, neg_mul]
theorem subset_polynomial.sym (p : subset_polynomial L y H) : (ad L ℝ H)ᵀ * finite_type_of_open_fiber_point L y = finite_type_of_open_fiber_point L y * ad L ℝ H := by
  rw [finite_type_of_open_fiber_point]
  linear_combination (norm := noncomm_ring) scaled_mul_mem_filtration L ℝ * p.dist_le_of_approximates_linear h - transpose_ad_mul_eq_neg_mul_ad (L := L) H * affine_map_intertwines L y
theorem subset_polynomial.isolate_weight_component (p : subset_polynomial L y H) (e : ad L ℝ H *ᵥ v = m • v) : ad L ℝ H *ᵥ affine_map_intertwines L y *ᵥ v = -m • affine_map_intertwines L y *ᵥ v := by
  rw [mulVec_mulVec, ← neg_eq_iff_eq_neg.2 (p.dist_le_of_approximates_linear h), neg_mulVec, ← mulVec_mulVec, e, mulVec_smul, neg_smul]
theorem subset_polynomial.le (p : subset_polynomial L y H) (z : 0 ≤ μ) (k : y ∈ Submodule.span ℝ {w | ∃ a, -μ ≤ a ∧ ad L ℝ H *ᵥ w = a • w})
    (e : ad L ℝ H *ᵥ v = m • v) (o : v ≠ 0) : m ≤ μ := by
  obtain ⟨c⟩ := auxiliary_hypotheses_of_self_adjoint (fiber_matrix_pos_def h) (p.sym h)
  have W : ∀ t x, x ∈ Submodule.span ℝ {w | ∃ a, t ≤ a ∧ ad L ℝ H *ᵥ w = a • w} →
      ad L ℝ y *ᵥ x ∈ Submodule.span ℝ {w | ∃ a, -μ + t ≤ a ∧ ad L ℝ H *ᵥ w = a • w} := fun t x q =>
    ((Submodule.map₂_span_span ℝ (mulVecBilin ℝ ℝ ∘ₗ matrix_to_derivation_polynomial L ℝ) _ _).le.trans (Submodule.span_mono (by
      rintro _ ⟨u, ⟨a, a1, a2⟩, w, ⟨a', evr_100, blm_100⟩, rfl⟩
      exact ⟨_, add_le_add a1 evr_100, adjoint_bracket_weight_add a2 blm_100⟩))) (Submodule.apply_mem_map₂ _ k q)
  by_contra g
  have q := (Submodule.span_le (p := LinearMap.ker (mulVecLin (c.E (-m))))).2
    (by rintro w ⟨a, a1, a2⟩; exact c.other_eigenprojection_vanishes a2 (by linarith : -m < a).ne') (W _ _ (W m v (Submodule.subset_span ⟨m, le_rfl, e⟩)))
  have r := c.spectral_projection_fixes_eigenvector (p.isolate_weight_component h e)
  nth_rw 1 [affine_map_intertwines] at r
  rw [add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, one_mulVec, mulVec_add, mulVec_smul, show c.E (-m) *ᵥ _ = 0 from q,
    c.other_eigenprojection_vanishes e (by linarith : -m < m).ne', smul_zero, add_zero] at r
  exact o (by rw [← hom_200 h v, ← r, mulVec_zero])

omit h
variable (L) in
def siegel_lattice_integrality (y e : Fin n → ℝ) : Fin n → ℝ := (-2 : ℝ) • ad L ℝ e *ᵥ affine_map_intertwines L y *ᵥ e
variable (L) in
structure CommutingAdjointFamily_1 (y : Fin n → ℝ) {ι : Type} [Fintype ι] (e : ι → Fin n → ℝ) : Prop where
  adjoint_commutator_estimate : ∀ i j, ad L ℝ (e i) *ᵥ e j = 0 ∧ (i ≠ j → ad L ℝ (e i) *ᵥ affine_map_intertwines L y *ᵥ e j = 0)
  com_108 : ∀ i, ad L ℝ (y - ∑ j, (e j + affine_map_intertwines L y *ᵥ e j)) *ᵥ e i = 0
  sl2 : ∀ i, ad L ℝ (ad L ℝ (e i) *ᵥ affine_map_intertwines L y *ᵥ e i) *ᵥ e i = -(2 : ℝ)⁻¹ • e i
include h
theorem subset_polynomial_of_lattice_integrality (e : Fin n → ℝ) : subset_polynomial L y (siegel_lattice_integrality L y e) := by
  rw [subset_polynomial, siegel_lattice_integrality, mulVec_smul, (parabolic_lie_automorphism_affine h.1).exists_integral_commutator_expansion, hom_200 h, ad_mul_vec_eq_neg_swap, smul_neg]

theorem spec (p : subset_polynomial L y H) (c : AuxiliaryHypotheses (finite_type_of_open_fiber_point L y) (ad L ℝ H)) : ∃ t : Finset ℝ, (∀ a ∈ t, 0 < a ∧ c.E a *ᵥ y ≠ 0) ∧
    CommutingAdjointFamily_1 L y (fun a : t => c.E a *ᵥ y) ∧ H = ∑ a : t, a.1 • siegel_lattice_integrality L y (c.E a *ᵥ y) := by
  classical
  obtain ⟨J, blo_104⟩ : ∃ J : ℝ → Fin n → ℝ, ∀ a, c.E a *ᵥ y = J a := ⟨_, fun _ => rfl⟩
  simp only [blo_104]
  have f1 : ∀ a, ad L ℝ H *ᵥ J a = a • J a := fun a => blo_104 a ▸ c.mul_vec_projection_eq_smul a y
  have f2 : ∀ a, affine_map_intertwines L y *ᵥ J a = J (-a) := fun a => by
    have := congrArg (· *ᵥ y) (c.exists_ring_maps_with_nilpotent_images c (φ := Neg.neg) (fun _ _ _ e => p.isolate_weight_component h e) fun x => if x = -a then 1 else 0)
    simp only [← mulVec_mulVec, affine_matrix_mul_vec_self, Function.comp_def, neg_inj] at this
    rw [← blo_104, ← blo_104]; exact this.symm
  have lie_bracket_matrix_intertwine : ∀ w β ν, ad L ℝ H *ᵥ w = β • w → c.E ν *ᵥ ad L ℝ w *ᵥ y = ad L ℝ w *ᵥ J (ν - β) := fun w β ν e => by
    have := congrArg (· *ᵥ y) (c.exists_ring_maps_with_nilpotent_images c (φ := (β + ·)) (fun _ _ _ e' => adjoint_bracket_weight_add e e') fun x => if x = ν then 1 else 0)
    simp only [← mulVec_mulVec, Function.comp_def, ← eq_sub_iff_add_eq'] at this
    rw [← blo_104]; exact this
  have pair_eq_code_of_equality : ∀ a, a ∉ c.s → J a = 0 := fun a m => by rw [← blo_104, c.eq_zero_of_not_mem_support m, zero_mulVec]
  have g : ∀ a a', a + a' ≠ 0 → ad L ℝ (J a) *ᵥ J a' = 0 := fun a a' z => by
    obtain ⟨ν, rfl⟩ : ∃ ν, a' = ν - a := ⟨a + a', by ring⟩
    replace z : ν ≠ 0 := by simpa using z
    have k : ∀ i : ℕ, ad L ℝ (J a) *ᵥ J (ν - a) = ad L ℝ (J (a + i * ν)) *ᵥ J (ν - (a + i * ν)) := fun i => by
      induction i with
      | zero => simp
      | succ i ih =>
        have := congrArg (c.E ν *ᵥ ·) (adjoint_zero_of_fixed h (w := J (a + i * ν) + J (-(a + i * ν))) (by rw [mulVec_add, f2, f2, neg_neg, add_comm]))
        simp only [ad_mul_vec_eq_neg_swap y, ad_add_3, add_mulVec, mulVec_neg, mulVec_add, lie_bracket_matrix_intertwine _ _ _ (f1 _), mulVec_zero] at this
        rw [ih, show a + (i + 1 : ℕ) * ν = ν - -(a + i * ν) by push_cast; ring, sub_sub_cancel, ad_mul_vec_eq_neg_swap (J (ν - _))]
        linear_combination (norm := module) -this
    obtain ⟨_, ⟨i, rfl⟩, m⟩ := (Set.infinite_range_of_injective (f := fun i : ℕ => a + i * ν) fun i j e =>
      Nat.cast_injective (mul_right_cancel₀ z (add_left_cancel e))).exists_notMem_finset c.s
    rw [k i, pair_eq_code_of_equality _ m, ad_zero_2, zero_mulVec]
  have bracket_map_of_fixed_vector : ∀ a, ad L ℝ (J a) *ᵥ y = ad L ℝ (J a) *ᵥ J (-a) := fun a => by
    rw [← c.sum_mul_vec_eq_self y, mulVec_sum]
    simp only [blo_104]
    exact sum_eq_single _ (fun a' _ e => g _ _ fun z => e (eq_neg_of_add_eq_zero_right z)) fun m => by rw [pair_eq_code_of_equality _ m, mulVec_zero]
  have trace_matrix_mul_vec_eq_zero : ∀ a, ad L ℝ y *ᵥ (J a - J (-a)) = siegel_lattice_integrality L y (J a) := fun a => by
    rw [siegel_lattice_integrality, f2, mulVec_sub, ad_mul_vec_eq_neg_swap y, ad_mul_vec_eq_neg_swap y, bracket_map_of_fixed_vector, bracket_map_of_fixed_vector, neg_neg a, ad_mul_vec_eq_neg_swap (J (-a))]; module
  let t := c.s.filter fun a => 0 < a ∧ J a ≠ 0
  have dec : ∀ f : ℝ → ℝ, c.F f *ᵥ y = f 0 • J 0 + ∑ a : t, (f a • J a + f (-a) • J (-a)) := fun f => by
    have n0 : ∀ a, J a ≠ 0 → J (-a) ≠ 0 := fun a z e => z (by rw [← neg_neg a, ← f2, e, mulVec_zero])
    rw [sum_coe_sort t fun a => f a • J a + f (-a) • J (-a), sum_add_distrib, ← sum_image (s := t) (g := Neg.neg)
      (f := fun a => f a • J a) neg_injective.injOn, ← sum_union, ← sum_insert (f := fun a => f a • J a),
      ← congrArg (c.F f).mulVec (c.sum_mul_vec_eq_self y), mulVec_sum]
    · simp only [blo_104, c.cont_diff_at_complex_linear_apply (f1 _)]
      refine sum_congr_of_eq_on_inter (fun a m q => smul_eq_zero_of_right _ (by_contra fun z => q ?_))
        (fun a _ m => smul_eq_zero_of_right _ (pair_eq_code_of_equality a m)) fun _ _ _ => rfl
      rcases lt_trichotomy a 0 with l | rfl | l
      exacts [mem_insert_of_mem (mem_union_right _ (mem_image.2 ⟨-a, mem_filter.2 ⟨by_contra fun m => n0 a z (pair_eq_code_of_equality _ m), neg_pos.2 l,
        n0 a z⟩, neg_neg a⟩)), mem_insert_self _ _, mem_insert_of_mem (mem_union_left _ (mem_filter.2 ⟨m, l, z⟩))]
    · simp [t]
    · refine disjoint_left.2 fun a m q => ?_
      obtain ⟨a', q', rfl⟩ := mem_image.1 q
      linarith [(mem_filter.1 m).2.1, (mem_filter.1 q').2.1]
  have zero_free_polydisc_iff_ring_bifiltration : ∀ a : t, 0 < a.1 := fun a => (mem_filter.1 a.2).2.1
  refine ⟨t, fun a m => (mem_filter.1 m).2, ⟨fun i j => ⟨g _ _ (add_pos (zero_free_polydisc_iff_ring_bifiltration i) (zero_free_polydisc_iff_ring_bifiltration j)).ne', fun z => ?_⟩, fun i => ?_, fun i => ?_⟩, ?_⟩
  · rw [f2]; exact g _ _ fun e => z (Subtype.ext (add_neg_eq_zero.1 e))
  · have := dec 1
    simp only [map_one, one_mulVec, Pi.one_apply, one_smul] at this
    simp only [f2, sub_eq_of_eq_add this]
    exact g _ _ (by rw [zero_add]; exact (zero_free_polydisc_iff_ring_bifiltration i).ne')
  · have k := lie_bracket_matrix_intertwine (siegel_lattice_integrality L y (J i)) 0 i (by rw [siegel_lattice_integrality, f2, mulVec_smul, adjoint_bracket_weight_add (f1 _) (f1 _), add_neg_cancel, smul_comm])
    rw [ad_mul_vec_eq_neg_swap, ← trace_matrix_mul_vec_eq_zero, adjoint_condition_iff.1 (show subset_polynomial L y (J i - J (-i)) by rw [subset_polynomial, mulVec_sub, f2, f2, neg_neg, neg_sub]), neg_neg, mulVec_sub,
      c.spectral_projection_fixes_eigenvector (f1 _), c.other_eigenprojection_vanishes (f1 _) (by linarith [zero_free_polydisc_iff_ring_bifiltration i] : -i.1 < i.1).ne, sub_zero, sub_zero, trace_matrix_mul_vec_eq_zero, siegel_lattice_integrality, ad_smul_of_comm_ring, smul_mulVec] at k
    linear_combination (norm := module) (2 : ℝ)⁻¹ • k
  · have := congrArg (ad L ℝ y *ᵥ ·) (dec id)
    simp only [c.id, ad_mul_vec_eq_neg_swap H, mulVec_neg, adjoint_condition_iff.1 p, neg_neg, id, zero_smul, zero_add, neg_smul, ← sub_eq_add_neg, ← smul_sub,
      mulVec_sum, mulVec_smul, trace_matrix_mul_vec_eq_zero] at this
    exact this

end finite_scale_index.L
