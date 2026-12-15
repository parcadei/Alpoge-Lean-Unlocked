import P.ContDiffAtComplexLinearApply_M73811

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.L
open Matrix Finset Topology
open NormedSpace (exp)
variable {n : ℕ} {L : IntegralLieBracket n} {y y' z Y b : Fin n → ℝ}

variable (L) in
def block_diagonal_adjoint (y : Fin n → ℝ) : Set (Fin n → ℝ) := {b | subset_polynomial L y b ∧ (finite_type_of_open_fiber_point L y * (1 - ad L ℝ b)).PosDef}
variable (L) in
def normalized_coordinate_ratio (y b : Fin n → ℝ) : Fin n → ℝ := ((1 - ad L ℝ b)⁻¹ * (1 + ad L ℝ b)) *ᵥ y
@[fun_prop] theorem continuous_ad {R : Type} [RCLike R] : Continuous (ad L R) := (matrix_to_derivation_polynomial L R).continuous_of_finiteDimensional
theorem is_unit_det_one_sub_ad (m : b ∈ block_diagonal_adjoint L y) : IsUnit (1 - ad L ℝ b).det :=
  (right_ne_zero_of_mul ((det_mul _ _).symm.trans_ne m.2.det_pos.ne')).isUnit
theorem cayley_transform_eq_iff (m : b ∈ block_diagonal_adjoint L y) : y' = normalized_coordinate_ratio L z b ↔ (1 - ad L ℝ b) *ᵥ y' = (1 + ad L ℝ b) *ᵥ z :=
  ⟨fun e => by rw [e, normalized_coordinate_ratio, mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ (is_unit_det_one_sub_ad m)],
    fun e => by rw [normalized_coordinate_ratio, ← mulVec_mulVec, ← e, mulVec_mulVec, nonsing_inv_mul _ (is_unit_det_one_sub_ad m), one_mulVec]⟩
theorem continuous_at_coordinate_ratio (m : b ∈ block_diagonal_adjoint L y) : ContinuousAt (normalized_coordinate_ratio L y) b := by
  have a : ContinuousAt (fun b => (1 - ad L ℝ b)⁻¹) b := ContinuousAt.comp (f := fun b => 1 - ad L ℝ b)
    (continuousAt_matrix_inv _ (NormedRing.inverse_continuousAt (is_unit_det_one_sub_ad m).unit)) (by fun_prop)
  exact (Continuous.matrix_mulVec continuous_id continuous_const).continuousAt.comp (a.mul (by fun_prop))
theorem convex_adjoint_domain : Convex ℝ (block_diagonal_adjoint L y) := convex_iff_forall_pos.2 fun a p b q s t hs ht e => ⟨by
  rw [subset_polynomial, mulVec_add, mulVec_smul, mulVec_smul, p.1, q.1]; module, by
  convert (p.2.smul hs).add (q.2.smul ht) using 1
  rw [← mul_smul_comm, ← mul_smul_comm, ← mul_add, ad_add_3, ad_smul_of_comm_ring, ad_smul_of_comm_ring]
  congr 1
  linear_combination (norm := module) e.symm • (1 : Matrix (Fin n) (Fin n) ℝ)⟩
variable (h : y ∈ homogeneous_system_of_integral_extension L)
include h
theorem block_diagonal_adjoint_zero : 0 ∈ block_diagonal_adjoint L y ∧ y = normalized_coordinate_ratio L y 0 := by
  have : 0 ∈ block_diagonal_adjoint L y := ⟨by simp [subset_polynomial], by simpa [ad_zero_2] using fiber_matrix_pos_def h⟩
  exact ⟨this, (cayley_transform_eq_iff this).2 (by simp [ad_zero_2])⟩
theorem finite_place_le_one_of_mem {a : ℝ} {v : Fin n → ℝ} (s : ∀ v, 0 ≤ v ⬝ᵥ (finite_type_of_open_fiber_point L y * (1 - ad L ℝ b)) *ᵥ v) (e : ad L ℝ b *ᵥ v = a • v) (d : v ≠ 0) :
    a ≤ 1 := by
  have := s v
  rw [← mulVec_mulVec, show (1 - ad L ℝ b) *ᵥ v = (1 - a) • v by rw [sub_mulVec, e, one_mulVec]; module, mulVec_smul,
    dotProduct_smul] at this
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_left this ((fiber_matrix_pos_def h).dotProduct_mulVec_pos d))
theorem exists_commuting_cayley_exponent (p : subset_polynomial L y b) (s : ∀ v, 0 ≤ v ⬝ᵥ (finite_type_of_open_fiber_point L y * (1 - ad L ℝ b)) *ᵥ v)
    (e : (1 - ad L ℝ b) *ᵥ y' = (1 + ad L ℝ b) *ᵥ y) :
    b ∈ block_diagonal_adjoint L y ∧ ∃ Y, subset_polynomial L y Y ∧ y' = exp (ad L ℝ Y) *ᵥ y ∧ ad L ℝ Y *ᵥ b = 0 := by
  obtain ⟨c⟩ := auxiliary_hypotheses_of_self_adjoint (fiber_matrix_pos_def h) (p.sym h)
  obtain ⟨t, t1, o, k⟩ := spec h p c
  replace k : b = finite_place_sum L y _ _ := k
  have lt : ∀ a : t, |a.1| < 1 := fun ⟨a, m⟩ => abs_lt.2 ⟨neg_one_lt_zero.trans (t1 a m).1,
    (finite_place_le_one_of_mem h s (c.mul_vec_projection_eq_smul a y) (t1 a m).2).lt_of_ne (by
      rintro rfl
      have w : c.E 1 * ad L ℝ b = c.E 1 := (congrArg _ c.id.symm).trans ((map_mul _ _ _).symm.trans
        (c.ext _ _ fun x _ => by by_cases q : x = 1 <;> simp [q]))
      have := congrArg (c.E 1).mulVec e
      rw [mulVec_mulVec, mulVec_mulVec, mul_sub, mul_add, w, mul_one, sub_self, zero_mulVec, add_mulVec] at this
      exact (t1 1 m).2 (mat_110 (eq_neg_of_add_eq_zero_left this.symm)))⟩
  generalize (fun a : t => c.E a *ᵥ y) = f at o k
  clear t1 c
  subst k
  have m : _ ∈ block_diagonal_adjoint L y := ⟨p, o.pos_def_mul_one_sub_ad h _ lt⟩
  exact ⟨m, _, finite_place_sum_mem h _, ((cayley_transform_eq_iff m).2 e).trans ((cayley_transform_eq_iff m).2 (o.addition_formula_derivatives h _ (fun a => Real.log ((1 + a.1) / (1 - a.1))) fun a => by
    have := abs_lt.1 (lt a)
    rw [Real.exp_log (div_pos (by linarith) (by linarith)), mul_div_cancel₀ _ (by linarith)])).symm, o.transfer_derivation_bounds h _ _⟩
theorem exists_normalized_orbit_representative (m : b ∈ block_diagonal_adjoint L y) : ∃ Y, subset_polynomial L y Y ∧ normalized_coordinate_ratio L y b = exp (ad L ℝ Y) *ᵥ y ∧ ad L ℝ Y *ᵥ b = 0 :=
  (exists_commuting_cayley_exponent h m.1 m.2.posSemidef.dotProduct_mulVec_nonneg ((cayley_transform_eq_iff m).1 rfl)).2
theorem exists_normalized_coordinate_of_ad_exp (p : subset_polynomial L y Y) : ∃ b ∈ block_diagonal_adjoint L y, exp (ad L ℝ Y) *ᵥ y = normalized_coordinate_ratio L y b := by
  obtain ⟨c⟩ := auxiliary_hypotheses_of_self_adjoint (fiber_matrix_pos_def h) (p.sym h)
  obtain ⟨t, -, o, k⟩ := spec h p c
  replace k : Y = finite_place_sum L y _ _ := k
  generalize (fun a : t => c.E a *ᵥ y) = f at o k
  clear c
  subst k
  have m : _ ∈ block_diagonal_adjoint L y := ⟨finite_place_sum_mem h _, o.pos_def_mul_one_sub_ad h (fun a => (Real.exp a - 1) / (Real.exp a + 1)) fun a => by
    have := Real.exp_pos a
    rw [abs_lt, lt_div_iff₀ (by linarith), div_lt_iff₀ (by linarith)]
    constructor <;> linarith⟩
  exact ⟨_, m, (cayley_transform_eq_iff m).2 (o.addition_formula_derivatives h _ _ fun a => by
    have := Real.exp_pos a
    field_simp
    ring)⟩
theorem adjoint_positive_locus_eq : IsCompact {b | subset_polynomial L y b ∧ ∀ v, 0 ≤ v ⬝ᵥ (finite_type_of_open_fiber_point L y * (1 - ad L ℝ b)) *ᵥ v} := by
  refine exists_finite_valuation_cover_2 (fiber_matrix_pos_def h) n ((isClosed_eq (by fun_prop) continuous_neg).inter (by
    change IsClosed {b | ∀ v, 0 ≤ v ⬝ᵥ (finite_type_of_open_fiber_point L y * (1 - ad L ℝ b)) *ᵥ v}
    rw [Set.setOf_forall]
    exact isClosed_iInter fun v => isClosed_le continuous_const (by fun_prop))) fun b ⟨p, s⟩ => ?_
  obtain ⟨c⟩ := auxiliary_hypotheses_of_self_adjoint (fiber_matrix_pos_def h) (p.sym h)
  have := c.tr (1 - id * id) fun a m => by
    obtain ⟨v, d, k⟩ := c.isolate_weight_component a m
    have := finite_place_le_one_of_mem h s k d
    have := finite_place_le_one_of_mem h s (p.isolate_weight_component h k) fun q => d (by rw [← hom_200 h v, q, mulVec_zero])
    change 0 ≤ 1 - a * a
    nlinarith
  rw [map_sub, map_mul, map_one, c.id, trace_sub, trace_one, Fintype.card_fin, sub_nonneg] at this
  rwa [finite_type_of_open_fiber_point, neg_mulVec, ← mulVec_mulVec, p, mulVec_neg, neg_neg, dot_killing_mul_vec_eq_trace_2]
variable (L) in
def cross_ratios_in_subfield (y : Fin n → ℝ) (W : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {y' | ∃ b, (subset_polynomial L y b ∧ ∀ v, 0 ≤ v ⬝ᵥ (finite_type_of_open_fiber_point L y * (1 - ad L ℝ b)) *ᵥ v) ∧ ∃ z ∈ W, (1 - ad L ℝ b) *ᵥ y' = (1 + ad L ℝ b) *ᵥ z}
theorem is_closed_cross_of_compact {W : Set (Fin n → ℝ)} (w : IsCompact W) : IsClosed (cross_ratios_in_subfield L y W) := by
  have := isCompact_iff_compactSpace.1 ((adjoint_positive_locus_eq h).prod w)
  convert isClosedMap_snd_of_compactSpace (X := ↥({b | subset_polynomial L y b ∧ ∀ v, 0 ≤ v ⬝ᵥ (finite_type_of_open_fiber_point L y * (1 - ad L ℝ b)) *ᵥ v} ×ˢ W))
    {q | (1 - ad L ℝ q.1.1.1) *ᵥ q.2 = (1 + ad L ℝ q.1.1.1) *ᵥ q.1.1.2} (isClosed_eq (by fun_prop) (by fun_prop))
  exact Set.ext fun x => ⟨fun ⟨b, p, z, m, e⟩ => ⟨(⟨(b, z), p, m⟩, x), e, rfl⟩, fun ⟨⟨⟨_, p⟩, _⟩, e, r⟩ => ⟨_, p.1, _, p.2, r ▸ e⟩⟩
theorem cross_ratios_singleton_eq_image : cross_ratios_in_subfield L y {y} = normalized_coordinate_ratio L y '' block_diagonal_adjoint L y := Set.ext fun x =>
  ⟨fun ⟨b, p, z, m, e⟩ => by
    subst m
    exact ⟨b, (exists_commuting_cayley_exponent h p.1 p.2 e).1, ((cayley_transform_eq_iff (exists_commuting_cayley_exponent h p.1 p.2 e).1).2 e).symm⟩,
  fun ⟨b, m, e⟩ => ⟨b, ⟨m.1, m.2.posSemidef.dotProduct_mulVec_nonneg⟩, y, rfl, (cayley_transform_eq_iff m).1 e.symm⟩⟩
theorem sta_101 (k : z ∈ homogeneous_system_of_integral_extension L) (t : affine_map_intertwines L z = affine_map_intertwines L y) (d : (4 + (ad L ℝ y - ad L ℝ z) ^ 2).det ≠ 0) : z = y := by
  have c := ad_mul_vec_eq_commutator (L := L) y z
  rw [adjoint_zero_of_fixed h (t ▸ affine_matrix_mul_vec_self), ad_zero_2] at c
  have s : ad L ℝ z ^ 2 = ad L ℝ y ^ 2 := smul_right_injective _ two_ne_zero (add_left_cancel t)
  have a := h.1
  have a' := k.1
  have : (ad L ℝ y - ad L ℝ z) ^ 2 = 0 := ((isUnit_iff_isUnit_det _).2 d.isUnit).mul_left_cancel (by
    generalize ad L ℝ y = A at *
    generalize ad L ℝ z = B at *
    rw [show (A - B) ^ 2 = 2 * (A ^ 2 - A * B) by linear_combination (norm := noncomm_ring) s - c]
    linear_combination (norm := noncomm_ring) 8 * (A * a) - 4 * (a * B) + 4 * (A * B * s) - 4 * (A * a') + 4 * (A * c * B) +
      4 * (A ^ 2 * s))
  by_contra q
  have r := (fiber_matrix_pos_def h).dotProduct_mulVec_pos (sub_ne_zero.2 (Ne.symm q))
  rw [finite_type_of_open_fiber_point, neg_mulVec, ← mulVec_mulVec, mulVec_sub (affine_map_intertwines L y), affine_matrix_mul_vec_self, ← t, affine_matrix_mul_vec_self, dotProduct_neg, star_trivial, dot_killing_mul_vec_eq_trace_2, ad_sub_1,
    ← pow_two, this, trace_zero, neg_zero] at r
  exact r.false
theorem map_mem_valuation_subring_iff : prime_quotient_substitution_relations L y = normalized_coordinate_ratio L y '' block_diagonal_adjoint L y ∧ IsClosed (prime_quotient_substitution_relations L y) := by
  suffices prime_quotient_substitution_relations L y = normalized_coordinate_ratio L y '' block_diagonal_adjoint L y from ⟨this, this ▸ cross_ratios_singleton_eq_image h ▸ is_closed_cross_of_compact h isCompact_singleton⟩
  refine Set.Subset.antisymm ?_ ((convex_adjoint_domain.isPreconnected.image _ fun b m => (continuous_at_coordinate_ratio m).continuousWithinAt).subset_connectedComponentIn
    ⟨0, (block_diagonal_adjoint_zero h).1, (block_diagonal_adjoint_zero h).2.symm⟩ (by
      rintro _ ⟨b, m, rfl⟩
      obtain ⟨Y, p, e, -⟩ := exists_normalized_orbit_representative h m
      exact e ▸ p.exp_adjoint_mem h))
  let W := {z | affine_map_intertwines L z = affine_map_intertwines L y} ∩ ({z | ad L ℝ z ^ 3 = -ad L ℝ z} ∩ {z | (4 + (ad L ℝ y - ad L ℝ z) ^ 2).det = 0})
  have w : IsCompact W := exists_finite_valuation_cover_2 (fiber_matrix_pos_def h) (-(ad L ℝ y ^ 2).trace) ((isClosed_eq (by unfold affine_map_intertwines; fun_prop) continuous_const).inter
    ((isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) continuous_const))) fun z m => by
      rw [finite_type_of_open_fiber_point, neg_mulVec, ← mulVec_mulVec, ← show affine_map_intertwines L z = affine_map_intertwines L y from m.1, affine_matrix_mul_vec_self, dotProduct_neg, dot_killing_mul_vec_eq_trace_2, ← pow_two,
        show ad L ℝ z ^ 2 = ad L ℝ y ^ 2 from smul_right_injective _ two_ne_zero (add_left_cancel m.1)]
  have analytic_comparison_of_trace : ∀ x ∈ normalized_coordinate_ratio L y '' block_diagonal_adjoint L y, x ∉ cross_ratios_in_subfield L y W := by
    rintro _ ⟨b, m, rfl⟩ ⟨b', p, z, ⟨t, c, d⟩, e⟩
    replace t : affine_map_intertwines L z = affine_map_intertwines L y := t
    obtain ⟨Y, q, r, -⟩ := exists_normalized_orbit_representative h m
    obtain ⟨-, Y', q', r', -⟩ := exists_commuting_cayley_exponent (y := z) ⟨c, show (finite_type_of_open_fiber_point L z).PosDef by rw [finite_type_of_open_fiber_point, t]; exact h.2⟩ (by rw [subset_polynomial, t]; exact p.1)
      (by rw [finite_type_of_open_fiber_point, t]; exact p.2) e
    obtain rfl := eq_of_common_ad_exp_image h q (by rw [subset_polynomial, ← t]; exact q') t (r.symm.trans r')
    replace d : (4 + (ad L ℝ z - ad L ℝ z) ^ 2).det = 0 := d
    rw [sub_self, zero_pow two_ne_zero, add_zero] at d
    exact (PosDef.ofNat 4).det_pos.ne' d
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn _ _
    (cross_ratios_singleton_eq_image h ▸ is_closed_cross_of_compact h isCompact_singleton) (is_closed_cross_of_compact h w) (fun x m => ?_) (Set.eq_empty_of_forall_notMem fun x m =>
      analytic_comparison_of_trace x m.2.1 m.2.2)).resolve_right fun s => analytic_comparison_of_trace y ⟨0, (block_diagonal_adjoint_zero h).1, (block_diagonal_adjoint_zero h).2.symm⟩ (s (mem_connectedComponentIn h))
  obtain ⟨Y, p, z, k, t, rfl⟩ := operator_relations_of_anticommutation h (connectedComponentIn_subset _ _ m)
  obtain ⟨b, q, e⟩ := exists_normalized_coordinate_of_ad_exp k (Y := Y) (by rw [subset_polynomial, t]; exact p)
  by_cases d : (4 + (ad L ℝ y - ad L ℝ z) ^ 2).det = 0
  · exact .inr ⟨b, ⟨by rw [subset_polynomial, ← t]; exact q.1, by rw [finite_type_of_open_fiber_point, ← t]; exact q.2.posSemidef.dotProduct_mulVec_nonneg⟩, z, ⟨t, k.1, d⟩,
      (cayley_transform_eq_iff q).1 e⟩
  · obtain rfl := sta_101 h k t d
    exact .inl ⟨b, q, e.symm⟩

end finite_scale_index.L
