import P.LocalComponentLifting_M38144
import P.ExpMulExpNeg_M62028
import P.AlgebraicIndependentOfAdjoinEqTop_M73942
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_on_complex_ball.G
open Matrix Complex Filter Topology Metric
open finite_scale_index.L NormedSpace
theorem mul_vec_eq_zero_of_exp_fixed {a : Type} [Fintype a] [DecidableEq a] {M x : Matrix a a ℝ} (hM : M.PosDef) (h : xᵀ * M = M * x)
    {v : a → ℝ} (e : exp x *ᵥ v = v) : x *ᵥ v = 0 := by
  by_contra h0
  have hd := has_deriv_at_matrix_exp_pairing x (M *ᵥ x *ᵥ v) v
  obtain ⟨t, -, ht⟩ := exists_hasDerivAt_eq_zero (f := fun s : ℝ => (M *ᵥ x *ᵥ v) ⬝ᵥ exp (s • x) *ᵥ v) one_pos
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (by simp only [zero_smul, NormedSpace.exp_zero, one_mulVec, one_smul, e]) fun t _ => hd t
  have h1 : exp (t • x) = exp ((t / 2) • x) * exp ((t / 2) • x) := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul, add_halves]
  have h2 : (exp ((t / 2) • x))ᵀ * M = M * exp ((t / 2) • x) := by
    rw [← Matrix.exp_transpose, show ((t / 2) • x)ᵀ = M * ((t / 2) • x) * M⁻¹ by
      rw [Matrix.mul_smul, ← h, Matrix.smul_mul, mul_nonsing_inv_cancel_right _ _ hM.det_pos.ne'.isUnit, transpose_smul],
      Matrix.exp_conj _ _ hM.isUnit, nonsing_inv_mul_cancel_right _ _ hM.det_pos.ne'.isUnit]
  have h4 := mulVec_injective_iff_isUnit.2 (Matrix.isUnit_exp ((t / 2) • x))
  rw [h1] at ht
  clear hd h1 e
  generalize exp ((t / 2) • x) = g at h2 h4 ht
  generalize x *ᵥ v = w at h0 ht
  have h3 := hM.dotProduct_mulVec_pos (x := g *ᵥ w) fun h5 => h0 (h4 (h5.trans (mulVec_zero _).symm))
  rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h2, ← mulVec_mulVec, dotProduct_comm] at ht
  exact h3.ne' ht
variable {n : ℕ} {L : IntegralLieBracket n} {x y h u v : Fin n → ℝ} {a b : ℝ}
variable (L) in
abbrev DifferentialHeightData (h : Fin n → ℝ) (a : ℝ) : Submodule ℝ (Fin n → ℝ) := Module.End.eigenspace (ad L ℝ h).mulVecLin a
theorem fixed_or_fixed_iff_ad_eigenvalue : v ∈ DifferentialHeightData L h a ↔ ad L ℝ h *ᵥ v = a • v := Module.End.mem_eigenspace_iff
theorem mul_vec_mem_of_weight_add (hu : u ∈ DifferentialHeightData L h a) (wed_100 : v ∈ DifferentialHeightData L h b) : ad L ℝ u *ᵥ v ∈ DifferentialHeightData L h (a + b) := by
  rw [fixed_or_fixed_iff_ad_eigenvalue] at *
  rw [exists_section_derivative_matrix, hu, wed_100, ad_smul_of_comm_ring, smul_mulVec, mulVec_smul, add_smul]
theorem pairing_eq_zero_of_weights (hu : u ∈ DifferentialHeightData L h a) (wed_100 : v ∈ DifferentialHeightData L h b) (e : a + b ≠ 0) : u ⬝ᵥ scaled_mul_mem_filtration L ℝ *ᵥ v = 0 := by
  have := ad_skew_adjoint (L := L) h u v
  rw [fixed_or_fixed_iff_ad_eigenvalue.1 hu, fixed_or_fixed_iff_ad_eigenvalue.1 wed_100, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
  exact (mul_eq_zero.1 (by linear_combination this)).resolve_left e
theorem paired_representation_bounds_transport (hy : y ∈ homogeneous_system_of_integral_extension L) (e : v ⬝ᵥ scaled_mul_mem_filtration L ℝ *ᵥ affine_map_intertwines L y *ᵥ v = 0) : v = 0 := by_contra fun h0 => by
  have := hy.2.dotProduct_mulVec_pos h0
  rw [star_trivial, neg_mulVec, ← mulVec_mulVec, dotProduct_neg] at this
  exact this.ne' (neg_eq_zero.2 e)
theorem proj_comp_smul_add (hy : y ∈ homogeneous_system_of_integral_extension L) (W : Submodule ℝ (Fin n → ℝ)) (v : Fin n → ℝ) :
    ∃ w ∈ W, ∀ u ∈ W, u ⬝ᵥ scaled_mul_mem_filtration L ℝ *ᵥ affine_map_intertwines L y *ᵥ (v - w) = 0 := by
  let B : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ := (Matrix.toLinearMap₂' ℝ (scaled_mul_mem_filtration L ℝ * affine_map_intertwines L y)).flip
  have hB : ∀ w u, B w u = u ⬝ᵥ scaled_mul_mem_filtration L ℝ *ᵥ affine_map_intertwines L y *ᵥ w := fun w u => by
    rw [mulVec_mulVec]; exact Matrix.toLinearMap₂'_apply' (scaled_mul_mem_filtration L ℝ * affine_map_intertwines L y) u w
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := B.domRestrict₁₂ W W)
    Subspace.dual_finrank_eq.symm).1 ((injective_iff_map_eq_zero _).2 fun w hw =>
      Subtype.ext (paired_representation_bounds_transport hy ((hB _ _).symm.trans (LinearMap.congr_fun hw w)))) ((B v).domRestrict W)
  exact ⟨w, w.2, fun u hu => by
    rw [← hB, map_sub, LinearMap.sub_apply, sub_eq_zero]; exact (LinearMap.congr_fun hw ⟨u, hu⟩).symm⟩
theorem affine_matrix_involutive (hy : y ∈ homogeneous_system_of_integral_extension L) (v : Fin n → ℝ) : affine_map_intertwines L y *ᵥ affine_map_intertwines L y *ᵥ v = v := by
  rw [mulVec_mulVec, intertwiner_mul_self hy.1, one_mulVec]
theorem ad_anticommutes_with_scaled_form (hy : y ∈ homogeneous_system_of_integral_extension L) (e : affine_map_intertwines L y *ᵥ h = -h) :
    (ad L ℝ h)ᵀ * -(scaled_mul_mem_filtration L ℝ * affine_map_intertwines L y) = -(scaled_mul_mem_filtration L ℝ * affine_map_intertwines L y) * ad L ℝ h := by
  rw [mul_neg, neg_mul, ← mul_assoc, transpose_ad_mul_eq_neg_mul_ad, mul_assoc (scaled_mul_mem_filtration L ℝ) (affine_map_intertwines L y), parabolic_lie_automorphism_affine hy.1 h, e, ad_neg_2]
  simp only [neg_mul, mul_neg, mul_assoc]
theorem intertwiner_maps_neg_weight (hy : y ∈ homogeneous_system_of_integral_extension L) (e : affine_map_intertwines L y *ᵥ h = -h) (wed_100 : v ∈ DifferentialHeightData L h a) : affine_map_intertwines L y *ᵥ v ∈ DifferentialHeightData L h (-a) := by
  have := (parabolic_lie_automorphism_affine hy.1).exists_integral_commutator_expansion h v
  rw [fixed_or_fixed_iff_ad_eigenvalue.1 wed_100, e, ad_neg_2, neg_mulVec, mulVec_smul] at this
  rw [fixed_or_fixed_iff_ad_eigenvalue, neg_smul, this, neg_neg]

theorem exp_neg_ad_mul_intertwiner (hy : y ∈ homogeneous_system_of_integral_extension L) (e : affine_map_intertwines L y *ᵥ v = -v) : affine_map_intertwines L y * exp (-ad L ℝ v) * affine_map_intertwines L y = exp (ad L ℝ v) := by
  have h2 := intertwiner_mul_self hy.1
  have := Matrix.exp_conj (affine_map_intertwines L y) (-ad L ℝ v) (IsUnit.of_mul_eq_one _ h2)
  rw [inv_eq_right_inv h2] at this
  rw [← this, ← ad_neg_2, ← (parabolic_lie_automorphism_affine hy.1).adjoint_matrix_eq h2, mulVec_neg, e, neg_neg]

variable (L) in
structure IndicatorDecomposition (x h : Fin n → ℝ) : Prop where
  mem : x ∈ homogeneous_system_of_integral_extension L
  p : affine_map_intertwines L x *ᵥ h = -h
  exi_200 : ad L ℝ h ^ 3 *ᵥ x = ad L ℝ h *ᵥ x
  differential_bound_of_chart_power : ad L ℝ h * (ad L ℝ h ^ 2 - 1) * ((4 : ℝ) • ad L ℝ h ^ 2 - 1) = 0
variable (L) in
def adjoint_conjugate_bracket_coordinates (h : Fin n → ℝ) : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ {w | ∃ u ∈ DifferentialHeightData L h 1, ∃ z, w = ad L ℝ u *ᵥ z}
namespace IndicatorDecomposition
variable (t : IndicatorDecomposition L x h)
include t
theorem up (wed_100 : v ∈ DifferentialHeightData L h a) (ha : 0 < a) : v = 0 ∨ a = 1 ∨ a = 2⁻¹ := by
  have h1 := congrArg (· *ᵥ v) t.differential_bound_of_chart_power
  have h2 : (a * (a + 1) * (2 * a + 1) * ((a - 1) * (2 * a - 1))) • v = 0 := by
    simp only [← mulVec_mulVec, sub_mulVec, smul_mulVec, sq, one_mulVec, fixed_or_fixed_iff_ad_eigenvalue.1 wed_100, mulVec_smul, mulVec_sub,
      zero_mulVec] at h1
    rw [← h1]
    module
  rcases smul_eq_zero.1 h2 with h3 | h3
  · exact Or.inr ((mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left (by positivity))).imp (fun h => by linarith)
      fun h => by linarith)
  · exact Or.inl h3
theorem exi_138 (wed_100 : v ∈ DifferentialHeightData L h a) (ha : 1 < a) : v = 0 :=
  (t.up wed_100 (by linarith)).resolve_right (by rintro (h | h) <;> linarith)
theorem mem_sup_of_positive_height (wed_100 : v ∈ DifferentialHeightData L h a) (ha : 0 < a) : v ∈ DifferentialHeightData L h 1 ⊔ DifferentialHeightData L h 2⁻¹ := by
  rcases t.up wed_100 ha with rfl | rfl | rfl
  exacts [zero_mem _, Submodule.mem_sup_left wed_100, Submodule.mem_sup_right wed_100]
theorem sq_le_sum_norm_pow_sq : ad L ℝ x *ᵥ ad L ℝ h *ᵥ x = h := by
  have := t.p
  rw [affine_map_intertwines, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, ad_mul_vec_eq_neg_swap x h, mulVec_neg] at this
  linear_combination (norm := module) (-2⁻¹ : ℝ) • this
theorem commute_or_bounded_common_multiple : ∃ p ∈ DifferentialHeightData L h 1, ∃ m ∈ DifferentialHeightData L h (-1), ad L ℝ h *ᵥ x = p + m ∧ h = (2 : ℝ) • ad L ℝ p *ᵥ m := by
  have h1 := t.exi_200
  have h2 := t.sq_le_sum_norm_pow_sq
  rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at h1
  set r := ad L ℝ h *ᵥ x with hr
  have hp : (2⁻¹ : ℝ) • (r + ad L ℝ h *ᵥ r) ∈ DifferentialHeightData L h 1 := by
    rw [fixed_or_fixed_iff_ad_eigenvalue, mulVec_smul, mulVec_add, h1]; module
  have hm : (2⁻¹ : ℝ) • (r - ad L ℝ h *ᵥ r) ∈ DifferentialHeightData L h (-1) := by
    rw [fixed_or_fixed_iff_ad_eigenvalue, mulVec_smul, mulVec_sub, h1]; module
  refine ⟨_, hp, _, hm, by module, ?_⟩
  have h3 := exists_section_derivative_matrix (L := L) h x r
  rw [h2, ← hr, ad_mul_vec_self_1, ad_mul_vec_self_1, zero_add] at h3
  have h4 := exists_section_derivative_matrix (L := L) h x (ad L ℝ h *ᵥ r)
  rw [← h3, mulVec_zero, h1, h2, ← hr] at h4
  simp only [ad_smul_of_comm_ring, ad_add_3, smul_mulVec, add_mulVec, mulVec_smul, mulVec_sub, ad_mul_vec_self_1, ad_mul_vec_eq_neg_swap (ad L ℝ h *ᵥ r) r]
  linear_combination (norm := module) (-1 : ℝ) • h4
theorem mat_110 (wed_100 : v ∈ DifferentialHeightData L h 2⁻¹) : v ∈ adjoint_conjugate_bracket_coordinates L h := by
  obtain ⟨p, hp, m, hm, -, e⟩ := t.commute_or_bounded_common_multiple
  have h1 := exists_section_derivative_matrix (L := L) p m v
  have h2 := fixed_or_fixed_iff_ad_eigenvalue.1 wed_100
  rw [t.exi_138 (mul_vec_mem_of_weight_add hp wed_100) (by norm_num), mulVec_zero, add_zero] at h1
  rw [e, ad_smul_of_comm_ring, smul_mulVec, ← h1] at h2
  exact (Submodule.smul_mem_iff _ (by norm_num : (2⁻¹ : ℝ) ≠ 0)).1
    (h2 ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, hp, _, rfl⟩))
theorem isi_100 (hy : y ∈ homogeneous_system_of_integral_extension L) (e : ad L ℝ h *ᵥ affine_map_intertwines L y *ᵥ h = 0) : affine_map_intertwines L y *ᵥ h = -h := by
  obtain ⟨c⟩ := auxiliary_hypotheses_of_self_adjoint t.mem.2 (ad_anticommutes_with_scaled_form t.mem t.p)
  refine ad_injective_1 hy ((c.ext' fun a _ v wed_100 => ?_).trans (ad_neg_2 h).symm)
  rw [neg_mulVec, wed_100, ← add_eq_zero_iff_eq_neg]
  have h1 : ad L ℝ (affine_map_intertwines L y *ᵥ h) *ᵥ v + a • v ∈ DifferentialHeightData L h a := add_mem
    (by simpa using mul_vec_mem_of_weight_add (fixed_or_fixed_iff_ad_eigenvalue.2 (e.trans (zero_smul ℝ _).symm)) (fixed_or_fixed_iff_ad_eigenvalue.2 wed_100)) (Submodule.smul_mem _ _ (fixed_or_fixed_iff_ad_eigenvalue.2 wed_100))
  refine paired_representation_bounds_transport hy ?_
  have h2 := ad_skew_adjoint (L := L) h (ad L ℝ (affine_map_intertwines L y *ᵥ h) *ᵥ v + a • v) (affine_map_intertwines L y *ᵥ v)
  rw [fixed_or_fixed_iff_ad_eigenvalue.1 h1, smul_dotProduct] at h2
  rw [mulVec_add, (parabolic_lie_automorphism_affine hy.1).exists_integral_commutator_expansion, affine_matrix_involutive hy, mulVec_smul, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, h2,
    add_neg_cancel]
theorem eventually_analytic_orbit_relation (hy : y ∈ prime_quotient_substitution_relations L x) : ∃ b ∈ adjoint_conjugate_bracket_coordinates L h, ∃ a ∈ adjoint_conjugate_bracket_coordinates L h, ∃ y' ∈ prime_quotient_substitution_relations L x, affine_map_intertwines L y' *ᵥ h = -h ∧
    y = exp (ad L ℝ b) *ᵥ exp (ad L ℝ a) *ᵥ y' := by
  have hy0 : y ∈ homogeneous_system_of_integral_extension L := connectedComponentIn_subset _ _ hy
  obtain ⟨c⟩ := auxiliary_hypotheses_of_self_adjoint t.mem.2 (ad_anticommutes_with_scaled_form t.mem t.p)
  obtain ⟨_, hw, hk⟩ := proj_comp_smul_add hy0 (DifferentialHeightData L h 1 ⊔ DifferentialHeightData L h 2⁻¹) h
  obtain ⟨b, hb, a, ha, rfl⟩ := Submodule.mem_sup.1 hw
  set k := affine_map_intertwines L y *ᵥ (h - (b + a)) with hk'
  have h1 : ∀ s, s < 0 → c.E s *ᵥ k = 0 := fun s hs => paired_representation_bounds_transport t.mem (by
    have h2 := intertwiner_maps_neg_weight t.mem t.p (fixed_or_fixed_iff_ad_eigenvalue.2 (c.mul_vec_projection_eq_smul s k))
    have h3 := hk _ (t.mem_sup_of_positive_height h2 (neg_pos.2 hs))
    rw [← c.sum_mul_vec_eq_self k, mulVec_sum (scaled_mul_mem_filtration L ℝ), dotProduct_sum, c.sum_mul_vec_eq_self, Finset.sum_eq_single s
      (fun s' _ e => pairing_eq_zero_of_weights h2 (fixed_or_fixed_iff_ad_eigenvalue.2 (c.mul_vec_projection_eq_smul s' k)) fun h => e (by linarith))
      fun e => by rw [c.eq_zero_of_not_mem_support e, zero_mulVec, mulVec_zero (scaled_mul_mem_filtration L ℝ), dotProduct_zero]] at h3
    rwa [scaled_pairing_comm])
  have h2 : ad L ℝ (h - (b + a)) *ᵥ k ∈ DifferentialHeightData L h 1 ⊔ DifferentialHeightData L h 2⁻¹ := by
    rw [← c.sum_mul_vec_eq_self k, mulVec_sum]
    refine sum_mem fun s _ => ?_
    have h3 := fixed_or_fixed_iff_ad_eigenvalue.2 (c.mul_vec_projection_eq_smul s k)
    rcases lt_or_ge s 0 with hs | hs
    · rw [h1 s hs, mulVec_zero]
      exact zero_mem _
    rw [ad_sub_1, ad_add_3, sub_mulVec, add_mulVec, c.mul_vec_projection_eq_smul]
    refine sub_mem ?_ (add_mem (t.mem_sup_of_positive_height (mul_vec_mem_of_weight_add hb h3) (by linarith)) (t.mem_sup_of_positive_height (mul_vec_mem_of_weight_add ha h3) (by linarith)))
    rcases hs.eq_or_lt with rfl | hs
    exacts [by rw [zero_smul]; exact zero_mem _, Submodule.smul_mem _ _ (t.mem_sup_of_positive_height h3 hs)]
  have h3 : ad L ℝ (h - (b + a)) *ᵥ k = 0 := paired_representation_bounds_transport hy0 (by
    rw [(parabolic_lie_automorphism_affine hy0.1).exists_integral_commutator_expansion, ← hk', show affine_map_intertwines L y *ᵥ k = _ from affine_matrix_involutive hy0 _, ad_mul_vec_eq_neg_swap k]
    obtain ⟨p, hp, q, hq, e⟩ := Submodule.mem_sup.1 h2
    rw [← e]
    simp only [mulVec_neg, dotProduct_neg, mulVec_add, add_dotProduct, dotProduct_add, pairing_eq_zero_of_weights hp hp (by norm_num),
      pairing_eq_zero_of_weights hp hq (by norm_num), pairing_eq_zero_of_weights hq hp (by norm_num), pairing_eq_zero_of_weights hq hq (by norm_num), add_zero, neg_zero])
  have e1 : ad L ℝ ((2 : ℝ) • a) *ᵥ h = -a := by rw [ad_mul_vec_eq_neg_swap, mulVec_smul, fixed_or_fixed_iff_ad_eigenvalue.1 ha]; module
  have e2 : ad L ℝ b *ᵥ (h + -a) = -b := by
    rw [mulVec_add, mulVec_neg, t.exi_138 (mul_vec_mem_of_weight_add hb ha) (by norm_num), ad_mul_vec_eq_neg_swap, fixed_or_fixed_iff_ad_eigenvalue.1 hb]; module
  have spe_100 : (exp (ad L ℝ b) * exp (ad L ℝ ((2 : ℝ) • a))) *ᵥ h = h - (b + a) := by
    rw [← mulVec_mulVec, family_count_of_projector_bound (v := h) (by rw [e1, mulVec_neg, ad_smul_of_comm_ring, smul_mulVec, ad_mul_vec_self_1]; simp), e1,
      family_count_of_projector_bound (by rw [e2, mulVec_neg, ad_mul_vec_self_1, neg_zero]), e2]
    abel
  have hν := (map_exp_ad_eq_conj (L := L) b).mul (map_exp_ad_eq_conj ((2 : ℝ) • a))
  have finite_prime_condition_of_max_valuation_diff : exp (ad L ℝ b) * exp (ad L ℝ ((2 : ℝ) • a)) * (exp (ad L ℝ (-((2 : ℝ) • a))) * exp (ad L ℝ (-b))) = 1 := by
    rw [ad_neg_2, ad_neg_2, mul_assoc, ← mul_assoc (exp (ad L ℝ ((2 : ℝ) • a))), exp_mul_exp_neg, one_mul, exp_mul_exp_neg]
  have hy' := exp_ad_mem (-((2 : ℝ) • a)) (exp_ad_mem (-b) hy)
  have hy1 := connectedComponentIn_subset _ _ hy'
  refine ⟨b, Submodule.subset_span ⟨b, hb, -h, by rw [mulVec_neg, ad_mul_vec_eq_neg_swap, fixed_or_fixed_iff_ad_eigenvalue.1 hb]; module⟩, _,
    Submodule.smul_mem _ 2 (t.mat_110 ha), _, hy', t.isi_100 hy1 ?_, by simp only [mulVec_mulVec, ← mul_assoc] at finite_prime_condition_of_max_valuation_diff ⊢; rw [finite_prime_condition_of_max_valuation_diff, one_mulVec]⟩
  have integral_polynomial_hypothesis_of_aux_conditions := mul_eq_one_comm.1 finite_prime_condition_of_max_valuation_diff
  have eval_zero_combination_eq_sq := (hν.exi_104 finite_prime_condition_of_max_valuation_diff).exists_integral_commutator_expansion (h - (b + a)) k
  rw [h3, mulVec_zero, ← spe_100, mulVec_mulVec h, integral_polynomial_hypothesis_of_aux_conditions, one_mulVec] at eval_zero_combination_eq_sq
  rw [mulVec_mulVec y, (hν.exi_104 finite_prime_condition_of_max_valuation_diff).affine_map_intertwines integral_polynomial_hypothesis_of_aux_conditions, ← mulVec_mulVec h, ← mulVec_mulVec, spe_100, ← hk', ← eval_zero_combination_eq_sq]
theorem exists_adjoint_orbit_coordinates (hc : ∀ y ∈ prime_quotient_substitution_relations L x, ∃ Y, affine_map_intertwines L x *ᵥ Y = -Y ∧ y = exp (ad L ℝ Y) *ᵥ x) (hy : y ∈ prime_quotient_substitution_relations L x) :
    ∃ b ∈ adjoint_conjugate_bracket_coordinates L h, ∃ a ∈ adjoint_conjugate_bracket_coordinates L h, ∃ l ∈ adjoint_conjugate_bracket_coordinates L h, ∃ Y, affine_map_intertwines L x *ᵥ Y = -Y ∧ (∀ u ∈ DifferentialHeightData L h 1, ad L ℝ Y *ᵥ u = 0) ∧
      ad L ℝ Y *ᵥ h = 0 ∧ ad L ℝ Y *ᵥ ad L ℝ h *ᵥ x = 0 ∧
      y = (exp (ad L ℝ b) * exp (ad L ℝ a) * exp (ad L ℝ l) * exp (ad L ℝ Y)) *ᵥ x := by
  obtain ⟨b, hb, a, ha, y', hy', e, rfl⟩ := t.eventually_analytic_orbit_relation hy
  obtain ⟨Z, int_109, rfl⟩ := hc y' hy'
  have hθ := parabolic_lie_automorphism_affine t.mem.1
  have h_loc_6551 := intertwiner_mul_self t.mem.1
  have h1 := exp_neg_ad_mul_intertwiner t.mem int_109
  have h2 : Z ∈ DifferentialHeightData L h 0 := by
    have h3 := mul_vec_eq_zero_of_exp_fixed t.mem.2 (x := ad L ℝ (Z + Z)) (v := h) (ad_anticommutes_with_scaled_form t.mem (by rw [mulVec_add, int_109, neg_add])) (by
      rw [ad_add_3, Matrix.exp_add_of_commute _ _ (Commute.refl _)]
      nth_rw 2 [← h1]
      rw [← mul_assoc, ← mul_assoc, ← (map_exp_ad_eq_conj Z).affine_map_intertwines (exp_mul_exp_neg _), ← mulVec_mulVec, t.p, mulVec_neg, e, neg_neg])
    rw [ad_mul_vec_eq_neg_swap, mulVec_add] at h3
    rw [fixed_or_fixed_iff_ad_eigenvalue]
    linear_combination (norm := module) (-2⁻¹ : ℝ) • h3
  let 𝔩 := Submodule.span ℝ {w | ∃ u ∈ DifferentialHeightData L h 1, ∃ z ∈ DifferentialHeightData L h 1, w = ad L ℝ u *ᵥ affine_map_intertwines L x *ᵥ z}
  have l1 : 𝔩 ≤ 𝔩.comap (affine_map_intertwines L x).mulVecLin ⊓ (DifferentialHeightData L h 0 ⊓ adjoint_conjugate_bracket_coordinates L h) := Submodule.span_le.2 (by
    rintro _ ⟨u, hu, z, hz, rfl⟩
    refine ⟨?_, by simpa using mul_vec_mem_of_weight_add hu (intertwiner_maps_neg_weight t.mem t.p hz), Submodule.subset_span ⟨u, hu, _, rfl⟩⟩
    show affine_map_intertwines L x *ᵥ _ ∈ 𝔩
    rw [hθ.exists_integral_commutator_expansion, affine_matrix_involutive t.mem, ad_mul_vec_eq_neg_swap]
    exact neg_mem (Submodule.subset_span ⟨z, hz, u, hu, rfl⟩))
  obtain ⟨l, hl, h3⟩ := proj_comp_smul_add t.mem 𝔩 Z
  have h_loc_6316 : ∀ u v, (affine_map_intertwines L x *ᵥ u) ⬝ᵥ scaled_mul_mem_filtration L ℝ *ᵥ affine_map_intertwines L x *ᵥ v = u ⬝ᵥ scaled_mul_mem_filtration L ℝ *ᵥ v := fun u v => by
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hθ.scaled_mul_mem_filtration h_loc_6551]
  have h4 : ∀ u ∈ 𝔩, u ⬝ᵥ scaled_mul_mem_filtration L ℝ *ᵥ (Z - l) = 0 := fun u hu => (h_loc_6316 _ _).symm.trans (h3 _ (l1 hu).1)
  have h5 : affine_map_intertwines L x *ᵥ (Z - l) = -(Z - l) := eq_neg_of_add_eq_zero_left (paired_representation_bounds_transport t.mem (by
    have hm : affine_map_intertwines L x *ᵥ (Z - l) + (Z - l) ∈ 𝔩 := by
      rw [mulVec_sub, int_109, show -Z - affine_map_intertwines L x *ᵥ l + (Z - l) = -(affine_map_intertwines L x *ᵥ l + l) by abel]
      exact neg_mem (add_mem (l1 hl).1 hl)
    rw [mulVec_add, affine_matrix_involutive t.mem, mulVec_add, dotProduct_add, h4 _ hm, h3 _ hm, add_zero]))
  have abv_100 : ∀ u ∈ DifferentialHeightData L h 1, ad L ℝ (Z - l) *ᵥ u = 0 := fun u hu => paired_representation_bounds_transport t.mem (by
    have h7 := h4 _ (Submodule.subset_span ⟨u, hu, _, zero_add (1 : ℝ) ▸ mul_vec_mem_of_weight_add (sub_mem h2 (l1 hl).2.1) hu, rfl⟩)
    rw [ad_skew_adjoint, scaled_pairing_comm, ad_mul_vec_eq_neg_swap u, neg_dotProduct, neg_neg] at h7
    exact h7)
  have h7 : ∀ u ∈ DifferentialHeightData L h 1, ad L ℝ (Z - l) *ᵥ affine_map_intertwines L x *ᵥ u = 0 := fun u hu => by
    have := hθ.exists_integral_commutator_expansion (Z - l) u
    rwa [abv_100 u hu, mulVec_zero, h5, ad_neg_2, neg_mulVec, eq_comm, neg_eq_zero] at this
  have h_loc_9582 : ad L ℝ (Z - l) *ᵥ l = 0 := Submodule.span_le (p := LinearMap.ker (ad L ℝ (Z - l)).mulVecLin) |>.2 (by
    rintro _ ⟨u, hu, z, hz, rfl⟩
    show ad L ℝ (Z - l) *ᵥ _ = 0
    rw [exists_section_derivative_matrix, abv_100 u hu, h7 z hz, ad_zero_2, zero_mulVec, mulVec_zero, add_zero]) hl
  obtain ⟨p, hp, m, hm, e1, -⟩ := t.commute_or_bounded_common_multiple
  refine ⟨b, hb, a, ha, l, (l1 hl).2.2, Z - l, h5, abv_100, ?_, ?_, ?_⟩
  · rw [ad_mul_vec_eq_neg_swap, fixed_or_fixed_iff_ad_eigenvalue.1 (sub_mem h2 (l1 hl).2.1), zero_smul, neg_zero]
  · rw [e1, mulVec_add, abv_100 p hp, ← affine_matrix_involutive t.mem m, h7 _ (neg_neg (1 : ℝ) ▸ intertwiner_maps_neg_weight t.mem t.p hm), add_zero]
  · rw [mul_assoc _ (exp (ad L ℝ l)), ← Matrix.exp_add_of_commute _ _
      (sub_eq_zero.1 ((ad_mul_vec_eq_commutator (Z - l) l).symm.trans (by rw [h_loc_9582, ad_zero_2]))).symm, ← ad_add_3, add_sub_cancel, mulVec_mulVec,
      mulVec_mulVec]
end IndicatorDecomposition

end finite_scale_index.analytic_on_complex_ball.G
