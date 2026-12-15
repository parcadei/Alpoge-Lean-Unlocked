import P.HomogeneousSumEqModIffAevalEq_M31669

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.L
open Matrix Finset
open NormedSpace (exp)
variable {n : ℕ} {L : IntegralLieBracket n} {y y' z Y Y' b v : Fin n → ℝ} {m μ : ℝ} {ι : Type} [Fintype ι] {e : ι → Fin n → ℝ}

variable (L) in
def finite_place_sum (y : Fin n → ℝ) (e : ι → Fin n → ℝ) (τ : ι → ℝ) : Fin n → ℝ := ∑ i, τ i • siegel_lattice_integrality L y (e i)
variable (L) in
def frame_residual (y : Fin n → ℝ) (e : ι → Fin n → ℝ) : Fin n → ℝ := y - ∑ j, (e j + affine_map_intertwines L y *ᵥ e j)
theorem CommutingAdjointFamily_1.box_divisibility_of_separation (o : CommutingAdjointFamily_1 L y e) (i : ι) : ad L ℝ (siegel_lattice_integrality L y (e i)) *ᵥ e i = e i := by
  rw [siegel_lattice_integrality, ad_smul_of_comm_ring, smul_mulVec, o.sl2]; module
theorem CommutingAdjointFamily_1.is_term_grouped_coefficients (o : CommutingAdjointFamily_1 L y e) {i j : ι} (d : i ≠ j) : ad L ℝ (siegel_lattice_integrality L y (e i)) *ᵥ e j = 0 := by
  rw [siegel_lattice_integrality, ad_smul_of_comm_ring, smul_mulVec, ad_mul_vec_eq_commutator, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, (o.adjoint_commutator_estimate i j).1, ad_mul_vec_eq_neg_swap _ (e j),
    (o.adjoint_commutator_estimate j i).2 d.symm]
  simp
theorem CommutingAdjointFamily_1.weighted_transform_of_iteration (o : CommutingAdjointFamily_1 L y e) (τ : ι → ℝ) (j : ι) : ad L ℝ (finite_place_sum L y e τ) *ᵥ e j = τ j • e j := by
  rw [finite_place_sum, ad_sum_1, sum_mulVec, sum_eq_single j (fun i _ d => by rw [ad_smul_of_comm_ring, smul_mulVec, o.is_term_grouped_coefficients d, smul_zero]) (by simp), ad_smul_of_comm_ring,
    smul_mulVec, o.box_divisibility_of_separation]
variable (h : y ∈ homogeneous_system_of_integral_extension L)
include h
theorem finite_place_sum_mem (τ : ι → ℝ) : subset_polynomial L y (finite_place_sum L y e τ) := by
  rw [subset_polynomial, finite_place_sum, mulVec_sum, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by rw [mulVec_smul, subset_polynomial_of_lattice_integrality h, smul_neg]
theorem matrix_mul_frame_residual : affine_map_intertwines L y *ᵥ frame_residual L y e = frame_residual L y e := by
  simp only [frame_residual, mulVec_sub, affine_matrix_mul_vec_self, mulVec_sum, mulVec_add, hom_200 h, add_comm]
namespace CommutingAdjointFamily_1
variable (o : CommutingAdjointFamily_1 L y e) (τ : ι → ℝ)
include o
theorem weighted_product_bound (j : ι) : ad L ℝ (finite_place_sum L y e τ) *ᵥ affine_map_intertwines L y *ᵥ e j = -τ j • affine_map_intertwines L y *ᵥ e j := (finite_place_sum_mem h τ).isolate_weight_component h (o.weighted_transform_of_iteration τ j)
theorem weighted_growth_inequality (i : ι) : ad L ℝ (frame_residual L y e) *ᵥ affine_map_intertwines L y *ᵥ e i = 0 := by
  rw [← matrix_mul_frame_residual h, ← (parabolic_lie_automorphism_affine h.1).exists_integral_commutator_expansion, show ad L ℝ (frame_residual L y e) *ᵥ e i = 0 from o.com_108 i, mulVec_zero]
theorem lie_residual_commutes : ad L ℝ (finite_place_sum L y e τ) *ᵥ frame_residual L y e = (0 : ℝ) • frame_residual L y e := by
  rw [ad_mul_vec_eq_neg_swap, finite_place_sum, mulVec_sum, sum_eq_zero, neg_zero, zero_smul]
  intro i _
  rw [siegel_lattice_integrality, mulVec_smul, mulVec_smul, exists_section_derivative_matrix, o.weighted_growth_inequality h, show ad L ℝ (frame_residual L y e) *ᵥ e i = 0 from o.com_108 i, ad_zero_2]
  simp
theorem transfer_derivation_bounds (τ' : ι → ℝ) : ad L ℝ (finite_place_sum L y e τ) *ᵥ finite_place_sum L y e τ' = 0 := by
  nth_rw 2 [finite_place_sum]
  rw [mulVec_sum]
  exact sum_eq_zero fun i _ => by rw [siegel_lattice_integrality, mulVec_smul, mulVec_smul, adjoint_bracket_weight_add (o.weighted_transform_of_iteration τ i) (o.weighted_product_bound h τ i)]; simp
theorem cont_diff_at_complex_linear_apply (c : AuxiliaryHypotheses (finite_type_of_open_fiber_point L y) (ad L ℝ (finite_place_sum L y e τ))) (f : ℝ → ℝ) :
    c.F f *ᵥ y = f 0 • frame_residual L y e + ∑ i, (f (τ i) • e i + f (-τ i) • affine_map_intertwines L y *ᵥ e i) := by
  rw [← c.cont_diff_at_complex_linear_apply (o.lie_residual_commutes h τ), frame_residual, mulVec_sub, mulVec_sum]
  simp only [mulVec_add, c.cont_diff_at_complex_linear_apply (o.weighted_transform_of_iteration τ _), c.cont_diff_at_complex_linear_apply (o.weighted_product_bound h τ _), sub_add_cancel]
theorem le (z : 0 ≤ μ) (t : ∀ i, |τ i| ≤ μ) (k : ad L ℝ (finite_place_sum L y e τ) *ᵥ v = m • v) (d : v ≠ 0) : m ≤ μ :=
  (finite_place_sum_mem h τ).le h z (Set.mem_of_eq_of_mem (sub_add_cancel y _).symm (add_mem
    (Submodule.subset_span ⟨0, neg_nonpos.2 z, o.lie_residual_commutes h τ⟩) (sum_mem fun i _ => add_mem
      (Submodule.subset_span ⟨_, (abs_le.1 (t i)).1, o.weighted_transform_of_iteration τ i⟩)
      (Submodule.subset_span ⟨_, neg_le_neg (abs_le.1 (t i)).2, o.weighted_product_bound h τ i⟩)))) k d
theorem finrank_le_sum_local_contributions (z : 0 ≤ μ) (t : ∀ i, |τ i| ≤ μ) (k : ad L ℝ (finite_place_sum L y e τ) *ᵥ v = m • v) (d : v ≠ 0) : -m ≤ μ :=
  o.le h τ z t ((finite_place_sum_mem h τ).isolate_weight_component h k) fun q => d (by rw [← hom_200 h v, q, mulVec_zero])
theorem nil' (t : ∀ i, |τ i| ≤ 1) (k : ad L ℝ (finite_place_sum L y e τ) *ᵥ v = (1 : ℝ) • v) : ad L ℝ v ^ 3 = 0 := by
  obtain ⟨c⟩ := auxiliary_hypotheses_of_self_adjoint (fiber_matrix_pos_def h) ((finite_place_sum_mem (e := e) h τ).sym h)
  refine c.ext' fun a _ u q => by_contra fun d => ?_
  rw [zero_mulVec, pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at d
  linarith [o.le h τ zero_le_one t (adjoint_bracket_weight_add k (adjoint_bracket_weight_add k (adjoint_bracket_weight_add k q))) d,
    o.finrank_le_sum_local_contributions h τ zero_le_one t q fun w => d (by simp only [w, mulVec_zero])]
theorem aeval_zero_of_universal_vanishing (s t : Finset ι) (d : Disjoint s t) : ad L ℝ (∑ i ∈ s, e i + ∑ i ∈ t, affine_map_intertwines L y *ᵥ e i) ^ 3 = 0 := by
  classical
  refine o.nil' h (fun i => if i ∈ s then 1 else -1) (fun i => by split_ifs <;> simp) ?_
  rw [mulVec_add, mulVec_sum, mulVec_sum, one_smul]
  exact congrArg₂ (· + ·) (sum_congr rfl fun i a => by rw [o.weighted_transform_of_iteration, if_pos a, one_smul])
    (sum_congr rfl fun i a => by rw [o.weighted_product_bound h, if_neg (disjoint_right.1 d a), neg_neg, one_smul])
theorem pos_def_mul_one_sub_ad (t : ∀ i, |τ i| < 1) : (finite_type_of_open_fiber_point L y * (1 - ad L ℝ (finite_place_sum L y e τ))).PosDef := by
  obtain ⟨c⟩ := auxiliary_hypotheses_of_self_adjoint (fiber_matrix_pos_def h) ((finite_place_sum_mem (e := e) h τ).sym h)
  have := c.pos (1 - id) fun a q => by
    obtain ⟨v, d, k⟩ := c.isolate_weight_component a q
    exact sub_pos.2 ((o.le h τ (norm_nonneg τ) (norm_le_pi_norm τ) k d).trans_lt ((pi_norm_lt_iff one_pos).2 t))
  rwa [map_sub, map_one, c.id] at this
end CommutingAdjointFamily_1
omit h in
theorem exp_ad_and_neg_eq {Q : Matrix (Fin n) (Fin n) ℝ} (c : AuxiliaryHypotheses Q (ad L ℝ Y)) :
    exp (ad L ℝ Y) = c.F Real.exp ∧ exp (-ad L ℝ Y) = c.F (Real.exp ∘ Neg.neg) :=
  ⟨(congrArg exp c.id.symm).trans (c.exp id), (congrArg exp (by rw [map_neg, c.id])).trans (c.exp (-id))⟩
omit h in
theorem exp_neg_mul_exp (A : Matrix (Fin n) (Fin n) ℝ) : exp A * exp (-A) = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_right, add_neg_cancel, NormedSpace.exp_zero]
theorem CommutingAdjointFamily_1.addition_formula_derivatives (o : CommutingAdjointFamily_1 L y e) (τ l : ι → ℝ) (t : ∀ i, (1 - τ i) * Real.exp (l i) = 1 + τ i) :
    (1 - ad L ℝ (finite_place_sum L y e τ)) *ᵥ exp (ad L ℝ (finite_place_sum L y e l)) *ᵥ y = (1 + ad L ℝ (finite_place_sum L y e τ)) *ᵥ y := by
  obtain ⟨c⟩ := auxiliary_hypotheses_of_self_adjoint (fiber_matrix_pos_def h) ((finite_place_sum_mem (e := e) h l).sym h)
  have := o.cont_diff_at_complex_linear_apply h l c 1
  rw [map_one, one_mulVec] at this
  rw [(exp_ad_and_neg_eq c).1, o.cont_diff_at_complex_linear_apply h, congrArg (1 + ad L ℝ (finite_place_sum L y e τ)).mulVec this]
  simp only [sub_mulVec, add_mulVec, one_mulVec, mulVec_add, mulVec_sum, mulVec_smul, o.weighted_transform_of_iteration, o.weighted_product_bound h, o.lie_residual_commutes h, Real.exp_zero,
    Pi.one_apply, one_smul, zero_smul, add_zero, sub_zero]
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  have k : (1 + τ i) * Real.exp (-l i) = 1 - τ i := by rw [← t, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  linear_combination (norm := module) t i • e i + k • affine_map_intertwines L y *ᵥ e i
theorem subset_polynomial.ex (p : subset_polynomial L y Y) : SurjectiveParabolicLieEndomorphism L (exp (ad L ℝ Y)) ∧ exp (ad L ℝ Y) * affine_map_intertwines L y = affine_map_intertwines L y * exp (-ad L ℝ Y) ∧
    (finite_type_of_open_fiber_point L y * exp (-ad L ℝ Y)).PosDef ∧ ∀ b, ad L ℝ Y *ᵥ b = 0 → exp (ad L ℝ Y) *ᵥ b = b := by
  obtain ⟨c⟩ := auxiliary_hypotheses_of_self_adjoint (fiber_matrix_pos_def h) (p.sym h)
  rw [(exp_ad_and_neg_eq c).1, (exp_ad_and_neg_eq c).2]
  refine ⟨c.algebraic_independent_of_adjoin_eq_top (f := (AddMonoidHom.mulLeft (c.F Real.exp)).comp (matrix_to_derivation_polynomial L ℝ).toAddMonoidHom)
    (g := (AddMonoidHom.mulRight (c.F Real.exp)).comp (matrix_to_derivation_polynomial L ℝ ∘ₗ mulVecLin (c.F Real.exp)).toAddMonoidHom) fun a _ u k => ?_,
    c.exists_ring_maps_with_nilpotent_images c (fun _ _ _ k => p.isolate_weight_component h k) _, c.pos _ fun _ _ => Real.exp_pos _, fun b k => by
      rw [c.cont_diff_at_complex_linear_apply (k.trans (zero_smul ℝ b).symm), Real.exp_zero, one_smul]⟩
  change _ * ad L ℝ u = ad L ℝ (_ *ᵥ u) * _
  rw [c.exists_ring_maps_with_nilpotent_images c (φ := (a + ·)) fun _ _ _ k' => adjoint_bracket_weight_add k k', c.cont_diff_at_complex_linear_apply k, ad_smul_of_comm_ring, smul_mul_assoc, ← mul_smul_comm, ← map_smul]
  exact congrArg _ (c.ext _ _ fun x _ => Real.exp_add a x)
theorem subset_polynomial.exp_adjoint_mem (p : subset_polynomial L y Y) : exp (ad L ℝ Y) *ᵥ y ∈ homogeneous_system_of_integral_extension L := (p.ex h).1.homogeneous_system_of_integral_extension (exp_neg_mul_exp _) h
theorem operator_relations_of_anticommutation (h' : y' ∈ homogeneous_system_of_integral_extension L) : ∃ Y, subset_polynomial L y Y ∧ ∃ z ∈ homogeneous_system_of_integral_extension L, affine_map_intertwines L z = affine_map_intertwines L y ∧ y' = exp (ad L ℝ Y) *ᵥ z := by
  have q : (finite_type_of_open_fiber_point L y * (affine_map_intertwines L y' * affine_map_intertwines L y)).PosDef := by
    have := (fiber_matrix_pos_def h').conjTranspose_mul_mul_same (B := affine_map_intertwines L y) (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ (intertwiner_mul_self h.1)))
    change ((affine_map_intertwines L y)ᵀ * _ * _).PosDef at this
    convert this using 1
    simp only [finite_type_of_open_fiber_point]
    linear_combination (norm := noncomm_ring) transpose_intertwining_identity h * affine_map_intertwines L y' * affine_map_intertwines L y
  obtain ⟨c⟩ := auxiliary_hypotheses_of_self_adjoint (fiber_matrix_pos_def h) (T := affine_map_intertwines L y' * affine_map_intertwines L y) (by
    have : (finite_type_of_open_fiber_point L y * _)ᵀ = _ := q.1
    rwa [transpose_mul, show (finite_type_of_open_fiber_point L y)ᵀ = _ from (fiber_matrix_pos_def h).1] at this)
  have zero_free_polydisc_iff_ring_bifiltration : ∀ a ∈ c.s, 0 < a := fun a m => let ⟨_, d, k⟩ := c.isolate_weight_component a m; eigenvalue_pos_of_pos_def (fiber_matrix_pos_def h) q k d
  let f : ℝ → ℝ := fun x => Real.log x / 2
  obtain ⟨Y, hY⟩ := exists_ad_eq_of_derivation h (δ := c.F f) (c.algebraic_independent_of_adjoin_eq_top (f := (matrix_to_derivation_polynomial L ℝ ∘ₗ mulVecLin (c.F f)).toAddMonoidHom)
    (g := ((LinearMap.mulLeft ℝ (c.F f) - LinearMap.mulRight ℝ (c.F f)) ∘ₗ matrix_to_derivation_polynomial L ℝ).toAddMonoidHom) fun a m u k => by
      change ad L ℝ (_ *ᵥ u) = _ * ad L ℝ u - ad L ℝ u * _
      rw [c.exists_ring_maps_with_nilpotent_images c (φ := (a * ·)) fun _ _ _ k' => by
          rw [((parabolic_lie_automorphism_affine h'.1).mul (parabolic_lie_automorphism_affine h.1)).exists_integral_commutator_expansion, k, k', ad_smul_of_comm_ring, smul_mulVec, mulVec_smul, smul_smul],
        c.cont_diff_at_complex_linear_apply k, ad_smul_of_comm_ring, ← mul_sub, ← map_sub, c.ext _ (f a • 1) fun x w => by
          simp [f, Real.log_mul (zero_free_polydisc_iff_ring_bifiltration a m).ne' (zero_free_polydisc_iff_ring_bifiltration x w).ne', add_div], map_smul, map_one, mul_smul_comm, mul_one])
  have p : subset_polynomial L y Y := ad_injective_1 h (by
    have := c.exists_ring_maps_with_nilpotent_images c (M := affine_map_intertwines L y) (φ := Inv.inv) (fun a m u k => by
      rw [← mulVec_mulVec, hom_200 h, eq_inv_smul_iff₀ (zero_free_polydisc_iff_ring_bifiltration a m).ne', ← mulVec_smul, ← k, ← mulVec_mulVec, hom_200 h']) f
    rw [c.ext (f ∘ Inv.inv) (-f) fun x _ => by simp [f, neg_div], map_neg, hY] at this
    rw [(parabolic_lie_automorphism_affine h.1).adjoint_matrix_eq (intertwiner_mul_self h.1), ad_neg_2, mul_assoc, this, ← mul_assoc, intertwiner_mul_self h.1, one_mul])
  have g : exp (ad L ℝ Y) * exp (ad L ℝ Y) = affine_map_intertwines L y' * affine_map_intertwines L y := by
    rw [← hY, c.exp, ← map_mul]
    exact (c.ext _ id fun x w => (Real.exp_add _ _).symm.trans (by rw [add_halves]; exact Real.exp_log (zero_free_polydisc_iff_ring_bifiltration x w))).trans c.id
  have i := exp_neg_mul_exp (ad L ℝ Y)
  have i' := mul_eq_one_comm.1 i
  refine ⟨Y, p, _, ((p.ex h).1.exi_104 i).homogeneous_system_of_integral_extension i' h', ?_, by rw [mulVec_mulVec, i, one_mulVec]⟩
  rw [((p.ex h).1.exi_104 i).affine_map_intertwines i']
  linear_combination (norm := noncomm_ring) i' * exp (ad L ℝ Y) * affine_map_intertwines L y * exp (ad L ℝ Y) + (p.ex h).2.1 * exp (ad L ℝ Y) +
    affine_map_intertwines L y * i' - exp (-ad L ℝ Y) * g * affine_map_intertwines L y * exp (ad L ℝ Y) - exp (-ad L ℝ Y) * affine_map_intertwines L y' * intertwiner_mul_self h.1 * exp (ad L ℝ Y)
theorem subset_polynomial.sq_le_sum_norm_pow_sq (p : subset_polynomial L y Y) (t : affine_map_intertwines L z = affine_map_intertwines L y) : affine_map_intertwines L y * affine_map_intertwines L (exp (ad L ℝ Y) *ᵥ z) = exp (-ad L ℝ Y) * exp (-ad L ℝ Y) := by
  rw [(p.ex h).1.affine_map_intertwines (exp_neg_mul_exp _), t, (p.ex h).2.1, ← mul_assoc, ← mul_assoc, intertwiner_mul_self h.1, one_mul]
theorem eq_of_common_ad_exp_image (p : subset_polynomial L y Y) (p' : subset_polynomial L y Y') (t : affine_map_intertwines L z = affine_map_intertwines L y) (k : exp (ad L ℝ Y) *ᵥ y = exp (ad L ℝ Y') *ᵥ z) :
    z = y := by
  obtain ⟨c⟩ := auxiliary_hypotheses_of_self_adjoint (fiber_matrix_pos_def h) (p.sym h)
  have s := (p.sq_le_sum_norm_pow_sq h rfl).symm.trans (k ▸ p'.sq_le_sum_norm_pow_sq h t)
  have : exp (-ad L ℝ Y) = exp (-ad L ℝ Y') := c.ext' fun a _ u w => by_contra fun d => by
    have w' := c.cont_diff_at_complex_linear_apply w (Real.exp ∘ Neg.neg)
    rw [← (exp_ad_and_neg_eq c).2] at w'
    refine (eigenvalue_pos_of_pos_def (fiber_matrix_pos_def h) (p'.ex h).2.2.1 (a := -Real.exp (-a)) ?_ (sub_ne_zero.2 d)).not_gt (neg_neg_of_pos (Real.exp_pos _))
    rw [mulVec_sub, mulVec_mulVec u (exp (-ad L ℝ Y')) (exp (-ad L ℝ Y')), ← s, ← mulVec_mulVec, w', mulVec_smul, mulVec_smul, w']
    simp only [Function.comp]
    module
  rw [← one_mulVec z, ← mul_eq_one_comm.1 (exp_neg_mul_exp (ad L ℝ Y')), ← mulVec_mulVec, ← k, ← this, mulVec_mulVec,
    mul_eq_one_comm.1 (exp_neg_mul_exp _), one_mulVec]

end finite_scale_index.L
