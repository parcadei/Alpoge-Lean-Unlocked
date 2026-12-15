import P.RadicalMapMaximalIdealOfReducedFibers_M20961

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField Module w_arith.V w_arith.AllDegreesForm_1 w_arith.RelativeForm_1
open AbcStatement_1 (ht)

namespace has_nonsingular_point
variable {F : Type} [Field F]

theorem valuation_cover_diagonal_ne_zero (hD : absolute_value_comparison_1) {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) F)
    (τ : Fin n ≃ ι) (i : Fin n) : (valuation_cover_of_finite_data M τ).2 i i ≠ 0 := by
  unfold valuation_cover_of_finite_data
  split_ifs with h
  · obtain ⟨Y, B, h_loc_22259⟩ := hD F ι n M τ h
    have hF : matrix_factorization_condition M τ _ _ := Classical.epsilon_spec
      (p := fun p : Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F => matrix_factorization_condition M τ p.1 p.2)
      ⟨(Y, B), h_loc_22259⟩
    intro h0
    have h1 := hF.2.2.1 i
    rw [h0, zero_mul] at h1
    exact h i.succ h1.symm
  · simp

theorem log_valuation_monomial_quotient (w : AbsoluteValue F ℝ) {X P u v : F} (hX : X ≠ 0) (hP : P ≠ 0) (hu : u ≠ 0)
    (wed_100 : v ≠ 0) (D N p q : ℕ) :
    Real.log (w (X ^ D * P ^ N / (u ^ p * v ^ q))) =
      D * Real.log (w X) + N * Real.log (w P) - (p * Real.log (w u) + q * Real.log (w v)) := by
  have hX' := (w.pos hX).ne'
  have hP' := (w.pos hP).ne'
  have hu' := (w.pos hu).ne'
  have hv' := (w.pos wed_100).ne'
  rw [map_div₀, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
    Real.log_div (mul_ne_zero (pow_ne_zero _ hX') (pow_ne_zero _ hP'))
      (mul_ne_zero (pow_ne_zero _ hu') (pow_ne_zero _ hv')),
    Real.log_mul (pow_ne_zero _ hX') (pow_ne_zero _ hP'),
    Real.log_mul (pow_ne_zero _ hu') (pow_ne_zero _ hv'),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]

theorem has_sum_fourfold_product {ι : Type} (s : Finset ι) (f a b c m : ι → ℝ) (D N p : ℝ)
    (h : ∀ i ∈ s, f i = D * a i + N * b i - c i + p * m i) :
    ∑ i ∈ s, f i = D * ∑ i ∈ s, a i + N * ∑ i ∈ s, b i - ∑ i ∈ s, c i + p * ∑ i ∈ s, m i := by
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]

theorem log_eq_zero_of_not_mem [NumberField F] {y : F} {T : Finset (FinitePlace F)}
    (h : Function.mulSupport (fun w : FinitePlace F => w y) ⊆ T) {w : FinitePlace F}
    (hw : w ∉ T) : Real.log (w y) = 0 := by
  have h1 : w y = 1 := by
    by_contra h'
    exact hw (h h')
  rw [h1, Real.log_one]

theorem div_add_le_div_of_mul_le {a b c e : ℝ} (he : 0 < e) (h : a + e * b ≤ c) : a / e + b ≤ c / e := by
  rw [div_add' _ _ _ he.ne', div_le_div_iff_of_pos_right he]
  linarith [mul_comm b e]

theorem mul_sub_div_cancel {e N G D R X Y : ℝ} (he : e ≠ 0) :
    e * (N * (G / e) - D * (R / e) - X - Y) = N * G - D * R - e * X - e * Y := by
  field_simp

end has_nonsingular_point

open has_nonsingular_point in
theorem exists_nonsingular_point : has_nonsingular_point := by
  intro _ hD hG hM hE F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e j hj
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_loc_14065, -, h_loc_19600, -, -, hK, -, -, -⟩ := id hP
  obtain ⟨hu, hinf, hfin, h_loc_23654⟩ := id hK
  classical
  have hx : ∀ l, d.x l ≠ 0 := h_loc_14065.ne_zero
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have hX : (∏ l, d.x l) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hx l
  have hb : ∀ f i, (d.chart_matrix_pair ch f j).2 i i ≠ 0 := fun f i =>
    valuation_cover_diagonal_ne_zero hD _ _ i
  have h_le_4639 : ∀ f, (∏ i : Fin (s + r) with j.val ≤ i.val, (d.chart_matrix_pair ch f j).2 i i) ≠ 0 :=
    fun f => Finset.prod_ne_zero_iff.2 fun i _ => hb f i
  have eval_weighted_homogeneous_smul_1 : (0 : ℕ) < d.eval_weighted_homogeneous_scale := Nat.ceil_pos.2 (Real.exp_pos _)
  have wed_100 : ∀ a, d.bool_scalar a ≠ 0 := by
    intro a
    cases a
    · simp [NumberFieldBoundParameters.bool_scalar]
    · simp [NumberFieldBoundParameters.bool_scalar, eval_weighted_homogeneous_smul_1.ne']
  have exh_100 : ∀ (w : AbsoluteValue F ℝ) (f : φ), Real.log (w ((d.specialization_at_marked_point ch e).β (some j) f)) =
      d.D * Real.log (w (∏ l, d.x l)) + ((d.T - 2 * d.local_derivation_defect j - 1 : ℕ) : ℝ) *
        ∑ i : Fin (s + r) with j.val ≤ i.val, Real.log (w ((d.chart_matrix_pair ch f j).2 i i)) -
        ((ch.shape f).coordinate_pow_mem_of_homogeneous_system d.D d.W * Real.log (w (d.u (ch.shape f).real)) +
          d.exists_joint_modular_model j * Real.log (w (d.bool_scalar (ch.shape f).real))) := by
    intro w f
    have h1 := log_valuation_monomial_quotient w hX (h_le_4639 f) (hu (ch.shape f).real).1 (wed_100 (ch.shape f).real) d.D
      (d.T - 2 * d.local_derivation_defect j - 1) ((ch.shape f).coordinate_pow_mem_of_homogeneous_system d.D d.W) (d.exists_joint_modular_model j)
    have h2 : Real.log (w (∏ i : Fin (s + r) with j.val ≤ i.val, (d.chart_matrix_pair ch f j).2 i i)) =
        ∑ i : Fin (s + r) with j.val ≤ i.val, Real.log (w ((d.chart_matrix_pair ch f j).2 i i)) := by
      rw [map_prod, Real.log_prod (fun i _ => (w.pos (hb f i)).ne')]
    rw [h2] at h1
    exact h1
  have h_loc_2389 : ∀ v, ch.shape (d.infinite_place_label_1 ch v) = d.infinite_place_bounds_1 v := fun v =>
    (hC.2.1 (d.infinite_place_bounds_1 v) (hinf v).1 _).1
  have h_loc_3368 : ∀ w, ch.shape (d.finite_place_index ch w) = d.κ₁ w := fun w =>
    (hC.2.1 (d.κ₁ w) (hfin w).1 _).1
  have h_loc_23560 : ∀ v : InfinitePlace F,
      Real.log (v ((d.specialization_at_marked_point ch e).β (some j) (d.infinite_place_label_1 ch v))) =
        d.D * Real.log (v (∏ l, d.x l)) + ((d.T - 2 * d.local_derivation_defect j - 1 : ℕ) : ℝ) *
          ∑ i : Fin (s + r) with j.val ≤ i.val,
            Real.log (v ((d.chart_matrix_pair ch (d.infinite_place_label_1 ch v) j).2 i i)) -
          ((d.infinite_place_bounds_1 v).coordinate_pow_mem_of_homogeneous_system d.D d.W * Real.log (v (d.u true)) + d.exists_joint_modular_model j * -d.absolute_value_constant) := by
    intro v
    have h1 := exh_100 v.1 (d.infinite_place_label_1 ch v)
    have h2 : v.1 (d.bool_scalar true) = ((d.eval_weighted_homogeneous_scale : ℕ) : ℝ)⁻¹ := by
      simp only [NumberFieldBoundParameters.bool_scalar, ite_true, map_inv₀]
      exact congrArg _ (InfinitePlace.map_natCast v d.eval_weighted_homogeneous_scale)
    rw [h_loc_2389 v, (hinf v).2.1, h2, Real.log_inv] at h1
    exact h1
  have h_loc_16702 : ∀ w : FinitePlace F,
      Real.log (w ((d.specialization_at_marked_point ch e).β (some j) (d.finite_place_index ch w))) =
        d.D * Real.log (w (∏ l, d.x l)) + ((d.T - 2 * d.local_derivation_defect j - 1 : ℕ) : ℝ) *
          ∑ i : Fin (s + r) with j.val ≤ i.val,
            Real.log (w ((d.chart_matrix_pair ch (d.finite_place_index ch w) j).2 i i)) -
          (d.κ₁ w).coordinate_pow_mem_of_homogeneous_system d.D d.W * Real.log (w (d.u false)) := by
    intro w
    have h1 := exh_100 w.1 (d.finite_place_index ch w)
    have h2 : w.1 (d.bool_scalar false) = 1 := by simp [NumberFieldBoundParameters.bool_scalar]
    rw [h_loc_3368 w, (hfin w).2.1, h2, Real.log_one, mul_zero, add_zero] at h1
    exact h1
  have h_loc_16121 : (Function.mulSupport fun w : FinitePlace F => w (∏ l, d.x l)).Finite :=
    FinitePlace.mulSupport_finite hX
  have hbf : ∀ f i, (Function.mulSupport fun w : FinitePlace F =>
      w ((d.chart_matrix_pair ch f j).2 i i)).Finite := fun f i => FinitePlace.mulSupport_finite (hb f i)
  let T : Finset (FinitePlace F) := S ∪ h_loc_16121.toFinset ∪
    Finset.univ.biUnion fun f => Finset.univ.biUnion fun i => (hbf f i).toFinset
  have h_le_169 : Function.mulSupport (fun w : FinitePlace F => w (∏ l, d.x l)) ⊆ ↑T := fun w hw =>
    Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_right _ (h_loc_16121.mem_toFinset.2 hw)))
  have hle_123 : ∀ f i, Function.mulSupport (fun w : FinitePlace F =>
      w ((d.chart_matrix_pair ch f j).2 i i)) ⊆ ↑T := fun f i w hw =>
    Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨f, Finset.mem_univ _,
      Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, (hbf f i).mem_toFinset.2 hw⟩⟩))
  have hST : S ⊆ T := fun w hw => Finset.mem_union_left _ (Finset.mem_union_left _ hw)
  have h_loc_22257 : ∀ w ∉ S, (((d.κ₁ w).coordinate_pow_mem_of_homogeneous_system d.D d.W : ℕ) : ℝ) = 0 := by
    intro w hw
    simp [ValuativeRankOneBounds.coordinate_pow_mem_of_homogeneous_system, (hfin w).2.2.1 hw]
  have hGf : ∀ w ∉ T, ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.chart_matrix_pair ch (d.finite_place_index ch w) j).2 i i)) = 0 := fun w hw =>
    Finset.sum_eq_zero fun i _ => log_eq_zero_of_not_mem (hle_123 _ i) hw
  have h_loc_12545 : ∑ᶠ w : FinitePlace F,
      Real.log (w ((d.specialization_at_marked_point ch e).β (some j) (d.finite_place_index ch w))) =
      ∑ w ∈ T, Real.log (w ((d.specialization_at_marked_point ch e).β (some j) (d.finite_place_index ch w))) := by
    refine finsum_eq_sum_of_support_subset _ fun w hw => by_contra fun h_mem_1890 => hw ?_
    beta_reduce
    rw [h_loc_16702 w, log_eq_zero_of_not_mem h_le_169 h_mem_1890, hGf w h_mem_1890,
      h_loc_22257 w fun h => h_mem_1890 (hST h)]
    ring
  have h_loc_21584 : ∑ᶠ w : FinitePlace F, ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.chart_matrix_pair ch (d.finite_place_index ch w) j).2 i i)) =
      ∑ w ∈ T, ∑ i : Fin (s + r) with j.val ≤ i.val,
        Real.log (w ((d.chart_matrix_pair ch (d.finite_place_index ch w) j).2 i i)) :=
    finsum_eq_sum_of_support_subset _ fun w hw => by_contra fun h_mem_1890 => hw (hGf w h_mem_1890)
  have decode_assignment := has_sum_fourfold_product Finset.univ
    (fun v : InfinitePlace F => (v.mult : ℝ) *
      Real.log (v ((d.specialization_at_marked_point ch e).β (some j) (d.infinite_place_label_1 ch v))))
    (fun v => (v.mult : ℝ) * Real.log (v (∏ l, d.x l)))
    (fun v => (v.mult : ℝ) * ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (v ((d.chart_matrix_pair ch (d.infinite_place_label_1 ch v) j).2 i i)))
    (fun v => (v.mult : ℝ) * ((d.infinite_place_bounds_1 v).coordinate_pow_mem_of_homogeneous_system d.D d.W : ℕ) * Real.log (v (d.u true)))
    (fun v => (v.mult : ℝ)) d.D ((d.T - 2 * d.local_derivation_defect j - 1 : ℕ) : ℝ) (d.exists_joint_modular_model j * d.absolute_value_constant)
    (fun v _ => by rw [h_loc_23560 v]; ring)
  have E2 := has_sum_fourfold_product T
    (fun w : FinitePlace F => Real.log (w ((d.specialization_at_marked_point ch e).β (some j) (d.finite_place_index ch w))))
    (fun w => Real.log (w (∏ l, d.x l)))
    (fun w => ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.chart_matrix_pair ch (d.finite_place_index ch w) j).2 i i)))
    (fun w => ((d.κ₁ w).coordinate_pow_mem_of_homogeneous_system d.D d.W : ℕ) * Real.log (w (d.u false)))
    (fun _ => 0) d.D ((d.T - 2 * d.local_derivation_defect j - 1 : ℕ) : ℝ) 0
    (fun w _ => by rw [h_loc_16702 w]; ring)
  have residue_observable_transform : ∑ w ∈ T, ((d.κ₁ w).coordinate_pow_mem_of_homogeneous_system d.D d.W : ℕ) * Real.log (w (d.u false)) =
      ∑ w ∈ S, ((d.κ₁ w).coordinate_pow_mem_of_homogeneous_system d.D d.W : ℕ) * Real.log (w (d.u false)) :=
    (Finset.sum_subset hST fun w _ h_loc_23872 => by rw [h_loc_22257 w h_loc_23872, zero_mul]).symm
  have indexed_polynomial_row : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (∏ l, d.x l)) +
      ∑ w ∈ T, Real.log (w (∏ l, d.x l)) = 0 := by
    have h1 := congrArg Real.log (NumberField.prod_abs_eq_one hX)
    rw [finprod_eq_prod_of_mulSupport_subset _ h_le_169, Real.log_one,
      Real.log_mul (Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (v.1.pos hX).ne')
        (Finset.prod_ne_zero_iff.2 fun w _ => (w.1.pos hX).ne'),
      Real.log_prod (fun v _ => pow_ne_zero _ (v.1.pos hX).ne'),
      Real.log_prod (fun w _ => (w.1.pos hX).ne')] at h1
    simpa only [Real.log_pow] using h1
  have finitary_prime_condition : d.local_exponent_sum_sub_correction ch j = -(∑ v : InfinitePlace F, (v.mult : ℝ) *
      ∑ i : Fin (s + r) with j.val ≤ i.val,
        Real.log (v ((d.chart_matrix_pair ch (d.infinite_place_label_1 ch v) j).2 i i)) +
      ∑ w ∈ T, ∑ i : Fin (s + r) with j.val ≤ i.val,
        Real.log (w ((d.chart_matrix_pair ch (d.finite_place_index ch w) j).2 i i))) := by
    rw [NumberFieldBoundParameters.local_exponent_sum_sub_correction, h_loc_21584]
  have integral_polynomial_hypothesis : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hlo_118 : 0 ≤ radical_map_maximal_ideal_of_reduced_fibers d S / finrank ℚ F := by
    refine div_nonneg (neg_nonneg.2 (Finset.sum_nonpos fun w _ => ?_)) hd.le
    exact Real.log_nonpos (w.1.nonneg _) (hfin w).2.2.2.1
  have hR1 : radical_map_maximal_ideal_of_reduced_fibers d S / finrank ℚ F ≤ 2 * d.K * d.J := by
    rw [div_le_iff₀ hd]
    have h1 : radical_map_maximal_ideal_of_reduced_fibers d S ≤ 2 * finrank ℚ F * ∑ l, ht (d.x l) :=
      hE F (Fin s ⊕ Fin r) d.K d.D d.W d.x d.J d.u d.infinite_place_bounds_1 d.κ₁ S hx hK
    have h2 := mul_le_mul_of_nonneg_left h_loc_19600 (show (0 : ℝ) ≤ 2 * finrank ℚ F by positivity)
    linarith
  have h_loc_4271 := div_add_le_div_of_mul_le hd (hG ‹_› hD F s r φ d k θ g 𝓛 c V A S ch hP hC j)
  have h_loc_15008 := hM F s r φ d k θ g 𝓛 c V A S ch hP hC j hj (radical_map_maximal_ideal_of_reduced_fibers d S / finrank ℚ F)
    (d.local_exponent_sum_sub_correction ch j / finrank ℚ F) hlo_118 hR1 (by linarith [h_loc_4271])
  have h_loc_7836 := mul_le_mul_of_nonneg_left h_loc_15008 hd.le
  rw [mul_sub_div_cancel hd.ne'] at h_loc_7836
  have matrix_geometry_eq := congrArg (fun z : ℝ => (d.D : ℝ) * z) indexed_polynomial_row
  have polynomial_relations := congrArg (fun z : ℝ => ((d.T - 2 * d.local_derivation_defect j - 1 : ℕ) : ℝ) * z) finitary_prime_condition
  simp only [mul_add, mul_zero, mul_neg] at matrix_geometry_eq polynomial_relations
  rw [place_selection_height, h_loc_12545, decode_assignment, E2, residue_observable_transform, integral_polynomial_hypothesis]
  unfold radical_map_maximal_ideal_of_reduced_fibers at h_loc_7836
  linarith

end w_arith.FixedDegree_1
