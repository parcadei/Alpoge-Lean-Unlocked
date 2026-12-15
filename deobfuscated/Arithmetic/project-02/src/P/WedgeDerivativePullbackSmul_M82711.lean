import P.GradedCoefficientSystem_M40050

namespace w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate

open scoped Classical

namespace IntProduct

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

theorem wed_100 (X : Frame k F) (f h : F) : exists_finite_valuation_test X f h = f * X.D h := rfl

theorem expansion_coeff_eq_zero_of_lt (P : Place_1 k F) (z : F) {i : ℤ} {f : F} (h : i < P.valuation_pow_degree_le_of_total_degree_le f) : P.exists_nonzero_coeff_expansion z i f = 0 := by
  unfold Place_1.exists_nonzero_coeff_expansion; rw [if_pos h]

theorem derivation_div_zpow_identity (a : Derivation ℤ F F) {u : F} (hu : u ≠ 0) (n : ℤ) :
    a (u ^ n) = n * u ^ n * (a u / u) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [zpow_add_one₀ hu, a.leibniz, ih, smul_eq_mul, smul_eq_mul]
    push_cast
    field_simp
    ring
  | pred m ih =>
    rw [zpow_sub_one₀ hu, a.leibniz, ih, a.leibniz_inv, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    push_cast
    field_simp
    ring

theorem int_cast_regular_at_place (hC : Bou_101) (P : Place_1 k F) (n : ℤ) : P.finrank_le_sum_local_contributions 0 (n : F) := by
  have := P.constant_regular_at_place hC.field_algebra_condition (n : k)
  rwa [map_intCast] at this

end IntProduct

open IntProduct in
theorem integral_closure_condition_holds_1 : integral_closure_condition_1 := by
  intro hC co la k F _ _ _ _ X d a ha
  have hM := hC.intermediate_field_polynomial_condition_holds_6; have hA := hC.to_add_valuation_1
  refine ⟨?_, fun P z hz => ?_⟩
  · let Z : F → Finset (Place_1 k F) := fun f => if hf : f = 0 then ∅ else (hC.algebraic_relation k F f hf).toFinset
    have int_109 : ∀ f P, P ∉ Z f → P.finrank_le_sum_local_contributions 0 f := by
      intro f P hP
      by_cases hf : f = 0
      · exact Or.inl hf
      · right
        simp only [Z, dif_neg hf, Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_not] at hP
        omega
    let D := X.K.support ∪ Z X.x ∪ Z (a X.x)
    refine ⟨D, D.sup fun P => (1 - P.valuation_pow_degree_le_of_total_degree_le (a P.exists_bounded_homogeneous_reduction)).toNat, fun P hP => ⟨P.rec_101 hC.algebraic_extension_condition_3, ?_⟩,
      fun P hP => ?_⟩
    · by_cases h0 : a P.exists_bounded_homogeneous_reduction = 0
      · exact Or.inl h0
      · right
        beta_reduce
        have : (1 - P.valuation_pow_degree_le_of_total_degree_le (a P.exists_bounded_homogeneous_reduction)).toNat ≤ D.sup fun P => (1 - P.valuation_pow_degree_le_of_total_degree_le (a P.exists_bounded_homogeneous_reduction)).toNat :=
          Finset.le_sup (f := fun P : Place_1 k F => (1 - P.valuation_pow_degree_le_of_total_degree_le (a P.exists_bounded_homogeneous_reduction)).toNat) hP
        omega
    · simp only [D, Finset.mem_union, not_or] at hP
      obtain ⟨⟨hK0, hx⟩, hax⟩ := hP
      have hKP : X.K P = 0 := by simpa using hK0
      have hx0 := int_109 _ _ hx
      have h_loc_21713 := int_109 _ _ hax
      obtain ⟨t, htd⟩ : ∃ t, t = X.x - algebraMap k F (P.val X.x) := ⟨_, rfl⟩
      have mem_base_of_mem_dvr_localizations : P.finrank_le_sum_local_contributions 1 t := htd ▸ P.sub_residue_mem_next hC.field_extension_condition_31 hx0
      have h_loc_9617 : X.D t = 1 := by rw [htd, map_sub, X.hD, X.D.map_algebraMap, sub_zero]
      have exc_101 : t ≠ 0 := by intro h; rw [h, X.D.map_zero] at h_loc_9617; exact zero_ne_one h_loc_9617
      have hz := P.rec_101 hC.algebraic_extension_condition_3
      obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, curve_point_bound_of_auxiliary_bounds, valuation_extension_of_approximation, polynomial_reduction_of_finite_count, polynomial_criterion_of_valuation_bounds, polynomial_elimination_of_local_criteria, rational_representation_exists⟩ := co k F X P P.exists_bounded_homogeneous_reduction hz
      obtain ⟨hDz, h_loc_21352⟩ := X.canonical_order_of_uniformizer hC.field_algebra_condition hC.continuous_polynomial_eq hC.field_algebra_condition_10 hC.field_extension_condition_11 P hz
      have hm : P.valuation_pow_degree_le_of_total_degree_le t = 1 := by
        have has_independent_restrictions : P.finrank_le_sum_local_contributions (P.valuation_pow_degree_le_of_total_degree_le t - 1) (X.D t / X.D P.exists_bounded_homogeneous_reduction) := by
          rw [curve_point_bound_of_auxiliary_bounds]; intro l hl; rw [valuation_extension_of_approximation, expansion_coeff_eq_zero_of_lt P _ (show l + 1 < P.valuation_pow_degree_le_of_total_degree_le t by omega), mul_zero]
        rw [h_loc_9617, P.filtration_iff_le_valuation (one_div_ne_zero hDz), one_div, P.valuation_exponent_inv_3 hM hDz] at has_independent_restrictions
        have := (P.filtration_iff_le_valuation exc_101).mp mem_base_of_mem_dvr_localizations
        omega
      have hat : a t ∈ P.R := by
        rw [hC.field_algebra_condition_4 k F P]
        have : a t = a X.x - algebraMap k F (d (P.val X.x)) := by rw [htd, map_sub, ha]
        rw [this]; exact P.local_bound_sub hM hA h_loc_21713 (P.constant_regular_at_place hC.field_algebra_condition _)
      have hpres := ((hC.field_finset_condition k F P t a d hm ha).1).mpr hat
      rw [← hC.field_algebra_condition_4 k F P]
      exact hpres _ ((hC.field_algebra_condition_4 k F P _).mpr (Or.inr (by rw [hz]; norm_num)))
  obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, curve_point_bound_of_auxiliary_bounds, valuation_extension_of_approximation, polynomial_reduction_of_finite_count, polynomial_criterion_of_valuation_bounds, polynomial_elimination_of_local_criteria, rational_representation_exists⟩ := co k F X P z hz
  obtain ⟨hDz, hK⟩ := X.canonical_order_of_uniformizer hC.field_algebra_condition hC.continuous_polynomial_eq hC.field_algebra_condition_10 hC.field_extension_condition_11 P hz
  have exists_affine_fourth_power_repr := ((la k F X).2.2.2 d a ha).2
  have shift : ∀ N : ℕ, P.finrank_le_sum_local_contributions (1 - N) (a z) → ∀ i h, P.finrank_le_sum_local_contributions i h → P.finrank_le_sum_local_contributions (i - N) (a h) := by
    intro N hN i h hh
    rw [curve_point_bound_of_auxiliary_bounds]; intro l hl
    rw [(hC.field_finset_condition k F P z a d hz ha).2 h l, (curve_point_bound_of_auxiliary_bounds i h).mp hh l (by omega), map_zero, zero_add]
    apply Finset.sum_eq_zero
    intro j hj
    by_cases hj' : j < 1 - N
    · rw [(curve_point_bound_of_auxiliary_bounds _ _).mp hN j hj', zero_mul, zero_mul]
    · rw [(curve_point_bound_of_auxiliary_bounds i h).mp hh (l - j + 1) (by omega), mul_zero]
  have h_loc_14157 : ∀ n h, exists_simple_lie_retract X n a h = X.D z ^ n * a (h / X.D z ^ n) + n * (X.D (a z) / X.D z) * h := by
    intro n h
    have e := exists_affine_fourth_power_repr n z h hDz
    have hw : X.D z ^ n ≠ 0 := zpow_ne_zero _ hDz
    have h1 : exists_simple_lie_retract X n a h = X.D z ^ n * (exists_simple_lie_retract X n a h / X.D z ^ n) := by field_simp
    have e2 : X.D z ^ n * (h / X.D z ^ n) = h := by field_simp
    rw [h1, e, mul_add, mul_left_comm, e2]
  have h_le_3704 : ∀ n : ℤ, P.finrank_le_sum_local_contributions (-(n * X.K P)) (X.D z ^ n) := fun n =>
    Or.inr (le_of_eq (by rw [P.valuation_exponent_zpow_1 hM hDz, hK]; ring))
  refine ⟨fun N hN i h hh => ⟨shift N hN i h hh, fun n => ?_⟩, fun h0 h => ⟨fun hh => ?_, fun n hh => ?_⟩, ?_, ?_⟩
  · have h_lt_573 : P.finrank_le_sum_local_contributions (-N) (X.D (a z) / X.D z) := by
      rw [curve_point_bound_of_auxiliary_bounds]; intro l hl; rw [valuation_extension_of_approximation, (curve_point_bound_of_auxiliary_bounds _ _).mp hN _ (by omega), mul_zero]
    have hg : P.finrank_le_sum_local_contributions (i + n * X.K P) (h / X.D z ^ n) := (polynomial_elimination_of_local_criteria n (i + n * X.K P) h).mp (by simpa using hh)
    have t1 := P.place_bound_const_mul hM (h_le_3704 n) (shift N hN _ _ hg)
    have t2 := P.place_bound_const_mul hM (P.place_bound_const_mul hM (int_cast_regular_at_place hC P n) h_lt_573) hh
    rw [h_loc_14157]
    exact hA k F P _ _ _ (P.place_order_antitone (by omega) t1) (P.place_order_antitone (by omega) t2)
  · have hp := ((hC.field_finset_condition k F P z a d hz ha).1).mpr ((hC.field_algebra_condition_4 k F P _).mpr h0)
    exact (hC.field_algebra_condition_4 k F P _).mp (hp h ((hC.field_algebra_condition_4 k F P _).mpr hh))
  · have hp := ((hC.field_finset_condition k F P z a d hz ha).1).mpr ((hC.field_algebra_condition_4 k F P _).mpr h0)
    have h_lt_573 : P.finrank_le_sum_local_contributions 0 (X.D (a z) / X.D z) := by
      rw [curve_point_bound_of_auxiliary_bounds]; intro l hl; rw [valuation_extension_of_approximation]
      by_cases h1 : l + 1 < 0
      · rw [(curve_point_bound_of_auxiliary_bounds _ _).mp h0 _ h1, mul_zero]
      · have : l + 1 = 0 := by omega
        rw [this]; simp
    have hg : P.finrank_le_sum_local_contributions 0 (h / X.D z ^ n) := (polynomial_elimination_of_local_criteria n 0 h).mp (by simpa using hh)
    have h_le_4758 : P.finrank_le_sum_local_contributions 0 (a (h / X.D z ^ n)) := (hC.field_algebra_condition_4 k F P _).mp (hp _ ((hC.field_algebra_condition_4 k F P _).mpr hg))
    have := (polynomial_elimination_of_local_criteria n 0 (exists_simple_lie_retract X n a h)).mpr (by
      rw [exists_affine_fourth_power_repr n z h hDz]
      exact hA k F P 0 _ _ h_le_4758 (by simpa using P.place_bound_const_mul hM (P.place_bound_const_mul hM (int_cast_regular_at_place hC P n) h_lt_573) hg))
    simpa using this
  · intro z' hz'
    obtain ⟨h_loc_11105, hK'⟩ := X.canonical_order_of_uniformizer hC.field_algebra_condition hC.continuous_polynomial_eq hC.field_algebra_condition_10 hC.field_extension_condition_11 P hz'
    let a' : Derivation ℤ F F := a - exists_finite_valuation_test X (a z / X.D z)
    have hl' : ∀ c : k, a' (algebraMap k F c) = algebraMap k F (d c) := fun c => by
      simp only [a', Derivation.sub_apply, wed_100, X.D.map_algebraMap, mul_zero, sub_zero]; exact ha c
    have h_loc_19395 : a' z = 0 := by simp only [a', Derivation.sub_apply, wed_100]; field_simp; ring
    have hp := ((hC.field_finset_condition k F P z a' d hz hl').1).mpr (by rw [h_loc_19395]; exact P.R.zero_mem)
    have h1 : P.finrank_le_sum_local_contributions 0 (a' z') := (hC.field_algebra_condition_4 k F P _).mp (hp _ ((hC.field_algebra_condition_4 k F P _).mpr (Or.inr (by rw [hz']; norm_num))))
    have h2 : P.finrank_le_sum_local_contributions (X.K P) (X.D z')⁻¹ := Or.inr (le_of_eq (by rw [P.valuation_exponent_inv_3 hM h_loc_11105, hK']))
    have e : a z' / X.D z' - a z / X.D z = a' z' * (X.D z')⁻¹ := by
      simp only [a', Derivation.sub_apply, wed_100]; field_simp
    rw [e]; simpa using P.place_bound_const_mul hM h1 h2
  · intro n j l
    have z0 : z ≠ 0 := by rintro rfl; rw [P.valuation_eq_exp_neg_order] at hz; exact absurd hz (by norm_num)
    have hw : X.D z ^ n ≠ 0 := zpow_ne_zero _ hDz
    have e1 : exists_simple_lie_retract X n a (z ^ l * X.D z ^ n) / X.D z ^ n =
        (l : k) • (z ^ (l - 1) * a z) + (n : k) • (z ^ l * (X.D (a z) / X.D z)) := by
      rw [exists_affine_fourth_power_repr n z _ hDz, mul_div_cancel_right₀ _ hw, derivation_div_zpow_identity a z0 l, zpow_sub_one₀ z0]
      simp only [Algebra.smul_def, map_intCast]
      field_simp
    unfold eval_two_relation_of_algebraic_coefficients
    rw [e1, c1, c2, c2, curve_point_vanishing_of_fiber_hypotheses, curve_point_vanishing_of_fiber_hypotheses, valuation_extension_of_approximation]
    have e2 : j - (l - 1) = j - l + 1 := by ring
    rw [e2]
    push_cast
    ring
