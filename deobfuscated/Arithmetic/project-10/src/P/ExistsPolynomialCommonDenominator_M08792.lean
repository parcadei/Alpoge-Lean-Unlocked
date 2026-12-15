module
public import P.SectionDivisibilityRelations_M77135

@[expose] public section

noncomputable section
namespace w_arith.V.ParametricPolynomialPresentation

variable {K : Type} [Field K] [CharZero K] {γ ι : Type} (c : γ → K) (x : ι → K)

def rational_coordinate_field : IntermediateField ℚ K where
  carrier := {z | ∃ a b : MvPolynomial (γ ⊕ ι) ℤ, eval_nested_mv_polynomial c x b ≠ 0 ∧ eval_nested_mv_polynomial c x b * z = eval_nested_mv_polynomial c x a}
  mul_mem' := by
    rintro z z' ⟨a, b, hb, h⟩ ⟨a', b', hb', h'⟩
    refine ⟨a * a', b * b', by rw [map_mul]; exact mul_ne_zero hb hb', ?_⟩
    rw [map_mul, map_mul]
    linear_combination (eval_nested_mv_polynomial c x b' * z') * h + eval_nested_mv_polynomial c x a * h'
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro z z' ⟨a, b, hb, h⟩ ⟨a', b', hb', h'⟩
    refine ⟨a * b' + a' * b, b * b', by rw [map_mul]; exact mul_ne_zero hb hb', ?_⟩
    rw [map_add, map_mul, map_mul, map_mul]
    linear_combination eval_nested_mv_polynomial c x b' * h + eval_nested_mv_polynomial c x b * h'
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  algebraMap_mem' := by
    intro r
    refine ⟨(r.num : MvPolynomial (γ ⊕ ι) ℤ), (r.den : MvPolynomial (γ ⊕ ι) ℤ), ?_, ?_⟩
    · rw [map_natCast]
      exact Nat.cast_ne_zero.2 r.den_nz
    · rw [map_natCast, map_intCast, eq_ratCast, Rat.cast_def]
      have : (r.den : K) ≠ 0 := Nat.cast_ne_zero.2 r.den_nz
      field_simp
  inv_mem' := by
    rintro z ⟨a, b, hb, h⟩
    by_cases hz : z = 0
    · exact ⟨0, 1, by simp, by simp [hz]⟩
    · have ha : eval_nested_mv_polynomial c x a ≠ 0 := by rw [← h]; exact mul_ne_zero hb hz
      refine ⟨b, a, ha, ?_⟩
      rw [← h]
      field_simp

theorem exists_polynomial_quotient {z : K} :
    z ∈ rational_coordinate_field c x ↔ ∃ a b, eval_nested_mv_polynomial c x b ≠ 0 ∧ eval_nested_mv_polynomial c x b * z = eval_nested_mv_polynomial c x a :=
  Iff.rfl

theorem exists_polynomial_ratio_representation {z : K} (hz : z ∈ IntermediateField.adjoin ℚ (Set.range (Sum.elim c x))) :
    ∃ a b, eval_nested_mv_polynomial c x b ≠ 0 ∧ eval_nested_mv_polynomial c x b * z = eval_nested_mv_polynomial c x a := by
  have hle : IntermediateField.adjoin ℚ (Set.range (Sum.elim c x)) ≤ rational_coordinate_field c x := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact (exists_polynomial_quotient c x).2 ⟨MvPolynomial.X i, 1, by simp, by simp [eval_nested_mv_polynomial]⟩
  exact (exists_polynomial_quotient c x).1 (hle hz)

theorem nested_eval_mem_adjoin (b : MvPolynomial (γ ⊕ ι) ℤ) :
    eval_nested_mv_polynomial c x b ∈ IntermediateField.adjoin ℚ (Set.range (Sum.elim c x)) := by
  induction b using MvPolynomial.induction_on with
  | C n => simp [eval_nested_mv_polynomial]
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul]
    have hi : eval_nested_mv_polynomial c x (MvPolynomial.X i) = Sum.elim c x i := by simp [eval_nested_mv_polynomial]
    exact mul_mem hp (hi ▸ IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i))

theorem exists_polynomial_common_denominator (p : Polynomial K)
    (hp : ∀ k, ∃ a b, eval_nested_mv_polynomial c x b ≠ 0 ∧ eval_nested_mv_polynomial c x b * p.coeff k = eval_nested_mv_polynomial c x a) :
    ∃ (q : MvPolynomial (γ ⊕ ι) ℤ) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), eval_nested_mv_polynomial c x q ≠ 0 ∧
      a.map (eval_nested_mv_polynomial c x) = Polynomial.C (eval_nested_mv_polynomial c x q) * p := by
  have key : ∀ s : Finset ℕ, ∃ (q : MvPolynomial (γ ⊕ ι) ℤ) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)),
      eval_nested_mv_polynomial c x q ≠ 0 ∧
        a.map (eval_nested_mv_polynomial c x) = Polynomial.C (eval_nested_mv_polynomial c x q) * ∑ i ∈ s, Polynomial.C (p.coeff i) * Polynomial.X ^ i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, 0, by simp, by simp⟩
    | insert j s hj ih =>
      obtain ⟨q, a, hq, ha⟩ := ih
      obtain ⟨eval_tensor_polynomial, exists_uniform_bound_of_bounded_displacement, hbj, hj'⟩ := hp j
      refine ⟨q * exists_uniform_bound_of_bounded_displacement, Polynomial.C exists_uniform_bound_of_bounded_displacement * a + Polynomial.C (q * eval_tensor_polynomial) * Polynomial.X ^ j,
        by rw [map_mul]; exact mul_ne_zero hq hbj, ?_⟩
      rw [Finset.sum_insert hj]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, ha,
        map_mul]
      rw [← hj']
      simp only [map_mul]
      ring
  obtain ⟨q, a, hq, ha⟩ := key p.support
  exact ⟨q, a, hq, by rw [ha, ← p.as_sum_support_C_mul_X_pow]⟩

omit [CharZero K] in
theorem nested_eval_eq_eval_map (t : K) (b : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    eval_polynomial_mv_polynomial c x t b = (b.map (eval_nested_mv_polynomial c x)).eval t := by
  unfold eval_polynomial_mv_polynomial
  rw [Polynomial.eval_map]

theorem intermediate_field_integrality_condition_2 : field_polynomial_condition_10 := by
  intro K _ _ γ ι c x hfin
  set L := IntermediateField.adjoin ℚ (Set.range (Sum.elim c x)) with hL
  have := hfin
  have com_102 : ∀ z : L, ∃ a b, eval_nested_mv_polynomial c x b ≠ 0 ∧ eval_nested_mv_polynomial c x b * (z : K) = eval_nested_mv_polynomial c x a :=
    fun z => exists_polynomial_ratio_representation c x z.2
  obtain ⟨α, hα⟩ := Field.exists_primitive_element L K
  have h_loc_9477 : IsIntegral L α := IsIntegral.of_finite L α
  have h_monic_17 : (minpoly L α).Monic := minpoly.monic h_loc_9477
  set map_affine_points := (minpoly L α).map (algebraMap L K) with h_loc_22619
  have h_monic_36 : map_affine_points.Monic := h_monic_17.map _
  obtain ⟨q, a, hq, ha⟩ := exists_polynomial_common_denominator c x map_affine_points (fun k => by rw [h_loc_22619, Polynomial.coeff_map]; exact com_102 _)
  set d := eval_nested_mv_polynomial c x q with hd
  set θ := d * α with hθ
  have hlift : map_affine_points.scaleRoots d ∈ Polynomial.lifts (eval_nested_mv_polynomial c x) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [Polynomial.coeff_scaleRoots]
    rcases lt_or_ge i map_affine_points.natDegree with hi | hi
    · obtain ⟨j, hj⟩ : ∃ j, map_affine_points.natDegree - i = j + 1 := ⟨map_affine_points.natDegree - i - 1, by omega⟩
      refine ⟨a.coeff i * q ^ j, ?_⟩
      rw [hj, map_mul, map_pow, ← Polynomial.coeff_map, ha, Polynomial.coeff_C_mul, pow_succ, ← hd]
      ring
    · rcases hi.eq_or_lt with hi | hi
      · refine ⟨1, ?_⟩
        rw [← hi, Nat.sub_self, pow_zero, mul_one, h_monic_36.coeff_natDegree, map_one]
      · refine ⟨0, ?_⟩
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi, zero_mul, map_zero]
  have h_monic_19 : (map_affine_points.scaleRoots d).Monic := (Polynomial.monic_scaleRoots_iff d).2 h_monic_36
  obtain ⟨W, h_arg_6075, h_le_1, h_arg_4931⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift h_monic_19
  have h_monic_35 : W.Monic := h_arg_4931
  have scaled_root_bound : eval_polynomial_mv_polynomial c x θ W = 0 := by
    rw [nested_eval_eq_eval_map, h_arg_6075]
    have h := Polynomial.scaleRoots_eval₂_mul (p := map_affine_points) (RingHom.id K) α d
    simp only [RingHom.id_apply] at h
    change Polynomial.eval (d * α) (map_affine_points.scaleRoots d) = 0
    rw [show Polynomial.eval (d * α) (map_affine_points.scaleRoots d) = Polynomial.eval₂ (RingHom.id K) (d * α) (map_affine_points.scaleRoots d)
      from rfl, h]
    rw [show Polynomial.eval₂ (RingHom.id K) α map_affine_points = map_affine_points.eval α from rfl, h_loc_22619, Polynomial.eval_map,
      ← Polynomial.aeval_def, minpoly.aeval, mul_zero]
  have h_le_6417 : d⁻¹ ∈ L := inv_mem (nested_eval_mem_adjoin c x q)
  have h_loc_15361 : IntermediateField.adjoin L {θ} = ⊤ := by
    rw [eq_top_iff, ← hα, IntermediateField.adjoin_simple_le_iff]
    have has_matrix_derivative_at_ratio : d ≠ 0 := hq
    have h_loc_6764 : α = algebraMap L K ⟨d⁻¹, h_le_6417⟩ * θ := by
      change α = d⁻¹ * (d * α)
      field_simp
    rw [h_loc_6764]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.mem_adjoin_simple_self L θ)
  have h_loc_4791 : IsIntegral L θ := IsIntegral.of_finite L θ
  have exists_weighted_homogeneous_monic_relation : (minpoly L θ).natDegree = (minpoly L α).natDegree := by
    rw [← IntermediateField.adjoin.finrank h_loc_4791, ← IntermediateField.adjoin.finrank h_loc_9477, h_loc_15361, hα]
  have h_loc_14067 : W.degree = (minpoly L θ).degree := by
    rw [h_le_1, Polynomial.degree_scaleRoots, h_loc_22619, Polynomial.degree_map,
      Polynomial.degree_eq_natDegree (minpoly.ne_zero h_loc_9477), Polynomial.degree_eq_natDegree (minpoly.ne_zero h_loc_4791),
      exists_weighted_homogeneous_monic_relation]
  have stable_subspace_of_commuting_span : nested_polynomial_relation c x θ W := by
    intro b hb h_loc_14724 k
    have hbl : b.map (eval_nested_mv_polynomial c x) ∈ Polynomial.lifts (algebraMap L K) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      rw [Polynomial.coeff_map]
      exact ⟨⟨_, nested_eval_mem_adjoin c x _⟩, rfl⟩
    obtain ⟨bL, hbL⟩ := (Polynomial.mem_lifts _).1 hbl
    rw [← Polynomial.coeff_map, ← hbL]
    by_cases h0 : bL = 0
    · rw [h0, Polynomial.map_zero, Polynomial.coeff_zero]
    · exfalso
      have h_loc_2962 : Polynomial.aeval θ bL = 0 := by
        rw [Polynomial.aeval_def, ← Polynomial.eval_map, hbL, ← nested_eval_eq_eval_map, h_loc_14724]
      have hle := minpoly.degree_le_of_ne_zero L θ h0 h_loc_2962
      have h1 : bL.degree ≤ b.degree := by
        rw [← Polynomial.degree_map bL (algebraMap L K), hbL]
        exact Polynomial.degree_map_le
      exact lt_irrefl _ (hle.trans_lt (h1.trans_lt (hb.trans_eq h_loc_14067)))
  refine ⟨θ, W, h_monic_35, scaled_root_bound, ?_, stable_subspace_of_commuting_span, ?_⟩
  ·
    intro has_deriv_at_radial_eval
    have hN : 0 < W.natDegree := by
      rcases Nat.eq_zero_or_pos W.natDegree with h | h
      · exfalso
        have h1 : W = 1 := Polynomial.eq_one_of_monic_natDegree_zero h_monic_35 h
        rw [h1, nested_eval_eq_eval_map, Polynomial.map_one, Polynomial.eval_one] at scaled_root_bound
        exact one_ne_zero scaled_root_bound
      · exact h
    have hlt : (Polynomial.derivative W).degree < W.degree := Polynomial.degree_derivative_lt h_monic_35.ne_zero
    have h := stable_subspace_of_commuting_span _ hlt has_deriv_at_radial_eval (W.natDegree - 1)
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hN, h_monic_35.coeff_natDegree] at h
    rw [map_mul, map_one, one_mul, map_add, map_natCast, map_one] at h
    have eva_108 : ((W.natDegree - 1 : ℕ) : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (W.natDegree - 1)
    exact eva_108 h
  ·
    intro y
    have hy : y ∈ IntermediateField.adjoin L {θ} := by rw [h_loc_15361]; exact IntermediateField.mem_top
    have hy' : y ∈ Algebra.adjoin L {θ} := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic h_loc_4791.isAlgebraic]
      exact hy
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy'
    obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).1 hy'
    obtain ⟨q', a', hq', ha'⟩ := exists_polynomial_common_denominator c x (p.map (algebraMap L K))
      (fun k => by rw [Polynomial.coeff_map]; exact com_102 _)
    refine ⟨q', a', hq', ?_⟩
    rw [nested_eval_eq_eval_map, ha', Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map,
      ← Polynomial.aeval_def]

end w_arith.V.ParametricPolynomialPresentation
