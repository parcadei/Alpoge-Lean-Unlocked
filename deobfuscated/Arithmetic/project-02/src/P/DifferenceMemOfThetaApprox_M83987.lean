import P.GradedCoefficientSystem_M40050
import P.ValuationEqExpNegOrder_M32220

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate

open scoped Classical

namespace CoordinateSupport

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem exists_linear_coeff_functional (X : Frame k F) (n : ℤ) (z : F) (P : Place_1 k F) (i : ℤ)
    (h1 : ∀ i f g, P.exists_nonzero_coeff_expansion z i (f + g) = P.exists_nonzero_coeff_expansion z i f + P.exists_nonzero_coeff_expansion z i g)
    (h2 : ∀ i (c : k) f, P.exists_nonzero_coeff_expansion z i (c • f) = c * P.exists_nonzero_coeff_expansion z i f) :
    ∃ φ : F →ₗ[k] k, ∀ q, φ q = eval_two_relation_of_algebraic_coefficients X n z P i q :=
  ⟨{ toFun := eval_two_relation_of_algebraic_coefficients X n z P i
     map_add' := fun f g => by simp only [eval_two_relation_of_algebraic_coefficients, add_div, h1]
     map_smul' := fun c f => by simp only [eval_two_relation_of_algebraic_coefficients, smul_div_assoc, h2, RingHom.id_apply, smul_eq_mul] },
    fun _ => rfl⟩

variable [IsCurveFunctionField k F]

theorem local_bound_const_mul_1 (hC : Bou_101) (P : Place_1 k F) {m : ℤ} (c : k) {f : F} (hf : P.finrank_le_sum_local_contributions m f) :
    P.finrank_le_sum_local_contributions m (c • f) := by
  by_cases hc : c = 0
  · rw [hc, zero_smul]
    exact P.local_contribution_bound_zero m
  · rw [Algebra.smul_def]
    rcases hf with hf | hf
    · exact Or.inl (by simp [hf])
    · exact Or.inr (by rw [P.valuation_mul_constant hC.intermediate_field_polynomial_condition_holds_6 hC.field_algebra_condition hc]; exact hf)

theorem frame_local_order_bound (hC : Bou_101) (X : Frame k F) (n : ℤ) {x P : Place_1 k F} (hxP : x ≠ P) (m : ℤ)
    {f : F} (hf : f ∈ X.R n (Finsupp.single x m)) : P.finrank_le_sum_local_contributions (-(n * X.K P)) f := by
  rw [Frame.R, hC.algebraic_extension_condition_1 k F] at hf
  simpa [Finsupp.single_apply, hxP] using hf P

theorem exists_local_germ_of_order_one (hC : Bou_101) (h_loc_21030 : local_expansion_and_residue_laws) (X : Frame k F) {n : ℤ} (hg : 2 ≤ prime_matrix_condition_of_siegel_geometry k F)
    (hn : 2 ≤ n) (P : Place_1 k F) (z : F) (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) : ∃ e, LocalGermData X n P z e := by
  obtain ⟨h1, -, h3, h4, h5, -, -, -, h_loc_102, -⟩ := h_loc_21030 k F X P z hz
  have hDz : X.D z ≠ 0 := X.deriv_ne_zero_of_order_one_1 hC.field_algebra_condition hC.continuous_polynomial_eq hC.field_algebra_condition_10 P hz
  have has_independent_restrictions := fun (i : ℤ) (f : F) => (h_loc_102 n i f).trans (h5 i _)
  have house_zero_2 : X.R 1 (-(n • X.K)) = ⊥ := by
    show galois_double_theta_translate k _ = ⊥
    refine hC.field_algebra_compatibility k F _ ?_
    have hg' : (2 : ℤ) ≤ prime_matrix_condition_of_siegel_geometry k F := by exact_mod_cast hg
    rw [CartierDivisor.support_partial_degree_add, CartierDivisor.neg_label_value, CartierDivisor.integral_relation_over_fraction_field, CartierDivisor.integral_relation_over_fraction_field, hC.algebraic_extension_condition_2 k F X]
    nlinarith
  suffices h : ∀ j : ℕ, ∃ f : F, f ∈ X.R n (Finsupp.single P ((j : ℤ) + 1)) ∧
      ∀ i, eval_two_relation_of_algebraic_coefficients X n z P (polynomial_family_relation_of_det_bound i) f = if i = j then 1 else 0 by
    choose e he using h
    exact ⟨e, he⟩
  intro j
  obtain ⟨f, hf1, hf2⟩ := (hC.dual_intermediate_field_bound k F X (n • X.K) {P} fun _ => z ^ polynomial_family_relation_of_det_bound j * X.D z ^ n).mpr (by
    intro q hq
    rw [house_zero_2, Submodule.mem_bot] at hq
    rw [hq, Finset.sum_singleton, mul_zero]
    have h0 := (hC.field_algebra_condition_23 k F X P 0 0 0).1
    rw [add_zero] at h0
    linear_combination -h0)
  have hd := hf1 P (Finset.mem_singleton_self P)
  rw [Finsupp.smul_apply, smul_eq_mul, show -(n * X.K P) = 0 - n * X.K P by ring, has_independent_restrictions] at hd
  have hsplit : f / X.D z ^ n = (f - z ^ polynomial_family_relation_of_det_bound j * X.D z ^ n) / X.D z ^ n + z ^ polynomial_family_relation_of_det_bound j * algebraMap k F 1 := by
    rw [map_one, mul_one, sub_div, mul_div_assoc, div_self (zpow_ne_zero n hDz), mul_one, sub_add_cancel]
  have h_loc_16179 : ∀ l < 0, P.exists_nonzero_coeff_expansion z l (f / X.D z ^ n) = if l = polynomial_family_relation_of_det_bound j then 1 else 0 := by
    intro l hl
    rw [hsplit, h1, hd l hl, h3, h4, zero_add]
    simp only [sub_eq_zero]
  refine ⟨f, ?_, fun i => ?_⟩
  · rw [Frame.R, hC.algebraic_extension_condition_1 k F]
    intro P'
    by_cases hP' : P' = P
    · rw [hP']
      have hE : (n • X.K + Finsupp.single P ((j : ℤ) + 1)) P = n * X.K P - polynomial_family_relation_of_det_bound j := by
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same, polynomial_family_relation_of_det_bound]
        ring
      rw [hE, show -(n * X.K P - polynomial_family_relation_of_det_bound j) = polynomial_family_relation_of_det_bound j - n * X.K P by ring, has_independent_restrictions]
      intro l hl
      rw [h_loc_16179 l (by unfold polynomial_family_relation_of_det_bound at hl; omega), ite_eq_right_iff]
      exact fun h' => absurd h' (by omega)
    · have hE : (n • X.K + Finsupp.single P ((j : ℤ) + 1)) P' = (n • X.K) P' := by
        simp [Ne.symm hP']
      rw [hE]
      exact hf2 P' (by simpa using hP')
  · change P.exists_nonzero_coeff_expansion z (polynomial_family_relation_of_det_bound i) (f / X.D z ^ n) = _
    rw [h_loc_16179 _ (by unfold polynomial_family_relation_of_det_bound; omega)]
    by_cases hij : i = j <;> simp [hij, polynomial_family_relation_of_det_bound]

theorem difference_mem_of_theta_approx (hC : Bou_101) (h_loc_21030 : local_expansion_and_residue_laws) (hL : integral_matrix_condition_1) (X : Frame k F) (n : ℤ)
    {d : Derivation ℤ k k} {a : Derivation ℤ F F} {D : Finset (Place_1 k F)} {z : Place_1 k F → F} {N : ℕ}
    {e : Place_1 k F → ℕ → F} (hl : CompatibleReductionLift d a) (hp : derivation_place_condition a D z N) (he : ∀ P ∈ D, LocalGermData X n P (z P) (e P))
    {h : F} (hh : h ∈ X.R n 0) :
    exists_simple_lie_retract X n a h - ∑ x ∈ D, ∑ j ∈ Finset.range N, eval_two_relation_of_algebraic_coefficients X n (z x) x (polynomial_family_relation_of_det_bound j) (exists_simple_lie_retract X n a h) • e x j ∈ X.R n 0 := by
  rw [Frame.R, hC.algebraic_extension_condition_1 k F] at hh ⊢
  have hE : ∀ P : Place_1 k F, (n • X.K + 0) P = n * X.K P := fun P => by simp
  simp only [hE] at hh ⊢
  obtain ⟨-, hLP⟩ := hL k F X d a hl
  intro P
  by_cases hP : P ∈ D
  · obtain ⟨hz, h_loc_6042⟩ := hp.1 P hP
    obtain ⟨h1, h2, -, -, h5, -, -, -, h_loc_102, -⟩ := h_loc_21030 k F X P (z P) hz
    have has_independent_restrictions := fun (i : ℤ) (f : F) => (h_loc_102 n i f).trans (h5 i _)
    have hei_109 := ((hLP P (z P) hz).1 N h_loc_6042 (-(n * X.K P)) h (hh P)).2 n
    rw [show -(n * X.K P) - (N : ℤ) = -(N : ℤ) - n * X.K P by ring, has_independent_restrictions] at hei_109
    rw [show -(n * X.K P) = 0 - n * X.K P by ring, has_independent_restrictions]
    intro l hlo_200
    obtain ⟨j', rfl⟩ : ∃ j' : ℕ, l = polynomial_family_relation_of_det_bound j' := ⟨(-l - 1).toNat, by unfold polynomial_family_relation_of_det_bound; omega⟩
    obtain ⟨φ, hφ⟩ := exists_linear_coeff_functional X n (z P) P (polynomial_family_relation_of_det_bound j') h1 h2
    change eval_two_relation_of_algebraic_coefficients X n (z P) P (polynomial_family_relation_of_det_bound j') _ = 0
    rw [← hφ, map_sub, map_sum]
    simp only [map_sum, map_smul, smul_eq_mul]
    simp only [hφ]
    rw [Finset.sum_eq_single P (fun x hx hxP => Finset.sum_eq_zero fun j _ => ?_) (fun h' => absurd hP h')]
    · simp only [(he P hP _).2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
      split_ifs with hj
      · exact sub_self _
      · rw [sub_zero]
        exact hei_109 _ (by rw [Finset.mem_range, not_lt] at hj; unfold polynomial_family_relation_of_det_bound; omega)
    · have h0 := frame_local_order_bound hC X n hxP _ (he x hx j).1
      rw [show -(n * X.K P) = 0 - n * X.K P by ring, has_independent_restrictions] at h0
      rw [show eval_two_relation_of_algebraic_coefficients X n (z P) P (polynomial_family_relation_of_det_bound j') (e x j) = 0 from h0 _ (by unfold polynomial_family_relation_of_det_bound; omega), mul_zero]
  · have hz := P.rec_101 hC.algebraic_extension_condition_3
    have h_linIndep_16 := (((hLP P P.exists_bounded_homogeneous_reduction hz).2.1 (hp.2 P hP)) h).2 n (hh P)
    refine P.local_bound_sub hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 h_linIndep_16 (P.local_bound_sum hC.to_add_valuation_1 _ _ _ fun x hx =>
      P.local_bound_sum hC.to_add_valuation_1 _ _ _ fun j _ => local_bound_const_mul_1 hC P _ ?_)
    exact frame_local_order_bound hC X n (ne_of_mem_of_not_mem hx hP) _ (he x hx j).1

end CoordinateSupport

theorem integral_matrix_normal_form_condition_holds : integral_matrix_normal_form_condition := by
  intro hC h_loc_21030 hL k F _ _ _ _ X n
  refine ⟨fun hg hn P z hz => CoordinateSupport.exists_local_germ_of_order_one hC h_loc_21030 X hg hn P z hz, ?_⟩
  intro d a D z N e r q hl hp he hq
  have hmem : ∀ i, ∃ m : Fin r → k, ∑ j, m j • q j =
      exists_simple_lie_retract X n a (q i) - ∑ x ∈ D, ∑ j ∈ Finset.range N, eval_two_relation_of_algebraic_coefficients X n (z x) x (polynomial_family_relation_of_det_bound j) (exists_simple_lie_retract X n a (q i)) • e x j := by
    intro i
    rw [← Submodule.mem_span_range_iff_exists_fun, hq]
    refine CoordinateSupport.difference_mem_of_theta_approx hC h_loc_21030 hL X n hl hp he ?_
    rw [← hq]
    exact Submodule.subset_span ⟨i, rfl⟩
  choose m hm using hmem
  refine ⟨_, m, fun i => ?_, rfl⟩
  simp only [hm i, sub_add_cancel]

end w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate
