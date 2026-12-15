import P.PlaceValZero_M39549

namespace w_arith.IntermediateFieldIndependence_2.Pair

open Module FieldExtensionMeasures

theorem iterate_weight_profile_1 : cone_tangent_specialization_condition := by
  intro hL hS k F F' _ _ _ _ _ _ _ X X' g U blo_104 hdim E E' hE hle_121
  classical
  have hM := hL.intermediate_field_polynomial_condition_holds_6
  have hA := hL.to_add_valuation_1
  have hC := hL.field_algebra_condition
  have hV := hL.field_extension_condition_31
  obtain ⟨n, p, hp, hp1, hp2⟩ := hS k F F' X X' g U blo_104 hdim
  have : Module.Finite k U := Module.finite_of_finrank_pos (by omega)
  have := hL.algebraic_field_condition_1 k F
  have := hL.algebraic_field_condition_1 k F'
  have hfin : ((E.support : Set (Place_1 k F)) ∪ {P | P.valuation_pow_degree_le_of_total_degree_le p.1 ≠ 0}).Finite :=
    (Finset.finite_toSet _).union (hL.algebraic_relation k F p.1 hp1)
  obtain ⟨x, hx⟩ := hfin.infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Finset.mem_coe, Finsupp.mem_support_iff, ne_eq,
    Set.mem_ofPred_eq, not_or, not_not] at hx
  obtain ⟨h_loc_4299, hpx⟩ := hx
  have h_loc_6073 : ∀ u ∈ U, x.finrank_le_sum_local_contributions 0 u.1 := fun u hu => by
    simpa [h_loc_4299] using (hL.algebraic_extension_condition_1 k F E u.1).mp (hE (Submodule.mem_map_of_mem hu)) x
  let μ : U →ₗ[k] k :=
    { toFun := fun u => x.val (u : F × F').1
      map_add' := fun u v => by
        simp only [Submodule.coe_add, Prod.fst_add]
        exact x.has_value_at_add hM hA hC hV (h_loc_6073 u u.2) (h_loc_6073 v v.2)
      map_smul' := fun c u => by
        simp only [Submodule.coe_smul, Prod.smul_fst, RingHom.id_apply, smul_eq_mul]
        exact exists_integral_fraction_of_valuation_le_one hL x (h_loc_6073 u u.2) c }
  have h_loc_17970 : x.val p.1 ≠ 0 := value_ne_zero_of_order_zero hL x hp1 hpx
  have key : ∀ (y : Place_1 k F') (w : F') (a b : k), (∀ u ∈ U, y.finrank_le_sum_local_contributions 0 (u.2 * w)) →
      (∀ u ∈ U, a * y.val (u.2 * w) = b * x.val u.1) → b = 0 := by
    intro y w a b hw hab
    have h := (local_value_relation_pow hL U x y w a b (fun u hu => ⟨h_loc_6073 u hu, hw u hu⟩) hab n p hp).2.2
    rw [hp2, zero_mul, place_val_zero hL, mul_zero] at h
    exact pow_eq_zero_iff'.mp ((mul_eq_zero.mp h.symm).resolve_right h_loc_17970) |>.1
  have h_ne_zero_465 : ∃ u0 : U, μ u0 ≠ 0 := by
    by_contra hno
    push Not at hno
    have frame_residual : Place_1 k F' := Classical.arbitrary _
    have h := key frame_residual 0 0 1 (fun u _ => by rw [mul_zero]; exact frame_residual.local_contribution_bound_zero 0)
      (fun u hu => by rw [zero_mul, one_mul]; exact (hno ⟨u, hu⟩).symm)
    exact one_ne_zero h
  obtain ⟨u0, hu0⟩ := h_ne_zero_465
  have hsurj : Function.Surjective μ := fun c =>
    ⟨(c / μ u0) • u0, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ c hu0]⟩
  have hrank := LinearMap.finrank_range_add_finrank_ker μ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at hrank
  have h_loc_8105 : finrank k ((LinearMap.ker μ).map U.subtype) = finrank k (LinearMap.ker μ) :=
    ((LinearMap.ker μ).equivMapOfInjective U.subtype U.injective_subtype).finrank_eq.symm
  have hmem : ∀ v ∈ (LinearMap.ker μ).map U.subtype, v ∈ U ∧ x.val v.1 = 0 := by
    intro v wed_100
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp wed_100
    exact ⟨u.2, LinearMap.mem_ker.mp hu⟩
  have h_loc_11548 : ∀ v (wed_100 : v ∈ U), μ ⟨v, wed_100⟩ = 0 → v ∈ (LinearMap.ker μ).map U.subtype :=
    fun v wed_100 h0 => Submodule.mem_map.mpr ⟨⟨v, wed_100⟩, LinearMap.mem_ker.mpr h0, rfl⟩
  have hd : CartierDivisor.finrank_adjoin_le_card_of_galois_labels (Finsupp.single x (1 : ℤ) : CartierDivisor k F) = 1 := by
    unfold CartierDivisor.finrank_adjoin_le_card_of_galois_labels
    exact Finsupp.sum_single_index rfl
  refine ⟨(LinearMap.ker μ).map U.subtype, Submodule.map_subtype_le _ _, E - Finsupp.single x 1,
    by omega, by rw [CartierDivisor.total_degree_aeval_le_of_affine_1, hd]; ring, ?_, ?_⟩
  · intro f hf
    obtain ⟨v, wed_100, rfl⟩ := Submodule.mem_map.mp hf
    obtain ⟨hvU, height_cons_one_le_sum⟩ := hmem v wed_100
    rw [hL.algebraic_extension_condition_1 k F]
    intro P
    by_cases hP : P = x
    · rw [hP]
      simpa [h_loc_4299] using order_ge_one_of_val_eq_zero hL x (h_loc_6073 v hvU) height_cons_one_le_sum
    · have h1 := (hL.algebraic_extension_condition_1 k F E v.1).mp (hE (Submodule.mem_map_of_mem hvU)) P
      simpa [Finsupp.single_apply, hP, Ne.symm hP] using h1
  · refine ⟨le_trans (Submodule.map_mono (Submodule.map_subtype_le _ _)) hle_121.1, fun y => ?_⟩
    by_contra hno
    push Not at hno
    obtain ⟨v0, height_cons_one_le_sum, h_loc_12952, h_arg_8915⟩ := hle_121.2 y
    obtain ⟨wei_121, h_arg_4095, rfl⟩ := Submodule.mem_map.mp height_cons_one_le_sum
    simp only [LinearMap.snd_apply] at h_loc_12952 h_arg_8915
    have to_homogeneous_elimination_data := y.homogeneous_reduction_ne_zero hL.algebraic_extension_condition_3
    set z : F' := y.exists_bounded_homogeneous_reduction ^ (E' y) with hz
    have h_loc_6599 : z ≠ 0 := zpow_ne_zero _ to_homogeneous_elimination_data
    have h_loc_13507 : y.valuation_pow_degree_le_of_total_degree_le z = E' y := by
      rw [hz, y.valuation_exponent_zpow_1 hM to_homogeneous_elimination_data, y.rec_101 hL.algebraic_extension_condition_3, mul_one]
    have h_loc_1270 : ∀ u ∈ U, y.finrank_le_sum_local_contributions 0 (u.2 * z) := fun u hu => by
      have h1 := (hL.algebraic_extension_condition_1 k F' E' u.2).mp (hle_121.1 (Submodule.mem_map_of_mem hu)) y
      simpa using y.place_bound_const_mul hM h1 (Or.inr h_loc_13507.ge)
    let lam : U →ₗ[k] k :=
      { toFun := fun u => y.val ((u : F × F').2 * z)
        map_add' := fun u v => by
          simp only [Submodule.coe_add, Prod.snd_add, add_mul]
          exact y.has_value_at_add hM hA hC hV (h_loc_1270 u u.2) (h_loc_1270 v v.2)
        map_smul' := fun c u => by
          simp only [Submodule.coe_smul, Prod.smul_snd, smul_mul_assoc, RingHom.id_apply,
            smul_eq_mul]
          exact exists_integral_fraction_of_valuation_le_one hL y (h_loc_1270 u u.2) c }
    have h_le_5226 : ∀ u : U, (u : F × F') ∈ (LinearMap.ker μ).map U.subtype → lam u = 0 := by
      intro u hu
      change y.val ((u : F × F').2 * z) = 0
      by_cases h0 : (u : F × F').2 = 0
      · rw [h0, zero_mul, place_val_zero hL]
      · apply val_eq_zero_of_order_ge_one hL
        have eva_108 := hno _ (Submodule.mem_map_of_mem hu) h0
        have has_independent_restrictions := (hL.algebraic_extension_condition_1 k F' E' (u : F × F').2).mp
          (hle_121.1 (Submodule.mem_map_of_mem u.2)) y
        rw [y.filtration_iff_le_valuation h0] at has_independent_restrictions
        simp only [LinearMap.snd_apply] at eva_108
        refine Or.inr ?_
        rw [hM k F' y _ _ h0 h_loc_6599, h_loc_13507]
        omega
    have h_le_6593 : y.val (wei_121.2 * z) ≠ 0 := by
      apply value_ne_zero_of_order_zero hL y (mul_ne_zero h_loc_12952 h_loc_6599)
      rw [hM k F' y _ _ h_loc_12952 h_loc_6599, h_loc_13507, h_arg_8915]
      ring
    have hab : ∀ u ∈ U, μ u0 * y.val (u.2 * z) = lam u0 * x.val u.1 := by
      intro u hu
      have h1 : μ (μ u0 • ⟨u, hu⟩ - μ ⟨u, hu⟩ • u0) = 0 := by
        rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
      have h2 := h_le_5226 _ (h_loc_11548 _ (Submodule.coe_mem (μ u0 • ⟨u, hu⟩ - μ ⟨u, hu⟩ • u0)) h1)
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, sub_eq_zero] at h2
      have e1 : lam ⟨u, hu⟩ = y.val (u.2 * z) := rfl
      have e2 : μ ⟨u, hu⟩ = x.val u.1 := rfl
      rw [e1, e2] at h2
      rw [h2, mul_comm]
    have hb := key y z (μ u0) (lam u0) h_loc_1270 hab
    have h3 := hab wei_121 h_arg_4095
    rw [hb, zero_mul] at h3
    exact h_le_6593 ((mul_eq_zero.mp h3).resolve_left hu0)

end w_arith.IntermediateFieldIndependence_2.Pair
