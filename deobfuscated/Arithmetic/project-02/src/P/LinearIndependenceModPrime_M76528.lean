import P.ExistsRealInvertibleIntertwiner_M04453

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights

open scoped Classical

open FiniteFieldSet in
theorem linear_independence_mod_prime : modular_independence_hypothesis := by
  intro _ _ h_loc_19178 h_mem_2232 hDL L Ω F _ _ _ _ _ _ t hB X b S M hM T hT
  obtain ⟨D, hcov, commuting_matrix_polynomial_relation⟩ := h_mem_2232 L Ω F S T hT
  obtain ⟨sp, over_object⟩ := commuting_matrix_polynomial_relation M
  obtain ⟨p, hp⟩ := h_loc_19178 L Ω F t hB X b S M hM T hT
  obtain ⟨h_le_7000, h_loc_20637⟩ := hDL L Ω F t hB X b S M hM T D sp p hT hcov (over_object p)
  have h_loc_5876 := hM.toCompatibleValuationReductions
  have h_loc_18059 : ∀ β : D.induced_field_family.monodromy_comparison_condition, (S.adj_100 (S.uniform_test_estimate T β)).1 ∈ T → (M.exists_real_invertible_intertwiner D sp p).par β = p (S.uniform_test_estimate T β) :=
    fun β h => if_pos h
  have h_loc_13267 : ∀ β : D.induced_field_family.monodromy_comparison_condition, (S.adj_100 (S.uniform_test_estimate T β)).1 ∉ T → (M.exists_real_invertible_intertwiner D sp p).par β = M.par (S.uniform_test_estimate T β) :=
    fun β h => if_neg h
  have hfv : ∀ η : S.monodromy_comparison_condition, η ∈ S.filtration_data_of_injective_cast → (S.adj_100 η).1 ∈ T → S.nonproportional_of_distinct_unit_residues η ≠ η → ∃ c : Ω, M.v (S.nonproportional_of_distinct_unit_residues η).1 (p η) = b.1 c ∧
      c ≠ 0 ∧ b.1 c < 1 ∧ eta_100 (b.1 c) = M.value_direct_sum_ge_log_card η ∧ p η * p (S.nonproportional_of_distinct_unit_residues η) = algebraMap Ω F c := by
    intro η hη hj eva_108
    obtain ⟨c, hc0, hc1, hlg, hpc⟩ := (hp η hη hj).2 eva_108
    have pairing_neg_left : S.nonproportional_of_distinct_unit_residues η ∈ S.filtration_data_of_injective_cast := (residue_partner_eq_or_mem S η).resolve_left eva_108
    have h_loc_7991 : (S.adj_100 (S.nonproportional_of_distinct_unit_residues η)).1 ∈ T := by rw [residue_comparison_fst_eq]; exact hj
    have h1 : M.v (S.nonproportional_of_distinct_unit_residues η).1 (p (S.nonproportional_of_distinct_unit_residues η)) = 1 := ((hp _ pairing_neg_left h_loc_7991).1).2.1
    refine ⟨c, ?_, hc0, hc1, hlg, hpc⟩
    have := congrArg (M.v (S.nonproportional_of_distinct_unit_residues η).1) hpc
    rw [Valuation.map_mul, h1, mul_one, h_loc_5876.ext] at this
    exact this
  have h_mem_596 : ∀ β : D.induced_field_family.monodromy_comparison_condition, (S.adj_100 (S.uniform_test_estimate T β)).1 ∈ T →
      (β ∈ D.induced_field_family.filtration_data_of_injective_cast ↔ S.nonproportional_of_distinct_unit_residues (S.uniform_test_estimate T β) ≠ S.uniform_test_estimate T β) := by
    intro β hj
    have hf : S.uniform_test_estimate T (D.adj_100 β) = S.nonproportional_of_distinct_unit_residues (S.uniform_test_estimate T β) := (D.spec β).trans (next_of_adjoint_mem hj)
    rw [D.induced_field_family.mem_moved_set_iff_1]
    constructor
    · intro h e; apply h; apply uniform_test_injective; exact hf.trans e
    · intro h e; apply h; rw [← hf]; exact congrArg (S.uniform_test_estimate T) e
  have h_loc_11192 : ∀ β : D.induced_field_family.monodromy_comparison_condition, (S.adj_100 (S.uniform_test_estimate T β)).1 ∉ T → (β ∈ D.induced_field_family.filtration_data_of_injective_cast ↔ S.uniform_test_estimate T β ∈ S.filtration_data_of_injective_cast) := by
    intro β hj
    have hf : S.uniform_test_estimate T (D.adj_100 β) = S.adj_100 (S.uniform_test_estimate T β) := (D.spec β).trans (next_of_not_mem hj)
    rw [D.induced_field_family.mem_moved_set_iff_1, S.mem_moved_set_iff_1]
    constructor
    · intro h e; apply h; apply uniform_test_injective; exact hf.trans e
    · intro h e; apply h; rw [← hf]; exact congrArg (S.uniform_test_estimate T) e
  let e : (M.exists_real_invertible_intertwiner D sp p).TaggedMatrixPreservation M :=
    { ι := ⟨Subtype.val, Subtype.val_injective⟩
      up := ⟨S.uniform_test_estimate T, uniform_test_injective⟩
      fst := fun _ => rfl
      exists_theta_mem_mul_with_smul_identity := by
        intro β' i h
        obtain ⟨j, P⟩ := β'
        obtain ⟨i, hi⟩ := i
        change j = i at h
        subst h
        exact ⟨⟨⟨_, hi⟩, P⟩, rfl⟩
      prime_matrix_condition_of_siegel_geometry := fun _ => rfl
      v := fun _ => rfl
      ord := fun _ _ => rfl }
  have h_loc_7376 : CompatibleValuationReductions b.1 (M.exists_real_invertible_intertwiner D sp p).toResidueValuationFamily :=
    { ext := fun i c => h_loc_5876.ext i.1 c
      inj := fun i j h => Subtype.ext (h_loc_5876.inj (h : M.v i.1 = M.v j.1))
      residue_reduction_add := fun i => h_loc_5876.residue_reduction_add i.1
      reduce_prime_pow_mul := fun i => h_loc_5876.reduce_prime_pow_mul i.1
      map_algebra_map_eq_algebra_map_residue := fun i => h_loc_5876.map_algebra_map_eq_algebra_map_residue i.1
      ad_mul_vec_eq_zero_map := fun i => h_loc_5876.ad_mul_vec_eq_zero_map i.1
      exists_at_valuation := fun i => h_loc_5876.exists_at_valuation i.1
      frame := fun i => h_loc_5876.frame i.1 }
  have to_homogeneous_elimination_data : ∀ β : D.induced_field_family.monodromy_comparison_condition, (M.exists_real_invertible_intertwiner D sp p).par β ∈ (M.exists_real_invertible_intertwiner D sp p).Pol_101 β ∧
      β.2.valuation_pow_degree_le_of_total_degree_le ((M.exists_real_invertible_intertwiner D sp p).red β.1 ((M.exists_real_invertible_intertwiner D sp p).par β)) = 1 ∧
      (β ∈ D.induced_field_family.filtration_data_of_injective_cast → ∃ c, c ≠ 0 ∧ b.1 c < 1 ∧
        (M.exists_real_invertible_intertwiner D sp p).par β * (M.exists_real_invertible_intertwiner D sp p).par (D.induced_field_family.adj_100 β) = algebraMap Ω F c) := by
    intro β
    by_cases hj : (S.adj_100 (S.uniform_test_estimate T β)).1 ∈ T
    · have hf : S.uniform_test_estimate T (D.adj_100 β) = S.nonproportional_of_distinct_unit_residues (S.uniform_test_estimate T β) := (D.spec β).trans (next_of_adjoint_mem hj)
      have hη := mem_marked_fiber_of_fst_mem (η := S.uniform_test_estimate T β) β.1.2 hj
      obtain ⟨⟨hs1, det_eq_weight_two_minor, h_le_7763⟩, -⟩ := hp _ hη hj
      have h_le_6051 : M.v (S.nonproportional_of_distinct_unit_residues (S.uniform_test_estimate T β)).1 (p (S.uniform_test_estimate T β)) ≤ 1 := by
        by_cases eva_108 : S.nonproportional_of_distinct_unit_residues (S.uniform_test_estimate T β) = S.uniform_test_estimate T β
        · rw [eva_108, det_eq_weight_two_minor]
        · obtain ⟨c, hc, -, hc1, -⟩ := hfv _ hη hj eva_108
          rw [hc]; exact hc1.le
      rw [h_loc_18059 β hj]
      refine ⟨⟨fun x hx => hs1 x (((over_object p β x).trans (iff_of_eq (if_pos hj))).mp hx), det_eq_weight_two_minor.le, ?_⟩, h_le_7763, ?_⟩
      · change M.v (S.uniform_test_estimate T (D.adj_100 β)).1 (p (S.uniform_test_estimate T β)) ≤ 1
        rw [hf]; exact h_le_6051
      · intro hb
        obtain ⟨c, -, hc0, hc1, -, hpc⟩ := hfv _ hη hj ((h_mem_596 β hj).mp hb)
        have hj2 : (S.adj_100 (S.uniform_test_estimate T (D.adj_100 β))).1 ∈ T := by rw [hf, residue_comparison_fst_eq]; exact hj
        refine ⟨c, hc0, hc1, ?_⟩
        change p (S.uniform_test_estimate T β) * (M.exists_real_invertible_intertwiner D sp p).par (D.adj_100 β) = _
        rw [h_loc_18059 _ hj2, hf]
        exact hpc
    · have hf : S.uniform_test_estimate T (D.adj_100 β) = S.adj_100 (S.uniform_test_estimate T β) := (D.spec β).trans (next_of_not_mem hj)
      obtain ⟨⟨hs1, det_eq_weight_two_minor, h_le_7763⟩, h_le_1065, h_le_6222⟩ := hM.par (S.uniform_test_estimate T β)
      rw [h_loc_13267 β hj]
      refine ⟨⟨fun x hx => hs1 x (((over_object p β x).trans (iff_of_eq (if_neg hj))).mp hx), det_eq_weight_two_minor, ?_⟩, h_le_1065, ?_⟩
      · change M.v (S.uniform_test_estimate T (D.adj_100 β)).1 (M.par (S.uniform_test_estimate T β)) ≤ 1
        rw [hf]; exact h_le_7763
      · intro hb
        obtain ⟨c, hc0, hc1, hpc⟩ := h_le_6222 ((h_loc_11192 β hj).mp hb)
        have hj2 : (S.adj_100 (S.uniform_test_estimate T (D.adj_100 β))).1 ∉ T := by rw [hf, S.pointwise_refl_eq_1]; exact β.1.2
        refine ⟨c, hc0, hc1, ?_⟩
        change M.par (S.uniform_test_estimate T β) * (M.exists_real_invertible_intertwiner D sp p).par (D.adj_100 β) = _
        rw [h_loc_13267 _ hj2, hf]
        exact hpc
  refine ⟨D.induced_field_family, M.exists_real_invertible_intertwiner D sp p, e, ⟨h_loc_7376, h_le_7000, to_homogeneous_elimination_data, h_loc_20637⟩, ?_, ?_, fun β => D.spec β, ?_⟩
  · intro i
    constructor
    · intro h; exact ⟨⟨i, h⟩, rfl⟩
    · rintro ⟨i', rfl⟩; exact i'.2
  · show Fintype.card {i // i ∉ T} + T.ncard = Fintype.card S.ι
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Set.ncard_add_ncard_compl T, add_comm]
    congr 1
  · intro β hb
    change eta_100 (M.v (S.uniform_test_estimate T (D.adj_100 β)).1 ((M.exists_real_invertible_intertwiner D sp p).par β)) =
      if (S.adj_100 (S.uniform_test_estimate T β)).1 ∈ T then M.value_direct_sum_ge_log_card (S.uniform_test_estimate T β) else M.sum_nat_abs_coeff_le (S.uniform_test_estimate T β)
    by_cases hj : (S.adj_100 (S.uniform_test_estimate T β)).1 ∈ T
    · have hf : S.uniform_test_estimate T (D.adj_100 β) = S.nonproportional_of_distinct_unit_residues (S.uniform_test_estimate T β) := (D.spec β).trans (next_of_adjoint_mem hj)
      have hη := mem_marked_fiber_of_fst_mem (η := S.uniform_test_estimate T β) β.1.2 hj
      obtain ⟨c, hc, -, -, hlg, -⟩ := hfv _ hη hj ((h_mem_596 β hj).mp hb)
      rw [if_pos hj, hf, h_loc_18059 β hj, hc, hlg]
    · have hf : S.uniform_test_estimate T (D.adj_100 β) = S.adj_100 (S.uniform_test_estimate T β) := (D.spec β).trans (next_of_not_mem hj)
      rw [if_neg hj, hf, h_loc_13267 β hj]
      rfl

end w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights
