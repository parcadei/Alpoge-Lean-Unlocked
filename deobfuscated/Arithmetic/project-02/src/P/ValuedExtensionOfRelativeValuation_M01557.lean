import P.GradedOperatorExpansion_M36065
import P.ExistsPeriodEndomorphism_M49711

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights

open Module
open scoped NNReal Classical

theorem valued_extension_of_relative_valuation : local_place_condition_2 := by
  intro G K hL hI L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ c hc
  have hC := G.has_100
  have hR := G.valuation_group_data.mean L Ω t hB
  have cp := zero_le.trans_lt (hc.2 hβ)
  have c0 : c ≠ 0 := (map_ne_zero _).mp cp.ne'
  have cF : algebraMap Ω F c ≠ 0 := (map_ne_zero _).mpr c0
  obtain ⟨m, hm, -⟩ := K.middle L Ω F t hB X b S M hM β c c0 hc
  obtain ⟨R, V, hW, hz⟩ := (G.pow_dvd_of_mem_sup_span L Ω F t hB b m _ hm.1).2.2.2
  obtain ⟨i⟩ := R.pos
  obtain ⟨rfl, map_zeta_ratio_inv_action⟩ := hz i
  have determinant_product_equations_of_fintype := (hW.frame i).2
  rw [map_zeta_ratio_inv_action] at determinant_product_equations_of_fintype
  let E := IntermediateField.adjoin L {(R.X i).x}
  let A : Submonoid F :=
    { carrier := {a | ∃ e : Ω, V.v i (e • a) = 1 ∧ V.red i (e • a) ∈ E}
      one_mem' := ⟨1, by simp, by rw [one_smul, hW.pow_succ_le_sup]; exact one_mem E⟩
      mul_mem' := fun ⟨e, h1, h2⟩ ⟨e', h3, h4⟩ => ⟨e * e', by rw [← smul_mul_smul_comm, map_mul, h1, h3, one_mul], by
        rw [← smul_mul_smul_comm, hW.reduce_prime_pow_mul _ _ _ h1.le h3.le]
        exact mul_mem h2 h4⟩ }
  have zp : ∀ a ∈ A, ∀ j : ℤ, a ^ j ∈ A := by
    rintro a ⟨e, h1, h2⟩ j
    have e1 : e ^ j • a ^ j = (e • a) ^ j := by rw [Algebra.smul_def, Algebra.smul_def, mul_zpow, map_zpow₀]
    exact ⟨e ^ j, by rw [e1, map_zpow₀, h1, one_zpow], by rw [e1, hW.residue_zpow_1 h1]; exact zpow_mem h2 j⟩
  have mab_100 : ∀ (e : Ω) a, V.v i (e • a - 1) < 1 → a ∈ A := fun e a h =>
    have h1 := x_loc_7.valuation_eq_one_of_sub_one_lt_one_3 _ h
    ⟨e, h1, by rw [(hW.witt_reduction_eq_iff h1.le (map_one _).le).mpr h, hW.pow_succ_le_sup]; exact one_mem E⟩
  have lin : ∀ ξ, M.par β - algebraMap Ω F ξ ∈ A := fun ξ => by
    rcases le_or_gt (b.1 (ξ / c)) 1 with h | h
    · obtain ⟨l, hl⟩ := hR.residue b _ h
      have e1 : c⁻¹ • (M.par β - algebraMap Ω F ξ) = M.par β / algebraMap Ω F c - algebraMap Ω F (ξ / c) := by
        rw [Algebra.smul_def, map_inv₀, map_div₀]
        field_simp
      refine ⟨c⁻¹, by rw [e1, (hm.1 _).2, max_eq_left h], ?_⟩
      rw [e1, hW.red_sub hm.1.valuation_eq_one_of_presentation.le ((hW.ext i _).le.trans h), determinant_product_equations_of_fintype, hW.reduction_eq_of_close (b.valuation_algebra_map_le_one l) hl]
      exact sub_mem (IntermediateField.mem_adjoin_simple_self L _) (E.algebraMap_mem l)
    · have h_loc_24935 : algebraMap Ω F ξ ≠ 0 := (map_ne_zero _).mpr fun e => by simp [e] at h
      refine mab_100 (-ξ⁻¹) _ ?_
      rw [show (-ξ⁻¹) • (M.par β - algebraMap Ω F ξ) - 1 = (-(ξ / c)⁻¹) •     (M.par β / algebraMap Ω F c) by
        simp only [Algebra.smul_def, map_neg, map_inv₀, map_div₀]
        field_simp
        ring, hW.valuation_smul, hm.1.valuation_eq_one_of_presentation, mul_one, Valuation.map_neg, map_inv₀]
      exact inv_lt_one_of_one_lt₀ h
  obtain ⟨pt, exists_ad_nilpotent_eigenvector_of_row_pairings⟩ := hL L (R.K i) (R.X i).x (eq_top_iff.mpr fun y _ => by
    obtain ⟨f, hf, rfl⟩ := hW.exists_at_valuation i y
    rcases hf.eq_or_lt with h | h
    swap
    · exact (hW.ad_mul_vec_eq_zero_map i f hf).mpr h ▸ zero_mem _
    obtain ⟨e, k, n, u, he, -, -, hu, complex_linear_part_basis, -⟩ := K.factor L Ω F t hB X b S M hM β f fun e => by simp [e] at h
    have u1 := (hI L Ω F t hB X b S M hM β c _ c0 hc hm).1 u hu.local_section_valuation_estimate
    rw [β.2.transfer_of_surjective_reindexing hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 (c := 1) (by simpa using (hu.2 β (.inl rfl)).2),
      map_one, map_one] at u1
    obtain ⟨d, h1, h2⟩ : f ∈ A := by
      rw [complex_linear_part_basis, Algebra.smul_def]
      exact A.mul_mem (mab_100 e⁻¹ _ (by simp [Algebra.smul_def, he])) (A.mul_mem (A.mul_mem
        (zp _ (by simpa using lin 0) k) (A.prod_mem fun ξ _ => zp _ (lin ξ) _)) (mab_100 1 u (by rwa [one_smul])))
    obtain ⟨l, analytic_at_of_local_condition, -, hl⟩ := hW.exists_residue_smul_reduction hR (e := d) (by rwa [hW.valuation_smul, h, mul_one] at h1) hf
    simpa [hl, analytic_at_of_local_condition] using mul_mem (E.algebraMap_mem l⁻¹) h2)
  choose! r hr using hR.residue b
  refine ⟨⟨R.K i, R.X i, pt, exists_ad_nilpotent_eigenvector_of_row_pairings, V.v i, V.red i, V.z i, fun x => if b.1 c < b.1 (x.val (M.par β)) then none
    else some (r (x.val (M.par β) / c))⟩, hc, hm, ⟨fun _ => hW.ext i, fun _ _ _ => rfl, fun _ => hW.residue_reduction_add i,
      fun _ => hW.reduce_prime_pow_mul i, fun _ => hW.map_algebra_map_eq_algebra_map_residue i, fun _ => hW.ad_mul_vec_eq_zero_map i, fun _ => hW.exists_at_valuation i,
      fun _ => hW.frame i⟩, map_zeta_ratio_inv_action, fun x _ => by simp, fun x _ l => ?_⟩
  dsimp only
  split_ifs with h
  · refine iff_of_false id fun h1 => ?_
    have := b.1.map_add_le h1.le (b.valuation_algebra_map_le_one l)
    rw [sub_add_cancel, map_div₀, div_le_one₀ cp] at this
    exact this.not_gt h
  · have h1 := hr (x.val (M.par β) / c) (by rw [map_div₀, div_le_one₀ cp]; exact not_lt.mp h)
    refine ⟨fun e => Option.some.inj e ▸ h1, fun h2 => congrArg some (not_not.mp fun e => ?_)⟩
    have := b.1.map_sub_lt h2 h1
    rw [sub_sub_sub_cancel_left, ← map_sub, b.modular_multiplier_eq_one (sub_ne_zero.mpr e)] at this
    exact lt_irrefl _ this

end w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights
