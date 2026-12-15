import P.RationalUltrascale_M62789

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Loc

open Module IntermediateFieldIndependence_2 Val
open scoped NNReal Classical

theorem valuation_matrix_bound_holds : valuation_matrix_bound_4 := by
  intro T L Ω F _ _ _ _ _ _ t hB X β _ s b hb w hw φ hφ
  have : CharZero Ω := IsCurveFunctionField.field_identity_eq (F := F)
  have wed_100 := T.exists_map_of_projective_relations.base_witness_eq L Ω t hB β
  have hz : ∀ (ν : Valuation F ℝ≥0) (c e : Ω), e ≠ 0 → (∀ a, ν (algebraMap Ω F a) = β.1 a) →
      ν (φ / X.D ((X.x - algebraMap Ω F c) / algebraMap Ω F e) ^ (w : ℤ)) = ν φ * β.1 e ^ w := by
    intro ν c e he hν
    have hD : X.D ((X.x - algebraMap Ω F c) / algebraMap Ω F e) = algebraMap Ω F e⁻¹ := by
      rw [div_eq_mul_inv, ← map_inv₀, mul_comm, ← Algebra.smul_def, Derivation.map_smul, map_sub, X.hD,
        Derivation.map_algebraMap, sub_zero, Algebra.smul_def, mul_one]
    rw [hD, zpow_natCast, map_div₀, map_pow, hν, map_inv₀, inv_pow, div_inv_eq_mul]
  have hN : β.1 ((finrank_adjoin_le_card_of_galois_labels X).factorial : Ω) = 1 := by
    have h0 : ((finrank_adjoin_le_card_of_galois_labels X).factorial : L) ≠ 0 := fun h => by
      have h' := congrArg (algebraMap L Ω) h
      rw [map_natCast, map_zero] at h'
      exact Nat.factorial_ne_zero _ (by exact_mod_cast h')
    have h1 := β.2.1 _ h0
    rwa [map_natCast] at h1
  have hs : (0 : ℕ) < s ∧ 1 < s := ⟨by have := hb.two; omega, by have := hb.two; omega⟩
  have : Nonempty (Fin s × Fin s) := ⟨(⟨0, hs.1⟩, ⟨0, hs.1⟩)⟩
  set B : Finset Ω := Finset.univ.image b
  have hoff : B.offDiag.Nonempty := ⟨(b ⟨0, hs.1⟩, b ⟨1, hs.2⟩), Finset.mem_offDiag.mpr
    ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), Finset.mem_image_of_mem _ (Finset.mem_univ _),
      fun h => absurd (congrArg Fin.val (hb.inj h)) (by simp)⟩⟩
  have h_loc_2301 : ∀ y : Place_1 Ω F, y.finrank_le_sum_local_contributions 0 X.x → X.K y ≠ 0 → y.val X.x ∈ B := fun y h1 h2 => by
    obtain ⟨i, hi⟩ := hb.exists_integral_tuple_nonvanishing y h1 h2
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
  obtain ⟨S, M, hM, hV, -⟩ := T.exists_map_of_projective_relations.tree L Ω F β.1 wed_100 X B hoff h_loc_2301
  have K := T.exists_map_of_projective_relations.transcendental_place_condition_3 L Ω F β.1 S M.toResidueValuationFamily wed_100 hM.toCompatibleValuationReductions
  have cn := T.exists_map_of_projective_relations.form.frame_valuation L Ω F t hB X β S M hM.pre (w : ℤ) (Int.natCast_nonneg w) φ hφ
  have bdd : BddAbove (Set.range fun π : Fin s × Fin s => integral_and_residue_independent (fun a => (β.1 a : ℝ)) X b w φ (b π.1) (β.1 (b π.1 - b π.2))) :=
    Set.finite_range _ |>.bddAbove
  have hvx : ∀ i, (M.complex_differentiable_iff_antilinear_zero X w i φ : ℝ) ≤ first_factor_relation_of_product (fun a => (β.1 a : ℝ)) X b w φ := by
    intro i
    obtain ⟨π, hπ, hG⟩ := (hV (M.v i)).mp ⟨i, rfl⟩
    obtain ⟨h1, h2, eva_108⟩ := Finset.mem_offDiag.mp hπ
    obtain ⟨p, -, hp⟩ := Finset.mem_image.mp h1
    obtain ⟨q, -, hq⟩ := Finset.mem_image.mp h2
    have e0 : b q - b p ≠ 0 := sub_ne_zero.mpr fun h => eva_108 (by rw [← hp, ← hq, h])
    have hG' : IntegralValuationPresentation β.1 (M.v i) ((X.x - algebraMap Ω F (b p)) / algebraMap Ω F (b q - b p)) := by
      rw [← hp, ← hq] at hG; exact hG
    obtain ⟨g1, g2⟩ := (K.pow_dvd_of_mem_sup_span i _).mp hG'
    have has_deriv_at_radial_eval := ((T.loc.vertex L Ω F t hB X β S M hM.pre i).1 _ g1 g2).2
    have hvf : M.complex_differentiable_iff_antilinear_zero X w i φ = M.v i φ * β.1 (b q - b p) ^ w := by
      rw [← hz (M.v i) (b p) (b q - b p) e0 fun a => (hG' a).1, AnalyticLocalSection.complex_differentiable_iff_antilinear_zero, map_div₀, map_div₀, map_zpow₀,
        map_zpow₀, has_deriv_at_radial_eval]
    have family_projection_1 : (0 : ℝ) < β.1 (b q - b p) := NNReal.coe_pos.mpr ((Valuation.pos_iff β.1).mpr e0)
    have hd := ((T.val.scaled_ball_mean_le_integral Ω F β.1 X.x (b p)).2 hB.closed _ e0 (M.v i)).mpr hG'
    have hbe := T.val.below Ω F X s b hb β.1 (finrank_adjoin_le_card_of_galois_labels X) w le_rfl hN φ hφ (b p) _ family_projection_1 (M.v i) hd
    rw [Valuation.map_sub_swap] at hbe
    rw [hvf, Valuation.map_sub_swap β.1 (b q) (b p)]; push_cast
    exact hbe.trans (le_ciSup bdd (p, q))
  have hA : ∀ π : Fin s × Fin s,
      integral_and_residue_independent (fun a => (β.1 a : ℝ)) X b w φ (b π.1) (β.1 (b π.1 - b π.2)) ≤ frame_valuation X w β.1 φ := by
    rintro ⟨p, q⟩
    by_cases hpq : p = q
    · subst hpq
      have h0 : integral_and_residue_independent (fun a => (β.1 a : ℝ)) X b w φ (b p) (β.1 (b p - b p)) = 0 := by
        rw [integral_and_residue_independent, Finset.prod_eq_zero (Finset.mem_univ p) (by simp), div_zero, zero_pow hw.ne', mul_zero]
      rw [h0]; exact NNReal.coe_nonneg _
    · have e0 : b p - b q ≠ 0 := sub_ne_zero.mpr (hb.inj.ne hpq)
      have family_projection_1 : (0 : ℝ) < β.1 (b p - b q) := NNReal.coe_pos.mpr ((Valuation.pos_iff β.1).mpr e0)
      obtain ⟨ν, hd, hle⟩ := T.val.valuation_condition_5 Ω F X s b hb β.1 w φ hφ (b p) _ family_projection_1
      have hg := ((T.val.scaled_ball_mean_le_integral Ω F β.1 X.x (b p)).2 hB.closed _ e0 ν).mp hd
      have h := cn.1 ν _ hg
      rw [hz ν (b p) (b p - b q) e0 fun a => (hg a).1] at h
      refine hle.trans ?_
      exact_mod_cast h
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ (Finset.univ_nonempty_iff.mpr S.pos)
    fun i => M.complex_differentiable_iff_antilinear_zero X w i φ
  apply le_antisymm
  · unfold first_factor_relation_of_product; exact ciSup_le hA
  · rw [cn.2, hi]; exact hvx i

end w_arith.ValuedFieldExtensions_5.Loc
