import P.ValuationProductFormulaOfExtends_M77779

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights

open Module
open scoped NNReal Classical

theorem valuation_finset_comparison : exceptional_place_condition := by
  intro G K hO L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ c C hc w hw hle
  have hC := G.has_100
  have cp := zero_le.trans_lt (hc.inv_product_pos_and_le_inv_mul_pow.2 hβ)
  have c0 : c ≠ 0 := (map_ne_zero _).mp cp.ne'
  have cF : algebraMap Ω F c ≠ 0 := (map_ne_zero _).mpr c0
  obtain ⟨-, nat_cast_le_self_indexed_pow, h_loc_12340, -⟩ := K.coord L Ω F t hB X b S M hM β
  have x0 : M.par β ≠ 0 := fun h => by simp [h] at h_loc_12340
  have nz : ∀ (v : Valuation F ℝ≥0) {f : F}, f ≠ 0 → v f ≠ 0 := fun v _ h => (map_ne_zero v).mpr h
  rcases lt_trichotomy (w (M.par β)) (b.1 c) with h | h | h
  · obtain ⟨d, d0, -, hxy⟩ := (hM.par β).2.2 hβ
    have dp : 0 < b.1 d := pos_iff_ne_zero.mpr ((map_ne_zero _).mpr d0)
    have v2 : M.v (S.adj_100 β).1 (M.par β) = b.1 d := by
      rw [← hM.ext (S.adj_100 β).1, ← hxy, map_mul, (K.coord L Ω F t hB X b S M hM _).2.2.1, mul_one]
    have flip : ∀ p q : ℝ≥0, p * q = b.1 d → (b.1 (d / c) < q ↔ p < b.1 c) := fun p q e => by
      rw [map_div₀, div_lt_iff₀ cp, ← e, mul_comm, mul_lt_mul_iff_right₀ (pos_iff_ne_zero.mpr fun h => ?_)]
      exact dp.ne' (by rw [← e, h, mul_zero])
    refine ⟨some 0, fun a h1 h2 _ h3 => hO L Ω F t hB X b S M hM _ (S.adjoint_mem_iff.mpr hβ) (d / c) C.m
      ⟨(flip _ 1 ((mul_one _).trans v2)).mpr (hc.inv_product_pos_and_le_inv_mul_pow.2 hβ), fun _ => ?_⟩ ⟨?_, M.atlas_invariant_under_adjoint β ▸ hc.mid.2⟩ w hw
      (M.atlas_invariant_under_adjoint β ▸ hle) ((flip _ _ (by rw [← map_mul, hxy, hw])).mpr h) a (fun x hx hb => ?_) h2 (h3 rfl)⟩
    · rw [S.pointwise_refl_eq_1, map_div₀, lt_div_iff₀ cp,
        show M.v β.1 (M.par (S.adj_100 β)) = b.1 d by rw [← hM.ext β.1, ← hxy, map_mul, h_loc_12340, one_mul]]
      exact mul_lt_of_lt_one_right dp hc.inv_product_pos_and_le_inv_mul_pow.1
    · convert hc.mid.1.exi_104 using 1
      have frame_residual := right_ne_zero_of_mul (hxy ▸ (map_ne_zero (algebraMap Ω F)).mpr d0)
      rw [map_div₀, ← hxy]
      field_simp
    · have hx' := M.over_transform_iff.mp hx
      refine h1 x hx' ((hc.dir x hx' 0).mpr ?_)
      rw [map_zero, sub_zero, map_div₀, div_lt_one₀ cp]
      refine (flip _ _ ?_).mp hb
      rw [← map_mul, ← x.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 ((hM.par β).1.1 x hx')
        ((hM.par _).1.1 x hx), hxy, x.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31]
  swap
  · exact ⟨none, fun a h1 h2 h3 _ => hO L Ω F t hB X b S M hM β hβ c C.m hc.inv_product_pos_and_le_inv_mul_pow hc.mid w hw hle h a
      (fun x hx hb => h1 x hx ((hc.out x hx).mpr hb)) h2 (h3 rfl)⟩
  obtain ⟨l, hl⟩ : ∃ l : L, ∀ ξ, w (M.par β - algebraMap Ω F ξ) < b.1 c → b.1 (ξ / c - algebraMap L Ω l) < 1 := by
    by_cases e : ∃ η, w (M.par β - algebraMap Ω F η) < b.1 c
    swap
    · exact ⟨0, fun ξ h => (e ⟨ξ, h⟩).elim⟩
    obtain ⟨η, e⟩ := e
    obtain ⟨l, hl⟩ := (G.valuation_group_data.mean L Ω t hB).residue b (η / c) (by
      have := w.map_sub_le h.le e.le
      rwa [sub_sub_cancel, hw, ← div_le_one₀ cp, ← map_div₀] at this)
    refine ⟨l, fun ξ hξ => ?_⟩
    have := w.map_sub_lt e hξ
    rw [sub_sub_sub_cancel_left, ← map_sub, hw, ← div_lt_one₀ cp, ← map_div₀, sub_div] at this
    simpa using b.1.map_add_lt this hl
  refine ⟨some l, fun a reg h1 _ _ => ?_⟩
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  obtain ⟨e, k, m, u, he, -, hm, hu, complex_linear_part_basis, ho⟩ := K.factor L Ω F t hB X b S M hM β a ha
  have d0 : ∀ ξ ∈ m.support, M.par β - algebraMap Ω F ξ ≠ 0 := fun ξ hξ h => by
    simpa [h] using ((K.clear L Ω F t hB X b S M hM β).1 ξ (hm ξ hξ)).1
  have h_loc_24929 := hc.mid.1.valuation_sub_eq_max c0 0
  rw [map_zero, sub_zero, map_zero, max_eq_left zero_le] at h_loc_24929
  refine ((multiplier_le_iff (nz C.m ha) (nz w ha)).mp ?_).trans h1
  rw [complex_linear_part_basis, valuation_product_formula_of_extends _ hc.mid.1.weight_algebra_map_1 he x0 (hu.valuation_eq_one_of_atlas_bounds hC _ hc.mid.2) k m d0, h_loc_24929,
    valuation_product_formula_of_extends _ hw he x0 (hu.valuation_eq_one_of_atlas_bounds hC w hle) k m d0, h]
  refine add_le_add_right (Finset.sum_le_sum fun ξ hξ => ?_) _
  have le : w (M.par β - algebraMap Ω F ξ) ≤ C.m (M.par β - algebraMap Ω F ξ) := by
    rw [hc.mid.1.valuation_sub_eq_max c0, ← h, ← hw]
    exact w.map_sub _ _
  by_cases h3 : w (M.par β - algebraMap Ω F ξ) < b.1 c
  · obtain ⟨y, ⟨hy, rfl⟩, -⟩ := nat_cast_le_self_indexed_pow ξ (hm ξ hξ)
    exact mul_le_mul_of_nonneg_left ((multiplier_le_iff (nz _ (d0 _ hξ)) (nz _ (d0 _ hξ))).mpr le)
      (by exact_mod_cast ho y hy ▸ (reg y hy ((hc.dir y hy l).mpr (hl _ h3))).resolve_left ha)
  · rw [le_antisymm le ?_]
    rw [hc.mid.1.valuation_sub_eq_max c0]
    refine max_le (not_lt.mp h3) ?_
    have := w.map_sub_le (h.le.trans (not_lt.mp h3)) le_rfl
    rwa [sub_sub_cancel, hw] at this

end w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights
