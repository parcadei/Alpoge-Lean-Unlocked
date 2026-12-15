import P.ValuationComparisonOfLinearForms_M01260

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.Pair.ValuedExtension_1

open Module IntermediateField
open scoped NNReal

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {N : IterateUpperBound L t} {σ : Ω ≃ₐ[L⟮t⟯] Ω}
  {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] {r : ℕ}

theorem valued_family_linear_combination (hM : ValuationActionHypotheses L t) {j : V ≃+ V'} {ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0} {ν' : AbsoluteValueExtensionPoint L t → V' → ℝ≥0}
    {e : Fin r → V} (hlo_166 : SemilinearNormComparison N σ j ν ν' e) {b : AbsoluteValueExtensionPoint L t} (hcol : ∀ c ∈ N.1, b.1 (σ c) = b.1 c)
    {H : Matrix (Fin r) (Fin r) Ω} (hH : ∀ i l, H i l ∈ N.1) (h_loc_1051 : valued_family_condition b.1 (ν b) fun i => ∑ l, H i l • e l) :
    valued_family_condition b.1 (ν' b) fun i => j (∑ l, H i l • e l) := by
  obtain ⟨b', hb'⟩ := hM.move σ b
  obtain ⟨γ, hγ⟩ := hM.conj N b b' fun a ha => by rw [hb' a, hcol a ha]
  intro a
  have hj : ∑ i, a i • j (∑ l, H i l • e l) = j (∑ i, σ.symm (a i) • ∑ l, H i l • e l) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hlo_166.map_aeval_eq_aeval_map_of_compatible, AlgEquiv.apply_symm_apply]
  rw [hj, hlo_166.conj b b' hb', is_adapted_family.valuation_comparison_of_linear_forms hlo_166.exists_bounded_rational_representation hH γ b b' hγ, h_loc_1051]
  congr 1
  funext i
  rw [← hγ, hb', AlgEquiv.apply_symm_apply]

theorem algebra_map_mem_iterate_bound (N : IterateUpperBound L t) (l : L) : algebraMap L Ω l ∈ N.1 :=
  N.1.algebraMap_mem ⟨algebraMap L Ω l, L⟮t⟯.algebraMap_mem l⟩

theorem exists_coordinate_with_prescribed_norm (hM : ValuationActionHypotheses L t) {b : AbsoluteValueExtensionPoint L t} {w : Ω} (hw : eta_100 (b.1 w) = b.exists_adjoin_coeffs_of_valuation_cover N) :
    0 < b.1 w ∧ b.1 w < 1 ∧ ((b.1 w : ℝ≥0) : ℝ) = Real.exp (-b.exists_adjoin_coeffs_of_valuation_cover N) := by
  have hpos := (hM.eventually_norm_sub_fderiv_le_second_variable N b).1
  have h0 : b.1 w ≠ 0 := by
    intro h
    rw [h, ratio_multiplier_zero] at hw
    linarith
  have hp : (0 : ℝ) < b.1 w := by exact_mod_cast pos_iff_ne_zero.mpr h0
  have exh_100 : Real.log (b.1 w) = -b.exists_adjoin_coeffs_of_valuation_cover N := by
    unfold eta_100 at hw
    linarith
  refine ⟨pos_iff_ne_zero.mpr h0, ?_, ?_⟩
  · have : Real.log (b.1 w) < 0 := by linarith
    exact_mod_cast (Real.log_neg_iff hp).mp this
  · rw [← exh_100, Real.exp_log hp]

theorem displacement_le_of_norm_le_one (hM : ValuationActionHypotheses L t) {b : AbsoluteValueExtensionPoint L t} (hcol : ∀ c ∈ N.1, b.1 (σ c) = b.1 c) {w : Ω}
    (hw : eta_100 (b.1 w) = b.exists_adjoin_coeffs_of_valuation_cover N) {c : Ω} (hc : c ∈ N.1) (hc1 : b.1 c ≤ 1) : b.1 (σ c - c) ≤ b.1 w := by
  obtain ⟨l, hl⟩ := hM.residue b c hc1
  have h_loc_16296 : σ (algebraMap L Ω l) = algebraMap L Ω l := σ.commutes ⟨algebraMap L Ω l, L⟮t⟯.algebraMap_mem l⟩
  have hmN : c - algebraMap L Ω l ∈ N.1 := sub_mem hc (algebra_map_mem_iterate_bound N l)
  have hs : σ c - c = σ (c - algebraMap L Ω l) - (c - algebraMap L Ω l) := by
    rw [map_sub, h_loc_16296]
    ring
  have key : b.1 (c - algebraMap L Ω l) ≤ b.1 w := by
    by_cases hm0 : c - algebraMap L Ω l = 0
    · rw [hm0, Valuation.map_zero]
      exact zero_le
    obtain ⟨h_loc_10126, -, -⟩ := exists_coordinate_with_prescribed_norm hM hw
    obtain ⟨hunit, -, h_loc_2456⟩ := hM.eventually_norm_sub_fderiv_le_second_variable N b
    obtain ⟨n, hn⟩ := h_loc_2456 _ hmN
    have hp : (0 : ℝ) < b.1 (c - algebraMap L Ω l) := by
      exact_mod_cast pos_iff_ne_zero.mpr ((b.1.ne_zero_iff).mpr hm0)
    have hlt : Real.log (b.1 (c - algebraMap L Ω l)) < 0 :=
      Real.log_neg hp (by exact_mod_cast hl)
    have hn1 : (1 : ℝ) ≤ n := by
      have h1 : (0 : ℝ) < n * b.exists_adjoin_coeffs_of_valuation_cover N := by
        rw [← hn]
        unfold eta_100
        linarith
      have h2 : (0 : ℝ) < n := pos_of_mul_pos_left h1 hunit.le
      exact_mod_cast (show (0 : ℤ) < n by exact_mod_cast h2)
    have hle : eta_100 (b.1 w) ≤ eta_100 (b.1 (c - algebraMap L Ω l)) := by
      rw [hw, hn]
      nlinarith
    have hle' : Real.log (b.1 (c - algebraMap L Ω l)) ≤ Real.log (b.1 w) := neg_le_neg_iff.mp hle
    exact_mod_cast (Real.log_le_log_iff hp (by exact_mod_cast h_loc_10126)).mp hle'
  rw [hs]
  exact (b.1.map_sub _ _).trans (max_le ((hcol _ hmN).trans_le key) key)

end w_arith.IntermediateFieldIndependence_2.Pair.ValuedExtension_1
