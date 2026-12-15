import P.DisjointAverageNormDistBounds_M26994
import P.ExistsFiniteFiberOffExceptionalSet_M85140
import P.FgAdjoinAndIsTranscendenceBasis_M40265

namespace w_arith.IntermediateFieldIndependence_2.SubmoduleSystem

open Module uniform_ideal_estimate
open scoped Classical NNReal

theorem finite_span_valuation_independence : independent_family_extension := by
  intro GradedFractionGenerators K transfer_invariant_valuation_predicate L Ω F _ _ _ _ _ _ t ht X b S M hP n hn q hq
  have cl := GradedFractionGenerators.has_100
  have hM := K.fill L Ω F t ht X b S M hP
  have one : ∀ q ∈ X.R n 0, (∀ i, M.complex_differentiable_iff_antilinear_zero X n i q ≤ 1) → ∀ w z, IntegralValuationPresentation b.1 w z → w (q / X.D z ^ n) ≤ 1 := by
    intro q hq wed_100 w z hw
    obtain ⟨β, hβ⟩ := hP.centre w hw.weight_algebra_map_1
    obtain ⟨a1, a2, a3, -⟩ := transfer_invariant_valuation_predicate L Ω F t ht X b S M hP β n q
    have h1 := hβ _ ⟨fun x hx => (eq_or_ne q 0).imp (fun h => by rw [h, zero_mul]) fun h => by
      have := (x.filtration_iff_le_valuation h).1 ((mem_place_ring_iff cl).1 hq x)
      rw [a3 h x hx]
      simpa [neg_le_iff_add_nonneg] using this, a1 ▸ wed_100 _, a2 ▸ wed_100 _⟩
    have symmetric_shear_conjugation : M.gen X β ≠ 0 := fun h => by simpa [h, AnalyticLocalSection.complex_differentiable_iff_antilinear_zero] using (K.exists_finite_bihomogeneous_relations L Ω F t ht X b S M hP β).2.1
    have h2 : w ((M.gen X β)⁻¹ / X.D z) ≤ 1 := by
      have := ((K.local_finite_submodule_condition L Ω F t ht X b).1 w z hw).2 (M.par β)
      rw [AnalyticLocalSection.gen, inv_div, div_right_comm, map_div₀]
      split_ifs
      · exact div_le_one_of_le₀ this (by simp)
      · simpa using this.trans (hβ _ (hP.par β).1)
    rw [show q / X.D z ^ n = q * M.gen X β ^ n * ((M.gen X β)⁻¹ / X.D z) ^ n by
      rw [mul_assoc, ← mul_zpow, ← mul_div_assoc, mul_inv_cancel₀ symmetric_shear_conjugation, one_div, inv_zpow, div_eq_mul_inv],
      map_mul, map_zpow₀]
    exact mul_le_one' h1 (by lift n to ℕ using hn; rw [zpow_natCast]; exact pow_le_one' h2 _)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup _ (Finset.univ_nonempty_iff.2 S.pos) fun i => M.complex_differentiable_iff_antilinear_zero X n i q
  have up : ∀ w z, IntegralValuationPresentation b.1 w z → w (q / X.D z ^ n) ≤ M.complex_differentiable_iff_antilinear_zero X n i q := fun w z hw => by
    obtain ⟨c, hc⟩ := hM.group i (q / X.D (M.z i) ^ n)
    by_cases c0 : c = 0
    · have : q = 0 := by
        simpa [zpow_ne_zero n (K.vertex L Ω F t ht X b S M hP i).2.2] using
          (map_eq_zero _).1 (hc.trans (by rw [c0, map_zero]))
      simp [this]
    have cp : 0 < b.1 c := pos_iff_ne_zero.2 (by simpa using c0)
    have := one _ (Submodule.smul_mem _ c⁻¹ hq) (fun j => by
      rw [coordinate_functional_smul hM, map_inv₀, inv_mul_le_iff₀ cp, mul_one, ← hc]
      exact (Finset.le_sup (f := fun i => M.complex_differentiable_iff_antilinear_zero X n i q) (Finset.mem_univ j)).trans hi.le) w z hw
    rwa [smul_div_assoc, hw.valuation_smul_1, map_inv₀, inv_mul_le_iff₀ cp, mul_one, ← hc] at this
  have e : frame_valuation X n b.1 q = M.complex_differentiable_iff_antilinear_zero X n i q := IsGreatest.csSup_eq
    ⟨⟨_, _, (K.vertex L Ω F t ht X b S M hP i).2.1, rfl⟩, by rintro _ ⟨w, z, hw, rfl⟩; exact up w z hw⟩
  exact ⟨e ▸ up, e.trans hi.symm⟩

end w_arith.IntermediateFieldIndependence_2.SubmoduleSystem
