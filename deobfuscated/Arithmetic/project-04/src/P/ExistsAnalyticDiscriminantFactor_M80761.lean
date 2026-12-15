module
public import P.IsScalarMatrix_M39924
public import P.AnalyticValuationBound_M80836

@[expose] public section

namespace Corollaries_1.SubspaceDegree


open UpperHalfPlane Filter

theorem exists_analytic_discriminant_factor {f : ℂ → ℂ} {τ : ℍ} (hf : AnalyticAt ℂ f τ)
    (h0 : modular_discriminant τ ≠ 0) (h1728 : modular_discriminant τ ≠ 1728) (e : ℕ) (he : (e : ℕ∞) ≤ analyticOrderAt f τ) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H τ ∧
      (∀ᶠ z in nhds (τ : ℂ), f z = (modular_discriminant (ofComplex z) - modular_discriminant τ) ^ e * H z) ∧
      (analyticOrderAt f τ = e → H τ ≠ 0) := by
  set u : ℂ → ℂ := fun z => modular_discriminant (ofComplex z) - modular_discriminant τ with h_arg_6372
  have hu1 : analyticOrderAt u τ = 1 := by
    simpa [h0, h1728] using analytic_valuation_bound_1 τ
  have hua : AnalyticAt ℂ u τ := (analyticOrderAt_ne_zero.1 (by rw [hu1]; exact one_ne_zero)).1
  obtain ⟨v, hva, height_cons_one_le_sum, hvu⟩ := (hua.analyticOrderAt_eq_natCast (n := 1)).1 (by exact_mod_cast hu1)
  by_cases htop : analyticOrderAt f τ = ⊤
  · refine ⟨0, analyticAt_const, ?_, fun h => absurd (htop.symm.trans h) (ENat.top_ne_natCast e)⟩
    filter_upwards [analyticOrderAt_eq_top.1 htop] with z hz
    simp [hz]
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 htop
    have pullback_vector_eq : e ≤ k := by exact_mod_cast (hk ▸ he)
    obtain ⟨g, hga, hg0, hfg⟩ := (hf.analyticOrderAt_eq_natCast (n := k)).1 hk.symm
    have hvc : ContinuousAt v τ := hva.continuousAt
    have h_ne_zero_1148 : ∀ᶠ z in nhds (τ : ℂ), v z ≠ 0 := hvc.eventually_ne height_cons_one_le_sum
    refine ⟨fun z => (z - τ) ^ (k - e) * g z / v z ^ e, ?_, ?_, ?_⟩
    · exact (((analyticAt_id.sub analyticAt_const).pow _).mul hga).div (hva.pow e)
        (pow_ne_zero e height_cons_one_le_sum)
    · filter_upwards [hfg, hvu, h_ne_zero_1148] with z hfz h_loc_19454 h_loc_12225
      have h_loc_20315 : modular_discriminant (ofComplex z) - modular_discriminant τ = (z - τ) * v z := by
        simpa [h_arg_6372] using h_loc_19454
      rw [hfz, h_loc_20315, smul_eq_mul, mul_pow]
      have hk' : k = e + (k - e) := (Nat.add_sub_cancel' pullback_vector_eq).symm
      conv_lhs => rw [hk', pow_add]
      field_simp
    · intro hfe
      have h_loc_24086 : k = e := by exact_mod_cast hk.trans hfe
      subst h_loc_24086
      simp [hg0, height_cons_one_le_sum]

end Corollaries_1.SubspaceDegree
