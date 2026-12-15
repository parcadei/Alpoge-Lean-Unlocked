module
public import P.ExistsNonsquarePeriodEndomorphism_M97409
public import P.FirstPeriodNeZero_M41056
public import P.ExistsScaledPeriodPair_M58944
public import P.TripleIndices_M38574

@[expose] public section

namespace Corollaries_1

private lemma period_sum_eq_of_lattice_eq {P Q : PeriodPair} (h : P.lattice = Q.lattice)
    (n : ℕ) : P.G n = Q.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (LinearEquiv.ofEq _ _ h).toEquiv.tsum_eq]
  rfl

theorem integral_j_of_period_condition_failure (h_loc_4848 : marked_residue_condition_1) (blo_104 : modular_value_eq_discriminant) {F : Type} [Field F]
    [NumberField F] (W : WeierstrassCurve F) (σ : F →+* ℂ) {L : PeriodPair}
    (hL : is_period_pair (W.map σ) L) (h : ¬ complex_curve_condition W σ) : IsIntegral ℤ (jInv_1 W) := by
  obtain ⟨γ, hγ, h_loc_19645⟩ := exists_noninteger_root_relation hL h
  obtain ⟨τ₀, c, A, hc, h_loc_3002, hA, hfix⟩ := exists_nonsquare_period_endomorphism hγ h_loc_19645
  obtain ⟨L', hL', hg₂, hg₃, -⟩ := exists_scaled_period_pair (period_pair_of_tau τ₀) hc
  have heq : L'.lattice = L.lattice := by
    ext z
    rw [hL', h_loc_3002]
  have h₂ : L.g₂ = c ^ 4 * (period_pair_of_tau τ₀).g₂ := by
    rw [← hg₂, PeriodPair.g₂, PeriodPair.g₂, period_sum_eq_of_lattice_eq heq]
  have h₃ : L.g₃ = c ^ 6 * (period_pair_of_tau τ₀).g₃ := by
    rw [← hg₃, PeriodPair.g₃, PeriodPair.g₃, period_sum_eq_of_lattice_eq heq]
  obtain ⟨hc₄, h_loc_21644⟩ := hL
  rw [WeierstrassCurve.map_c₄] at hc₄
  rw [WeierstrassCurve.map_c₆] at h_loc_21644
  have e₄ : σ W.c₄ = c ^ 4 * upper_half_plane_function τ₀ := by
    rw [upper_half_plane_function]
    linear_combination (-12) * hc₄ + 12 * h₂
  have e₆ : σ W.c₆ = c ^ 6 * upper_half_plane_function_1 τ₀ := by
    rw [upper_half_plane_function_1]
    linear_combination (-216) * h_loc_21644 + 216 * h₃
  have h_loc_13579 : σ W.Δ = c ^ 12 * upper_half_plane_value τ₀ := by
    have hr := congrArg σ W.c_relation
    simp only [map_mul, map_sub, map_pow, map_ofNat] at hr
    rw [e₄, e₆] at hr
    rw [upper_half_plane_value]
    linear_combination hr / 1728
  have hj : σ.toIntAlgHom (jInv_1 W) = modular_discriminant τ₀ := by
    rw [← blo_104 τ₀, RingHom.toIntAlgHom_apply, jInv_1, map_div₀, map_pow, e₄, h_loc_13579, modular_value_1, mul_pow,
      show (c ^ 4) ^ 3 = c ^ 12 by ring, mul_div_mul_left _ _ (pow_ne_zero 12 hc)]
  exact (isIntegral_algHom_iff σ.toIntAlgHom σ.injective).mp (hj ▸ h_loc_4848 A hA τ₀ hfix)

end Corollaries_1
