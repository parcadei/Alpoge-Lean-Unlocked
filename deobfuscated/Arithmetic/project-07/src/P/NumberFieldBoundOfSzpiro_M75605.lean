module
public import P.GTwoOverlattice_M61247
public import P.ExistsScaledPeriodPair_M58944
public import P.ExistsPeriodRepresentatives_M14613
public import P.ExistsPeriodRepresentatives_M78374

@[expose] public section

namespace Corollaries_1

private theorem weierstrass_coordinate_transport (τ : ℂ →+* ℂ) {L L' M M' : PeriodPair}
    {s s'' : Finset ℂ} (hs : period_representatives L L' s) (hs'' : period_representatives M M' s'') (e : s ≃ s'')
    (he : ∀ t : s, M.weierstrassP (e t) = τ (L.weierstrassP t)) (h₂ : M.g₂ = τ L.g₂)
    (h₃ : M.g₃ = τ L.g₃) : M'.g₂ = τ L'.g₂ ∧ M'.g₃ = τ L'.g₃ := by
  constructor
  · rw [g_two_overlattice hs'', g_two_overlattice hs, ← Finset.sum_coe_sort s'',
      ← e.sum_comp, ← Finset.sum_coe_sort s, map_add, map_sum]
    simp only [he, h₂, map_sub, map_mul, map_pow, map_ofNat]
  · rw [g_three_overlattice hs'', g_three_overlattice hs, ← Finset.sum_coe_sort s'',
      ← e.sum_comp, ← Finset.sum_coe_sort s, map_add, map_sum]
    simp only [he, h₂, h₃, map_sub, map_mul, map_pow, map_ofNat]

theorem number_field_bound_of_szpiro (hU : sharp_szpiro_conjecture_4) (hF : sharp_szpiro_conjecture_3) : weierstrass_local_factor_condition := by
  intro F _ _ W₁ W₂ σ α τ hΔ₁ h_loc_5479 ⟨L₁, L₂, hL₁, hL₂, hmul⟩
  have h_loc_13556 : (W₁.map ((τ : ℂ →+* ℂ).comp σ)).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]; exact (map_ne_zero _).2 hΔ₁
  have h_loc_23445 : (W₂.map ((τ : ℂ →+* ℂ).comp σ)).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]; exact (map_ne_zero _).2 h_loc_5479
  obtain ⟨M₁, hM₁⟩ := hU _ h_loc_13556
  rcases eq_or_ne α 0 with rfl | hα
  · obtain ⟨M₂, hM₂⟩ := hU _ h_loc_23445
    refine ⟨M₁, M₂, hM₁, hM₂, fun ω _ => ?_⟩
    rw [map_zero, zero_mul]
    exact zero_mem _
  obtain ⟨L', h_iff_10, h_arg_4147, h_arg_7543, -⟩ := exists_scaled_period_pair L₂ hα
  have hle : L₁.lattice ≤ L'.lattice := fun ω hω => (h_iff_10 ω).2 (hmul ω hω)
  obtain ⟨s, hs⟩ := exists_period_representatives hle
  rw [← WeierstrassCurve.map_map] at hM₁
  obtain ⟨L'', s'', hs'', e, he⟩ := exists_period_representatives_1 hF (τ : ℂ →+* ℂ) hL₁ hM₁ hs
  have h_exists_163 : τ α ≠ 0 := (map_ne_zero _).2 hα
  have h₂ : M₁.g₂ = τ L₁.g₂ := by
    rw [hM₁.1, hL₁.1, WeierstrassCurve.map_c₄, map_div₀, map_ofNat]
    rfl
  have h₃ : M₁.g₃ = τ L₁.g₃ := by
    rw [hM₁.2, hL₁.2, WeierstrassCurve.map_c₆, map_div₀, map_ofNat]
    rfl
  obtain ⟨h_arg_6545, h_arg_4461⟩ := weierstrass_coordinate_transport (τ : ℂ →+* ℂ) hs hs'' e
    (fun t => (he t).1) h₂ h₃
  obtain ⟨M₂, h_arg_7630, h_arg_10687, h_arg_14568, -⟩ := exists_scaled_period_pair L'' (inv_ne_zero h_exists_163)
  rw [WeierstrassCurve.map_map] at hM₁
  refine ⟨M₁, M₂, hM₁, ⟨?_, ?_⟩, fun ω hω => ?_⟩
  · rw [h_arg_10687, h_arg_6545, h_arg_4147, hL₂.1, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₄,
      RingHom.comp_apply, RingHom.coe_coe, map_mul, map_pow, map_div₀, map_ofNat]
    field_simp
  · rw [h_arg_14568, h_arg_4461, h_arg_7543, hL₂.2, WeierstrassCurve.map_c₆, WeierstrassCurve.map_c₆,
      RingHom.comp_apply, RingHom.coe_coe, map_mul, map_pow, map_div₀, map_ofNat]
    field_simp
  · rw [h_arg_7630, ← mul_assoc, inv_mul_cancel₀ h_exists_163, one_mul]
    exact hs''.1 hω

end Corollaries_1
