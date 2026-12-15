module
public import P.ExistsPeriodRepresentatives_M14613
public import P.GTwoOverlattice_M61247
public import P.ExistsScaledPeriodPair_M58944
public import P.MapAffinePointsSome_M50243
public import P.LatticeEqOfInvariantsEq_M15992

@[expose] public section

namespace Corollaries_1

open WeierstrassCurve WeierstrassCurve.Affine

variable {W₁ W₂ : WeierstrassCurve ℂ} (τ : ℂ ≃+* ℂ) {L₁ L₂ : PeriodPair}

private lemma eisenstein_congr_lattice {P Q : PeriodPair} (h : P.lattice = Q.lattice) (n : ℕ) :
    P.G n = Q.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (LinearEquiv.ofEq _ _ h).toEquiv.tsum_eq]
  rfl

private lemma second_invariant_of_lattice_eq {P Q : PeriodPair} (h : P.lattice = Q.lattice) :
    P.g₂ = Q.g₂ := by
  rw [PeriodPair.g₂, PeriodPair.g₂, eisenstein_congr_lattice h]

private lemma third_invariant_of_lattice_eq {P Q : PeriodPair} (h : P.lattice = Q.lattice) :
    P.g₃ = Q.g₃ := by
  rw [PeriodPair.g₃, PeriodPair.g₃, eisenstein_congr_lattice h]

private lemma map_g_two {f : ℂ →+* ℂ} {W : WeierstrassCurve ℂ} {L : PeriodPair}
    (hL : is_period_pair W L) (hf : W.map f = W) : f L.g₂ = L.g₂ := by
  have h := congrArg WeierstrassCurve.c₄ hf
  rw [WeierstrassCurve.map_c₄] at h
  rw [hL.1, map_div₀, h, map_ofNat]

private lemma map_g_three {f : ℂ →+* ℂ} {W : WeierstrassCurve ℂ} {L : PeriodPair}
    (hL : is_period_pair W L) (hf : W.map f = W) : f L.g₃ = L.g₃ := by
  have h := congrArg WeierstrassCurve.c₆ hf
  rw [WeierstrassCurve.map_c₆] at h
  rw [hL.2, map_div₀, h, map_ofNat]

private lemma second_invariant_of_mapped_cosets {f : ℂ →+* ℂ} {L L' L'' : PeriodPair} {s s'' : Finset ℂ}
    (hs : period_representatives L L' s) (hs'' : period_representatives L L'' s'') (e : s ≃ s'')
    (he : ∀ t : s, L.weierstrassP (e t) = f (L.weierstrassP t)) (hg₂ : f L.g₂ = L.g₂) :
    L''.g₂ = f L'.g₂ := by
  rw [g_two_overlattice hs'', g_two_overlattice hs, map_add, map_sum, hg₂,
    ← Finset.sum_coe_sort s'', ← Finset.sum_coe_sort s, ← e.sum_comp]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [he t, map_sub, map_mul, map_mul, map_pow, map_ofNat, map_ofNat, hg₂]

private lemma third_invariant_of_mapped_cosets {f : ℂ →+* ℂ} {L L' L'' : PeriodPair} {s s'' : Finset ℂ}
    (hs : period_representatives L L' s) (hs'' : period_representatives L L'' s'') (e : s ≃ s'')
    (he : ∀ t : s, L.weierstrassP (e t) = f (L.weierstrassP t)) (hg₂ : f L.g₂ = L.g₂)
    (hg₃ : f L.g₃ = L.g₃) : L''.g₃ = f L'.g₃ := by
  rw [g_three_overlattice hs'', g_three_overlattice hs, map_add, map_sum, hg₃,
    ← Finset.sum_coe_sort s'', ← Finset.sum_coe_sort s, ← e.sum_comp]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [he t, map_sub, map_mul, map_pow, map_ofNat, hg₂, hg₃]

private lemma uniformization_point_map {f : ℂ →+* ℂ} {W W' : WeierstrassCurve ℂ}
    (h : W.map f = W') {L L₁ : PeriodPair} {t u : ℂ}
    (hu : weierstrass_uniformization_point (W.map f) L₁ u = map_affine_weierstrass_point f (weierstrass_uniformization_point W L t)) :
    weierstrass_uniformization_point W' L₁ u = map_affine_points_1 f h (weierstrass_uniformization_point W L t) := by
  subst h
  exact hu

theorem period_scaling_of_sharp_szpiro (hF : sharp_szpiro_conjecture_3) (hτ₁ : W₁.map (τ : ℂ →+* ℂ) = W₁)
    (hτ₂ : W₂.map (τ : ℂ →+* ℂ) = W₂) (hL₁ : is_period_pair W₁ L₁)
    (hL₂ : is_period_pair W₂ L₂) {L' : PeriodPair} {β : ℂ} (hβ : β ≠ 0)
    (hL' : ∀ z, z ∈ L'.lattice ↔ β * z ∈ L₂.lattice) {s : Finset ℂ} (hs : period_representatives L₁ L' s) :
    ∃ (L'' : PeriodPair) (s'' : Finset ℂ), (∀ z, z ∈ L''.lattice ↔ τ β * z ∈ L₂.lattice) ∧
      period_representatives L₁ L'' s'' ∧ ∃ e : s ≃ s'', ∀ t : s,
        weierstrass_uniformization_point W₁ L₁ (e t) = map_affine_points_1 (τ : ℂ →+* ℂ) hτ₁ (weierstrass_uniformization_point W₁ L₁ t) := by
  have h_loc_20800 : is_period_pair (W₁.map (τ : ℂ →+* ℂ)) L₁ := by rw [hτ₁]; exact hL₁
  obtain ⟨L'', s'', hs'', e, he⟩ := exists_period_representatives_1 hF (τ : ℂ →+* ℂ) hL₁ h_loc_20800 hs
  have hg₂ := map_g_two hL₁ hτ₁
  have hg₃ := map_g_three hL₁ hτ₁
  have h₂ := second_invariant_of_mapped_cosets hs hs'' e (fun t ↦ (he t).1) hg₂
  have h₃ := third_invariant_of_mapped_cosets hs hs'' e (fun t ↦ (he t).1) hg₂ hg₃
  obtain ⟨L₀, h_lt_952, h_arg_7851, h_arg_14110, -⟩ := exists_scaled_period_pair L₂ hβ
  have h_loc_3002 : L'.lattice = L₀.lattice := by
    ext z
    rw [hL', h_lt_952]
  have h_loc_15369 : τ β ≠ 0 := (map_ne_zero τ).mpr hβ
  obtain ⟨L₃, h_loc_1885, h_le_3183, h_arg_5593, -⟩ := exists_scaled_period_pair L₂ h_loc_15369
  have h_loc_23514 : L''.lattice = L₃.lattice := by
    refine lattice_eq_of_invariants_eq ?_ ?_
    · rw [h₂, second_invariant_of_lattice_eq h_loc_3002, h_arg_7851, map_mul, map_pow,
        map_g_two hL₂ hτ₂, h_le_3183]
      rfl
    · rw [h₃, third_invariant_of_lattice_eq h_loc_3002, h_arg_14110, map_mul, map_pow,
        map_g_three hL₂ hτ₂, h_arg_5593]
      rfl
  refine ⟨L'', s'', fun z ↦ by rw [h_loc_23514, h_loc_1885], hs'', e, fun t ↦ ?_⟩
  exact uniformization_point_map hτ₁ (he t).2

theorem lattice_map_galois_stable (hF : sharp_szpiro_conjecture_3) (hτ₁ : W₁.map (τ : ℂ →+* ℂ) = W₁)
    (hτ₂ : W₂.map (τ : ℂ →+* ℂ) = W₂) (hL₁ : is_period_pair W₁ L₁)
    (hL₂ : is_period_pair W₂ L₂) {β : ℂ} (hβ : ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice) :
    ∀ ω ∈ L₁.lattice, τ β * ω ∈ L₂.lattice := by
  rcases eq_or_ne β 0 with rfl | h_ne_zero_1056
  · intro ω _
    rw [map_zero, zero_mul]
    exact zero_mem _
  obtain ⟨L', hL', -⟩ := exists_scaled_period_pair L₂ h_ne_zero_1056
  obtain ⟨s, hs⟩ := exists_period_representatives (L := L₁) (L' := L') fun ω hω ↦ (hL' ω).mpr (hβ ω hω)
  obtain ⟨L'', s'', h_loc_9724, hs'', -⟩ := period_scaling_of_sharp_szpiro τ hF hτ₁ hτ₂ hL₁ hL₂ h_ne_zero_1056 hL' hs
  exact fun ω hω ↦ (h_loc_9724 ω).mp (hs''.1 hω)

end Corollaries_1
