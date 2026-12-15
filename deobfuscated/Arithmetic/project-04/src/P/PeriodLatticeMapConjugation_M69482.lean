module
public import P.LatticeMapGaloisStable_M49523
public import P.WeierstrassPScaledLatticeSum_M35431
public import P.ExistsPointHomOfLatticeMap_M77296
public import P.ExistsPeriodRepresentatives_M78374

@[expose] public section

namespace Corollaries_1

open WeierstrassCurve WeierstrassCurve.Affine

private lemma weierstrass_uniformization_sub (hF : sharp_szpiro_conjecture_3) {W : WeierstrassCurve ℂ} {L : PeriodPair}
    (hL : is_period_pair W L) (z w : ℂ) :
    weierstrass_uniformization_point W L (z - w) = weierstrass_uniformization_point W L z - weierstrass_uniformization_point W L w :=
  map_sub (uniformization_hom hF hL) z w

private lemma period_point_conjugate_iff (τ : ℂ ≃+* ℂ) {W : WeierstrassCurve ℂ}
    (hτ : W.map (τ : ℂ →+* ℂ) = W) (L : PeriodPair) (u v : ℂ) :
    weierstrass_uniformization_coordinate W L u = τ (weierstrass_uniformization_coordinate W L v) ∧ weierstrass_period_function W L u = τ (weierstrass_period_function W L v) ↔
      L.weierstrassP u = τ (L.weierstrassP v) ∧
        L.derivWeierstrassP u = τ (L.derivWeierstrassP v) := by
  have hb₂ : τ W.b₂ = W.b₂ := by
    have h := congrArg WeierstrassCurve.b₂ hτ
    rwa [WeierstrassCurve.map_b₂] at h
  have ha₁ : τ W.a₁ = W.a₁ := congrArg WeierstrassCurve.a₁ hτ
  have ha₃ : τ W.a₃ = W.a₃ := congrArg WeierstrassCurve.a₃ hτ
  simp only [weierstrass_period_function, weierstrass_uniformization_coordinate, map_sub, map_div₀, map_mul, map_ofNat, hb₂, ha₁, ha₃]
  constructor
  · rintro ⟨hx, hy⟩
    have hP : L.weierstrassP u = τ (L.weierstrassP v) := by linear_combination hx
    exact ⟨hP, by linear_combination 2 * hy + W.a₁ * hP⟩
  · rintro ⟨hP, hD⟩
    rw [hP, hD]
    exact ⟨rfl, rfl⟩

private lemma uniformization_galois_compatibility (hF : sharp_szpiro_conjecture_3) (τ : ℂ ≃+* ℂ)
    {W : WeierstrassCurve ℂ} (hτ : W.map (τ : ℂ →+* ℂ) = W) {L : PeriodPair}
    (hL : is_period_pair W L) {u v : ℂ} (wed_100 : v ∉ L.lattice)
    (h : weierstrass_uniformization_point W L u = map_affine_points_1 (τ : ℂ →+* ℂ) hτ (weierstrass_uniformization_point W L v)) :
    u ∉ L.lattice ∧ L.weierstrassP u = τ (L.weierstrassP v) ∧
      L.derivWeierstrassP u = τ (L.derivWeierstrassP v) := by
  obtain ⟨h₁, e₁⟩ := uniformization_point_eq_some hF hL wed_100
  obtain ⟨h₁', e₁'⟩ := map_affine_points_some_1 (τ : ℂ →+* ℂ) hτ h₁
  rw [e₁, e₁'] at h
  have hu : u ∉ L.lattice := fun hu ↦ by
    rw [(eq_zero_iff_mem_lattice hF hL u).2 hu] at h
    exact Point.some_ne_zero _ h.symm
  obtain ⟨h₂, e₂⟩ := uniformization_point_eq_some hF hL hu
  rw [e₂, Point.some.injEq] at h
  exact ⟨hu, (period_point_conjugate_iff τ hτ L u v).1 h⟩

private lemma weierstrass_values_under_automorphism (hF : sharp_szpiro_conjecture_3) (τ : ℂ ≃+* ℂ)
    {W : WeierstrassCurve ℂ} (hτ : W.map (τ : ℂ →+* ℂ) = W) {L : PeriodPair}
    (hL : is_period_pair W L) {u v : ℂ} (hu : u ∉ L.lattice) (wed_100 : v ∉ L.lattice)
    (hP : L.weierstrassP u = τ (L.weierstrassP v))
    (hD : L.derivWeierstrassP u = τ (L.derivWeierstrassP v)) :
    weierstrass_uniformization_point W L u = map_affine_points_1 (τ : ℂ →+* ℂ) hτ (weierstrass_uniformization_point W L v) := by
  obtain ⟨h₁, e₁⟩ := uniformization_point_eq_some hF hL wed_100
  obtain ⟨h₁', e₁'⟩ := map_affine_points_some_1 (τ : ℂ →+* ℂ) hτ h₁
  obtain ⟨h₂, e₂⟩ := uniformization_point_eq_some hF hL hu
  rw [e₁, e₁', e₂, Point.some.injEq]
  exact (period_point_conjugate_iff τ hτ L u v).2 ⟨hP, hD⟩

theorem period_lattice_map_conjugation (hF : sharp_szpiro_conjecture_3) {W₁ W₂ : WeierstrassCurve ℂ}
    (τ : ℂ ≃+* ℂ) (hτ₁ : W₁.map (τ : ℂ →+* ℂ) = W₁) (hτ₂ : W₂.map (τ : ℂ →+* ℂ) = W₂)
    {L₁ L₂ : PeriodPair} (hL₁ : is_period_pair W₁ L₁) (hL₂ : is_period_pair W₂ L₂) {β : ℂ}
    (hβ : ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice) {Ψ h_loc_7724 : W₁.toAffine.Point →+ W₂.toAffine.Point}
    (hΨ : ∀ z, Ψ (weierstrass_uniformization_point W₁ L₁ z) = weierstrass_uniformization_point W₂ L₂ (β * z))
    (h_loc_20096 : ∀ z, h_loc_7724 (weierstrass_uniformization_point W₁ L₁ z) = weierstrass_uniformization_point W₂ L₂ (τ β * z))
    (P : W₁.toAffine.Point) :
    map_affine_points_1 (τ : ℂ →+* ℂ) hτ₂ (Ψ P) = h_loc_7724 (map_affine_points_1 (τ : ℂ →+* ℂ) hτ₁ P) := by
  have h0 : ∀ {W : WeierstrassCurve ℂ} {L : PeriodPair}, is_period_pair W L →
      ∀ w ∈ L.lattice, weierstrass_uniformization_point W L w = 0 := fun hL w hw ↦
    (eq_zero_iff_mem_lattice hF hL w).2 hw
  obtain ⟨z, rfl⟩ := uniformization_surjective hF hL₁ P
  obtain ⟨z', h_arg_8691⟩ := uniformization_surjective hF hL₁
    (map_affine_points_1 (τ : ℂ →+* ℂ) hτ₁ (weierstrass_uniformization_point W₁ L₁ z))
  rw [← h_arg_8691, hΨ, h_loc_20096]
  rcases eq_or_ne β 0 with rfl | h_ne_zero_1056
  · rw [map_zero, zero_mul, zero_mul, h0 hL₂ 0 (zero_mem _), map_zero]
  obtain ⟨L', hL', -⟩ := exists_scaled_period_pair L₂ h_ne_zero_1056
  obtain ⟨s, hs⟩ := exists_period_representatives (L := L₁) (L' := L') fun ω hω ↦ (hL' ω).mpr (hβ ω hω)
  obtain ⟨L'', s'', h_loc_9724, hs'', e, he⟩ := period_scaling_of_sharp_szpiro τ hF hτ₁ hτ₂ hL₁ hL₂ h_ne_zero_1056 hL' hs
  have hinj := map_affine_points_injective (τ : ℂ →+* ℂ) hτ₁
  have hsub : ∀ t : s, weierstrass_uniformization_point W₁ L₁ (z' - e t) =
      map_affine_points_1 (τ : ℂ →+* ℂ) hτ₁ (weierstrass_uniformization_point W₁ L₁ (z - t)) := fun t ↦ by
    rw [weierstrass_uniformization_sub hF hL₁, weierstrass_uniformization_sub hF hL₁, map_sub, h_arg_8691, he]
  have exists_det_difference_representation : z ∈ L'.lattice ↔ z' ∈ L''.lattice := by
    constructor
    · intro hz
      rcases hs.2.2.2 z hz with coordinate_height_bound_one | ⟨t, ht, hzt⟩
      · have h1 : weierstrass_uniformization_point W₁ L₁ z' = 0 := by rw [h_arg_8691, h0 hL₁ z coordinate_height_bound_one, map_zero]
        exact hs''.1 ((eq_zero_iff_mem_lattice hF             hL₁ z').1 h1)
      · have h1 : weierstrass_uniformization_point W₁ L₁ (z' - e ⟨t, ht⟩) = 0 := by
          rw [hsub, h0 hL₁ _ hzt, map_zero]
        have h2 := hs''.1 ((eq_zero_iff_mem_lattice hF hL₁ _).1 h1)
        simpa using add_mem h2 (hs''.2.1 _ (e ⟨t, ht⟩).2).1
    · intro hz
      rcases hs''.2.2.2 z' hz with coordinate_height_bound_one | ⟨t'', ht'', hzt⟩
      · have h1 : weierstrass_uniformization_point W₁ L₁ z = 0 := hinj (by rw [← h_arg_8691, h0 hL₁ _ coordinate_height_bound_one, map_zero])
        exact hs.1 ((eq_zero_iff_mem_lattice hF hL₁ z).1 h1)
      · obtain ⟨t, ht⟩ : ∃ t : s, e t = ⟨t'', ht''⟩ := e.surjective _
        have h1 : weierstrass_uniformization_point W₁ L₁ (z - t) = 0 := by
          apply hinj
          rw [← hsub, map_zero, ht]
          exact h0 hL₁ _ hzt
        have h2 := hs.1 ((eq_zero_iff_mem_lattice hF hL₁ _).1 h1)
        simpa using add_mem h2 (hs.2.1 _ t.2).1
  by_cases hz : z ∈ L'.lattice
  · rw [h0 hL₂ _ ((hL' z).1 hz), h0 hL₂ _ ((h_loc_9724 z').1 (exists_det_difference_representation.1 hz)), map_zero]
  have coordinate_height_bound_one : z ∉ L₁.lattice := fun h ↦ hz (hs.1 h)
  have hzt : ∀ t : s, z - t ∉ L₁.lattice := fun t h ↦
    hz (by simpa using add_mem (hs.1 h) (hs.2.1 _ t.2).1)
  obtain ⟨-, hP0, hD0⟩ := uniformization_galois_compatibility hF τ hτ₁ hL₁ coordinate_height_bound_one h_arg_8691
  have h_loc_11712 : ∀ t : s, L₁.weierstrassP (z' - e t) = τ (L₁.weierstrassP (z - t)) := fun t ↦
    (uniformization_galois_compatibility hF τ hτ₁ hL₁ (hzt t) (hsub t)).2.1
  have h_loc_9617 : ∀ t : s, L₁.derivWeierstrassP (z' - e t) = τ (L₁.derivWeierstrassP (z - t)) :=
    fun t ↦ (uniformization_galois_compatibility hF τ hτ₁ hL₁ (hzt t) (hsub t)).2.2
  have hPe : ∀ t : s, L₁.weierstrassP (e t) = τ (L₁.weierstrassP t) := fun t ↦
    (uniformization_galois_compatibility hF τ hτ₁ hL₁ (hs.2.1 _ t.2).2 (he t)).2.1
  obtain ⟨A₁, A₂⟩ := weierstrass_p_scaled_lattice_sum h_ne_zero_1056 hL' hs z
  obtain ⟨B₁, B₂⟩ := weierstrass_p_scaled_lattice_sum ((map_ne_zero τ).2 h_ne_zero_1056) h_loc_9724 hs'' z'
  refine (weierstrass_values_under_automorphism hF τ hτ₂ hL₂ (fun h ↦ exists_det_difference_representation.not.mp hz
    ((h_loc_9724 z').2 h)) (fun h ↦ hz ((hL' z).2 h)) ?_ ?_).symm
  · rw [B₁, A₁, ← Finset.sum_coe_sort s'', ← e.sum_comp, ← Finset.sum_coe_sort s]
    simp only [map_mul, map_pow, map_inv₀, map_add, map_sum, map_sub, hP0, h_loc_11712, hPe]
  · rw [B₂, A₂, ← Finset.sum_coe_sort s'', ← e.sum_comp, ← Finset.sum_coe_sort s]
    simp only [map_mul, map_pow, map_inv₀, map_add, map_sum, hD0, h_loc_9617]

end Corollaries_1
