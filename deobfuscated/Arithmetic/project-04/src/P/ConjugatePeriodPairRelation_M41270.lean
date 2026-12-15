module
public import P.ExistsPeriodRepresentatives_M14613
public import P.GTwoOverlattice_M61247
public import P.ExistsScaledPeriodPair_M58944
public import P.WeierstrassPScaledLatticeSum_M35431
public import P.ExistsPeriodRepresentatives_M78374
public import P.MapAffinePointsSome_M50243
public import P.LatticeEqOfInvariantsEq_M15992

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open WeierstrassCurve WeierstrassCurve.Affine

private lemma eisenstein_eq_of_lattice_eq {P Q : PeriodPair} (h : P.lattice = Q.lattice) (n : ℕ) :
    P.G n = Q.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (LinearEquiv.ofEq _ _ h).toEquiv.tsum_eq]
  rfl

private lemma period_invariants_map {τ : ℂ →+* ℂ} {W : WeierstrassCurve ℂ} {L M : PeriodPair}
    (hL : is_period_pair W L) (hM : is_period_pair (W.map τ) M) :
    M.g₂ = τ L.g₂ ∧ M.g₃ = τ L.g₃ := by
  rw [hM.1, hM.2, hL.1, hL.2, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, map_div₀, map_div₀,
    map_ofNat, map_ofNat]
  exact ⟨rfl, rfl⟩

private lemma weierstrass_coordinate_transport (τ : ℂ →+* ℂ) {L L' M M' : PeriodPair}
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

private lemma lattice_hom_under_conjugation (hF : sharp_szpiro_conjecture_3) (τ : ℂ ≃+* ℂ)
    {W₁ W₂ : WeierstrassCurve ℂ} {L₁ L₂ M₁ M₂ L' : PeriodPair} (hL₁ : is_period_pair W₁ L₁)
    (hL₂ : is_period_pair W₂ L₂) (hM₁ : is_period_pair (W₁.map (τ : ℂ →+* ℂ)) M₁)
    (hM₂ : is_period_pair (W₂.map (τ : ℂ →+* ℂ)) M₂) {β : ℂ} (hβ : β ≠ 0)
    (hL' : ∀ z, z ∈ L'.lattice ↔ β * z ∈ L₂.lattice) {s : Finset ℂ} (hs : period_representatives L₁ L' s) :
    ∃ (L'' : PeriodPair) (s'' : Finset ℂ), (∀ z, z ∈ L''.lattice ↔ τ β * z ∈ M₂.lattice) ∧
      period_representatives M₁ L'' s'' ∧ ∃ e : s ≃ s'', ∀ t : s,
        M₁.weierstrassP (e t) = τ (L₁.weierstrassP t) ∧
          weierstrass_uniformization_point (W₁.map (τ : ℂ →+* ℂ)) M₁ (e t) =
            map_affine_weierstrass_point (τ : ℂ →+* ℂ) (weierstrass_uniformization_point W₁ L₁ t) := by
  obtain ⟨L'', s'', hs'', e, he⟩ := exists_period_representatives_1 hF (τ : ℂ →+* ℂ) hL₁ hM₁ hs
  obtain ⟨hg₂, hg₃⟩ := period_invariants_map hL₁ hM₁
  obtain ⟨hm₂, h_loc_22255⟩ := period_invariants_map hL₂ hM₂
  obtain ⟨h₂, h₃⟩ := weierstrass_coordinate_transport (τ : ℂ →+* ℂ) hs hs'' e (fun t ↦ (he t).1) hg₂ hg₃
  obtain ⟨L₀, h_lt_952, h_arg_7851, h_arg_14110, -⟩ := exists_scaled_period_pair L₂ hβ
  have h_loc_3002 : L'.lattice = L₀.lattice := by
    ext z
    rw [hL', h_lt_952]
  have h_loc_15369 : τ β ≠ 0 := (map_ne_zero τ).mpr hβ
  obtain ⟨L₃, h_loc_1885, h_le_3183, h_arg_5593, -⟩ := exists_scaled_period_pair M₂ h_loc_15369
  have h_loc_23514 : L''.lattice = L₃.lattice := by
    have h_loc_22989 : L'.g₂ = L₀.g₂ := by rw [PeriodPair.g₂, PeriodPair.g₂, eisenstein_eq_of_lattice_eq h_loc_3002]
    have h_loc_19834 : L'.g₃ = L₀.g₃ := by rw [PeriodPair.g₃, PeriodPair.g₃, eisenstein_eq_of_lattice_eq h_loc_3002]
    refine lattice_eq_of_invariants_eq ?_ ?_
    · rw [h₂, h_loc_22989, h_arg_7851, h_le_3183, hm₂, map_mul, map_pow]
      rfl
    · rw [h₃, h_loc_19834, h_arg_14110, h_arg_5593, h_loc_22255, map_mul, map_pow]
      rfl
  exact ⟨L'', s'', fun z ↦ by rw [h_loc_23514, h_loc_1885], hs'', e, he⟩

private lemma period_point_map_iff (τ : ℂ →+* ℂ) (W : WeierstrassCurve ℂ) (L M : PeriodPair)
    (u v : ℂ) :
    weierstrass_uniformization_coordinate (W.map τ) M u = τ (weierstrass_uniformization_coordinate W L v) ∧ weierstrass_period_function (W.map τ) M u = τ (weierstrass_period_function W L v) ↔
      M.weierstrassP u = τ (L.weierstrassP v) ∧
        M.derivWeierstrassP u = τ (L.derivWeierstrassP v) := by
  simp only [weierstrass_period_function, weierstrass_uniformization_coordinate, map_sub, map_div₀, map_mul, map_ofNat, WeierstrassCurve.map_b₂,
    WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃]
  constructor
  · rintro ⟨hx, hy⟩
    have hP : M.weierstrassP u = τ (L.weierstrassP v) := by linear_combination hx
    exact ⟨hP, by linear_combination 2 * hy + τ W.a₁ * hP⟩
  · rintro ⟨hP, hD⟩
    rw [hP, hD]
    exact ⟨rfl, rfl⟩

private lemma not_mem_lattice_of_mapped_point (hF : sharp_szpiro_conjecture_3) (τ : ℂ →+* ℂ)
    {W : WeierstrassCurve ℂ} {L M : PeriodPair} (hL : is_period_pair W L)
    (hM : is_period_pair (W.map τ) M) {u v : ℂ} (wed_100 : v ∉ L.lattice)
    (h : weierstrass_uniformization_point (W.map τ) M u = map_affine_weierstrass_point τ (weierstrass_uniformization_point W L v)) :
    u ∉ M.lattice ∧ M.weierstrassP u = τ (L.weierstrassP v) ∧
      M.derivWeierstrassP u = τ (L.derivWeierstrassP v) := by
  obtain ⟨h₁, e₁⟩ := uniformization_point_eq_some hF hL wed_100
  rw [e₁] at h
  simp only [map_affine_weierstrass_point] at h
  have hu : u ∉ M.lattice := fun hu ↦ by
    rw [(eq_zero_iff_mem_lattice hF hM u).2 hu] at h
    exact Point.some_ne_zero _ h.symm
  obtain ⟨h₂, e₂⟩ := uniformization_point_eq_some hF hM hu
  rw [e₂, Point.some.injEq] at h
  exact ⟨hu, (period_point_map_iff τ W L M u v).1 h⟩

private lemma weierstrass_value_under_embedding (hF : sharp_szpiro_conjecture_3) (τ : ℂ →+* ℂ)
    {W : WeierstrassCurve ℂ} {L M : PeriodPair} (hL : is_period_pair W L)
    (hM : is_period_pair (W.map τ) M) {u v : ℂ} (hu : u ∉ M.lattice) (wed_100 : v ∉ L.lattice)
    (hP : M.weierstrassP u = τ (L.weierstrassP v))
    (hD : M.derivWeierstrassP u = τ (L.derivWeierstrassP v)) :
    weierstrass_uniformization_point (W.map τ) M u = map_affine_weierstrass_point τ (weierstrass_uniformization_point W L v) := by
  obtain ⟨h₁, e₁⟩ := uniformization_point_eq_some hF hL wed_100
  obtain ⟨h₂, e₂⟩ := uniformization_point_eq_some hF hM hu
  rw [e₁, e₂]
  simp only [map_affine_weierstrass_point, Point.some.injEq]
  exact (period_point_map_iff τ W L M u v).2 ⟨hP, hD⟩

theorem conjugate_period_pair_relation (hF : sharp_szpiro_conjecture_3) (τ : ℂ ≃+* ℂ)
    {W₁ W₂ W₁' W₂' : WeierstrassCurve ℂ} (h₁ : W₁.map (τ : ℂ →+* ℂ) = W₁')
    (h₂ : W₂.map (τ : ℂ →+* ℂ) = W₂') {L₁ L₂ M₁ M₂ : PeriodPair} (hL₁ : is_period_pair W₁ L₁)
    (hL₂ : is_period_pair W₂ L₂) (hM₁ : is_period_pair W₁' M₁) (hM₂ : is_period_pair W₂' M₂)
    {β : ℂ} (h_ne_zero_1056 : β ≠ 0) (hβ : ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice) :
    (∀ ω ∈ M₁.lattice, τ β * ω ∈ M₂.lattice) ∧
      ∀ (Ψ : W₁.toAffine.Point →+ W₂.toAffine.Point) (h_loc_7724 : W₁'.toAffine.Point →+ W₂'.toAffine.Point),
        (∀ z, Ψ (weierstrass_uniformization_point W₁ L₁ z) = weierstrass_uniformization_point W₂ L₂ (β * z)) →
        (∀ z, h_loc_7724 (weierstrass_uniformization_point W₁' M₁ z) = weierstrass_uniformization_point W₂' M₂ (τ β * z)) →
        ∀ P, map_affine_points_1 (τ : ℂ →+* ℂ) h₂ (Ψ P) = h_loc_7724 (map_affine_points_1 (τ : ℂ →+* ℂ) h₁ P) := by
  subst h₁ h₂
  obtain ⟨L', hL', -⟩ := exists_scaled_period_pair L₂ h_ne_zero_1056
  obtain ⟨s, hs⟩ := exists_period_representatives (L := L₁) (L' := L') fun ω hω ↦ (hL' ω).mpr (hβ ω hω)
  obtain ⟨L'', s'', h_loc_9724, hs'', e, he⟩ :=
    lattice_hom_under_conjugation hF τ hL₁ hL₂ hM₁ hM₂ h_ne_zero_1056 hL' hs
  refine ⟨fun ω hω ↦ (h_loc_9724 ω).mp (hs''.1 hω), fun Ψ h_loc_7724 hΨ h_loc_20096 P ↦ ?_⟩
  change map_affine_weierstrass_point (τ : ℂ →+* ℂ) (Ψ P) = h_loc_7724 (map_affine_weierstrass_point (τ : ℂ →+* ℂ) P)
  have h_loc_15369 : τ β ≠ 0 := (map_ne_zero τ).2 h_ne_zero_1056
  have h0 : ∀ {W : WeierstrassCurve ℂ} {L : PeriodPair}, is_period_pair W L →
      ∀ w ∈ L.lattice, weierstrass_uniformization_point W L w = 0 := fun hL w hw ↦
    (eq_zero_iff_mem_lattice hF hL w).2 hw
  have hsub : ∀ {W : WeierstrassCurve ℂ} {L : PeriodPair}, is_period_pair W L → ∀ z w,
      weierstrass_uniformization_point W L (z - w) = weierstrass_uniformization_point W L z - weierstrass_uniformization_point W L w := fun hL z w ↦
    map_sub (uniformization_hom hF hL) z w
  have h_le_1190 : ∀ {W : WeierstrassCurve ℂ},
      map_affine_weierstrass_point (τ : ℂ →+* ℂ) (0 : W.toAffine.Point) = 0 := fun {_} ↦ rfl
  have is_unit_of_matrix_base_change : ∀ P Q : W₁.toAffine.Point, map_affine_weierstrass_point (τ : ℂ →+* ℂ) (P - Q) =
      map_affine_weierstrass_point (τ : ℂ →+* ℂ) P - map_affine_weierstrass_point (τ : ℂ →+* ℂ) Q :=
    map_sub (map_affine_points_2 (τ : ℂ →+* ℂ))
  have hinj := injective_map_affine_point (τ : ℂ →+* ℂ) (W := W₁)
  obtain ⟨z, rfl⟩ := uniformization_surjective hF hL₁ P
  obtain ⟨z', h_arg_8691⟩ := uniformization_surjective hF hM₁
    (map_affine_weierstrass_point (τ : ℂ →+* ℂ) (weierstrass_uniformization_point W₁ L₁ z))
  rw [← h_arg_8691, hΨ, h_loc_20096]
  have h_loc_2927 : ∀ t : s, weierstrass_uniformization_point (W₁.map (τ : ℂ →+* ℂ)) M₁ (z' - e t) =
      map_affine_weierstrass_point (τ : ℂ →+* ℂ) (weierstrass_uniformization_point W₁ L₁ (z - t)) := fun t ↦ by
    rw [hsub hM₁, hsub hL₁, is_unit_of_matrix_base_change, h_arg_8691, (he t).2]
  have exists_det_difference_representation : z ∈ L'.lattice ↔ z' ∈ L''.lattice := by
    constructor
    · intro hz
      rcases hs.2.2.2 z hz with coordinate_height_bound_one | ⟨t, ht, hzt⟩
      · have h1 : weierstrass_uniformization_point (W₁.map (τ : ℂ →+* ℂ)) M₁ z' = 0 := by
          rw [h_arg_8691, h0 hL₁ z coordinate_height_bound_one, h_le_1190]
        exact hs''.1 ((eq_zero_iff_mem_lattice hF hM₁ z').1 h1)
      · have h1 : weierstrass_uniformization_point (W₁.map (τ : ℂ →+* ℂ)) M₁ (z' - e ⟨t, ht⟩) = 0 := by
          rw [h_loc_2927, h0 hL₁ _ hzt, h_le_1190]
        have h2 := hs''.1 ((eq_zero_iff_mem_lattice hF hM₁ _).1 h1)
        simpa using add_mem h2 (hs''.2.1 _ (e ⟨t, ht⟩).2).1
    · intro hz
      rcases hs''.2.2.2 z' hz with coordinate_height_bound_one | ⟨t'', ht'', hzt⟩
      · have h1 : weierstrass_uniformization_point W₁ L₁ z = 0 := hinj (by rw [← h_arg_8691, h0 hM₁ _ coordinate_height_bound_one, h_le_1190])
        exact hs.1 ((eq_zero_iff_mem_lattice hF hL₁ z).1 h1)
      · obtain ⟨t, ht⟩ : ∃ t : s, e t = ⟨t'', ht''⟩ := e.surjective _
        have h1 : weierstrass_uniformization_point W₁ L₁ (z - t) = 0 := by
          apply hinj
          rw [← h_loc_2927, ht, h_le_1190]
          exact h0 hM₁ _ hzt
        have h2 := hs.1 ((eq_zero_iff_mem_lattice hF hL₁ _).1 h1)
        simpa using add_mem h2 (hs.2.1 _ t.2).1
  by_cases hz : z ∈ L'.lattice
  · rw [h0 hL₂ _ ((hL' z).1 hz), h0 hM₂ _ ((h_loc_9724 z').1 (exists_det_difference_representation.1 hz)), h_le_1190]
  have coordinate_height_bound_one : z ∉ L₁.lattice := fun h ↦ hz (hs.1 h)
  have hzt : ∀ t : s, z - t ∉ L₁.lattice := fun t h ↦
    hz (by simpa using add_mem (hs.1 h) (hs.2.1 _ t.2).1)
  obtain ⟨-, hP0, hD0⟩ := not_mem_lattice_of_mapped_point hF _ hL₁ hM₁ coordinate_height_bound_one h_arg_8691
  have h_loc_11712 : ∀ t : s, M₁.weierstrassP (z' - e t) = τ (L₁.weierstrassP (z - t)) := fun t ↦
    (not_mem_lattice_of_mapped_point hF _ hL₁ hM₁ (hzt t) (h_loc_2927 t)).2.1
  have h_loc_9617 : ∀ t : s, M₁.derivWeierstrassP (z' - e t) = τ (L₁.derivWeierstrassP (z - t)) :=
    fun t ↦ (not_mem_lattice_of_mapped_point hF _ hL₁ hM₁ (hzt t) (h_loc_2927 t)).2.2
  have hPe : ∀ t : s, M₁.weierstrassP (e t) = τ (L₁.weierstrassP t) := fun t ↦ (he t).1
  obtain ⟨A₁, A₂⟩ := weierstrass_p_scaled_lattice_sum h_ne_zero_1056 hL' hs z
  obtain ⟨B₁, B₂⟩ := weierstrass_p_scaled_lattice_sum h_loc_15369 h_loc_9724 hs'' z'
  refine (weierstrass_value_under_embedding hF _ hL₂ hM₂ (fun h ↦ exists_det_difference_representation.not.mp hz
    ((h_loc_9724 z').2 h)) (fun h ↦ hz ((hL' z).2 h)) ?_ ?_).symm
  · rw [B₁, A₁, ← Finset.sum_coe_sort s'', ← e.sum_comp, ← Finset.sum_coe_sort s]
    simp only [RingHom.coe_coe, map_mul, map_pow, map_inv₀, map_add, map_sum, map_sub, hP0, h_loc_11712,
      hPe]
  · rw [B₂, A₂, ← Finset.sum_coe_sort s'', ← e.sum_comp, ← Finset.sum_coe_sort s]
    simp only [RingHom.coe_coe, map_mul, map_pow, map_inv₀, map_add, map_sum, hD0, h_loc_9617]

end Corollaries_1.SubspaceDegree
