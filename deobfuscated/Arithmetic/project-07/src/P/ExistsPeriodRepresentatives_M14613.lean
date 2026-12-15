module
public import P.ExistsPeriodPairOfOverlattice_M79592
public import P.EqZeroIffMemLattice_M64649
public import P.InjectiveMapAffinePoint_M71264

@[expose] public section

namespace Corollaries_1

private theorem uniformization_map_condition (hF : sharp_szpiro_conjecture_3) (τ : ℂ →+* ℂ)
    {W : WeierstrassCurve ℂ} {L L₁ : PeriodPair} (hL : is_period_pair W L)
    (hL₁ : is_period_pair (W.map τ) L₁) {t u : ℂ} (ht : t ∉ L.lattice) (hu : u ∉ L₁.lattice)
    (h : weierstrass_uniformization_point (W.map τ) L₁ u = map_affine_weierstrass_point τ (weierstrass_uniformization_point W L t)) :
    L₁.weierstrassP u = τ (L.weierstrassP t) := by
  obtain ⟨h₁, e₁⟩ := uniformization_point_eq_some hF hL ht
  obtain ⟨h₂, e₂⟩ := uniformization_point_eq_some hF hL₁ hu
  rw [e₁, e₂] at h
  simp only [map_affine_weierstrass_point] at h
  injection h with hx
  simp only [weierstrass_uniformization_coordinate, map_sub, map_div₀, WeierstrassCurve.map_b₂, map_ofNat] at hx
  linear_combination hx

theorem exists_period_representatives_1 (hF : sharp_szpiro_conjecture_3) (τ : ℂ →+* ℂ)
    {W : WeierstrassCurve ℂ} {L L₁ L' : PeriodPair} {s : Finset ℂ} (hL : is_period_pair W L)
    (hL₁ : is_period_pair (W.map τ) L₁) (hs : period_representatives L L' s) :
    ∃ (L'' : PeriodPair) (s'' : Finset ℂ), period_representatives L₁ L'' s'' ∧
      ∃ e : s ≃ s'', ∀ t : s, L₁.weierstrassP (e t) = τ (L.weierstrassP t) ∧
        weierstrass_uniformization_point (W.map τ) L₁ (e t) = map_affine_weierstrass_point τ (weierstrass_uniformization_point W L t) := by
  obtain ⟨h_mem_1872, h_mem_2222, h_inj_46, h_arg_2097⟩ := hs
  obtain ⟨n, hn, h_loc⟩ := exists_period_lattice_multiplier h_mem_1872
  let P := uniformization_hom hF hL
  let P₁ := uniformization_hom hF hL₁
  let Φ : W.toAffine.Point →+ (W.map τ).toAffine.Point := map_affine_points_2 τ
  have hP0 : ∀ z, P z = 0 ↔ z ∈ L.lattice := eq_zero_iff_mem_lattice hF hL
  have h_ne_zero_1106 : ∀ z, P₁ z = 0 ↔ z ∈ L₁.lattice := eq_zero_iff_mem_lattice hF hL₁
  have hΦ : Function.Injective Φ := injective_map_affine_point τ
  let M : AddSubgroup ℂ := ((L'.lattice.toAddSubgroup.map P).map Φ).comap P₁
  have h_iff_53 : ∀ z, z ∈ M ↔ ∃ y ∈ L'.lattice, Φ (P y) = P₁ z := by
    intro z
    simp only [M, AddSubgroup.mem_comap, AddSubgroup.mem_map, Submodule.mem_toAddSubgroup]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, h⟩
      exact ⟨y, hy, h⟩
    · rintro ⟨y, hy, h⟩
      exact ⟨_, ⟨y, hy, rfl⟩, h⟩
  have h_loc_23854 : ∀ x ∈ L₁.lattice, x ∈ M := fun x hx =>
    (h_iff_53 x).2 ⟨0, zero_mem _, by rw [map_zero, map_zero, (h_ne_zero_1106 x).2 hx]⟩
  have hM : ∀ x ∈ M, (n : ℂ) * x ∈ L₁.lattice := by
    intro x hx
    obtain ⟨y, hy, h⟩ := (h_iff_53 x).1 hx
    rw [← h_ne_zero_1106, ← nsmul_eq_mul, map_nsmul, ← h, ← map_nsmul, ← map_nsmul, nsmul_eq_mul,
      (hP0 _).2 (h_loc y hy), map_zero]
  obtain ⟨L'', h_loc_9724⟩ := exists_period_pair_of_overlattice L₁ M hn h_loc_23854 hM
  choose e he using fun t : ℂ =>
    uniformization_surjective hF hL₁ (map_affine_weierstrass_point τ (weierstrass_uniformization_point W L t))
  have lie_bracket_eq_zero_of_ne : ∀ t, P₁ (e t) = Φ (P t) := he
  have hlo_102 : ∀ t t', P₁ (e t) = P₁ (e t') → t - t' ∈ L.lattice := by
    intro t t' h
    rw [lie_bracket_eq_zero_of_ne, lie_bracket_eq_zero_of_ne] at h
    rw [← hP0, map_sub, hΦ h, sub_self]
  have hnot : ∀ t ∈ s, e t ∉ L₁.lattice := by
    intro t ht h
    apply (h_mem_2222 t ht).2
    rw [← hP0]
    apply hΦ
    rw [map_zero, ← lie_bracket_eq_zero_of_ne, (h_ne_zero_1106 _).2 h]
  have h_inj_73 : ∀ t ∈ s, ∀ t' ∈ s, e t = e t' → t = t' := fun t ht t' ht' h =>
    h_inj_46 t ht t' ht' (hlo_102 t t' (by rw [h]))
  refine ⟨L'', s.image e, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun x hx => (h_loc_9724 x).2 (h_loc_23854 x hx)
  · simp only [Finset.mem_image]
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨(h_loc_9724 _).2 ((h_iff_53 _).2 ⟨t, (h_mem_2222 t ht).1, (lie_bracket_eq_zero_of_ne t).symm⟩), hnot t ht⟩
  · simp only [Finset.mem_image]
    rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩ h
    rw [h_inj_46 t ht t' ht' (hlo_102 t t' ?_)]
    rw [← sub_eq_zero, ← map_sub, (h_ne_zero_1106 _).2 h]
  · intro z hz
    obtain ⟨y, hy, h⟩ := (h_iff_53 z).1 ((h_loc_9724 z).1 hz)
    rcases h_arg_2097 y hy with hyL | ⟨t, ht, field_condition_of_dehomogenization_1⟩
    · left
      rw [← h_ne_zero_1106, ← h, (hP0 y).2 hyL, map_zero]
    · right
      refine ⟨e t, Finset.mem_image_of_mem e ht, ?_⟩
      rw [← h_ne_zero_1106, map_sub, ← h, lie_bracket_eq_zero_of_ne, ← map_sub, ← map_sub, (hP0 _).2 field_condition_of_dehomogenization_1, map_zero]
  · refine ⟨Equiv.ofBijective (fun t : s => ⟨e t, Finset.mem_image_of_mem e t.2⟩) ⟨?_, ?_⟩, ?_⟩
    · rintro ⟨t, ht⟩ ⟨t', ht'⟩ h
      exact Subtype.ext (h_inj_73 t ht t' ht' (congrArg Subtype.val h))
    · rintro ⟨_, h⟩
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h
      exact ⟨⟨t, ht⟩, rfl⟩
    · rintro ⟨t, ht⟩
      exact ⟨uniformization_map_condition hF τ hL hL₁ (h_mem_2222 t ht).2 (hnot t ht) (he t),
        he t⟩

end Corollaries_1
