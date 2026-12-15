module
public import P.WeierstrassPScaledLatticeSum_M35431
public import P.MapAffinePointsSome_M50243
public import P.ExistsPointHomOfLatticeMap_M77296
public import P.TorsionPointBoundOfSzpiro_M98598
public import P.MemRangeOfIsAlgebraic_M55368
public import P.ExistsPeriodRepresentatives_M78374
public import P.ExistsPeriodPairOfOverlattice_M79592

@[expose] public section

namespace Corollaries_1

open WeierstrassCurve WeierstrassCurve.Affine

section Range

variable {K : Type} [Field K] (ι : K →+* ℂ) {W : WeierstrassCurve K} {V : WeierstrassCurve ℂ}

open Classical in
private lemma point_mem_range_of_coordinates (h : W.map ι = V) {x y : ℂ}
    (hxy : V.toAffine.Nonsingular x y) (hx : x ∈ ι.fieldRange) (hy : y ∈ ι.fieldRange) :
    Point.some x y hxy ∈ (map_affine_points_1 ι h).range := by
  obtain ⟨a, rfl⟩ := RingHom.mem_fieldRange.1 hx
  obtain ⟨b, rfl⟩ := RingHom.mem_fieldRange.1 hy
  subst h
  have hab : W.toAffine.Nonsingular a b := (W.toAffine.map_nonsingular ι.injective a b).1 hxy
  obtain ⟨_, e⟩ := map_affine_points_some_1 ι rfl hab
  exact ⟨_, e⟩

open Classical in
private lemma coords_mem_field_range_of_map (h : W.map ι = V) {x y : ℂ}
    (hxy : V.toAffine.Nonsingular x y) (hP : Point.some x y hxy ∈ (map_affine_points_1 ι h).range) :
    x ∈ ι.fieldRange ∧ y ∈ ι.fieldRange := by
  obtain ⟨P, hP⟩ := hP
  subst h
  cases P with
  | zero =>
    have h0 : map_affine_points_1 ι rfl (0 : W.toAffine.Point) = 0 := map_zero _
    exact (Point.some_ne_zero _ (hP.symm.trans h0)).elim
  | some a b hab =>
    obtain ⟨_, e⟩ := map_affine_points_some_1 ι rfl hab
    obtain ⟨rfl, rfl⟩ := Point.some.inj (e.symm.trans hP)
    exact ⟨RingHom.mem_fieldRange_self ι a, RingHom.mem_fieldRange_self ι b⟩

private lemma curve_coefficients_mem_field_range (h : W.map ι = V) :
    V.a₁ ∈ ι.fieldRange ∧ V.a₃ ∈ ι.fieldRange ∧ V.b₂ ∈ ι.fieldRange := by
  subst h
  exact ⟨RingHom.mem_fieldRange_self ι _, RingHom.mem_fieldRange_self ι _,
    (map_b₂ W ι).symm ▸ RingHom.mem_fieldRange_self ι _⟩

private lemma period_coords_mem_field_range (h : W.map ι = V) {L : PeriodPair} {w : ℂ}
    (hp : L.weierstrassP w ∈ ι.fieldRange) (hd : L.derivWeierstrassP w ∈ ι.fieldRange) :
    weierstrass_uniformization_coordinate V L w ∈ ι.fieldRange ∧ weierstrass_period_function V L w ∈ ι.fieldRange := by
  obtain ⟨h₁, h₃, h₂⟩ := curve_coefficients_mem_field_range ι h
  have hX : weierstrass_uniformization_coordinate V L w ∈ ι.fieldRange := sub_mem hp (div_mem h₂ (ofNat_mem _ 12))
  exact ⟨hX, div_mem (sub_mem (sub_mem hd (mul_mem h₁ hX)) h₃) (ofNat_mem _ 2)⟩

open Classical in
private lemma weierstrass_values_mem_field_range (hF : sharp_szpiro_conjecture_3) (h : W.map ι = V)
    {L : PeriodPair} (hL : is_period_pair V L) {w : ℂ} (hw : w ∉ L.lattice)
    (hP : weierstrass_uniformization_point V L w ∈ (map_affine_points_1 ι h).range) :
    L.weierstrassP w ∈ ι.fieldRange ∧ L.derivWeierstrassP w ∈ ι.fieldRange := by
  obtain ⟨hns, e⟩ := uniformization_point_eq_some hF hL hw
  rw [e] at hP
  obtain ⟨hx, hy⟩ := coords_mem_field_range_of_map ι h hns hP
  obtain ⟨h₁, h₃, h₂⟩ := curve_coefficients_mem_field_range ι h
  have component_mul_projection_apply : L.weierstrassP w = weierstrass_uniformization_coordinate V L w + V.b₂ / 12 := by
    rw [weierstrass_uniformization_coordinate, sub_add_cancel]
  have lie_derivation_defects : L.derivWeierstrassP w = 2 * weierstrass_period_function V L w + V.a₁ * weierstrass_uniformization_coordinate V L w + V.a₃ := by
    rw [weierstrass_period_function]
    ring
  refine ⟨component_mul_projection_apply ▸ add_mem hx (div_mem h₂ (ofNat_mem _ 12)), lie_derivation_defects ▸ ?_⟩
  exact add_mem (add_mem (mul_mem (ofNat_mem _ 2) hy) (mul_mem h₁ hx)) h₃

end Range

open Classical in
private lemma period_values_of_base_change (hU : sharp_szpiro_conjecture_4) (hF : sharp_szpiro_conjecture_3)
    {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ)
    (ι : AlgebraicClosure F →+* ℂ) (h : (W.baseChange (AlgebraicClosure F)).map ι = W.map σ)
    {L : PeriodPair} (hL : is_period_pair (W.map σ) L) {n : ℕ} (hn : 0 < n) {t : ℂ}
    (ht : (n : ℂ) * t ∈ L.lattice) : weierstrass_uniformization_point _ L t ∈ (map_affine_points_1 ι h).range := by
  by_cases h_le_2284 : t ∈ L.lattice
  · rw [(eq_zero_iff_mem_lattice hF hL t).2 h_le_2284]
    exact zero_mem _
  obtain ⟨hns, e⟩ := uniformization_point_eq_some hF hL h_le_2284
  rw [← nsmul_eq_mul] at ht
  have h_le_6114 : n • weierstrass_uniformization_point (W.map σ) L t = 0 :=
    (map_nsmul (uniformization_hom hF hL) n t).symm.trans
      ((eq_zero_iff_mem_lattice hF hL _).2 ht)
  rw [e] at h_le_6114 ⊢
  obtain ⟨hx, hy⟩ := torsion_point_bound_of_szpiro hU hF W σ hΔ hn hns h_le_6114
  obtain ⟨a, ha⟩ := RingHom.mem_range.1 (mem_range_of_is_algebraic ι hx)
  obtain ⟨b, hb⟩ := RingHom.mem_range.1 (mem_range_of_is_algebraic ι hy)
  exact point_mem_range_of_coordinates ι h hns (ha ▸ RingHom.mem_fieldRange_self ι a)
    (hb ▸ RingHom.mem_fieldRange_self ι b)

open Classical in
theorem period_pair_comparison_base_change (hU : sharp_szpiro_conjecture_4) (hF : sharp_szpiro_conjecture_3) {F : Type}
    [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (hΔ₁ : W₁.Δ ≠ 0)
    (σ : F →+* ℂ) (ι : AlgebraicClosure F →+* ℂ)
    (h₁ : (W₁.baseChange (AlgebraicClosure F)).map ι = W₁.map σ)
    (h₂ : (W₂.baseChange (AlgebraicClosure F)).map ι = W₂.map σ) {L₁ L₂ : PeriodPair}
    (hL₁ : is_period_pair (W₁.map σ) L₁) (hL₂ : is_period_pair (W₂.map σ) L₂) {β : ℂ}
    (hβ : IsAlgebraic ℚ β) (hmul : ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice)
    {Ψ : (W₁.map σ).toAffine.Point →+ (W₂.map σ).toAffine.Point}
    (hΨ : ∀ z, Ψ (weierstrass_uniformization_point _ L₁ z) = weierstrass_uniformization_point _ L₂ (β * z)) (P : weierstrass_representation_space W₁) :
    Ψ (map_affine_points_1 ι h₁ P) ∈ (map_affine_points_1 ι h₂).range := by
  obtain ⟨z, hz⟩ := uniformization_surjective hF hL₁ (map_affine_points_1 ι h₁ P)
  rw [← hz, hΨ]
  by_cases h_loc_10657 : β * z ∈ L₂.lattice
  · rw [(eq_zero_iff_mem_lattice hF hL₂ _).2 h_loc_10657]
    exact zero_mem _
  have h_ne_zero_1056 : β ≠ 0 := by
    rintro rfl
    exact h_loc_10657 (by simp)
  obtain ⟨L', hL', -, -, -⟩ := exists_scaled_period_pair L₂ h_ne_zero_1056
  have hle : L₁.lattice ≤ L'.lattice := fun ω hω ↦ (hL' ω).2 (hmul ω hω)
  obtain ⟨s, hs⟩ := exists_period_representatives hle
  obtain ⟨n, hn, h_loc⟩ := exists_period_lattice_multiplier hle
  have h_loc_20203 : z ∉ L'.lattice := fun h ↦ h_loc_10657 ((hL' z).1 h)
  obtain ⟨component_mul_projection_apply, lie_derivation_defects⟩ := weierstrass_p_scaled_lattice_sum h_ne_zero_1056 hL' hs z
  have hPz : weierstrass_uniformization_point _ L₁ z ∈ (map_affine_points_1 ι h₁).range := hz ▸ ⟨P, rfl⟩
  have h_loc_11712 : ∀ t ∈ s, weierstrass_uniformization_point _ L₁ t ∈ (map_affine_points_1 ι h₁).range := fun t ht ↦
    period_values_of_base_change hU hF W₁ hΔ₁ σ ι h₁ hL₁ hn (h_loc t (hs.2.1 t ht).1)
  have h_mem_2273 : ∀ t ∈ s, weierstrass_uniformization_point _ L₁ (z - t) ∈ (map_affine_points_1 ι h₁).range := by
    intro t ht
    have e := weierstrass_map_add hF hL₁ (z - t) t
    rw [sub_add_cancel] at e
    rw [eq_sub_of_add_eq e.symm]
    exact sub_mem hPz (h_loc_11712 t ht)
  have hz₁ : z ∉ L₁.lattice := fun h ↦ h_loc_20203 (hle h)
  have hzt : ∀ t ∈ s, z - t ∉ L₁.lattice := fun t ht h ↦
    h_loc_20203 (by simpa using add_mem (hle h) (hs.2.1 t ht).1)
  have hR := fun w hw hP ↦ weierstrass_values_mem_field_range ι hF h₁ hL₁ (w := w) hw hP
  have h_mem_1689 : β ∈ ι.fieldRange := by
    obtain ⟨b, hb⟩ := RingHom.mem_range.1 (mem_range_of_is_algebraic ι hβ)
    exact hb ▸ RingHom.mem_fieldRange_self ι b
  have hp : L₂.weierstrassP (β * z) ∈ ι.fieldRange := by
    rw [component_mul_projection_apply]
    refine mul_mem (pow_mem (inv_mem h_mem_1689) 2) (add_mem (hR z hz₁ hPz).1 (sum_mem fun t ht ↦ ?_))
    exact sub_mem (hR _ (hzt t ht) (h_mem_2273 t ht)).1 (hR t (hs.2.1 t ht).2 (h_loc_11712 t ht)).1
  have hd : L₂.derivWeierstrassP (β * z) ∈ ι.fieldRange := by
    rw [lie_derivation_defects]
    refine mul_mem (pow_mem (inv_mem h_mem_1689) 3) (add_mem (hR z hz₁ hPz).2 (sum_mem fun t ht ↦ ?_))
    exact (hR _ (hzt t ht) (h_mem_2273 t ht)).2
  obtain ⟨hns, e⟩ := uniformization_point_eq_some hF hL₂ h_loc_10657
  obtain ⟨hX, hY⟩ := period_coords_mem_field_range ι h₂ hp hd
  rw [e]
  exact point_mem_range_of_coordinates ι h₂ hns hX hY

end Corollaries_1
