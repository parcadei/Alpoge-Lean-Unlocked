module
public import P.GTwoOverlattice_M61247
public import P.ExistsScaledPeriodPair_M58944
public import P.ExistsPeriodPairOfOverlattice_M79592
public import P.TorsionPointBoundOfSzpiro_M98598

@[expose] public section

namespace Corollaries_1

open WeierstrassCurve WeierstrassCurve.Affine

private theorem embedding_mem_algebraic_closure {F : Type} [Field F] [NumberField F] (σ : F →+* ℂ)
    (a : F) : σ a ∈ algebraicClosure ℚ ℂ :=
  mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic a).algHom σ.toRatAlgHom)

private theorem period_pair_multiple_formula (hU : sharp_szpiro_conjecture_4)
    (hF : sharp_szpiro_conjecture_3) {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
    (σ : F →+* ℂ) (hΔ : W.Δ ≠ 0) {L : PeriodPair} (hL : is_period_pair (W.map σ) L) {n : ℕ}
    (hn : 0 < n) {t : ℂ} (ht : t ∉ L.lattice) (hnt : (n : ℂ) * t ∈ L.lattice) :
    L.weierstrassP t ∈ algebraicClosure ℚ ℂ := by
  obtain ⟨h, hP⟩ := uniformization_point_eq_some hF hL ht
  have hmul : weierstrass_uniformization_point (W.map σ) L ((n : ℂ) * t) = n • weierstrass_uniformization_point (W.map σ) L t := by
    rw [← nsmul_eq_mul]
    exact map_nsmul (uniformization_hom hF hL) n t
  have h0 : n • (Point.some _ _ h : (W.map σ).toAffine.Point) = 0 := by
    rw [← hP, ← hmul]
    exact (eq_zero_iff_mem_lattice hF hL _).2 hnt
  have hx := (torsion_point_bound_of_szpiro hU hF W σ hΔ hn h h0).1
  have hP' : L.weierstrassP t = weierstrass_uniformization_coordinate (W.map σ) L t + σ W.b₂ / 12 := by
    rw [weierstrass_uniformization_coordinate, map_b₂]
    ring
  rw [hP']
  exact add_mem (mem_algebraicClosure_iff.2 hx)
    (div_mem (embedding_mem_algebraic_closure σ _) (ofNat_mem _ 12))

theorem parameter_algebraicity_of_szpiro (hU : sharp_szpiro_conjecture_4) (hF : sharp_szpiro_conjecture_3) :
    weierstrass_parameter_algebraicity := by
  intro F _ _ W₁ W₂ σ α hΔ₁ h_loc_5479 ⟨L₁, L₂, hL₁, hL₂, hα⟩
  rcases eq_or_ne α 0 with rfl | hα0
  · exact isAlgebraic_zero
  obtain ⟨L', hL', hg₂, hg₃, -⟩ := exists_scaled_period_pair L₂ hα0
  have hle : L₁.lattice ≤ L'.lattice := fun z hz => (hL' z).2 (hα z hz)
  obtain ⟨s, hs⟩ := exists_period_representatives hle
  obtain ⟨n, hn, four_mul_sq_le_size⟩ := exists_period_lattice_multiplier hle
  have hP : ∀ t ∈ s, L₁.weierstrassP t ∈ algebraicClosure ℚ ℂ := fun t ht =>
    period_pair_multiple_formula hU hF W₁ σ hΔ₁ hL₁ hn (hs.2.1 t ht).2
      (four_mul_sq_le_size t (hs.2.1 t ht).1)
  have h_mem_2223 : L₁.g₂ ∈ algebraicClosure ℚ ℂ := by
    rw [hL₁.1, map_c₄]
    exact div_mem (embedding_mem_algebraic_closure σ _) (ofNat_mem _ 12)
  have h_mem_1726 : L₁.g₃ ∈ algebraicClosure ℚ ℂ := by
    rw [hL₁.2, map_c₆]
    exact div_mem (embedding_mem_algebraic_closure σ _) (ofNat_mem _ 216)
  have h_mem_1308 : L₂.g₂ ∈ algebraicClosure ℚ ℂ := by
    rw [hL₂.1, map_c₄]
    exact div_mem (embedding_mem_algebraic_closure σ _) (ofNat_mem _ 12)
  have h_mem_465 : L₂.g₃ ∈ algebraicClosure ℚ ℂ := by
    rw [hL₂.2, map_c₆]
    exact div_mem (embedding_mem_algebraic_closure σ _) (ofNat_mem _ 216)
  have h4 : α ^ 4 * L₂.g₂ ∈ algebraicClosure ℚ ℂ := by
    rw [← hg₂, g_two_overlattice hs]
    exact add_mem h_mem_2223 (sum_mem fun t ht =>
      sub_mem (mul_mem (ofNat_mem _ 60) (pow_mem (hP t ht) 2)) (mul_mem (ofNat_mem _ 5) h_mem_2223))
  have abv_100 : α ^ 6 * L₂.g₃ ∈ algebraicClosure ℚ ℂ := by
    rw [← hg₃, g_three_overlattice hs]
    exact add_mem h_mem_1726 (sum_mem fun t ht => sub_mem (sub_mem
      (mul_mem (ofNat_mem _ 140) (pow_mem (hP t ht) 3))
      (mul_mem (mul_mem (ofNat_mem _ 21) h_mem_2223) (hP t ht))) (mul_mem (ofNat_mem _ 14) h_mem_1726))
  by_cases h2 : L₂.g₂ = 0
  · have h3 : L₂.g₃ ≠ 0 := by
      intro h3
      apply h_loc_5479
      rw [hL₂.1] at h2
      rw [hL₂.2] at h3
      have hc := (W₂.map σ).c_relation
      have hc₄ : (W₂.map σ).c₄ = 0 := by linear_combination 12 * h2
      have h_loc_21644 : (W₂.map σ).c₆ = 0 := by linear_combination 216 * h3
      rw [hc₄, h_loc_21644, map_Δ] at hc
      exact (map_eq_zero σ).1 (by linear_combination hc / 1728)
    refine IsAlgebraic.of_pow (n := 6) (by norm_num) (mem_algebraicClosure_iff.1 ?_)
    rw [show α ^ 6 = α ^ 6 * L₂.g₃ / L₂.g₃ by field_simp]
    exact div_mem abv_100 h_mem_465
  · refine IsAlgebraic.of_pow (n := 4) (by norm_num) (mem_algebraicClosure_iff.1 ?_)
    rw [show α ^ 4 = α ^ 4 * L₂.g₂ / L₂.g₂ by field_simp]
    exact div_mem h4 h_mem_1308

end Corollaries_1
