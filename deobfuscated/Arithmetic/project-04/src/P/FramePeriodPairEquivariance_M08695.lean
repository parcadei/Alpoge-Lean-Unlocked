module
public import P.TorsionCoordEqImpEqOrNeg_M88093
public import P.ExistsLatticeHomothety_M13299
public import P.ExistsTorsionPointHom_M11482
public import P.EqZeroIffMemLattice_M64649
public import P.TorsionMapMatrixApply_M98977
public import P.ValuationPolynomialPropertyHolds_M60395
public import P.SharpSzpiroConjectureHolds_M47446

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open WeierstrassCurve.Affine
open scoped MatrixGroups Classical

private noncomputable def scaled_lattice_equiv (L L' : PeriodPair) {c : ℂ} (hc : c ≠ 0)
    (h : ∀ z, z ∈ L'.lattice ↔ c⁻¹ * z ∈ L.lattice) : L.lattice ≃ L'.lattice where
  toFun l := ⟨c * l, (h _).2 (by rw [inv_mul_cancel_left₀ hc]; exact l.2)⟩
  invFun l := ⟨c⁻¹ * l, (h _).1 l.2⟩
  left_inv l := Subtype.ext (inv_mul_cancel_left₀ hc _)
  right_inv l := Subtype.ext (mul_inv_cancel_left₀ hc _)

private lemma lattice_eisenstein_sum_scale {L L' : PeriodPair} {c : ℂ} (hc : c ≠ 0)
    (h : ∀ z, z ∈ L'.lattice ↔ c⁻¹ * z ∈ L.lattice) (n : ℕ) : L'.G n = (c ^ n)⁻¹ * L.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (scaled_lattice_equiv L L' hc h).tsum_eq, ← tsum_mul_left]
  congr with l
  change ((c * l : ℂ) ^ n)⁻¹ = (c ^ n)⁻¹ * ((l : ℂ) ^ n)⁻¹
  rw [mul_pow, mul_inv]

private lemma weierstrass_p_scaled_lattice {L L' : PeriodPair} {c : ℂ} (hc : c ≠ 0)
    (h : ∀ z, z ∈ L'.lattice ↔ c⁻¹ * z ∈ L.lattice) (z : ℂ) :
    L'.weierstrassP (c * z) = (c ^ 2)⁻¹ * L.weierstrassP z := by
  rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP, ← (scaled_lattice_equiv L L' hc h).tsum_eq,
    ← tsum_mul_left]
  congr with l
  change 1 / (c * z - c * l) ^ 2 - 1 / (c * l) ^ 2 = (c ^ 2)⁻¹ * (1 / (z - l) ^ 2 - 1 / (l : ℂ) ^ 2)
  rw [← mul_sub, mul_pow, mul_pow, one_div, one_div, one_div, one_div, mul_inv, mul_inv, mul_sub]

private lemma modular_torsion_coordinate_of_scale {V : WeierstrassCurve ℂ} {Λ : PeriodPair} {c : ℂ}
    {σ : ℍ} (p : ℕ) (hΛ : is_period_pair V Λ) (hc : c ≠ 0)
    (h_le_4309 : ∀ z, z ∈ Λ.lattice ↔ ∃ ω ∈ (period_pair_of_tau σ).lattice, z = c * ω) (u : Fin 2 → ZMod p) :
    modular_torsion_coordinate 0 p u σ = V.c₄ * V.c₆ / V.Δ * (weierstrass_uniformization_coordinate V Λ (c * scaled_period_vector p u σ) + V.b₂ / 12) := by
  have h : ∀ z, z ∈ Λ.lattice ↔ c⁻¹ * z ∈ (period_pair_of_tau σ).lattice := fun z => by
    rw [h_le_4309]
    refine ⟨?_, fun hz => ⟨_, hz, (mul_inv_cancel_left₀ hc z).symm⟩⟩
    rintro ⟨ω, hω, rfl⟩
    rwa [inv_mul_cancel_left₀ hc]
  have hg₂ : Λ.g₂ = (c ^ 4)⁻¹ * (period_pair_of_tau σ).g₂ := by
    rw [PeriodPair.g₂, PeriodPair.g₂, lattice_eisenstein_sum_scale hc h]
    ring
  have hg₃ : Λ.g₃ = (c ^ 6)⁻¹ * (period_pair_of_tau σ).g₃ := by
    rw [PeriodPair.g₃, PeriodPair.g₃, lattice_eisenstein_sum_scale hc h]
    ring
  have h₄ : V.c₄ = (c ^ 4)⁻¹ * upper_half_plane_function σ := by
    have h₁ := hΛ.1
    rw [hg₂] at h₁
    rw [upper_half_plane_function]
    linear_combination (-12 : ℂ) * h₁
  have h₆ : V.c₆ = (c ^ 6)⁻¹ * upper_half_plane_function_1 σ := by
    have h₁ := hΛ.2
    rw [hg₃] at h₁
    rw [upper_half_plane_function_1]
    linear_combination (-216 : ℂ) * h₁
  have hΔ : V.Δ = (c ^ 12)⁻¹ * upper_half_plane_value σ := by
    have hr := V.c_relation
    rw [h₄, h₆] at hr
    rw [upper_half_plane_value]
    linear_combination (1 / 1728 : ℂ) * hr
  have hx : weierstrass_uniformization_coordinate V Λ (c * scaled_period_vector p u σ) + V.b₂ / 12 = (c ^ 2)⁻¹ * modular_torsion_value p u σ := by
    rw [weierstrass_uniformization_coordinate, sub_add_cancel, weierstrass_p_scaled_lattice hc h, modular_torsion_value]
  have hk : (c ^ 12)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hc)
  rw [h₄, h₆, hΔ, hx]
  rw [show (c ^ 4)⁻¹ * upper_half_plane_function σ * ((c ^ 6)⁻¹ * upper_half_plane_function_1 σ) / ((c ^ 12)⁻¹ * upper_half_plane_value σ) *
      ((c ^ 2)⁻¹ * modular_torsion_value p u σ) =
      (c ^ 12)⁻¹ * (upper_half_plane_function σ * upper_half_plane_function_1 σ * modular_torsion_value p u σ) / ((c ^ 12)⁻¹ * upper_half_plane_value σ) by ring,
    mul_div_mul_left _ _ hk]
  rfl

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type} [Field L]
  [NumberField L]

theorem frame_period_pair_equivariance (f : Frame W p L) (hj : jInv_1 W ≠ 0) (hj' : jInv_1 W ≠ 1728)
    (hp : 1000 ≤ p) (s : L ≃ₐ[ℚ] L) (a : F →+* L) (τ : ℂ ≃+* ℂ) (hτ : ∀ x, τ (f.ι x) = f.ι (s x))
    {Λ₁ Λ₂ : PeriodPair} {c₁ c₂ : ℂ} (h_cont_51 : is_period_pair (W.map (f.ι.comp a)) Λ₁) (hc₁ : c₁ ≠ 0)
    (h_arg_10678 : ∀ z, z ∈ Λ₁.lattice ↔ ∃ ω ∈ (period_pair_of_tau (f.τ a)).lattice, z = c₁ * ω)
    (h_le_6791 : is_period_pair (W.map (f.ι.comp ((s : L →+* L).comp a))) Λ₂) (hc₂ : c₂ ≠ 0)
    (h_arg_551 : ∀ z, z ∈ Λ₂.lattice ↔ ∃ ω ∈ (period_pair_of_tau (f.τ ((s : L →+* L).comp a))).lattice, z = c₂ * ω)
    (h : (W.map (f.ι.comp a)).map (τ : ℂ →+* ℂ) = W.map (f.ι.comp ((s : L →+* L).comp a))) :
    ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧ ∀ v,
      map_affine_points_1 (τ : ℂ →+* ℂ) h (weierstrass_uniformization_point (W.map (f.ι.comp a)) Λ₁ (c₁ * scaled_period_vector p v (f.τ a))) =
        weierstrass_uniformization_point (W.map (f.ι.comp ((s : L →+* L).comp a))) Λ₂
          (c₂ * scaled_period_vector p ((ε • f.S s a) *ᵥ v) (f.τ ((s : L →+* L).comp a))) := by
  set b := (s : L →+* L).comp a
  set h_le_8770 := W.map (f.ι.comp a)
  set OrbitChartFamily := W.map (f.ι.comp b) with h_le_6269
  have hF := sharp_szpiro_conjecture_holds_1
  obtain ⟨e₁, he₁, h_arg_3927⟩ := exists_torsion_point_hom (f.τ a) p h_cont_51 hc₁ h_arg_10678
  obtain ⟨e₂, he₂, h_arg_10299⟩ := exists_torsion_point_hom (f.τ b) p h_le_6791 hc₂ h_arg_551
  have hΔ : W.Δ ≠ 0 := fun h₀ => hj (by simp [jInv_1, h₀])
  have h₄ : W.c₄ ≠ 0 := fun h₀ => hj (by simp [jInv_1, h₀])
  have h₆ : W.c₆ ≠ 0 := fun h₀ => hj' (by
    rw [jInv_1, div_eq_iff hΔ]
    linear_combination (-1 : F) * W.c_relation + W.c₆ * h₀)
  have hK : OrbitChartFamily.c₄ * OrbitChartFamily.c₆ / OrbitChartFamily.Δ ≠ 0 := by
    rw [h_le_6269, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, WeierstrassCurve.map_Δ]
    exact div_ne_zero (mul_ne_zero ((map_ne_zero _).2 h₄) ((map_ne_zero _).2 h₆))
      ((map_ne_zero _).2 hΔ)
  have dif_105 : (f.S s a).det ≠ 0 := by
    intro h₀
    have h₁ := f.det s a
    rw [h₀, ZMod.val_zero, pow_zero] at h₁
    exact f.root.ne_one (Fact.out : p.Prime).one_lt (s.injective (h₁.trans (map_one s).symm))
  have hX : ∀ v, (τ : ℂ →+* ℂ) (weierstrass_uniformization_coordinate h_le_8770 Λ₁ (c₁ * scaled_period_vector p v (f.τ a))) =
      weierstrass_uniformization_coordinate OrbitChartFamily Λ₂ (c₂ * scaled_period_vector p (f.S s a *ᵥ v) (f.τ b)) := by
    intro v
    have key : τ (modular_torsion_coordinate 0 p v (f.τ a)) = modular_torsion_coordinate 0 p (f.S s a *ᵥ v) (f.τ b) := by
      rw [← f.map_torsion_coordinate_2, hτ, f.rep_apply_of_differential_action, f.map_torsion_coordinate_2]
    rw [modular_torsion_coordinate_of_scale p h_cont_51 hc₁ h_arg_10678 v,
      modular_torsion_coordinate_of_scale p h_le_6791 hc₂ h_arg_551 (f.S s a *ᵥ v)] at key
    have hc₄ : τ h_le_8770.c₄ = OrbitChartFamily.c₄ := by rw [← h]; exact (WeierstrassCurve.map_c₄ h_le_8770 (τ : ℂ →+* ℂ)).symm
    have h_loc_21644 : τ h_le_8770.c₆ = OrbitChartFamily.c₆ := by rw [← h]; exact (WeierstrassCurve.map_c₆ h_le_8770 (τ : ℂ →+* ℂ)).symm
    have hd : τ h_le_8770.Δ = OrbitChartFamily.Δ := by rw [← h]; exact (WeierstrassCurve.map_Δ h_le_8770 (τ : ℂ →+* ℂ)).symm
    have hb₂ : τ h_le_8770.b₂ = OrbitChartFamily.b₂ := by rw [← h]; exact (WeierstrassCurve.map_b₂ h_le_8770 (τ : ℂ →+* ℂ)).symm
    simp only [map_mul, map_div₀, map_add, map_ofNat, hc₄, h_loc_21644, hd, hb₂] at key
    exact add_right_cancel (mul_left_cancel₀ hK key)
  have projection_intertwines_matrix : ∀ v, torsion_map_matrix e₁ e₂ (map_affine_points_1 (τ : ℂ →+* ℂ) h) *ᵥ v = f.S s a *ᵥ v ∨
      torsion_map_matrix e₁ e₂ (map_affine_points_1 (τ : ℂ →+* ℂ) h) *ᵥ v = -(f.S s a *ᵥ v) := by
    intro v
    by_cases wed_100 : v = 0
    · left
      simp [wed_100]
    refine Or.imp (fun e => he₂.1 e) (fun e => he₂.1 e) ?_
    rw [torsion_map_matrix_apply he₂, map_neg, h_arg_3927, h_arg_10299]
    have hza : c₁ * scaled_period_vector p v (f.τ a) ∉ Λ₁.lattice := by
      rw [← eq_zero_iff_mem_lattice hF h_cont_51, ← h_arg_3927]
      exact fun h₀ => wed_100 (he₁.1 (h₀.trans (map_zero e₁).symm))
    have hzb : c₂ * scaled_period_vector p (f.S s a *ᵥ v) (f.τ b) ∉ Λ₂.lattice := by
      rw [← eq_zero_iff_mem_lattice hF h_le_6791, ← h_arg_10299]
      exact fun h₀ => wed_100 (eq_zero_of_mulVec_eq_zero dif_105 (he₂.1 (h₀.trans (map_zero e₂).symm)))
    obtain ⟨hna, hPa⟩ := uniformization_point_eq_some hF h_cont_51 hza
    obtain ⟨hnb, hPb⟩ := uniformization_point_eq_some hF h_le_6791 hzb
    obtain ⟨h', is_unit_of_matrix_base_change⟩ := map_affine_points_some_1 (τ : ℂ →+* ℂ) h hna
    rw [hPa, hPb, is_unit_of_matrix_base_change, Point.neg_some]
    rcases Y_eq_of_X_eq h'.1 hnb.1 (hX v) with hy | hy
    · left
      simp only [Point.some.injEq]
      exact ⟨hX v, hy⟩
    · right
      simp only [Point.some.injEq]
      exact ⟨hX v, hy⟩
  obtain ⟨U, hU, hMU⟩ := valuation_polynomial_property_holds p {1, -1} (torsion_map_matrix e₁ e₂
      (map_affine_points_1 (τ : ℂ →+* ℂ) h)) (f.S s a) (by omega) (Finset.card_le_two.trans (by norm_num))
    fun v => (projection_intertwines_matrix v).elim (fun e => ⟨1, by simp, by simpa using e⟩)
      (fun e => ⟨-1, by simp, by simpa [neg_mulVec] using e⟩)
  have hε : ∀ ε : ZMod p, U = ε • 1 → ∀ v,
      map_affine_points_1 (τ : ℂ →+* ℂ) h (weierstrass_uniformization_point h_le_8770 Λ₁ (c₁ * scaled_period_vector p v (f.τ a))) =
        weierstrass_uniformization_point OrbitChartFamily Λ₂ (c₂ * scaled_period_vector p ((ε • f.S s a) *ᵥ v) (f.τ b)) := by
    intro ε hεU v
    rw [← h_arg_3927, ← h_arg_10299, ← torsion_map_matrix_apply he₂, hMU, hεU, smul_mul_assoc, one_mul]
  rcases Finset.mem_insert.1 hU with hU | hU
  · exact ⟨1, Or.inl rfl, hε 1 (by rw [hU, one_smul])⟩
  · exact ⟨-1, Or.inr rfl, hε (-1) (by rw [Finset.mem_singleton.1 hU, neg_one_smul])⟩

end Corollaries_1.SubspaceDegree
