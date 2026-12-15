module
public import P.WeierstrassCoordinateLaws_M81398
import P.SharpSzpiroConjectureHolds_M47446
import P.WeierstrassMeromorphicity_M94959
import P.PeriodLatticeCountable_M49247
import P.HalfPeriodCubicEqZero_M83996
import P.WeierstrassPAndDerivLimitsAtZero_M95705
import P.WeierstrassMeromorphicity_M79526

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal
open Filter Topology

private theorem weierstrass_duplication_formula (M : PeriodPair) {z : ℂ} (hz : z ∉ M.lattice)
    (h2 : z + z ∉ M.lattice) :
    M.weierstrassP (z + z) =
        ((12 * M.weierstrassP z ^ 2 - M.g₂) / (2 * M.derivWeierstrassP z)) ^ 2 / 4 -
          2 * M.weierstrassP z ∧
      M.derivWeierstrassP (z + z) = -(M.derivWeierstrassP z + (12 * M.weierstrassP z ^ 2 - M.g₂) /
        (2 * M.derivWeierstrassP z) * (M.weierstrassP (z + z) - M.weierstrassP z)) := by
  obtain ⟨hP, hP'⟩ := weierstrass_meromorphicity_1 M z hz
  obtain ⟨hQ, hQ'⟩ := weierstrass_meromorphicity_1 M (z + z) h2
  have hY : M.derivWeierstrassP z ≠ 0 := fun h ↦
    h2 (two_mul z ▸ ((weierstrass_meromorphic_bound_holds sharp_szpiro_conjecture_holds_1 M).2 z hz).1 h)
  have hs := hasDerivAt_iff_tendsto_slope.1 hP
  have hs' := hasDerivAt_iff_tendsto_slope.1 hP'
  have hw : ∀ᶠ w in 𝓝[≠] z, w ∉ M.lattice :=
    nhdsWithin_le_nhds (M.isClosed_lattice.isOpen_compl.mem_nhds hz)
  have eva_108 : ∀ᶠ w in 𝓝[≠] z, w ≠ z := self_mem_nhdsWithin
  have exists_bounded_automorphy_factor_1 : ∀ᶠ w in 𝓝[≠] z, slope M.weierstrassP z w ≠ 0 := hs.eventually_ne hY
  have hlo_168 : ∀ᶠ w in 𝓝[≠] z, w ∉ M.lattice ∧ w ≠ z ∧ M.weierstrassP z ≠ M.weierstrassP w := by
    filter_upwards [hw, eva_108, exists_bounded_automorphy_factor_1] with w h₁ h₂ h₃
    refine ⟨h₁, h₂, fun h ↦ h₃ ?_⟩
    rw [slope_def_field, h, sub_self, zero_div]
  have hl : Tendsto (fun w ↦ weierstrass_pair_value_1 M z w) (𝓝[≠] z)
      (𝓝 ((6 * M.weierstrassP z ^ 2 - M.g₂ / 2) / M.derivWeierstrassP z)) := by
    refine (hs'.div hs hY).congr' ?_
    filter_upwards [eva_108] with w hwz
    simp only [Pi.div_apply, slope_def_field, weierstrass_pair_value_1]
    rw [div_div_div_cancel_right₀ (sub_ne_zero.2 hwz), ← neg_div_neg_eq, neg_sub, neg_sub]
  have log_height_add_le_of_finrank_le : Tendsto (fun w ↦ z + w) (𝓝[≠] z) (𝓝 (z + z)) :=
    ((continuous_const.add continuous_id).tendsto' z (z + z) rfl).mono_left nhdsWithin_le_nhds
  have hPz : Tendsto M.weierstrassP (𝓝[≠] z) (𝓝 (M.weierstrassP z)) :=
    hP.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h_loc_2631 : Tendsto (fun w ↦ M.weierstrassP (z + w)) (𝓝[≠] z) (𝓝 (M.weierstrassP (z + z))) :=
    hQ.continuousAt.tendsto.comp log_height_add_le_of_finrank_le
  have h_mem_1677 : Tendsto (fun w ↦ M.derivWeierstrassP (z + w)) (𝓝[≠] z)
      (𝓝 (M.derivWeierstrassP (z + z))) :=
    hQ'.continuousAt.tendsto.comp log_height_add_le_of_finrank_le
  have hl' : (12 * M.weierstrassP z ^ 2 - M.g₂) / (2 * M.derivWeierstrassP z) =
      (6 * M.weierstrassP z ^ 2 - M.g₂ / 2) / M.derivWeierstrassP z := by
    field_simp
    ring
  rw [hl']
  have hx : M.weierstrassP (z + z) = ((6 * M.weierstrassP z ^ 2 - M.g₂ / 2) /
      M.derivWeierstrassP z) ^ 2 / 4 - 2 * M.weierstrassP z := by
    have hlim := (((hl.pow 2).div_const 4).sub (tendsto_const_nhds (x := M.weierstrassP z))).sub hPz
    refine (tendsto_nhds_unique (h_loc_2631.congr' ?_) hlim).trans (by ring)
    filter_upwards [hlo_168] with w hg
    exact weierstrass_meromorphic_reduction sharp_szpiro_conjecture_holds_1 weierstrass_meromorphicity_1
      weierstrass_p_and_deriv_limits_at_zero M z w hz hg.1 hg.2.2
  refine ⟨hx, ?_⟩
  have hlim := ((tendsto_const_nhds (x := M.derivWeierstrassP z)).add
    (hl.mul (h_loc_2631.sub (tendsto_const_nhds (x := M.weierstrassP z))))).neg
  refine tendsto_nhds_unique (h_mem_1677.congr' ?_) hlim
  filter_upwards [hlo_168] with w hg
  exact weierstrass_meromorphicity weierstrass_meromorphicity_1
    (weierstrass_meromorphic_reduction sharp_szpiro_conjecture_holds_1 weierstrass_meromorphicity_1
      weierstrass_p_and_deriv_limits_at_zero) M z w hz hg.1 hg.2.2

theorem period_weierstrass_coordinate_laws (M : PeriodPair) (K : Subfield ℂ) {m : ℕ}
    (hK : ∀ z, (m : ℂ) * z ∈ M.lattice → z ∉ M.lattice →
      M.weierstrassP z ∈ K ∧ M.derivWeierstrassP z ∈ K) (hg₂ : M.g₂ ∈ K) (hg₃ : M.g₃ ∈ K) :
    WeierstrassCoordinateLaws (period_torsion_subgroup M m) (⟨M.g₂, hg₂⟩ : K) ⟨M.g₃, hg₃⟩ (torsion_field_value M K m) (period_index_field_element M K m) := by
  have hN : ∀ a : scaled_period_lattice M m, a ∈ period_torsion_subgroup M m ↔ (a : ℂ) ∈ M.lattice := fun _ ↦ Iff.rfl
  have hX : ∀ a : scaled_period_lattice M m, a ∉ period_torsion_subgroup M m →
      (torsion_field_value M K m a : ℂ) = M.weierstrassP a := fun a ha ↦ by
    simp [torsion_field_value, (hK a a.2 ((hN a).not.1 ha)).1]
  have hY : ∀ a : scaled_period_lattice M m, a ∉ period_torsion_subgroup M m →
      (period_index_field_element M K m a : ℂ) = M.derivWeierstrassP a := fun a ha ↦ by
    simp [period_index_field_element, (hK a a.2 ((hN a).not.1 ha)).2]
  have hXe : ∀ a b : scaled_period_lattice M m, a ∉ period_torsion_subgroup M m → b ∉ period_torsion_subgroup M m →
      (torsion_field_value M K m a = torsion_field_value M K m b ↔ M.weierstrassP a = M.weierstrassP b) :=
    fun a b ha hb ↦ by rw [← hX a ha, ← hX b hb, Subtype.ext_iff]
  refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_, fun a b hab ↦ ?_, fun a b ha hb hab eva_108 ↦ ?_,
    fun a ha h2 ↦ ?_, fun a b ha hb he ↦ ?_, fun a ha ↦ ?_⟩
  · apply Subtype.ext
    push_cast [hX a ha, hY a ha]
    exact M.derivWeierstrassP_sq a ((hN a).not.1 ha)
  · have hna : -a ∉ period_torsion_subgroup M m := neg_mem_iff.not.2 ha
    refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
    · rw [hX _ hna, hX a ha, AddSubgroup.coe_neg, M.weierstrassP_neg]
    · rw [Subfield.coe_neg, hY _ hna, hY a ha, AddSubgroup.coe_neg, M.derivWeierstrassP_neg]
  · have hc : (a : ℂ) = b + ((a - b : scaled_period_lattice M m) : ℂ) := by push_cast; ring
    have hP : M.weierstrassP a = M.weierstrassP b := by
      rw [hc, M.weierstrassP_add_coe b ⟨_, (hN _).1 hab⟩]
    have hQ : M.derivWeierstrassP a = M.derivWeierstrassP b := by
      rw [hc, M.derivWeierstrassP_add_coe b ⟨_, (hN _).1 hab⟩]
    exact ⟨by simp only [torsion_field_value, hP], by simp only [period_index_field_element, hQ]⟩
  · have hne' : M.weierstrassP a ≠ M.weierstrassP b := (hXe a b ha hb).not.1 eva_108
    have hP := weierstrass_meromorphic_reduction sharp_szpiro_conjecture_holds_1 weierstrass_meromorphicity_1
      weierstrass_p_and_deriv_limits_at_zero M a b ((hN a).not.1 ha) ((hN b).not.1 hb) hne'
    have hQ := weierstrass_meromorphicity weierstrass_meromorphicity_1
      (weierstrass_meromorphic_reduction sharp_szpiro_conjecture_holds_1 weierstrass_meromorphicity_1
        weierstrass_p_and_deriv_limits_at_zero) M a b ((hN a).not.1 ha) ((hN b).not.1 hb) hne'
    rw [weierstrass_pair_value_1] at hP hQ
    refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
    · push_cast [hX a ha, hX b hb, hX _ hab, hY a ha, hY b hb]
      exact hP
    · push_cast [hX a ha, hX b hb, hX _ hab, hY a ha, hY b hb, hY _ hab]
      exact hQ
  · obtain ⟨hP, hQ⟩ := weierstrass_duplication_formula M ((hN a).not.1 ha) ((hN _).not.1 h2)
    refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
    · push_cast [hX a ha, hX _ h2, hY a ha]
      exact hP
    · push_cast [hX a ha, hX _ h2, hY a ha, hY _ h2]
      exact hQ
  · rw [hN, hN]
    push_cast
    exact (sharp_szpiro_conjecture_holds_1 M).2 a ((hN a).not.1 ha) b ((hN b).not.1 hb)
      ((hXe a b ha hb).1 he)
  · rw [hN, AddSubgroup.coe_add, ← two_mul,
      ← (weierstrass_meromorphic_bound_holds sharp_szpiro_conjecture_holds_1 M).2 a ((hN a).not.1 ha), ← hY a ha]
    exact ZeroMemClass.coe_eq_zero.symm

end Corollaries_1.SubspaceDegree
