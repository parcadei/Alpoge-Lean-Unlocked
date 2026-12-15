module

public import P.WeierstrassUniformizationCoordinate_M78254

public section

namespace Corollaries_1

open Filter Topology

private theorem add_not_mem_lattice_of_p_ne {L : PeriodPair} {z w : ℂ}
    (h : L.weierstrassP z ≠ L.weierstrassP w) : z + w ∉ L.lattice := by
  intro hzw
  apply h
  have hw : w = -z + ((⟨z + w, hzw⟩ : L.lattice) : ℂ) := by simp
  rw [hw, L.weierstrassP_add_coe, L.weierstrassP_neg]

theorem weierstrass_meromorphicity : weierstrass_pole_condition_1 := by
  intro hderiv log_height_add_le_of_finrank_le L z w hz hw hzw
  obtain ⟨hP, hP'⟩ := hderiv L z hz
  have hsum : HasDerivAt (fun u ↦ L.weierstrassP (u + w)) (L.derivWeierstrassP (z + w)) z :=
    (hderiv L (z + w) (add_not_mem_lattice_of_p_ne hzw)).1.comp_add_const z w
  have h_le_7000 := (hP'.sub_const (L.derivWeierstrassP w)).div (hP.sub_const (L.weierstrassP w))
    (sub_ne_zero.2 hzw)
  have hrhs := (((h_le_7000.pow 2).div_const 4).sub hP).sub_const (L.weierstrassP w)
  have heq : (fun u ↦ weierstrass_pair_value_1 L u w ^ 2 / 4 - L.weierstrassP u - L.weierstrassP w) =ᶠ[𝓝 z]
      fun u ↦ L.weierstrassP (u + w) := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz,
      hP.continuousAt.eventually_ne hzw] with u hu eva_108
    exact (log_height_add_le_of_finrank_le L u w hu hw eva_108).symm
  rw [hsum.unique (hrhs.congr_of_eventuallyEq heq.symm), log_height_add_le_of_finrank_le L z w hz hw hzw]
  have h₁ := L.derivWeierstrassP_sq z hz
  have h₂ := L.derivWeierstrassP_sq w hw
  have hd := sub_ne_zero.2 hzw
  simp only [weierstrass_pair_value_1, Pi.div_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  generalize L.weierstrassP z = x₁, L.weierstrassP w = x₂, L.derivWeierstrassP z = y₁,
    L.derivWeierstrassP w = y₂ at *
  field_simp
  linear_combination (y₁ - y₂) * (h₂ - h₁)

end Corollaries_1
