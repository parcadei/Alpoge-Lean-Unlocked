module
public import P.EqZeroIffMemLattice_M64649

@[expose] public section

namespace Corollaries_1

open WeierstrassCurve WeierstrassCurve.Affine

private theorem uniformization_eq_of_period (hF : sharp_szpiro_conjecture_3) {W : WeierstrassCurve ℂ}
    {L : PeriodPair} (hL : is_period_pair W L) {z w : ℂ} (h : z - w ∈ L.lattice) :
    weierstrass_uniformization_point W L z = weierstrass_uniformization_point W L w := by
  have hzw := weierstrass_map_add hF hL w (z - w)
  rwa [show w + (z - w) = z by ring, (eq_zero_iff_mem_lattice hF hL _).2 h, add_zero] at hzw

theorem finite_torsion_of_period_pair (hF : sharp_szpiro_conjecture_3) {W : WeierstrassCurve ℂ} {L : PeriodPair}
    (hL : is_period_pair W L) {n : ℕ} (hn : 0 < n) :
    {P : W.toAffine.Point | n • P = 0}.Finite := by
  refine (Set.finite_range fun norm_bound_operator_action : Fin n × Fin n =>
    weierstrass_uniformization_point W L (((norm_bound_operator_action.1 : ℕ) : ℂ) * L.ω₁ / n + ((norm_bound_operator_action.2 : ℕ) : ℂ) * L.ω₂ / n)).subset ?_
  intro P hP
  obtain ⟨z, rfl⟩ := uniformization_surjective hF hL P
  have hnz : (n : ℂ) * z ∈ L.lattice := by
    rw [← eq_zero_iff_mem_lattice hF hL, ← nsmul_eq_mul]
    have is_unit_of_matrix_base_change := map_nsmul (uniformization_hom hF hL) n z
    exact is_unit_of_matrix_base_change.trans hP
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp hnz
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have twice_const_le : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have ha0 := Int.emod_nonneg a hn'
  have analytic_polynomial_condition_of_special_linear := Int.emod_nonneg b hn'
  have harnack_imaginary_part := Int.emod_lt_of_pos a (by exact_mod_cast hn : (0 : ℤ) < n)
  have hb1 := Int.emod_lt_of_pos b (by exact_mod_cast hn : (0 : ℤ) < n)
  refine ⟨(⟨(a % n).toNat, by omega⟩, ⟨(b % n).toNat, by omega⟩), ?_⟩
  apply uniformization_eq_of_period hF hL
  rw [PeriodPair.mem_lattice]
  refine ⟨-(a / n), -(b / n), ?_⟩
  have ha : (a : ℂ) = n * ((a / n : ℤ) : ℂ) + ((a % n : ℤ) : ℂ) := by
    have h := congrArg (Int.cast (R := ℂ)) (Int.emod_add_mul_ediv a n)
    push_cast at h
    linear_combination -h
  have hb : (b : ℂ) = n * ((b / n : ℤ) : ℂ) + ((b % n : ℤ) : ℂ) := by
    have h := congrArg (Int.cast (R := ℂ)) (Int.emod_add_mul_ediv b n)
    push_cast at h
    linear_combination -h
  have hca : (((a % n).toNat : ℕ) : ℂ) = ((a % n : ℤ) : ℂ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg ha0]
  have hcb : (((b % n).toNat : ℕ) : ℂ) = ((b % n : ℤ) : ℂ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg analytic_polynomial_condition_of_special_linear]
  simp only [hca, hcb]
  push_cast
  rw [ha, hb] at hab
  field_simp
  linear_combination -hab

end Corollaries_1
