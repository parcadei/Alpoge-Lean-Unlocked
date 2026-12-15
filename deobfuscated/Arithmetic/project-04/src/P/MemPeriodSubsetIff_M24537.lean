module
public import P.PeriodWeierstrassCoordinateLaws_M47180
public import P.FinitePlaceValuationNatCastLeOne_M00510

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

private theorem mem_period_subset_iff {M : PeriodPair} {m : ℕ} {a : scaled_period_lattice M m} :
    a ∈ period_torsion_subgroup M m ↔ (a : ℂ) ∈ M.lattice :=
  Iff.rfl

private theorem period_multiple_mem_subgroup (M : PeriodPair) (m : ℕ) (a : scaled_period_lattice M m) :
    m • a ∈ period_torsion_subgroup M m := by
  rw [mem_period_subset_iff]
  have h := a.2
  simp only [scaled_period_lattice, AddSubgroup.mem_comap, AddMonoidHom.coe_mulLeft] at h
  simpa [nsmul_eq_mul] using h

private theorem period_discriminant_is_unit (M : PeriodPair) (K : Subfield ℂ) (v : Valuation K ℝ≥0)
    (hg₂ : M.g₂ ∈ K) (hg₃ : M.g₃ ∈ K) (hΔ : period_invariant M = 1) :
    v ((⟨M.g₂, hg₂⟩ : K) ^ 3 - 27 * ⟨M.g₃, hg₃⟩ ^ 2) = 1 := by
  have : ((⟨M.g₂, hg₂⟩ : K) ^ 3 - 27 * ⟨M.g₃, hg₃⟩ ^ 2) = 1 := by
    apply Subtype.ext
    have h_loc_8971 : ((27 : K) : ℂ) = 27 := by norm_cast
    simpa [period_invariant, h_loc_8971] using hΔ
  rw [this, map_one]

theorem torsion_integrality_of_integral_invariants (M : PeriodPair) (K : Subfield ℂ) (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : M.g₂ ∈ K) (hg₃ : M.g₃ ∈ K) (hv₂ : v ⟨M.g₂, hg₂⟩ ≤ 1) (valuation_third_le_one : v ⟨M.g₃, hg₃⟩ ≤ 1)
    {m : ℕ} (hm : v (m : K) = 1)
    (hK : ∀ z, (m : ℂ) * z ∈ M.lattice → z ∉ M.lattice →
      M.weierstrassP z ∈ K ∧ M.derivWeierstrassP z ∈ K) {a : scaled_period_lattice M m} (ha : (a : ℂ) ∉ M.lattice) :
    v (torsion_field_value M K m a) ≤ 1 := by
  exact (period_weierstrass_coordinate_laws M K hK hg₂ hg₃).valuation_monic_root_le_one v h2 hv₂ valuation_third_le_one hm
    (mem_period_subset_iff.not.2 ha) (period_multiple_mem_subgroup M m a)

theorem torsion_valuation_of_unit_discriminant (M : PeriodPair) (K : Subfield ℂ) (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : M.g₂ ∈ K) (hg₃ : M.g₃ ∈ K) (hv₂ : v ⟨M.g₂, hg₂⟩ ≤ 1) (valuation_third_le_one : v ⟨M.g₃, hg₃⟩ ≤ 1)
    (hΔ : period_invariant M = 1) {m : ℕ} (hm : v (m : K) = 1)
    (hK : ∀ z, (m : ℂ) * z ∈ M.lattice → z ∉ M.lattice →
      M.weierstrassP z ∈ K ∧ M.derivWeierstrassP z ∈ K) {a b : scaled_period_lattice M m}
    (ha : (a : ℂ) ∉ M.lattice) (hb : (b : ℂ) ∉ M.lattice) (hab : (a : ℂ) - b ∉ M.lattice)
    (hab' : (a : ℂ) + b ∉ M.lattice) : v (torsion_field_value M K m a - torsion_field_value M K m b) = 1 := by
  refine (period_weierstrass_coordinate_laws M K hK hg₂ hg₃).multiple_mem_subgroup v h2 hv₂ valuation_third_le_one
    (period_discriminant_is_unit M K v hg₂ hg₃ hΔ) hm (mem_period_subset_iff.not.2 ha)
    (mem_period_subset_iff.not.2 hb) (period_multiple_mem_subgroup M m a) (period_multiple_mem_subgroup M m b) ?_ ?_
  · rw [mem_period_subset_iff]; simpa using hab
  · rw [mem_period_subset_iff]; simpa using hab'

theorem torsion_reduction_of_unit_discriminant (M : PeriodPair) (K : Subfield ℂ) (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : M.g₂ ∈ K) (hg₃ : M.g₃ ∈ K) (hv₂ : v ⟨M.g₂, hg₂⟩ ≤ 1) (valuation_third_le_one : v ⟨M.g₃, hg₃⟩ ≤ 1)
    (hΔ : period_invariant M = 1) {m : ℕ} (hm : v (m : K) = 1)
    (hK : ∀ z, (m : ℂ) * z ∈ M.lattice → z ∉ M.lattice →
      M.weierstrassP z ∈ K ∧ M.derivWeierstrassP z ∈ K) {a : scaled_period_lattice M m} (ha : (a : ℂ) ∉ M.lattice)
    (h_loc_13632 : 2 * (a : ℂ) ∉ M.lattice) : v (period_index_field_element M K m a) = 1 := by
  refine (period_weierstrass_coordinate_laws M K hK hg₂ hg₃).weierstrass_torsion_valuation_bound v h2 hv₂ valuation_third_le_one
    (period_discriminant_is_unit M K v hg₂ hg₃ hΔ) hm (mem_period_subset_iff.not.2 ha)
    (period_multiple_mem_subgroup M m a) ?_
  rw [mem_period_subset_iff]; simpa [two_mul] using h_loc_13632

theorem torsion_estimate_of_unit_discriminant (M : PeriodPair) (K : Subfield ℂ) (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : M.g₂ ∈ K) (hg₃ : M.g₃ ∈ K) (hv₂ : v ⟨M.g₂, hg₂⟩ ≤ 1) (valuation_third_le_one : v ⟨M.g₃, hg₃⟩ ≤ 1)
    (hΔ : period_invariant M = 1) {m : ℕ}
    (hK : ∀ z, (m : ℂ) * z ∈ M.lattice → z ∉ M.lattice →
      M.weierstrassP z ∈ K ∧ M.derivWeierstrassP z ∈ K) {a : scaled_period_lattice M m}
    (ha : (a : ℂ) ∉ M.lattice) (h_loc_13632 : 2 * (a : ℂ) ∈ M.lattice) :
    v (12 * torsion_field_value M K m a ^ 2 - ⟨M.g₂, hg₂⟩) = 1 := by
  refine (period_weierstrass_coordinate_laws M K hK hg₂ hg₃).valuation_cubic_derivative_eq_one_of_torsion v h2 hv₂ valuation_third_le_one
    (period_discriminant_is_unit M K v hg₂ hg₃ hΔ) (mem_period_subset_iff.not.2 ha) ?_
  rw [mem_period_subset_iff]; simpa [two_mul] using h_loc_13632

end Corollaries_1.SubspaceDegree
