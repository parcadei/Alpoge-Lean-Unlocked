module
public import P.PolynomialBoundCondition_M10082

public section

namespace w_arith.AbelianHeights_1.PolynomialAlgebra_1

variable {R K : Type} [CommRing R] [Field K] [Algebra R K]

private theorem exists_power_clearing_denominator {h : R} (hh : algebraMap R K h ≠ 0) {z : K}
    (hz : z ∈ localization_relation_of_weighted_sum_eq_zero K h) : ∃ (n : ℕ) (a : R), z * algebraMap R K h ^ n = algebraMap R K a := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff.mp hx]
    exact ⟨1, 1, by simp [hh]⟩
  | algebraMap r => exact ⟨0, r, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, a, hn⟩ := hx
    obtain ⟨m, b, hm⟩ := hy
    refine ⟨n + m, a * h ^ m + b * h ^ n, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, ← hn, ← hm]
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨n, a, hn⟩ := hx
    obtain ⟨m, b, hm⟩ := hy
    refine ⟨n + m, a * b, ?_⟩
    rw [map_mul, ← hn, ← hm]
    ring

private theorem inv_mem_localization_of_dvd {h h' : R} (hh : algebraMap R K h ≠ 0) (hd : h' ∣ h) :
    (algebraMap R K h')⁻¹ ∈ localization_relation_of_weighted_sum_eq_zero K h := by
  obtain ⟨t, rfl⟩ := hd
  rw [map_mul] at hh
  have ht : algebraMap R K t ≠ 0 := right_ne_zero_of_mul hh
  have key : (algebraMap R K h')⁻¹ = algebraMap R K t * (algebraMap R K (h' * t))⁻¹ := by
    rw [map_mul, mul_inv, mul_left_comm, mul_inv_cancel₀ ht, mul_one]
  rw [key]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ t) (Algebra.subset_adjoin rfl)

theorem field_ring_condition_holds_1 : polynomial_bound_substitution_condition := by
  intro R K _ _ _ hinj h h0
  have hh : algebraMap R K h ≠ 0 := (map_ne_zero_iff _ hinj).mpr h0
  refine ⟨IsLocalization.Away.mk h ?_ ?_ ?_, fun h' hd ↦ Algebra.adjoin_le ?_⟩
  · refine isUnit_iff_exists_inv.mpr ⟨⟨_, Algebra.subset_adjoin rfl⟩, Subtype.ext ?_⟩
    simp [hh]
  · rintro ⟨z, hz⟩
    obtain ⟨n, a, hn⟩ := exists_power_clearing_denominator hh hz
    exact ⟨n, a, Subtype.ext (by simpa using hn)⟩
  · intro a b hab
    exact ⟨0, by simpa using hinj (congrArg Subtype.val hab)⟩
  · simpa using inv_mem_localization_of_dvd hh hd

end w_arith.AbelianHeights_1.PolynomialAlgebra_1
