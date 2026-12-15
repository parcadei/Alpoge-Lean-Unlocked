import P.ColumnMinorPolynomial_M86354
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
theorem geometric_sum_mul_eq_sub_pow {R : Type*} [CommRing R] (y t : R) (n : ℕ) :
    y * ∑ i ∈ Finset.range n, t ^ (n - 1 - i) * (-(y - t)) ^ i = t ^ n - (-(y - t)) ^ n := by
  have h := geom_sum₂_mul (-(y - t)) t n
  rw [Finset.sum_congr rfl (fun i _ => mul_comm (t ^ (n - 1 - i)) ((-(y - t)) ^ i))]
  linear_combination (-1 : R) * h

section Witt
variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S]

theorem sub_teichmuller_coeff_zero (y : WittVector p S) :
    (y - WittVector.teichmuller p (y.coeff 0)).coeff 0 = 0 := by
  change WittVector.constantCoeff (y - WittVector.teichmuller p (y.coeff 0)) = 0
  rw [map_sub]
  change y.coeff 0 - (WittVector.teichmuller p (y.coeff 0)).coeff 0 = 0
  rw [WittVector.teichmuller_coeff_zero, sub_self]

theorem witt_neg_coeff_zero {x : WittVector p S} (hx : x.coeff 0 =
    0) : (-x).coeff 0 = 0 := by
  change WittVector.constantCoeff (-x) = 0
  rw [map_neg]
  change -(x.coeff 0) = 0
  rw [hx, neg_zero]

theorem exists_verschiebung_of_coeff_zero {v : WittVector p S} (wed_100 : v.coeff 0 = 0) :
    ∃ w : WittVector p S, v = WittVector.verschiebung w := by
  refine ⟨WittVector.mk p (fun i => v.coeff (i + 1)), ?_⟩
  ext i
  cases i with
  | zero => rw [wed_100, WittVector.verschiebung_coeff_zero]
  | succ i => rw [WittVector.verschiebung_coeff_succ]; rfl

theorem pow_mem_range_iterate_verschiebung [CharP S p] {v : WittVector p S} (wed_100 : v.coeff 0 = 0)
    (k : ℕ) : ∃ z : WittVector p S, v ^ k = WittVector.verschiebung^[k] z := by
  obtain ⟨w, rfl⟩ := exists_verschiebung_of_coeff_zero wed_100
  induction k with
  | zero => exact ⟨1, by simp⟩
  | succ k ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨WittVector.frobenius^[1] z * WittVector.frobenius^[k] w, ?_⟩
    rw [pow_succ, hz, ← WittVector.iterate_verschiebung_mul z w k 1]
    rfl

theorem pow_coeff_eq_zero_of_lt_1 [CharP S p] {v : WittVector p S} (wed_100 : v.coeff 0 = 0)
    {k j : ℕ} (hj : j < k) : (v ^ k).coeff j = 0 := by
  obtain ⟨z, hz⟩ := pow_mem_range_iterate_verschiebung wed_100 k
  rw [hz]
  exact WittVector.iterate_verschiebung_coeff_eq_zero z hj

theorem witt_sub_coeff_of_vanishing (a b : WittVector p S) (n : ℕ) (hb : ∀ i < n, b.coeff i = 0)
    {j : ℕ} (hj : j < n) : (a - b).coeff j = a.coeff j := by
  have hb' : WittVector.truncate n b = 0 := (RingHom.mem_ker).mp ((WittVector.mem_ker_truncate n
      b).mpr hb)
  have h1 : WittVector.truncate n (a - b) = WittVector.truncate n a := by
      rw [map_sub, hb', sub_zero]
  have h2 := congrArg (fun z : TruncatedWittVector p n S => z.coeff ⟨j, hj⟩) h1
  simpa only [WittVector.coeff_truncate] using h2

end Witt

theorem prime_ring_criterion_1 : witt_mul_transform_coeff_eq_teichmuller_pow_coeff := by
  intro p _ S _ _ n y j hj
  have wed_100 : (-(y - WittVector.teichmuller p (y.coeff 0))).coeff 0 = 0 :=
    witt_neg_coeff_zero (sub_teichmuller_coeff_zero y)
  rw [witt_vector_transform, geometric_sum_mul_eq_sub_pow]
  exact witt_sub_coeff_of_vanishing _ _ n (fun i hi => pow_coeff_eq_zero_of_lt_1 wed_100 hi) hj

end ExplicitBounds_1.EffectiveSubspace_1
