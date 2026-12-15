import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.EncardGeOfShortVector_M51919
import P.UnitSubgroup_M63431
import P.MemCongruenceSubgroupIff_M45720

namespace Deduction_1.IdealSeries.differential_continuity_condition_2

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem prime_congruence_obstruction {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n) [IsGalois K L]
    {G : Set Kˣ} (h : unit_extension_condition K n L G) (p : Ideal (𝓞 K)) (hp : p.IsMaximal)
    (hnp : (n : 𝓞 K) ∉ p) (hG : ∀ u ∈ G, u ∈ two_operator_vanishing_principle.submodule_group_condition_8.prime_congruence_subgroup K p 0) :
    ¬ two_operator_vanishing_principle.ideal_galois_condition K L p := by
  rintro ⟨Q, hQ, hQp, eva_108⟩
  apply eva_108
  rw [Subgroup.eq_bot_iff_forall]
  intro σ hσ
  rw [Ideal.mem_inertia] at hσ
  have hQP : Q.IsPrime := hQ.isPrime
  have hpP : p.IsPrime := hp.isPrime
  apply h.2
  rintro α ⟨u, hu, h_loc_11026⟩
  obtain ⟨x, y, hx, hy, hxy, -⟩ := (two_operator_vanishing_principle.submodule_group_condition_8.mem_congruence_subgroup_iff p 0 u).mp (hG u hu)
  have hxy' : algebraMap (𝓞 K) K x = (u : K) * algebraMap (𝓞 K) K y := hxy.symm
  have hy0 : algebraMap (𝓞 K) K y ≠ 0 := by
    rw [RingOfIntegers.coe_ne_zero_iff]
    rintro rfl
    exact hy p.zero_mem
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h_loc_13390 : (algebraMap K L (algebraMap (𝓞 K) K y) * α) ^ (m + 1) =
      algebraMap K L (algebraMap (𝓞 K) K (y ^ m * x)) := by
    rw [mul_pow, h_loc_11026, ← map_pow (algebraMap K L), ← map_mul (algebraMap K L)]
    congr 1
    rw [map_mul (algebraMap (𝓞 K) K), map_pow (algebraMap (𝓞 K) K), hxy']
    ring
  have hint : IsIntegral ℤ (algebraMap K L (algebraMap (𝓞 K) K y) * α) := by
    apply IsIntegral.of_pow (Nat.succ_pos m)
    rw [h_loc_13390]
    exact (RingOfIntegers.isIntegral_coe (y ^ m * x)).algebraMap
  obtain ⟨β, h_le_8613⟩ : ∃ β : 𝓞 L, algebraMap (𝓞 L) L β = algebraMap K L (algebraMap (𝓞 K) K y) * α :=
    ⟨⟨_, hint⟩, rfl⟩
  have h_le_893 : ∀ z : 𝓞 K, algebraMap (𝓞 L) L (algebraMap (𝓞 K) (𝓞 L) z) =
      algebraMap K L (algebraMap (𝓞 K) K z) := fun z => rfl
  have h_loc_19208 : β ^ (m + 1) = algebraMap (𝓞 K) (𝓞 L) (y ^ m * x) := by
    apply RingOfIntegers.coe_injective
    rw [map_pow, h_le_8613, h_loc_13390, h_le_893]
  have h_loc_8660 : β ∉ Q := by
    intro hb
    have h1 : β ^ (m + 1) ∈ Q := Q.pow_mem_of_mem hb _ (Nat.succ_pos m)
    rw [h_loc_19208] at h1
    have h2 : y ^ m * x ∈ p := by
      rw [← hQp]
      exact Ideal.mem_comap.mpr h1
    rcases hpP.mem_or_mem h2 with h3 | h3
    · exact hy (hpP.mem_of_pow_mem _ h3)
    · exact hx h3
  have hγ : algebraMap (𝓞 L) L (σ • β) = σ (algebraMap (𝓞 L) L β) := rfl
  have h_lt_128 : (σ • β) ^ (m + 1) = β ^ (m + 1) := by
    apply RingOfIntegers.coe_injective
    rw [map_pow, map_pow, hγ, ← map_pow, h_le_8613, h_loc_13390, AlgEquiv.commutes]
  by_contra hne1
  have h_loc_1271 : σ • β ≠ β := by
    intro e
    apply hne1
    have e' := congrArg (algebraMap (𝓞 L) L) e
    rw [hγ, h_le_8613, map_mul, AlgEquiv.commutes] at e'
    exact mul_left_cancel₀ (by simpa using hy0) e'
  have hsum : ∑ i ∈ Finset.range (m + 1), (σ • β) ^ i * β ^ (m + 1 - 1 - i) = 0 := by
    have := geom_sum₂_mul (σ • β) β (m + 1)
    rw [h_lt_128, sub_self] at this
    exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr h_loc_1271)
  have uniform_intermediate_valuation_condition_1 : Ideal.Quotient.mk Q (σ • β) = Ideal.Quotient.mk Q β := Ideal.Quotient.eq.mpr (hσ β)
  have h2 := congrArg (Ideal.Quotient.mk Q) hsum
  simp only [map_sum, map_mul, map_pow, uniform_intermediate_valuation_condition_1, map_zero] at h2
  rw [geom_sum₂_self] at h2
  rcases mul_eq_zero.mp h2 with h3 | h3
  · apply hnp
    rw [← hQp]
    apply Ideal.mem_comap.mpr
    rw [map_natCast]
    rw [← map_natCast (Ideal.Quotient.mk Q)] at h3
    exact Ideal.Quotient.eq_zero_iff_mem.mp h3
  · apply h_loc_8660
    exact Ideal.Quotient.eq_zero_iff_mem.mp (pow_eq_zero_iff'.mp h3).1

end

end Deduction_1.IdealSeries.differential_continuity_condition_2
