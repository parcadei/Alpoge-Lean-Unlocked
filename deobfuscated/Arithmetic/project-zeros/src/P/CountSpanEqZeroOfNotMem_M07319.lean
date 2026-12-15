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

variable {K : Type} [Field K] [NumberField K]

private theorem count_span_eq_zero_of_not_mem (z : 𝓞 K) (P : Ideal (𝓞 K)) (hz : z ∉ P) :
    Multiset.count P (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {z})) = 0 := by
  rw [Multiset.count_eq_zero]
  intro h
  apply hz
  have hd := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors h
  rw [Ideal.dvd_iff_le] at hd
  exact hd (Ideal.mem_span_singleton_self z)

private theorem count_eq_zero_of_not_maximal (I P : Ideal (𝓞 K)) (hP : ¬ P.IsMaximal) :
    Multiset.count P (UniqueFactorizationMonoid.normalizedFactors I) = 0 := by
  rw [Multiset.count_eq_zero]
  intro h
  apply hP
  have hpr := UniqueFactorizationMonoid.prime_of_normalized_factor P h
  have eva_108 := UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors h
  exact ((Ideal.prime_iff_isPrime eva_108).mp hpr).isMaximal eva_108

theorem principal_ideal_index_formula (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (V : Kˣ →* Multiplicative (S → ℤ))
    (hV : ∀ (x : 𝓞 K) (u : Kˣ), (u : K) = (x : K) →
      ∀ p : S, Multiplicative.toAdd (V u) p = (two_operator_vanishing_principle.submodule_group_condition_8.encard_ge_of_short_vector K (Ideal.span {x}) p.1 : ℤ))
    (y : Kˣ) (hy : y ∈ two_operator_vanishing_principle.submodule_group_condition_8.s_unit_subgroup K S) (h_loc_11731 : V y = 1) :
    ∃ u : (𝓞 K)ˣ, ((u : 𝓞 K) : K) = (y : K) := by
  classical
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (y : K)
  have hab' : (a : K) / (b : K) = (y : K) := hab
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have h_le_7069 : (b : K) ≠ 0 := by exact_mod_cast analytic_polynomial_condition_of_special_linear
  have haK : (a : K) ≠ 0 := by
    intro h0
    rw [h0, zero_div] at hab'
    exact y.ne_zero hab'.symm
  have ha0 : a ≠ 0 := by
    intro h0
    apply haK
    rw [h0]
    simp
  have h_integrable_69 : Ideal.span {a} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have h_le_1237 : Ideal.span {b} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have h_mem_1005 : y = Units.mk0 (a : K) haK * (Units.mk0 (b : K) h_le_7069)⁻¹ := by
    ext
    simp [← hab', div_eq_mul_inv]
  have h_loc_8856 : V (Units.mk0 (a : K) haK) = V (Units.mk0 (b : K) h_le_7069) := by
    rw [h_mem_1005, map_mul, map_inv, mul_inv_eq_one] at h_loc_11731
    exact h_loc_11731
  have hfac : UniqueFactorizationMonoid.normalizedFactors (Ideal.span {a}) =
      UniqueFactorizationMonoid.normalizedFactors (Ideal.span {b}) := by
    ext P
    by_cases h_loc_542 : P.IsMaximal
    · by_cases h_loc_14536 : P ∈ S
      · have h1 := hV a (Units.mk0 (a : K) haK) rfl ⟨P, h_loc_14536⟩
        have h2 := hV b (Units.mk0 (b : K) h_le_7069) rfl ⟨P, h_loc_14536⟩
        rw [h_loc_8856, h2] at h1
        have h3 : two_operator_vanishing_principle.submodule_group_condition_8.encard_ge_of_short_vector K (Ideal.span {b}) P = two_operator_vanishing_principle.submodule_group_condition_8.encard_ge_of_short_vector K (Ideal.span {a}) P := by
          exact_mod_cast h1
        unfold two_operator_vanishing_principle.submodule_group_condition_8.encard_ge_of_short_vector at h3
        convert h3.symm
      · have : P.IsPrime := h_loc_542.isPrime
        have h_loc_22316 : y ∈ two_operator_vanishing_principle.submodule_group_condition_8.prime_congruence_subgroup K P 0 := by
          simp only [two_operator_vanishing_principle.submodule_group_condition_8.s_unit_subgroup, Subgroup.mem_iInf] at hy
          exact hy P ⟨h_loc_542, h_loc_14536⟩
        obtain ⟨x, z, hx, hz, hyz, -⟩ := (two_operator_vanishing_principle.submodule_group_condition_8.mem_congruence_subgroup_iff P 0 y).mp h_loc_22316
        have hE : a * z = b * x := by
          apply IsFractionRing.injective (𝓞 K) K
          have e1 : algebraMap (𝓞 K) K x = (y : K) * algebraMap (𝓞 K) K z := hyz.symm
          have h_ne_zero_26 : algebraMap (𝓞 K) K b ≠ 0 := h_le_7069
          rw [map_mul, map_mul, e1, ← hab]
          field_simp
        have hI : Ideal.span {a} * Ideal.span {z} = Ideal.span {b} * Ideal.span {x} := by
          rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_mul_span_singleton, hE]
        have h_loc_8439 : z ≠ 0 := fun h => hz (h ▸ P.zero_mem)
        have hx0 : x ≠ 0 := fun h => hx (h ▸ P.zero_mem)
        have h_le_6277 : Ideal.span {z} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
        have h_loc_23475 : Ideal.span {x} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
        have hc := congrArg (fun I => Multiset.count P (UniqueFactorizationMonoid.normalizedFactors I)) hI
        simp only [UniqueFactorizationMonoid.normalizedFactors_mul h_integrable_69 h_le_6277,
          UniqueFactorizationMonoid.normalizedFactors_mul h_le_1237 h_loc_23475, Multiset.count_add,
          count_span_eq_zero_of_not_mem z P hz, count_span_eq_zero_of_not_mem x P hx,
          add_zero] at hc
        exact hc
    · rw [count_eq_zero_of_not_maximal _ P h_loc_542, count_eq_zero_of_not_maximal _ P h_loc_542]
  have h_loc_24711 : Associated (Ideal.span {a}) (Ideal.span {b}) :=
    (UniqueFactorizationMonoid.associated_iff_normalizedFactors_eq_normalizedFactors h_integrable_69 h_le_1237).mpr hfac
  have hlo_136 : Ideal.span {b} = Ideal.span {a} := (associated_iff_eq.mp h_loc_24711).symm
  obtain ⟨w, hw⟩ := Ideal.span_singleton_eq_span_singleton.mp hlo_136
  refine ⟨w, ?_⟩
  rw [← hab', ← hw]
  push_cast
  field_simp

end

end Deduction_1.IdealSeries.differential_continuity_condition_2
