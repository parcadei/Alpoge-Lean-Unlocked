import P.ModelLiftingPrinciples_M65371

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace valuation_ideal_property_1

open IsLocalRing

variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

abbrev prime_power_residue_family_condition : Type := AdicCompletion (maximalIdeal O) O

lemma maximal_ideal_map_eq : maximalIdeal (prime_power_residue_family_condition O) = (maximalIdeal O).map (algebraMap O (prime_power_residue_family_condition O)) :=
  AdicCompletion.maximalIdeal_eq_map

lemma inj : Function.Injective (algebraMap O (prime_power_residue_family_condition O)) := by
  intro a b h
  rw [AdicCompletion.algebraMap_apply, AdicCompletion.algebraMap_apply] at h
  simpa using AdicCompletion.of_injective (maximalIdeal O) O h

lemma irreducible_map_pow_ne_zero {ϖ : O} (hϖ : Irreducible ϖ) (k : ℕ) : algebraMap O (prime_power_residue_family_condition O) ϖ ^ k ≠ 0 := by
  rw [← map_pow, ← map_zero (algebraMap O (prime_power_residue_family_condition O))]
  exact (inj O).ne (pow_ne_zero _ hϖ.ne_zero)

lemma maximal_ideal_eq_span_uniformizer {ϖ : O} (hϖ : Irreducible ϖ) :
    maximalIdeal (prime_power_residue_family_condition O) = Ideal.span {algebraMap O (prime_power_residue_family_condition O) ϖ} := by
  have e : (Ideal.span {ϖ}).map (algebraMap O (prime_power_residue_family_condition O)) =
      Ideal.span {algebraMap O (prime_power_residue_family_condition O) ϖ} := by
    rw [Ideal.map_span, Set.image_singleton]
  rw [← e, ← hϖ.maximalIdeal_eq, maximal_ideal_map_eq]

lemma exists_s_integer_to_valuation_subring {ϖ : O} (hϖ : Irreducible ϖ) (x : prime_power_residue_family_condition O) (hx : x ≠ 0) :
    ∃ (k : ℕ) (u : prime_power_residue_family_condition O), IsUnit u ∧ x = u * algebraMap O (prime_power_residue_family_condition O) ϖ ^ k := by
  have ten_101 : ∀ k, maximalIdeal (prime_power_residue_family_condition O) ^ k = Ideal.span {algebraMap O (prime_power_residue_family_condition O) ϖ ^ k} := by
    intro k; rw [maximal_ideal_eq_span_uniformizer O hϖ, Ideal.span_singleton_pow]
  have hex : ∃ n, x ∉ maximalIdeal (prime_power_residue_family_condition O) ^ n := by
    by_contra h
    simp only [not_exists, not_not] at h
    apply hx
    apply IsHausdorff.haus (I := maximalIdeal (prime_power_residue_family_condition O)) inferInstance x
    intro n
    rw [SModEq.zero, Ideal.smul_eq_mul, Ideal.mul_top]
    exact h n
  classical
  obtain ⟨n, hn, stable_subspace_of_commuting_span⟩ : ∃ n, x ∉ maximalIdeal (prime_power_residue_family_condition O) ^ n ∧
      ∀ m < n, x ∈ maximalIdeal (prime_power_residue_family_condition O) ^ m :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => not_not.mp (Nat.find_min hex hm)⟩
  have form_nonneg_of_mem : n ≠ 0 := by
    rintro rfl; apply hn; rw [pow_zero, Ideal.one_eq_top]; trivial
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero form_nonneg_of_mem
  have hxk := stable_subspace_of_commuting_span k (Nat.lt_succ_self k)
  rw [ten_101, Ideal.mem_span_singleton'] at hxk
  obtain ⟨u, rfl⟩ := hxk
  refine ⟨k, u, ?_, rfl⟩
  rw [← IsLocalRing.notMem_maximalIdeal]
  intro hu
  apply hn
  rw [ten_101, pow_succ, Ideal.mem_span_singleton]
  rw [maximal_ideal_eq_span_uniformizer O hϖ, Ideal.mem_span_singleton] at hu
  obtain ⟨c, rfl⟩ := hu
  exact ⟨c, by ring⟩

lemma holomorphic_subalgebra_is_domain : IsDomain (prime_power_residue_family_condition O) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have : NoZeroDivisors (prime_power_residue_family_condition O) := ⟨fun {a b} hab => by
    by_contra h
    obtain ⟨ha, hb⟩ := not_or.mp h
    obtain ⟨i, u, hu, rfl⟩ := exists_s_integer_to_valuation_subring O hϖ a ha
    obtain ⟨j, w, hw, rfl⟩ := exists_s_integer_to_valuation_subring O hϖ b hb
    have : (u * w) * (algebraMap O (prime_power_residue_family_condition O) ϖ ^ (i + j)) = 0 := by rw [← hab]; ring
    exact irreducible_map_pow_ne_zero O hϖ (i + j) ((hu.mul hw).mul_right_eq_zero.mp this)⟩
  exact NoZeroDivisors.to_isDomain _

lemma residue_ring_is_dvr [IsDomain (prime_power_residue_family_condition O)] : IsDiscreteValuationRing (prime_power_residue_family_condition O) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  apply IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
  refine ⟨algebraMap O (prime_power_residue_family_condition O) ϖ, ?_, fun {x} hx => ?_⟩
  · have h0 : algebraMap O (prime_power_residue_family_condition O) ϖ ≠ 0 := by simpa using irreducible_map_pow_ne_zero O hϖ 1
    have hp : Prime (algebraMap O (prime_power_residue_family_condition O) ϖ) := by
      rw [← Ideal.span_singleton_prime h0, ← maximal_ideal_eq_span_uniformizer O hϖ]
      exact (maximalIdeal.isMaximal _).isPrime
    exact hp.irreducible
  · obtain ⟨k, u, hu, rfl⟩ := exists_s_integer_to_valuation_subring O hϖ x hx
    exact ⟨k, hu.unit, by rw [IsUnit.unit_spec, mul_comm]⟩

lemma approx (n : ℕ) (y : prime_power_residue_family_condition O) :
    ∃ x, y - algebraMap O (prime_power_residue_family_condition O) x ∈ maximalIdeal (prime_power_residue_family_condition O) ^ n := by
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval (maximalIdeal O) O n y)
  refine ⟨x, ?_⟩
  have hfg : (maximalIdeal O).FG := IsNoetherian.noetherian _
  have h : y - algebraMap O (prime_power_residue_family_condition O) x ∈ (maximalIdeal O ^ n • ⊤ : Submodule O (prime_power_residue_family_condition O)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval hfg, LinearMap.mem_ker, map_sub, ← hx,
      AdicCompletion.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      AdicCompletion.eval_of, Submodule.mkQ_apply, sub_self]
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.map_pow, ← maximal_ideal_map_eq] at h
  exact h

end valuation_ideal_property_1

theorem valuation_ideal_property_1 : faithfully_flat_complete_dvr_extension := by
  intro O _ _ _
  have := valuation_ideal_property_1.holomorphic_subalgebra_is_domain O
  have := AdicCompletion.flat_of_isNoetherian (IsLocalRing.maximalIdeal O)
  refine ⟨valuation_ideal_property_1.prime_power_residue_family_condition O, inferInstance, inferInstance, valuation_ideal_property_1.residue_ring_is_dvr O,
    inferInstance, inferInstance, (valuation_ideal_property_1.maximal_ideal_map_eq O).symm,
    Module.FaithfullyFlat.of_flat_of_isLocalHom, valuation_ideal_property_1.approx O⟩

end w_arith.SmoothCurve_1
