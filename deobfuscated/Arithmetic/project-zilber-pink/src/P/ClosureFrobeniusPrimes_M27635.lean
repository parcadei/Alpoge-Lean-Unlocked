import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.FrobeniusRootOfUnity_M68724
import P.InertiaEqBot_M46765
import P.IdealConditionOne_M88849

namespace Deduction_1

namespace two_operator_vanishing_principle

open NumberField NumberField.InfinitePlace

noncomputable section

theorem closure_frobenius_primes (h₁ : galois_measure_principle) {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (hc : IsCyclic Gal(L/K)) (m : Ideal (𝓞 K))
    (hm : m ≠ ⊥) :
    Subgroup.closure {g : Gal(L/K) | ∃ p : Ideal (𝓞 K), p.IsMaximal ∧ ¬ ideal_galois_condition K L p ∧
      IsCoprime p m ∧ frobenius_scaling_of_pow_mem_subring K L p = g} = ⊤ := by
  classical
  have hab : ∀ a b : Gal(L/K), a * b = b * a := by
    let _ := IsCyclic.commGroup (α := Gal(L/K))
    exact fun a b => mul_comm a b
  set G' := Subgroup.closure {g : Gal(L/K) | ∃ p : Ideal (𝓞 K), p.IsMaximal ∧ ¬ ideal_galois_condition K L p ∧
      IsCoprime p m ∧ frobenius_scaling_of_pow_mem_subring K L p = g} with hG'
  by_contra eva_108
  have hnorm : G'.Normal := ⟨fun n hn g => by rw [hab g n, mul_inv_cancel_right]; exact hn⟩
  set F := IntermediateField.fixedField G' with hF
  have hcF : IsCyclic Gal(F/K) :=
    isCyclic_of_surjective (AlgEquiv.restrictNormalHom F)
      (AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := F) L)
  have h_mem_385 : 1 < Module.finrank K F := by
    have hpos : 0 < Module.finrank K F := Module.finrank_pos
    have hne1 : Module.finrank K F ≠ 1 := by
      intro h1
      rw [IntermediateField.finrank_eq_one_iff] at h1
      apply eva_108
      rw [← IntermediateField.fixingSubgroup_fixedField G', ← hF, h1,
        IntermediateField.fixingSubgroup_bot]
    omega
  obtain ⟨h_arg_4392, h_arg_13396, h_arg_9946, -⟩ := h₁ K L hc
  obtain ⟨h_arg_2027, h_loc_24032, h_arg_12810, h_arg_7729⟩ := h₁ K F hcF
  set m' := h_arg_2027 * h_arg_4392 * m with hm'
  have h_ne_zero_258 : m' ≠ ⊥ := by
    simp only [hm', ne_eq, Ideal.mul_eq_bot, not_or]
    exact ⟨⟨h_loc_24032, h_arg_13396⟩, hm⟩
  have h_le_5279 : m' ≤ h_arg_2027 := le_trans Ideal.mul_le_left Ideal.mul_le_left
  have hfin := h_arg_7729 m' h_ne_zero_258 h_le_5279
  have h_loc_2473 : ∀ a b : Gal(F/K), a * b = b * a := by
    let _ := IsCyclic.commGroup (α := Gal(F/K))
    exact fun a b => mul_comm a b
  have h_le_3549 : ideal_index_2 K F m' ≤ 1 := by
    apply exists_coprime_ideal_above
    intro p hp projection_intertwines_matrix
    have h_loc_5547 := projection_intertwines_matrix
    rw [hm', IsCoprime.mul_right_iff, IsCoprime.mul_right_iff] at h_loc_5547
    obtain ⟨⟨h_loc_17082, hpL⟩, h_le_1190⟩ := h_loc_5547
    have key : ∀ I : Ideal (𝓞 K), IsCoprime p I → ¬ I ≤ p := by
      intro I h hI
      rw [Ideal.isCoprime_iff_sup_eq, sup_eq_left.mpr hI] at h
      exact hp.ne_top h
    have h_loc_3114 : ¬ ideal_galois_condition K L p := fun h => key _ hpL ((h_arg_9946 p hp).mpr h)
    have h_loc_13685 : ¬ ideal_galois_condition K F p := fun h => key _ h_loc_17082 ((h_arg_12810 p hp).mpr h)
    have hmem : frobenius_scaling_of_pow_mem_subring K L p ∈ G' := Subgroup.subset_closure ⟨p, hp, h_loc_3114, h_le_1190, rfl⟩
    obtain ⟨Q, h_loc_17785, h_arg_8⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) p
    have hQp : Q.under (𝓞 K) = p := h_arg_8.over.symm
    have hσ := exists_prime_above hab hp h_loc_3114 Q hQp
    have hres := galois_tower_prime_comparison (F := F) Q _ hσ
    have h1 : (frobenius_scaling_of_pow_mem_subring K L p).restrictNormal F = 1 := by
      ext x
      rw [AlgEquiv.one_apply]
      have hc1 := AlgEquiv.restrictNormal_commutes (frobenius_scaling_of_pow_mem_subring K L p) F x
      change (((frobenius_scaling_of_pow_mem_subring K L p).restrictNormal F x : F) : L) = (x : L)
      change algebraMap F L ((frobenius_scaling_of_pow_mem_subring K L p).restrictNormal F x) = _
      rw [hc1]
      exact (IntermediateField.mem_fixedField_iff G' _).mp x.2 _ hmem
    rw [h1] at hres
    have : (Q.under (𝓞 F)).IsMaximal := by infer_instance
    have hQF : (Q.under (𝓞 F)).under (𝓞 K) = p := by rw [Ideal.under_under, hQp]
    have h_inj_66 : frobenius_scaling_of_pow_mem_subring K F p = 1 := by
      have h2 := galois_eq_of_trivial_inertia h_loc_2473 (Q.under (𝓞 F))
        (inertia_eq_bot_1 h_loc_13685 _ hQF) 1 hres
      rwa [hQF] at h2
    obtain ⟨P, h_loc_1119, hPp, h_mem_1963⟩ := frobenius_scaling_unique h_loc_2473 hp h_loc_13685 h_inj_66
    refine ⟨P, Ring.ne_bot_of_isMaximal_of_not_isField h_loc_1119 (RingOfIntegers.not_isField F), ?_, h_mem_1963⟩
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hc'
    have hle : m'.map (algebraMap (𝓞 K) (𝓞 F)) ≤ P :=
      calc m'.map (algebraMap (𝓞 K) (𝓞 F)) ≤ P ⊔ m'.map (algebraMap (𝓞 K) (𝓞 F)) := le_sup_right
        _ = P := (h_loc_1119.eq_of_le hc' le_sup_left).symm
    rw [Ideal.map_le_iff_le_comap] at hle
    apply key m' projection_intertwines_matrix
    rw [← hPp]
    exact hle
  omega

end

end two_operator_vanishing_principle

end Deduction_1
