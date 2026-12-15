module
public import P.GaloisExtensionCondition_M27534

public section

namespace w_arith.AbelianHeights_1

open NumberField

private theorem exists_mem_ideal_sub_one_mem_pow {F L : Type} [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] (P : Ideal (𝓞 L)) [P.IsPrime] (hP : P ≠ ⊥) (m : ℕ)
    (I : Ideal (𝓞 L)) (hIP : ¬ I ≤ P) :
    ∃ s ∈ I, s - 1 ∈ P ^ m ∧ ∀ Q : Ideal (𝓞 L), Q.IsPrime →
      Q.under (𝓞 F) = P.under (𝓞 F) → Q ≠ P → s ∈ Q ^ m := by
  have hw0 : P.under (𝓞 F) ≠ ⊥ := Ideal.under_ne_bot (𝓞 F) hP
  have : (P.under (𝓞 F)).IsMaximal :=
    Ideal.IsPrime.isMaximal (Ideal.IsPrime.under (𝓞 F) P) hw0
  have h_loc_1119 : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hP
  obtain ⟨T, h_loc_11827⟩ : ∃ T : Finset (Ideal (𝓞 L)),
      ∀ Q, Q ∈ T ↔ Q ∈ Ideal.primesOver (P.under (𝓞 F)) (𝓞 L) ∧ Q ≠ P :=
    ⟨(IsDedekindDomain.primesOver_finite (P.under (𝓞 F)) (𝓞 L)).toFinset.erase P,
      fun Q => by rw [Finset.mem_erase, Set.Finite.mem_toFinset, and_comm]⟩
  obtain ⟨K, hK⟩ : ∃ K : Ideal (𝓞 L), K = ∏ Q ∈ T, Q ^ m := ⟨_, rfl⟩
  have hJP : ¬ I * K ≤ P := by
    rw [Ideal.IsPrime.mul_le inferInstance]
    rintro (h | h)
    · exact hIP h
    · rw [hK] at h
      obtain ⟨Q, h_loc_21966, hQP⟩ := (Ideal.IsPrime.prod_le inferInstance).mp h
      obtain ⟨hQ, h_ne_zero_983⟩ := (h_loc_11827 Q).mp h_loc_21966
      have : Q.IsPrime := hQ.1
      have h_ne_zero_368 : Q ≠ ⊥ := by
        rintro rfl
        exact hw0 (hQ.2.over.trans (Ideal.comap_bot_of_injective _
          (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 L))))
      have h_loc_17785 : Q.IsMaximal := Ideal.IsPrime.isMaximal hQ.1 h_ne_zero_368
      exact h_ne_zero_983 (h_loc_17785.eq_of_le h_loc_1119.ne_top (Ideal.IsPrime.le_of_pow_le hQP))
  have hsup : P ^ m ⊔ I * K = ⊤ := by
    have h1 : P ⊔ I * K = ⊤ := by
      by_contra h
      exact hJP (le_sup_right.trans (h_loc_1119.eq_of_le h le_sup_left).symm.le)
    simpa using Ideal.pow_sup_pow_eq_top (m := m) (n := 1) h1
  have h_loc_6630 : (1 : 𝓞 L) ∈ P ^ m ⊔ I * K := hsup ▸ Submodule.mem_top
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp h_loc_6630
  have hzI : z ∈ I := Ideal.mul_le_left (I := I) (J := K) hz
  refine ⟨z, hzI, ?_, ?_⟩
  · have coordinate_height_bound_one : z - 1 = -y := by rw [← hyz]; ring
    rw [coordinate_height_bound_one]
    exact neg_mem hy
  · intro Q hQ h_mem_1677 hQP
    have h_loc_21966 : Q ∈ T := (h_loc_11827 Q).mpr ⟨⟨hQ, ⟨h_mem_1677.symm⟩⟩, hQP⟩
    rw [hK] at hz
    exact Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ h_loc_21966)
      (Ideal.mul_le_right (I := I) (J := ∏ Q ∈ T, Q ^ m) hz)

theorem dedekind_galois_estimate : galois_extension_condition := by
  intro h_arg_1037 h_arg_1422 h_arg_1703 h_arg_84 F L _ _ _ _ _ _ P _ hP j m hn hm hm1 hD
  obtain ⟨a, ha0, haw, I, hIP, hlo_136⟩ := h_arg_84 F L P hP j m hm hm1
  obtain ⟨s, h_mem_2399, hs1, h_le_313⟩ := exists_mem_ideal_sub_one_mem_pow (F := F) P hP m I hIP
  obtain ⟨c, t, hc, ht, htc⟩ := h_arg_1037 F L P m s hs1 h_le_313
  have h_loc_23190 : t - (c : 𝓞 F) ∈ P.under (𝓞 F) ^ j := by
    apply h_arg_1703 F L P hP j m hm hm1
    rw [Ideal.mem_comap, map_sub, map_natCast]
    exact htc
  have h_loc_8932 : (c : 𝓞 F) ∉ P.under (𝓞 F) ^ j := by
    intro h
    obtain ⟨k, hk⟩ := hc
    apply hn
    rw [hk, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ h
  obtain ⟨u, hu⟩ := h_arg_1422 F L (P ^ m) a s ha0 hD (fun x hx => by
    rw [hlo_136, mul_comm s x]
    exact Ideal.mul_mem_mul hx h_mem_2399)
  have hut : a * u = t := RingOfIntegers.ext (hu.trans ht.symm)
  have hlo_166 : t ∈ P.under (𝓞 F) ^ j := hut ▸ Ideal.mul_mem_right _ _ haw
  exact h_loc_8932 (by simpa using sub_mem hlo_166 h_loc_23190)

end w_arith.AbelianHeights_1
