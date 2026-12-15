import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.EncardGeOfShortVector_M51919
import P.UnitSubgroup_M63431

namespace Deduction_1.IdealSeries.differential_continuity_condition_2

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
private lemma ideal_span_relation_comparison (q : Ideal (𝓞 K)) (hq : q.IsPrime) (I J J' : Ideal (𝓞 K))
    (a b a' b' : 𝓞 K) (u u' : Kˣ) (hI : I ≠ ⊥) (ha : a ≠ 0) (ha' : a' ≠ 0) (h_le_8361 : ¬ J ≤ q)
    (h_arg_6947 : ¬ J' ≤ q) (h1 : Ideal.span {a} * I = Ideal.span {b} * J)
    (h2 : Ideal.span {a'} * I = Ideal.span {b'} * J') (hu : (u : K) * (a : K) = (b : K))
    (hu' : (u' : K) * (a' : K) = (b' : K)) :
    u⁻¹ * u' ∈ two_operator_vanishing_principle.submodule_group_condition_8.prime_congruence_subgroup K q 0 := by
  obtain ⟨j, h_mem_362, h_mem_1544⟩ := SetLike.not_le_iff_exists.mp h_le_8361
  obtain ⟨j', h_arg_271, h_arg_2991⟩ := SetLike.not_le_iff_exists.mp h_arg_6947
  have hb : b ≠ 0 := by
    rintro rfl
    have : Ideal.span {a} * I = ⊥ := by rw [h1, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.bot_mul]
    rcases Ideal.mul_eq_bot.mp this with h | h
    · exact ha (Ideal.span_singleton_eq_bot.mp h)
    · exact hI h
  have hb' : b' ≠ 0 := by
    rintro rfl
    have : Ideal.span {a'} * I = ⊥ := by rw [h2, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.bot_mul]
    rcases Ideal.mul_eq_bot.mp this with h | h
    · exact ha' (Ideal.span_singleton_eq_bot.mp h)
    · exact hI h
  have m1 : b * j ∈ Ideal.span {a} * I := by
    rw [h1]; exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self b) h_mem_362
  obtain ⟨i, h_loc_22587, hi⟩ := Ideal.mem_span_singleton_mul.mp m1
  have dot_product_singleton_words : a' * i ∈ Ideal.span {b'} * J' := by
    rw [← h2]; exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self a') h_loc_22587
  obtain ⟨c, -, hc⟩ := Ideal.mem_span_singleton_mul.mp dot_product_singleton_words
  have ad_cube_apply_eq_ad_apply : b' * j' ∈ Ideal.span {a'} * I := by
    rw [h2]; exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self b') h_arg_271
  obtain ⟨i', h_loc_25074, hi'⟩ := Ideal.mem_span_singleton_mul.mp ad_cube_apply_eq_ad_apply
  have number_field_polynomial_data_2 : a * i' ∈ Ideal.span {b} * J := by
    rw [← h1]; exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self a) h_loc_25074
  obtain ⟨d, -, hd⟩ := Ideal.mem_span_singleton_mul.mp number_field_polynomial_data_2
  have e1 : b * a' * j = a * b' * c := by
    calc b * a' * j = a' * (b * j) := by ring
      _ = a' * (a * i) := by rw [hi]
      _ = a * (a' * i) := by ring
      _ = a * b' * c := by rw [← hc]; ring
  have e2 : a * b' * j' = b * a' * d := by
    calc a * b' * j' = a * (b' * j') := by ring
      _ = a * (a' * i') := by rw [hi']
      _ = a' * (a * i') := by ring
      _ = b * a' * d := by rw [← hd]; ring
  have eva_108 : a * b * a' * b' ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) ha') hb'
  have spe_100 : j * j' = c * d := by
    apply mul_left_cancel₀ eva_108
    calc a * b * a' * b' * (j * j') = (b * a' * j) * (a * b' * j') := by ring
      _ = (a * b' * c) * (b * a' * d) := by rw [e1, e2]
      _ = a * b * a' * b' * (c * d) := by ring
  have hdi_100 : d ∉ q := by
    intro hdi_100
    have : j * j' ∈ q := by rw [spe_100]; exact Ideal.mul_mem_left q c hdi_100
    rcases hq.mem_or_mem this with h | h
    · exact h_mem_1544 h
    · exact h_arg_2991 h
  have hK : ((a : K) * b' * j') = (b : K) * a' * d := by
    have := congrArg (algebraMap (𝓞 K) K) e2
    simpa only [map_mul] using this
  have ha0 : (a : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr ha
  have h_loc_12293 : (a' : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr ha'
  have key : (u' : K) * j' = (u : K) * d := by
    apply mul_left_cancel₀ (mul_ne_zero ha0 h_loc_12293)
    calc (a : K) * a' * ((u' : K) * j') = a * ((u' : K) * a') * j' := by ring
      _ = a * b' * j' := by rw [hu']
      _ = b * a' * d := hK
      _ = a * a' * ((u : K) * d) := by rw [← hu]; ring
  apply Subgroup.subset_closure
  refine ⟨d, j', hdi_100, h_arg_2991, ?_, by simp⟩
  rw [Units.val_mul, Units.val_inv_eq_inv_val, mul_assoc, key, ← mul_assoc,
    inv_mul_cancel₀ u.ne_zero, one_mul]

theorem exists_ideal_character_1 (n : ℕ) (S : Finset (Ideal (𝓞 K))) (k : ℕ) (hS : ∀ p ∈ S, p.IsMaximal)
    (nonvanishing_on_closed_ball_of_frequently : two_operator_vanishing_principle.submodule_group_condition_8.ideal_family_condition K (· ∈ S)) :
    ∃ ρ : Ideal (𝓞 K) → Kˣ ⧸ local_unit_subgroup K n S k, ideal_unit_class_condition K n S k ρ ∧
      ∀ I J : Ideal (𝓞 K), I ≠ ⊥ → J ≠ ⊥ → ρ (I * J) = ρ I * ρ J := by
  classical
  have residue_matrix_condition_holds_2 : ∀ (a b : 𝓞 K), a ≠ 0 → b ≠ 0 → ∃ u : Kˣ, (u : K) * (a : K) = (b : K) := by
    intro a b ha hb
    refine ⟨Units.mk0 ((b : K) / a) (div_ne_zero (RingOfIntegers.coe_ne_zero_iff.mpr hb)
      (RingOfIntegers.coe_ne_zero_iff.mpr ha)), ?_⟩
    rw [Units.val_mk0, div_mul_cancel₀ _ (RingOfIntegers.coe_ne_zero_iff.mpr ha)]
  have rep : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → ∃ (J : Ideal (𝓞 K)) (a b : 𝓞 K) (u : Kˣ), J ≠ ⊥ ∧
      a ≠ 0 ∧ ideal_support_condition_3 K S J ∧ Ideal.span {a} * I = Ideal.span {b} * J ∧
      (u : K) * (a : K) = (b : K) := by
    intro I hI
    obtain ⟨J, a, b, ha, hb, blo_104, hlo_136, hsupp⟩ := nonvanishing_on_closed_ball_of_frequently I hI
    obtain ⟨u, hu⟩ := residue_matrix_condition_holds_2 a b ha hb
    exact ⟨J, a, b, u, blo_104, ha, hsupp, hlo_136, hu⟩
  let ρ : Ideal (𝓞 K) → Kˣ ⧸ local_unit_subgroup K n S k := fun I =>
    if h : I ≠ ⊥ then QuotientGroup.mk (s := local_unit_subgroup K n S k) (Classical.choose
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (rep I h))))) else 1
  have hlo_150 : ideal_unit_class_condition K n S k ρ := by
    intro I J a b u hI blo_104 ha hsupp hlo_136 hu
    simp only [ρ, ne_eq, hI, not_false_eq_true, dite_true]
    obtain ⟨-, ha₀, h_arg_12286, h_loc_16935, h_mem_1062⟩ := Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (rep I hI))))
    rw [QuotientGroup.eq]
    apply le_sup_right (a := unit_subgroup K n ⊔ ideal_unit_subgroup K S k)
    rw [two_operator_vanishing_principle.submodule_group_condition_8.s_unit_subgroup, Subgroup.mem_iInf]
    intro q
    rw [Subgroup.mem_iInf]
    rintro ⟨h_loc_19374, h_mem_1460⟩
    exact ideal_span_relation_comparison q h_loc_19374.isPrime I _ J _ _ a b _ u hI ha₀ ha
      (fun h => h_mem_1460 (h_arg_12286 q h_loc_19374 h)) (fun h => h_mem_1460 (hsupp q h_loc_19374 h)) h_loc_16935 hlo_136 h_mem_1062 hu
  refine ⟨ρ, hlo_150, ?_⟩
  intro I J hI blo_104
  obtain ⟨J₁, a, b, u, hJ₁, ha, hs₁, h_arg_9211, hu⟩ := rep I hI
  obtain ⟨J₂, a', b', u', h_le_2898, ha', hs₂, h_loc_6091, hu'⟩ := rep J blo_104
  have hIJ : I * J ≠ ⊥ := by
    intro h
    rcases Ideal.mul_eq_bot.mp h with h | h
    · exact hI h
    · exact blo_104 h
  have h_le_2654 : J₁ * J₂ ≠ ⊥ := by
    intro h
    rcases Ideal.mul_eq_bot.mp h with h | h
    · exact hJ₁ h
    · exact h_le_2898 h
  have hsupp : ideal_support_condition_3 K S (J₁ * J₂) := by
    intro Q hQ hle
    rcases hQ.isPrime.mul_le.mp hle with h | h
    · exact hs₁ Q hQ h
    · exact hs₂ Q hQ h
  have hlo_136 : Ideal.span {a * a'} * (I * J) = Ideal.span {b * b'} * (J₁ * J₂) := by
    rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton]
    calc Ideal.span {a} * Ideal.span {a'} * (I * J)
        = (Ideal.span {a} * I) * (Ideal.span {a'} * J) := by ring
      _ = (Ideal.span {b} * J₁) * (Ideal.span {b'} * J₂) := by rw [h_arg_9211, h_loc_6091]
      _ = Ideal.span {b} * Ideal.span {b'} * (J₁ * J₂) := by ring
  have h_ne_zero_489 : ((u * u' : Kˣ) : K) * ((a * a' : 𝓞 K) : K) = ((b * b' : 𝓞 K) : K) := by
    calc ((u * u' : Kˣ) : K) * ((a * a' : 𝓞 K) : K) = ((u : K) * a) * ((u' : K) * a') := by
          push_cast; ring
      _ = ((b * b' : 𝓞 K) : K) := by rw [hu, hu']; push_cast; ring
  rw [hlo_150 (I * J) (J₁ * J₂) (a * a') (b * b') (u * u') hIJ h_le_2654 (mul_ne_zero ha ha') hsupp hlo_136
    h_ne_zero_489, hlo_150 I J₁ a b u hI hJ₁ ha hs₁ h_arg_9211 hu, hlo_150 J J₂ a' b' u' blo_104 h_le_2898 ha' hs₂ h_loc_6091 hu',
    QuotientGroup.mk_mul]

end

end Deduction_1.IdealSeries.differential_continuity_condition_2
