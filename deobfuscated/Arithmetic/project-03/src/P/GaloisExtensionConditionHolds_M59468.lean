module
public import P.GaloisExtensionCondition_M27534

public section

namespace w_arith.AbelianHeights_1

open NumberField

private lemma exists_ideal_factor_of_exact_order {A : Type*} [CommRing A] [IsDedekindDomain A]
    {w : Ideal A} {j : ℕ} {a : A} (ha : a ∈ w ^ j) (ha' : a ∉ w ^ (j + 1)) :
    ∃ J : Ideal A, ¬ J ≤ w ∧ Ideal.span {a} = w ^ j * J := by
  have hdvd : w ^ j ∣ Ideal.span {a} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr ha)
  obtain ⟨J, blo_104⟩ := hdvd
  refine ⟨J, fun h_lt_806 => ha' ?_, blo_104⟩
  have hle : Ideal.span {a} ≤ w ^ (j + 1) := by
    rw [blo_104, pow_succ]
    exact Ideal.mul_mono_right h_lt_806
  exact (Ideal.span_singleton_le_iff_mem _).mp hle

theorem galois_extension_condition_holds : galois_extension_condition_2 := by
  intro F L _ _ _ _ _ P _ hP j m hm hm'
  set w := P.under (𝓞 F)
  have hw0 : w ≠ ⊥ := Ideal.under_ne_bot (𝓞 F) hP
  have hw1 : w ≠ ⊤ := Ideal.IsPrime.ne_top inferInstance
  obtain ⟨a, ha, ha'⟩ :=
    SetLike.exists_of_lt (Ideal.pow_right_strictAnti w hw0 hw1 (Nat.lt_succ_self j))
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ha' (Ideal.zero_mem _)
  obtain ⟨J, h_lt_806, blo_104⟩ := exists_ideal_factor_of_exact_order ha ha'
  obtain ⟨I₀, hI₀⟩ := hm
  have h_le_8157 : ¬ I₀ ≤ P := by
    intro h
    apply hm'
    rw [hI₀, pow_succ]
    exact mul_dvd_mul_left _ (Ideal.dvd_iff_le.mpr h)
  have hJP : ¬ J.map (algebraMap (𝓞 F) (𝓞 L)) ≤ P := by
    intro h
    exact h_lt_806 (Ideal.map_le_iff_le_comap.mp h)
  refine ⟨a, ha0, ha, I₀ * J.map (algebraMap (𝓞 F) (𝓞 L)), ?_, ?_⟩
  · intro h
    rcases (Ideal.IsPrime.mul_le inferInstance).mp h with h | h
    · exact h_le_8157 h
    · exact hJP h
  · have := congrArg (Ideal.map (algebraMap (𝓞 F) (𝓞 L))) blo_104
    rw [Ideal.map_span, Set.image_singleton, Ideal.map_mul, hI₀, mul_assoc] at this
    exact this

end w_arith.AbelianHeights_1
