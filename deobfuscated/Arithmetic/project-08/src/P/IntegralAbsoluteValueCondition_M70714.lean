module
public import P.ModularFormOfCuspExpansions_M09017

@[expose] public section

namespace Corollaries_1

private lemma integral_of_prime_subring (p : ℕ) [Fact p.Prime] (b : prime_complex_subring p) :
    IsIntegral ℤ (b : ℂ) := by
  have hζ : IsIntegral ℤ (ZMod.stdAddChar (1 : ZMod p) : ℂ) := by
    refine IsIntegral.of_pow (Fact.out : p.Prime).pos ?_
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
    exact isIntegral_one
  have hle : prime_complex_subring p ≤ (integralClosure ℤ ℂ).toSubring :=
    Subring.closure_le.mpr (Set.singleton_subset_iff.mpr hζ)
  exact hle b.2

private lemma exists_prime_ideal_of_bounded_absolute_value (p : ℕ) [Fact p.Prime] (L : Subfield ℂ)
    (v : AbsoluteValue L ℝ) (wed_100 : IsNonarchimedean v) (hL : ∀ b : prime_complex_subring p, (b : ℂ) ∈ L)
    (hint : ∀ b : L, IsIntegral ℤ (b : ℂ) → v b ≤ 1) :
    ∃ I : Ideal (prime_complex_subring p), I.IsPrime ∧ ∀ b, b ∈ I ↔ v ⟨b, hL b⟩ < 1 := by
  let ι : prime_complex_subring p →+* L := (prime_complex_subring p).subtype.codRestrict L hL
  have hι : ∀ b, ι b = ⟨b, hL b⟩ := fun _ => rfl
  have hle : ∀ b, v (ι b) ≤ 1 := fun b => hint _ (integral_of_prime_subring p b)
  let I : Ideal (prime_complex_subring p) :=
    { carrier := {b | v (ι b) < 1}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢
        exact lt_of_le_of_lt (wed_100 _ _) (max_lt ha hb)
      zero_mem' := by simp
      smul_mem' := fun c b hb => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at hb ⊢
        calc v (ι c) * v (ι b) ≤ 1 * v (ι b) :=
              mul_le_mul_of_nonneg_right (hle c) (v.nonneg _)
          _ < 1 := by rwa [one_mul] }
  have hmem : ∀ b, b ∈ I ↔ v (ι b) < 1 := fun _ => Iff.rfl
  refine ⟨I, ⟨fun htop => ?_, fun {a b} hab => ?_⟩, fun b => hmem b⟩
  · have h1 : (1 : prime_complex_subring p) ∈ I := htop ▸ Submodule.mem_top
    rw [hmem, map_one, map_one] at h1
    exact lt_irrefl _ h1
  · rw [hmem, map_mul, map_mul] at hab
    rw [hmem, hmem]
    by_contra h
    rw [not_or, not_lt, not_lt] at h
    exact absurd hab (not_lt.mpr (one_le_mul_of_one_le_of_one_le h.1 h.2))

theorem integral_absolute_value_condition_2 : number_field_ramification_condition_1 := by
  intro p _ L v wed_100 hL hint
  obtain ⟨I, hI, hmem⟩ := exists_prime_ideal_of_bounded_absolute_value p L v wed_100 hL hint
  refine ⟨FractionRing (prime_complex_subring p ⧸ I), inferInstance,
    (algebraMap (prime_complex_subring p ⧸ I) (FractionRing (prime_complex_subring p ⧸ I))).comp
      (Ideal.Quotient.mk I), fun b c hbc => ?_⟩
  have hc : c = ⟨b, hL b⟩ := Subtype.ext hbc.symm
  rw [RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _),
    Ideal.Quotient.eq_zero_iff_mem, hmem, hc]

end Corollaries_1
