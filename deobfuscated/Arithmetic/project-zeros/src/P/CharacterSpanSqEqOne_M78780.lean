import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871

namespace Deduction_1.IdealSeries

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private theorem ideal_character_pow (c : IdealCharacterData K) (J : Ideal (𝓞 K)) (k : ℕ) :
    c.toFun (J ^ k) = c.toFun J ^ k := by
  induction k with
  | zero => simp [Ideal.one_eq_top, c.map_top]
  | succ k ih => rw [pow_succ, c.map_mul, ih, pow_succ]

private theorem character_span_sq_eq_one (c : IdealCharacterData K) (γ : 𝓞 K) (h_ne_zero_669 : γ ≠ 0)
    (hγ : γ - 1 ∈ c.modulus) : c.toFun (Ideal.span {γ ^ 2}) = 1 := by
  have hβ : γ ^ 2 - 1 ∈ c.modulus := by
    have e : γ ^ 2 - 1 = (γ - 1) * (γ + 1) := by ring
    rw [e]
    exact Ideal.mul_mem_right _ _ hγ
  rw [c.map_span _ (pow_ne_zero _ h_ne_zero_669) hβ]
  apply Finset.prod_eq_one
  intro v _
  unfold complex_phase_2
  have hK : (γ : K) ≠ 0 := by exact_mod_cast h_ne_zero_669
  have eva_108 : embedding_of_isReal v.2 (γ : K) ≠ 0 := (map_ne_zero _).mpr hK
  have hpos : 0 < embedding_of_isReal v.2 (γ : K) ^ 2 :=
    lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 eva_108))
  push_cast
  rw [map_pow]
  simp [hpos]

theorem ideal_character_finite_order (c : IdealCharacterData K) :
    ∃ n : ℕ, 0 < n ∧ ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I c.modulus → c.toFun I ^ n = 1 := by
  classical
  have : Finite (𝓞 K ⧸ c.modulus) :=
    Ideal.finiteQuotientOfFreeOfNeBot c.modulus c.modulus_ne_bot
  have hh : 0 < Nat.card (ClassGroup (𝓞 K)) := Nat.card_pos
  have hφ : 0 < Nat.card (𝓞 K ⧸ c.modulus)ˣ := Nat.card_pos
  refine ⟨Nat.card (ClassGroup (𝓞 K)) * (2 * Nat.card (𝓞 K ⧸ c.modulus)ˣ), by positivity, ?_⟩
  intro I hI hcop
  have hI0 : I ∈ nonZeroDivisors (Ideal (𝓞 K)) := mem_nonZeroDivisors_of_ne_zero hI
  have h_loc_1519 : I ^ Nat.card (ClassGroup (𝓞 K)) ∈ nonZeroDivisors (Ideal (𝓞 K)) := pow_mem hI0 _
  have h_loc_7585 : Submodule.IsPrincipal (I ^ Nat.card (ClassGroup (𝓞 K))) := by
    rw [← ClassGroup.mk0_eq_one_iff h_loc_1519]
    have e : ClassGroup.mk0 ⟨I ^ Nat.card (ClassGroup (𝓞 K)), h_loc_1519⟩ =
        ClassGroup.mk0 ⟨I, hI0⟩ ^ Nat.card (ClassGroup (𝓞 K)) := by
      rw [← map_pow]
      rfl
    rw [e, pow_card_eq_one']
  obtain ⟨α, hα⟩ : ∃ α : 𝓞 K, I ^ Nat.card (ClassGroup (𝓞 K)) = Ideal.span {α} :=
    ⟨Submodule.IsPrincipal.generator _,
      (Submodule.IsPrincipal.span_singleton_generator (I ^ Nat.card (ClassGroup (𝓞 K)))).symm⟩
  have h_le_4952 : I ^ Nat.card (ClassGroup (𝓞 K)) ≠ ⊥ := pow_ne_zero _ hI
  have hα0 : α ≠ 0 := by
    rintro rfl
    apply h_le_4952
    rw [hα]
    simp
  have h_loc_15885 : IsCoprime (Ideal.span {α}) c.modulus := hα ▸ hcop.pow_left
  have h1 : (1 : 𝓞 K) ∈ Ideal.span {α} ⊔ c.modulus := by
    rw [Ideal.isCoprime_iff_sup_eq.mp h_loc_15885]
    exact Submodule.mem_top
  obtain ⟨a, b, hb, hab⟩ := Ideal.mem_span_singleton_sup.mp h1
  have hu : IsUnit (Ideal.Quotient.mk c.modulus α) := by
    refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk c.modulus a) ?_
    rw [← map_mul, mul_comm, ← map_one (Ideal.Quotient.mk c.modulus), Ideal.Quotient.eq]
    have e : a * α - 1 = -b := by rw [← hab]; ring
    rw [e]
    exact neg_mem hb
  have ten_101 : α ^ Nat.card (𝓞 K ⧸ c.modulus)ˣ - 1 ∈ c.modulus := by
    rw [← Ideal.Quotient.eq, map_pow, map_one]
    have e := congrArg Units.val (pow_card_eq_one' (x := hu.unit))
    rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_one] at e
    exact e
  rw [← ideal_character_pow, pow_mul, hα, Ideal.span_singleton_pow, pow_mul']
  exact character_span_sq_eq_one c _ (pow_ne_zero _ hα0) ten_101

end

end Deduction_1.IdealSeries
