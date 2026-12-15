module
public import P.ValuationExtensionCondition_M88353
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Dual.Lift
open Module Polynomial IntermediateField

namespace valuation_extension_condition_23

variable {E F : Type} [Field E] [Field F] [Algebra E F]

theorem order_and_fixed_field_of_prime_degree {l : ℕ} (σ : F ≃ₐ[E] F) (hl : l.Prime) (hd : finrank E F = l) (hσ : σ ≠ 1) :
    orderOf σ = l ∧ ∀ y : F, σ y = y → y ∈ Set.range (algebraMap E F) := by
  have : FiniteDimensional E F := Module.finite_of_finrank_pos (hd ▸ hl.pos)
  set K := fixedField (Subgroup.zpowers σ) with hK
  have h_loc_8778 : finrank K F = orderOf σ := by
    rw [hK, finrank_fixedField_eq_card, Nat.card_zpowers]
  have h_loc_3154 := Module.finrank_mul_finrank E K F
  rw [h_loc_8778, hd] at h_loc_3154
  have hdvd : orderOf σ ∣ l := ⟨finrank E K, by rw [← h_loc_3154, mul_comm]⟩
  have eva_108 : orderOf σ ≠ 1 := fun h => hσ (orderOf_eq_one_iff.mp h)
  have h_loc_11950 : orderOf σ = l := (hl.eq_one_or_self_of_dvd _ hdvd).resolve_left eva_108
  refine ⟨h_loc_11950, fun y hy => ?_⟩
  have h_loc_3842 : finrank E K = 1 := by
    rw [h_loc_11950] at h_loc_3154
    exact Nat.eq_of_mul_eq_mul_right hl.pos (by rw [one_mul]; exact h_loc_3154)
  have hbot : K = ⊥ := finrank_eq_one_iff.mp h_loc_3842
  have hlo_123 : y ∈ K := by
    rw [hK, mem_fixedField_iff]
    intro τ hτ
    have ten_101 : ∀ n : ℕ, (σ ^ n) y = y := by
      intro n
      induction n with
      | zero => simp
      | succ i ih => rw [pow_succ, AlgEquiv.mul_apply, hy, ih]
    obtain ⟨n, rfl⟩ := mem_powers_iff_mem_zpowers.mpr hτ
    exact ten_101 n
  rw [hbot] at hlo_123
  exact mem_bot.mp hlo_123

end valuation_extension_condition_23

public theorem valuation_extension_5 : valuation_extension_condition_23 := by
  intro E F _ _ _ _ _ _ l σ hl hd hσ
  have : FiniteDimensional E F := Module.finite_of_finrank_pos (hd ▸ hl.pos)
  obtain ⟨h_loc_11950, hfix⟩ := valuation_extension_condition_23.order_and_fixed_field_of_prime_degree σ hl hd hσ
  haveI : NeZero (l : base_field) := ⟨Nat.cast_ne_zero.mpr hl.ne_zero⟩
  obtain ⟨ζ, h_arg_8391⟩ := IsAlgClosed.exists_root (cyclotomic l base_field) (degree_cyclotomic_pos l base_field hl.pos).ne'
  have hζ : IsPrimitiveRoot ζ l := isRoot_cyclotomic_iff.mp h_arg_8391
  have h_loc_14450 : IsPrimitiveRoot (algebraMap base_field E ζ) l := hζ.map_of_injective (algebraMap base_field E).injective
  have scaled_root_bound : IsRoot (minpoly E σ.toLinearMap) (algebraMap base_field E ζ) := by
    rw [minpoly_algEquiv_toLinearMap σ (isOfFinOrder_of_finite σ), h_loc_11950]
    simp [h_loc_14450.pow_eq_one]
  obtain ⟨z, hz⟩ := (Module.End.hasEigenvalue_of_isRoot scaled_root_bound).exists_hasEigenvector
  have h_loc_10208 : σ z = algebraMap base_field F ζ * z := by
    have h := hz.apply_eq_smul
    rw [AlgEquiv.toLinearMap_apply] at h
    rw [h, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
  have h_loc_8439 : z ≠ 0 := hz.2
  have hζ1 : ζ ≠ 1 := hζ.ne_one hl.one_lt
  refine ⟨ζ, z, hζ, h_loc_8439, h_loc_10208, ?_, ?_⟩
  · apply hfix
    rw [map_pow, h_loc_10208, mul_pow, ← map_pow, hζ.pow_eq_one, map_one, one_mul]
  · have h_loc_3154 := Module.finrank_mul_finrank E E⟮z⟯ F
    rw [hd] at h_loc_3154
    rcases hl.eq_one_or_self_of_dvd _ ⟨_, h_loc_3154.symm⟩ with h1 | hl'
    · exfalso
      have h_mem_2075 : z ∈ (⊥ : IntermediateField E F) := finrank_eq_one_iff.mp h1 ▸ mem_adjoin_simple_self E z
      obtain ⟨e, rfl⟩ := mem_bot.mp h_mem_2075
      rw [AlgEquiv.commutes] at h_loc_10208
      have h0 : (algebraMap base_field F ζ - 1) * algebraMap E F e = 0 := by
        rw [sub_mul, ← h_loc_10208, one_mul, sub_self]
      rcases mul_eq_zero.mp h0 with h | h
      · apply hζ1
        rw [sub_eq_zero, ← map_one (algebraMap base_field F)] at h
        exact (algebraMap base_field F).injective h
      · exact h_loc_8439 h
    · rw [hl'] at h_loc_3154
      exact finrank_eq_one_iff_eq_top.mp (Nat.eq_of_mul_eq_mul_left hl.pos (by rw [mul_one]; exact h_loc_3154))

end w_arith.AbelianHeights_1.Dual.Lift
