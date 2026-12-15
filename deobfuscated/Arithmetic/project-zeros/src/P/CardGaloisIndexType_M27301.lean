import Mathlib
import P.CubicSplittingHeightData_M33870
import P.MulNeBotAndCoprime_M51015

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace valuation_matches_extension

open NumberField NumberField.InfinitePlace Filter Topology

variable (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] (m : Ideal (𝓞 K))

def ideal_submonoid : Submonoid (Ideal (𝓞 K)) where
  carrier := {I | I ≠ ⊥ ∧ IsCoprime I m}
  mul_mem' := fun ha hb => mul_ne_bot_and_coprime ha hb
  one_mem' := by
    rw [Ideal.one_eq_top]
    exact top_ne_bot_and_coprime m

def ideal_congruence : Con (ideal_submonoid K m) where
  r I J := ideal_congruent K M m I.1 J.1
  iseqv := ⟨fun I => ideal_congruent_refl I.1, fun h => ideal_congruent_symm h,
    fun h₁ h₂ => ideal_congruent_trans h₁ h₂⟩
  mul' := fun h h' => ideal_congruent_mul h h'

abbrev galois_index_type : Type := (ideal_congruence K M m).Quotient

variable {K M m}

def coprime_ideal_class {I : Ideal (𝓞 K)} (hI : I ≠ ⊥ ∧ IsCoprime I m) : galois_index_type K M m :=
  (ideal_congruence K M m).mk' ⟨I, hI⟩

variable (K M m) in
theorem card_galois_index_type : Nat.card (galois_index_type K M m) = ideal_index_2 K M m := by
  unfold ideal_index_2
  symm
  apply Nat.card_congr
  exact Quot.congr
    { toFun := fun I => ⟨I.1, I.2⟩
      invFun := fun I => ⟨I.1, I.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } (fun _ _ => Iff.rfl)

variable (K M m) in
theorem galois_index_is_cancel_mul : IsCancelMul (galois_index_type K M m) := by
  have hl : ∀ a b c : galois_index_type K M m, a * b = a * c → b = c := by
    intro a b c
    induction a using Con.induction_on with
    | H x =>
    induction b using Con.induction_on with
    | H y =>
    induction c using Con.induction_on with
    | H z =>
    intro h
    rw [← Con.coe_mul, ← Con.coe_mul, Con.eq] at h
    rw [Con.eq]
    have h' : ideal_congruent K M m (y.1 * x.1) (z.1 * x.1) := by
      rw [mul_comm y.1, mul_comm z.1]
      exact h
    exact ideal_congruent_mul_cancel x.2.1 h'
  exact
    { mul_left_cancel := fun a b c h => hl a b c h
      mul_right_cancel := fun a b c h => by
        have h' : a * b = a * c := by
          rw [mul_comm a b, mul_comm a c]
          exact h
        exact hl a b c h' }

theorem coprime_class_mul {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥ ∧ IsCoprime I m) (blo_104 : J ≠ ⊥ ∧ IsCoprime J m) :
    coprime_ideal_class (M := M) hI = coprime_ideal_class blo_104 ↔ ideal_congruent K M m I J := by
  exact (ideal_congruence K M m).eq

theorem coprime_ideal_class_mul {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥ ∧ IsCoprime I m) (blo_104 : J ≠ ⊥ ∧ IsCoprime J m) :
    coprime_ideal_class (M := M) (mul_ne_bot_and_coprime hI blo_104) = coprime_ideal_class hI * coprime_ideal_class blo_104 := by
  unfold coprime_ideal_class
  rw [← map_mul]
  rfl

theorem coprime_ideal_class_of_extension : coprime_ideal_class (M := M) (top_ne_bot_and_coprime m) = 1 := by
  unfold coprime_ideal_class
  rw [← map_one ((ideal_congruence K M m).mk')]
  congr 1
  exact Subtype.ext Ideal.one_eq_top.symm

theorem exists_coprime_ideal_representative_1 (x : galois_index_type K M m) :
    ∃ (I : Ideal (𝓞 K)) (hI : I ≠ ⊥ ∧ IsCoprime I m), coprime_ideal_class hI = x := by
  obtain ⟨y, hy⟩ := Con.mk'_surjective x
  exact ⟨y.1, y.2, hy⟩

end valuation_matches_extension

end two_operator_vanishing_principle

end Deduction_1
