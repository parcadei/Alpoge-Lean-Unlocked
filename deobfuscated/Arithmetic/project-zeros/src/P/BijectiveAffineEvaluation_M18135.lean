module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Real.Basic

@[expose] public section

namespace ExtendedRiemannHypothesis_1.siegel_family_valued_extension_condition

open Finset

section Affine

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def field_pair_transform (x y : F) (norm_bound_operator_action : F × F) : F × F := (norm_bound_operator_action.1 * x + norm_bound_operator_action.2, norm_bound_operator_action.1 * y + norm_bound_operator_action.2)

theorem bijective_affine_evaluation {x y : F} (h : x ≠ y) : Function.Bijective (field_pair_transform x y) := by
  apply Finite.injective_iff_bijective.mp
  rintro ⟨a, b⟩ ⟨a', b'⟩ hab
  simp only [field_pair_transform, Prod.mk.injEq] at hab
  obtain ⟨h1, h2⟩ := hab
  have hxy : x - y ≠ 0 := sub_ne_zero.mpr h
  have hm : (a - a') * (x - y) = 0 := by linear_combination h1 - h2
  have ha : a = a' := by
    rcases mul_eq_zero.mp hm with h' | h'
    · exact sub_eq_zero.mp h'
    · exact absurd h' hxy
  subst ha
  have hb : b = b' := by linear_combination h1
  rw [hb]

theorem sum_affine_pair {x y : F} (h : x ≠ y) (g : F → F → ℝ) :
    ∑ norm_bound_operator_action : F × F, g (norm_bound_operator_action.1 * x + norm_bound_operator_action.2) (norm_bound_operator_action.1 * y + norm_bound_operator_action.2) = ∑ u : F, ∑ v : F, g u v := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_bijective (field_pair_transform x y) (bijective_affine_evaluation h) _ _ (fun _ => rfl)

theorem sum_affine_single (x : F) (g : F → ℝ) :
    ∑ norm_bound_operator_action : F × F, g (norm_bound_operator_action.1 * x + norm_bound_operator_action.2) = (Fintype.card F : ℝ) * ∑ u : F, g u := by
  rw [Fintype.sum_prod_type]
  have key : ∀ a : F, ∑ b : F, g (a * x + b) = ∑ u : F, g u := fun a =>
    Fintype.sum_equiv (Equiv.addLeft (a * x)) _ _ (fun _ => rfl)
  simp only [key, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem affine_double_sum_eq_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → F)
    (he : Function.Injective e) (B : ι → ι → F → F → ℝ) :
    ∑ norm_bound_operator_action : F × F, ∑ i, ∑ j, B i j (norm_bound_operator_action.1 * e i + norm_bound_operator_action.2) (norm_bound_operator_action.1 * e j + norm_bound_operator_action.2) =
      ∑ i, ∑ j, (if i = j then (Fintype.card F : ℝ) * ∑ u, B i i u u
        else ∑ u, ∑ v, B i j u v) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hij
  · subst hij
    exact sum_affine_single (e i) (fun u => B i i u u)
  · exact sum_affine_pair (he.ne hij) (B i j)

end Affine

theorem exists_dyadic_cover (n : ℕ) : ∃ m : ℕ, m ≠ 0 ∧ n ≤ 2 ^ m ∧ 2 ^ m ≤ 2 * n + 2 := by
  refine ⟨Nat.log 2 n + 1, Nat.succ_ne_zero _, (Nat.lt_pow_succ_log_self (by norm_num) n).le, ?_⟩
  rw [pow_succ]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have := Nat.pow_log_le_self 2 hn.ne'
    omega

theorem nonempty_embedding_galois_field (ι : Type*) [Fintype ι] {m : ℕ} (hm : m ≠ 0)
    (h : Fintype.card ι ≤ 2 ^ m) : Nonempty (ι ↪ GaloisField 2 m) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Fintype (GaloisField 2 m) := Fintype.ofFinite _
  apply Function.Embedding.nonempty_of_card_le
  rw [← Nat.card_eq_fintype_card (α := GaloisField 2 m), GaloisField.card 2 m hm]
  exact h

end ExtendedRiemannHypothesis_1.siegel_family_valued_extension_condition
