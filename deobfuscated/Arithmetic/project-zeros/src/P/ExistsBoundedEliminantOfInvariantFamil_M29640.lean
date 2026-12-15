import Mathlib
import P.CubicSplittingHeightData_M33870

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace valuation_matches_extension

open NumberField NumberField.InfinitePlace Filter Topology

private def parity_signs (ι : Type*) (v : ι → ZMod 2) : ι → ℤˣ := fun i => if v i = 0 then 1 else -1

private def exists_bounded_eliminant_of_invariant_family (a : ZMod 2) : ℂ := if a = 0 then 1 else -1

private noncomputable def com_102 (z : ℂ) : ZMod 2 := if z = 1 then 0 else 1

private theorem zmod_two_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  revert c
  decide

private theorem bounded_eliminant_add (a b : ZMod 2) : exists_bounded_eliminant_of_invariant_family (a + b) = exists_bounded_eliminant_of_invariant_family a * exists_bounded_eliminant_of_invariant_family b := by
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl <;>
    simp [exists_bounded_eliminant_of_invariant_family]
  all_goals decide

private theorem eliminant_sum (ι : Type*) (s : Finset ι) (t : ι → ZMod 2) :
    exists_bounded_eliminant_of_invariant_family (∑ i ∈ s, t i) = ∏ i ∈ s, exists_bounded_eliminant_of_invariant_family (t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [exists_bounded_eliminant_of_invariant_family]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, bounded_eliminant_add, ih]

private theorem binary_character_add (ι : Type*) (v w : ι → ZMod 2) :
    parity_signs ι (v + w) = parity_signs ι v * parity_signs ι w := by
  funext i
  simp only [parity_signs, Pi.add_apply, Pi.mul_apply]
  have key : ∀ a b : ZMod 2, (if a + b = 0 then (1 : ℤˣ) else -1) =
      (if a = 0 then 1 else -1) * (if b = 0 then 1 else -1) := by decide
  exact key _ _

private theorem residue_factor_zero (ι : Type*) : parity_signs ι 0 = 1 := by
  funext i
  simp [parity_signs]

private theorem eliminant_complex_parity (z : ℂ) (hz : z = 1 ∨ z = -1) : exists_bounded_eliminant_of_invariant_family (com_102 z) = z := by
  rcases hz with rfl | rfl
  · simp [exists_bounded_eliminant_of_invariant_family, com_102]
  · have : (-1 : ℂ) ≠ 1 := by norm_num
    simp [exists_bounded_eliminant_of_invariant_family, com_102, this]

private theorem complex_parity_mul (a b : ℂ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    com_102 (a * b) = com_102 a + com_102 b := by
  have h1 : (-1 : ℂ) ≠ 1 := by norm_num
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [com_102, h1]
  all_goals decide

private theorem sign_character_eq_one_or_neg_one (ι : Type*) (S : Subgroup (ι → ℤˣ)) (f : S →* ℂˣ) (x : S) :
    (f x : ℂ) = 1 ∨ (f x : ℂ) = -1 := by
  have hx : x * x = 1 := Subtype.ext (funext fun i => Int.units_mul_self _)
  have h2 : (f x : ℂ) * (f x : ℂ) = 1 := by
    rw [← Units.val_mul, ← map_mul, hx, map_one, Units.val_one]
  exact mul_self_eq_one_iff.mp h2

private def W (ι : Type*) (S : Subgroup (ι → ℤˣ)) : Submodule (ZMod 2) (ι → ZMod 2) where
  carrier := {v | parity_signs ι v ∈ S}
  add_mem' := by
    intro v w wed_100 hw
    simp only [Set.mem_ofPred_eq] at *
    rw [binary_character_add]
    exact S.mul_mem wed_100 hw
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, residue_factor_zero]
    exact S.one_mem
  smul_mem' := by
    intro c v wed_100
    rcases zmod_two_cases c with rfl | rfl
    · simp only [zero_smul, Set.mem_ofPred_eq, residue_factor_zero]
      exact S.one_mem
    · simpa using wed_100

private noncomputable def projective_residue_value (ι : Type*) (S : Subgroup (ι → ℤˣ)) (f : S →* ℂˣ) (x : S) : ZMod 2 :=
  com_102 (f x : ℂ)

private theorem projective_residue_value_mul (ι : Type*) (S : Subgroup (ι → ℤˣ)) (f : S →* ℂˣ) (x y : S) :
    projective_residue_value ι S f (x * y) = projective_residue_value ι S f x + projective_residue_value ι S f y := by
  simp only [projective_residue_value, map_mul, Units.val_mul]
  exact complex_parity_mul _ _ (sign_character_eq_one_or_neg_one ι S f x) (sign_character_eq_one_or_neg_one ι S f y)

private theorem projective_residue_one (ι : Type*) (S : Subgroup (ι → ℤˣ)) (f : S →* ℂˣ) :
    projective_residue_value ι S f 1 = 0 := by
  simp [projective_residue_value, com_102]

private noncomputable def L (ι : Type*) (S : Subgroup (ι → ℤˣ)) (f : S →* ℂˣ) : W ι S →ₗ[ZMod 2] ZMod 2 where
  toFun w := projective_residue_value ι S f ⟨parity_signs ι w, w.2⟩
  map_add' v w := by
    have e : (⟨parity_signs ι ((v + w : W ι S) : ι → ZMod 2), (v + w).2⟩ : S) =
        ⟨parity_signs ι v, v.2⟩ * ⟨parity_signs ι w, w.2⟩ := Subtype.ext (by
          simp only [Submodule.coe_add, binary_character_add, Subgroup.coe_mul])
    rw [e, projective_residue_value_mul]
  map_smul' c w := by
    rcases zmod_two_cases c with rfl | rfl
    · have e : (⟨parity_signs ι (((0 : ZMod 2) • w : W ι S) : ι → ZMod 2), ((0 : ZMod 2) • w).2⟩ : S)
          = 1 := Subtype.ext (by simp [residue_factor_zero])
      rw [e, projective_residue_one, RingHom.id_apply, zero_smul]
    · simp only [one_smul, RingHom.id_apply]

theorem exists_coordinate_product_character {ι : Type*} [Fintype ι] (S : Subgroup (ι → ℤˣ)) (f : S →* ℂˣ) :
    ∃ A : Finset ι, ∀ x : S, (f x : ℂ) = ∏ i ∈ A, ((((x : ι → ℤˣ) i : ℤˣ) : ℤ) : ℂ) := by
  classical
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (L ι S f)
  refine ⟨Finset.univ.filter (fun i => g (fun j => if i = j then 1 else 0) = 1), ?_⟩
  intro x
  set v : ι → ZMod 2 := fun i => if (x : ι → ℤˣ) i = 1 then 0 else 1 with h_arg_12360
  have wed_100 : parity_signs ι v = (x : ι → ℤˣ) := by
    funext i
    rcases Int.units_eq_one_or ((x : ι → ℤˣ) i) with h | h
    · simp [parity_signs, v, h]
    · simp [parity_signs, v, h]
  have h_mem_1658 : v ∈ W ι S := by
    show parity_signs ι v ∈ S
    rw [wed_100]
    exact x.2
  have h_loc_24338 : (⟨parity_signs ι v, h_mem_1658⟩ : S) = x := Subtype.ext wed_100
  have key : g v = projective_residue_value ι S f x := by
    have h := congrArg (fun F => F ⟨v, h_mem_1658⟩) hg
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h
    rw [h]
    show projective_residue_value ι S f ⟨parity_signs ι v, h_mem_1658⟩ = projective_residue_value ι S f x
    rw [h_loc_24338]
  have h_loc_15538 : ∀ i, exists_bounded_eliminant_of_invariant_family (v i) = ((((x : ι → ℤˣ) i : ℤˣ) : ℤ) : ℂ) := by
    intro i
    rcases Int.units_eq_one_or ((x : ι → ℤˣ) i) with h | h
    · simp [exists_bounded_eliminant_of_invariant_family, v, h]
    · simp [exists_bounded_eliminant_of_invariant_family, v, h]
  calc (f x : ℂ) = exists_bounded_eliminant_of_invariant_family (projective_residue_value ι S f x) := (eliminant_complex_parity _ (sign_character_eq_one_or_neg_one ι S f x)).symm
    _ = exists_bounded_eliminant_of_invariant_family (g v) := by rw [key]
    _ = exists_bounded_eliminant_of_invariant_family (∑ i, v i * g (fun j => if i = j then 1 else 0)) := by
        rw [LinearMap.pi_apply_eq_sum_univ g v]
        simp only [smul_eq_mul]
    _ = ∏ i, exists_bounded_eliminant_of_invariant_family (v i * g (fun j => if i = j then 1 else 0)) := eliminant_sum ι _ _
    _ = ∏ i ∈ Finset.univ.filter (fun i => g (fun j => if i = j then 1 else 0) = 1), exists_bounded_eliminant_of_invariant_family (v i) := by
        rw [Finset.prod_filter]
        refine Finset.prod_congr rfl (fun i _ => ?_)
        rcases zmod_two_cases (g (fun j => if i = j then 1 else 0)) with h | h
        · rw [h]
          simp [exists_bounded_eliminant_of_invariant_family]
        · rw [h]
          simp
    _ = _ := Finset.prod_congr rfl (fun i _ => h_loc_15538 i)

end valuation_matches_extension

end two_operator_vanishing_principle

end Deduction_1
