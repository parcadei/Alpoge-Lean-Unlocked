import Mathlib

namespace Deduction_1.graded_family_bound_2.reindexed_weighted_element

open Complex MeasureTheory

private lemma sub_quotient_out_mem {G : Type*} [AddCommGroup G] (Λ M : AddSubgroup G) (a : Λ) :
    ((a - Quotient.out (QuotientAddGroup.mk a : Λ ⧸ M.addSubgroupOf Λ) : Λ) : G) ∈ M := by
  have h1 : (QuotientAddGroup.mk (Quotient.out (QuotientAddGroup.mk a : Λ ⧸ M.addSubgroupOf Λ)) :
      Λ ⧸ M.addSubgroupOf Λ) = QuotientAddGroup.mk a := Quotient.out_eq _
  rw [QuotientAddGroup.eq] at h1
  rw [← AddSubgroup.mem_addSubgroupOf]
  convert h1 using 1
  abel

private lemma quotient_out_add_subgroup {G : Type*} [AddCommGroup G] (Λ M : AddSubgroup G) (h_le_1348 : M ≤ Λ)
    (r : Λ ⧸ M.addSubgroupOf Λ) (m : M) :
    (QuotientAddGroup.mk (Quotient.out r + ⟨(m : G), h_le_1348 m.2⟩) : Λ ⧸ M.addSubgroupOf Λ) = r := by
  rw [QuotientAddGroup.mk_add]
  have h0 : (QuotientAddGroup.mk (⟨(m : G), h_le_1348 m.2⟩ : Λ) : Λ ⧸ M.addSubgroupOf Λ) = 0 := by
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    exact m.2
  rw [h0, add_zero]
  exact Quotient.out_eq r

private noncomputable def quotient_remainder_pair {G : Type*} [AddCommGroup G] (Λ M : AddSubgroup G) (a : Λ) :
    (Λ ⧸ M.addSubgroupOf Λ) × M :=
  (QuotientAddGroup.mk a, ⟨_, sub_quotient_out_mem Λ M a⟩)

private noncomputable def quotient_prod_subgroup_equiv {G : Type*} [AddCommGroup G] (Λ M : AddSubgroup G) (h_le_1348 : M ≤ Λ) :
    (Λ ⧸ M.addSubgroupOf Λ) × M ≃ Λ where
  toFun p := Quotient.out p.1 + ⟨(p.2 : G), h_le_1348 p.2.2⟩
  invFun := quotient_remainder_pair Λ M
  left_inv := by
    rintro ⟨r, m⟩
    refine Prod.ext (quotient_out_add_subgroup Λ M h_le_1348 r m) ?_
    apply Subtype.ext
    show ((Quotient.out r + ⟨(m : G), h_le_1348 m.2⟩ - Quotient.out (QuotientAddGroup.mk
      (Quotient.out r + ⟨(m : G), h_le_1348 m.2⟩) : Λ ⧸ M.addSubgroupOf Λ) : Λ) : G) = (m : G)
    rw [quotient_out_add_subgroup Λ M h_le_1348 r m, add_sub_cancel_left]
  right_inv a := add_sub_cancel _ _

theorem tsum_eq_finsum_cosets {G : Type*} [AddCommGroup G] (Λ M : AddSubgroup G) (h_le_1348 : M ≤ Λ)
    (hfin : (M.addSubgroupOf Λ).FiniteIndex) (h : G → ℂ) (hs : Summable fun a : Λ ↦ h a) :
    ∑' a : Λ, h a = ∑ᶠ r : Λ ⧸ M.addSubgroupOf Λ, ∑' m : M, h ((Quotient.out r : Λ) + m) := by
  have : Finite (Λ ⧸ M.addSubgroupOf Λ) := AddSubgroup.finite_quotient_of_finiteIndex
  let : Fintype (Λ ⧸ M.addSubgroupOf Λ) := Fintype.ofFinite _
  have hs' : Summable ((fun a : Λ ↦ h a) ∘ quotient_prod_subgroup_equiv Λ M h_le_1348) :=
    (Equiv.summable_iff (quotient_prod_subgroup_equiv Λ M h_le_1348) (f := fun a : Λ ↦ h a)).mpr hs
  rw [← (quotient_prod_subgroup_equiv Λ M h_le_1348).tsum_eq (fun a : Λ ↦ h a)]
  rw [Summable.tsum_prod (f := fun c ↦ h ((quotient_prod_subgroup_equiv Λ M h_le_1348 c : Λ) : G)) hs', tsum_fintype,
    finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun r _ ↦ tsum_congr fun m ↦ rfl

end Deduction_1.graded_family_bound_2.reindexed_weighted_element
