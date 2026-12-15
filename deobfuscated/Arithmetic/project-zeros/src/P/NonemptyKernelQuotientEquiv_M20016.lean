import Mathlib
import P.IntegralDifferentialTensorLattice_M98769

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace FiniteGroupCounting_1

variable {A : Type*} [AddCommGroup A]

private theorem nonempty_quotient_equiv_of_surjective {Q : Type*} [AddCommGroup Q] (K R : AddSubgroup A)
    (φ : K →+ Q) (hs : Function.Surjective φ) (hk : ∀ x : K, φ x = 0 ↔ (x : A) ∈ R) :
    Nonempty ((K ⧸ R.addSubgroupOf K) ≃+ Q) := by
  have h : R.addSubgroupOf K = φ.ker := by
    ext x
    rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_ker, hk]
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq h).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hs)⟩

private theorem intertwine_pow {B : Type*} [AddCommGroup B] (σA : AddMonoid.End A)
    (h_loc_21290 : AddMonoid.End B) (e : A →+ B) (he : ∀ a, e (σA a) = h_loc_21290 (e a)) (i : ℕ) (a : A) :
    e ((σA ^ i) a) = (h_loc_21290 ^ i) (e a) := by
  induction i generalizing a with
  | zero => simp only [pow_zero, AddMonoid.End.one_apply]
  | succ i ih =>
    rw [pow_succ, pow_succ]
    change e ((σA ^ i) (σA a)) = (h_loc_21290 ^ i) (h_loc_21290 (e a))
    rw [ih, he]

private theorem endomorphism_sum_apply {C : Type*} [AddCommGroup C] (τ : AddMonoid.End C) (n : ℕ) (c : C) :
    endomorphism_power τ n c = ∑ i ∈ Finset.range n, (τ ^ i) c :=
  AddMonoidHom.finsetSum_apply _ _ _

private theorem map_endomorphism_power {B : Type*} [AddCommGroup B] (σA : AddMonoid.End A)
    (h_loc_21290 : AddMonoid.End B) (e : A →+ B) (he : ∀ a, e (σA a) = h_loc_21290 (e a)) (n : ℕ) (a : A) :
    e (endomorphism_power σA n a) = endomorphism_power h_loc_21290 n (e a) := by
  rw [endomorphism_sum_apply, endomorphism_sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => intertwine_pow σA h_loc_21290 e he i a

private theorem map_one_sub_endomorphism {B : Type*} [AddCommGroup B] (σA : AddMonoid.End A)
    (h_loc_21290 : AddMonoid.End B) (e : A →+ B) (he : ∀ a, e (σA a) = h_loc_21290 (e a)) (a : A) :
    e ((1 - σA) a) = (1 - h_loc_21290) (e a) := by
  change e (a - σA a) = e a - h_loc_21290 (e a)
  rw [map_sub, he]

private theorem nonempty_kernel_quotient_equiv {B : Type*} [AddCommGroup B] (f g : AddMonoid.End A)
    (f' g' : AddMonoid.End B) (e : A ≃+ B) (hf : ∀ a, e (f a) = f' (e a))
    (hg : ∀ a, e (g a) = g' (e a)) :
    Nonempty ((f.ker ⧸ g.range.addSubgroupOf f.ker) ≃+
      (f'.ker ⧸ g'.range.addSubgroupOf f'.ker)) := by
  have hmem : ∀ x : f.ker, e x ∈ f'.ker := fun x => by
    show f' (e x) = 0
    rw [← hf, show f x = 0 from x.2, map_zero]
  let ψ : f.ker →+ f'.ker :=
    AddMonoidHom.codRestrict ((e : A →+ B).comp f.ker.subtype) f'.ker hmem
  refine nonempty_quotient_equiv_of_surjective f.ker g.range ((QuotientAddGroup.mk' _).comp ψ) ?_ ?_
  · intro q
    induction q using QuotientAddGroup.induction_on with
    | H y =>
      have hy : e.symm y ∈ f.ker := by
        show f (e.symm y) = 0
        apply e.injective
        rw [hf, e.apply_symm_apply, map_zero]
        exact y.2
      exact ⟨⟨e.symm y, hy⟩,
        congrArg (QuotientAddGroup.mk' _) (Subtype.ext (e.apply_symm_apply (y : B)))⟩
  · intro x
    change (QuotientAddGroup.mk (ψ x) : f'.ker ⧸ g'.range.addSubgroupOf f'.ker) = 0 ↔ _
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    change (∃ b, g' b = e x) ↔ ∃ a, g a = (x : A)
    constructor
    · rintro ⟨b, hb⟩
      exact ⟨e.symm b, e.injective (by rw [hg, e.apply_symm_apply, hb])⟩
    · rintro ⟨a, ha⟩
      exact ⟨e a, by rw [← hg, ha]⟩

private theorem nonempty_kernel_quotient_prod_equiv {B : Type*} [AddCommGroup B] (f1 g1 : AddMonoid.End A)
    (f2 g2 : AddMonoid.End B) (f g : AddMonoid.End (A × B)) (hf : ∀ x, f x = (f1 x.1, f2 x.2))
    (hg : ∀ x, g x = (g1 x.1, g2 x.2)) :
    Nonempty ((f.ker ⧸ g.range.addSubgroupOf f.ker) ≃+
      (f1.ker ⧸ g1.range.addSubgroupOf f1.ker) × (f2.ker ⧸ g2.range.addSubgroupOf f2.ker)) := by
  have h1 : ∀ x : f.ker, (x : A × B).1 ∈ f1.ker := fun x => by
    show f1 (x : A × B).1 = 0
    exact congrArg Prod.fst ((hf x).symm.trans (show f x = 0 from x.2))
  have h2 : ∀ x : f.ker, (x : A × B).2 ∈ f2.ker := fun x => by
    show f2 (x : A × B).2 = 0
    exact congrArg Prod.snd ((hf x).symm.trans (show f x = 0 from x.2))
  let psi_middle_block : f.ker →+ f1.ker :=
    AddMonoidHom.codRestrict ((AddMonoidHom.fst A B).comp f.ker.subtype) f1.ker h1
  let psi_right_coordinate : f.ker →+ f2.ker :=
    AddMonoidHom.codRestrict ((AddMonoidHom.snd A B).comp f.ker.subtype) f2.ker h2
  refine nonempty_quotient_equiv_of_surjective f.ker g.range
    (((QuotientAddGroup.mk' _).comp psi_middle_block).prod ((QuotientAddGroup.mk' _).comp psi_right_coordinate)) ?_ ?_
  · rintro ⟨bracket_quadratic_form_le, definable_formula_exists_arrays⟩
    induction bracket_quadratic_form_le using QuotientAddGroup.induction_on with
    | H mixed_anticommutator_eq_scaled_delta =>
      induction definable_formula_exists_arrays using QuotientAddGroup.induction_on with
      | H y2 =>
        have hy : ((mixed_anticommutator_eq_scaled_delta : A), (y2 : B)) ∈ f.ker := by
          show f ((mixed_anticommutator_eq_scaled_delta : A), (y2 : B)) = 0
          rw [hf]
          exact Prod.ext (show f1 mixed_anticommutator_eq_scaled_delta = 0 from mixed_anticommutator_eq_scaled_delta.2) (show f2 y2 = 0 from y2.2)
        exact ⟨⟨_, hy⟩, rfl⟩
  · intro x
    change ((QuotientAddGroup.mk (psi_middle_block x) : f1.ker ⧸ g1.range.addSubgroupOf f1.ker),
      (QuotientAddGroup.mk (psi_right_coordinate x) : f2.ker ⧸ g2.range.addSubgroupOf f2.ker)) = 0 ↔ _
    rw [Prod.mk_eq_zero, QuotientAddGroup.eq_zero_iff, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_addSubgroupOf]
    change ((∃ a, g1 a = (x : A × B).1) ∧ ∃ b, g2 b = (x : A × B).2) ↔
      ∃ c, g c = (x : A × B)
    constructor
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      exact ⟨(a, b), by rw [hg]; exact Prod.ext ha hb⟩
    · rintro ⟨⟨a, b⟩, h⟩
      rw [hg] at h
      exact ⟨⟨a, congrArg Prod.fst h⟩, ⟨b, congrArg Prod.snd h⟩⟩

theorem integral_tensor_lattice_product {B : Type*} [AddCommGroup B] (σA : AddMonoid.End A) (h_loc_21290 : AddMonoid.End B)
    (σ : AddMonoid.End (A × B)) (hσ : ∀ x, σ x = (σA x.1, h_loc_21290 x.2)) (n : ℕ) :
    Nonempty (integral_differential_tensor_lattice σ n ≃+ integral_differential_tensor_lattice σA n × integral_differential_tensor_lattice h_loc_21290 n) ∧ Nonempty (iterate_fixed_points σ n ≃+ iterate_fixed_points σA n × iterate_fixed_points h_loc_21290 n) := by
  have h1 : ∀ x, (AddMonoidHom.fst A B) (σ x) = σA ((AddMonoidHom.fst A B) x) :=
    fun x => congrArg Prod.fst (hσ x)
  have h2 : ∀ x, (AddMonoidHom.snd A B) (σ x) = h_loc_21290 ((AddMonoidHom.snd A B) x) :=
    fun x => congrArg Prod.snd (hσ x)
  have hN : ∀ x, endomorphism_power σ n x = (endomorphism_power σA n x.1, endomorphism_power h_loc_21290 n x.2) := fun x =>
    Prod.ext (map_endomorphism_power σ σA (AddMonoidHom.fst A B) h1 n x)
      (map_endomorphism_power σ h_loc_21290 (AddMonoidHom.snd A B) h2 n x)
  have hS : ∀ x, (1 - σ) x = ((1 - σA) x.1, (1 - h_loc_21290) x.2) := fun x =>
    Prod.ext (map_one_sub_endomorphism σ σA (AddMonoidHom.fst A B) h1 x)
      (map_one_sub_endomorphism σ h_loc_21290 (AddMonoidHom.snd A B) h2 x)
  exact ⟨nonempty_kernel_quotient_prod_equiv (1 - σA) (endomorphism_power σA n) (1 - h_loc_21290) (endomorphism_power h_loc_21290 n) (1 - σ) (endomorphism_power σ n) hS hN,
    nonempty_kernel_quotient_prod_equiv (endomorphism_power σA n) (1 - σA) (endomorphism_power h_loc_21290 n) (1 - h_loc_21290) (endomorphism_power σ n) (1 - σ) hN hS⟩

theorem iterate_fixed_points_add_equiv {B : Type*} [AddCommGroup B] (σA : AddMonoid.End A) (h_loc_21290 : AddMonoid.End B)
    (n : ℕ) (e : A ≃+ B) (he : ∀ a, e (σA a) = h_loc_21290 (e a)) :
    Nonempty (integral_differential_tensor_lattice σA n ≃+ integral_differential_tensor_lattice h_loc_21290 n) ∧ Nonempty (iterate_fixed_points σA n ≃+ iterate_fixed_points h_loc_21290 n) := by
  have hN : ∀ a, e (endomorphism_power σA n a) = endomorphism_power h_loc_21290 n (e a) :=
    map_endomorphism_power σA h_loc_21290 e.toAddMonoidHom he n
  have hS : ∀ a, e ((1 - σA) a) = (1 - h_loc_21290) (e a) :=
    map_one_sub_endomorphism σA h_loc_21290 e.toAddMonoidHom he
  exact ⟨nonempty_kernel_quotient_equiv (1 - σA) (endomorphism_power σA n) (1 - h_loc_21290) (endomorphism_power h_loc_21290 n) e hS hN,
    nonempty_kernel_quotient_equiv (endomorphism_power σA n) (1 - σA) (endomorphism_power h_loc_21290 n) (1 - h_loc_21290) e hN hS⟩

end FiniteGroupCounting_1

end two_operator_vanishing_principle

end Deduction_1
