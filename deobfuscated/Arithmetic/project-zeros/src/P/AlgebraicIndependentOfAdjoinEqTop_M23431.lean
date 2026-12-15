module

public import P.MatrixMulActionEqCompApply_M68111

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.FiniteMatrixWeights
open DenseRationalPlaceSystem

structure ProbabilityAction (A : DenseRationalPlaceSystem) : Type 1 where
  ι : Type
  [fin : Fintype ι]
  S : A.M.Sub ι
  word : A.GeneratedSublattice S
attribute [instance] ProbabilityAction.fin

variable {A : DenseRationalPlaceSystem} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

instance (A : DenseRationalPlaceSystem) : Setoid (ProbabilityAction A) where
  r x y := ∃ e : x.ι ≃ y.ι, exists_perm_iff_constant_on_classes e x.S = y.S
  iseqv := {
    refl := fun x => ⟨.refl _, reindex_refl_1 _⟩
    symm := fun ⟨e, h⟩ => ⟨e.symm, by rw [← h, reindex_submodule_comp, e.self_trans_symm, reindex_refl_1]⟩
    trans := fun ⟨e, h⟩ ⟨f, h'⟩ => ⟨e.trans f, by rw [← reindex_submodule_comp, h, h']⟩ }

def OrderedFamilyIso (A : DenseRationalPlaceSystem) : Type 1 := Quotient (inferInstance : Setoid (ProbabilityAction A))

def exists_multiple_of_eigenvalue_mem (S : A.M.Sub ι) (h : A.GeneratedSublattice S) : OrderedFamilyIso A := Quotient.mk _ ⟨ι, S, h⟩

theorem image_eq_iff_sub_mem_low {S : A.M.Sub ι} {S' : A.M.Sub κ} {h h'} :
    exists_multiple_of_eigenvalue_mem S h = exists_multiple_of_eigenvalue_mem S' h' ↔ ∃ e : ι ≃ κ, exists_perm_iff_constant_on_classes e S = S' :=
  Quotient.eq

theorem eigenvalue_mem_reindex (e : ι ≃ κ) {S : A.M.Sub ι} (h : A.GeneratedSublattice S) (h') : exists_multiple_of_eigenvalue_mem (exists_perm_iff_constant_on_classes e S) h' = exists_multiple_of_eigenvalue_mem S h :=
  (image_eq_iff_sub_mem_low.2 ⟨e, rfl⟩).symm

theorem cls_eq_of_eventually_eq {S S' : A.M.Sub ι} (e : S = S') (h h') : exists_multiple_of_eigenvalue_mem S h = exists_multiple_of_eigenvalue_mem S' h' :=
  e ▸ rfl

@[elab_as_elim]
theorem OrderedFamilyIso.algebraic_independent_of_adjoin_eq_top {P : OrderedFamilyIso A → Prop}
    (h : ∀ (ι : Type) [Fintype ι] (S : A.M.Sub ι) (h : A.GeneratedSublattice S), P (exists_multiple_of_eigenvalue_mem S h))
    (a : OrderedFamilyIso A) : P a :=
  Quotient.ind (fun x => h _ _ x.word) a

theorem sum_word_equiv ⦃x x' : ProbabilityAction A⦄ (h : x ≈ x') ⦃y y' : ProbabilityAction A⦄ (h' : y ≈ y') :
    (⟨_, is_big_o_finset_sum x.S y.S, generated_sublattice_combine x.word y.word⟩ : ProbabilityAction A) ≈
      ⟨_, is_big_o_finset_sum x'.S y'.S, generated_sublattice_combine x'.word y'.word⟩ :=
  Exists.elim h fun e he => Exists.elim h' fun f hf => ⟨e.sumCongr f, int_102.Sub.ext fun _ => by
    simp only [mem_reindex_iff, int_102.Sub.mem_sum_index_submodule_iff, ← he, ← hf]; rfl⟩

instance : Add (OrderedFamilyIso A) :=
  ⟨Quotient.map₂ (fun x y => ⟨_, is_big_o_finset_sum x.S y.S, generated_sublattice_combine x.word y.word⟩) sum_word_equiv⟩
instance : Zero (OrderedFamilyIso A) := ⟨exists_multiple_of_eigenvalue_mem (⊥ : A.M.Sub Empty) generated_sublattice_bot_1⟩

theorem eigenvalue_multiple_add {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : A.GeneratedSublattice S) (h' : A.GeneratedSublattice S') (h'') :
    exists_multiple_of_eigenvalue_mem (is_big_o_finset_sum S S') h'' = exists_multiple_of_eigenvalue_mem S h + exists_multiple_of_eigenvalue_mem S' h' := rfl

theorem OrderedFamilyIso.bounds_add_comm (a b : OrderedFamilyIso A) : a + b = b + a :=
  Quotient.inductionOn₂ a b fun _ _ =>
    image_eq_iff_sub_mem_low.2 ⟨.sumComm _ _, int_102.Sub.ext fun _ => mem_reindex_iff.trans and_comm⟩

theorem OrderedFamilyIso.polynomial_list_bounds_add_assoc (a b c : OrderedFamilyIso A) : a + b + c = a + (b + c) :=
  Quotient.inductionOn₃ a b c fun _ _ _ =>
    image_eq_iff_sub_mem_low.2 ⟨.sumAssoc _ _ _, int_102.Sub.ext fun _ => mem_reindex_iff.trans and_assoc⟩

theorem generated_element_add_eq [IsEmpty ι] {S : A.M.Sub ι} (h : A.GeneratedSublattice S) (a : OrderedFamilyIso A) :
    exists_multiple_of_eigenvalue_mem S h + a = a :=
  Quotient.inductionOn a fun _ => image_eq_iff_sub_mem_low.2 ⟨.emptySum _ _, sum_restrict_right _ _⟩

instance : AddCommMonoid (OrderedFamilyIso A) where
  add_assoc := OrderedFamilyIso.polynomial_list_bounds_add_assoc
  add_comm := OrderedFamilyIso.bounds_add_comm
  zero_add := generated_element_add_eq _
  add_zero a := (OrderedFamilyIso.bounds_add_comm a 0).trans (generated_element_add_eq _ a)
  nsmul := nsmulRec

theorem generated_element_eq_zero_of_empty [IsEmpty ι] {S : A.M.Sub ι} (h : A.GeneratedSublattice S) : exists_multiple_of_eigenvalue_mem S h = 0 :=
  by simpa using generated_element_add_eq h 0

theorem action_word_equiv (g : configuration_permutation_subgroup prime_measure_index) ⦃x y : ProbabilityAction A⦄ (h : x ≈ y) :
    (⟨_, (A.act.hom g).app _ x.S, generated_sublattice_act g x.word⟩ : ProbabilityAction A) ≈
      ⟨_, (A.act.hom g).app _ y.S, generated_sublattice_act g y.word⟩ :=
  Exists.elim h fun e he => ⟨e, by simp [← he, int_102.Hom.map_polynomial_action]⟩

instance : SMul (configuration_permutation_subgroup prime_measure_index) (OrderedFamilyIso A) :=
  ⟨fun g => Quotient.map (fun x => ⟨_, (A.act.hom g).app _ x.S, generated_sublattice_act g x.word⟩) (action_word_equiv g)⟩

theorem smul_generated_sublattice_element (g : configuration_permutation_subgroup prime_measure_index) {S : A.M.Sub ι} (h : A.GeneratedSublattice S) :
    g • exists_multiple_of_eigenvalue_mem S h = exists_multiple_of_eigenvalue_mem ((A.act.hom g).app ι S) (generated_sublattice_act g h) := rfl

instance : MulAction (configuration_permutation_subgroup prime_measure_index) (OrderedFamilyIso A) where
  one_smul a := by
    induction a using OrderedFamilyIso.algebraic_independent_of_adjoin_eq_top
    exact cls_eq_of_eventually_eq (A.act.one _ _) _ _
  mul_smul g h a := by
    induction a using OrderedFamilyIso.algebraic_independent_of_adjoin_eq_top
    exact cls_eq_of_eventually_eq (A.act.mul g h _ _) _ _

theorem OrderedFamilyIso.smul_add_ordered_family (g : configuration_permutation_subgroup prime_measure_index) (a b : OrderedFamilyIso A) : g • (a + b) = g • a + g • b :=
  Quotient.inductionOn₂ a b fun _ _ => cls_eq_of_eventually_eq (map_finset_sum_3 _ _ _) _ _

end Ari_102.FiniteMatrixWeights
