module

public import P.MatrixBoundsOfEntrywiseApprox_M48802

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.RelativeForm_1
open w_arith.AbelianHeights_1.Dual Set IntermediateField AlgebraicIndependent

namespace FiniteIntermediateField

section Matroid

variable {α : Type*} {M : Matroid α}

theorem indep_union_of_encard {S X Z : Set α} (hS : S.Finite) (hX : X.Finite) (int_109 : M.Indep Z)
    (h_arg_10253 : Z ⊆ M.closure (S ∪ X)) (hle : S.encard + X.encard ≤ Z.encard) :
    M.Indep (S ∪ X) ∧ Disjoint S X := by
  have hrk : Z.encard ≤ M.eRk (S ∪ X) := by
    rw [← M.eRk_closure_eq]
    exact int_109.encard_le_eRk_of_subset h_arg_10253
  have hsum : S.encard + X.encard ≤ (S ∪ X).encard :=
    hle.trans (hrk.trans (M.eRk_le_encard _))
  refine ⟨(M.indep_iff_eRk_eq_encard_of_finite (hS.union hX)).mpr
    (le_antisymm (M.eRk_le_encard _) ((encard_union_le S X).trans (hle.trans hrk))), ?_⟩
  have hfin : (S ∪ X).encard ≠ ⊤ := (hS.union hX).encard_lt_top.ne
  have h_exists_36 : (S ∪ X).encard + (S ∩ X).encard ≤ (S ∪ X).encard + 0 := by
    rw [encard_union_add_encard_inter, add_zero]
    exact hsum
  rw [disjoint_iff_inter_eq_empty, ← encard_eq_zero]
  exact nonpos_iff_eq_zero.mp ((WithTop.add_le_add_iff_left hfin).mp h_exists_36)

theorem indep_union_of_closure {S U T : Set α} (hU : U.Finite) (hT : T.Finite)
    (hUT : M.Indep (U ∪ T)) (hd : Disjoint U T) (hS : M.Indep S) (hSU : S ⊆ M.closure U) :
    M.Indep (S ∪ T) ∧ Disjoint S T ∧ S.Finite := by
  have h_loc_24473 : M.Indep U := hUT.subset subset_union_left
  obtain ⟨J, blo_104, h_loc_4021⟩ :=
    hS.subset_isBasis_of_subset subset_union_left (union_subset hS.subset_ground h_loc_24473.subset_ground)
  have h_le_664 : J.encard ≤ U.encard := by
    rw [blo_104.encard_eq_eRk, ← h_loc_24473.eRk_eq_encard, ← M.eRk_closure_eq U]
    exact M.eRk_mono (union_subset hSU (M.subset_closure U h_loc_24473.subset_ground))
  have h_finite_80 : J.Finite := encard_lt_top_iff.mp (h_le_664.trans_lt hU.encard_lt_top)
  have h_ne_zero_976 : T ⊆ M.E := (hUT.subset subset_union_right).subset_ground
  have hlo_136 : U ∪ T ⊆ M.closure (J ∪ T) := union_subset
    ((blo_104.subset_closure.trans (M.closure_mono subset_union_left)).trans' subset_union_right)
    ((M.subset_closure (J ∪ T) (union_subset blo_104.indep.subset_ground h_ne_zero_976)).trans'
      subset_union_right)
  obtain ⟨hind, hdis⟩ := indep_union_of_encard h_finite_80 hT hUT hlo_136
    (by rw [encard_union_eq hd]; exact add_le_add_left h_le_664 _)
  exact ⟨hind.subset (union_subset_union_left T h_loc_4021), hdis.mono_left h_loc_4021, h_finite_80.subset h_loc_4021⟩

end Matroid

variable [Algebra base_field ℂ]

theorem subset_matroid_ground (s : Set ℂ) : s ⊆ (matroid base_field ℂ).E := by
  rw [matroid_e]
  exact subset_univ s

theorem differential_mem_closure_of_uniformizer {s : Set ℂ} {y : ℂ} :
    y ∈ (matroid base_field ℂ).closure s ↔ IsAlgebraic (IntermediateField.adjoin base_field s) y := by
  rw [matroid_closure_eq, IntermediateField.isAlgebraic_adjoin_iff]
  rfl

theorem algebraic_independent_of_indep_union {B : IntermediateField base_field ℂ} {S X : Set ℂ} (hSB : S ⊆ B)
    (hBS : ∀ b ∈ B, b ∈ (matroid base_field ℂ).closure S) (h : (matroid base_field ℂ).Indep (S ∪ X))
    (hd : Disjoint S X) : AlgebraicIndependent B ((↑) : X → ℂ) := by
  have hsum : AlgebraicIndependent base_field (Sum.elim ((↑) : X → ℂ) ((↑) : S → ℂ)) := by
    have hinj : Function.Injective (Sum.elim (inclusion (subset_union_right : X ⊆ S ∪ X))
        (inclusion (subset_union_left : S ⊆ S ∪ X))) :=
      (Set.inclusion_injective _).sumElim (Set.inclusion_injective _)
        fun a b hab => hd.ne_of_mem b.2 a.2 (congrArg Subtype.val hab).symm
    have := (matroid_indep_iff.mp h).comp _ hinj
    convert this using 1
    ext (_ | _) <;> rfl
  have hadj := (AlgebraicIndependent.sumElim_iff.mp hsum).2
  rw [Subtype.range_coe] at hadj
  have hle : Algebra.adjoin base_field S ≤ B.toSubalgebra := Algebra.adjoin_le hSB
  let : Algebra (Algebra.adjoin base_field S) B := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower (Algebra.adjoin base_field S) B ℂ := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic (Algebra.adjoin base_field S) B := ⟨fun b => by
    rw [← isAlgebraic_algHom_iff (IsScalarTower.toAlgHom (Algebra.adjoin base_field S) B ℂ)
      Subtype.val_injective]
    have hb := hBS b b.2
    rw [matroid_closure_eq] at hb
    exact hb⟩
  exact hadj.extendScalars B

end FiniteIntermediateField

open FiniteIntermediateField in
public theorem exists_witt_polynomial_witness : WittPolynomialWitness_1 := by
  intro _ I J _ _ u t B hut
  have hinj := hut.injective
  have hu : Function.Injective u := hinj.comp Sum.inl_injective
  have ht : Function.Injective t := hinj.comp Sum.inr_injective
  have hUT : (matroid base_field ℂ).Indep (range u ∪ range t) := by
    rw [← Sum.elim_range]
    exact hut.to_subtype_range
  have hd : Disjoint (range u) (range t) := by
    rw [disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    exact Sum.inl_ne_inr (hinj (hj.symm : Sum.elim u t (.inl i) = Sum.elim u t (.inr j)))
  obtain ⟨S, hS⟩ := (matroid base_field ℂ).exists_isBasis (B : Set ℂ) (subset_matroid_ground _)
  have hSB : S ⊆ B := hS.subset
  have hBS : ∀ b ∈ B, b ∈ (matroid base_field ℂ).closure S := fun b hb => hS.subset_closure hb
  refine ⟨fun h_ne_zero_1238 J' x hx hxt => ?_, fun hB h_arg_11454 => ?_⟩
  · have hSU : S ⊆ (matroid base_field ℂ).closure (range u) := fun s hs =>
      differential_mem_closure_of_uniformizer.mpr (h_ne_zero_1238 s (hSB hs))
    obtain ⟨h_arg_3520, hST, h_finite_95⟩ :=
      indep_union_of_closure (finite_range u) (finite_range t) hUT hd hS.indep hSU
    have h_loc_732 : range x ⊆ (matroid base_field ℂ).closure (range t) := by
      rintro _ ⟨j, rfl⟩
      exact differential_mem_closure_of_uniformizer.mpr (hxt j)
    obtain ⟨h_loc_9068, h_arg_4549, -⟩ := indep_union_of_closure (finite_range t) h_finite_95
      (by rwa [union_comm]) hST.symm hx.to_subtype_range h_loc_732
    exact (algebraicIndependent_subtype_range hx.injective).mp
      (algebraic_independent_of_indep_union hSB hBS (union_comm S _ ▸ h_loc_9068) h_arg_4549.symm)
  · have h_le_2444 : S.encard ≤ Fintype.card I := by
      by_contra hlt
      have hle : ((Fintype.card (Option I) : ℕ) : ℕ∞) ≤ S.encard := by
        rw [Fintype.card_option, Nat.cast_add, Nat.cast_one]
        exact Order.add_one_le_of_lt (not_le.mp hlt)
      obtain ⟨s, hsS, hs⟩ := exists_subset_encard_eq hle
      have hsfin : s.Finite := finite_of_encard_eq_coe hs
      have : Finite s := hsfin.to_subtype
      have hcard : Nat.card (Option I) = Nat.card s := by
        rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
        exact_mod_cast (hs ▸ hsfin.cast_ncard_eq).symm
      obtain ⟨e⟩ := Finite.card_eq.mp hcard
      exact hB (fun o => ⟨e o, hSB (hsS (e o).2)⟩) (AlgebraicIndependent.of_comp B.val
        ((matroid_indep_iff.mp (hS.indep.subset hsS)).comp e e.injective))
    have h_finite_95 : S.Finite := finite_of_encard_le_coe h_le_2444
    have hlo_136 : range u ∪ range t ⊆ (matroid base_field ℂ).closure (S ∪ range t) := by
      obtain ⟨A, h_mem_1180, h_arg_8519⟩ :=
        matroid_isFlat_iff.mp ((matroid base_field ℂ).isFlat_closure (X := S ∪ range t))
      have hmem : ∀ r ∈ Algebra.adjoin B (range t), r ∈ A := fun r hr => by
        induction hr using Algebra.adjoin_induction with
        | mem y hy =>
          rw [← SetLike.mem_coe, h_mem_1180]
          exact (matroid base_field ℂ).subset_closure _ (subset_matroid_ground _) (subset_union_right hy)
        | algebraMap b =>
          rw [← SetLike.mem_coe, h_mem_1180]
          exact (matroid base_field ℂ).closure_mono subset_union_left (hBS b b.2)
        | add y z _ _ hy hz => exact A.add_mem hy hz
        | mul y z _ _ hy hz => exact A.mul_mem hy hz
      rintro _ (⟨i, rfl⟩ | hy)
      · apply h_arg_8519
        have hui := IntermediateField.isAlgebraic_adjoin_iff.mp (h_arg_11454 i)
        let : Algebra (Algebra.adjoin B (range t)) A :=
          ((algebraMap (Algebra.adjoin B (range t)) ℂ).codRestrict A
            fun r => hmem r r.2).toAlgebra
        have : IsScalarTower (Algebra.adjoin B (range t)) A ℂ := .of_algebraMap_eq fun _ => rfl
        exact IsAlgebraic.extendScalars (R := Algebra.adjoin B (range t)) (S := A)
          (fun a b hab => Subtype.val_injective (congrArg (fun z : A => (z : ℂ)) hab)) hui
      · exact (matroid base_field ℂ).subset_closure _ (subset_matroid_ground _) (subset_union_right hy)
    obtain ⟨hind, hdis⟩ := indep_union_of_encard h_finite_95 (finite_range t) hUT hlo_136 (by
      rw [encard_union_eq hd, hu.encard_range, ht.encard_range, ENat.card_eq_coe_fintype_card,
        ENat.card_eq_coe_fintype_card]
      exact add_le_add_left h_le_2444 _)
    exact (algebraicIndependent_subtype_range ht).mp (algebraic_independent_of_indep_union hSB hBS hind hdis)

end w_arith.AbelianHeights_1.RelativeForm_1
