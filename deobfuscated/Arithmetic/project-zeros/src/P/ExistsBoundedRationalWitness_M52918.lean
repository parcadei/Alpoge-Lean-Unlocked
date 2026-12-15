module

public import P.EtaleSolutionProductRatio_M96269

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace Ari_102
universe u

namespace int_102
variable {R : Type} [CommRing R] {M N : int_102.{u} R} {ι : Type} [hι : Fintype ι]

structure SubmoduleFamilyClosure (C : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)) : Prop where
  bot : ∀ ι [Fintype ι], ⊥ ∈ C ι
  inf : ∀ {ι} [Fintype ι] {A B}, A ∈ C ι → B ∈ C ι → A ⊓ B ∈ C ι
  sup : ∀ {ι} [Fintype ι] {A B}, A ∈ C ι → B ∈ C ι → A ⊔ B ∈ C ι
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A}, A ∈ C ι → A.map t ∈ C κ
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B}, B ∈ C κ → B.exi_108 t ∈ C ι

theorem generated_sublattice_closed_1 (𝒰 : Set (M.Sub Unit)) : SubmoduleFamilyClosure fun ι _ => {A | GeneratedSublattice 𝒰 ι A} where
  bot ι _ := GeneratedSublattice.bot ι
  inf a b := a.inf b
  sup a b := a.sup b
  map t _ a := a.map t
  comap t _ b := b.comap t

namespace SubmoduleFamilyClosure
variable {C : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

theorem valuation_base_change_of_order_one (A : M.Sub ι) :
    (∃ h : A.1 ∈ M.D ι, ∀ [Fintype ι], (⟨A.1, h⟩ : M.Sub ι) ∈ C ι) ↔ A ∈ C ι := by
  refine ⟨fun ⟨_, H⟩ => H, fun hA => ⟨A.2, fun {inst} => ?_⟩⟩
  cases Subsingleton.elim inst hι
  exact hA

variable (h : SubmoduleFamilyClosure C)
include h

theorem restricted_submodule_family_axioms :
    SubmoduleFamilyAxioms R M.W fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ C ι} where
  bot_mem ι _ := ⟨M.bot_mem ι, fun {_} => h.bot ι⟩
  inf_mem := fun ⟨ha, h_loc_2151⟩ ⟨hb, has_bounded_valuation_representation⟩ => ⟨M.inf_mem ha hb, fun {_} => h.inf h_loc_2151 has_bounded_valuation_representation⟩
  sup_mem := fun ⟨ha, h_loc_2151⟩ ⟨hb, has_bounded_valuation_representation⟩ =>
    ⟨M.sup_mem ha hb, fun {_} => by convert h.sup h_loc_2151 has_bounded_valuation_representation⟩
  map_mem t := fun ⟨ha, h_loc_2151⟩ => ⟨M.map_mem t ha, fun {_} => h.map t h_loc_2151⟩
  mem_comap_of_mem_fixed := by
    rintro ι κ i₁ _ t B ⟨hb, has_bounded_valuation_representation⟩
    refine ⟨M.mem_comap_of_mem_fixed t hb, fun {i₂} => ?_⟩
    cases Subsingleton.elim i₁ i₂
    exact h.comap t has_bounded_valuation_representation

def exists_bounded_rational_witness : int_102.{u} R :=
  int_102.reindex_bounded_family M.W (fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ C ι}) h.restricted_submodule_family_axioms

def exists_adjoin_lift : h.exists_bounded_rational_witness.Hom M where
  app _ _ :=
    { toFun A := ⟨A.1, A.2.1⟩
      map_sup' _ _ := rfl
      map_inf' _ _ := rfl
      map_top' := rfl
      map_bot' := rfl }
  map_polynomial_action _ _ := rfl
  matrix_identity_2 _ _ := rfl

theorem range_lift_eq : Set.range (h.exists_adjoin_lift.app ι) = C ι := by
  ext A
  exact ⟨fun ⟨B, e⟩ => e ▸ B.2.2, fun hA => ⟨⟨A.1, (valuation_base_change_of_order_one A).2 hA⟩, rfl⟩⟩

theorem separated_basis_estimate {𝒰 : Set (M.Sub Unit)} (hU : 𝒰 ⊆ C Unit) {A : M.Sub ι} (hA : GeneratedSublattice 𝒰 ι A) :
    A ∈ C ι := by
  induction hA with
  | gen hV => exact hU hV
  | bot ι => exact h.bot ι
  | inf _ _ ha hb => exact h.inf ha hb
  | sup _ _ ha hb => exact h.sup ha hb
  | map t _ ha => exact h.map t ha
  | comap t _ hb => exact h.comap t hb

def lift (φ : N.Hom M) (hφ : ∀ ι [Fintype ι] A, φ.app ι A ∈ C ι) : N.Hom h.exists_bounded_rational_witness where
  app ι _ :=
    { toFun A := ⟨(φ.app ι A).1, (valuation_base_change_of_order_one _).2 (hφ ι A)⟩
      map_sup' A B := Subtype.ext (congrArg Subtype.val (φ.app_sup A B) :)
      map_inf' A B := Subtype.ext (congrArg Subtype.val (φ.app_inf A B) :)
      map_top' := Subtype.ext (congrArg Subtype.val (φ.app_top (ι := ι)) :)
      map_bot' := Subtype.ext (congrArg Subtype.val (φ.app_bot (ι := ι)) :) }
  map_polynomial_action t A := Subtype.ext (congrArg Subtype.val (φ.map_polynomial_action t A) :)
  matrix_identity_2 t A := Subtype.ext (congrArg Subtype.val (φ.matrix_identity_2 t A) :)
end SubmoduleFamilyClosure

theorem Hom.generated_sublattice_image_closed (φ : M.Hom N) (𝒱 : Set (M.Sub Unit)) :
    SubmoduleFamilyClosure fun ι _ => {B | ∃ A, GeneratedSublattice 𝒱 ι A ∧ φ.app ι A = B} where
  bot ι _ := ⟨⊥, GeneratedSublattice.bot ι, φ.app_bot⟩
  inf := fun ⟨A, hA, e⟩ ⟨B, hB, e'⟩ => ⟨A ⊓ B, hA.inf hB, by rw [φ.app_inf, e, e']⟩
  sup := fun ⟨A, hA, e⟩ ⟨B, hB, e'⟩ => ⟨A ⊔ B, hA.sup hB, by rw [φ.app_sup, e, e']⟩
  map t := fun ⟨A, hA, e⟩ => ⟨A.map t, hA.map t, by rw [φ.map_polynomial_action, e]⟩
  comap t := fun ⟨B, hB, e⟩ => ⟨B.exi_108 t, hB.comap t, by rw [φ.matrix_identity_2, e]⟩

theorem Hom.projective_chain_estimate (φ : M.Hom N) {𝒱 : Set (M.Sub Unit)} {𝒰 : Set (N.Sub Unit)}
    (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, φ.app Unit V = U) {B : N.Sub ι} (hB : GeneratedSublattice 𝒰 ι B) :
    ∃ A, GeneratedSublattice 𝒱 ι A ∧ φ.app ι A = B :=
  (φ.generated_sublattice_image_closed 𝒱).separated_basis_estimate (fun U hU => let ⟨V, hV, e⟩ := h U hU; ⟨V, .gen hV, e⟩) hB
end int_102

namespace Fin_101
variable {R : Type} [CommRing R] {M : Fin_101.{u} R} {ι : Type} [Fintype ι]
variable {C : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

theorem submodule_closure_lift (h : int_102.SubmoduleFamilyClosure C) :
    int_102.SubmoduleFamilyClosure fun ι _ => Con_101.is_algebraic_of_mem_adjoin_1 (L := M.Sub ι) (C ι) where
  bot ι _ := Con_101.subset_intertwining_closure _ (h.bot ι)
  inf {ι} _ {_ _} hA hB := Con_101.inf_closed_lift (L := M.Sub ι) (fun _ ha _ hb => h.inf ha hb) hA hB
  sup {ι} _ {_ _} hA hB := Con_101.sup_closed_lift (L := M.Sub ι) (fun _ ha _ hb => h.sup ha hb) hA hB
  map t A hA ε hε :=
    have ⟨B, hB, hAB⟩ := hA ε hε
    ⟨B.map t, h.map t hB, (controlled_product_with_indicator_map_le_1 t A B).trans_lt hAB⟩
  comap t A hA ε hε :=
    have ⟨B, hB, hAB⟩ := hA ε hε
    ⟨B.exi_108 t, h.comap t hB, (controlled_product_map_le t A B).trans_lt hAB⟩

theorem lift_relation_eq_zero_of_le (h : int_102.SubmoduleFamilyClosure C) :
    SubobjectDistanceAxioms h.exists_bounded_rational_witness fun A B => M.rel (h.exists_adjoin_lift.app _ A) (h.exists_adjoin_lift.app _ B) where
  ree_100 hAB := M.ree_100 (h.exists_adjoin_lift.mono hAB)
  rel_inf_right A B := (h.exists_adjoin_lift.app_inf A B).symm ▸ M.rel_inf_right _ _
  rel_add hCB hBA := M.rel_add (h.exists_adjoin_lift.mono hCB) (h.exists_adjoin_lift.mono hBA)
  rel_map t A B := by rw [int_102.Hom.app_sup, h.exists_adjoin_lift.map_polynomial_action, h.exists_adjoin_lift.matrix_identity_2]; exact M.rel_map t _ _

theorem mem_matrix_lift_of_tendsto {s : Set (M.Sub ι)} {A : ℕ → M.Sub ι} {B : M.Sub ι} (hA : ∀ n, A n ∈ s)
    (h : Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0)) : B ∈ Con_101.is_algebraic_of_mem_adjoin_1 s := by
  intro ε hε
  have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  obtain ⟨n, hn⟩ := (h'.eventually (gt_mem_nhds (by simpa using hε))).exists
  refine ⟨A n, hA n, ?_⟩
  simpa [ENNReal.toReal_add, rel_ne_top_of_generic_fiberwise, rel_to_real_eq_sub, Con_101.derivation_correction_formula, add_comm] using hn

theorem family_closure_of_matrix_intertwining (h : int_102.SubmoduleFamilyClosure C)
    (hc : ∀ ι [Fintype ι], Con_101.is_algebraic_of_mem_adjoin_1 (L := M.Sub ι) (C ι) ⊆ C ι) : StrictCompleteRelativeMeasure
    (RelativeSubmoduleMeasure.reindex_bounded_family h.exists_bounded_rational_witness (fun A B => M.rel (h.exists_adjoin_lift.app _ A) (h.exists_adjoin_lift.app _ B)) (lift_relation_eq_zero_of_le h)) where
  strict hAB := M.strict hAB
  fin := rel_ne_top_of_generic_fiberwise _ _
  complete :=
    { up := by
        intro ι _ A hA hb
        have ⟨B, h0, hlim⟩ :=
          M.complete.up (fun n => h.exists_adjoin_lift.app ι (A n)) (fun _ _ hmn => h.exists_adjoin_lift.mono (hA hmn)) hb
        exact ⟨⟨B.1, (int_102.SubmoduleFamilyClosure.valuation_base_change_of_order_one B).2 <| hc ι <| mem_matrix_lift_of_tendsto
          (A := (h.exists_adjoin_lift.app ι <| A ·)) (fun n => (A n).2.2)
          (by simpa only [h0, zero_add] using hlim)⟩, h0, hlim⟩
      down := by
        intro ι _ A hA hb
        have ⟨B, h0, hlim⟩ :=
          M.complete.down (fun n => h.exists_adjoin_lift.app ι (A n)) (fun _ _ hmn => h.exists_adjoin_lift.mono (hA hmn)) hb
        exact ⟨⟨B.1, (int_102.SubmoduleFamilyClosure.valuation_base_change_of_order_one B).2 <| hc ι <| mem_matrix_lift_of_tendsto
          (A := (h.exists_adjoin_lift.app ι <| A ·)) (fun n => (A n).2.2)
          (by simpa only [h0, add_zero] using hlim)⟩, h0, hlim⟩ }
end Fin_101

end Ari_102
