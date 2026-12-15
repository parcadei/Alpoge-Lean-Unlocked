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

theorem generated_sublattice_closed_1 (𝒰 : Set (M.Sub Unit)) : SubmoduleFamilyClosure fun ι _ => {A | GeneratedSublattice 𝒰 ι A} :=
  ⟨fun ι _ => .bot ι, .inf, .sup, fun t _ => .map t, fun t _ => .comap t⟩

namespace SubmoduleFamilyClosure
variable {C : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

theorem valuation_base_change_of_order_one (A : M.Sub ι) : (∃ h : A.1 ∈ M.D ι, ∀ [Fintype ι], (⟨A.1, h⟩ : M.Sub ι) ∈ C ι) ↔ A ∈ C ι :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨A.2, fun [inst : Fintype ι] => by cases Subsingleton.elim inst hι; exact h⟩⟩

variable (h : SubmoduleFamilyClosure C)
include h

theorem restricted_submodule_family_axioms : SubmoduleFamilyAxioms R M.W fun ι => {A | ∃ h : A ∈ M.D ι, ∀ [Fintype ι], (⟨A, h⟩ : M.Sub ι) ∈ C ι} where
  bot_mem ι _ := (valuation_base_change_of_order_one ⊥).2 (h.bot ι)
  inf_mem := fun {_ _ A B} ⟨a, ha⟩ ⟨b, hb⟩ => (valuation_base_change_of_order_one (⟨A, a⟩ ⊓ ⟨B, b⟩)).2 (h.inf ha hb)
  sup_mem := fun {_ _ A B} ⟨a, ha⟩ ⟨b, hb⟩ => (valuation_base_change_of_order_one (⟨A, a⟩ ⊔ ⟨B, b⟩)).2 (h.sup ha hb)
  map_mem := fun t A ⟨a, ha⟩ => (valuation_base_change_of_order_one (Sub.map t ⟨A, a⟩)).2 (h.map t ha)
  mem_comap_of_mem_fixed := fun t A ⟨a, ha⟩ => (valuation_base_change_of_order_one (Sub.exi_108 t ⟨A, a⟩)).2 (h.comap t ha)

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

theorem range_lift_eq : Set.range (h.exists_adjoin_lift.app ι) = C ι :=
  Set.ext fun A => ⟨fun ⟨B, e⟩ => e ▸ B.2.2, fun hA => ⟨⟨A.1, (valuation_base_change_of_order_one A).2 hA⟩, rfl⟩⟩

theorem separated_basis_estimate {𝒰 : Set (M.Sub Unit)} (hU : 𝒰 ⊆ C Unit) {A : M.Sub ι} (hA : GeneratedSublattice 𝒰 ι A) : A ∈ C ι := by
  induction hA with
  | gen a => exact hU a
  | bot => exact h.bot _
  | inf _ _ a b => exact h.inf a b
  | sup _ _ a b => exact h.sup a b
  | map t _ a => exact h.map t a
  | comap t _ a => exact h.comap t a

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
  bot ι _ := ⟨⊥, .bot ι, φ.app_bot⟩
  inf := fun ⟨A, a, e⟩ ⟨B, b, e'⟩ => ⟨_, a.inf b, e ▸ e' ▸ φ.app_inf A B⟩
  sup := fun ⟨A, a, e⟩ ⟨B, b, e'⟩ => ⟨_, a.sup b, e ▸ e' ▸ φ.app_sup A B⟩
  map := fun t _ ⟨A, a, e⟩ => ⟨_, a.map t, e ▸ φ.map_polynomial_action t A⟩
  comap := fun t _ ⟨A, a, e⟩ => ⟨_, a.comap t, e ▸ φ.matrix_identity_2 t A⟩

theorem Hom.projective_chain_estimate (φ : M.Hom N) {𝒱 : Set (M.Sub Unit)} {𝒰 : Set (N.Sub Unit)}
    (h : ∀ U ∈ 𝒰, ∃ V ∈ 𝒱, φ.app Unit V = U) {B : N.Sub ι} (hB : GeneratedSublattice 𝒰 ι B) :
    ∃ A, GeneratedSublattice 𝒱 ι A ∧ φ.app ι A = B :=
  (φ.generated_sublattice_image_closed 𝒱).separated_basis_estimate (fun U hU => let ⟨V, hV, e⟩ := h U hU; ⟨V, .gen hV, e⟩) hB
end int_102

namespace Fin_101
variable {R : Type} [CommRing R] {M : Fin_101.{u} R} {ι : Type} [Fintype ι]
variable {C : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

theorem submodule_closure_lift (h : int_102.SubmoduleFamilyClosure C) : int_102.SubmoduleFamilyClosure fun ι _ => Con_101.is_algebraic_of_mem_adjoin_1 (L := M.Sub ι) (C ι) where
  bot ι _ := Con_101.subset_intertwining_closure _ (h.bot ι)
  inf a b := Con_101.inf_closed_lift (fun _ a _ b => h.inf a b) a b
  sup a b := Con_101.sup_closed_lift (fun _ a _ b => h.sup a b) a b
  map t A a ε hε := let ⟨B, hB, d⟩ := a ε hε; ⟨B.map t, h.map t hB, (controlled_product_with_indicator_map_le_1 t A B).trans_lt d⟩
  comap t A a ε hε := let ⟨B, hB, d⟩ := a ε hε; ⟨B.exi_108 t, h.comap t hB, (controlled_product_map_le t A B).trans_lt d⟩

theorem lift_relation_eq_zero_of_le (h : int_102.SubmoduleFamilyClosure C) :
    SubobjectDistanceAxioms h.exists_bounded_rational_witness fun A B => M.rel (h.exists_adjoin_lift.app _ A) (h.exists_adjoin_lift.app _ B) where
  ree_100 l := M.ree_100 (h.exists_adjoin_lift.mono l)
  rel_inf_right A B := by rw [h.exists_adjoin_lift.app_inf, M.rel_inf_right]
  rel_add l l' := M.rel_add (h.exists_adjoin_lift.mono l) (h.exists_adjoin_lift.mono l')
  rel_map t A B := by rw [h.exists_adjoin_lift.app_sup, h.exists_adjoin_lift.map_polynomial_action, h.exists_adjoin_lift.matrix_identity_2, M.rel_map]

theorem mem_matrix_lift_of_tendsto {s : Set (M.Sub ι)} {A : ℕ → M.Sub ι} {B : M.Sub ι} (hA : ∀ n, A n ∈ s)
    (h : Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0)) : B ∈ Con_101.is_algebraic_of_mem_adjoin_1 s := fun ε hε => by
  obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  refine ⟨A n, hA n, ?_⟩
  rw [rel_eq_of_real, rel_eq_of_real, ← ENNReal.ofReal_add (Con_101.rel_nonneg ..) (Con_101.rel_nonneg ..),
    ENNReal.ofReal_lt_ofReal_iff hε] at hn
  rwa [Con_101.controlled_product_with_indicator_comm, Con_101.derivation_correction_formula]

theorem family_closure_of_matrix_intertwining (h : int_102.SubmoduleFamilyClosure C) (hc : ∀ ι [Fintype ι], Con_101.is_algebraic_of_mem_adjoin_1 (L := M.Sub ι) (C ι) ⊆ C ι) : StrictCompleteRelativeMeasure
    (RelativeSubmoduleMeasure.reindex_bounded_family h.exists_bounded_rational_witness (fun A B => M.rel (h.exists_adjoin_lift.app _ A) (h.exists_adjoin_lift.app _ B)) (lift_relation_eq_zero_of_le h)) where
  strict e := M.strict e
  complete := RelativeSubmoduleMeasure.monotone_chain_complete_of_tendsto_zero fun ι _ A hA => by
    obtain ⟨B, hB⟩ := M.complete.exists_ultralimit_functional (fun n => h.exists_adjoin_lift.app ι (A n)) hA
    obtain ⟨B', rfl⟩ := h.range_lift_eq.ge (hc ι (mem_matrix_lift_of_tendsto (fun n => h.range_lift_eq.le ⟨A n, rfl⟩) hB))
    exact ⟨B', hB⟩
  fin := M.fin
end Fin_101

end Ari_102
