module

public import P.ArithmeticAction_M64373

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

structure int_102 (R : Type) [CommRing R] : Type (max 1 (u + 1)) where
  W : Type u
  [lie_carrier_add_comm_group : AddCommGroup W]
  [mod : Module R W]
  D : ∀ ι : Type, Set (Submodule R (ι → W))
  bot_mem : ∀ ι [Fintype ι], ⊥ ∈ D ι
  inf_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊓ B ∈ D ι
  sup_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊔ B ∈ D ι
  map_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A}, A ∈ D ι → A.map (arithmeticAction_1 W t) ∈ D κ
  mem_comap_of_mem_fixed : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B}, B ∈ D κ →
    B.comap (arithmeticAction_1 W t) ∈ D ι
attribute [instance] int_102.lie_carrier_add_comm_group int_102.mod

namespace int_102
variable {R : Type} [CommRing R] (M : int_102.{u} R)
theorem smul_differential_mem_top (ι : Type) [Fintype ι] : ⊤ ∈ M.D ι := by
  have h := M.mem_comap_of_mem_fixed (0 : Matrix ι ι R) (M.bot_mem ι)
  rwa [arithmetic_action_zero, Submodule.comap_zero] at h
theorem sum_index_submodule_mem {ι κ : Type} [Fintype ι] [Fintype κ] {A B} (hA : A ∈ M.D ι) (hB : B ∈ M.D κ) :
    sum_index_submodule A B ∈ M.D (ι ⊕ κ) := by
  have h₁ := M.mem_comap_of_mem_fixed (complexity_select_option R (Sum.inl : ι → ι ⊕ κ)) hA
  have h₂ := M.mem_comap_of_mem_fixed (complexity_select_option R (Sum.inr : κ → ι ⊕ κ)) hB
  rw [selection_action_eq_precomposition] at h₁ h₂
  exact M.inf_mem h₁ h₂
theorem finite_iinf_mem {ι J : Type} [Fintype ι] [Finite J] {A : J → Submodule R (ι → M.W)}
    (h : ∀ j, A j ∈ M.D ι) :
    ⨅ j, A j ∈ M.D ι := by
  have := Fintype.ofFinite J
  rw [← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction (M.smul_differential_mem_top ι) (fun _ ha _ hb => M.inf_mem ha hb) fun j _ => h j
def Sub (ι : Type) : Type u := {A // A ∈ M.D ι}
variable {M} {ι κ : Type} [Fintype ι] [Fintype κ]
instance : Lattice (M.Sub ι) := Subtype.lattice (fun _ _ => M.sup_mem) (fun _ _ => M.inf_mem)
instance : BoundedOrder (M.Sub ι) where
  top := ⟨⊤, M.smul_differential_mem_top ι⟩
  le_top _ := le_top (α := Submodule R (ι → M.W))
  bot := ⟨⊥, M.bot_mem ι⟩
  bot_le _ := bot_le (α := Submodule R (ι → M.W))
def Sub.map (t : Matrix κ ι R) (A : M.Sub ι) : M.Sub κ := ⟨A.1.map (arithmeticAction_1 M.W t), M.map_mem t A.2⟩
def Sub.exi_108 (t : Matrix κ ι R) (B : M.Sub κ) : M.Sub ι :=
  ⟨B.1.comap (arithmeticAction_1 M.W t), M.mem_comap_of_mem_fixed t B.2⟩
def Sub.sum_index_submodule (A : M.Sub ι) (B : M.Sub κ) : M.Sub (ι ⊕ κ) :=
  ⟨Ari_102.sum_index_submodule A.1 B.1, M.sum_index_submodule_mem A.2 B.2⟩
theorem indexed_comap_inf_mem {J : Type} [Fintype J] (A : J → M.Sub ι) :
    (⨅ j, (A j).1.comap (LinearMap.funLeft R M.W fun i => (i, j))) ∈ M.D (ι × J) :=
  M.finite_iinf_mem fun j => by
    have h := M.mem_comap_of_mem_fixed (complexity_select_option R fun i : ι => (i, j)) (A j).2
    rwa [selection_action_eq_precomposition] at h
def Sub.wei_100 {J : Type} [Fintype J] (A : J → M.Sub ι) : M.Sub (ι × J) :=
  ⟨⨅ j, (A j).1.comap (LinearMap.funLeft R M.W fun i => (i, j)), indexed_comap_inf_mem A⟩
theorem pow_mem_witt_evaluation_submodule (ι : Type) [Fintype ι] (U : M.Sub Unit) :
    (⨅ i : ι, U.1.comap (LinearMap.pi fun _ => LinearMap.proj i) : Submodule R (ι → M.W)) ∈ M.D ι :=
  M.finite_iinf_mem fun i => by
    have h := M.mem_comap_of_mem_fixed (complexity_select_option R fun _ : Unit => i) U.2
    rw [selection_action_eq_precomposition] at h
    exact h
def Sub.pow (ι : Type) [Fintype ι] (U : M.Sub Unit) : M.Sub ι :=
  ⟨⨅ i : ι, U.1.comap (LinearMap.pi fun _ => LinearMap.proj i), pow_mem_witt_evaluation_submodule ι U⟩
def Sub.homogeneous_gradient_estimate (v : ι → R) (U : M.Sub Unit) : M.Sub ι := U.map (Matrix.of fun i _ => v i)
structure Hom (M : int_102.{u} R) (N : int_102.{u} R) where
  app : ∀ (ι : Type) [Fintype ι], BoundedLatticeHom (M.Sub ι) (N.Sub ι)
  map_polynomial_action : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) A, app κ (A.map t) = (app ι A).map t
  matrix_identity_2 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) B,
    app ι (B.exi_108 t) = (app κ B).exi_108 t
structure SubmodulePreorder (M : int_102.{u} R) where
  le : ∀ {ι : Type} [Fintype ι], M.Sub ι → M.Sub ι → Prop
  of_le : ∀ {ι} [Fintype ι] {A B : M.Sub ι}, A ≤ B → le A B
  trans : ∀ {ι} [Fintype ι] {A B C : M.Sub ι}, le A B → le B C → le A C
  inf : ∀ {ι} [Fintype ι] {A B : M.Sub ι} (C), le A B → le (A ⊓ C) (B ⊓ C)
  sup : ∀ {ι} [Fintype ι] {A B : M.Sub ι} (C), le A B → le (A ⊔ C) (B ⊔ C)
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A B : M.Sub ι},
    le A B → le (A.map t) (B.map t)
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A B : M.Sub κ},
    le A B → le (A.exi_108 t) (B.exi_108 t)
end int_102
namespace int_102
variable {R : Type} [CommRing R] {M : int_102.{u} R}
inductive GeneratedSublattice (𝒰 : Set (M.Sub Unit)) : ∀ (ι : Type) [Fintype ι], M.Sub ι → Prop
  | gen {U} : U ∈ 𝒰 → GeneratedSublattice 𝒰 Unit U
  | bot (ι) [Fintype ι] : GeneratedSublattice 𝒰 ι ⊥
  | inf {ι} [Fintype ι] {A B} : GeneratedSublattice 𝒰 ι A → GeneratedSublattice 𝒰 ι B → GeneratedSublattice 𝒰 ι (A ⊓ B)
  | sup {ι} [Fintype ι] {A B} : GeneratedSublattice 𝒰 ι A → GeneratedSublattice 𝒰 ι B → GeneratedSublattice 𝒰 ι (A ⊔ B)
  | map {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A} : GeneratedSublattice 𝒰 ι A → GeneratedSublattice 𝒰 κ (A.map t)
  | comap {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B} : GeneratedSublattice 𝒰 κ B → GeneratedSublattice 𝒰 ι (B.exi_108 t)
end int_102
structure int_102.AdmissibleSubobjectAction {R : Type} [CommRing R] (G : Type) [Group G] (M : int_102.{u} R) where
  hom : G → M.Hom M
  one : ∀ ι [Fintype ι] A, (hom 1).app ι A = A
  mul : ∀ g h ι [Fintype ι] A, (hom (g * h)).app ι A = (hom g).app ι ((hom h).app ι A)
structure SubmoduleFamilyAxioms (R : Type) [CommRing R] (W : Type u) [AddCommGroup W] [Module R W]
    (D : ∀ ι : Type, Set (Submodule R (ι → W))) : Prop where
  bot_mem : ∀ ι [Fintype ι], ⊥ ∈ D ι
  inf_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊓ B ∈ D ι
  sup_mem : ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊔ B ∈ D ι
  map_mem : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A}, A ∈ D ι → A.map (arithmeticAction_1 W t) ∈ D κ
  mem_comap_of_mem_fixed : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {B}, B ∈ D κ →
    B.comap (arithmeticAction_1 W t) ∈ D ι
@[reducible] def int_102.reindex_bounded_family {R : Type} [CommRing R] (W : Type u) [AddCommGroup W] [Module R W]
    (D : ∀ ι : Type, Set (Submodule R (ι → W))) (h : SubmoduleFamilyAxioms R W D) : int_102.{u} R where
  W := W
  D := D
  bot_mem := h.bot_mem
  inf_mem := h.inf_mem
  sup_mem := h.sup_mem
  map_mem := h.map_mem
  mem_comap_of_mem_fixed := h.mem_comap_of_mem_fixed

end Ari_102
