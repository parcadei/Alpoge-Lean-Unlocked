module
public import P.ExistsAlgClosedValuationExtension_M10891

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace com_125.Field
open Ari_102

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed_1) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ']

def block_matrix_image (t : Matrix κ' κ O) (S : T.Sub (κ × D)) : T.Sub (κ' × D) := S.map (derivation_frame_base_change ω t)

def subspace_pullback (t : Matrix κ' κ O) (S : T.Sub (κ' × D)) : T.Sub (κ × D) := S.exi_108 (derivation_frame_base_change ω t)

def scalar_subobject_transform [DecidableEq κ] (a : O) (S : T.Sub (κ × D)) : T.Sub (κ × D) :=
  block_matrix_image T ω (a • (1 : Matrix κ κ O)) S

def indexed_submodule_condition [DecidableEq κ] (S : T.Sub (κ × D)) : Prop := ∀ a : O, scalar_subobject_transform T ω a S ≤ S

def equiv_permutation_matrix {α β : Type} [DecidableEq β] (e : α ≃ β) : Matrix β α ℤ := fun b a => if e a = b then 1 else 0

def adic_sequence_condition (P : ℕ) (ε : ℕ → O) : Prop :=
  ∀ N : ℕ, ε N * ε N - ε N ∈ Ideal.span {(P : O) ^ N} ∧ ε (N + 1) - ε N ∈ Ideal.span {(P : O) ^ N}

def subobject_family_compatible (ε : ℕ → O) (u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)) : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ], u κ ∈ T.C (κ × D) ∧ ∀ N : ℕ,
    u κ ⊔ T.exists_uniform_valuation_bound_of_is_algebraic N (T.o.pow (κ × D)) = scalar_subobject_transform T ω (ε N) (T.o.pow (κ × D)) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic N (T.o.pow (κ × D))

end com_125.Field
