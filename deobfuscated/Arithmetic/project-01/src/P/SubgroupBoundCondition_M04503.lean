import P.BoundedLatticeRelations_M43263

namespace NumberFieldEmbeddings_1

open Eff_100 NumberField in
def subgroup_bound_condition (b n : ℕ) (P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop) : Prop :=
  ∀ (K : Equ_100) [NumberField K] (A : Abe_100 K) (σ : K →+* ℂ) (U : _) (t : Fin (dim A) → _) (u : _ →+ WittCoordinateLift A σ),
    Module.finrank ℚ K ≤ b → dim A ≤ b → Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n →
    (∀ (w : Pad_200 K) (E : TaggedMatrixPreservation w), n < E.p → iterated_derivative_bound A w) → AbelianUniformizationCondition (U := U) t u → P u.ker

def finite_height_condition_1 : Prop := ∀ b, ∃ (H : ℕ → ℕ) (R : ℕ → List (List ℤ)), Computable H ∧ Computable R ∧
  ∀ n, subgroup_bound_condition b n (bounded_lattice_relations (H n) (R n))

def computably_bounded_lattice_representatives : Prop := ∀ b, ∃ B : ℕ → ℕ, Computable B ∧ ∀ n, ∃ S : ∀ g, Finset (AddSubgroup (Fin g → ℂ)),
  (∀ g, (S g).card ≤ B n) ∧ subgroup_bound_condition b n fun {g} Λ => ∃ Λ' ∈ S g, lattice_relation Λ Λ'

end NumberFieldEmbeddings_1
