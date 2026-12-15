module
public import P.HomogeneousKernelPresentationCondition_M15964

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.curve_open_pair_data

open MvPolynomial

private def pi_submodule_equiv {R κ : Type*} [Semiring R] {φ : κ → Type*} [∀ l, AddCommMonoid (φ l)]
    [∀ l, Module R (φ l)] (p : ∀ l, Submodule R (φ l)) :
    Submodule.pi Set.univ p ≃ₗ[R] ∀ l, p l where
  toFun x l := ⟨x.1 l, x.2 l (Set.mem_univ l)⟩
  invFun y := ⟨fun l => y l, fun l _ => (y l).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

private theorem free_homogeneous_submodule (ι B : Type*) [CommRing B] (n : ℕ) :
    Module.Free B (homogeneousSubmodule ι B n) :=
  Module.Free.of_equiv ((AddMonoidAlgebra.supportedEquivFinsupp _).symm.trans
    (LinearEquiv.ofEq _ _ (homogeneousSubmodule_eq_finsupp_supported ι B n).symm))

private theorem free_finite_conditional_homogeneous_submodule (ι B : Type*) [Finite ι] [CommRing B] (P : Prop) [Decidable P]
    (n : ℕ) :
    Module.Free B (if P then homogeneousSubmodule ι B n else ⊥ : Submodule B _) ∧
      Module.Finite B (if P then homogeneousSubmodule ι B n else ⊥ : Submodule B _) := by
  by_cases hP : P
  · rw [ite_eq_left hP]
    exact ⟨free_homogeneous_submodule ι B n,
      Module.Finite.iff_fg.2 (homogeneousSubmodule_fg ι B n)⟩
  · rw [ite_eq_right hP]
    exact ⟨inferInstance, inferInstance⟩

theorem finite_ring_property : projective_polynomial_property := by
  intro ι B _ _ C j d
  have h l := free_finite_conditional_homogeneous_submodule ι B (0 ≤ d - C.twist j l) (d - C.twist j l).toNat
  have _ l := (h l).1
  have _ l := (h l).2
  exact ⟨Module.Free.of_equiv (pi_submodule_equiv _).symm, Module.Finite.equiv (pi_submodule_equiv _).symm⟩

end w_arith.AbelianHeights_1.curve_open_pair_data
