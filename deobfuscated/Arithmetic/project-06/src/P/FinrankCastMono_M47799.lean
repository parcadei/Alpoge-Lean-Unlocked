import P.WeightFiltrationSubmoduleInclusion_M42997

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.DifferentialHypotheses
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField ConstantTuple_1
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)

namespace number_field_coefficient_condition_7

section lin
variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]

theorem finrank_sup_add_finrank_inf (U U' : Submodule K W) :
    (Module.finrank K ↥(U ⊔ U') : ℝ) + Module.finrank K ↥(U ⊓ U') =
      Module.finrank K U + Module.finrank K U' := by
  exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq U U'

theorem finrank_cast_mono {U U' : Submodule K W} (h : U ≤ U') :
    (Module.finrank K U : ℝ) ≤ Module.finrank K U' := by
  exact_mod_cast Submodule.finrank_mono h

theorem subspace_distance_nonneg_1 (A B : Submodule K W) : 0 ≤ subspace_distance_3 A B := by
  have := finrank_cast_mono (le_sup_right : B ≤ A ⊔ B)
  unfold Ari_102.Pri_101.subspace_distance_3; linarith

theorem subspace_distance_le_finrank_1 (A B : Submodule K W) : subspace_distance_3 A B ≤ Module.finrank K W := by
  have h1 : (Module.finrank K ↥(A ⊔ B) : ℝ) ≤ Module.finrank K W := by
    exact_mod_cast Submodule.finrank_le (A ⊔ B)
  have h2 : (0 : ℝ) ≤ Module.finrank K B := Nat.cast_nonneg _
  unfold Ari_102.Pri_101.subspace_distance_3; linarith

omit [FiniteDimensional K W] in
theorem subspace_distance_eq_zero_of_le {A B : Submodule K W} (h : A ≤ B) : subspace_distance_3 A B = 0 := by
  unfold Ari_102.Pri_101.subspace_distance_3; rw [sup_eq_right.2 h, sub_self]

theorem subspace_distance_triangle (A B C : Submodule K W) : subspace_distance_3 A C ≤ subspace_distance_3 A B + subspace_distance_3 B C := by
  have h1 := finrank_sup_add_finrank_inf (A ⊔ B) (B ⊔ C)
  have h2 : (Module.finrank K ↥(A ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊔ (B ⊔ C)) :=
    finrank_cast_mono (sup_le (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_right))
  have h3 : (Module.finrank K B : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊓ (B ⊔ C)) :=
    finrank_cast_mono (le_inf le_sup_right le_sup_left)
  unfold Ari_102.Pri_101.subspace_distance_3; linarith

theorem subspace_distance_inf_le (A B C : Submodule K W) : subspace_distance_3 A (B ⊓ C) ≤ subspace_distance_3 A B + subspace_distance_3 A C := by
  have h1 := finrank_sup_add_finrank_inf (A ⊔ B) (A ⊔ C)
  have h2 := finrank_sup_add_finrank_inf B C
  have h3 : (Module.finrank K ↥(B ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊔ (A ⊔ C)) :=
    finrank_cast_mono (sup_le (le_sup_right.trans le_sup_left) (le_sup_right.trans le_sup_right))
  have h4 : (Module.finrank K ↥(A ⊔ (B ⊓ C)) : ℝ) ≤ Module.finrank K ↥((A ⊔ B) ⊓ (A ⊔ C)) :=
    finrank_cast_mono (sup_le (le_inf le_sup_left le_sup_left)
      (le_inf (inf_le_left.trans le_sup_right) (inf_le_right.trans le_sup_right)))
  unfold Ari_102.Pri_101.subspace_distance_3; linarith

theorem subspace_distance_sup_le_1 (A A' C : Submodule K W) : subspace_distance_3 (A ⊔ A') C ≤ subspace_distance_3 A C + subspace_distance_3 A' C := by
  have h1 := finrank_sup_add_finrank_inf (A ⊔ C) (A' ⊔ C)
  have h2 : (Module.finrank K ↥(A ⊔ A' ⊔ C) : ℝ) ≤ Module.finrank K ↥((A ⊔ C) ⊔ (A' ⊔ C)) :=
    finrank_cast_mono (sup_le (sup_le (le_sup_left.trans le_sup_left) (le_sup_left.trans le_sup_right))
      (le_sup_right.trans le_sup_left))
  have h3 : (Module.finrank K C : ℝ) ≤ Module.finrank K ↥((A ⊔ C) ⊓ (A' ⊔ C)) :=
    finrank_cast_mono (le_inf le_sup_right le_sup_right)
  unfold Ari_102.Pri_101.subspace_distance_3; linarith

theorem dual_annihilator_distance_eq_1 (A A' : Submodule K W) :
    subspace_distance_3 A.dualAnnihilator A'.dualAnnihilator =
      (Module.finrank K A' : ℝ) - Module.finrank K ↥(A ⊓ A') := by
  have e1 := Subspace.finrank_add_finrank_dualAnnihilator_eq (A ⊓ A')
  have e2 := Subspace.finrank_add_finrank_dualAnnihilator_eq A'
  have h_loc_19995 : (Module.finrank K ↥(A ⊓ A') : ℝ) + Module.finrank K ↥(A ⊓ A').dualAnnihilator =
      Module.finrank K W := by exact_mod_cast e1
  have h_loc_9570 : (Module.finrank K A' : ℝ) + Module.finrank K ↥A'.dualAnnihilator =
      Module.finrank K W := by exact_mod_cast e2
  unfold Ari_102.Pri_101.subspace_distance_3
  rw [← Subspace.dualAnnihilator_inf_eq]
  linarith

theorem div_le_add_div_of_le_add_1 {a b c d : ℝ} (h : a ≤ b + c) (hd : 0 ≤ d) : a / d ≤ b / d + c / d := by
  rw [← add_div]; gcongr

theorem div_le_one_of_nonneg {a d : ℝ} (h : a ≤ d) (hd : 0 ≤ d) : a / d ≤ 1 := by
  rcases hd.eq_or_lt with h0 | h0
  · rw [← h0, div_zero]; exact zero_le_one
  · exact (div_le_one h0).2 h
end lin

theorem constraint_submodule_eq_dual_annihilator {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → witt_vector_ring p) (x : BoundedLatticePairs (SevenIndexConstraint ι V)) :
    x.eval (constraint_submodule p dep N y) = (dual_lattice_submodule_1 p dep N y x).dualAnnihilator := by
  induction x with
  | atom a => cases a <;> rfl
  | sup x x' hx hx' =>
    show x.eval (constraint_submodule p dep N y) ⊔ x'.eval (constraint_submodule p dep N y) =
      (dual_lattice_submodule_1 p dep N y x ⊓ dual_lattice_submodule_1 p dep N y x').dualAnnihilator
    rw [hx, hx', Subspace.dualAnnihilator_inf_eq]
  | inf x x' hx hx' =>
    show x.eval (constraint_submodule p dep N y) ⊓ x'.eval (constraint_submodule p dep N y) =
      (dual_lattice_submodule_1 p dep N y x ⊔ dual_lattice_submodule_1 p dep N y x').dualAnnihilator
    rw [hx, hx', Submodule.dualAnnihilator_sup_eq]

end number_field_coefficient_condition_7

open number_field_coefficient_condition_7 in
theorem arithmetic_coefficient_condition_holds : number_field_coefficient_condition_7 := by
  intro ι V _ _ p _ dep N y x x' x''
  have hd : (0 : ℝ) ≤ Module.finrank (PrimeLocalAnalysis.padic_matrix_set_transform p) (height_parameter_space p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N) := Nat.cast_nonneg _
  have he : ∀ w : BoundedLatticePairs (SevenIndexConstraint ι V), w.eval (constraint_submodule p dep N y) = (dual_lattice_submodule_1 p dep N y w).dualAnnihilator :=
    constraint_submodule_eq_dual_annihilator p dep N y
  refine ⟨he x, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold lattice_pair_comparison lattice_pair_distance_1; rw [he, he, dual_annihilator_distance_eq_1]
  · exact div_nonneg (subspace_distance_nonneg_1 _ _) hd
  · exact div_le_one_of_nonneg (subspace_distance_le_finrank_1 _ _) hd
  · intro h
    unfold lattice_pair_comparison
    rw [he, he, subspace_distance_eq_zero_of_le (Submodule.dualAnnihilator_anti h), zero_div]
  · unfold lattice_pair_comparison; exact div_le_add_div_of_le_add_1 (subspace_distance_triangle _ _ _) hd
  · unfold lattice_pair_comparison
    exact div_le_add_div_of_le_add_1 (by
      show subspace_distance_3 _ (x'.eval (constraint_submodule p dep N y) ⊓ x''.eval (constraint_submodule p dep N y)) ≤ _
      exact subspace_distance_inf_le _ _ _) hd
  · unfold lattice_pair_comparison
    exact div_le_add_div_of_le_add_1 (by
      show subspace_distance_3 (x.eval (constraint_submodule p dep N y) ⊔ x'.eval (constraint_submodule p dep N y)) _ ≤ _
      exact subspace_distance_sup_le_1 _ _ _) hd

end w_arith.AllDegreesForm_1.DifferentialHypotheses
