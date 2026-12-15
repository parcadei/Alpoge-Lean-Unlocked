import P.DegreeGrowthBound_M10391
import P.IntLogEqLogAbs_M79108

section

noncomputable section
namespace ExplicitBounds_1.PolynomialGrowthBounds
open w_arith w_arith.Roth_1 MvPolynomial

theorem lift_binary_equation_height {d k Q : ℕ} {J : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hF :
    F.IsHomogeneous d)
    (hdk : d ≤ k) (hk : 1 ≤ k) (hL : 1 ≤ CompatibleTorsionAction F) (hQ : (Q : ℝ) * Real.log (CompatibleTorsionAction F) ≤ J) (j : Unit) :
    has_negligible_height k Q J (lift_binary_equation F j) := by
  refine ⟨?_, fun a => ?_⟩
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_X]
      exact hk
    · exact (totalDegree_rename_le _ _).trans (hF.totalDegree_le.trans hdk)
  · have h1 := PolynomialSubstitution_21.Liouville.integer_height_le_log hL
      (PolynomialSubstitution_21.Liouville.abs_lift_coeff_le_torsion_weight F hL a j)
    have h2 : (Q : ℝ) * derivation_finset_prod ((lift_binary_equation F j).coeff a) ≤ Q * Real.log (CompatibleTorsionAction F) :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    linarith

theorem eval_graph_lift_zero (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) (j : Unit) : eval (graph_coordinates F x y) (lift_binary_equation F j)
    = 0 := by
  simp only [lift_binary_equation, map_sub, eval_X, eval_rename]
  have bounded_integral_weighted_coeff : (graph_coordinates F x y ∘ Fin.castSucc : Fin 2 → ℤ) = ![x, y] := by
    funext i
    fin_cases i <;> rfl
  rw [bounded_integral_weighted_coeff]
  exact sub_self _

theorem initial_or_shifted_pair_negligible_height {k Q : ℕ} {J : ℝ} (hk : 1 ≤ k) (blo_104 : 0 ≤ J) (j : ℕ) (f : Fin 2) :
    has_negligible_height k Q J (initial_or_shifted_pair j f) := by
  have key : ∀ P : MvPolynomial (Fin 3) ℤ, P.totalDegree ≤ 1 → (∀ a, |P.coeff a| ≤ 1) → has_negligible_height k Q J P
      :=
    fun P hP hc => ⟨hP.trans hk, fun a => by
      rw [PolynomialSubstitution_21.Liouville.integer_derivation_eq_zero (hc a), mul_zero]
      exact blo_104⟩
  have hX : ∀ i : Fin 3, has_negligible_height k Q J (X i) := fun i =>
    key _ (totalDegree_X i).le fun a => by
      rw [coeff_X']
      split_ifs <;> simp
  have h1 : has_negligible_height k Q J (1 : MvPolynomial (Fin 3) ℤ) :=
    key _ (by rw [totalDegree_one]; omega) fun a => by
      rw [coeff_one]
      split_ifs <;> simp
  rcases j with _ | j <;> fin_cases f
  · exact hX 1
  · exact h1
  · exact hX 0
  · exact hX 1

theorem eval_initial_pair (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) (f : Fin 2) :
    eval (graph_coordinates F x y) (initial_or_shifted_pair 0 f) = ![y, 1] f := by
  fin_cases f <;> simp [initial_or_shifted_pair, graph_coordinates]

theorem eval_shifted_pair (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) (j : ℕ) (f : Fin 2) :
    eval (graph_coordinates F x y) (initial_or_shifted_pair (j + 1) f) = ![x, y] f := by
  fin_cases f <;> simp [initial_or_shifted_pair, graph_coordinates]

end ExplicitBounds_1.PolynomialGrowthBounds
