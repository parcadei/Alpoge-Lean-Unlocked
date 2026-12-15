import P.ModelLiftingPrinciples_M71590
import P.EffectiveFormBoundMono_M83746

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Cone
open AbcStatement_1 MvPolynomial NumberField w_arith.V w_arith.V.EffectiveForm_1 residue_model_polynomial_vector_condition w_arith.NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition

variable {n r : ℕ}

abbrev Mie_100.unit_torsion_decomposition (X : Mie_100 n) (x : Fin (r + 1) → X.K) (h₀ : x 0 = 1) (hx : ∀ b, x b ≠ 0) (top : gen x = ⊤) : Pair where
  K := X.K
  M := r
  x := x
  x_zero := h₀
  x_ne := hx
  integral_comparison_eq := top
  n := n
  aev_100 := X.D
  r := 1
  g _ := 1
  deg _ := 0
  homogeneous _ := isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

section
variable {X : Mie_100 n} {x : Fin (r + 1) → X.K} (h₀ : x 0 = 1) (hx : ∀ b, x b ≠ 0) (top : gen x = ⊤) {T : Fin n → Fin (r + 1)}

theorem Mie_100.unit_decomposition_admissible (hT : x ∘ T = X.τ) {s : ℕ} (h : X.Inv_100 s x) :
    height_index_condition s (X.unit_torsion_decomposition x h₀ hx top) T ∧ GeometricAuxiliaryHypotheses.admissible_multi_index (X.unit_torsion_decomposition x h₀ hx top) T := by
  refine ⟨⟨h.1, hT ▸ X.basis.1, fun b => hT ▸ h.2 b, fun _ => ⟨by simp, ?_⟩⟩, fun i j => ?_⟩
  · simpa [MvPolynomial.support_one] using Nat.one_le_two_pow
  · simpa [← hT, @eq_comm _ i j] using X.dual j i

theorem Mie_100.jacobian_eq_derivation_height (u : Fin n → X.K) : (X.unit_torsion_decomposition x h₀ hx top).der_117 u = derivation_height X.D u :=
  (Matrix.det_transpose _).symm
end

theorem linear_le_window_iterate {G : ℕ → ℕ} (hG : Num_100 G) (s : ℕ) : 2 * s + 2 ≤ G^[2] s := by
  have h₁ : s + 2 ≤ G^[1] s := hG.add_two_le_majorant_1 s
  have h₂ : s + 2 + (s + 2) ≤ G^[2] s := hG.lev_100 h₁ h₁
  omega

theorem absolute_height_condition_26.witt_level_evaluation (present : absolute_height_condition_26) (X : Mie_100 n) {s : ℕ} (hs : polynomial_direction_condition_1 s X.τ) :
    ∃ (r : ℕ) (x : Fin (r + 1) → X.K) (T : Fin n → Fin (r + 1)), x 0 = 1 ∧ (∀ b, x b ≠ 0) ∧ gen x = ⊤ ∧ x ∘ T = X.τ ∧
      X.Inv_100 (2 * s + 2) x := by
  obtain ⟨d, y, T, inj, zero, one, top, hT, hy⟩ := (present n X).2 s hs
  have ne : ∀ i, T i ≠ 0 := fun i h => X.basis.1.ne_zero i (by rw [← hT]; simp [h, zero])
  refine ⟨d, y ∘ Fin.succ, fun i => (T i).pred (ne i), one, fun b h => Fin.succ_ne_zero b (inj (h.trans zero.symm)),
    top_unique (top.ge.trans (IntermediateField.adjoin_le_iff.2 ?_)), ?_, (Nat.le_succ _).trans hy.1, fun b => hy.2 _⟩
  · rintro _ ⟨a, rfl⟩
    refine Fin.cases ?_ (fun b => IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩) a
    rw [zero]
    exact zero_mem _
  · ext i
    simp [← hT]

section
variable {K E ι : Type} [Field K] [Field E] [NumberField E] (w : Place_1 E)

theorem algebraic_root_basis_bound : MonotoneChainCompleteness.Place_1.norm w = w.norm := funext fun _ => by cases w <;> rfl

theorem log_residue_norm_eq_log_abs_norm : MonotoneChainCompleteness.Place_1.log_residue_norm w = w.log_residue_norm := by cases w <;> rfl

theorem dist_term_neg_sq (N : ℕ+) : MonotoneChainCompleteness.Place_1.bound w N = w.bound N := by
  rw [MonotoneChainCompleteness.Place_1.bound, Place_1.bound, algebraic_root_basis_bound]

theorem local_height_eq (u : ι → E) : MonotoneChainCompleteness.local_height_1 w u = w.local_height_1 u := by
  rw [MonotoneChainCompleteness.local_height_1, Place_1.local_height_1, algebraic_root_basis_bound, log_residue_norm_eq_log_abs_norm]

omit [NumberField E] in
theorem transfer_of_surjective_reindexing (z : AbsoluteValueExtensionPoint K E) : (⟨z.A, z.φ⟩ : FieldValuedPoint K E).val = z.val := rfl

theorem factorial_growth_bound_eq : MonotoneChainCompleteness.counting_profile_condition_factorial = counting_profile_condition_factorial := rfl
end

theorem absolute_value_extension_laws_of_completeness (h : MonotoneChainCompleteness.AbsoluteValueExtensionLaws) : AbsoluteValueExtensionLaws := fun F _ _ => by
  simpa only [algebraic_root_basis_bound, log_residue_norm_eq_log_abs_norm, dist_term_neg_sq] using h F

end w_arith.PolynomialLinearAlgebra_1.Cone
