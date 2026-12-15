import P.PolynomialSizeBounds_M30886
import P.RationalCoordinatesOfBihomogeneous_M56355

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial NumberField w_arith.V w_arith.exists_symplectic_action_with_shift.cartier_image_condition translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.height_bound_with_error
open w_arith.V.EffectiveForm_1 (Bounded_1)

theorem bounded_rational_substitution (exists_bihomogeneous_coordinates : number_field_extension_condition_5) (cancel : model_lifting_polynomial_condition) {G : ℕ → ℕ}
    (bound : EffectiveForm_1.FiniteIndexData.number_field_polynomial_condition_26 G) {γ α β : Type} (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) {g B : ℕ} (hden : Bounded_1 g den) (hB : 1 ≤ B) {F : Type}
        [Field F]
    [NumberField F] {ρ J : ℝ} {c : γ → 𝓞 F} {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ} {M : 𝓞 F}
    (hP : IntegralCoordinateHeightBounds den num g B ρ J c z τ M) (h_lt_505 : 0 < ρ) (hρ : ρ ≤ 1 / 2) :
    1 ≤ J ∧ 1 ≤ ρ * J ∧ lie_hom_of_commutator (eval_nested_mv_polynomial c (z ∘ Sum.inl) den) ≤ G g * ((g + 1) * J) ∧
      ∃ a : 𝓞 F, lie_hom_of_commutator a ≤ J + 2 ∧ J ≤ log_residue_norm (1 + a * eval_nested_mv_polynomial c (z ∘ Sum.inl) den) ∧
        lie_hom_of_commutator (1 + a * eval_nested_mv_polynomial c (z ∘ Sum.inl) den) ≤ (G g * (g + 1) + 4) * J := by
  obtain ⟨hfE, special_linear⟩ := exists_bihomogeneous_coordinates F
  have hl := w_arith.V.is_adapted_family.number_field_polynomial_bound_holds_6 F
  have h_le_4689 : 1 ≤ logarithmic_field_height F := hfE ▸ (special_linear 1).1
  have h_le_4063 : logarithmic_field_height F ≤ ρ * J := by rw [← hfE]; exact ((special_linear 1).2.2 B hB).trans hP.local_log_height
  have h_loc_16021 : 0 < J := pos_of_mul_pos_right (by linarith) h_lt_505.le
  have h_le_3078 : ρ * J ≤ J / 2 := by nlinarith
  have h_le_2506 : 1 ≤ ρ * J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h_le_5412 : J ≤ (g + 1) * J := by nlinarith
  have h_loc_14347 : (g : ℝ) * J ≤ (g + 1) * J := by nlinarith
  have h_le_3096 : lie_hom_of_commutator (eval_nested_mv_polynomial c (z ∘ Sum.inl) den) ≤ G g * ((g + 1) * J) :=
    ((bound γ α den g hden).2 F c ((g + 1) * J) (hJ1.trans h_le_5412)
      (fun j => (hP.small j).trans (by linarith))).2 (z ∘ Sum.inl) fun l =>
        ((hP.size (.inl l)).1.trans
          (mul_le_mul_of_nonneg_right (hP.size (.inl l)).2 h_loc_16021.le)).trans h_loc_14347
  refine ⟨hJ1, h_le_2506, h_le_3096, ?_⟩
  obtain ⟨a, ha, hU⟩ := cancel F (eval_nested_mv_polynomial c (z ∘ Sum.inl) den) (J + 1) hP.det_den_ne_zero (by linarith)
  refine ⟨a, by linarith, by linarith, ?_⟩
  have h1 := (hl.2 1 (a * eval_nested_mv_polynomial c (z ∘ Sum.inl) den)).2.1
  rw [w_arith.Variants_1.height_bound_with_error.ModelLiftingPrinciples.ArithmeticPolynomials_11.commutator_height_one w_arith.V.is_adapted_family.number_field_polynomial_bound_holds_6,
    max_eq_right (hl.2 _ 0).2.2.2.1] at h1
  have h2 := (hl.2 a (eval_nested_mv_polynomial c (z ∘ Sum.inl) den)).1
  have h4 : ((G g : ℝ) * (g + 1) + 4) * J = G g * ((g + 1) * J) + 4 * J := by ring
  linarith

end w_arith.FixedDegree_1
