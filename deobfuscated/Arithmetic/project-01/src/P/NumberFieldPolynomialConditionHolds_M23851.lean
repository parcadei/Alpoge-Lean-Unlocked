import P.RadicalMapMaximalIdealOfReducedFibers_M20961

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField Module w_arith.RelativeForm_1
open AbcStatement_1 (ht)

theorem number_field_polynomial_condition_holds_3 : arithmetic_polynomial_coefficient_condition := by
  intro product_index_transfer F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_loc_14065, -, -, -, -, hK, -, -, ht₀⟩ := hP
  have h_loc_8965 : ∀ κ, κ.valuation_weight_bound d.W → ∀ τ, ch.shape (ch.cls κ τ) = κ :=
    fun κ hκ τ => (hC.2.1 κ hκ τ).1
  have hsum := product_index_transfer F (Fin s ⊕ Fin r) φ d.K d.D d.W d.x d.J d.u d.infinite_place_bounds_1 d.κ₁ S ch.shape
    (d.infinite_place_label_1 ch) (d.finite_place_index ch) ch.l₁ e d.t h_loc_14065.ne_zero hK
    (fun w => h_loc_8965 _ (hK.2.1 w).1 _) (fun w => h_loc_8965 _ (hK.2.2.1 w).1 _)
  have blo_104 : d.J ≤ (d.t : ℝ) * ht (d.x ch.l₁) := by
    rw [ht₀]; exact hC.2.2.2
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  calc finrank ℚ F * d.J ≤ finrank ℚ F * ((d.t : ℝ) * ht (d.x ch.l₁)) :=
        mul_le_mul_of_nonneg_left blo_104 hd
    _ = finrank ℚ F * d.t * ht (d.x ch.l₁) := by ring
    _ ≤ _ := hsum

end w_arith.FixedDegree_1
