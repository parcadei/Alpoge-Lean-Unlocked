import P.ModularBasisMatrixCondition_M55909

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.CMFieldProperties_1.PrimeResidueField
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.Pri_101 Ari_102.Pri_101.prime_power_bound_condition w_arith.AllDegreesForm_1 MetricCone

theorem prime_residue_criterion_9 : prime_residue_condition_94 := by
  intro h_arg_12104 local_galois_condition h_loc_19247 h_loc_667 h_arg_7763 p _ _ W n ζ ξ κ l ι _ _ dep E s hp h_linIndep_45 hC hE
  have hj : ∀ β : PolynomialElimination_2.RelationTerm dep, transform_germ_unique dep β < n := fun β => lt_of_lt_of_le β.2 (h_linIndep_45 β.1.1)
  obtain ⟨b, hb⟩ := hC.action (transform_germ_unique dep) hj E hE
  let d : ModularDivisibilityData ζ κ (transform_germ_unique dep) E := ⟨hC.exact, hj, hE, b⟩
  choose c₁ hc₁ using fun β : PolynomialElimination_2.RelationTerm dep => h_arg_12104 p (b.X β) (b.eta_100 β) hp
  let exists_ring_maps_with_nilpotent_images : (ι → witt_vector_ring p) → ι → witt_vector_ring p := fun y i => (WittVector.frobenius)^[dep i - 1] (y i)
  choose c₂ hc₂ using fun q : PolynomialElimination_2.RelationTerm dep × s => hb q.1 (exists_ring_maps_with_nilpotent_images q.2.1 q.1.1.1)
  obtain ⟨C, h_loc_3918⟩ := (Set.finite_range (Sum.elim c₁ c₂)).bddAbove
  have hK₁ : ∀ β, c₁ β ≤ ⌈C⌉₊ := fun β => (h_loc_3918 ⟨Sum.inl β, rfl⟩).trans (Nat.le_ceil C)
  have hK₂ : ∀ q, c₂ q ≤ ⌈C⌉₊ := fun q => (h_loc_3918 ⟨Sum.inr q, rfl⟩).trans (Nat.le_ceil C)
  refine ⟨d, Fintype.card (PolynomialElimination_2.RelationTerm dep) * ⌈C⌉₊, ?_⟩
  filter_upwards [eventually_all.2 hc₁, eventually_all.2 hc₂] with D h_le_6526 h_loc_679
  choose u hu using h_le_6526
  let u' : ∀ β, WittUnitExpansion (d.ranked_value_space_of_polynomial_relations β) D (⌈C⌉₊ : ℕ) := fun β => (u β).mono (hK₁ β)
  obtain ⟨w, hw⟩ := local_galois_condition p W n ζ κ (transform_germ_unique dep) E d D ⌈C⌉₊ u'
  refine ⟨w, fun y hy x hx T a => ?_⟩
  have hsplit := h_loc_667 p W n ζ ξ κ dep E (exists_ring_maps_with_nilpotent_images y) hj hC.exists_nonsingular_derivative_matrix hE (h_loc_19247 p dep (exists_ring_maps_with_nilpotent_images y))
  have h_loc_2611 : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) D
  have ht : ∀ β, MatrixNormScaling ((u' β).U (x β)).1 (d.ranked_value_space_of_polynomial_relations β 0).up
      (ξ E (witt_coordinate_row β (exists_ring_maps_with_nilpotent_images y β.1.1)) (Pi.single ((), ⟨β.1.2, hj β⟩) 1)) ((⌈C⌉₊ : ℕ) / (p : ℝ) ^ D) := by
    intro β
    have hn := (square_bounds_iff_scaling.1 (h_loc_679 ⟨β, y, hy⟩ (x β) (hx β))).1
    rw [← hu β (x β)] at hn
    exact hn.mono (div_le_div_of_nonneg_right (hK₂ _) h_loc_2611.le)
  have h_cont_63 := h_arg_7763 p W n ζ κ (transform_germ_unique dep) E d D _ u' x _ (witt_relation_value_1 ξ E (exists_ring_maps_with_nilpotent_images y)) _ hsplit.1 hsplit.2 ht T
  have hcard : (T.card : ℝ) * ((⌈C⌉₊ : ℕ) / (p : ℝ) ^ D) ≤
      ((Fintype.card (PolynomialElimination_2.RelationTerm dep) * ⌈C⌉₊ : ℕ) : ℝ) / (p : ℝ) ^ D := by
    rw [Nat.cast_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_univ T)) (by positivity)
  have key := h_cont_63.mono hcard a
  rw [hw x]
  simp only [weighted_residue_subobject, mul_one]
  exact key

end w_arith.AllDegreesForm_1.CMFieldProperties_1.PrimeResidueField
