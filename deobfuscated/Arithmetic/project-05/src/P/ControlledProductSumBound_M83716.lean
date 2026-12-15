import P.MeasureBoundOfPrimeDecomposition_M57609

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.PrimeSumEstimates
open Ari_102 Ari_102.Fin_101
open Ari_102.Pri_101 (BoundedLatticePairs)
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound)
open Ari_102.Pri_101.PolynomialElimination_2 (RelationTerm)

section IntegralPolynomialModules
variable {L : Type} [CompleteValuedLattice L]

private theorem controlled_product_sum_bound (a a' b b' : L) :
    Con_101.is_term_conditional_prod (a ⊔ b) (a' ⊔ b') ≤ Con_101.is_term_conditional_prod a a' + Con_101.is_term_conditional_prod b b' := by
  have h := Con_101.join_contraction b b' a'
  rw [sup_comm b, sup_comm b'] at h
  linarith [Con_101.symm_rel_triangle (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), Con_101.join_contraction a a' b]

private theorem controlled_product_pair_estimate (a a' b b' : L) :
    Con_101.is_term_conditional_prod (a ⊓ b) (a' ⊓ b') ≤ Con_101.is_term_conditional_prod a a' + Con_101.is_term_conditional_prod b b' := by
  have h := Con_101.controlled_product_inf_le_1 b b' a'
  rw [inf_comm b, inf_comm b'] at h
  linarith [Con_101.symm_rel_triangle (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), Con_101.controlled_product_inf_le_1 a a' b]

private theorem controlled_product_eq_relation {a b : L} (h : b ≤ a) : Con_101.is_term_conditional_prod a b = Con_101.rel a b := by
  rw [Con_101.derivation_correction_formula, Con_101.ree_100 h, add_zero]

end IntegralPolynomialModules

theorem polynomial_measure_estimate_3 : polynomial_measure_approximation := by
  intro _ len nonproportional_of_distinct_unit_residues mab_100 p _ ι _ _ dep n a e σ S K hK
  obtain ⟨hK0, h_loc_4432, -⟩ := nonproportional_of_distinct_unit_residues p ι dep n a e σ S
  have hb : (1 : ℝ) ≤ Fintype.card (RelationTerm dep) := by exact_mod_cast S.sizes.blocks
  have hσ : 0 < σ := by
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast S.sizes.order
    have ha : (3 : ℝ) ≤ a := S.sizes.tail.1
    have he : 0 < e := S.sizes.field_tower_derivation_property_of_uniformity.1
    refine lt_of_lt_of_le ?_ S.sizes.fil_101
    have : (0 : ℝ) < Fintype.card (RelationTerm dep) := by linarith
    have : (0 : ℝ) < n := by linarith
    have : (0 : ℝ) < a := by linarith
    positivity
  set P := idempotent_glue_mul (Fintype.card (RelationTerm dep)) n a e σ
  set b : ℝ := (Fintype.card (RelationTerm dep) : ℝ)
  set η : ℝ := 1 / (4 * σ)
  set e₀ : ℝ := (18 / 5 * b + 3 / 4) / σ
  have hη : 0 ≤ η := by positivity
  have he₀ : 0 ≤ e₀ := by positivity
  have h_le_7776 : ∀ induced_specialization OrthogonalMatrixSplitting, S.X.Pol_101 P ≤ induced_specialization → S.X.Pol_101 P ≤ OrthogonalMatrixSplitting → induced_specialization ≤ S.X.M P → OrthogonalMatrixSplitting ≤ S.X.M P →
      Con_101.rel (S.Z.L.lift (induced_specialization ⊔ OrthogonalMatrixSplitting)) (S.Z.L.lift induced_specialization ⊔ S.Z.L.lift OrthogonalMatrixSplitting) ≤ 2 * η :=
    fun induced_specialization OrthogonalMatrixSplitting hx hy h_loc_19113 h_mem_436 =>
    ((len p (RelationTerm dep) _ S.Ω S.Z.N _ η _ S.X.toTranslatedThresholdFamily P S.Z.G (relation_multiplicity_div_pow p) S.Z.L induced_specialization OrthogonalMatrixSplitting h_loc_19113).1
      (hK0.trans hx) (hK0.trans hy) h_mem_436).2
  have key : ∀ x : BoundedLatticePairs (SevenIndexConstraint ι (ι → ℤ)), x.box_parametrization_principle BoundedAdjointLattice →
      (S.X.Pol_101 P ≤ x.eval (thr_101 S.X.toTranslatedThresholdFamily P) ∧ x.eval (thr_101 S.X.toTranslatedThresholdFamily P) ≤ S.X.M P) ∧
      x.eval S.Z.lifted_constraint_subspace ≤ S.Z.L.lift (x.eval (thr_101 S.X.toTranslatedThresholdFamily P)) ∧
      Con_101.is_term_conditional_prod (S.Z.L.lift (x.eval (thr_101 S.X.toTranslatedThresholdFamily P))) (x.eval S.Z.lifted_constraint_subspace) + 2 * η ≤
        (e₀ + 2 * η) * matrix_list_prod_bound x := by
    intro x hx
    induction x with
    | atom l =>
      have hl : S.X.Pol_101 P ≤ thr_101 S.X.toTranslatedThresholdFamily P l ∧ thr_101 S.X.toTranslatedThresholdFamily P l ≤ S.X.M P := by
        cases l <;> exact ⟨le_sup_right, sup_le inf_le_left h_loc_4432⟩
      refine ⟨hl, ?_⟩
      cases l with
      | t z T θ =>
        obtain ⟨hle, hrel⟩ := mab_100 p ι dep n a e σ S z T θ hx
        refine ⟨hle, ?_⟩
        simp only [BoundedLatticePairs.eval, matrix_list_prod_bound, Nat.cast_one, mul_one]
        rw [controlled_product_eq_relation hle]
        linarith
      | c ω γ =>
        refine ⟨le_rfl, ?_⟩
        simp only [BoundedLatticePairs.eval, matrix_list_prod_bound, Nat.cast_one, mul_one]
        rw [show S.Z.lifted_constraint_subspace (.c ω γ) = S.Z.L.lift (thr_101 S.X.toTranslatedThresholdFamily P (.c ω γ)) from rfl,
          controlled_product_eq_relation le_rfl, Con_101.ree_100 le_rfl]
        linarith
    | sup x y ihx ihy =>
      obtain ⟨⟨h_loc_6777, h_loc_19113⟩, h_le_8669, has_deriv_at_linear_exp_action⟩ := ihx hx.1
      obtain ⟨⟨h_loc_22481, h_mem_436⟩, h_loc_12911, exists_gl_of_dyadic_inverse⟩ := ihy hx.2
      have hmono : S.Z.L.lift (x.eval (thr_101 S.X.toTranslatedThresholdFamily P)) ⊔
          S.Z.L.lift (y.eval (thr_101 S.X.toTranslatedThresholdFamily P)) ≤
          S.Z.L.lift (x.eval (thr_101 S.X.toTranslatedThresholdFamily P) ⊔ y.eval (thr_101 S.X.toTranslatedThresholdFamily P)) :=
        sup_le (S.Z.L.mono le_sup_left) (S.Z.L.mono le_sup_right)
      refine ⟨⟨h_loc_6777.trans le_sup_left, sup_le h_loc_19113 h_mem_436⟩, (sup_le_sup h_le_8669 h_loc_12911).trans hmono, ?_⟩
      have h₁ := h_le_7776 _ _ h_loc_6777 h_loc_22481 h_loc_19113 h_mem_436
      rw [← controlled_product_eq_relation hmono] at h₁
      have h₂ := controlled_product_sum_bound (S.Z.L.lift (x.eval (thr_101 S.X.toTranslatedThresholdFamily P))) (x.eval S.Z.lifted_constraint_subspace)
        (S.Z.L.lift (y.eval (thr_101 S.X.toTranslatedThresholdFamily P))) (y.eval S.Z.lifted_constraint_subspace)
      have h₃ := Con_101.symm_rel_triangle
        (S.Z.L.lift (x.eval (thr_101 S.X.toTranslatedThresholdFamily P) ⊔ y.eval (thr_101 S.X.toTranslatedThresholdFamily P)))
        (S.Z.L.lift (x.eval (thr_101 S.X.toTranslatedThresholdFamily P)) ⊔ S.Z.L.lift (y.eval (thr_101 S.X.toTranslatedThresholdFamily P)))
        (x.eval S.Z.lifted_constraint_subspace ⊔ y.eval S.Z.lifted_constraint_subspace)
      simp only [BoundedLatticePairs.eval, matrix_list_prod_bound, Nat.cast_add]
      linarith
    | inf x y ihx ihy =>
      obtain ⟨⟨h_loc_6777, h_loc_19113⟩, h_le_8669, has_deriv_at_linear_exp_action⟩ := ihx hx.1
      obtain ⟨⟨h_loc_22481, h_mem_436⟩, h_loc_12911, exists_gl_of_dyadic_inverse⟩ := ihy hx.2
      have hinf := S.Z.L.lift_inf (x.eval (thr_101 S.X.toTranslatedThresholdFamily P)) (y.eval (thr_101 S.X.toTranslatedThresholdFamily P))
        (hK0.trans h_loc_22481)
      refine ⟨⟨le_inf h_loc_6777 h_loc_22481, inf_le_left.trans h_loc_19113⟩, ?_, ?_⟩
      · simp only [BoundedLatticePairs.eval]
        rw [hinf]
        exact inf_le_inf h_le_8669 h_loc_12911
      · have h₂ := controlled_product_pair_estimate (S.Z.L.lift (x.eval (thr_101 S.X.toTranslatedThresholdFamily P))) (x.eval S.Z.lifted_constraint_subspace)
          (S.Z.L.lift (y.eval (thr_101 S.X.toTranslatedThresholdFamily P))) (y.eval S.Z.lifted_constraint_subspace)
        simp only [BoundedLatticePairs.eval, matrix_list_prod_bound, Nat.cast_add]
        rw [hinf]
        linarith
  obtain ⟨hmem, hle, hd⟩ := key K hK
  refine ⟨hmem, hle, ?_⟩
  have hw : (e₀ + 2 * η) * matrix_list_prod_bound K ≤ matrix_list_prod_bound K * (5 * b / σ) := by
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h : (18 / 5 * b + 3 / 4) / σ + 2 * (1 / (4 * σ)) = (18 / 5 * b + 5 / 4) / σ := by
      field_simp
      ring
    simp only [e₀, η]
    rw [h]
    exact (div_le_div_iff_of_pos_right hσ).2 (by linarith)
  rw [← controlled_product_eq_relation hle]
  linarith

end w_arith.PrimeSumEstimates
