import P.NumberFieldCoordinateConditions_M62711
set_option autoImplicit false

noncomputable section
open Matrix

namespace CanonicalHeights_1.P.MatrixGrowthBounds

theorem ten_mul_le_factorial_tower (t : ℕ) (h : 10 ≤ t) : 10 * t ≤ (t ^ t ^ t ^ t ^ t).factorial := by
  have h0 : 0 < t := by omega
  have h1 : 2 ≤ t ^ t ^ t ^ t := le_trans (by omega) (Nat.le_self_pow (pow_pos h0 _).ne' t)
  calc 10 * t ≤ t * t := Nat.mul_le_mul_right t h
    _ = t ^ 2 := (pow_two t).symm
    _ ≤ t ^ t ^ t ^ t ^ t := Nat.pow_le_pow_right h0 h1
    _ ≤ _ := Nat.self_le_factorial _

variable {ι κ : Type}

theorem auxiliary_bound_of_tangent_identity {x : ι → Q} (h : x ≠ 0) (e : ℕ) : compare_compatible_matrix_images e x ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  intro h0
  have h1 : ∏ _s : Fin e, x i = 0 := congrFun h0 fun _ => i
  exact Finset.prod_ne_zero_iff.2 (fun _ _ => hi) h1

theorem product_model_ne_zero {x : ι → Q} {y : κ → Q} (hx : x ≠ 0) (hy : y ≠ 0) : exists_ring_model_of_product_independence x y ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
  intro h0
  have h1 : x i * y j = 0 := congrFun h0 (i, j)
  exact mul_ne_zero hi hj h1

theorem right_coordinate_ne_zero {x y : ι → Q} (h : HomogeneousEliminationData x y) (hy : y ≠ 0) : x ≠ 0 := by
  obtain ⟨c, hc, rfl⟩ := h
  exact smul_ne_zero hc hy

theorem homogeneous_coordinate_smul (e : ℕ) (c : Q) (x : ι → Q) : compare_compatible_matrix_images e (c • x) = c ^ e • compare_compatible_matrix_images e x := by
  funext w
  simp [compare_compatible_matrix_images, Finset.prod_mul_distrib]

def homogeneous_span_bound_of_nullstellensatz (L : AdicLiftingConditions ι) : Matrix (ι × ι) (Fin 4 → ι) Q :=
  Matrix.of fun p w => L p ((Fin.appendEquiv (α := ι) 2 2).symm w)

theorem compare_matrix_images_append (y : ι → Q) (u : (Fin 2 → ι) × (Fin 2 → ι)) :
    compare_compatible_matrix_images 4 y (Fin.appendEquiv (α := ι) 2 2 u) = exists_ring_model_of_product_independence (compare_compatible_matrix_images 2 y) (compare_compatible_matrix_images 2 y) u := by
  have h := Fin.prod_univ_add (a := 2) (b := 2) fun s => y (Fin.append u.1 u.2 s)
  simp only [Fin.append_left, Fin.append_right] at h
  exact h

theorem parameter_pair_mul_iff [Fintype ι] (L : AdicLiftingConditions ι) (y : ι → Q) : homogeneous_span_bound_of_nullstellensatz L *ᵥ compare_compatible_matrix_images 4 y = exists_computable_theta_level L y y := by
  funext p
  show ∑ w : Fin (2 + 2) → ι, L p ((Fin.appendEquiv (α := ι) 2 2).symm w) * compare_compatible_matrix_images 4 y w =
    ∑ u, L p u * exists_ring_model_of_product_independence (compare_compatible_matrix_images 2 y) (compare_compatible_matrix_images 2 y) u
  symm
  refine Fintype.sum_equiv (Fin.appendEquiv (α := ι) 2 2) _ _ fun u => ?_
  rw [Equiv.symm_apply_apply, compare_matrix_images_append]

theorem exists_quartic_duplication_matrix (canonical_height_bound : uniform_height_difference_bound) (hk : siegel_uniformization_of_galois_compatibility) (eta_100 : number_field_absolute_value_bound_1) (number_field_evaluation_estimate : eval_zero_set_volume_zero) (period_lattice_transform : valuation_family_scalar_condition) {T : Type} [Fintype ι] [AddCommGroup T]
    {R β : ℕ} (x : T → ι → Q) (L : AdicLiftingConditions ι) (G : Matrix (Fin β → ι) (Fin β → ι) Q)
    (hR : Fintype.card ι + β + 5 ≤ R) (eventually_one_le_weighted_norm_sq : HomogeneousAdditionLaw x L) (cut : ∀ y ≠ 0, G *ᵥ compare_compatible_matrix_images β y = 0 ↔ ∃ a, HomogeneousEliminationData y (x a)) :
    admissible_support_index (ht ∘ x) ∧ ∀ a, ht (x a) ≤ exists_ring_realization_of_stabilizer (ht ∘ x) a + exists_ring_maps_with_nilpotent_images 3 R * (ht (co L G) + 1) := by
  have h_ne_zero_618 : ∀ a b, exists_computable_theta_level L (x a) (x b) ≠ 0 := fun a b => right_coordinate_ne_zero (eventually_one_le_weighted_norm_sq.add a b) (product_model_ne_zero (eventually_one_le_weighted_norm_sq.ne _) (eventually_one_le_weighted_norm_sq.ne _))
  have h_loc_11455 : ∀ a b, ht (exists_computable_theta_level L (x a) (x b)) = ht (x (a + b)) + ht (x (a - b)) := fun a b =>
    ((hk (ι × ι) ι (exists_computable_theta_level L (x a) (x b)) (x a)).2.1 _ (eventually_one_le_weighted_norm_sq.add a b)).trans
      ((hk ι ι (x (a + b)) (x (a - b))).2.2.2.1 (eventually_one_le_weighted_norm_sq.ne _) (eventually_one_le_weighted_norm_sq.ne _))
  have hH : 0 ≤ ht (co L G) := (hk _ ι (co L G) 0).1
  have hL : ht (fun p : (ι × ι) × ((Fin 2 → ι) × (Fin 2 → ι)) => L p.1 p.2) ≤ ht (co L G) :=
    (hk _ _ (co L G) (fun p : (ι × ι) × ((Fin 2 → ι) × (Fin 2 → ι)) => L p.1 p.2)).2.2.2.2.2.1 fun p =>
      Or.inr ⟨some (Sum.inl p), 1, IsOfFinOrder.one, (one_mul _).symm⟩
  have hF : ht (co (homogeneous_span_bound_of_nullstellensatz L) G) ≤ ht (co L G) :=
    (hk _ _ (co L G) (co (homogeneous_span_bound_of_nullstellensatz L) G)).2.2.2.2.2.1 fun p => Or.inr (by
      rcases p with _ | p | p
      · exact ⟨none, 1, IsOfFinOrder.one, (one_mul _).symm⟩
      · exact ⟨some (Sum.inl (p.1, (Fin.appendEquiv (α := ι) 2 2).symm p.2)), 1, IsOfFinOrder.one, (one_mul _).symm⟩
      · exact ⟨some (Sum.inr p), 1, IsOfFinOrder.one, (one_mul _).symm⟩)
  have height_pair_one : R + 65536 ≤ exists_ring_maps_with_nilpotent_images 2 R := canonical_height_bound.2.1 2 R
  have height_affine_pair_le : 10 * exists_ring_maps_with_nilpotent_images 2 R ≤ exists_ring_maps_with_nilpotent_images 3 R :=
    (ten_mul_le_factorial_tower (exists_ring_maps_with_nilpotent_images 2 R) (le_trans (by omega) height_pair_one)).trans (canonical_height_bound.2.2.1 2 R (exists_ring_maps_with_nilpotent_images 2 R) le_rfl)
  obtain ⟨Δ, hΔ, -, wed_100⟩ := number_field_evaluation_estimate ι (ι × ι) (Fin β → ι) R 4 β (homogeneous_span_bound_of_nullstellensatz L) G (by omega) (by
    intro y h1 h2
    by_contra hy
    obtain ⟨a, c, hc, rfl⟩ := (cut y hy).1 h1
    rw [homogeneous_coordinate_smul, Matrix.mulVec_smul, parameter_pair_mul_iff] at h2
    exact smul_ne_zero (pow_ne_zero 4 hc) (h_ne_zero_618 a a) h2)
  have co_mul_vec_eq_map_of_real_mul_vec : co (homogeneous_span_bound_of_nullstellensatz L) G ≠ 0 := fun h => one_ne_zero (congrFun h none)
  have hei_109 : ∀ a, (4 : ℕ) * ht (x a) ≤ Real.log (exists_ring_maps_with_nilpotent_images 2 R : ℕ) + (exists_ring_maps_with_nilpotent_images 2 R : ℕ) * ht (co (homogeneous_span_bound_of_nullstellensatz L) G) +
      ht (homogeneous_span_bound_of_nullstellensatz L *ᵥ compare_compatible_matrix_images 4 (x a)) := fun a =>
    eta_100 _ _ _ (x a) (co (homogeneous_span_bound_of_nullstellensatz L) G) (homogeneous_span_bound_of_nullstellensatz L *ᵥ compare_compatible_matrix_images 4 (x a)) Δ 4 (exists_ring_maps_with_nilpotent_images 2 R) (exists_ring_maps_with_nilpotent_images 2 R) hΔ co_mul_vec_eq_map_of_real_mul_vec
      (by rw [parameter_pair_mul_iff]; exact h_ne_zero_618 a a) (lt_of_lt_of_le (by omega) height_pair_one) fun v =>
        (wed_100 v).2 (x a) (eventually_one_le_weighted_norm_sq.ne a) ((cut (x a) (eventually_one_le_weighted_norm_sq.ne a)).2 ⟨a, 1, one_ne_zero, (one_smul _ _).symm⟩)
  have height_linear_forms_le : ∀ a b, ht (exists_computable_theta_level L (x a) (x b)) ≤ ht (co L G) + (2 * ht (x a) + 2 * ht (x b)) + 4 * (R : ℝ) := by
    intro a b
    have h1 := (hk _ (ι × ι) (exists_ring_model_of_product_independence (compare_compatible_matrix_images 2 (x a)) (compare_compatible_matrix_images 2 (x b))) 0).2.2.2.2.2.2.2 L
    have h2 := (hk _ _ (compare_compatible_matrix_images 2 (x a)) (compare_compatible_matrix_images 2 (x b))).2.2.2.1 (auxiliary_bound_of_tangent_identity (eventually_one_le_weighted_norm_sq.ne a) 2) (auxiliary_bound_of_tangent_identity (eventually_one_le_weighted_norm_sq.ne b) 2)
    have h3 := (hk ι ι (x a) 0).2.2.2.2.1 2
    have h4 := (hk ι ι (x b) 0).2.2.2.2.1 2
    have h5 : Real.log (Fintype.card ((Fin 2 → ι) × (Fin 2 → ι)) : ℕ) ≤ 4 * (R : ℝ) := by
      have abv_100 : Fintype.card ((Fin 2 → ι) × (Fin 2 → ι)) = Fintype.card ι ^ 4 := by
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
        ring
      have h7 : (Fintype.card ι : ℝ) ≤ R := by exact_mod_cast (by omega : Fintype.card ι ≤ R)
      have h_loc_9582 := Real.log_le_self (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
      rw [abv_100, Nat.cast_pow, Real.log_pow]
      push_cast
      linarith
    rw [h2, h3, h4] at h1
    push_cast at h1
    have h_loc_102 : ht (exists_computable_theta_level L (x a) (x b)) = ht (L *ᵥ exists_ring_model_of_product_independence (compare_compatible_matrix_images 2 (x a)) (compare_compatible_matrix_images 2 (x b))) := rfl
    linarith
  generalize exists_ring_maps_with_nilpotent_images 3 R = matrix_submodule_bound_combined at height_affine_pair_le ⊢
  generalize exists_ring_maps_with_nilpotent_images 2 R = t at height_pair_one height_affine_pair_le hei_109
  have h_loc_14677 : (R : ℝ) + 65536 ≤ t := by exact_mod_cast height_pair_one
  have h_loc_15249 : 10 * (t : ℝ) ≤ matrix_submodule_bound_combined := by exact_mod_cast height_affine_pair_le
  have hlo_118 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have exh_100 := Real.log_le_self (Nat.cast_nonneg (α := ℝ) t)
  have htF : (t : ℝ) * ht (co (homogeneous_span_bound_of_nullstellensatz L) G) ≤ t * ht (co L G) := mul_le_mul_of_nonneg_left hF (Nat.cast_nonneg t)
  have h_le_1525 : ht (co L G) ≤ (t : ℝ) * ht (co L G) := le_mul_of_one_le_left hH (by linarith)
  have h_loc_14246 : 10 * (t : ℝ) * (ht (co L G) + 1) ≤ matrix_submodule_bound_combined * (ht (co L G) + 1) :=
    mul_le_mul_of_nonneg_right h_loc_15249 (by linarith)
  generalize ht (co L G) = H at hH height_linear_forms_le htF h_le_1525 h_loc_14246 ⊢
  have hA : ∀ a b, ht (x (a + b)) + ht (x (a - b)) ≤ 2 * ht (x a) + 2 * ht (x b) + 4 * (t * H + t) := by
    intro a b
    have h1 := height_linear_forms_le a b
    rw [h_loc_11455] at h1
    linarith
  have hB0 : ∀ a, 4 * ht (x a) ≤ (t * H + t) + ht (x (a + a)) + ht (x 0) := by
    intro a
    have h1 := hei_109 a
    rw [parameter_pair_mul_iff, h_loc_11455, sub_self] at h1
    push_cast at h1
    linarith
  have h_loc_19828 : 2 * ht (x 0) ≤ t * H + t := by
    have h1 := hB0 0
    rw [add_zero] at h1
    linarith
  have hB : ∀ a b, 2 * ht (x a) + 2 * ht (x b) ≤ ht (x (a + b)) + ht (x (a - b)) + 4 * (t * H + t) := by
    intro a b
    have h1 := hA (a + b) (a - b)
    have e1 : a + b + (a - b) = a + a := by abel
    have e2 : a + b - (a - b) = b + b := by abel
    rw [e1, e2] at h1
    have h2 := hB0 a
    have h3 := hB0 b
    linarith
  have hneg : ∀ a b : T, a + -b = a - b ∧ a - -b = a + b := fun a b => ⟨by abel, by abel⟩
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := period_lattice_transform T (ht ∘ x) (4 * (t * H + t)) (fun a => (hk ι ι (x a) 0).1) (by
    intro a b
    have h1 := hA a b
    have h2 := hB a b
    have h3 := hA a (-b)
    have h4 := hB a (-b)
    rw [(hneg a b).1, (hneg a b).2] at h3 h4
    simp only [Function.comp_apply]
    rw [abs_le]
    constructor <;> linarith)
  refine ⟨bracket_quadratic_form_le, fun a => ?_⟩
  have h1 := (abs_le.1 (definable_formula_exists_arrays a)).2
  simp only [Function.comp_apply] at h1
  have h2 := hB 0 a
  have h3 := hA 0 (-a)
  rw [(hneg 0 a).1, (hneg 0 a).2] at h3
  linarith

end CanonicalHeights_1.P.MatrixGrowthBounds

theorem CanonicalHeights_1.P.height_estimate_of_valuation_family (canonical_height_bound : CanonicalHeights_1.uniform_height_difference_bound) (hk : CanonicalHeights_1.siegel_uniformization_of_galois_compatibility) (eta_100 : CanonicalHeights_1.number_field_absolute_value_bound_1) (number_field_evaluation_estimate : CanonicalHeights_1.eval_zero_set_volume_zero) (period_lattice_transform : CanonicalHeights_1.valuation_family_scalar_condition) : CanonicalHeights_1.height_bound_by_coordinate_with_error := by
  intro ι T D _ _ _ k R β x ξ τ m L G e
  exact CanonicalHeights_1.P.MatrixGrowthBounds.exists_quartic_duplication_matrix canonical_height_bound hk eta_100 number_field_evaluation_estimate period_lattice_transform x L G m.le.1 e.mem_of_coordinate_extension e.cut
