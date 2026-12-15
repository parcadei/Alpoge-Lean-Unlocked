import P.NumberFieldCoordinateConditions_M62711
import P.TendstoOfFlatValuationTransfer_M45566
set_option autoImplicit false

open CanonicalHeights_1 Matrix in
theorem CanonicalHeights_1.P.canonical_height_bound_1 (canonical_height_bound : CanonicalHeights_1.uniform_height_difference_bound) (hk : CanonicalHeights_1.siegel_uniformization_of_galois_compatibility) (eta_100 : CanonicalHeights_1.number_field_absolute_value_bound_1) (number_field_evaluation_estimate : CanonicalHeights_1.eval_zero_set_volume_zero) : CanonicalHeights_1.norm_kernel_descent_scaling := by
  classical
  intro ι T D _ _ _ k R β x ξ τ M H ⟨u, r, F, G, hH, nz, hy⟩
  have c0 : 0 ≤ ht (co F G) := (hk _ _ (co F G) (co F G)).1
  refine ⟨c0.trans hH, fun m a => ?_⟩
  obtain ⟨Δ, h_ne_zero_33, -, hΔ⟩ := number_field_evaluation_estimate ι ι (Fin r) R 4 β F G (by have := M.le.1; omega) nz
  obtain ⟨o, n, t, n0, nR, h1, h2⟩ := M.tor.five_dimensional_bracket
  have l1 : n ≤ exists_ring_maps_with_nilpotent_images 2 R := nR.trans ((Nat.le_add_right _ _).trans (canonical_height_bound.2.1 2 R))
  have exists_square_decomposition_of_quartic : exists_ring_maps_with_nilpotent_images 2 R ≤ exists_ring_maps_with_nilpotent_images 3 R := canonical_height_bound.1 2 3 R R (by omega) le_rfl
  generalize exists_ring_maps_with_nilpotent_images 2 R = N at hΔ l1 exists_square_decomposition_of_quartic
  generalize exists_ring_maps_with_nilpotent_images 3 R = N' at exists_square_decomposition_of_quartic ⊢
  obtain ⟨l, hl⟩ : ∃ l, u (Pi.single o 1) l ≠ 0 := Function.ne_iff.1 ((LinearEquiv.map_ne_zero_iff u).2 fun e => by simpa using congrFun e o)
  have eq_zero_of_recursive_divisibility : co F G ≠ 0 := fun e => one_ne_zero (congrFun e none)
  refine complex_polynomial_family_condition.exists_exponential_counting_parameters n0 l1 exists_square_decomposition_of_quartic c0 hH (eta_100 _ _ _ _ (co F G) (co F G) (Δ * (n * u (Pi.single o 1) l) ^ 3) 3 N (n ^ 3 * N)
    (mul_ne_zero h_ne_zero_33 (pow_ne_zero 3 (mul_ne_zero (Nat.cast_ne_zero.2 n0.ne') hl))) eq_zero_of_recursive_divisibility eq_zero_of_recursive_divisibility (mul_pos (pow_pos n0 3) (n0.trans_le l1)) fun v => ?_)
  have m0 : ∀ {α : Type} (y : α → Q), 0 ≤ sum_sq_norm_inner_matrix_mul_vec_eq v y := fun y => Real.iSup_nonneg fun _ => v.nonneg _
  have wei_121 : ∀ C, 0 ≤ wt v C := fun C => by unfold wt; split_ifs <;> positivity
  have eventually_zero_of_wronskian_eq_zero : 0 ≤ wt v N * sum_sq_norm_inner_matrix_mul_vec_eq v (co F G) ^ N := mul_nonneg (wei_121 N) (pow_nonneg (m0 _) N)
  have shifted_commutator_sandwich_eq_zero := complex_polynomial_family_condition.mem_of_iterate_smul_relation (fun b => sum_sq_norm_inner_matrix_mul_vec_eq v (u (ξ b))) (v Δ) _ (fun _ => m0 _) (v.nonneg Δ) eventually_zero_of_wronskian_eq_zero
    (fun b => ((M.tor.fin b).image fun y => sum_sq_norm_inner_matrix_mul_vec_eq v (u y)).subset (by rintro _ ⟨j, rfl⟩; exact ⟨_, ⟨j, rfl⟩, rfl⟩)) fun b => by
      by_cases e : u (ξ b) = 0
      · have : sum_sq_norm_inner_matrix_mul_vec_eq v (u (ξ b)) = 0 := by rw [e]; simp [sum_sq_norm_inner_matrix_mul_vec_eq]
        show v Δ * sum_sq_norm_inner_matrix_mul_vec_eq v (u (ξ b)) ^ 4 ≤ _
        rw [this, zero_pow (by norm_num),     mul_zero]
        exact mul_nonneg eventually_zero_of_wronskian_eq_zero (m0 _)
      · have := (hΔ v).2 _ e (hy b).1
        rwa [(hy b).2] at this
  have tez_100 : wt v (n ^ 3 * N) = wt v n ^ 3 * wt v N := by unfold wt; split_ifs <;> simp
  have c1 : 1 ≤ sum_sq_norm_inner_matrix_mul_vec_eq v (co F G) := Finite.le_ciSup_of_le none (map_one v).ge
  have singleton_height_bound_iff : 0 ≤ wt v n ^ 3 * (wt v N * sum_sq_norm_inner_matrix_mul_vec_eq v (co F G) ^ N) := mul_nonneg (pow_nonneg (wei_121 n) 3) eventually_zero_of_wronskian_eq_zero
  rw [tez_100, mul_assoc (wt v n ^ 3)]
  refine le_trans (complex_polynomial_family_condition.generated_sup_and_bound v _ _ _ singleton_height_bound_iff fun p => ?_) (le_mul_of_one_le_right singleton_height_bound_iff c1)
  obtain ⟨b, h_loc_4676, h_loc_21639, e⟩ := h1 (a p.1) p.2
  obtain ⟨ζ, hζ, e1, e2⟩ := h2 b
  show _ * v (ξ (a p.1) p.2) ^ 3 ≤ _
  rw [e, map_mul v h_loc_4676, complex_polynomial_family_condition.coordinate_derivative_of_simple_root v h_loc_21639, one_mul]
  have := complex_polynomial_family_condition.tendsto_of_flat_valuation_transfer v n0 u o l (fun j => ξ (b + t j)) ζ (ξ b o) Δ _ hζ e1 e2 fun j => shifted_commutator_sandwich_eq_zero (b + t j)
  first | exact this | (unfold wt; convert this)
