module

public import P.OriginMemUnitCone_M53035
public import P.ContinuousMatrixPairing_M09626

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
namespace ThetaMeasureMatrices
open int_102 int_102.Sub

variable {ρ : Type} [Fintype ρ] [DecidableEq ρ] {n : ℕ}

def exists_bounded_rational_witness (x : ρ → configuration_space prime_measure_index) (b : ρ → ℝ) (v : Matrix ρ (Fin n) ℤ) (ξ ϑ : ℝ) :
    DerivationEmbeddingInvariance prime_measure_index ρ (ρ ⊕ Fin n) :=
  ⟨Matrix.fromCols 1 v, Sum.elim (fun j => (x j).eval_weighted_homogeneous_scale ξ) fun _ => configuration_space.exists_bounded_local_ideal_expansion, eventually_uniform_galois_estimate n b ξ ϑ⟩

def prime_measure_scale (t : ℝ) : ℝ≥0 := ⟨Real.exp t, (Real.exp_pos t).le⟩

theorem real_exponential_ne_zero (t : ℝ) : prime_measure_scale t ≠ 0 := NNReal.coe_ne_zero.1 (Real.exp_pos t).ne'

private theorem rel_inf_le_1 {T : Closed_1} {ι : Type} [Fintype ι] (A B C : T.Sub ι) :
    T.rel (A ⊓ C) (B ⊓ C) ≤ T.rel A B := by
  refine le_of_eq_of_le (T.toRelativeSubmoduleMeasure.rel_eq_of_inf_eq ?_) (T.toRelativeSubmoduleMeasure.rel_monotone_left inf_le_left B)
  rw [inf_comm B C, ← inf_assoc, inf_right_idem]

private theorem rel_factorization_eq {T : Closed_1} {ι : Type} [Fintype ι] (φ : ℝ) (A B : T.Sub ι) :
    T.rel (T.exists_group_factorization φ A) (T.exists_group_factorization φ B) = T.rel A (T.exists_group_factorization φ B) := by
  rw [Closed_1.exists_group_factorization, sup_comm]
  exact T.toRelativeSubmoduleMeasure.rel_sup_left_of_le (le_sup_right : _ ≤ B ⊔ _) A
variable {Z : Full_1} {x : ρ → configuration_space prime_measure_index} (hx : ∀ j, (x j).EventualResidueModel) {b : ρ → ℝ} {v : Matrix ρ (Fin n) ℤ}
  {S : ℕ → Z.M.Sub ρ} (h : ColumnJoinFiltration (fun j => Z.F (x j)) b v S) {ϑ : ℝ} (theta_pos_1 : 0 < ϑ)

omit [Fintype ρ] in
include hx in
theorem normalized_gap_basis_of_exp (t : ℝ) : (exists_bounded_rational_witness x b v (Real.exp t) ϑ).theta_value_entry_nonvanishing configuration_space.EventualResidueModel := by
  refine ⟨?_, integer_matrix_condition_from_cols_one v⟩
  rintro (j | i)
  · exact eventual_residue_model_closure.scale (hx j) (Real.exp_pos t)
  · exact eventual_residue_model_closure.zero
omit [Fintype ρ] in
include hx in
theorem map_exp_coordinates (t : ℝ) :
    (fun i => Z.F ((exists_bounded_rational_witness x b v (Real.exp t) ϑ).x i)) = extend_coordinates_2 n (fun j => Z.F (x j)) (prime_measure_scale t) := by
  funext i
  rcases i with j | i
  · exact Z.rep.weighted_scale_eval eventual_residue_model_closure Z.model (hx j) (real_exponential_ne_zero t)
  · exact Z.rep.zero
section Local
variable {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.Local_1 ℓ)

def local_subspace_measure (D : Z.Local_1 ℓ) (v : Matrix ρ (Fin n) ℤ) (S : ℕ → Z.M.Sub ρ) (ϑ : ℝ) : ℝ≥0∞ :=
  ∑ i : Fin n, D.R.T.rel (D.prime_measure_data_1.disjoint_average_norm_dist_bounds (S (i + 1)))
    (D.R.T.exists_group_factorization ϑ (D.prime_measure_data_1.disjoint_average_norm_dist_bounds (S i) ⊔ homogeneous_gradient_estimate (fun j => v j i) D.R.T.o))

def local_profile_weight (D : Z.Local_1 ℓ) (x : ρ → configuration_space prime_measure_index) (b : ρ → ℝ) (φ t : ℝ) : ℝ≥0∞ :=
  ∑ j, D.R.T.rel (D.R.configuration_filtration_piece (x j) (b j) t) (D.R.T.exists_group_factorization φ (D.R.difference_eq_sum_self_pairings (x j) (b j)))

omit [DecidableEq ρ] in
include hx hℓ in
theorem error_term_tendsto_zero (φ : ℝ) : Tendsto (local_profile_weight D x b φ) atTop (𝓝 0) := by
  unfold local_profile_weight
  have hj := tendsto_finset_sum Finset.univ fun j _ =>
    (Closed_1.relative_measure_tendsto_zero (fun t => (D.R.T.C Unit).inf_mem origin_mem_unit_cone_1
      (D.R.T.iterate_mem_ratio_closure _ _ (D.R.mem _ (eventual_residue_model_closure.scale (hx j) (Real.exp_pos t)))))
      (D.R.antitone_configuration_filtration eventual_residue_model_closure (Z.model.dominated_functional_of_prime hℓ).exists_bihomogeneous_coordinates (Z.residue_model_of_closed_configuration hℓ D.R)
        (hx j) (b j))).2 φ
  rw [Finset.sum_const_zero] at hj
  exact hj
omit [DecidableEq ρ] in
theorem gradient_sup_estimate : Tendsto (local_subspace_measure D v S) atTop
    (𝓝 (∑ i : Fin n, D.R.T.rel (D.prime_measure_data_1.disjoint_average_norm_dist_bounds (S (i + 1)))
    (D.prime_measure_data_1.disjoint_average_norm_dist_bounds (S i) ⊔ homogeneous_gradient_estimate (fun j => v j i) D.R.T.o))) := by
  unfold local_subspace_measure
  refine tendsto_finset_sum _ fun i _ => ?_
  refine (Closed_1.tendsto_relation_of_factorizations (D.prime_measure_data_1.pure _).1.1 ((D.R.T.C ρ).sup_mem (D.prime_measure_data_1.pure _).1.1
    (gradient_mem_of_mem _ origin_mem_unit_cone_1))).congr fun φ => rel_factorization_eq φ _ _
include hx h in
theorem prime_measure_intersection_bound (theta_pos_1 : 0 ≤ ϑ) (t : ℝ) :
    D.R.T.rel ((is_unit_of_specialized_block_matrix (exists_bounded_rational_witness x b v (Real.exp t) ϑ).v fun i =>
        D.R.T.exists_uniform_valuation_bound_of_is_algebraic (-(exists_bounded_rational_witness x b v (Real.exp t) ϑ).β i)
        (D.R.U ((exists_bounded_rational_witness x b v (Real.exp t) ϑ).x i))) ⊓ D.R.T.o.pow ρ)
      (low (D.prime_measure_data_1.disjoint_average_norm_dist_bounds (S 0)) (fun i : Fin n => homogeneous_gradient_estimate (fun j => v j i) D.R.T.o) ϑ) ≤
        local_profile_weight D x b (ϑ * (n + 1)) t := by
  have ho : D.R.T.o ∈ D.R.T.C Unit := origin_mem_unit_cone_1
  set A₁ := is_unit_of_specialized_block_matrix (1 : Matrix ρ ρ ℤ) fun j =>
    D.R.T.exists_uniform_valuation_bound_of_is_algebraic (Real.exp t * b j) (D.R.U ((x j).eval_weighted_homogeneous_scale (Real.exp t))) with hA₁
  set A₂ := is_unit_of_specialized_block_matrix v fun i : Fin n => D.R.T.exists_uniform_valuation_bound_of_is_algebraic (ϑ * ((i : ℕ) + 1)) D.R.T.o with hA₂
  set L := low (D.prime_measure_data_1.disjoint_average_norm_dist_bounds (S 0)) (fun i : Fin n => homogeneous_gradient_estimate (fun j => v j i) D.R.T.o) ϑ
  have h_le_103 : A₂ ≤ D.R.T.o.pow ρ := witt_lift_of_coordinate_congruence fun i => (gradient_le_pow _ _).trans
    ((Closed_1.transform_pow _ ho).symm.le.trans (D.R.T.ackermann_iterate_bound _ (by positivity) _ Closed_1.origin_mem_unit_cone_1))
  have h_le_2038 : A₂ ≤ L := witt_lift_of_coordinate_congruence fun i => by
    rw [← gradient_estimate_of_mem_span _ _ ho]
    exact le_sup_of_le_left (le_sup_of_le_right (Finset.le_sup_of_le (Finset.mem_univ i) le_rfl))
  calc _ = D.R.T.rel ((A₁ ⊔ A₂) ⊓ D.R.T.o.pow ρ) L := by
        congr 2
        refine (block_specialization_sup _ _ _).trans ?_
        simp only [hA₁, hA₂, exists_bounded_rational_witness, eventually_uniform_galois_estimate, Sum.elim_inl, Sum.elim_inr, neg_neg, D.R.U_zero]
    _ ≤ D.R.T.rel (A₁ ⊓ D.R.T.o.pow ρ) L + D.R.T.rel A₂ L :=
        (D.R.T.toRelativeSubmoduleMeasure.rel_monotone_left (le_of_eq (by
          rw [sup_comm A₁ A₂, sup_inf_assoc_of_le A₁ h_le_103, sup_comm])) _).trans
          (relative_join_le_add _ _ _ _)
    _ = D.R.T.rel (is_unit_of_specialized_block_matrix 1 fun j => D.R.configuration_filtration_piece (x j) (b j) t) L := by
        rw [D.R.T.ree_100 h_le_2038, add_zero, hA₁, identity_block_inf_pow]
        rfl
    _ ≤ _ := (submodule_gradient_estimate _ _ _ _).trans (Finset.sum_le_sum fun j _ => by
        refine (D.R.T.toRelativeSubmoduleMeasure.rel_antitone_right_1 _ ?_).trans
          ((D.R.T.toRelativeSubmoduleMeasure.relation_map_eq_join_kernel _ _ _).trans_le
            (D.R.T.toRelativeSubmoduleMeasure.rel_antitone_right_1 _ le_sup_left))
        rw [Closed_1.exists_group_factorization, int_102.Sub.subspace_correspondence_map_sup]
        refine sup_le (le_sup_of_le_left (le_sup_of_le_left ?_)) (le_sup_of_le_right ?_)
        · rw [← D.step_bound_eq_pairing _ _ (hx j)]
          refine (gradient_norm_comparison D.prime_measure_data_1 (fun j' => (1 : Matrix ρ ρ ℤ) j' j) _).trans
            (D.prime_measure_data_1.disjoint_average_norm_dist_bounds.monotone ?_)
          rw [h.zero]
          simpa [Matrix.one_apply] using
            gradient_estimate_le_matrix_bound (1 : Matrix ρ ρ ℚ) (fun j => (Z.F (x j)).step (b j)) j
        · rw [Closed_1.pow_unit_1, Closed_1.transform_pow _ ho]
          exact gradient_le_pow _ _)
include hx h theta_pos_1 hℓ in
theorem measure_le_main_term_add_error (t : ℝ) : local_subspace_measure D v S ϑ ≤
    ENNReal.ofReal (Z.J (exists_bounded_rational_witness x b v (Real.exp t) ϑ) - Z.Δ ℓ (exists_bounded_rational_witness x b v (Real.exp t) ϑ)) +
      local_profile_weight D x b (ϑ * (n + 1)) t := by
  have hs : (exists_bounded_rational_witness x b v (Real.exp t) ϑ).theta_value_entry_nonvanishing configuration_space.EventualResidueModel := normalized_gap_basis_of_exp hx t
  obtain ⟨B, height_linear_forms_le, hB⟩ := exists_submodule_of_normalized_gap_basis hℓ D hs
  rw [map_exp_coordinates hx t] at height_linear_forms_le
  have h_loc_16210 : ∀ k, D.R.T.PrincipalPartBasis (D.prime_measure_data_1.disjoint_average_norm_dist_bounds (S k)) := fun k => (D.prime_measure_data_1.pure _).1
  have h_loc_17346 : ∀ i : Fin n, homogeneous_gradient_estimate (fun j => v j i) D.R.T.o ≤ D.prime_measure_data_1.disjoint_average_norm_dist_bounds (S (i + 1)) := fun i => by
    rw [← pow_unit_1 D.R.T.o, ← D.prime_measure_data_1.image_top_eq_power Z.rep.mass]
    exact (gradient_norm_comparison D.prime_measure_data_1 _ _).trans (D.prime_measure_data_1.disjoint_average_norm_dist_bounds.monotone (h.extrapolation_le_uniform_bound i))
  have hB' : ∀ k ≤ n, D.R.T.exists_uniform_valuation_bound_of_is_algebraic (ϑ * k) (D.prime_measure_data_1.disjoint_average_norm_dist_bounds (S k)) ≤ B ⊓ D.R.T.o.pow ρ := fun k hk => by
    have hk₀ : (0 : ℝ) ≤ ϑ * k := by positivity
    refine le_inf ?_ ((D.R.T.ackermann_iterate_bound _ hk₀ _ (h_loc_16210 k).1).trans (h_loc_16210 k).2.1)
    have hk₁ := height_linear_forms_le (-(ϑ * k))
    rw [neg_neg] at hk₁
    refine le_trans ((Closed_1.transform_le_transform_iff _ (h_loc_16210 k).1 (D.prime_measure_data_1.pure _).1.1).2
      (D.prime_measure_data_1.disjoint_average_norm_dist_bounds.monotone (h.subobject_le_theta_of_threshold_bound (real_exponential_ne_zero t) theta_pos_1 hk le_rfl))) hk₁
  have hle := filtered_submodule_estimate h_loc_16210 (fun i k hik hk => D.prime_measure_data_1.disjoint_average_norm_dist_bounds.monotone (h.mono hik hk))
    (fun _ => gradient_mem_of_mem _ origin_mem_unit_cone_1) h_loc_17346 theta_pos_1.le hB'
  exact hle.trans ((D.R.T.toRelativeSubmoduleMeasure.rel_triangle_1 _ _ _).trans
    (add_le_add ((rel_inf_le_1 _ _ _).trans hB.le) (prime_measure_intersection_bound (D := D) hx h theta_pos_1.le t)))
end Local

include hx h theta_pos_1 in
theorem step_family_multiplier_bound (D : ∀ ℓ : Nat.Primes, Z.Local_1 ℓ) (P : Finset Nat.Primes) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ w ∈ shifted_matrix_set (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) fun k =>
      Sum.elim (fun j => Fin_101.eta_100 ((Z.F (x j)).step (b j)))
        (fun i : Fin n => Fin_101.eta_100 (S (i + 1)) - Fin_101.eta_100 (S i)) k + ε,
      ∑ ℓ ∈ P, ENNReal.ofReal (Real.log ℓ) * local_subspace_measure (D ℓ) v S ϑ ≤
        ENNReal.ofReal (int_real_matrix_pairing (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w) + ENNReal.ofReal ε := by
  have hε₂ : 0 < ε / 2 := half_pos hε
  have h_le_7084 := (tendsto_order.1 (tendsto_finset_sum P fun ℓ _ => ENNReal.Tendsto.const_mul
    (a := .ofReal (Real.log ℓ)) (error_term_tendsto_zero (D := D ℓ) (b := b) hx ℓ.2 (ϑ * (n + 1)))
      (Or.inr ENNReal.ofReal_ne_top))).2
      (ENNReal.ofReal (ε / 2)) (by simpa using hε₂)
  obtain ⟨t, ht₁, ht₂⟩ := (h_le_7084.and (Filter.eventually_all.2 fun j => (tendsto_order.1
    (step_measure_tendsto_of_exp_shift (Z.F (x j)) (b j) (c := ϑ * n + 1) (by positivity))).2 _
      (lt_add_of_pos_right _ hε))).exists
  set s := exists_bounded_rational_witness x b v (Real.exp t) ϑ
  have hs : s.theta_value_entry_nonvanishing configuration_space.EventualResidueModel := normalized_gap_basis_of_exp hx t
  obtain ⟨sh, w, h_loc_20222, hw, h_loc_3226⟩ := Z.model.prime_family_compatible_of_local.star s hs (P.map (.subtype _))
    (fun _ hℓ => (Finset.mem_map.1 hℓ).elim fun p hp => hp.2 ▸ p.2) (ε / 2) hε₂
  have h_loc_20991 : ∀ β', differentiable_at_jacobian_det (Matrix.fromCols 1 v) (extend_coordinates_2 n (fun j => Z.F (x j)) (prime_measure_scale t))
      (eventually_uniform_galois_estimate n b (prime_measure_scale t) ϑ) + ∑ i, sh i * (β' i - eventually_uniform_galois_estimate n b (prime_measure_scale t) ϑ i) ≤
        differentiable_at_jacobian_det (Matrix.fromCols 1 v) (extend_coordinates_2 n (fun j => Z.F (x j)) (prime_measure_scale t)) β' := fun β' => by
    have e := h_loc_20222 β'
    dsimp only at e
    rw [jacobian_eq_det hs, jacobian_eq_det (s := s.reweight_theta_relations β') hs] at e
    rw [← map_exp_coordinates hx t]
    exact e
  refine ⟨w, stochastic_mem_of_support_le hw fun k => ?_, ?_⟩
  · rcases k with j | i
    · exact (h.coordinate_measure_le_shifted_step (real_exponential_ne_zero t) theta_pos_1 Z.rep.mass h_loc_20991 j).trans (ht₂ j).le
    · exact (h.successive_measure_difference_bound (real_exponential_ne_zero t) theta_pos_1 Z.rep.mass h_loc_20991 i).trans (le_add_of_nonneg_right hε.le)
  calc _ ≤ ENNReal.ofReal (∑ ℓ ∈ P, Real.log ℓ * (Z.J s - Z.Δ ℓ s)) +
        ∑ ℓ ∈ P, ENNReal.ofReal (Real.log ℓ) * local_profile_weight (D ℓ) x b (ϑ * (n + 1)) t := by
        rw [ENNReal.ofReal_sum_of_nonneg fun (ℓ : Nat.Primes) _ => mul_nonneg
          (Real.log_natCast_nonneg _) (sub_nonneg.2 (Z.model.prime_family_compatible_of_local.le ℓ ℓ.2 _ hs)),
          ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun ℓ _ => ?_
        rw [ENNReal.ofReal_mul (Real.log_natCast_nonneg _), ← mul_add]
        gcongr
        exact measure_le_main_term_add_error (D := D ℓ) hx h theta_pos_1 ℓ.2 t
    _ ≤ ENNReal.ofReal (int_real_matrix_pairing _ w + ε / 2) +
        ENNReal.ofReal (ε / 2) := add_le_add (ENNReal.ofReal_le_ofReal
          ((Finset.sum_map P (.subtype _) fun ℓ : ℕ => Real.log ℓ * (Z.J s - Z.Δ ℓ s)).symm.trans_le
            h_loc_3226)) ht₁.le
    _ ≤ _ := by
        refine (add_le_add ENNReal.ofReal_add_le le_rfl).trans_eq ?_
        rw [add_assoc, ← ENNReal.ofReal_add hε₂.le hε₂.le, add_halves]
        rfl
end ThetaMeasureMatrices
end Ari_102
