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

def exists_bounded_rational_witness (x : ρ → configuration_space prime_measure_index) (b : ρ → ℝ) (v : Matrix ρ (Fin n) ℤ) (ξ ϑ : ℝ) : DerivationEmbeddingInvariance prime_measure_index ρ (ρ ⊕ Fin n) :=
  ⟨Matrix.fromCols 1 v, Sum.elim (fun j => (x j).eval_weighted_homogeneous_scale ξ) fun _ => configuration_space.exists_bounded_local_ideal_expansion, eventually_uniform_galois_estimate n b ξ ϑ⟩

def prime_measure_scale (t : ℝ) : ℝ≥0 := ⟨Real.exp t, (Real.exp_pos t).le⟩

theorem real_exponential_ne_zero (t : ℝ) : prime_measure_scale t ≠ 0 := NNReal.coe_ne_zero.1 (Real.exp_pos t).ne'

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
  have one : ∀ j, Tendsto (fun t => D.R.T.rel (D.R.configuration_filtration_piece (x j) (b j) t) (D.R.T.exists_group_factorization φ (D.R.difference_eq_sum_self_pairings (x j) (b j))))
      atTop (𝓝 0) := fun j =>
    (Closed_1.relative_measure_tendsto_zero (fun t => (D.R.T.C Unit).inf_mem origin_mem_unit_cone_1 (D.R.T.iterate_mem_ratio_closure _ _
      (D.R.T.matrix_card_le _ (D.R.first_component_mem_matrix_space (eventual_residue_model_closure.scale (hx j) (Real.exp_pos t))))))
      (D.R.antitone_configuration_filtration eventual_residue_model_closure (Z.model.dominated_functional_of_prime hℓ).exists_bihomogeneous_coordinates (Z.residue_model_of_closed_configuration hℓ D.R) (hx j) (b j))).2 φ
  have lim := tendsto_finsetSum Finset.univ fun j _ => one j
  rwa [Finset.sum_const_zero] at lim

omit [DecidableEq ρ] in
theorem gradient_sup_estimate : Tendsto (local_subspace_measure D v S) atTop (𝓝 (∑ i : Fin n, D.R.T.rel (D.prime_measure_data_1.disjoint_average_norm_dist_bounds (S (i + 1)))
    (D.prime_measure_data_1.disjoint_average_norm_dist_bounds (S i) ⊔ homogeneous_gradient_estimate (fun j => v j i) D.R.T.o))) := by
  refine tendsto_finsetSum _ fun i _ => ?_
  refine (Closed_1.tendsto_relation_of_factorizations (D.prime_measure_data_1.pure (S (i + 1))).1.1
    ((D.R.T.C ρ).sup_mem (D.prime_measure_data_1.pure (S i)).1.1 (gradient_mem_of_mem _ origin_mem_unit_cone_1))).congr fun φ => ?_
  rw [Closed_1.exists_group_factorization, sup_comm]
  exact D.R.T.toRelativeSubmoduleMeasure.rel_sup_left_of_le le_sup_right _

include hx h in
theorem prime_measure_intersection_bound (theta_pos_1 : 0 ≤ ϑ) (t : ℝ) :
    D.R.T.rel ((is_unit_of_specialized_block_matrix (exists_bounded_rational_witness x b v (Real.exp t) ϑ).v fun i => D.R.T.exists_uniform_valuation_bound_of_is_algebraic (-(exists_bounded_rational_witness x b v (Real.exp t) ϑ).β i)
        (D.R.U ((exists_bounded_rational_witness x b v (Real.exp t) ϑ).x i))) ⊓ D.R.T.o.pow ρ)
      (low (D.prime_measure_data_1.disjoint_average_norm_dist_bounds (S 0)) (fun i : Fin n => homogeneous_gradient_estimate (fun j => v j i) D.R.T.o) ϑ) ≤ local_profile_weight D x b (ϑ * (n + 1)) t := by
  set Y : D.R.T.Sub ρ := Finset.univ.sup fun i : Fin n =>
    D.R.T.exists_uniform_valuation_bound_of_is_algebraic (ϑ * ((i : ℕ) + 1)) (homogeneous_gradient_estimate (fun j => v j i) D.R.T.o) with hY
  have h_loc_9511 : Y ≤ D.R.T.o.pow ρ := Finset.sup_le fun i _ =>
    (D.R.T.ackermann_iterate_bound _ (by positivity) _ (gradient_mem_of_mem _ origin_mem_unit_cone_1)).trans (gradient_le_pow _ _)
  have e : (is_unit_of_specialized_block_matrix (exists_bounded_rational_witness x b v (Real.exp t) ϑ).v fun i => D.R.T.exists_uniform_valuation_bound_of_is_algebraic (-(exists_bounded_rational_witness x b v (Real.exp t) ϑ).β i)
      (D.R.U ((exists_bounded_rational_witness x b v (Real.exp t) ϑ).x i))) ⊓ D.R.T.o.pow ρ =
      Y ⊔ is_unit_of_specialized_block_matrix 1 fun j => D.R.configuration_filtration_piece (x j) (b j) t := by
    simp only [exists_bounded_rational_witness, block_specialization_sup, eventually_uniform_galois_estimate, Sum.elim_inl, Sum.elim_inr, neg_neg, D.R.U_zero]
    have split_variable_equiv : (is_unit_of_specialized_block_matrix v fun i : Fin n => D.R.T.exists_uniform_valuation_bound_of_is_algebraic (ϑ * ((i : ℕ) + 1)) D.R.T.o) = Y := by
      simp only [hY, gradient_estimate_of_mem_span _ _ origin_mem_unit_cone_1, is_unit_of_specialized_block_matrix]
    rw [split_variable_equiv, sup_comm, sup_inf_assoc_of_le _ h_loc_9511, identity_block_inf_pow]
    rfl
  have h_loc_5409 : Y ≤ low (D.prime_measure_data_1.disjoint_average_norm_dist_bounds (S 0)) (fun i : Fin n => homogeneous_gradient_estimate (fun j => v j i) D.R.T.o) ϑ :=
    le_sup_of_le_left le_sup_right
  rw [e, D.R.T.toRelativeSubmoduleMeasure.rel_sup_left_of_le h_loc_5409]
  refine (submodule_gradient_estimate _ _ _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine le_trans (D.R.T.toRelativeSubmoduleMeasure.rel_antitone_right_1 _ ?_) (D.R.T.toRelativeSubmoduleMeasure.rel_map_le _ _ _)
  rw [Closed_1.exists_group_factorization, int_102.Sub.subspace_correspondence_map_sup, pow_unit_1]
  refine sup_le_sup (le_sup_of_le_left ?_) ?_
  · rw [← D.step_bound_eq_pairing _ _ (hx j)]
    refine (gradient_norm_comparison D.prime_measure_data_1 _ _).trans (D.prime_measure_data_1.disjoint_average_norm_dist_bounds.monotone ?_)
    rw [h.zero]
    refine le_trans (le_of_eq ?_) (gradient_estimate_le_matrix_bound (1 : Matrix ρ ρ ℚ) (fun j => (Z.F (x j)).step (b j)) j)
    exact congrArg (homogeneous_gradient_estimate · _) (cast_from_cols_inl v j)
  · rw [Closed_1.transform_pow _ origin_mem_unit_cone_1]
    exact gradient_le_pow _ _

include hx h theta_pos_1 hℓ in
theorem measure_le_main_term_add_error (t : ℝ) : local_subspace_measure D v S ϑ ≤
    ENNReal.ofReal (Z.J (exists_bounded_rational_witness x b v (Real.exp t) ϑ) - Z.Δ ℓ (exists_bounded_rational_witness x b v (Real.exp t) ϑ)) +
      local_profile_weight D x b (ϑ * (n + 1)) t := by
  obtain ⟨B, hB, hrel⟩ := exists_submodule_of_normalized_gap_basis hℓ D (normalized_gap_basis_of_exp hx (b := b) (v := v) (ϑ := ϑ) t)
  rw [map_exp_coordinates hx] at hB
  have hpure := fun k => (D.prime_measure_data_1.pure (S k)).1
  have h₁ := filtered_submodule_estimate (P := fun k => D.prime_measure_data_1.disjoint_average_norm_dist_bounds (S k))
    (V := fun i : Fin n => homogeneous_gradient_estimate (fun j => v j i) D.R.T.o) hpure
    (fun i k hik hk => D.prime_measure_data_1.disjoint_average_norm_dist_bounds.monotone (h.mono hik hk)) (fun i => gradient_mem_of_mem _ origin_mem_unit_cone_1) (fun i => ?_) theta_pos_1.le
    (B := B ⊓ D.R.T.o.pow ρ) fun k hk => le_inf ?_ ?_
  · refine h₁.trans ((D.R.T.toRelativeSubmoduleMeasure.rel_triangle_1 _ _ _).trans (add_le_add ?_ (prime_measure_intersection_bound hx h D theta_pos_1.le t)))
    exact (D.R.T.toRelativeSubmoduleMeasure.rel_inf_le_2 _ _ _).trans hrel.le
  · have ho : D.prime_measure_data_1.disjoint_average_norm_dist_bounds (⊤ : Z.M.Sub Unit) = D.R.T.o := (D.prime_measure_data_1.image_top_eq_power Z.rep.mass).trans (pow_unit_1 _)
    rw [← ho]
    exact (gradient_norm_comparison D.prime_measure_data_1 _ _).trans (D.prime_measure_data_1.disjoint_average_norm_dist_bounds.monotone (h.extrapolation_le_uniform_bound i))
  · have h₂ := hB (-(ϑ * k))
    rw [neg_neg] at h₂
    exact ((Closed_1.transform_le_transform_iff _ (hpure k).1 (D.prime_measure_data_1.pure _).1.1).2
      (D.prime_measure_data_1.disjoint_average_norm_dist_bounds.monotone (h.subobject_le_theta_of_threshold_bound (real_exponential_ne_zero t) theta_pos_1 hk le_rfl))).trans h₂
  · exact (D.R.T.ackermann_iterate_bound _ (by positivity) _ (hpure k).1).trans (hpure k).2.1
end Local

include hx h theta_pos_1 in
theorem step_family_multiplier_bound (D : ∀ ℓ : Nat.Primes, Z.Local_1 ℓ) (P : Finset Nat.Primes) {ε : ℝ} (hε : 0 < ε) :
    ∃ w ∈ shifted_matrix_set (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) fun k =>
      Sum.elim (fun j => Fin_101.eta_100 ((Z.F (x j)).step (b j)))
        (fun i : Fin n => Fin_101.eta_100 (S (i + 1)) - Fin_101.eta_100 (S i)) k + ε,
      ∑ ℓ ∈ P, ENNReal.ofReal (Real.log ℓ) * local_subspace_measure (D ℓ) v S ϑ ≤
        ENNReal.ofReal (int_real_matrix_pairing (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w) + ENNReal.ofReal ε := by
  have hε' := half_pos hε
  have h_le_7084 : ∀ᶠ t in atTop, ∀ j, Fin_101.eta_100 ((Z.F (x j)).step (b j - (ϑ * n + 1) / Real.exp t)) ≤
      Fin_101.eta_100 ((Z.F (x j)).step (b j)) + ε := eventually_all.2 fun j =>
    (step_measure_tendsto_of_exp_shift _ _ (by positivity)).eventually (eventually_le_nhds (lt_add_of_pos_right _ hε))
  have h_le_7728 : ∀ᶠ t in atTop, ∑ ℓ ∈ P, ENNReal.ofReal (Real.log ℓ) * local_profile_weight (D ℓ) x b (ϑ * (n + 1)) t ≤
      ENNReal.ofReal (ε / 2) := by
    have lim := tendsto_finsetSum P fun ℓ _ => ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (Real.log ℓ))
      (error_term_tendsto_zero hx (b := b) ℓ.2 (D ℓ) (ϑ * (n + 1))) (.inr ENNReal.ofReal_ne_top)
    simp only [mul_zero, Finset.sum_const_zero] at lim
    exact lim.eventually (eventually_le_nhds (ENNReal.ofReal_pos.2 hε'))
  obtain ⟨t, h₁, h₂⟩ := (h_le_7084.and h_le_7728).exists
  have hs := normalized_gap_basis_of_exp hx (b := b) (v := v) (ϑ := ϑ) t
  set s := exists_bounded_rational_witness x b v (Real.exp t) ϑ with h_arg_579
  obtain ⟨sh, w, h_loc_20222, hw, hle⟩ := Z.model.prime_family_compatible_of_local.star s hs
    (P.map ⟨fun ℓ : Nat.Primes => (ℓ : ℕ), Nat.Primes.coe_nat_injective⟩)
    (fun ℓ hℓ => by obtain ⟨p, -, rfl⟩ := Finset.mem_map.1 hℓ; exact p.2) _ hε'
  have h_loc_20991 : ∀ β', differentiable_at_jacobian_det (Matrix.fromCols 1 v) (extend_coordinates_2 n (fun j => Z.F (x j)) (prime_measure_scale t)) (eventually_uniform_galois_estimate n b (prime_measure_scale t) ϑ) +
      ∑ i, sh i * (β' i - eventually_uniform_galois_estimate n b (prime_measure_scale t) ϑ i) ≤
      differentiable_at_jacobian_det (Matrix.fromCols 1 v) (extend_coordinates_2 n (fun j => Z.F (x j)) (prime_measure_scale t)) β' := fun β' => by
    have : Z.J s + ∑ i, sh i * (β' i - s.β i) ≤ Z.J (s.reweight_theta_relations β') := h_loc_20222 β'
    rw [jacobian_eq_det hs, jacobian_eq_det (s := s.reweight_theta_relations β') hs] at this
    rw [← map_exp_coordinates hx (b := b) (v := v) (ϑ := ϑ) t]
    exact this
  refine ⟨w, stochastic_mem_of_support_le hw ?_, ?_⟩
  · rintro (j | i)
    · exact (h.coordinate_measure_le_shifted_step (real_exponential_ne_zero t) theta_pos_1 Z.rep.mass h_loc_20991 j).trans (h₁ j)
    · exact (h.successive_measure_difference_bound (real_exponential_ne_zero t) theta_pos_1 Z.rep.mass h_loc_20991 i).trans (le_add_of_nonneg_right hε.le)
  · have exh_100 : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ => Real.log_natCast_nonneg _
    have blo_104 : ∀ ℓ : Nat.Primes, 0 ≤ Z.J s - Z.Δ ℓ s := fun ℓ => sub_nonneg.2 (Z.model.prime_family_compatible_of_local.le ℓ ℓ.2 s hs)
    rw [Finset.sum_map] at hle
    calc _ ≤ ∑ ℓ ∈ P, (ENNReal.ofReal (Real.log ℓ * (Z.J s - Z.Δ ℓ s)) +
          ENNReal.ofReal (Real.log ℓ) * local_profile_weight (D ℓ) x b (ϑ * (n + 1)) t) := Finset.sum_le_sum fun ℓ _ => by
          rw [ENNReal.ofReal_mul (exh_100 ℓ), ← mul_add]
          exact mul_le_mul_right (measure_le_main_term_add_error hx h theta_pos_1 ℓ.2 (D ℓ) t) _
      _ ≤ ENNReal.ofReal (int_real_matrix_pairing s.v w + ε / 2) + ENNReal.ofReal (ε / 2) := by
          rw [Finset.sum_add_distrib, ← ENNReal.ofReal_sum_of_nonneg fun ℓ _ => mul_nonneg (exh_100 ℓ) (blo_104 ℓ)]
          exact add_le_add (ENNReal.ofReal_le_ofReal hle) h₂
      _ ≤ _ := by
          refine (add_le_add ENNReal.ofReal_add_le le_rfl).trans_eq ?_
          rw [add_assoc, ← ENNReal.ofReal_add hε'.le hε'.le, add_halves]
          rfl

end ThetaMeasureMatrices
end Ari_102
