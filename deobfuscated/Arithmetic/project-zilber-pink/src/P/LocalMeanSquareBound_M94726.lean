module
public import P.UniformizationRowSum_M01645
public import P.FinsetSumMemCone_M24116
public import P.InvariantFormMemBoundedCone_M35367
public import P.IntegralMulSumSubPowEqZero_M39743

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 LocalResidueMeasures

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : characteristic_locus → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : characteristic_locus → σ → ZMod (p ^ n)}

theorem local_mean_square_bound (ha : nonnegative_function_family_bound n a) (hE : siegel_uniformization_1 E) :
    PrimeLocalAnalysis.SquareCornerBounds (invariant_form_matrix W n E) (sum_filtration_increments S n a E) (residue_profile_mem D n (fun i => com_125.mat_100 p (a i)) E) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, house_zero_2⟩ := ha
  have hp : 3 ≤ p := by have := S.meromorphic_data; omega
  have hγ : ∀ m, InseparableResidueComparison p (prime_scale_bound p a m) := fun m =>
    LocalResidueMeasures.residue_comparison_of_measurable_bounded ((hm m).sub (hm (m + 1))) fun μ => tsub_le_self.trans (hB m μ)
  have hei_109 : ∀ m i, measurable_bounded_on_fundamental_interval p (low p a m i) := fun m i => by
    unfold low
    split_ifs
    · exact (hγ m).1
    · exact measurable_bounded_on_fundamental_interval.const (p := p) 0
  obtain ⟨matrix_reindex_condition, h_le_3745, -⟩ := siegel_uniformization_1.periodic_relation_of_coefficients hE (ResidueSums.indep_const_of_loc hE.1)
  obtain ⟨h_loc_8599, -, -, h_le_267, -⟩ := compatible_pair_and_cone_bounds (D := D) hE h_le_3745
  have h_le_2524 := (S.cone_additive_and_bounded hE).1
  have h_loc_6184 := PrimeResidueMeasures.residue_lift_pairing_cone (D := D) hE
  have h_mem_869 : ∀ m, m < n → S.G (prime_scale_bound p a m) n (m + 1) E ∈ {x | Cone (S.exists_finite_bihomogeneous_relations n E) x} := fun m hmn =>
    Cone.gen (Or.inl ⟨_, _, hγ m, hmn, rfl⟩)
  have determinant_pair_mem : ∀ m, residue_profile_mem D n (low p a m) E ∈ PrimeResidueMeasures.residue_lift_set D E := fun m => ⟨_, hei_109 m, rfl⟩
  have h_lt_568 : ∀ k m, m < k → k < n → matrix_family_bilinear_form (S.G (prime_scale_bound p a k) n (k + 1) E) (S.G (prime_scale_bound p a m) n (m + 1) E) =
      ((m + 1 : ℕ) : ℝ) * pri_101 p (prime_scale_bound p a k) (prime_scale_bound p a m) := by
    intro k m uniform_intermediate_valuation_condition_1 analytic_bound_of_normalizer_reduction
    rw [S.gram _ _ n (k + 1) (m + 1) E (hγ k) (hγ m) (by omega) (by omega) hE, Nat.min_eq_right (by omega)]
  have h_lt_935 : ∀ k m, m < k → k < n → matrix_family_bilinear_form (residue_profile_mem D n (low p a k) E) (residue_profile_mem D n (low p a m) E) =
      ((m + 1 : ℕ) : ℝ) * pri_101 p (prime_scale_bound p a k) (prime_scale_bound p a m) := by
    intro k m uniform_intermediate_valuation_condition_1 analytic_bound_of_normalizer_reduction
    rw [(residue_profile_add_smul (D := D) (hei_109 k) (hei_109 m) 1 hE).2.2]
    have h_loc_5629 : ∀ i ∈ Finset.range n, (∫ μ, ((low p a k i μ : ℝ) * low p a m i μ) ∂D.m) =
        if i < m + 1 then pri_101 p (prime_scale_bound p a k) (prime_scale_bound p a m) else 0 := by
      intro i _
      unfold low
      split_ifs <;> first | omega | simp [pri_101, CommonMeasureFamily.measure_eq_real_line D hp]
    rw [Finset.sum_congr rfl h_loc_5629, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul]
    congr 1
    rw [show (Finset.range n).filter (· < m + 1) = Finset.range (m + 1) from by ext i; simp; omega,
      Finset.card_range]
  have key : ∀ k, k ≤ n → PrimeLocalAnalysis.SquareCornerBounds (invariant_form_matrix W n E)
      (prime_power_fiber_scaling_finset_sum (Finset.range k) fun m => S.G (prime_scale_bound p a m) n (m + 1) E)
      (prime_power_fiber_scaling_finset_sum (Finset.range k) fun m => residue_profile_mem D n (low p a m) E) := by
    intro k
    induction k with
    | zero => intro _; simp only [Finset.range_zero, PrimeAverages.sum_character_empty]; exact SquareCornerBounds.exists_root_reflection_matrix _ _
    | succ k ih =>
      intro hk
      have hY : ∀ j, Mri_100.weighted_witt_matrix_condition (invariant_form_matrix W n E) (filtered_generator_reduction W n matrix_reindex_condition E)
          (prime_power_fiber_scaling_finset_sum (Finset.range j) fun m => residue_profile_mem D n (low p a m) E) := fun j => by
        rw [PrimeResidueMeasures.sum_residue_profile (D := D) hE _ fun q i => hei_109 q i]
        exact h_le_267 _ fun i => by rw [Finset.sum_apply]; exact measurable_bounded_weighted_sum _ fun q => hei_109 q i
      have h_loc_12417 : matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum (Finset.range k) fun m => residue_profile_mem D n (low p a m) E) (residue_profile_mem D n (low p a k) E) ≤
          matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum (Finset.range k) fun m => S.G (prime_scale_bound p a m) n (m + 1) E) (S.G (prime_scale_bound p a k) n (k + 1) E) := by
        rw [matrix_family_pairing_comm, matrix_family_pairing_comm (prime_power_fiber_scaling_finset_sum _ _), (bilinear_form_range_sum h_loc_6184 (determinant_pair_mem k) k fun i _ => determinant_pair_mem i).2,
          (bilinear_form_range_sum h_le_2524 (h_mem_869 k (by omega)) k fun i hi => h_mem_869 i (by omega)).2]
        exact le_of_eq (Finset.sum_congr rfl fun m hm => by
          rw [Finset.mem_range] at hm
          rw [h_lt_935 k m hm (by omega), h_lt_568 k m hm (by omega)])
      rw [PrimeAverages.character_sum_range_succ h_le_2524 fun i hi => h_mem_869 i (by omega),
        PrimeAverages.character_sum_range_succ h_loc_6184 fun i _ => determinant_pair_mem i]
      have hk' : PrimeLocalAnalysis.SquareCornerBounds (invariant_form_matrix W n E) (S.G (prime_scale_bound p a k) n (k + 1) E) (residue_profile_mem D n (low p a k) E) :=
        S.square_corner_bounds_of_inseparable (hγ k) (by omega) hE
      exact (bilinear_le_of_corner_bounds h_loc_8599 (hY k) (h_le_267 _ (hei_109 k)) (ih (by omega)) hk').2 h_loc_12417
  have hsum : (prime_power_fiber_scaling_finset_sum (Finset.range n) fun m => residue_profile_mem D n (low p a m) E) =
      residue_profile_mem D n (fun i => com_125.mat_100 p (a i)) E := by
    rw [PrimeResidueMeasures.sum_residue_profile (D := D) hE _ fun q i => hei_109 q i]
    refine PrimeResidueMeasures.residue_profile_congr (fun i hi => ?_) E
    funext μ
    rw [Finset.sum_apply, Finset.sum_apply]
    exact sum_group_by_prime_cutoff hanti house_zero_2 hi μ
  rw [← hsum]
  exact key n le_rfl

theorem even_moment_double_factorial_bound (hA : ∀ α, nonnegative_function_family_bound n (A α)) (hF : siegel_uniformization_1 F) (k : ℕ) :
    Integrable (fun t : ℝ => t ^ (2 * k)) (homogeneous_mem_span_of_degree_gt S n A F).exists_computable_theta_level ∧
      ∫ t, t ^ (2 * k) ∂(homogeneous_mem_span_of_degree_gt S n A F).exists_computable_theta_level ≤
        (Nat.doubleFactorial (2 * k - 1) : ℝ) * isi_100 (homogeneous_mem_span_of_degree_gt S n A F) ^ (2 * k) := by
  have hp : 3 ≤ p := by have := S.meromorphic_data; omega
  let E : σ → characteristic_locus → ZMod (p ^ n) := fun α ω => F ω α
  have hE : siegel_uniformization_1 fun ω α => E α ω := hF
  obtain ⟨h_loc_10509, hind⟩ := joint_iff_marginals_and_independence.1 hE
  have h_loc_11894 : ∀ α i, measurable_bounded_on_fundamental_interval p (com_125.mat_100 p (A α i)) := fun α i =>
    (LocalResidueMeasures.residue_comparison_of_measurable_bounded ((hA α).1 i) ((hA α).2.1.choose_spec i)).1
  have h_loc_19040 : ∀ α, PrimeLocalAnalysis.SquareCornerBounds (invariant_form_matrix W n (E α)) (sum_filtration_increments S n (A α) (E α))
      (residue_profile_mem D n (fun i => com_125.mat_100 p (A α i)) (E α)) := fun α => local_mean_square_bound S (hA α) (h_loc_10509 α)
  have hdx := fun α => SquareCornerBounds.admissible_ray_of_local_bounds (D := D) (h_loc_10509 α) hp (h_loc_11894 α) (h_loc_19040 α)
  have hdy := fun α => SquareCornerBounds.admissible_ray_of_local_bounds (D := D) (h_loc_10509 α) hp (h_loc_11894 α)
    (SquareCornerBounds.exists_root_reflection_matrix (invariant_form_matrix W n (E α)) (residue_profile_mem D n (fun i => com_125.mat_100 p (A α i)) (E α)))
  have hN := polar_cone_family_bound (x := fun α => sum_filtration_increments S n (A α) (E α))
    (y := fun α => residue_profile_mem D n (fun i => com_125.mat_100 p (A α i)) (E α)) (V := fun α => invariant_form_matrix W n (E α)) hind
    (fun α => ⟨by simpa using (hdx α).1 0, (equivariant_sum_filtration_increments S (hA α)).eqv.exists_base_coordinates_of_galois_stable_line (h_loc_10509 α)⟩)
    (fun α => ⟨(residue_profile_equivariant (D := D) (j := n) (h_loc_11894 α)).preserved_under_nonneg_shift _ (h_loc_10509 α),
      (residue_profile_equivariant (D := D) (j := n) (h_loc_11894 α)).eqv.exists_base_coordinates_of_galois_stable_line (h_loc_10509 α)⟩)
    (fun α => invariant_form_mem_bounded_cone (W := W) (h_loc_10509 α))
    (fun α => by simpa using (hdx α).1 1) (fun α => by simpa using (hdy α).1 1) h_loc_19040
  obtain ⟨𝒦, h_loc_5357⟩ := exists_common_uniform_family D hE
  have hb : ∀ α, ∀ i < n, D.indicator_transform_at_six (com_125.mat_100 p (A α i)) (admissible_ray_of_local_bounds p i ∘ E α) ∈ 𝒦 := fun α i hi =>
    h_loc_5357.indicator_transform_at_six (h_loc_11894 α i) α i hi
  have hY : (prime_power_fiber_scaling_finset_sum Finset.univ fun α => residue_profile_mem D n (fun i => com_125.mat_100 p (A α i)) (E α)) =
      D.polynomial_sum_bound (fun q : σ × Fin n => com_125.mat_100 p (A q.1 q.2)) (fun q : σ × Fin n => admissible_ray_of_local_bounds p q.2 ∘ E q.1) := by
    have height_bound_prod := sum_character_product h_loc_5357.flat (Finset.univ : Finset σ) (Finset.univ : Finset (Fin n))
      (u := fun q : σ × Fin n => D.indicator_transform_at_six (com_125.mat_100 p (A q.1 q.2)) (admissible_ray_of_local_bounds p q.2 ∘ E q.1))
      (fun q : σ × Fin n => hb q.1 q.2 q.2.isLt)
    rw [Finset.univ_product_univ] at height_bound_prod
    unfold CommonMeasureFamily.polynomial_sum_bound
    rw [height_bound_prod]
    refine PrimeAverages.finset_sum_character_congr_1 fun α _ => ?_
    exact PrimeAverages.sum_character_range_eq_univ h_loc_5357.flat (hb α)
  have hU : siegel_uniformization_1 fun ω (q : σ × Fin n) => (admissible_ray_of_local_bounds p q.2 ∘ E q.1) ω := PrimeResidueMeasures.siegel_uniformization_digits hE
  have hsub : filtration_integrability_condition (prime_power_fiber_scaling_finset_sum Finset.univ fun α => residue_profile_mem D n (fun i => com_125.mat_100 p (A α i)) (E α)) := by
    rw [hY]
    exact CommonMeasureFamily.filtration_integrability_of_prime_ge_three D (γ := fun q : σ × Fin n => com_125.mat_100 p (A q.1 q.2)) (fun q => h_loc_11894 q.1 q.2)
      (E := fun q : σ × Fin n => admissible_ray_of_local_bounds p q.2 ∘ E q.1) hU hp
  obtain ⟨h_loc_11455, h_loc_6445, -⟩ := hN.exists_computable_theta_level
  have hk := hsub k
  rw [← h_loc_11455, ← h_loc_6445] at hk
  exact hk

end com_125.Cone
