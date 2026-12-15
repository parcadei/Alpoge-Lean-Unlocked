module

public import P.FilteredPieceLeHomogeneousImage_M46114

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition
open MetricCone

theorem sqrt_distance_bound_of_scaled_error {D δ c l L : ℝ} (hl : 0 < l) (hδ : 0 ≤ δ) (hL : L ≤ c * l)
    (h : D ^ 2 ≤ 12 * δ * √(9 / 2 * (l ^ 2 * L)) + 9 * δ ^ 2) :
    D ≤ √(12 * δ * √(9 / 2 * (c / l)) + 9 * (δ / l) ^ 2) * l := by
  have s : √(9 / 2 * (l ^ 2 * L)) ≤ √(9 / 2 * (c / l)) * l ^ 2 := by
    rw [← Real.sqrt_sq (sq_nonneg l), ← Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (sq_nonneg l)]
    refine Real.sqrt_le_sqrt ?_
    calc 9 / 2 * (l ^ 2 * L) ≤ 9 / 2 * (l ^ 2 * (c * l)) := by gcongr
      _ = _ := by field_simp
  calc D ≤ √((12 * δ * √(9 / 2 * (c / l)) + 9 * (δ / l) ^ 2) * l ^ 2) := by
        refine Real.le_sqrt_of_sq_le (h.trans ?_)
        have : 9 * (δ / l) ^ 2 * l ^ 2 = 9 * δ ^ 2 := by field_simp
        nlinarith [mul_le_mul_of_nonneg_left s hδ]
    _ = _ := by rw [Real.sqrt_mul' _ (sq_nonneg l), Real.sqrt_sq hl.le]

namespace ResidueDerivationData
variable {R : UltrafilterScale} (S : ResidueDerivationData R) (q l₁ l₂ : ℕ → ℕ)
def dist_le_of_observable_family_close (c : ℝ) : Prop := 0 ≤ c ∧
  ∀ᶠ i in (R.U : Filter ℕ), 3 ≤ q i ∧ Odd (q i) ∧ l₁ i ≠ l₂ i ∧ Real.log (q i) ≤ c * S.lam i
abbrev frame_coordinate (v : Fin 3) (i : ℕ) : S.A.M.F := exists_common_period_mod_ideal S.A (S.lam i) (q i) (l₁ i) (l₂ i) (R.lie_representation_of_adjoint_generation i) v
variable {S q l₁ l₂} {c : ℝ}

theorem dist_le_of_observable_family_close.mem_of_coordinate_extension (h : S.dist_le_of_observable_family_close q l₁ l₂ c) : ∀ᶠ i in (R.U : Filter ℕ),
    ((S.lam i : ℝ≥0) : ℝ) ^ 2 * Real.log (q i) ≤ c * R.hom_200 i ^ 3 := by
  filter_upwards [h.2, S.log_scale_le_weight] with i ⟨_, _, _, hq⟩ ⟨_, hl⟩
  have := h.1
  rw [NNReal.coe_natCast]
  calc (S.lam i : ℝ) ^ 2 * Real.log (q i) ≤ S.lam i ^ 2 * (c * S.lam i) := by gcongr
    _ = c * S.lam i ^ 3 := by ring
    _ ≤ _ := by gcongr

theorem dist_le_of_observable_family_close.delta (h : S.dist_le_of_observable_family_close q l₁ l₂ c) : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.lie_representation_of_adjoint_generation i ∧
    2 + 2 * (((S.lam i : ℝ≥0) : ℝ) ^ 2 * Real.log (q i)) / R.lie_representation_of_adjoint_generation i ≤ 2 + 2 * c := by
  filter_upwards [h.mem_of_coordinate_extension, R.generation_bound_le_cube] with i hc ⟨r₁, r₂, _⟩
  have := mul_le_mul_of_nonneg_left r₂ h.1
  refine ⟨r₁, add_le_add le_rfl ?_⟩
  rw [div_le_iff₀ (by exact_mod_cast r₁)]
  linarith

theorem dist_le_of_observable_family_close.sequence_level_and_generated_sublattice (h : S.dist_le_of_observable_family_close q l₁ l₂ c) (v : Fin 3) : S.sequence_level_condition 1 (S.frame_coordinate q l₁ l₂ v) ∧ ∀ᶠ i in (R.U : Filter ℕ),
    ∀ a, int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel S.A.F (degree_product_le (q i) (l₁ i) (l₂ i))) Unit ((S.frame_coordinate q l₁ l₂ v i).step a) := by
  refine (eventually_and.1 ?_ :)
  filter_upwards [h.2, h.mem_of_coordinate_extension, S.tendsto_scale_at_top.eventually_gt_atTop 0, R.eventually_ge_constant c, R.eventually_ge_constant (2 * S.c₀), R.eventually_ge_constant 1] with
    i ⟨eva_104, _, hl, _⟩ hc analytic_at_of_local_condition scaled_matrix_product_expansion h_arg_14254 t1
  obtain ⟨f, hD, w⟩ := scaled_pair_sum_estimate_1 (ρ := R.lie_representation_of_adjoint_generation i) (l := S.lam i) S.hA (by exact_mod_cast analytic_at_of_local_condition.ne')
    (depends_on_pair_indices (q := q i) (l₁ := l₁ i) (l₂ := l₂ i) v)
  rw [← period_vector_identity] at f hD w
  refine ⟨⟨f, by rw [one_mul]; exact twisted_sum_bounded_filtration _ _, hD.trans ?_⟩, w⟩
  have galois_valuation_estimate : MetricCone.isi_100 (image_kernel_factorizations S.A.toNormalizedMeasureAction (S.lam i) (q i) (l₁ i) (l₂ i) v) ≤ R.hom_200 i ^ 2 := by
    refine (pow_le_pow_iff_left₀ (matrix_norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [((image_kernel_norm_sq_bound _ _ (by omega) hl).2 v).1, ← pow_mul]
    exact hc.trans (mul_pow_le_pow_of_lt scaled_matrix_product_expansion t1 (by norm_num))
  have c0 := S.hA.nonneg
  calc _ ≤ S.c₀ * (R.hom_200 i ^ 2 + R.hom_200 i ^ 2) := by gcongr; exact one_le_pow₀ t1
    _ = 2 * S.c₀ * R.hom_200 i ^ 2 := by ring
    _ ≤ _ := mul_pow_le_pow_of_lt h_arg_14254 t1 (by norm_num)

theorem dist_le_of_observable_family_close.measure_error_is_little_o (h : S.dist_le_of_observable_family_close q l₁ l₂ c) : (fun i => dist (bounded_correspondence_of_pairing S.A (S.frame_coordinate q l₁ l₂ · i))
    (local_measure_element S.A.toNormalizedMeasureAction (S.lam i) (q i) (l₁ i) (l₂ i))) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
  have lim : Tendsto (fun i => √(12 * (2 + 2 * c) * √(9 / 2 * (c / S.lam i)) + 9 * ((2 + 2 * c) / S.lam i) ^ 2))
      (R.U : Filter ℕ) (𝓝 0) := by
    have h₁ := S.tendsto_scale_at_top.const_div_atTop c
    have h₂ := S.tendsto_scale_at_top.const_div_atTop (2 + 2 * c)
    simpa using ((((h₁.const_mul (9 / 2)).sqrt.const_mul (12 * (2 + 2 * c))).add ((h₂.pow 2).const_mul 9)).sqrt)
  refine isLittleO_iff.2 fun ε hε => ?_
  filter_upwards [h.2, h.delta, S.tendsto_scale_at_top.eventually_gt_atTop 0, lim.eventually_le_const hε] with
    i ⟨eva_104, odd, hl, hq⟩ ⟨r, hδ⟩ analytic_at_of_local_condition small
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_natCast]
  exact (sqrt_distance_bound_of_scaled_error analytic_at_of_local_condition (by linarith [h.1]) hq (local_period_pairing_estimate S.hA eva_104 odd hl r hδ)).trans (by gcongr)

theorem dist_le_of_observable_family_close.prime_power_modulus_comparison (h : S.dist_le_of_observable_family_close q l₁ l₂ c) {y : Fin 3 → ℕ → S.A.M.F} (hy : ∀ v, S.SmallRangeSequence (y v)) {I : ℕ → Finset prime_measure_index}
    (hI : ∀ i, Disjoint (I i) (degree_product_le (q i) (l₁ i) (l₂ i)))
    (coordinate_exponent_2 : ∀ i v a, int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel S.A.F (I i)) Unit ((y v i).step a)) {w : Fin 3 → S.local_approximation_bound}
    (hw : ∀ v, S.SquareCornerBounds (fun p => S.A.map_105 p.2 (y v p.1)) (w v)) :
    S.SquareCornerBounds (fun p => residue_triple_value_1 S.A p.2 fun v => w v p ⊞₂ image_kernel_factorizations (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1) v)
      fun p => residue_triple_value_1 S.A p.2 (w · p) ⊞₂ local_measure_element (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1) := by
  have my := fun v => sequence_level_one_of_small_range (hy v)
  have matrix_coordinate_polynomial_of_nondegenerate := fun v => (h.sequence_level_and_generated_sublattice v).1
  have add : ∀ᶠ i in (R.U : Filter ℕ), bounded_correspondence_of_pairing S.A (fun v => y v i ⊞₂ S.frame_coordinate q l₁ l₂ v i) =
      bounded_correspondence_of_pairing S.A (y · i) ⊞₂ bounded_correspondence_of_pairing S.A (S.frame_coordinate q l₁ l₂ · i) := by
    filter_upwards [eventually_all.2 my, eventually_all.2 matrix_coordinate_polynomial_of_nondegenerate, eventually_all.2 fun v => (h.sequence_level_and_generated_sublattice v).2] with i my matrix_coordinate_polynomial_of_nondegenerate wf
    exact configuration_generated_sublattice_mem (fun v => (my v).2.1) (fun v => (matrix_coordinate_polynomial_of_nondegenerate v).2.1) (hI i) (coordinate_exponent_2 i) wf
  have h₁ := eventually_all.2 fun v => lie_integral_filtration_bounds (my v).tendsto_inner_completion_zero (matrix_coordinate_polynomial_of_nondegenerate v).tendsto_inner_completion_zero
  have h₂ := (auxiliary_representation_bounds le_rfl fun v => (my v).box (matrix_coordinate_polynomial_of_nondegenerate v)).2
  obtain ⟨ty, h₄⟩ := auxiliary_representation_bounds one_le_two my
  have aeval_mem_span_of_quotient_span := (auxiliary_representation_bounds one_le_two matrix_coordinate_polynomial_of_nondegenerate).1
  simp only [one_mul] at ty aeval_mem_span_of_quotient_span
  have h₃ := lie_integral_filtration_bounds ty aeval_mem_span_of_quotient_span
  have small : (fun p : ℕ × Nat.Primes => 2 * ∑ v, dist (S.A.map_105 p.2 (y v p.1)) (w v p) + (6 + 3 * (2 + 2 * c) +
      dist (bounded_correspondence_of_pairing S.A (S.frame_coordinate q l₁ l₂ · p.1)) (local_measure_element S.A.toNormalizedMeasureAction (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1))))
      =o[R.prime_scale_filter] fun p => (S.lam p.1 : ℝ) :=
    ((IsLittleO.fun_sum fun v _ => hw v).const_mul_left 2).add
      ((S.constant_is_little_o_prime_scale _).add (h.measure_error_is_little_o.comp_tendsto R.tendsto_fst_ultrafilter))
  refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 ?_) small
  filter_upwards [h₁, h₂, h₃, h₄, R.tendsto_fst_ultrafilter.eventually (add.and (h.2.and h.delta))] with
    p h₁ h₂ h₃ h₄ ⟨add, ⟨eva_104, _, hl, _⟩, r, hδ⟩
  rw [one_mul, Real.norm_of_nonneg dist_nonneg, ← residue_local_measure_element]
  simp only [← residue_image_kernel_factorizations]
  exact (correspondence_perturbation_bound p.2 add (fun v => (kernel_factorization_log_bound (by omega) hl r v).trans hδ) h₁ h₂ h₃ h₄).trans (le_abs_self _)
end ResidueDerivationData

end Ari_102.number_field_zeta_condition
