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
  have e : √(9 / 2 * (c / l)) * l ^ 2 = √(9 / 2 * (c / l) * (l ^ 2) ^ 2) := by
    rw [Real.sqrt_mul' (9 / 2 * (c / l)) (by positivity : (0 : ℝ) ≤ (l ^ 2) ^ 2),
      Real.sqrt_sq (by positivity : (0 : ℝ) ≤ l ^ 2)]
  have key : √(9 / 2 * (l ^ 2 * L)) ≤ √(9 / 2 * (c / l)) * l ^ 2 := by
    rw [e]
    refine Real.sqrt_le_sqrt ?_
    have : 9 / 2 * (c / l) * (l ^ 2) ^ 2 = 9 / 2 * (l ^ 2 * (c * l)) := by field_simp
    rw [this]
    gcongr
  have sq : D ^ 2 ≤ (12 * δ * √(9 / 2 * (c / l)) + 9 * (δ / l) ^ 2) * l ^ 2 := by
    have : (12 * δ * √(9 / 2 * (c / l)) + 9 * (δ / l) ^ 2) * l ^ 2 =
        12 * δ * (√(9 / 2 * (c / l)) * l ^ 2) + 9 * δ ^ 2 := by field_simp
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 12 * δ)]
  calc D ≤ |D| := le_abs_self D
    _ ≤ _ := Real.abs_le_sqrt sq
    _ = _ := by rw [Real.sqrt_mul' _ (sq_nonneg l), Real.sqrt_sq hl.le]

namespace ResidueDerivationData
variable {R : UltrafilterScale} (S : ResidueDerivationData R) (q l₁ l₂ : ℕ → ℕ)
def dist_le_of_observable_family_close (c : ℝ) : Prop := 0 ≤ c ∧
  ∀ᶠ i in (R.U : Filter ℕ), 3 ≤ q i ∧ Odd (q i) ∧ l₁ i ≠ l₂ i ∧ Real.log (q i) ≤ c * S.lam i
abbrev frame_coordinate (v : Fin 3) (i : ℕ) : S.A.M.F := exists_common_period_mod_ideal S.A (S.lam i) (q i) (l₁ i) (l₂ i) (R.lie_representation_of_adjoint_generation i) v
variable {S q l₁ l₂} {c : ℝ}

theorem dist_le_of_observable_family_close.mem_of_coordinate_extension (h : S.dist_le_of_observable_family_close q l₁ l₂ c) : ∀ᶠ i in (R.U : Filter ℕ),
    ((S.lam i : ℝ≥0) : ℝ) ^ 2 * Real.log (q i) ≤ c * R.hom_200 i ^ 3 := by
  filter_upwards [h.2, S.log_scale_le_weight] with i hi hb
  obtain ⟨-, -, -, hq⟩ := hi
  obtain ⟨-, hlt⟩ := hb
  have h0 : (0 : ℝ) ≤ S.lam i := Nat.cast_nonneg _
  push_cast
  calc (S.lam i : ℝ) ^ 2 * Real.log (q i) ≤ (S.lam i : ℝ) ^ 2 * (c * S.lam i) := by gcongr
    _ = c * (S.lam i : ℝ) ^ 3 := by ring
    _ ≤ c * R.hom_200 i ^ 3 := by
      have := h.1
      gcongr

theorem dist_le_of_observable_family_close.delta (h : S.dist_le_of_observable_family_close q l₁ l₂ c) : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.lie_representation_of_adjoint_generation i ∧
    2 + 2 * (((S.lam i : ℝ≥0) : ℝ) ^ 2 * Real.log (q i)) / R.lie_representation_of_adjoint_generation i ≤ 2 + 2 * c := by
  filter_upwards [h.mem_of_coordinate_extension, R.generation_bound_le_cube] with i hc hb
  obtain ⟨h1, h3, -⟩ := hb
  have hr : (0 : ℝ) < R.lie_representation_of_adjoint_generation i := by exact_mod_cast h1
  refine ⟨by exact_mod_cast hr, ?_⟩
  have : ((S.lam i : ℝ≥0) : ℝ) ^ 2 * Real.log (q i) / R.lie_representation_of_adjoint_generation i ≤ c := by
    rw [div_le_iff₀ hr]
    exact hc.trans (mul_le_mul_of_nonneg_left h3 h.1)
  rw [mul_div_assoc]
  linarith

theorem dist_le_of_observable_family_close.sequence_level_and_generated_sublattice (h : S.dist_le_of_observable_family_close q l₁ l₂ c) (v : Fin 3) : S.sequence_level_condition 1 (S.frame_coordinate q l₁ l₂ v) ∧
    ∀ᶠ i in (R.U : Filter ℕ),
    ∀ a, int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel S.A.F (degree_product_le (q i) (l₁ i) (l₂ i))) Unit ((S.frame_coordinate q l₁ l₂ v i).step
        a) := by
  have key : ∀ᶠ i in (R.U : Filter ℕ), (S.A.type_a_weight_parity_condition (S.frame_coordinate q l₁ l₂ v i) ∧
      weighted_atlas_transform.is_bounded_integral_filtration (S.frame_coordinate q l₁ l₂ v i) (1 * R.lie_representation_of_adjoint_generation i) ∧
      S.d.D (S.frame_coordinate q l₁ l₂ v i) ≤ R.hom_200 i ^ (22 + 1)) ∧
      ∀ a, int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel S.A.F (degree_product_le (q i) (l₁ i) (l₂ i))) Unit ((S.frame_coordinate q l₁ l₂ v
          i).step a) := by
    filter_upwards [h.2, h.mem_of_coordinate_extension, S.tendsto_scale_at_top.eventually_ge_atTop 1, R.eventually_ge_constant (S.c₀ * (c + 2)),
        R.eventually_ge_constant 1]
      with i hi h_loc_14487 level_ne_one h_loc_15676 h1
    obtain ⟨hq, -, eva_108, -⟩ := hi
    have hl : ((S.lam i : ℕ) : ℝ≥0) ≠ 0 := by
      have : S.lam i ≠ 0 := fun e => by norm_num [e] at level_ne_one
      exact_mod_cast this
    obtain ⟨fin, hD, word⟩ := scaled_pair_sum_estimate_1 (ρ := R.lie_representation_of_adjoint_generation i) S.hA hl (depends_on_pair_indices (q := q i) (l₁ :=
        l₁ i) (l₂ := l₂ i) v)
    have isi_100 := ((image_kernel_norm_sq_bound S.A.toNormalizedMeasureAction (S.lam i) (q := q i) (l₁ := l₁ i) (l₂ :=
        l₂ i) (by omega) eva_108).2 v).1
    rw [period_vector_identity] at isi_100
    simp only [ResidueDerivationData.frame_coordinate, exists_common_period_mod_ideal, period_vector_identity]
    refine ⟨⟨fin, by rw [one_mul]; exact twisted_sum_bounded_filtration _ _, ?_⟩, word⟩
    set N := MetricCone.isi_100 (scaled_pair_sum S.A.toNormalizedMeasureAction (S.lam i) (characteristic_exponents (q i) (l₁ i) (l₂ i) v))
    have C0 := S.hA.nonneg
    have matrix_submodule_bound_combined : 1 ≤ R.hom_200 i ^ 3 := one_le_pow₀ h1
    have hN : N + 1 ≤ (c + 2) * R.hom_200 i ^ 3 := by nlinarith [sq_nonneg (N - 1 / 2), h.1, isi_100, h_loc_14487,
        matrix_submodule_bound_combined]
    calc _ ≤ S.c₀ * (N + 1) := hD
      _ ≤ S.c₀ * ((c + 2) * R.hom_200 i ^ 3) := by gcongr
      _ = S.c₀ * (c + 2) * R.hom_200 i ^ 3 := by ring
      _ ≤ R.hom_200 i ^ (22 + 1) := mul_pow_le_pow_of_lt h_loc_15676 h1 (by norm_num)
  exact ⟨key.mono fun _ h => h.1, key.mono fun _ h => h.2⟩

theorem dist_le_of_observable_family_close.measure_error_is_little_o (h : S.dist_le_of_observable_family_close q l₁ l₂ c) : (fun i => dist (bounded_correspondence_of_pairing S.A (S.frame_coordinate q l₁ l₂ · i))
    (local_measure_element S.A.toNormalizedMeasureAction (S.lam i) (q i) (l₁ i) (l₂ i))) =o[(R.U : Filter ℕ)] fun i => (S.lam i :
        ℝ) := by
  set δ := 2 + 2 * c
  have t0 : Tendsto (fun i => (S.lam i : ℝ)⁻¹) (R.U : Filter ℕ) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp S.tendsto_scale_at_top
  have lim : Tendsto (fun i => √(12 * δ * √(9 / 2 * (c / S.lam i)) + 9 * (δ /
      S.lam i) ^ 2)) (R.U : Filter ℕ) (𝓝 0) := by
    have := ((((t0.const_mul c).const_mul (9 / 2)).sqrt.const_mul (12 * δ)).add
      (((t0.const_mul δ).pow 2).const_mul 9)).sqrt
    simpa [div_eq_mul_inv] using this
  rw [isLittleO_iff]
  intro ε hε
  filter_upwards [h.delta, h.2, S.tendsto_scale_at_top.eventually_gt_atTop 0,
      lim.eventually (eventually_le_nhds hε)]
    with i hd hi hl hφ
  obtain ⟨hq, ho, eva_108, hL⟩ := hi
  have d := local_period_pairing_estimate S.hA hq ho eva_108 hd.1 hd.2
  have b := sqrt_distance_bound_of_scaled_error (by exact_mod_cast hl) (by linarith [h.1] : (0 : ℝ) ≤
      δ) (by push_cast; exact hL) d
  push_cast at b
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact b.trans (mul_le_mul_of_nonneg_right hφ (Nat.cast_nonneg _))

theorem dist_le_of_observable_family_close.prime_power_modulus_comparison (h : S.dist_le_of_observable_family_close q l₁ l₂ c) {y : Fin 3 → ℕ → S.A.M.F} (hy : ∀ v, S.SmallRangeSequence (y v)) {I : ℕ →
    Finset prime_measure_index}
    (hI : ∀ i, Disjoint (I i) (degree_product_le (q i) (l₁ i) (l₂ i)))
    (coordinate_exponent_2 : ∀ i v a, int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel S.A.F (I i)) Unit ((y v i).step a)) {w : Fin 3 →
             S.local_approximation_bound}
    (hw : ∀ v, S.SquareCornerBounds (fun p => S.A.map_105 p.2 (y v p.1)) (w v)) :
    S.SquareCornerBounds (fun p => residue_triple_value_1 S.A p.2 fun v => w v p ⊞₂ image_kernel_factorizations (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1)
        (l₂ p.1) v)
      fun p => residue_triple_value_1 S.A p.2 (w · p) ⊞₂ local_measure_element (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1) :=
          by
  have my := fun v => sequence_level_one_of_small_range (hy v)
  have matrix_coordinate_polynomial_of_nondegenerate := fun v => (h.sequence_level_and_generated_sublattice v).1
  have hw' : ∀ v, (fun p => dist (S.A.map_105 p.2 (y v p.1)) (w v p)) =o[R.prime_scale_filter] fun p => (S.lam p.1 :
      ℝ) := hw
  have he := ((IsLittleO.sum fun v (_ : v ∈ Finset.univ) => hw' v).const_mul_left 2).add
    ((S.constant_is_little_o_prime_scale (6 + 3 * (2 + 2 * c))).add (h.measure_error_is_little_o.comp_tendsto R.tendsto_fst_ultrafilter))
  have ty := auxiliary_representation_bounds (by norm_num) my
  have aeval_mem_span_of_quotient_span := auxiliary_representation_bounds (by norm_num) matrix_coordinate_polynomial_of_nondegenerate
  have one : ∀ {z : ℕ → S.A.M.F}, (∀ᶠ i in (R.U : Filter ℕ), S.A.type_a_weight_parity_condition (z i) ∧ weighted_atlas_transform.is_bounded_integral_filtration (z i) (3 *
      (1 * R.lie_representation_of_adjoint_generation i)) ∧
      S.d.D (z i) ≤ R.hom_200 i ^ 60) → ∀ᶠ i in (R.U : Filter ℕ), S.A.type_a_weight_parity_condition (z i) ∧ weighted_atlas_transform.is_bounded_integral_filtration (z i) (3 *
          R.lie_representation_of_adjoint_generation i) ∧
      S.d.D (z i) ≤ R.hom_200 i ^ 60 := fun hz => hz.mono fun _ hi => by rwa [one_mul] at hi
  have bound : ∀ᶠ p in R.prime_scale_filter, dist (residue_triple_value_1 S.A p.2 fun v => w v p ⊞₂ image_kernel_factorizations (S.A.res p.2) (S.lam p.1) (q
      p.1) (l₁ p.1) (l₂ p.1) v)
      (residue_triple_value_1 S.A p.2 (w · p) ⊞₂ local_measure_element (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1)) ≤
      2 * ∑ v, dist (S.A.map_105 p.2 (y v p.1)) (w v p) + ((6 + 3 * (2 + 2 * c)) +
        dist (bounded_correspondence_of_pairing S.A (S.frame_coordinate q l₁ l₂ · p.1)) (local_measure_element S.A.toNormalizedMeasureAction (S.lam p.1) (q p.1) (l₁ p.1)
            (l₂ p.1))) := by
    filter_upwards [R.tendsto_fst_ultrafilter.eventually h.delta, R.tendsto_fst_ultrafilter.eventually h.2,
      R.tendsto_fst_ultrafilter.eventually (eventually_all.2 my),
          R.tendsto_fst_ultrafilter.eventually (eventually_all.2 fun v => (h.sequence_level_and_generated_sublattice v).2),
      eventually_all.2 fun v => lie_integral_filtration_bounds (my v).tendsto_inner_completion_zero (matrix_coordinate_polynomial_of_nondegenerate v).tendsto_inner_completion_zero, ty.2,
      (auxiliary_representation_bounds (le_refl 2) fun v => (my v).box (matrix_coordinate_polynomial_of_nondegenerate v)).2, lie_integral_filtration_bounds (one ty.1) (one aeval_mem_span_of_quotient_span.1)]
      with p hd hi hyi hfw h₁ h₄ h₂ h₃
    obtain ⟨hq, -, eva_108, -⟩ := hi
    have add := configuration_generated_sublattice_mem (ρ := R.lie_representation_of_adjoint_generation p.1) (fun v => by simpa using (hyi v).2.1) (fun v => twisted_sum_bounded_filtration
        _ _) (hI p.1)
      (coordinate_exponent_2 p.1) hfw
    have := correspondence_perturbation_bound p.2 (y := (y · p.1)) (f := (S.frame_coordinate q l₁ l₂ · p.1))
      (u := local_measure_element S.A.toNormalizedMeasureAction (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1)) (f' :=
          image_kernel_factorizations S.A.toNormalizedMeasureAction (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1)) (w := (w · p)) add
      (fun v => (kernel_factorization_log_bound (by omega) eva_108 hd.1 v).trans hd.2) h₁ h₂ h₃ h₄
    simpa only [residue_image_kernel_factorizations, residue_local_measure_element] using this
  exact IsBigO.trans_isLittleO (.of_bound' (bound.mono fun p hp =>
    (Real.norm_of_nonneg dist_nonneg).trans_le (hp.trans (le_abs_self _)))) he
end ResidueDerivationData

end Ari_102.number_field_zeta_condition
