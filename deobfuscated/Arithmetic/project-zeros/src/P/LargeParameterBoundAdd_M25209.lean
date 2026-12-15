module

public import P.AdjointRelationOfTraceSqEq_M88747
public import P.MatrixBoundsOfPow_M37078

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100 Fin_101

theorem nonpos_of_linear_le_sqrt {r D : ℝ} (h : ∀ N : ℕ, 0 < N → N * r ≤ D * √N) : r ≤ 0 := by
  by_contra! hr
  obtain ⟨N, hN⟩ := exists_nat_gt ((D / r) ^ 2)
  have lie_103 : (0 : ℝ) < N := (sq_nonneg _).trans_lt hN
  have hs : D / r < √N :=
    lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) (by rwa [Real.sq_sqrt lie_103.le])
  have hD : D < √N * r := (div_lt_iff₀ hr).1 hs
  have e := Real.mul_self_sqrt lie_103.le
  have := h N (by exact_mod_cast lie_103)
  nlinarith [mul_lt_mul_of_pos_left hD (Real.sqrt_pos.2 lie_103)]
section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X]

theorem norm_sum_eq_mul_sqrt {z : ℕ → X} {c : ℝ} (hc : 0 ≤ c) (hn : ∀ i, isi_100 (z i) = c)
    (h : ∀ N, matrix_family_bilinear_form (large_parameter_bound_add z N) (z N) = 0) (N : ℕ) : isi_100 (large_parameter_bound_add z N) = c * √N := by
  induction N with
  | zero => simp [large_parameter_bound_add, isi_100]
  | succ n ih =>
    have e : isi_100 (large_parameter_bound_add z (n + 1)) ^ 2 = (c * √(n + 1 : ℕ)) ^ 2 := by
      rw [large_parameter_bound_add, norm_add_sq_1, ih, h, hn, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
        Real.sq_sqrt (Nat.cast_nonneg _)]
      push_cast
      ring
    exact (pow_left_inj₀ (matrix_norm_nonneg _) (mul_nonneg hc (Real.sqrt_nonneg _)) two_ne_zero).1 e
theorem BoxCone.large_parameter_bound_add {𝒦 : Set X} (h : BoxCone 𝒦) {z : ℕ → X} {N : ℕ}
    (hz : ∀ i < N, z i ∈ 𝒦) : large_parameter_bound_add z N ∈ 𝒦 := by
  induction N with
  | zero => exact h.zero
  | succ n ih => exact h.box _ (ih fun i hi => hz i (by omega)) _ (hz n (by omega))
variable [MulAction residue_coordinate_space X] [IsIsometricSMul residue_coordinate_space X] [SMulCommClass residue_coordinate_space ℝ≥0 X]
theorem mem_polar_cone_of_orthogonal_sums {x : X} (g : ℕ → residue_coordinate_space)
    (h : ∀ N, matrix_family_bilinear_form (large_parameter_bound_add (fun i => g i • x) N) (g N • x) = 0) : mem_polar_cone_1 x := fun p hp => by
  have hn : ∀ i, isi_100 (g i • x) = isi_100 x := fun i => by
    rw [isi_100, isi_100, ← dist_smul (g i) x 0, pri_109]
  have e : ∀ i, matrix_family_bilinear_form p (g i • x) = matrix_family_bilinear_form x p := fun i => by rw [matrix_family_pairing_comm, ← bilinear_form_smul_invariant_1 (g i) x p, hp]
  refine nonpos_of_linear_le_sqrt (D := isi_100 x * isi_100 p) fun N _ => ?_
  have h₁ := sum_pairing_le_pairing_sum p (fun i => g i • x) N
  have h₂ := abs_bilinear_form_le_1 p (large_parameter_bound_add (fun i => g i • x) N)
  rw [norm_sum_eq_mul_sqrt (matrix_norm_nonneg x) hn h N] at h₂
  simp only [e, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h₁
  nlinarith [le_abs_self (matrix_family_bilinear_form p (large_parameter_bound_add (fun i => g i • x) N))]
theorem partial_sum_norm_le_mul_sqrt {I σ J} (h : DisjointIndexBlocks ∅ I σ J) {x : X} (hN : mem_polar_cone_1 x)
    (hx : supported_on_variables I x) {N : ℕ} (pos : 0 < N) :
    isi_100 (large_parameter_bound_add (fun i => σ i • x) N) ≤ isi_100 x * √N := by
  have hm := prime_block_error_sq_le h (u := x) (by simpa using hx) pos
  rw [prime_block_empty hx, (mem_polar_cone_iff_pairing_eq_zero x).1 hN, ← isi_100, finite_sequence_average, gauss_valuation_smul] at hm
  have lie_103 : (0 : ℝ) < N := by exact_mod_cast pos
  push_cast at hm
  rw [mul_pow, inv_pow, ← div_eq_inv_mul, div_le_div_iff₀ (by positivity) lie_103] at hm
  rw [← Real.sqrt_sq (matrix_norm_nonneg x), ← Real.sqrt_mul (sq_nonneg _)]
  exact (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith))
end Cone

variable {K : Type} [Field K] {W : NormalizedMeasureAction K} {ι : Type} [Fintype ι]

theorem polar_projection_eq_zero {x : W.M.F} (h : mem_polar_cone_1 x) : x.mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  have e : ∀ c : ℝ, matrix_family_bilinear_form x ((0 : W.M.F).represents_ultralimit_scalar_action c) = c * x.mul_volume_ball_le_lintegral_of_circle_average := fun c => by
    rw [Mri_100.pairing_translate_right]; simp
  have inv : ∀ c : ℝ, admissible_point ((0 : W.M.F).represents_ultralimit_scalar_action c) := fun c g => by
    rw [W.smul_eq_left_mul_matrix, W.permutation_scalar_action, W.eventually_bounded_scaled_displacement]
  have h₁ := h _ (inv 1)
  have h₂ := h _ (inv (-1))
  rw [e] at h₁ h₂
  linarith
theorem sum_discrepancy_le (z : ℕ → W.M.F) (S : W.M.Sub ι) (N : ℕ) :
    ∑ i ∈ Finset.range N, subspace_discrepancy (z i) S ≤ subspace_discrepancy (large_parameter_bound_add z N) S := by
  have h_loc_21973 : subspace_discrepancy (0 : W.M.F) S = 0 := by
    cases isEmpty_or_nonempty ι
    · simp [subspace_discrepancy, submodule_level_eq_zero_of_empty]
    · rw [discrepancy_eq_card_mul_pairing, gauge_eq_zero_iff.1 ((local_test_filtration_eq ι 0).trans (gauge_eq_zero_iff.2 rfl)), bilinear_form_zero_right,
        mul_zero]
  induction N with
  | zero => rw [Finset.sum_range_zero]; exact h_loc_21973.symm.le
  | succ n ih =>
    rw [Finset.sum_range_succ, large_parameter_bound_add]
    linarith [discrepancy_superadditive (large_parameter_bound_add z n) (z n) S]
theorem discrepancy_smul (g : residue_coordinate_space) (x : W.M.F) (S : W.M.Sub ι) :
    subspace_discrepancy (g • x) ((W.act.hom g).app ι S) = subspace_discrepancy x S := by
  have e : submodule_level_value (g • x) ((W.act.hom g).app ι S) = submodule_level_value x S := funext fun a => by
    rw [submodule_level_value, submodule_level_value, smul_step, ← int_102.Hom.map_submodule_pow, ← int_102.Hom.app_inf, W.ratio_multiplier_eq, W.ratio_multiplier_eq]
  simp only [subspace_discrepancy, e]
theorem supported_of_left_continuous {I : Finset prime_measure_index} {x : configuration_space prime_measure_index} (h : x.FiniteLeftContinuousFiltration I) : supported_on_variables I (W.F x) :=
  supported_of_finite_filtration h
theorem fixed_of_disjoint_renaming {I : Finset prime_measure_index} {S : W.M.Sub ι} (hS : int_102.GeneratedSublattice (indexed_subobject_set W I) ι S) :
    ∃ I', Disjoint I I' ∧ ∀ (g : residue_coordinate_space) J, Renaming g.1 J → Disjoint I' J →
      (W.act.hom g).app ι S = S := by
  have key : ∃ I', Disjoint I I' ∧ int_102.GeneratedSublattice (configuration_subspaces configuration_space.EventualResidueModel W.F I') ι S := by
    induction hS with
    | gen hU => obtain ⟨I', hd, hU⟩ := hU; exact ⟨I', hd, .gen hU⟩
    | bot => exact ⟨∅, Finset.disjoint_empty_right _, .bot _⟩
    | inf _ _ a b | sup _ _ a b =>
      obtain ⟨I₁, d₁, a⟩ := a
      obtain ⟨I₂, d₂, b⟩ := b
      refine ⟨I₁ ∪ I₂, Finset.disjoint_union_right.2 ⟨d₁, d₂⟩, ?_⟩
      constructor
      exacts [a.mono fun _ hU => .gen (residue_model_set_mono (by simp) hU),
        b.mono fun _ hU => .gen (residue_model_set_mono (by simp) hU)]
    | map t _ a => obtain ⟨I', d, a⟩ := a; exact ⟨I', d, a.map t⟩
    | comap t _ a => obtain ⟨I', d, a⟩ := a; exact ⟨I', d, a.comap t⟩
  obtain ⟨I', hd, hw⟩ := key
  exact ⟨I', hd, fun g J hg blo_104 => int_102.Hom.maps_agree_on_generated_sublattice (W.act.hom g) (ψ := int_102.Hom.analytic_at_matrix_of _)
    (fun U hU => action_fixes_configuration_subspace hg blo_104.symm hU) hw⟩
theorem discrepancy_nonpos_of_generated {I : Finset prime_measure_index} {x : W.M.F} (hN : mem_polar_cone_1 x) (hx : supported_on_variables I x) {S : W.M.Sub ι}
    (hS : int_102.GeneratedSublattice (indexed_subobject_set W I) ι S) : subspace_discrepancy x S ≤ 0 := by
  obtain ⟨I', hd, fix⟩ := fixed_of_disjoint_renaming hS
  obtain ⟨σ, J, hc, blo_104⟩ := exists_flat_measure_of_even_prime_power (Finset.disjoint_empty_left I) I'
  obtain ⟨C, hC, hfv⟩ := exists_discrepancy_norm_bound S
  have e : ∀ i, subspace_discrepancy (σ i • x) S = subspace_discrepancy x S := fun i => by
    rw [← discrepancy_smul (σ i) x S, fix (σ i) _ (hc.exists_coordinate_basis_extension i).renaming.1
      (Finset.disjoint_union_right.2 ⟨hd.symm, (blo_104 i).symm⟩)]
  refine nonpos_of_linear_le_sqrt (D := C * isi_100 x) fun N lie_103 => ?_
  have h₁ := sum_discrepancy_le (fun i => σ i • x) S N
  simp only [e, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h₁
  linarith [hfv (large_parameter_bound_add (fun i => σ i • x) N),
    mul_le_mul_of_nonneg_left (partial_sum_norm_le_mul_sqrt hc hN hx lie_103) hC]
theorem discrepancy_generated_eq_zero {I : Finset prime_measure_index} {x : W.M.F} (hN : mem_polar_cone_1 x) (hx : supported_on_variables I x)
    (ind : ∀ U ∈ indexed_subobject_set W I, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top U) x = 0) {S : W.M.Sub ι}
    (hS : int_102.GeneratedSublattice (indexed_subobject_set W I) ι S) : subspace_discrepancy x S = 0 :=
  discrepancy_zero_of_generated (polar_projection_eq_zero hN) (fun _ _ _ hS' => discrepancy_nonpos_of_generated hN hx hS')
    (fun U hU => (subspace_discrepancy_eq_bilinear x U).trans (ind U hU)) hS
theorem pairing_eq_zero_of_prime_support_1 {I : Finset prime_measure_index} {x y : W.M.F} (hN : mem_polar_cone_1 x) (hx : supported_on_variables I x)
    (ind : ∀ U ∈ indexed_subobject_set W I, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top U) x = 0) (hy : finite_prime_integrable_all_steps W I y) : matrix_family_bilinear_form x y = 0 :=
  pairing_zero_of_steps (polar_projection_eq_zero hN) (fun _ hS => discrepancy_generated_eq_zero hN hx ind hS) hy
theorem filtration_intersection_factorization {U : W.M.Sub Unit} {x : W.M.F}
    (h : ∀ a, eta_100 (U ⊓ x.step a) = eta_100 U * eta_100 (x.step a)) :
    matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top U) x = eta_100 U * x.mul_volume_ball_le_lintegral_of_circle_average := by
  have e : ∀ a, submodule_level_value x U a = eta_100 U * submodule_level_value x (⊤ : W.M.Sub Unit) a := fun a => by
    simp only [submodule_level_value, int_102.Sub.pow_unit_1, top_inf_eq, h, Fin_101.rank_top_eq_card, Fintype.card_unit, Nat.cast_one,
      one_mul, W.mass]
    split_ifs <;> ring
  have e' : subspace_discrepancy x U = eta_100 U * subspace_discrepancy x (⊤ : W.M.Sub Unit) := by simp only [subspace_discrepancy, e, integral_const_mul]
  rw [← subspace_discrepancy_eq_bilinear, e', subspace_discrepancy_top]
  simp
end Ari_102.PrimeLocalAnalysis
