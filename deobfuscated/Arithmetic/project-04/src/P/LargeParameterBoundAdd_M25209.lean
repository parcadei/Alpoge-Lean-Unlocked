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
  have pos : (0 : ℝ) < N := (sq_nonneg _).trans_lt hN
  have h₁ : D < √N * r := (div_lt_iff₀ hr).1 (Real.lt_sqrt_of_sq_lt hN)
  have h₂ := h N (Nat.cast_pos.1 pos)
  have h₃ := mul_lt_mul_of_pos_right h₁ (Real.sqrt_pos.2 pos)
  rw [mul_right_comm, Real.mul_self_sqrt pos.le] at h₃
  linarith

section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X]

theorem norm_sum_eq_mul_sqrt {z : ℕ → X} {c : ℝ} (hc : 0 ≤ c) (hn : ∀ i, isi_100 (z i) = c)
    (h : ∀ N, matrix_family_bilinear_form (large_parameter_bound_add z N) (z N) = 0) (N : ℕ) : isi_100 (large_parameter_bound_add z N) = c * √N := by
  have sq : isi_100 (large_parameter_bound_add z N) ^ 2 = c ^ 2 * N := by
    induction N with
    | zero => simp [large_parameter_bound_add]
    | succ N ih => rw [large_parameter_bound_add, norm_add_sq_1, ih, hn, h]; push_cast; ring
  rw [← Real.sqrt_sq (matrix_norm_nonneg _), sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

theorem BoxCone.large_parameter_bound_add {𝒦 : Set X} (h : BoxCone 𝒦) {z : ℕ → X} {N : ℕ} (hz : ∀ i < N, z i ∈ 𝒦) : large_parameter_bound_add z N ∈ 𝒦 := by
  induction N with
  | zero => exact h.zero
  | succ N ih => exact h.box _ (ih fun i hi => hz i (by omega)) _ (hz N (by omega))

variable [MulAction residue_coordinate_space X] [IsIsometricSMul residue_coordinate_space X] [SMulCommClass residue_coordinate_space ℝ≥0 X]
theorem mem_polar_cone_of_orthogonal_sums {x : X} (g : ℕ → residue_coordinate_space) (h : ∀ N, matrix_family_bilinear_form (large_parameter_bound_add (fun i => g i • x) N) (g N • x) = 0) : mem_polar_cone_1 x := by
  intro p hp
  refine nonpos_of_linear_le_sqrt (D := isi_100 p * isi_100 x) fun N _ => ?_
  have hn : ∀ i, isi_100 (g i • x) = isi_100 x := fun i => by rw [isi_100, ← pri_109 (g i), _root_.dist_smul, isi_100]
  have h₁ := sum_pairing_le_pairing_sum p (fun i => g i • x) N
  have h₂ : ∀ i, matrix_family_bilinear_form p (g i • x) = matrix_family_bilinear_form x p := fun i => by rw [← hp (g i), bilinear_form_smul_invariant_1, hp, matrix_family_pairing_comm]
  simp only [h₂, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h₁
  rw [mul_assoc, ← norm_sum_eq_mul_sqrt (matrix_norm_nonneg x) hn h]
  exact h₁.trans ((le_abs_self _).trans (abs_bilinear_form_le_1 _ _))

theorem partial_sum_norm_le_mul_sqrt {I σ J} (h : DisjointIndexBlocks ∅ I σ J) {x : X} (hN : mem_polar_cone_1 x) (hx : supported_on_variables I x) {N : ℕ}
    (pos : 0 < N) : isi_100 (large_parameter_bound_add (fun i => σ i • x) N) ≤ isi_100 x * √N := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 pos
  have h₁ := prime_block_error_sq_le h (u := x) (by simpa using hx) pos
  rw [prime_block_empty hx, (mem_polar_cone_iff_pairing_eq_zero x).1 hN, ← isi_100, finite_sequence_average, gauss_valuation_smul, NNReal.coe_inv, NNReal.coe_natCast, mul_pow, inv_pow,
    inv_mul_le_iff₀ (by positivity)] at h₁
  refine (pow_le_pow_iff_left₀ (matrix_norm_nonneg _) (mul_nonneg (matrix_norm_nonneg _) (Real.sqrt_nonneg _)) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt hN'.le]
  refine h₁.trans_eq ?_
  field_simp
end Cone

variable {K : Type} [Field K] {W : NormalizedMeasureAction K} {ι : Type} [Fintype ι]

theorem polar_projection_eq_zero {x : W.M.F} (h : mem_polar_cone_1 x) : x.mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  have inv : ∀ c, admissible_point (Mri_100.const c : W.M.F) := fun c g =>
    Mri_100.ultraproduct_transfer_const _ (W.ratio_multiplier_eq g Unit) ((W.act.hom g).app Unit).map_top' c
  have h₁ := h _ (inv 1)
  have h₂ := h _ (inv (-1))
  rw [matrix_family_pairing_comm, Mri_100.bilinear_form_const_left] at h₁ h₂
  linarith

theorem sum_discrepancy_le (z : ℕ → W.M.F) (S : W.M.Sub ι) (N : ℕ) :
    ∑ i ∈ Finset.range N, subspace_discrepancy (z i) S ≤ subspace_discrepancy (large_parameter_bound_add z N) S := by
  induction N with
  | zero =>
    have e : submodule_level_value (0 : W.M.F) S = 0 := funext fun a => by
      rw [submodule_level_value, Mri_100.zero_step]; split_ifs <;> simp [bottom_weight_eq_zero]
    simp [large_parameter_bound_add, subspace_discrepancy, e]
  | succ N ih => rw [Finset.sum_range_succ, large_parameter_bound_add]; linarith [discrepancy_superadditive (large_parameter_bound_add z N) (z N) S]

theorem discrepancy_smul (g : residue_coordinate_space) (x : W.M.F) (S : W.M.Sub ι) : subspace_discrepancy (g • x) ((W.act.hom g).app ι S) = subspace_discrepancy x S := by
  simp only [subspace_discrepancy, submodule_level_value, W.smul_eq_left_mul_matrix, W.action_step, ← int_102.Hom.map_submodule_pow, ← int_102.Hom.app_inf, W.ratio_multiplier_eq]

theorem supported_of_left_continuous {I : Finset prime_measure_index} {x : configuration_space prime_measure_index} (h : x.FiniteLeftContinuousFiltration I) : supported_on_variables I (W.F x) := fun g _ hg hd => by
  rw [W.smul_eq_left_mul_matrix, W.configuration_map_equivariant g ⟨I, h⟩, h.move_eq_self_of_support hg hd.symm]

theorem fixed_of_disjoint_renaming {I : Finset prime_measure_index} {S : W.M.Sub ι} (hS : int_102.GeneratedSublattice (indexed_subobject_set W I) ι S) :
    ∃ I', Disjoint I I' ∧ ∀ (g : residue_coordinate_space) J, Renaming g.1 J → Disjoint I' J → (W.act.hom g).app ι S = S := by
  have two : ∀ {ι : Type} [Fintype ι] {A B : W.M.Sub ι},
      (∃ I', Disjoint I I' ∧ ∀ (g : residue_coordinate_space) J, Renaming g.1 J → Disjoint I' J → (W.act.hom g).app ι A = A) →
      (∃ I', Disjoint I I' ∧ ∀ (g : residue_coordinate_space) J, Renaming g.1 J → Disjoint I' J → (W.act.hom g).app ι B = B) →
      ∃ I', Disjoint I I' ∧ ∀ (g : residue_coordinate_space) J, Renaming g.1 J → Disjoint I' J →
        (W.act.hom g).app ι A = A ∧ (W.act.hom g).app ι B = B := fun ⟨I₁, d₁, h₁⟩ ⟨I₂, d₂, h₂⟩ =>
    ⟨I₁ ∪ I₂, Finset.disjoint_union_right.2 ⟨d₁, d₂⟩, fun g J hg hd =>
      ⟨h₁ g J hg (Finset.disjoint_union_left.1 hd).1, h₂ g J hg (Finset.disjoint_union_left.1 hd).2⟩⟩
  induction hS with
  | gen h =>
    obtain ⟨I', hd, x, a, -, hx, rfl⟩ := h
    exact ⟨I', hd, fun g J hg blo_104 => congrArg (Mri_100.step · a) (supported_of_left_continuous hx g J hg blo_104)⟩
  | bot => exact ⟨∅, by simp, fun g _ _ _ => int_102.Hom.app_bot _⟩
  | inf _ _ ha hb =>
    exact (two ha hb).imp fun _ h => ⟨h.1, fun g J hg hd => by
      rw [int_102.Hom.app_inf, (h.2 g J hg hd).1, (h.2 g J hg hd).2]⟩
  | sup _ _ ha hb =>
    exact (two ha hb).imp fun _ h => ⟨h.1, fun g J hg hd => by
      rw [int_102.Hom.app_sup, (h.2 g J hg hd).1, (h.2 g J hg hd).2]⟩
  | map t _ ha => exact ha.imp fun _ h => ⟨h.1, fun g J hg hd => by rw [int_102.Hom.map_polynomial_action, h.2 g J hg hd]⟩
  | comap t _ ha => exact ha.imp fun _ h => ⟨h.1, fun g J hg hd => by rw [int_102.Hom.matrix_identity_2, h.2 g J hg hd]⟩

theorem discrepancy_nonpos_of_generated {I : Finset prime_measure_index} {x : W.M.F} (hN : mem_polar_cone_1 x) (hx : supported_on_variables I x) {S : W.M.Sub ι}
    (hS : int_102.GeneratedSublattice (indexed_subobject_set W I) ι S) : subspace_discrepancy x S ≤ 0 := by
  obtain ⟨I', hd, fix⟩ := fixed_of_disjoint_renaming hS
  obtain ⟨σ, J, hσ, blo_104⟩ := exists_flat_measure_of_even_prime_power (Finset.disjoint_empty_left I) I'
  obtain ⟨C, hC, le⟩ := exists_discrepancy_norm_bound S
  refine nonpos_of_linear_le_sqrt (D := C * isi_100 x) fun N pos => ?_
  have e : ∀ i, subspace_discrepancy (σ i • x) S = subspace_discrepancy x S := fun i => by
    rw [← discrepancy_smul (σ i) x S,
      fix (σ i) _ (hσ.exists_coordinate_basis_extension i).renaming.1 (Finset.disjoint_union_right.2 ⟨hd.symm, (blo_104 i).symm⟩)]
  have h₁ := sum_discrepancy_le (fun i => σ i • x) S N
  simp only [e, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h₁
  rw [mul_assoc]
  exact h₁.trans ((le _).trans (mul_le_mul_of_nonneg_left (partial_sum_norm_le_mul_sqrt hσ hN hx pos) hC))

theorem discrepancy_generated_eq_zero {I : Finset prime_measure_index} {x : W.M.F} (hN : mem_polar_cone_1 x) (hx : supported_on_variables I x)
    (ind : ∀ U ∈ indexed_subobject_set W I, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top U) x = 0) {S : W.M.Sub ι} (hS : int_102.GeneratedSublattice (indexed_subobject_set W I) ι S) :
    subspace_discrepancy x S = 0 :=
  discrepancy_zero_of_generated (polar_projection_eq_zero hN) (fun _ _ _ h => discrepancy_nonpos_of_generated hN hx h) (fun U hU => by rw [subspace_discrepancy_eq_bilinear, ind U hU]) hS

theorem pairing_eq_zero_of_prime_support_1 {I : Finset prime_measure_index} {x y : W.M.F} (hN : mem_polar_cone_1 x) (hx : supported_on_variables I x)
    (ind : ∀ U ∈ indexed_subobject_set W I, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top U) x = 0) (hy : finite_prime_integrable_all_steps W I y) : matrix_family_bilinear_form x y = 0 :=
  pairing_zero_of_steps (polar_projection_eq_zero hN) (fun _ hS => discrepancy_generated_eq_zero hN hx ind hS) hy

theorem filtration_intersection_factorization {U : W.M.Sub Unit} {x : W.M.F} (h : ∀ a, eta_100 (U ⊓ x.step a) = eta_100 U * eta_100 (x.step a)) :
    matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top U) x = eta_100 U * x.mul_volume_ball_le_lintegral_of_circle_average := by
  have top : eta_100 (⊤ : W.M.Sub Unit) = 1 := W.mass
  rw [← one_mul x.mul_volume_ball_le_lintegral_of_circle_average, ← Mri_100.bilinear_form_const_left, ← Mri_100.residual_top, Mri_100.step_pairing_eq_integral, Mri_100.step_pairing_eq_integral,
    ← integral_const_mul]
  simp only [val_eq_ratio_multiplier, h, top, top_inf_eq, mul_sub, mul_ite, mul_one, mul_zero]

end Ari_102.PrimeLocalAnalysis
