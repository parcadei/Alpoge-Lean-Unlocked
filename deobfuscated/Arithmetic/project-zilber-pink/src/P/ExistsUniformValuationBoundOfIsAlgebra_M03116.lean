import P.ShiftedCommutatorSandwichEqZero_M54720

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace ArithmeticMatrix.matrix_index_condition
open Matrix Complex finite_scale_index
open SiegelGeometry (power_series_order_ideal upper_half_plane_relation WittCoordinateLift PlaceSpecialization exi_130 complex_of_rooted_direction_system coefficientNorm_1 derivation_to_triples stacked_period_matrix)
open SiegelGeometry.holds_for_admissible_forms (scalar_tower_polynomial_comparison sym)
open is_admissible_matrix (bounded_aeval_of_common_denominator bilinear_operation_bound block_coordinate_linearity_and_recovery exists_action_period_matrix_bound upper_half_plane_action_laws exists_nonzero_twisted_power_sum local_component_lifting elliptic_quotient_parameter is_semisimple_ad_of_commuting theta_coordinate_value_pow_four_transform is_projective_tensor_power IteratedIdealBounds spe_100)
variable {ι a b c d : Type} {z : ι → ℝ} {R : Subalgebra ℂ (ι → ℂ)} {g r : ℕ}
theorem up {C X : ℝ} {N N' : ℕ} (h : N ≤ N') : C * (1 + |X|) ^ N ≤ |C| * (1 + |X|) ^ N' :=
  mul_le_mul (le_abs_self C) (pow_le_pow_right₀ (by simp) h) (by positivity) (abs_nonneg C)
def Int_100 (z : ι → ℝ) : Subalgebra ℂ (ι → ℂ) where
  carrier := {f | ∃ (C : ℝ) (N : ℕ), ∀ t, ‖f t‖ ≤ C * (1 + |z t|) ^ N}
  mul_mem' := fun ⟨C, N, h⟩ ⟨C', N', h'⟩ => ⟨C * C', N + N', fun t => (norm_mul_le _ _).trans
    ((mul_le_mul (h t) (h' t) (norm_nonneg _) ((norm_nonneg _).trans (h t))).trans_eq (by ring))⟩
  add_mem' := fun ⟨C, N, h⟩ ⟨C', N', h'⟩ => ⟨|C| + |C'|, N + N', fun t => (norm_add_le _ _).trans
    ((add_le_add ((h t).trans (up (N.le_add_right N'))) ((h' t).trans (up (N'.le_add_left N)))).trans_eq (by ring))⟩
  algebraMap_mem' c := ⟨‖c‖, 0, fun t => by simp⟩
def IntegralFieldRealization (z X : ι → ℝ) : Prop := (fun t => (X t : ℂ)) ∈ Int_100 z
theorem cont_diff_at_smul_fderiv_apply [Fintype a] {f : a → ι → ℂ} (h : ∀ k, f k ∈ R) : (fun t => ∑ k, f k t) ∈ R := Finset.sum_fn _ f ▸ sum_mem fun k _ => h k
variable {X Y : ι → ℝ} {f : ι → ℂ}
theorem IntegralFieldRealization.le (h : IntegralFieldRealization z X) (e : ∀ t, ‖f t‖ ≤ X t) : f ∈ Int_100 z :=
  h.imp fun _ h => h.imp fun _ h t => (e t).trans ((le_abs_self _).trans ((norm_real _).ge.trans (h t)))
theorem galois_valuation_estimate (h : f ∈ Int_100 z) : IntegralFieldRealization z fun t => ‖f t‖ := h.imp fun _ h => h.imp fun _ h t => by simpa using h t
theorem IntegralFieldRealization.add (h : IntegralFieldRealization z X) (h' : IntegralFieldRealization z Y) : IntegralFieldRealization z fun t => X t + Y t := by simp only [IntegralFieldRealization, ofReal_add]; exact add_mem h h'
theorem exists_denominator_dual_derivation_basis (x : ℝ) : IntegralFieldRealization z fun _ => x := (Int_100 z).algebraMap_mem _
theorem IntegralFieldRealization.pol_100 [Fintype a] {X : a → ι → ℝ} (h : ∀ k, IntegralFieldRealization z (X k)) : IntegralFieldRealization z fun t => ∑ k, X k t := by simpa only [IntegralFieldRealization, ofReal_sum] using cont_diff_at_smul_fderiv_apply h
theorem IntegralFieldRealization.exists_uniform_valuation_bound_of_is_algebraic (h : IntegralFieldRealization z X) (C : ℝ) (N : ℕ) : IntegralFieldRealization z fun t => C * X t ^ N := by
  simp only [IntegralFieldRealization, ofReal_mul, ofReal_pow]; exact mul_mem (exists_denominator_dual_derivation_basis C) (pow_mem h N)
theorem integral_field_realization_norm_of_coords [Fintype a] {p : ι → a → ℂ} (h : ∀ k, (fun t => p t k) ∈ Int_100 z) : IntegralFieldRealization z fun t => ‖p t‖ := (IntegralFieldRealization.pol_100 fun k => galois_valuation_estimate (h k)).le fun t => by
  rw [norm_real, norm_norm]
  exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => Finset.single_le_sum (fun k _ => norm_nonneg (p t k)) (Finset.mem_univ k)
def InvolutionPreservingRepresentation (R : Subalgebra ℂ (ι → ℂ)) (F : ι → Matrix a b ℂ) : Prop := ∀ i j, (fun t => F t i j) ∈ R
variable {F F' : ι → Matrix a b ℂ}
theorem InvolutionPreservingRepresentation.mul [Fintype b] {F' : ι → Matrix b c ℂ} (h : InvolutionPreservingRepresentation R F) (h' : InvolutionPreservingRepresentation R F') : InvolutionPreservingRepresentation R fun t => F t * F' t :=
  fun i j => cont_diff_at_smul_fderiv_apply fun k => mul_mem (h i k) (h' k j)
theorem InvolutionPreservingRepresentation.real_imag_entry_realizations (h : InvolutionPreservingRepresentation (Int_100 z) F) (i j) : IntegralFieldRealization z (fun t => (F t).map re i j) ∧ IntegralFieldRealization z fun t => (F t).map im i j :=
  ⟨(galois_valuation_estimate (h i j)).le fun _ => (norm_real _).trans_le (abs_re_le_norm _), (galois_valuation_estimate (h i j)).le fun _ => (norm_real _).trans_le (abs_im_le_norm _)⟩
theorem residue_bound_le_log_mean_abs [Fintype a] [Fintype b] {f : a → b → ℝ} (h : ∀ i j, 0 ≤ f i j) (i j) : f i j ≤ ∑ i, ∑ j, f i j :=
  (Finset.single_le_sum (fun j _ => h i j) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => h i j) (Finset.mem_univ i))
theorem normalized_ratio_partial_coeff {Y : transform_compatible g ℝ} (h : Y.PosDef) (i j) : |Y i j| ≤ Y i i + Y j j := by
  have a := h.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have b := h.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  have s : Y j i = Y i j := congrFun (congrFun h.1 i) j
  simp [mulVec_add, mulVec_sub, s] at a b
  exact abs_le.2 ⟨by linarith [h.diag_pos (i := i), h.diag_pos (i := j)], by linarith [h.diag_pos (i := i), h.diag_pos (i := j)]⟩
theorem exists_nonzero_bounded_relation {Y : transform_compatible g ℝ} (h : Y.PosDef) {B : ℝ} (p : 0 < B) (b : ∑ i, ∑ j, |Y⁻¹ i j| ≤ B) (m : complex_coordinate_condition g ℝ) : m ⬝ᵥ m ≤ B * (m ⬝ᵥ Y *ᵥ m) := by
  have a := h.posSemidef.dotProduct_mulVec_nonneg (B • m - Y⁻¹ *ᵥ m)
  have e : Y *ᵥ Y⁻¹ *ᵥ m = m := by rw [mulVec_mulVec, mul_nonsing_inv _ h.det_pos.ne'.isUnit, one_mulVec]
  have s : (Y⁻¹ *ᵥ m) ⬝ᵥ Y *ᵥ m = m ⬝ᵥ m := by rw [dotProduct_mulVec, ← mulVec_transpose, show Yᵀ = Y from h.1, e]
  have q : ∀ i, m i * m i ≤ m ⬝ᵥ m := fun i => Finset.single_le_sum (fun k _ => mul_self_nonneg (m k)) (Finset.mem_univ i)
  have k : (Y⁻¹ *ᵥ m) ⬝ᵥ m ≤ (∑ i, ∑ j, |Y⁻¹ i j|) * (m ⬝ᵥ m) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_mul, mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => (le_abs_self _).trans ?_
    rw [mul_assoc, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by nlinarith [q i, q j, mul_self_nonneg (m i + m j)],
      by nlinarith [q i, q j, mul_self_nonneg (m i - m j)]⟩) (abs_nonneg _)
  simp only [star_trivial, mulVec_sub, mulVec_smul, e, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, s, smul_eq_mul] at a
  have n : 0 ≤ m ⬝ᵥ m := Finset.sum_nonneg fun k _ => mul_self_nonneg (m k)
  exact le_of_mul_le_mul_left (by nlinarith [mul_le_mul_of_nonneg_right b n]) p
theorem scaled_from_cols_weight_le {G : ℕ} {τ : WittCoordinateLift G} (h : τ.IsSymm) : sym (scalar_tower_polynomial_comparison τ) = τ := by
  ext i j
  simp only [sym, scalar_tower_polynomial_comparison, of_apply]
  split_ifs
  exacts [rfl, h.apply i j]
theorem involution_preserving_of_basis {τ : ι → WittCoordinateLift g} (m : ∀ t, τ t ∈ exi_130 g) (h : ∀ i j, IntegralFieldRealization z fun t => complex_of_rooted_direction_system (τ t) i j) : InvolutionPreservingRepresentation (Int_100 z) τ := by
  have y : InvolutionPreservingRepresentation (Int_100 z) fun t => exists_nonzero_twisted_power_sum ((τ t).map im) := fun i j =>
    ((galois_valuation_estimate (h (.inl i) (.inr i))).add (galois_valuation_estimate (h (.inl j) (.inr j)))).le fun t => by
      have k : ∀ i, (τ t).map im i i ≤ ‖(complex_of_rooted_direction_system (τ t) (.inl i) (.inr i) : ℂ)‖ := fun i => by
        have := ((m t).2.inv.posSemidef.mul_mul_conjTranspose_same ((τ t).map re)).diag_nonneg (i := i)
        rw [show ((τ t).map re)ᴴ = (τ t).map re from (m t).1.map re] at this
        exact (le_add_of_nonneg_right this).trans ((neg_neg _).ge.trans ((neg_le_abs _).trans (norm_real _).ge))
      exact (norm_real _).trans_le ((normalized_ratio_partial_coeff (m t).2 i j).trans (add_le_add (k i) (k j)))
  have x := InvolutionPreservingRepresentation.mul (F := fun t => exists_nonzero_twisted_power_sum ((τ t).map re * ((τ t).map im)⁻¹)) (fun i j => h (.inl i) (.inl j)) y
  intro i j
  convert add_mem (x i j) ((Int_100 z).smul_mem (y i j) I) using 2 with t
  change _ = (exists_nonzero_twisted_power_sum _ * exists_nonzero_twisted_power_sum _ : WittCoordinateLift g) i j + _
  rw [← matrix_map_mul_1, nonsing_inv_mul_cancel_right _ _ (m t).2.det_pos.ne'.isUnit]
  simp [exists_nonzero_twisted_power_sum, mul_comm I]
theorem scaled_span_pow_mul_mem (M : block_coordinate_linearity_and_recovery) (lie_word_functional_list : exists_action_period_matrix_bound) (analytic_index_list_1 : upper_half_plane_action_laws) {T : ι → WittCoordinateLift (g + r)} (m : ∀ t, T t ∈ theta_coordinate_value_pow_four_transform g r) (h : InvolutionPreservingRepresentation (Int_100 z) fun t => is_admissible_matrix.transfer_invariant_valuation_predicate (T t))
    {S : IteratedIdealBounds r ℝ} (s : ∀ t, (is_semisimple_ad_of_commuting (T t)).map im = S) {F} (hF : is_admissible_matrix.holds_for_admissible_forms.analytic_form_condition F) : (fun t => F (scalar_tower_polynomial_comparison (T t))) ∈ Int_100 z := by
  have k := h.real_imag_entry_realizations
  simp only [fun t => (transfer_valuation_conditions M analytic_index_list_1 (m t)).1, fun t => (transfer_valuation_conditions M analytic_index_list_1 (m t)).2] at k
  have c : ∀ i j, IntegralFieldRealization z fun t => complex_of_rooted_direction_system (local_component_lifting (T t)) i j := fun i j => by simpa only [specialize_left_left] using (k (spe_100 g r (.inl i)) (spe_100 g r (.inl j))).1
  have v : InvolutionPreservingRepresentation (Int_100 z) fun t => exists_nonzero_twisted_power_sum (elliptic_quotient_parameter (T t)) := fun i j => show IntegralFieldRealization z fun t => elliptic_quotient_parameter (T t) i j by
    simpa only [specialize_rename_apply] using (k (spe_100 g r (.inl i)) (spe_100 g r (.inr (.inr j)))).2
  have τ := involution_preserving_of_basis (fun t => (m t).2) c
  have σ : InvolutionPreservingRepresentation (Int_100 z) fun t => is_semisimple_ad_of_commuting (T t) := fun i j => by
    convert add_mem ((Int_100 z).smul_mem (k (spe_100 g r (.inr (.inl i))) (spe_100 g r (.inr (.inr j)))).2 2⁻¹) ((Int_100 z).algebraMap_mem (S i j * I))
      using 2 with t
    simp [bounded_aeval_of_common_denominator, is_admissible_matrix.eval_sum_elim_eq_algebra_map_mul, ← s t]
  have w := InvolutionPreservingRepresentation.mul (F := fun t => derivation_to_triples (local_component_lifting (T t))) (by
    rintro i (j | j)
    exacts [(Int_100 z).algebraMap_mem _, neg_mem (τ i j)]) v
  have u := InvolutionPreservingRepresentation.mul (F := fun t => (exists_nonzero_twisted_power_sum (elliptic_quotient_parameter (T t)).toRows₂)ᵀ) (fun i j => v (.inr j) i) w
  have u' := InvolutionPreservingRepresentation.mul (F := fun t => (derivation_to_triples (local_component_lifting (T t)) * exists_nonzero_twisted_power_sum (elliptic_quotient_parameter (T t)))ᵀ) (F' := fun t => exists_nonzero_twisted_power_sum (elliptic_quotient_parameter (T t)).toRows₂) (fun i j => w j i)
    fun i j => v (.inr i) j
  have a : InvolutionPreservingRepresentation (Int_100 z) T := fun i j => by
    rw [funext fun t => congrFun (congrFun ((lie_word_functional_list g r).1 _ (m t)).1.symm i) j]
    obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;> obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j <;>
      simp only [is_admissible_matrix.field_range_le_of_ratios_generate, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
    exacts [τ i j, w i j, w j i, sub_mem (σ i j) ((Int_100 z).smul_mem (add_mem (u i j) (u' i j)) _)]
  obtain ⟨-, C, N, hF⟩ := hF
  refine ((((exists_denominator_dual_derivation_basis (1 + ∑ i, ∑ j, Real.exp |S i j|)).add (.pol_100 fun i => .pol_100 fun j => galois_valuation_estimate (a i j))).add
    (.pol_100 fun i => .pol_100 fun j => galois_valuation_estimate (c (.inr i) (.inl j)))).exists_uniform_valuation_bound_of_is_algebraic C N).le fun t => ?_
  have p1 : 0 ≤ ∑ i, ∑ j, Real.exp |S i j| := by positivity
  have p2 : 0 ≤ ∑ i, ∑ j, ‖T t i j‖ := by positivity
  have projection_eq_of_bracket_eq_zero : 0 ≤ ∑ i, ∑ j, ‖(complex_of_rooted_direction_system (local_component_lifting (T t)) (.inr i) (.inl j) : ℂ)‖ := by positivity
  have q := residue_bound_le_log_mean_abs fun i j => norm_nonneg (T t i j)
  refine hF _ ((scaled_from_cols_weight_le (m t).1).symm ▸ m t :) _ (by linarith) ?_
  rw [is_admissible_matrix.holds_for_admissible_forms.invariant_form_bound, SiegelGeometry.holds_for_admissible_forms.PolynomialExpressionBound, scaled_from_cols_weight_le (m t).1, scaled_from_cols_weight_le (τ := local_component_lifting (T t)) (m t).2.1]
  refine ⟨⟨fun p => (q _ _).trans (by linarith), exists_nonzero_bounded_relation (m t).2.2 (by linarith) ?_⟩, fun p => (q _ _).trans (by linarith), fun i j => ?_⟩
  · simp only [norm_real]
    exact le_add_of_nonneg_left (by linarith)
  · rw [show (is_semisimple_ad_of_commuting (T t) i j).im = S i j from congrFun (congrFun (s t) i) j]
    linarith [residue_bound_le_log_mean_abs (fun i j => (Real.exp_pos |S i j|).le) i j]
end ArithmeticMatrix.matrix_index_condition
