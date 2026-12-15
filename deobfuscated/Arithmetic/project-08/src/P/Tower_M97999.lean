module

public import P.FinitePolynomialSystemEstimate_M44771
public import P.ResidueWeightEqSucc_M71103

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace Ari_102
namespace PrimeMatrixFamilies
open DenseRationalPlaceSystem int_102.Sub Matrix
open MetricCone (matrix_family_bilinear_form matrix_family_pairing_comm)
variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]

theorem rational_block_matrix_weight_bound {S : A.M.Sub ι} {V : A.M.Sub ι'} (hS : A.GeneratedSublattice S) (hV : A.GeneratedSublattice V) (t : Matrix κ ι ℚ)
    {g : Matrix ι ι' ℚ} (hg : rational_matrix_height_bound g 1) (h : (V.map g : A.M.Sub ι) ≤ S) {x : ℚ} (hx : 1 ≤ |x|) :
    d.rational_matrix_weight_1 (is_big_o_finset_sum S V) (fromCols t (x • (t * g))) ≤ d.rational_matrix_weight_1 S t + Fin_101.eta_100 V * Real.log |(x : ℝ)| +
      4 * scaled_observable_preserves_invariant_tensors (2 * Fintype.card ι + Fintype.card ι') := by
  classical
  have le : V.map (t * g) ≤ S.map t := (int_102.Sub.ring_map_comp_compatible t g V).ge.trans (map_monomial_1 t h)
  have add := compare_compatible_matrix_images d hS (generated_sublattice_combine hS hV) (t := t) (t' := fromCols t (t * g)) (g := fromCols 1 g) one_pos
    (by rintro k (i | i); exacts [rational_height_identity k i, hg k i])
    (by rw [map_sum_index_from_cols, int_102.Sub.map_one_1]; exact sup_le le_rfl h)
    (by rw [mul_fromCols, Matrix.mul_one, sub_self, matrix_preimage_zero]; exact le_top)
    (by rw [map_sum_index_from_cols, sup_eq_left.2 le])
  have raise := scaled_from_cols_weight_le d hS hV le hx
  have := integral_bound_mono_1 (show Fintype.card ι + Fintype.card ι' ≤ 2 * Fintype.card ι + Fintype.card ι' by omega)
  rw [Real.log_one, mul_zero, add_zero, Fintype.card_sum, ← add_assoc, ← two_mul] at add
  linarith

theorem rational_matrix_weight_submatrix (e : ι ≃ ι') {S : A.M.Sub ι} (hS : A.GeneratedSublattice S) (t : Matrix κ ι' ℚ) :
    d.rational_matrix_weight_1 (exists_perm_iff_constant_on_classes e S) t = d.rational_matrix_weight_1 S (t.submatrix id e) := by
  rw [← d.matrix_weight_reindex e (Equiv.refl κ) hS]
  congr 1
  ext k i
  simp

def fin_sum_unit_equiv_succ (n : ℕ) : Fin n ⊕ Unit ≃ Fin (n + 1) where
  toFun := Sum.elim Fin.castSucc fun _ => Fin.last n
  invFun := Fin.lastCases (.inr ()) .inl
  left_inv := by rintro (i | i) <;> simp
  right_inv i := by cases i using Fin.lastCases <;> simp

abbrev tower_1 (U : ℕ → A.M.Sub Unit) (n : ℕ) : A.M.Sub (Fin (n + 1)) := weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun i => U i
def row (r : ℕ → ℚ) (n : ℕ) : Matrix Unit (Fin (n + 1)) ℚ := fun _ i => r i

variable {U : ℕ → A.M.Sub Unit} {r : ℕ → ℚ} {x : ℚ}

theorem row_weight_initial (hU : A.GeneratedSublattice (U 0)) (hr : r 0 ≠ 0) :
    d.rational_matrix_weight_1 (tower_1 U 0) (row r 0) = Fin_101.eta_100 (U 0) * Real.log |(r 0 : ℝ)| := by
  have e₁ : tower_1 U 0 = exists_perm_iff_constant_on_classes (Equiv.ofUnique Unit (Fin 1)) (U 0) := ext_apply_of_mem fun y => by
    rw [mem_coordinate_product_iff, mem_reindex_iff, Fin.forall_fin_one]; rfl
  have e₂ : (row r 0).submatrix id (Equiv.ofUnique Unit (Fin 1)) = r 0 • 1 := by
    ext k i; simp [row]
  rw [e₁, rational_matrix_weight_submatrix d _ hU, e₂, d.rational_weight_bound hU _ hr, d.matrix_log_one hU, int_102.Sub.map_one_1, zero_add]

theorem row_weight_successor (hU : ∀ i, A.GeneratedSublattice (U i)) (anti : Antitone U) (hr : ∀ i, r (i + 1) = x * r i)
    (hx : 1 ≤ |x|) (n : ℕ) : d.rational_matrix_weight_1 (tower_1 U (n + 1)) (row r (n + 1)) ≤ d.rational_matrix_weight_1 (tower_1 U n) (row r n) +
      Fin_101.eta_100 (U (n + 1)) * Real.log |(x : ℝ)| + 4 * scaled_observable_preserves_invariant_tensors (2 * (n + 1) + 1) := by
  let g : Matrix (Fin (n + 1)) Unit ℚ := Matrix.of fun i _ => if i = Fin.last n then 1 else 0
  have hT : A.GeneratedSublattice (tower_1 U n) := generated_sublattice_product fun _ => hU _
  have e₁ : tower_1 U (n + 1) = exists_perm_iff_constant_on_classes (fin_sum_unit_equiv_succ (n + 1)) (is_big_o_finset_sum (tower_1 U n) (U (n + 1))) := ext_apply_of_mem fun y => by
    rw [mem_coordinate_product_iff, mem_reindex_iff, mem_sum_index_submodule_iff, mem_coordinate_product_iff, Fin.forall_fin_succ']; rfl
  have e₂ : (row r (n + 1)).submatrix id (fin_sum_unit_equiv_succ (n + 1)) = fromCols (row r n) (x • (row r n * g)) := by
    ext k (i | i) <;> simp [row, fin_sum_unit_equiv_succ, g, mul_apply, hr]
  have hg : rational_matrix_height_bound g 1 := fun k i => by simp only [g, of_apply]; split_ifs <;> simp
  have le : (U (n + 1)).map g ≤ tower_1 U n := by
    rintro _ ⟨u, hu, rfl⟩
    refine mem_coordinate_product_iff.2 fun j => ?_
    by_cases h : j = Fin.last n
    · have : (fun _ : Unit => arithmeticAction_1 A.M.W g u j) = u := by ext; simp [binary_map_apply_eq_sum, g, h]
      rw [this, h]
      exact anti n.le_succ hu
    · have : (fun _ : Unit => arithmeticAction_1 A.M.W g u j) = 0 := by ext; simp [binary_map_apply_eq_sum, g, h]
      rw [this]
      exact (U j).1.zero_mem
  have := rational_block_matrix_weight_bound d hT (hU (n + 1)) (row r n) hg le hx
  rwa [Fintype.card_fin, Fintype.card_unit, ← e₂, ← rational_matrix_weight_submatrix d _ (generated_sublattice_combine hT (hU _)), ← e₁] at this

theorem row_weight_sum_formula (hU : ∀ i, A.GeneratedSublattice (U i)) (anti : Antitone U) (hr₀ : r 0 ≠ 0) (hr : ∀ i, r (i + 1) = x * r i)
    (hx : 1 ≤ |x|) (n : ℕ) : d.rational_matrix_weight_1 (tower_1 U n) (row r n) ≤ Fin_101.eta_100 (U 0) * Real.log |(r 0 : ℝ)| +
      (∑ i ∈ Finset.range n, Fin_101.eta_100 (U (i + 1))) * Real.log |(x : ℝ)| + n * (4 * scaled_observable_preserves_invariant_tensors (2 * n + 1)) := by
  induction n with
  | zero => simp [row_weight_initial d (hU 0) hr₀]
  | succ n ih =>
    have step := row_weight_successor d hU anti hr hx n
    have mono := mul_le_mul_of_nonneg_left (integral_bound_mono_1 (show 2 * n + 1 ≤ 2 * (n + 1) + 1 by omega)) n.cast_nonneg
    rw [Finset.sum_range_succ, Nat.cast_succ]
    linarith

theorem shifted_step_sum_eq {z : A.M.F} {R : ℕ} (hz : weighted_atlas_transform.is_bounded_integral_filtration z R) :
    ∑ i ∈ Finset.range (2 * R), Fin_101.eta_100 (z.step (((i + 1 : ℕ) : ℝ) - R)) = R + z.mul_volume_ball_le_lintegral_of_circle_average := by
  have high : ∀ a > (R : ℝ), z.step a = ⊥ := fun a ha => by
    have : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
    rw [hz.1 a, ← le_bot_iff, ← hz.2.2]
    exact z.anti (by exact_mod_cast this)
  have linear_functional_bound_of_thresholds := Mri_100.pairing_eq_integral_add_boundary R.cast_nonneg hz.2.1 high (Mri_100.const 1)
  have compact_product_measure_estimate := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (n := 2 * R)
    (a := fun k => (k : ℝ) - R) (f := fun a => matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (z.step a)) (Mri_100.const 1))
    fun k _ => Mri_100.interval_integrable_step_pairing _ _ _ _
  have local_sq_error_cutoff_estimate : ∀ k : ℕ, ∫ a in ((k : ℝ) - R)..((k + 1 : ℕ) - R), matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (z.step a)) (Mri_100.const 1) =
      Fin_101.eta_100 (z.step (((k + 1 : ℕ) : ℝ) - R)) := fun k => by
    rw [intervalIntegral.integral_of_le (by push_cast; linarith),
      setIntegral_congr_fun (g := fun _ => Fin_101.eta_100 (z.step (((k + 1 : ℕ) : ℝ) - R))) measurableSet_Ioc]
    · simp
    · intro a ha
      have : ⌈a⌉ = (k + 1 : ℕ) - R := Int.ceil_eq_iff.2 (by push_cast at ha ⊢; exact ⟨by linarith [ha.1], ha.2⟩)
      simp only [matrix_family_pairing_comm _ (Mri_100.const 1), Mri_100.bilinear_form_const_left, Mri_100.residual_total_eq_val, one_mul]
      rw [hz.1 a, this, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Fin_101.val_eq_ratio_multiplier]
  have mass : paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 := A.mass
  simp only [local_sq_error_cutoff_estimate] at compact_product_measure_estimate
  rw [matrix_family_pairing_comm, Mri_100.bilinear_form_const_left, Mri_100.average_const_1, mass] at linear_functional_bound_of_thresholds
  rw [compact_product_measure_estimate, Nat.cast_zero, zero_sub, Nat.cast_mul, Nat.cast_two, two_mul, add_sub_cancel_right]
  linarith

theorem sum_log_bounds_le (R : ℕ) : (2 * R : ℕ) * (4 * scaled_observable_preserves_invariant_tensors (2 * (2 * R) + 1)) ≤ 160 * (R : ℝ) ^ 2 * Real.log (2 * R) := by
  rcases R.eq_zero_or_pos with rfl | hR
  · simp
  have h : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h₁ : Real.log (2 * (4 * R + 1)) ≤ 4 * Real.log (2 * R) := by
    have : (R : ℝ) ≤ R ^ 4 := le_self_pow₀ h (by norm_num)
    calc Real.log (2 * (4 * R + 1)) ≤ Real.log ((2 * R) ^ 4) := Real.log_le_log (by positivity) (by linarith)
      _ = 4 * Real.log (2 * R) := by rw [Real.log_pow]; norm_num
  have h₂ : 0 ≤ Real.log (2 * R) := Real.log_nonneg (by linarith)
  have h₃ : scaled_observable_preserves_invariant_tensors (2 * (2 * R) + 1) ≤ 5 * R * (4 * Real.log (2 * R)) := by
    have : ((2 * (2 * R) + 1 : ℕ) : ℝ) = 4 * R + 1 := by push_cast; ring
    rw [scaled_observable_preserves_invariant_tensors, this]
    exact mul_le_mul (by linarith) h₁ (Real.log_nonneg (by linarith)) (by positivity)
  push_cast
  nlinarith

theorem exists_logarithmic_error_bound {z : A.M.F} {R : ℕ} (hfin : A.type_a_weight_parity_condition z) (hz : weighted_atlas_transform.is_bounded_integral_filtration z R) (hx : 1 ≤ |x|) :
    d.rational_matrix_weight_1 (odd_block_subobject z R) (rational_row_matrix x R) ≤ z.mul_volume_ball_le_lintegral_of_circle_average * Real.log |(x : ℝ)| + 160 * R ^ 2 * Real.log (2 * R) := by
  have hx₀ : x ≠ 0 := by rintro rfl; norm_num at hx
  have := row_weight_sum_formula d (U := fun i => z.step ((i : ℝ) - R)) (r := fun i => x ^ ((i : ℤ) - R))
    (fun _ => hfin.2 _) (fun i j h => z.anti (sub_le_sub_right (Nat.cast_le.2 h) _)) (zpow_ne_zero _ hx₀)
    (fun i => by rw [Nat.cast_succ, add_sub_right_comm, zpow_add_one₀ hx₀, mul_comm]) hx (2 * R)
  have mass : Fin_101.eta_100 (⊤ : A.M.Sub Unit) = 1 := A.mass
  have height_margin_inequality := sum_log_bounds_le R
  simp only [Nat.cast_zero, zero_sub, hz.2.1, mass, shifted_step_sum_eq hz, Rat.cast_zpow, abs_zpow, Real.log_zpow,
    Int.cast_neg, Int.cast_natCast] at this
  change d.rational_matrix_weight_1 (odd_block_subobject z R) (rational_row_matrix x R) ≤ _ at this
  linarith

theorem map_odd_block_eq_top {z : A.M.F} {R : ℕ} (hz : weighted_atlas_transform.is_bounded_integral_filtration z R) (hx : x ≠ 0) :
    ((odd_block_subobject z R).map (rational_row_matrix x R) : A.M.Sub Unit) = ⊤ := by
  refine top_le_iff.1 fun y _ => ⟨Pi.single 0 (x ^ (R : ℤ) • y ()), mem_coordinate_product_iff.2 fun j => ?_, ?_⟩
  · by_cases h : j = 0
    · simp only [h, Fin.val_zero, Nat.cast_zero, zero_sub, hz.2.1]
      exact subfield_condition_top _
    · rw [Pi.single_eq_of_ne h]
      exact Submodule.zero_mem _
  · ext k
    rw [binary_map_apply_eq_sum, Finset.sum_eq_single 0 (fun j _ h => by rw [Pi.single_eq_of_ne h, smul_zero]) (by simp)]
    simp [rational_row_matrix, smul_smul, hx]

end PrimeMatrixFamilies
end Ari_102
