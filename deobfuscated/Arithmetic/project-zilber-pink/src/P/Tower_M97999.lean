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

theorem rational_block_matrix_weight_bound {S : A.M.Sub ι} {V : A.M.Sub ι'} (hS : A.GeneratedSublattice S) (hV : A.GeneratedSublattice V)
    (t : Matrix κ ι ℚ)
    {g : Matrix ι ι' ℚ} (hg : rational_matrix_height_bound g 1) (h : (V.map g : A.M.Sub ι) ≤ S) {x : ℚ} (hx : 1 ≤ |x|) :
    d.rational_matrix_weight_1 (is_big_o_finset_sum S V) (fromCols t (x • (t * g))) ≤ d.rational_matrix_weight_1 S t + Fin_101.eta_100 V * Real.log |(x : ℝ)| +
      4 * scaled_observable_preserves_invariant_tensors (2 * Fintype.card ι + Fintype.card ι') := by
  classical
  have h_mem_2400 := generated_sublattice_combine hS hV
  have hle : (V.map (t * g) : A.M.Sub κ) ≤ S.map t := by
    rw [← int_102.Sub.ring_map_comp_compatible]; exact int_102.Sub.map_monomial_1 t h
  have h1 := scaled_from_cols_weight_le d hS hV hle hx
  have h2 := subspace_map_comparison d hS h_mem_2400 (t := t) (t' := fromCols t (t * g))
    (g := fromCols (1 : Matrix ι ι ℚ) g)
    (fun k j => by
      rcases j with i | i
      exacts [by simpa using rational_height_identity k i, by simpa using hg k i])
    (by rw [int_102.Sub.map_sum_index_from_cols, int_102.Sub.map_one_1]; exact sup_le le_rfl h)
    (by rw [Matrix.mul_fromCols, Matrix.mul_one, sub_self, int_102.Sub.matrix_preimage_zero]; exact le_top)
    (by rw [int_102.Sub.map_sum_index_from_cols]; exact sup_eq_left.2 hle)
  simp only [Fintype.card_sum, ← add_assoc, ← two_mul] at h2
  linarith [integral_bound_mono_1 (Nat.add_le_add_right (Nat.le_mul_of_pos_left (Fintype.card ι) two_pos)
      (Fintype.card ι')),
    reciprocal_integral_bound_nonneg (2 * Fintype.card ι + Fintype.card ι')]
theorem rational_matrix_weight_submatrix (e : ι ≃ ι') {S : A.M.Sub ι} (hS : A.GeneratedSublattice S) (t : Matrix κ ι' ℚ) :
    d.rational_matrix_weight_1 (exists_perm_iff_constant_on_classes e S) t = d.rational_matrix_weight_1 S (t.submatrix id e) := by
  simpa [Matrix.submatrix_submatrix] using d.matrix_weight_reindex e (Equiv.refl κ) hS (t.submatrix id e)
def fin_sum_unit_equiv_succ (n : ℕ) : Fin n ⊕ Unit ≃ Fin (n + 1) where
  toFun := Sum.elim Fin.castSucc fun _ => Fin.last n
  invFun := Fin.lastCases (.inr ()) .inl
  left_inv := by rintro (i | i) <;> simp
  right_inv i := by cases i using Fin.lastCases <;> simp

abbrev tower_1 (U : ℕ → A.M.Sub Unit) (n : ℕ) : A.M.Sub (Fin (n + 1)) := weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun i => U i
def row (r : ℕ → ℚ) (n : ℕ) : Matrix Unit (Fin (n + 1)) ℚ := fun _ i => r i

private def rational_column (n : ℕ) : Matrix (Fin (n + 1)) Unit ℚ :=
  fun i _ => if i = Fin.last n then 1 else 0

variable {U : ℕ → A.M.Sub Unit} {r : ℕ → ℚ} {x : ℚ}

theorem row_weight_initial (hU : A.GeneratedSublattice (U 0)) (hr : r 0 ≠ 0) :
    d.rational_matrix_weight_1 (tower_1 U 0) (row r 0) = Fin_101.eta_100 (U 0) * Real.log |(r 0 : ℝ)| := by
  have e : tower_1 U 0 = exists_perm_iff_constant_on_classes (Equiv.ofUnique Unit (Fin 1)) (U 0) := ext_apply_of_mem fun y => by
    rw [mem_coordinate_product_iff, mem_reindex_iff]
    simp [Fin.forall_fin_one]
  have height_bihomogeneous_le : (row r 0).submatrix id (Equiv.ofUnique Unit (Fin 1)) = r 0 • 1 := by ext; simp [row]
  rw [e, rational_matrix_weight_submatrix d _ hU, height_bihomogeneous_le, d.rational_weight_bound hU _ hr, d.matrix_log_one hU, int_102.Sub.map_one_1, zero_add]
theorem row_weight_successor (hU : ∀ i, A.GeneratedSublattice (U i)) (anti : Antitone U) (hr : ∀ i, r (i + 1) = x * r i)
    (hx : 1 ≤ |x|) (n : ℕ) :
    d.rational_matrix_weight_1 (tower_1 U (n + 1)) (row r (n + 1)) ≤ d.rational_matrix_weight_1 (tower_1 U n) (row r n) +
      Fin_101.eta_100 (U (n + 1)) * Real.log |(x : ℝ)| + 4 * scaled_observable_preserves_invariant_tensors (2 * (n + 1) + 1) := by
  classical
  have hS : A.GeneratedSublattice (tower_1 U n) := generated_sublattice_product fun j => hU j
  have h_le_562 : tower_1 U (n + 1) = exists_perm_iff_constant_on_classes (fin_sum_unit_equiv_succ (n + 1)) (is_big_o_finset_sum (tower_1 U n) (U (n + 1))) := by
    refine ext_apply_of_mem fun y => ?_
    rw [mem_coordinate_product_iff, Fin.forall_fin_succ', mem_reindex_iff]
    simp only [is_big_o_finset_sum, mem_sum_index_submodule_iff, mem_coordinate_product_iff]
    simp [fin_sum_unit_equiv_succ]
  have height_bihomogeneous_le : (row r (n + 1)).submatrix id (fin_sum_unit_equiv_succ (n + 1)) =
      fromCols (row r n) (x • (row r n * rational_column n)) := by
    ext _ (i | _) <;> simp [row, fin_sum_unit_equiv_succ, rational_column, Matrix.mul_apply, hr]
  have hnorm : rational_matrix_height_bound (rational_column n) 1 := fun i _ => by unfold rational_column; split_ifs <;> simp
  have is_unit_of_matrix_base_change : ((U (n + 1)).map (rational_column n) : A.M.Sub (Fin (n + 1))) ≤ tower_1 U n := by
    rintro _ ⟨v, wed_100, rfl⟩
    refine mem_coordinate_product_iff.2 fun j => ?_
    by_cases hj : j = Fin.last n
    · subst hj
      have e : (fun _ : Unit => arithmeticAction_1 A.M.W (rational_column n) v (Fin.last n)) = v :=
        funext fun u => by cases u; simp [binary_map_apply_eq_sum, rational_column]
      rw [e]
      simpa using anti (Nat.le_succ n) wed_100
    · have e : (fun _ : Unit => arithmeticAction_1 A.M.W (rational_column n) v j) = 0 :=
        funext fun u => by simp [binary_map_apply_eq_sum, rational_column, hj]
      rw [e]
      exact Submodule.zero_mem _
  rw [h_le_562, rational_matrix_weight_submatrix d _ (generated_sublattice_combine hS (hU _)), height_bihomogeneous_le]
  have := rational_block_matrix_weight_bound d hS (hU (n + 1)) (row r n) hnorm is_unit_of_matrix_base_change hx
  simp only [Fintype.card_fin, Fintype.card_unit] at this
  exact this
theorem row_weight_sum_formula (hU : ∀ i, A.GeneratedSublattice (U i)) (anti : Antitone U) (hr₀ : r 0 ≠ 0)
    (hr : ∀ i, r (i + 1) = x * r i)
    (hx : 1 ≤ |x|) (n : ℕ) : d.rational_matrix_weight_1 (tower_1 U n) (row r n) ≤ Fin_101.eta_100 (U 0) * Real.log |(r 0 : ℝ)| +
      (∑ i ∈ Finset.range n, Fin_101.eta_100 (U (i + 1))) * Real.log |(x : ℝ)| +
      n * (4 * scaled_observable_preserves_invariant_tensors (2 * n + 1)) := by
  induction n with
  | zero => rw [row_weight_initial d (hU 0) hr₀]; simp
  | succ n ih =>
    have step := row_weight_successor d hU anti hr hx n
    have hm : (n : ℝ) * (4 * scaled_observable_preserves_invariant_tensors (2 * n + 1)) ≤ n * (4 * scaled_observable_preserves_invariant_tensors (2 * (n + 1) + 1)) := by
      have := integral_bound_mono_1 (show 2 * n + 1 ≤ 2 * (n + 1) + 1 by omega)
      gcongr
    rw [Finset.sum_range_succ]
    push_cast at step hm ⊢
    nlinarith [step, ih, hm]
theorem shifted_step_sum_eq {z : A.M.F} {R : ℕ} (hz : weighted_atlas_transform.is_bounded_integral_filtration z R) :
    ∑ i ∈ Finset.range (2 * R), Fin_101.eta_100 (z.step (((i + 1 : ℕ) : ℝ) - R)) = R + z.mul_volume_ball_le_lintegral_of_circle_average := by
  have h := hz.projection_coloring_eq
  rw [A.mass, mul_one] at h
  rw [← Finset.sum_range_reflect, add_comm (R : ℝ), h]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  congr 2
  rw [show 2 * R - 1 - j + 1 = 2 * R - j by omega, Nat.cast_sub hj.le]
  push_cast
  ring
theorem sum_log_bounds_le (R : ℕ) :
    (2 * R : ℕ) * (4 * scaled_observable_preserves_invariant_tensors (2 * (2 * R) + 1)) ≤ 160 * (R : ℝ) ^ 2 * Real.log (2 * R) := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  unfold scaled_observable_preserves_invariant_tensors
  push_cast
  have h_lt_325 : 0 ≤ Real.log (2 * (2 * (2 * (R : ℝ)) + 1)) := Real.log_nonneg (by linarith)
  have hL : Real.log (2 * (2 * (2 * (R : ℝ)) + 1)) ≤ 4 * Real.log (2 * R) := by
    have e : 4 * Real.log (2 * (R : ℝ)) = Real.log ((2 * R) ^ 4) := by rw [Real.log_pow]; norm_num
    rw [e]
    refine Real.log_le_log (by positivity) ?_
    have h3 : (1 : ℝ) ≤ R ^ 3 := one_le_pow₀ hR1
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ R)
    nlinarith
  have key := mul_le_mul (show 2 * (2 * (R : ℝ)) + 1 ≤ 5 * R by linarith) hL h_lt_325 (by positivity)
  have := mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 8 * R)
  nlinarith
theorem exists_logarithmic_error_bound {z : A.M.F} {R : ℕ} (hfin : A.type_a_weight_parity_condition z) (hz : weighted_atlas_transform.is_bounded_integral_filtration z R) (hx : 1 ≤ |x|) :
    d.rational_matrix_weight_1 (odd_block_subobject z R) (rational_row_matrix x R) ≤
      z.mul_volume_ball_le_lintegral_of_circle_average * Real.log |(x : ℝ)| + 160 * R ^ 2 * Real.log (2 * R) := by
  have hx0 : x ≠ 0 := by rintro rfl; norm_num at hx
  refine (row_weight_sum_formula d (U := fun i => z.step (((i : ℕ) : ℝ) - R))
    (r := fun i => x ^ ((i : ℤ) - R)) (fun i => hfin.2 _)
    (fun i j hij => z.anti (sub_le_sub_right (Nat.cast_le.2 hij) _)) (zpow_ne_zero _ hx0)
    (fun i => by
      rw [show ((i + 1 : ℕ) : ℤ) - R = ((i : ℤ) - R) + 1 by push_cast; ring, zpow_add_one₀ hx0,
        mul_comm])
    hx (2 * R)).trans ?_
  have h0 : Fin_101.eta_100 (z.step (((0 : ℕ) : ℝ) - R)) = 1 := by
    rw [Nat.cast_zero, zero_sub, hz.2.1, Fin_101.rank_top_eq_card, A.mass]; simp
  have hl : Real.log |((x ^ (((0 : ℕ) : ℤ) - R) : ℚ) : ℝ)| = -R * Real.log |(x : ℝ)| := by
    rw [Rat.cast_zpow, abs_zpow, Real.log_zpow]; push_cast; ring
  rw [h0, hl, shifted_step_sum_eq hz]
  linarith [sum_log_bounds_le R]
theorem map_odd_block_eq_top {z : A.M.F} {R : ℕ} (hz : weighted_atlas_transform.is_bounded_integral_filtration z R) (hx : x ≠ 0) :
    ((odd_block_subobject z R).map (rational_row_matrix x R) : A.M.Sub Unit) = ⊤ := by
  classical
  unfold DenseRationalPlaceSystem.odd_block_subobject
  refine le_antisymm (fun _ _ => subfield_condition_top _) fun w _ => ?_
  refine int_102.Sub.variable_pow_eq_sum_iff_map.2 ⟨fun i => if i = 0 then (x ^ (R : ℤ)) • w () else 0,
    mem_coordinate_product_iff.2 fun j => ?_, ?_⟩
  · by_cases hj : j = 0
    · subst hj
      have e : (((0 : Fin (2 * R + 1)) : ℕ) : ℝ) - R = -R := by simp
      rw [e, hz.2.1]
      exact subfield_condition_top _
    · simp only [hj, ↓reduceIte]
      exact Submodule.zero_mem _
  · funext u
    cases u
    simp [binary_map_apply_eq_sum, rational_row_matrix, smul_smul, inv_mul_cancel₀ (pow_ne_zero R hx)]
end PrimeMatrixFamilies
end Ari_102
