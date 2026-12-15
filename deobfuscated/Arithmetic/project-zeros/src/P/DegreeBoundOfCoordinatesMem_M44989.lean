module
public import P.CompactChartDensityGluing_M69642
public import P.ImageTopEqPower_M50779
import P.GeneratedSupAndBound_M08141
import P.LinearFormMatrixEntry_M89775

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100

theorem reciprocal_integral_bound_nonneg (m : ℕ) : 0 ≤ scaled_observable_preserves_invariant_tensors m := by
  rcases Nat.eq_zero_or_pos m with rfl | h
  · simp [scaled_observable_preserves_invariant_tensors]
  · have : (1 : ℝ) ≤ m := by exact_mod_cast h
    exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
theorem integral_bound_mono_1 : Monotone scaled_observable_preserves_invariant_tensors := by
  intro a b hab
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa [scaled_observable_preserves_invariant_tensors] using reciprocal_integral_bound_nonneg b
  have h1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have h2 : (a : ℝ) ≤ b := by exact_mod_cast hab
  exact mul_le_mul h2 (Real.log_le_log (by linarith) (by linarith)) (Real.log_nonneg (by linarith))
    (by linarith)
theorem matrix_denominator_pos {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) : 0 < rational_matrix_denominator t := has_hilbert_growth.matrix_denominator_pos t
theorem cast_clear_denominators {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) :
    cast_int_matrix ℚ (clear_matrix_denominators t) = (rational_matrix_denominator t : ℚ) • t := has_hilbert_growth.cast_clear_denominators t

namespace SubspaceDegree
open DenseRationalPlaceSystem has_hilbert_growth
variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
  {S S' : A.M.Sub ι}

theorem degree_bound_of_coordinates_mem : d.deg (⊥ : A.M.Sub ι) = 0 := has_hilbert_growth.degree_bound_of_coordinates_mem d
theorem degree_top_1 : d.deg (⊤ : A.M.Sub ι) = 0 := has_hilbert_growth.degree_top_1 d
theorem sum_transform_degree {U : ι → A.M.Sub Unit} (h : ∀ j, A.GeneratedSublattice (U j)) : d.deg (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U) = ∑ j, d.deg (U j) :=
  has_hilbert_growth.sum_transform_degree d h
theorem degree_product_eq_sum {J : Type} [Fintype J] {S : J → A.M.Sub ι} (h : ∀ j, A.GeneratedSublattice (S j)) :
    d.deg (int_102.Sub.wei_100 S : A.M.Sub (ι × J)) = ∑ j, d.deg (S j) := has_hilbert_growth.degree_product_eq_sum d J S h

private theorem rat_cast_ne_zero {κ ι : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) : (rational_matrix_denominator t : ℚ) ≠ 0 := by
  exact_mod_cast (has_hilbert_growth.matrix_denominator_pos t).ne'
private theorem matrix_denominator_cast_ne_zero {κ ι : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) : (rational_matrix_denominator t : ℤ) ≠ 0 := by
  exact_mod_cast (has_hilbert_growth.matrix_denominator_pos t).ne'

private theorem clear_denominators_mul {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (s : Matrix μ κ ℚ)
    (t : Matrix κ ι ℚ) : cast_int_matrix ℚ (clear_matrix_denominators s * clear_matrix_denominators t) = ((rational_matrix_denominator s * rational_matrix_denominator t : ℤ) : ℚ) • (s * t) := by
  rw [has_hilbert_growth.rat_cast_matrix_mul, has_hilbert_growth.cast_clear_denominators, has_hilbert_growth.cast_clear_denominators, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  push_cast
  ring_nf

theorem matrix_log_clear_denominators (hS : A.GeneratedSublattice S) {t : Matrix κ ι ℚ} {t' : Matrix κ ι ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : cast_int_matrix ℚ t' = (q : ℚ) • t) :
    d.rational_matrix_weight_1 S t = d.compact_chart_density_gluing S t' - Fin_101.eta_100 (M := A.M) (S.map t) * Real.log |(q : ℝ)| := by
  have key : q • clear_matrix_denominators t = (rational_matrix_denominator t : ℤ) • t' := has_hilbert_growth.cast_int_matrix_injective <| by
    rw [has_hilbert_growth.cast_int_matrix_zsmul, has_hilbert_growth.cast_int_matrix_zsmul, has_hilbert_growth.cast_clear_denominators, h, smul_smul, smul_smul]
    congr 1
    push_cast
    ring
  have v := congrArg (d.compact_chart_density_gluing S) key
  rw [has_hilbert_growth.density_smul d hS hq, has_hilbert_growth.density_smul d hS (matrix_denominator_cast_ne_zero t), has_hilbert_growth.binary_monomial_row_succ (rat_cast_ne_zero t) (has_hilbert_growth.cast_clear_denominators t),
    has_hilbert_growth.binary_monomial_row_succ (by exact_mod_cast hq) h] at v
  rw [show Real.log |((rational_matrix_denominator t : ℤ) : ℝ)| = Real.log (rational_matrix_denominator t) by simp] at v
  unfold rational_matrix_weight_1
  linarith
theorem density_cast_int_matrix (hS : A.GeneratedSublattice S) (t : Matrix κ ι ℤ) : d.rational_matrix_weight_1 S (cast_int_matrix ℚ t) = d.compact_chart_density_gluing S t := by
  rw [d.matrix_log_clear_denominators hS one_ne_zero (t' := t) (by simp)]
  simp
theorem rational_weight_bound (hS : A.GeneratedSublattice S) (t : Matrix κ ι ℚ) {q : ℚ} (hq : q ≠ 0) :
    d.rational_matrix_weight_1 S (q • t) = d.rational_matrix_weight_1 S t + Fin_101.eta_100 (M := A.M) (S.map t) * Real.log |(q : ℝ)| := by
  obtain ⟨r, u, hr, hu⟩ := has_hilbert_growth.exists_local_integral_of_valuation_mem t
  have hn : q.num ≠ 0 := Rat.num_ne_zero.2 hq
  have h1 : cast_int_matrix ℚ (q.num • u) = ((r * q.den : ℤ) : ℚ) • (q • t) := by
    rw [has_hilbert_growth.cast_int_matrix_zsmul, hu, smul_smul, smul_smul]
    congr 1
    rw [← Rat.mul_den_eq_num]
    push_cast
    ring
  rw [d.matrix_log_clear_denominators hS (mul_ne_zero hr (by exact_mod_cast q.den_nz)) h1, d.matrix_log_clear_denominators hS hr hu, has_hilbert_growth.density_smul d hS hn,
    has_hilbert_growth.binary_monomial_row_succ (by exact_mod_cast hr) hu, int_102.Sub.map_unit_smul (Ne.isUnit hq)]
  have hq' : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by
    rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
  have hd' : ((q.den : ℝ)) ≠ 0 := by exact_mod_cast q.den_nz
  rw [hq', abs_div, Real.log_div (abs_ne_zero.2 (by exact_mod_cast hn)) (abs_ne_zero.2 hd')]
  push_cast
  rw [abs_mul, Real.log_mul (abs_ne_zero.2 (by exact_mod_cast hr)) (abs_ne_zero.2 hd')]
  ring
theorem matrix_log_one [DecidableEq ι] (hS : A.GeneratedSublattice S) : d.rational_matrix_weight_1 S (1 : Matrix ι ι ℚ) = 0 := by
  rw [← has_hilbert_growth.map_int_cast_one_matrix, d.density_cast_int_matrix hS, has_hilbert_growth.split_matrix_decomposition d (s := 1) (Matrix.one_mul _)]
  simp only [DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix, has_hilbert_growth.map_int_cast_one_matrix, int_102.Sub.map_one_1, sub_self]
theorem matrix_log_eq_zero_of_map_bot (hS : A.GeneratedSublattice S) {t : Matrix κ ι ℚ} (h : (S.map t : A.M.Sub κ) = ⊥) : d.rational_matrix_weight_1 S t = 0 := by
  unfold rational_matrix_weight_1
  rw [h, Fin_101.bottom_weight_eq_zero, has_hilbert_growth.density_eq_zero_of_image_bot d (by rw [has_hilbert_growth.binary_monomial_row_succ (rat_cast_ne_zero t) (has_hilbert_growth.cast_clear_denominators t)]; exact h)]; simp
theorem matrix_weight_congr (hS : A.GeneratedSublattice S) {t t' : Matrix κ ι ℚ} (h : S ≤ int_102.Sub.exi_108 (t - t') ⊥) :
    d.rational_matrix_weight_1 S t = d.rational_matrix_weight_1 S t' := by
  obtain ⟨q, u, u', hq, hu, hu'⟩ := has_hilbert_growth.exists_common_matrix_denominator_1 t t'
  rw [d.matrix_log_clear_denominators hS hq hu, d.matrix_log_clear_denominators hS hq hu', has_hilbert_growth.submodule_map_congr h, has_hilbert_growth.matrix_relation_of_equal_tests d (t := u) (t' := u')]
  rwa [hu, hu', ← smul_sub, int_102.Sub.matrix_map_unit_smul (Ne.isUnit (by exact_mod_cast hq))]
theorem matrix_weight_block_diagonal_1 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] {S' : A.M.Sub ι'} (hS : A.GeneratedSublattice S) (hS' : A.GeneratedSublattice S')
    (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ) :
    d.rational_matrix_weight_1 (is_big_o_finset_sum S S') (Matrix.fromBlocks t 0 0 t') = d.rational_matrix_weight_1 S t + d.rational_matrix_weight_1 S' t' := by
  obtain ⟨q, u, u', hq, hu, hu'⟩ := has_hilbert_growth.exists_common_matrix_denominator_1 t t'
  have hb : cast_int_matrix ℚ (Matrix.fromBlocks u 0 0 u') = (q : ℚ) • Matrix.fromBlocks t 0 0 t' := by
    rw [has_hilbert_growth.cast_block_diagonal, hu, hu', Matrix.fromBlocks_smul, _root_.smul_zero, _root_.smul_zero]
  rw [d.matrix_log_clear_denominators (DenseRationalPlaceSystem.generated_sublattice_combine hS hS') hq hb, d.matrix_log_clear_denominators hS hq hu, d.matrix_log_clear_denominators hS' hq hu',
    has_hilbert_growth.density_from_blocks d hS hS', DenseRationalPlaceSystem.is_big_o_finset_sum, int_102.Sub.map_sum_index_block_diagonal, Fin_101.measure_sum_index_submodule]
  ring
theorem matrix_weight_reindex {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') (hS : A.GeneratedSublattice S)
    (t : Matrix κ ι ℚ) : d.rational_matrix_weight_1 (exists_perm_iff_constant_on_classes e S) (t.submatrix f.symm e.symm) = d.rational_matrix_weight_1 S t := by
  obtain ⟨q, u, hq, hu⟩ := has_hilbert_growth.exists_local_integral_of_valuation_mem t
  have hp : cast_int_matrix ℚ (u.submatrix f.symm e.symm) = (q : ℚ) • t.submatrix f.symm e.symm := by
    ext i j
    simpa using congrFun (congrFun hu (f.symm i)) (e.symm j)
  rw [d.matrix_log_clear_denominators (DenseRationalPlaceSystem.generated_sublattice_map_2 _ hS) hq hp, d.matrix_log_clear_denominators hS hq hu, has_hilbert_growth.density_reindex d e f hS, has_hilbert_growth.map_submatrix_reindex,
    has_hilbert_growth.rank_reindex_1]
theorem matrix_weight_action (g : configuration_permutation_subgroup prime_measure_index) (hS : A.GeneratedSublattice S) (t : Matrix κ ι ℚ) :
    d.rational_matrix_weight_1 ((A.act.hom g).app ι S) t = d.rational_matrix_weight_1 S t := by
  have h2 := has_hilbert_growth.chart_density_gluing_action d g hS ((2 : ℤ) • clear_matrix_denominators t)
  rw [has_hilbert_growth.density_smul d (DenseRationalPlaceSystem.generated_sublattice_act g hS) two_ne_zero, has_hilbert_growth.density_smul d hS two_ne_zero, has_hilbert_growth.chart_density_gluing_action d g hS,
    has_hilbert_growth.binary_monomial_row_succ (rat_cast_ne_zero t) (has_hilbert_growth.cast_clear_denominators t), has_hilbert_growth.binary_monomial_row_succ (rat_cast_ne_zero t) (has_hilbert_growth.cast_clear_denominators t)] at h2
  have e := mul_right_cancel₀ (by norm_num : Real.log |((2 : ℤ) : ℝ)| ≠ 0) (add_left_cancel h2)
  unfold rational_matrix_weight_1
  rw [has_hilbert_growth.chart_density_gluing_action d g hS, e]
theorem rational_weight_mul_1 [DecidableEq κ] (hS : A.GeneratedSublattice S) {t : Matrix κ ι ℚ} (ht : (S.map t : A.M.Sub κ) = ⊤)
    {p : Matrix κ κ ℚ} (hp : p.det ≠ 0) : d.rational_matrix_weight_1 S (p * t) = d.rational_matrix_weight_1 S t + Real.log |(p.det : ℝ)| := by
  have hc := clear_denominators_mul p t
  have dif_105 : ((clear_matrix_denominators p).det : ℚ) = (rational_matrix_denominator p : ℚ) ^ Fintype.card κ * p.det := by
    rw [Int.cast_det, ← Matrix.det_smul]
    exact congrArg Matrix.det (has_hilbert_growth.cast_clear_denominators p)
  have hP : (clear_matrix_denominators p).det ≠ 0 := fun h0 => by
    rw [h0, Int.cast_zero] at dif_105
    exact (mul_ne_zero (pow_ne_zero _ (rat_cast_ne_zero p)) hp) dif_105.symm
  have htop : (S.map (p * t) : A.M.Sub κ) = ⊤ := by
    rw [← int_102.Sub.ring_map_comp_compatible, ht]
    exact int_102.Sub.map_top_of_right_inverse (Matrix.mul_nonsing_inv p (Ne.isUnit hp))
  rw [d.matrix_log_clear_denominators hS (mul_ne_zero (matrix_denominator_cast_ne_zero p) (matrix_denominator_cast_ne_zero t)) hc,
    has_hilbert_growth.density_mul d hS (by rw [has_hilbert_growth.binary_monomial_row_succ (rat_cast_ne_zero t) (has_hilbert_growth.cast_clear_denominators t)]; exact ht) hP,
    d.matrix_log_clear_denominators hS (matrix_denominator_cast_ne_zero t) (has_hilbert_growth.cast_clear_denominators t), htop, ht, Fin_101.rank_top_eq_card, A.mass, ← Rat.cast_intCast, dif_105]
  have hle_121 : (rational_matrix_denominator p : ℝ) ≠ 0 := by exact_mod_cast rat_cast_ne_zero p
  simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Int.cast_mul, Int.cast_natCast]
  rw [abs_mul, abs_mul, abs_pow]
  simp only [Nat.abs_cast]
  rw [Real.log_mul hle_121 (by exact_mod_cast rat_cast_ne_zero t),
    Real.log_mul (pow_ne_zero _ hle_121) (abs_ne_zero.2 (by exact_mod_cast hp)), Real.log_pow]
  ring
theorem rational_matrix_weight_comp (hS : A.GeneratedSublattice S) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ) :
    d.rational_matrix_weight_1 S (s * t) + d.rational_matrix_weight_1 (S ⊓ int_102.Sub.exi_108 (s * t) ⊥) t = d.rational_matrix_weight_1 S t + d.rational_matrix_weight_1 (S.map t : A.M.Sub κ) s := by
  have hc := clear_denominators_mul s t
  have h_le_1681 := mul_ne_zero (matrix_denominator_cast_ne_zero s) (matrix_denominator_cast_ne_zero t)
  have v := has_hilbert_growth.chart_density_change_basis d hS (clear_matrix_denominators s) (clear_matrix_denominators t)
  rw [has_hilbert_growth.inf_binary_row_kernel (by exact_mod_cast h_le_1681) hc S, has_hilbert_growth.binary_monomial_row_succ (rat_cast_ne_zero t) (has_hilbert_growth.cast_clear_denominators t)] at v
  rw [d.matrix_log_clear_denominators hS h_le_1681 hc, d.matrix_log_clear_denominators (DenseRationalPlaceSystem.generated_sublattice_inf hS (DenseRationalPlaceSystem.generated_sublattice_comap _ DenseRationalPlaceSystem.generated_sublattice_bot_1)) (matrix_denominator_cast_ne_zero t)
    (has_hilbert_growth.cast_clear_denominators t), d.matrix_log_clear_denominators hS (matrix_denominator_cast_ne_zero t) (has_hilbert_growth.cast_clear_denominators t),
    d.matrix_log_clear_denominators (DenseRationalPlaceSystem.generated_sublattice_map_2 _ hS) (matrix_denominator_cast_ne_zero s) (has_hilbert_growth.cast_clear_denominators s)]
  have hl := Fin_101.weight_eq_map_add_inf_ker s (S.map t : A.M.Sub κ)
  rw [int_102.Sub.ring_map_comp_compatible, ← int_102.Sub.map_inf_comap, int_102.Sub.matrix_pullback_comp] at hl
  rw [← int_102.Sub.ring_map_comp_compatible]
  rw [← int_102.Sub.ring_map_comp_compatible] at hl
  push_cast
  rw [abs_mul, Nat.abs_cast, Nat.abs_cast,
    Real.log_mul (by exact_mod_cast rat_cast_ne_zero s) (by exact_mod_cast rat_cast_ne_zero t)]
  linear_combination v + Real.log (rational_matrix_denominator t) * hl
theorem matrix_weight_from_cols [DecidableEq μ] {S' : A.M.Sub μ} (hS : A.GeneratedSublattice S) (hS' : A.GeneratedSublattice S') (t : Matrix κ ι ℚ)
    (t' : Matrix κ μ ℚ) (h : (S'.map t' : A.M.Sub κ) ≤ S.map t) :
    d.rational_matrix_weight_1 (is_big_o_finset_sum S S') (Matrix.fromCols t t') = d.rational_matrix_weight_1 S t -
      d.rational_matrix_weight_1 (is_big_o_finset_sum S S' ⊓ int_102.Sub.exi_108 (Matrix.fromCols t t') ⊥)
        (Matrix.fromCols (0 : Matrix μ ι ℚ) (1 : Matrix μ μ ℚ)) := by
  obtain ⟨q, u, u', hq, hu, hu'⟩ := has_hilbert_growth.exists_common_matrix_denominator_1 t t'
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  have hc : cast_int_matrix ℚ (Matrix.fromCols u u') = (q : ℚ) • Matrix.fromCols t t' := by
    rw [has_hilbert_growth.cast_int_matrix_from_cols_1, hu, hu']
    ext i j
    cases j <;> simp
  have h_mem_566 := DenseRationalPlaceSystem.generated_sublattice_combine hS hS'
  have v := has_hilbert_growth.density_sub_image d hS hS' (t := u) (t' := u')
    (by rw [has_hilbert_growth.binary_monomial_row_succ hq' hu, has_hilbert_growth.binary_monomial_row_succ hq' hu']; exact h)
  rw [has_hilbert_growth.inf_binary_row_kernel hq' hc] at v
  rw [show Matrix.fromCols (0 : Matrix μ ι ℚ) (1 : Matrix μ μ ℚ) = cast_int_matrix ℚ (Matrix.fromCols 0 1) by
      rw [has_hilbert_growth.cast_int_matrix_from_cols_1, has_hilbert_growth.cast_int_matrix_zero, has_hilbert_growth.map_int_cast_one_matrix],
    d.density_cast_int_matrix (DenseRationalPlaceSystem.generated_sublattice_inf h_mem_566 (DenseRationalPlaceSystem.generated_sublattice_comap _ DenseRationalPlaceSystem.generated_sublattice_bot_1)), d.matrix_log_clear_denominators h_mem_566 hq hc,
    d.matrix_log_clear_denominators hS hq hu, v, DenseRationalPlaceSystem.is_big_o_finset_sum, int_102.Sub.map_sum_index_from_cols, sup_eq_left.2 h]
  ring

theorem matrix_weight_le_rank_bound (hS : A.GeneratedSublattice S) {t : Matrix κ ι ℚ} {N : ℝ} (hN : 0 < N) (ht : rational_matrix_height_bound t N) :
    d.rational_matrix_weight_1 S t ≤ Fin_101.eta_100 (M := A.M) (S.map t) * Real.log N + 2 * scaled_observable_preserves_invariant_tensors (Fintype.card ι + Fintype.card κ) := by
  by_cases h0 : (S.map t : A.M.Sub κ) = ⊥
  · rw [d.matrix_log_eq_zero_of_map_bot hS h0, h0, Fin_101.bottom_weight_eq_zero, zero_mul, zero_add]
    exact mul_nonneg zero_le_two (reciprocal_integral_bound_nonneg _)
  have hD : (0 : ℝ) < rational_matrix_denominator t := by exact_mod_cast has_hilbert_growth.matrix_denominator_pos t
  have h_loc_576 : ∀ k i, ((clear_matrix_denominators t k i).natAbs : ℝ) ≤ rational_matrix_denominator t * N := fun k i => by
    have e : ((clear_matrix_denominators t k i : ℚ) : ℝ) = (rational_matrix_denominator t : ℝ) * (t k i : ℝ) := by
      have := congrFun (congrFun (has_hilbert_growth.cast_clear_denominators t) k) i
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at this
      rw [this]
      push_cast
      ring
    rw [Nat.cast_natAbs, Int.cast_abs, ← Rat.cast_intCast, e, abs_mul, abs_of_pos hD]
    exact mul_le_mul_of_nonneg_left (ht k i) hD.le
  have hq : ⌊(rational_matrix_denominator t : ℝ) * N⌋₊ ≠ 0 := fun tan_101 => h0 <| by
    have hz : clear_matrix_denominators t = 0 := by ext k i; simpa [tan_101] using Nat.le_floor (h_loc_576 k i)
    have := has_hilbert_growth.cast_clear_denominators t
    rw [hz, has_hilbert_growth.cast_int_matrix_zero] at this
    rw [(smul_eq_zero.1 this.symm).resolve_left (rat_cast_ne_zero t)]
    exact int_102.Sub.map_zero_matrix S
  have hle := has_hilbert_growth.valuation_bound_linear_combination d hS hq (t := clear_matrix_denominators t) fun k i => Nat.le_floor (h_loc_576 k i)
  rw [has_hilbert_growth.binary_monomial_row_succ (rat_cast_ne_zero t) (has_hilbert_growth.cast_clear_denominators t)] at hle
  have exh_100 : Real.log ⌊(rational_matrix_denominator t : ℝ) * N⌋₊ ≤ Real.log (rational_matrix_denominator t) + Real.log N := by
    rw [← Real.log_mul hD.ne' hN.ne']
    exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hq) (Nat.floor_le (by positivity))
  unfold rational_matrix_weight_1
  nlinarith [mul_le_mul_of_nonneg_left exh_100 (Fin_101.subspace_measure_nonneg_1 (M := A.M) (S.map t : A.M.Sub κ))]
theorem generated_sup_and_bound (hS : A.GeneratedSublattice S) (hS' : A.GeneratedSublattice S') :
    d.deg S + d.deg S' + ∑' ℓ : Nat.Primes, Real.log ℓ * A.prime_local_discrepancy ℓ S S' - 4 * Fintype.card ι ≤
      d.deg (S ⊔ S') + d.deg (S ⊓ S') := by
  classical
  have e : A.local_component_lifting (Matrix.fromCols (1 : Matrix ι ι ℤ) 1) (is_big_o_finset_sum S S') =
      ∑' ℓ : Nat.Primes, Real.log ℓ * A.prime_local_discrepancy ℓ S S' := by simp only [DenseRationalPlaceSystem.local_component_lifting, DenseRationalPlaceSystem.discrepancy_eq_block_weight]
  linarith [has_hilbert_growth.generated_sup_and_bound d hS hS']

private theorem log_scalar_weight_lower_bound [DecidableEq ι] (hS : A.GeneratedSublattice S) {l : Matrix κ ι ℚ} {t : Matrix ι κ ℚ} {c : ℚ}
    (hc : c ≠ 0) {e : ℕ} (h : t * l = c ^ (e + 1) • 1) (ht : rational_matrix_height_bound t (|(c : ℝ)| ^ e)) :
    Fin_101.eta_100 S * Real.log |(c : ℝ)| - 2 * scaled_observable_preserves_invariant_tensors (Fintype.card κ + Fintype.card ι) ≤ d.rational_matrix_weight_1 S l := by
  have hce : c ^ (e + 1) ≠ 0 := pow_ne_zero _ hc
  have hm := d.rational_matrix_weight_comp hS t l
  rw [h, d.rational_weight_bound hS _ hce, d.matrix_log_one hS, int_102.Sub.map_one_1, int_102.Sub.matrix_map_unit_smul (Ne.isUnit hce),
    int_102.Sub.comap_valuation_eq_one_iff_3, inf_bot_eq, d.matrix_log_eq_zero_of_map_bot DenseRationalPlaceSystem.generated_sublattice_bot_1 (int_102.Sub.map_bot_1 _), Rat.cast_pow, abs_pow,
    Real.log_pow] at hm
  have hle := d.matrix_weight_le_rank_bound (DenseRationalPlaceSystem.generated_sublattice_map_2 l hS) (pow_pos (abs_pos.2 (by exact_mod_cast hc)) e) ht
  rw [int_102.Sub.ring_map_comp_compatible, h, int_102.Sub.map_unit_smul (Ne.isUnit hce), int_102.Sub.map_one_1, Real.log_pow] at hle
  push_cast at hm hle
  nlinarith

private theorem weierstrass_iterate_norm_bound {α β : ℚ} (h : |β| ≤ |α|) {a b e : ℕ} (he : a + b = e) :
    |(((-β) ^ a * α ^ b : ℚ) : ℝ)| ≤ |(α : ℝ)| ^ e := by
  have h' : |(β : ℝ)| ≤ |(α : ℝ)| := by exact_mod_cast h
  push_cast
  rw [abs_mul, abs_pow, abs_pow, abs_neg, ← he, pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h' a) (by positivity)

private theorem height_eq_of_complex_coordinates_eq {p : ℤ × ℤ} {a b : ℤ} (hab : |a| ≤ |b|) (h : (a = p.1 ∧ b = p.2) ∨ (a = p.2 ∧ b = p.1)) :
    ht p = Real.log |(b : ℝ)| := by
  have : a.natAbs ≤ b.natAbs := by
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at hab
    exact_mod_cast hab
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [ht, max_eq_right this, Nat.cast_natAbs, Int.cast_abs]
  · rw [ht, max_eq_left this, Nat.cast_natAbs, Int.cast_abs]

theorem height_lower_bound_matrix_log {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.GeneratedSublattice S) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) :
    Fin_101.eta_100 S * ht p - 2 * scaled_observable_preserves_invariant_tensors (2 * e + 1) ≤ d.rational_matrix_weight_1 S (weighted_atlas_transform.linear_form_mul_matrix (p.2 : ℚ) (-p.1) e) := by
  have hcard : Fintype.card (Fin (e + 1)) + Fintype.card (Fin e) = 2 * e + 1 := by simp; ring
  rcases le_total |p.1| |p.2| with h | h
  ·
    have hc : p.2 ≠ 0 := fun h0 => not_isCoprime_zero_zero <| by
      rwa [(abs_nonpos_iff (a := p.1)).1 (by simpa [h0] using h), h0] at hp
    have key := d.log_scalar_weight_lower_bound hS (l := weighted_atlas_transform.linear_form_mul_matrix (p.2 : ℚ) (-p.1) e)
      (t := (p.2 : ℚ) • weighted_atlas_transform.bidiagonal_matrix (p.2 : ℚ) (-p.1) e) (c := p.2) (by exact_mod_cast hc) (e := e)
      (by rw [Matrix.smul_mul, weighted_atlas_transform.left_inverse_mul_linear_form_eq_alpha_power, smul_smul, ← pow_succ']) (by
        intro j m
        simp only [Matrix.smul_apply, weighted_atlas_transform.bidiagonal_matrix, smul_eq_mul]
        split_ifs with hjm
        · rw [show (p.2 : ℚ) * ((-(-(p.1 : ℚ))) ^ ((m : ℕ) - j - 1) * (p.2 : ℚ) ^ (e - ((m : ℕ) - j))) =
              (-(-(p.1 : ℚ))) ^ ((m : ℕ) - j - 1) * (p.2 : ℚ) ^ (e - ((m : ℕ) - j) + 1) by ring]
          exact weierstrass_iterate_norm_bound (α := (p.2 : ℚ)) (β := -(p.1 : ℚ))
            (by rw [abs_neg]; exact_mod_cast h) (by omega)
        · simp)
    rwa [hcard, Rat.cast_intCast, ← height_eq_of_complex_coordinates_eq h (Or.inl ⟨rfl, rfl⟩)] at key
  ·
    have hc : p.1 ≠ 0 := fun h0 => not_isCoprime_zero_zero <| by
      rwa [(abs_nonpos_iff (a := p.2)).1 (by simpa [h0] using h), h0] at hp
    have key := d.log_scalar_weight_lower_bound hS (l := weighted_atlas_transform.linear_form_mul_matrix (p.2 : ℚ) (-p.1) e)
      (t := (-(p.1 : ℚ)) • weighted_atlas_transform.reverse_bidiagonal_matrix (p.2 : ℚ) (-p.1) e) (c := -(p.1 : ℚ)) (by simpa using hc) (e := e)
      (by rw [Matrix.smul_mul, weighted_atlas_transform.right_minor_mul_linear_form_eq_beta_power, smul_smul, ← pow_succ']) (by
        intro j m
        simp only [Matrix.smul_apply, weighted_atlas_transform.reverse_bidiagonal_matrix, smul_eq_mul]
        split_ifs with hjm
        · rw [show (-(p.1 : ℚ)) * ((-(p.2 : ℚ)) ^ ((j : ℕ) - m) * (-(p.1 : ℚ)) ^ (e - 1 - ((j : ℕ) - m))) =
              (-(p.2 : ℚ)) ^ ((j : ℕ) - m) * (-(p.1 : ℚ)) ^ (e - 1 - ((j : ℕ) - m) + 1) by ring]
          exact weierstrass_iterate_norm_bound (α := -(p.1 : ℚ)) (β := (p.2 : ℚ))
            (by rw [abs_neg]; exact_mod_cast h) (by omega)
        · simp)
    rwa [hcard, Rat.cast_neg, Rat.cast_intCast, abs_neg, ← height_eq_of_complex_coordinates_eq h (Or.inr ⟨rfl, rfl⟩)] at key

end SubspaceDegree
end Ari_102
