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

theorem reciprocal_integral_bound_nonneg (m : ℕ) : 0 ≤ scaled_observable_preserves_invariant_tensors m :=
  mul_nonneg m.cast_nonneg (by exact_mod_cast Real.log_natCast_nonneg (2 * m))
theorem integral_bound_mono_1 : Monotone scaled_observable_preserves_invariant_tensors := fun m n h => by
  rcases m.eq_zero_or_pos with rfl | hm
  · simpa [scaled_observable_preserves_invariant_tensors] using reciprocal_integral_bound_nonneg n
  · have h' : (m : ℝ) ≤ n := Nat.cast_le.2 h
    exact mul_le_mul h' (Real.log_le_log (by positivity) (by linarith))
      (by exact_mod_cast Real.log_natCast_nonneg (2 * m)) n.cast_nonneg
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

theorem matrix_log_clear_denominators (hS : A.GeneratedSublattice S) {t : Matrix κ ι ℚ} {t' : Matrix κ ι ℤ} {q : ℤ} (hq : q ≠ 0)
    (h : cast_int_matrix ℚ t' = (q : ℚ) • t) :
    d.rational_matrix_weight_1 S t = d.compact_chart_density_gluing S t' - Fin_101.eta_100 (M := A.M) (S.map t) * Real.log |(q : ℝ)| := by
  have hd : (rational_matrix_denominator t : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (matrix_denominator_pos t).ne'
  have common : (rational_matrix_denominator t : ℤ) • t' = q • clear_matrix_denominators t := cast_int_matrix_injective <| by
    rw [cast_int_matrix_zsmul, cast_int_matrix_zsmul, h, cast_clear_denominators, smul_smul, smul_smul, Int.cast_natCast, mul_comm]
  have h₁ := density_smul d hS hd t'
  rw [common, density_smul d hS hq, binary_monomial_row_succ (Int.cast_ne_zero.2 hq) h,
    binary_monomial_row_succ (Nat.cast_ne_zero.2 (matrix_denominator_pos t).ne') (cast_clear_denominators t), Int.cast_natCast, Nat.abs_cast] at h₁
  rw [rational_matrix_weight_1]
  linarith
theorem density_cast_int_matrix (hS : A.GeneratedSublattice S) (t : Matrix κ ι ℤ) : d.rational_matrix_weight_1 S (cast_int_matrix ℚ t) = d.compact_chart_density_gluing S t := by
  simpa using d.matrix_log_clear_denominators hS (t := cast_int_matrix ℚ t) (t' := t) one_ne_zero (by simp)
theorem rational_weight_bound (hS : A.GeneratedSublattice S) (t : Matrix κ ι ℚ) {q : ℚ} (hq : q ≠ 0) :
    d.rational_matrix_weight_1 S (q • t) = d.rational_matrix_weight_1 S t + Fin_101.eta_100 (M := A.M) (S.map t) * Real.log |(q : ℝ)| := by
  obtain ⟨a, u, ha, hu⟩ := exists_local_integral_of_valuation_mem t
  have hd : (q.den : ℤ) ≠ 0 := Int.natCast_ne_zero.2 q.den_nz
  have hn : q.num ≠ 0 := Rat.num_ne_zero.2 hq
  have hu' : cast_int_matrix ℚ (q.num • u) = ((a * q.den : ℤ) : ℚ) • q • t := by
    rw [cast_int_matrix_zsmul, hu, smul_smul, smul_smul, ← q.mul_den_eq_num]
    push_cast
    ring_nf
  have exh_100 : Real.log |(q : ℝ)| = Real.log |(q.num : ℝ)| - Real.log |((q.den : ℤ) : ℝ)| := by
    rw [Rat.cast_def, abs_div, Real.log_div (by simpa using hn) (by simp), Int.cast_natCast]
  rw [d.matrix_log_clear_denominators hS (mul_ne_zero ha hd) hu', d.matrix_log_clear_denominators hS ha hu, density_smul d hS hn,
    int_102.Sub.map_unit_smul hq.isUnit, binary_monomial_row_succ (Int.cast_ne_zero.2 ha) hu, exh_100, Int.cast_mul, abs_mul,
    Real.log_mul (by simpa using ha) (by simp)]
  ring
theorem matrix_log_one [DecidableEq ι] (hS : A.GeneratedSublattice S) : d.rational_matrix_weight_1 S (1 : Matrix ι ι ℚ) = 0 := by
  rw [← map_int_cast_one_matrix, d.density_cast_int_matrix hS, split_matrix_decomposition d (one_mul 1), DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix, map_int_cast_one_matrix, int_102.Sub.map_one_1, sub_self]
theorem matrix_log_eq_zero_of_map_bot (hS : A.GeneratedSublattice S) {t : Matrix κ ι ℚ} (h : (S.map t : A.M.Sub κ) = ⊥) : d.rational_matrix_weight_1 S t = 0 := by
  obtain ⟨q, u, hq, hu⟩ := exists_local_integral_of_valuation_mem t
  rw [d.matrix_log_clear_denominators hS hq hu, density_eq_zero_of_image_bot d ((binary_monomial_row_succ (Int.cast_ne_zero.2 hq) hu S).trans h), h, Fin_101.bottom_weight_eq_zero, zero_mul,
    sub_zero]
theorem matrix_weight_congr (hS : A.GeneratedSublattice S) {t t' : Matrix κ ι ℚ} (h : S ≤ int_102.Sub.exi_108 (t - t') ⊥) :
    d.rational_matrix_weight_1 S t = d.rational_matrix_weight_1 S t' := by
  obtain ⟨q, u, u', hq, hu, hu'⟩ := exists_common_matrix_denominator_1 t t'
  have h' : S ≤ int_102.Sub.exi_108 (cast_int_matrix ℚ u - cast_int_matrix ℚ u') ⊥ := by
    rwa [hu, hu', ← smul_sub, int_102.Sub.matrix_map_unit_smul (Int.cast_ne_zero.2 hq).isUnit]
  rw [d.matrix_log_clear_denominators hS hq hu, d.matrix_log_clear_denominators hS hq hu', matrix_relation_of_equal_tests d h', submodule_map_congr h]
theorem matrix_weight_block_diagonal_1 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] {S' : A.M.Sub ι'} (hS : A.GeneratedSublattice S) (hS' : A.GeneratedSublattice S')
    (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ) :
    d.rational_matrix_weight_1 (is_big_o_finset_sum S S') (Matrix.fromBlocks t 0 0 t') = d.rational_matrix_weight_1 S t + d.rational_matrix_weight_1 S' t' := by
  obtain ⟨q, u, u', hq, hu, hu'⟩ := exists_common_matrix_denominator_1 t t'
  have h : cast_int_matrix ℚ (Matrix.fromBlocks u 0 0 u') = (q : ℚ) • Matrix.fromBlocks t 0 0 t' := by
    rw [cast_block_diagonal, hu, hu', Matrix.fromBlocks_smul, _root_.smul_zero, _root_.smul_zero]
  rw [d.matrix_log_clear_denominators (generated_sublattice_combine hS hS') hq h, d.matrix_log_clear_denominators hS hq hu, d.matrix_log_clear_denominators hS' hq hu', density_from_blocks d hS hS',
    int_102.Sub.map_sum_index_block_diagonal, Fin_101.measure_sum_index_submodule]
  ring
theorem matrix_weight_reindex {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') (hS : A.GeneratedSublattice S)
    (t : Matrix κ ι ℚ) : d.rational_matrix_weight_1 (exists_perm_iff_constant_on_classes e S) (t.submatrix f.symm e.symm) = d.rational_matrix_weight_1 S t := by
  obtain ⟨q, u, hq, hu⟩ := exists_local_integral_of_valuation_mem t
  have h : cast_int_matrix ℚ (u.submatrix f.symm e.symm) = (q : ℚ) • t.submatrix f.symm e.symm :=
    congrArg (Matrix.submatrix · f.symm e.symm) hu
  rw [d.matrix_log_clear_denominators (generated_sublattice_map_2 _ hS) hq h, d.matrix_log_clear_denominators hS hq hu, density_reindex d e f hS, map_submatrix_reindex, rank_reindex_1]
theorem matrix_weight_action (g : configuration_permutation_subgroup prime_measure_index) (hS : A.GeneratedSublattice S) (t : Matrix κ ι ℚ) :
    d.rational_matrix_weight_1 ((A.act.hom g).app ι S) t = d.rational_matrix_weight_1 S t := by
  rw [rational_matrix_weight_1, rational_matrix_weight_1, chart_density_gluing_action d g hS, ← (A.act.hom g).map_polynomial_action, A.ratio_multiplier_eq]
theorem rational_weight_mul_1 [DecidableEq κ] (hS : A.GeneratedSublattice S) {t : Matrix κ ι ℚ} (ht : (S.map t : A.M.Sub κ) = ⊤)
    {p : Matrix κ κ ℚ} (hp : p.det ≠ 0) : d.rational_matrix_weight_1 S (p * t) = d.rational_matrix_weight_1 S t + Real.log |(p.det : ℝ)| := by
  obtain ⟨q, u, v, hq, hu, wed_100⟩ := exists_common_matrix_denominator_1 t p
  have hq' : (q : ℝ) ≠ 0 := Int.cast_ne_zero.2 hq
  have h : cast_int_matrix ℚ (v * u) = ((q * q : ℤ) : ℚ) • (p * t) := by
    rw [rat_cast_matrix_mul, hu, wed_100, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Int.cast_mul]
  have dif_105 : (v.det : ℚ) = q ^ Fintype.card κ * p.det := by rw [Int.cast_det, ← cast_int_matrix, wed_100, Matrix.det_smul]
  have hv₀ : v.det ≠ 0 := Int.cast_ne_zero.1 (dif_105 ▸ mul_ne_zero (pow_ne_zero _ (Int.cast_ne_zero.2 hq)) hp)
  have hdet' : (v.det : ℝ) = q ^ Fintype.card κ * p.det := by
    simpa only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_pow] using congrArg (Rat.cast : ℚ → ℝ) dif_105
  have htop : (S.map (p * t) : A.M.Sub κ) = ⊤ := by
    rw [← int_102.Sub.ring_map_comp_compatible, ht]
    exact int_102.Sub.map_top_of_right_inverse (Matrix.mul_nonsing_inv _ hp.isUnit)
  rw [d.matrix_log_clear_denominators hS (mul_ne_zero hq hq) h, d.matrix_log_clear_denominators hS hq hu,
    density_mul d hS ((binary_monomial_row_succ (Int.cast_ne_zero.2 hq) hu S).trans ht) hv₀, htop, ht, Fin_101.rank_top_eq_card, A.mass, hdet',
    Int.cast_mul]
  simp only [Real.log_abs]
  rw [Real.log_mul hq' hq', Real.log_mul (pow_ne_zero _ hq') (Rat.cast_ne_zero.2 hp), Real.log_pow]
  ring
theorem rational_matrix_weight_comp (hS : A.GeneratedSublattice S) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ) :
    d.rational_matrix_weight_1 S (s * t) + d.rational_matrix_weight_1 (S ⊓ int_102.Sub.exi_108 (s * t) ⊥) t = d.rational_matrix_weight_1 S t + d.rational_matrix_weight_1 (S.map t : A.M.Sub κ) s := by
  obtain ⟨q, u, v, hq, hu, wed_100⟩ := exists_common_matrix_denominator_1 t s
  have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  have h : cast_int_matrix ℚ (v * u) = ((q * q : ℤ) : ℚ) • (s * t) := by
    rw [rat_cast_matrix_mul, hu, wed_100, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Int.cast_mul]
  have hmul := chart_density_change_basis d hS v u
  rw [inf_binary_row_kernel (Int.cast_ne_zero.2 (mul_ne_zero hq hq)) h, binary_monomial_row_succ hq' hu] at hmul
  have hlg := Fin_101.weight_eq_map_add_inf_ker s (S.map t : A.M.Sub κ)
  rw [← int_102.Sub.map_inf_comap, int_102.Sub.matrix_pullback_comp, int_102.Sub.ring_map_comp_compatible] at hlg
  rw [d.matrix_log_clear_denominators hS (mul_ne_zero hq hq) h, d.matrix_log_clear_denominators hS hq hu, d.matrix_log_clear_denominators (generated_sublattice_map_2 t hS) hq wed_100,
    d.matrix_log_clear_denominators (generated_sublattice_inf hS (generated_sublattice_comap _ generated_sublattice_bot_1)) hq hu, int_102.Sub.ring_map_comp_compatible, hlg, Int.cast_mul, abs_mul,
    Real.log_mul (by simpa using hq) (by simpa using hq)]
  linarith
theorem matrix_weight_from_cols [DecidableEq μ] {S' : A.M.Sub μ} (hS : A.GeneratedSublattice S) (hS' : A.GeneratedSublattice S') (t : Matrix κ ι ℚ)
    (t' : Matrix κ μ ℚ) (h : (S'.map t' : A.M.Sub κ) ≤ S.map t) :
    d.rational_matrix_weight_1 (is_big_o_finset_sum S S') (Matrix.fromCols t t') = d.rational_matrix_weight_1 S t -
      d.rational_matrix_weight_1 (is_big_o_finset_sum S S' ⊓ int_102.Sub.exi_108 (Matrix.fromCols t t') ⊥)
        (Matrix.fromCols (0 : Matrix μ ι ℚ) (1 : Matrix μ μ ℚ)) := by
  obtain ⟨q, u, u', hq, hu, hu'⟩ := exists_common_matrix_denominator_1 t t'
  have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  have hX := generated_sublattice_combine hS hS'
  have hcols : cast_int_matrix ℚ (Matrix.fromCols u u') = (q : ℚ) • Matrix.fromCols t t' := by
    rw [cast_int_matrix_from_cols_1, hu, hu']
    ext k (i | i) <;> rfl
  rw [d.matrix_log_clear_denominators hX hq hcols, d.matrix_log_clear_denominators hS hq hu, density_sub_image d hS hS' (by rwa [binary_monomial_row_succ hq' hu, binary_monomial_row_succ hq' hu']),
    inf_binary_row_kernel hq' hcols, int_102.Sub.map_sum_index_from_cols, sup_eq_left.2 h, ← cast_int_matrix_zero, ← map_int_cast_one_matrix, ← cast_int_matrix_from_cols_1,
    d.density_cast_int_matrix (generated_sublattice_inf hX (generated_sublattice_comap _ generated_sublattice_bot_1))]
  ring

theorem matrix_weight_le_rank_bound (hS : A.GeneratedSublattice S) {t : Matrix κ ι ℚ} {N : ℝ} (hN : 0 < N) (ht : rational_matrix_height_bound t N) :
    d.rational_matrix_weight_1 S t ≤ Fin_101.eta_100 (M := A.M) (S.map t) * Real.log N + 2 * scaled_observable_preserves_invariant_tensors (Fintype.card ι + Fintype.card κ) := by
  obtain ⟨q, u, hq, hu⟩ := exists_local_integral_of_valuation_mem t
  have hq' : (q : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  have entry : ∀ k i, (u k i).natAbs ≤ valued_linear_size u := fun k i =>
    Finset.le_sup (f := fun p : κ × ι => (u p.1 p.2).natAbs) (Finset.mem_univ (k, i))
  by_cases h₀ : valued_linear_size u = 0
  · have h_mem_1062 : u = 0 := by
      ext k i
      exact Int.natAbs_eq_zero.1 (Nat.le_zero.1 (h₀ ▸ entry k i))
    have hbot : (S.map t : A.M.Sub κ) = ⊥ := by
      rw [← binary_monomial_row_succ hq' hu, h_mem_1062, DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix, cast_int_matrix_zero, int_102.Sub.map_zero_matrix]
    rw [d.matrix_log_eq_zero_of_map_bot hS hbot, hbot, Fin_101.bottom_weight_eq_zero, zero_mul, zero_add]
    exact mul_nonneg two_pos.le (reciprocal_integral_bound_nonneg _)
  have h_mem_1226 : 0 < |(q : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hq)
  have norm : (valued_linear_size u : ℝ) ≤ |(q : ℝ)| * N := by
    rw [← Nat.le_floor_iff (by positivity)]
    refine Finset.sup_le fun p _ => Nat.le_floor ?_
    have e : (u p.1 p.2 : ℝ) = q * t p.1 p.2 := by exact_mod_cast congrFun (congrFun hu p.1) p.2
    rw [Nat.cast_natAbs, Int.cast_abs, e, abs_mul]
    exact mul_le_mul_of_nonneg_left (ht _ _) h_mem_1226.le
  have exh_100 := Real.log_le_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero h₀)) norm
  rw [Real.log_mul h_mem_1226.ne' hN.ne'] at exh_100
  have hK := valuation_bound_linear_combination d hS h₀ entry
  rw [binary_monomial_row_succ hq' hu] at hK
  have := mul_le_mul_of_nonneg_left exh_100 (Fin_101.subspace_measure_nonneg_1 (M := A.M) (S.map t))
  rw [d.matrix_log_clear_denominators hS hq hu]
  linarith
theorem generated_sup_and_bound (hS : A.GeneratedSublattice S) (hS' : A.GeneratedSublattice S') :
    d.deg S + d.deg S' + ∑' ℓ : Nat.Primes, Real.log ℓ * A.prime_local_discrepancy ℓ S S' - 4 * Fintype.card ι ≤
      d.deg (S ⊔ S') + d.deg (S ⊓ S') := by
  classical
  simp only [discrepancy_eq_block_weight]
  exact has_hilbert_growth.generated_sup_and_bound d hS hS'
private theorem log_scalar_weight_lower_bound [DecidableEq ι] (hS : A.GeneratedSublattice S) {l : Matrix κ ι ℚ} {t : Matrix ι κ ℚ} {c : ℚ}
    (hc : c ≠ 0) {e : ℕ} (h : t * l = c ^ (e + 1) • 1) (ht : rational_matrix_height_bound t (|(c : ℝ)| ^ e)) :
    Fin_101.eta_100 S * Real.log |(c : ℝ)| - 2 * scaled_observable_preserves_invariant_tensors (Fintype.card κ + Fintype.card ι) ≤ d.rational_matrix_weight_1 S l := by
  have hu : IsUnit (c ^ (e + 1)) := (pow_ne_zero _ hc).isUnit
  have hmul := d.rational_matrix_weight_comp hS t l
  rw [h, int_102.Sub.matrix_map_unit_smul hu, int_102.Sub.comap_valuation_eq_one_iff_3, inf_bot_eq, d.matrix_log_eq_zero_of_map_bot generated_sublattice_bot_1 (int_102.Sub.map_bot_1 l),
    d.rational_weight_bound hS _ (pow_ne_zero _ hc), d.matrix_log_one hS, int_102.Sub.map_one_1, Rat.cast_pow, abs_pow, Real.log_pow] at hmul
  have hK := d.matrix_weight_le_rank_bound (generated_sublattice_map_2 l hS) (pow_pos (abs_pos.2 (Rat.cast_ne_zero.2 hc)) e) ht
  rw [int_102.Sub.ring_map_comp_compatible, h, int_102.Sub.map_unit_smul hu, int_102.Sub.map_one_1, Real.log_pow] at hK
  push_cast at hmul
  linarith
private theorem weierstrass_iterate_norm_bound {α β : ℚ} (h : |β| ≤ |α|) {a b e : ℕ} (he : a + b = e) :
    |(((-β) ^ a * α ^ b : ℚ) : ℝ)| ≤ |(α : ℝ)| ^ e := by
  have h' : |(β : ℝ)| ≤ |(α : ℝ)| := by exact_mod_cast h
  push_cast
  rw [abs_mul, abs_pow, abs_pow, abs_neg, ← he, pow_add]
  gcongr
theorem height_lower_bound_matrix_log {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.GeneratedSublattice S) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2) :
    Fin_101.eta_100 S * ht p - 2 * scaled_observable_preserves_invariant_tensors (2 * e + 1) ≤ d.rational_matrix_weight_1 S (weighted_atlas_transform.linear_form_mul_matrix (p.2 : ℚ) (-p.1) e) := by
  rcases e with _ | e
  · rw [int_102.Sub.sub_eq_of_is_empty S ⊥, d.matrix_log_eq_zero_of_map_bot generated_sublattice_bot_1 (int_102.Sub.map_bot_1 _), Fin_101.bottom_weight_eq_zero, zero_mul, zero_sub]
    exact neg_nonpos.2 (mul_nonneg two_pos.le (reciprocal_integral_bound_nonneg _))
  have card : Fintype.card (Fin (e + 1 + 1)) + Fintype.card (Fin (e + 1)) = 2 * (e + 1) + 1 := by
    simp only [Fintype.card_fin]
    omega
  have abs : ∀ n : ℤ, ((n.natAbs : ℕ) : ℝ) = |((n : ℚ) : ℝ)| := fun n => by simp
  rcases le_total p.1.natAbs p.2.natAbs with h | h
  · have h₂ : p.2 ≠ 0 := fun h₀ => hp.ne_zero_or_ne_zero.elim (fun h₁ => h₁ (by omega)) fun h₁ => h₁ h₀
    have hle : |(-p.1 : ℚ)| ≤ |(p.2 : ℚ)| := by
      rw [abs_neg, ← Int.cast_abs, ← Int.cast_abs, Int.cast_le, ← Int.natCast_natAbs, ← Int.natCast_natAbs]
      exact Int.ofNat_le.2 h
    rw [ht, max_eq_right h, abs, ← card]
    refine log_scalar_weight_lower_bound d hS (Int.cast_ne_zero.2 h₂) (weighted_atlas_transform.left_inverse_mul_linear_form_eq_alpha_power _ _ _) fun j m => ?_
    rw [weighted_atlas_transform.bidiagonal_matrix]
    split_ifs with hjm
    · exact weierstrass_iterate_norm_bound hle (by omega)
    · simp
  · have h₁ : p.1 ≠ 0 := fun h₀ => hp.ne_zero_or_ne_zero.elim (fun h₁ => h₁ h₀) fun h₂ => h₂ (by omega)
    have hle : |(p.2 : ℚ)| ≤ |(-p.1 : ℚ)| := by
      rw [abs_neg, ← Int.cast_abs, ← Int.cast_abs, Int.cast_le, ← Int.natCast_natAbs, ← Int.natCast_natAbs]
      exact Int.ofNat_le.2 h
    rw [ht, max_eq_left h, abs, ← card, ← abs_neg, ← Rat.cast_neg]
    refine log_scalar_weight_lower_bound d hS (neg_ne_zero.2 (Int.cast_ne_zero.2 h₁)) (weighted_atlas_transform.right_minor_mul_linear_form_eq_beta_power _ _ _) fun j m => ?_
    rw [weighted_atlas_transform.reverse_bidiagonal_matrix]
    split_ifs with hjm
    · exact weierstrass_iterate_norm_bound hle (by omega)
    · simp

end SubspaceDegree
end Ari_102
