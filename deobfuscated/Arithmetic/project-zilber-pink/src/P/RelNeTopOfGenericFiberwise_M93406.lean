module
public import P.Core_M91773
public import P.BasePowMono_M19577

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace Ari_102.FiniteMatrixIntegration
open int_102 int_102.Sub Closed_1
variable {T : Closed_1} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' X Y : T.toint_102.Sub ι}
    {n : T.toint_102.Sub Unit}

theorem relative_dimension_self (X : T.toint_102.Sub ι) : T.exists_common_coordinate_indexing X X = 0 := sub_self _

theorem relative_dimension_of_le (h : X ≤ Y) : T.exists_common_coordinate_indexing X Y = -(T.rel Y X).toReal := by
  simp [Closed_1.exists_common_coordinate_indexing, T.ree_100 h]

theorem relative_dimension_of_ge (h : Y ≤ X) : T.exists_common_coordinate_indexing X Y = (T.rel X Y).toReal := by
  simp [Closed_1.exists_common_coordinate_indexing, T.ree_100 h]

theorem coordinate_index_comparison (h : X ≤ Y) (hX : T.rel S X ≠ ∞) (hY : T.rel Y S ≠ ∞) : T.exists_common_coordinate_indexing X S ≤ T.exists_common_coordinate_indexing Y S := by
  rw [Closed_1.exists_common_coordinate_indexing, Closed_1.exists_common_coordinate_indexing]
  linarith [ENNReal.toReal_mono hY (T.rel_monotone_left h S),
    ENNReal.toReal_mono hX (T.rel_antitone_right_1 S h)]

theorem rel_ne_top_trans {Z : T.toint_102.Sub ι} (h : T.rel X Y ≠ ∞) (h' : T.rel Y Z ≠ ∞) : T.rel X Z ≠
    ∞ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h, h'⟩) (T.rel_triangle_1 X Y Z)

theorem rel_ne_top_of_generic_fiberwise (hX : X ∈ T.C ι) (hY : Y ∈ T.L ι) : T.rel X Y ≠ ∞ :=
    rel_ne_top_trans (relation_to_origin_finite hX) (T.fin Y hY).2

theorem origin_mem_lattice : T.o ∈ T.L Unit := by simpa only [Closed_1.pow_unit_1] using T.mem_valuation_subring_of_is_integral_2 Unit

theorem rel_100 (S : T.toint_102.Sub ι) : 0 ≤ T.exi_111 S := ENNReal.toReal_nonneg

theorem submodule_dimension_mono (hS' : T.PrincipalPartBasis S') (h : S ≤ S') : T.exi_111 S ≤ T.exi_111 S' :=
    ENNReal.toReal_mono (rel_ne_top_of_generic_fiberwise hS'.1 (transform_mem_of_mem 1 (T.mem_valuation_subring_of_is_integral_2 ι))) (T.rel_monotone_left h _)

theorem invariant_iff_forall_mem (hS : T.PrincipalPartBasis S) : T.exists_nsmul_mem_lattice_span S = S :=
    le_antisymm (saturation_le_prime hS.1 hS le_rfl) (principal_part_basis_limit hS.1 hS.2.1).2.1

theorem filtration_inf_eq (hS : T.PrincipalPartBasis S) {r s : ℝ} (h : r ≤ s) : T.exists_uniform_valuation_bound_of_is_algebraic r S ⊓ T.exists_uniform_valuation_bound_of_is_algebraic s (T.o.pow ι) =
    T.exists_uniform_valuation_bound_of_is_algebraic s S := by
  rw [show s = r + (s - r) by ring, matrix_pow_prod_add_single _ _ origin_mem_unit_cone_1, matrix_pow_prod_add_single _ _ hS.1,
    ← hS.2.2 (s - r) (sub_nonneg.2 h), shift_inf _ hS.1 (T.iterate_mem_ratio_closure _ _ origin_mem_unit_cone_1)]

theorem measure_slice_interval (hS : T.PrincipalPartBasis S) (r s : ℝ) :
    T.rel (T.exists_uniform_valuation_bound_of_is_algebraic r S) (T.exists_uniform_valuation_bound_of_is_algebraic s S) = ENNReal.ofReal ((s - r) * T.exi_111 S) := by
  rcases le_total r s with h | h
  · have e := Closed_1.rel_transform_eq r hS.1 (T.iterate_mem_ratio_closure (s - r) S hS.1)
    rw [← matrix_pow_prod_add_single _ _ hS.1, show r + (s - r) = s by ring] at e
    rw [e, hS.rel_transform_eq (sub_nonneg.2 h)]
  · rw [T.ree_100 (span_power_bound_antitone_1 h hS.1), eq_comm, ENNReal.ofReal_eq_zero]
    nlinarith [rel_100 S]

theorem measure_slice_to_zero (hS : T.PrincipalPartBasis S) (r : ℝ) : T.rel (T.exists_uniform_valuation_bound_of_is_algebraic r S) S = ENNReal.ofReal (-r * T.exi_111 S) :=
    by
  simpa only [zero_stage_eq_self hS.1, zero_sub] using measure_slice_interval hS r 0

theorem measure_scaled_span_eq_of_real (hS : T.PrincipalPartBasis S) (r : ℝ) : T.rel S (T.exists_uniform_valuation_bound_of_is_algebraic r S) = ENNReal.ofReal (r * T.exi_111 S) :=
    by
  simpa only [zero_stage_eq_self hS.1, sub_zero] using measure_slice_interval hS 0 r

theorem principal_rotation_pairing (hS : T.PrincipalPartBasis S) (φ : ℝ) : T.exists_common_coordinate_indexing (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S) S = φ * T.exi_111 S := by
  rw [Closed_1.exists_common_coordinate_indexing, measure_slice_to_zero hS, measure_scaled_span_eq_of_real hS, neg_neg, neg_mul, ENNReal.toReal_ofReal',
    ENNReal.toReal_ofReal', max_zero_sub_max_neg_zero_eq_self]

theorem rank_add_le_of_sup_le {S'' : T.toint_102.Sub ι} (hS : T.PrincipalPartBasis S) (hS' : T.PrincipalPartBasis S') (hS'' : T.PrincipalPartBasis S'')
    (h : S ⊔ S' ≤ S'') :
    T.exi_111 S + T.exi_111 S' ≤ T.exi_111 S'' + T.exi_111 (S ⊓ S') := by
  have e := lattice_span_rank_add hS.1 hS.2.1 hS'.1 hS'.2.1
  rw [invariant_iff_forall_mem hS, invariant_iff_forall_mem hS', invariant_iff_forall_mem (hS.log_quadratic_bound hS')] at e
  linarith [submodule_dimension_mono hS'' (saturation_le_prime ((T.C ι).sup_mem hS.1 hS'.1) hS'' h)]

theorem intersection_rank_add_bound (t : Matrix κ ι ℤ) {B : T.toint_102.Sub κ} (hS : T.PrincipalPartBasis S)
    (hK : T.PrincipalPartBasis (S ⊓ exi_108 t ⊥))
    (hB : T.PrincipalPartBasis B) (h : S.map t ≤ B) : T.exi_111 S ≤ T.exi_111 (S ⊓ exi_108 t ⊥) + T.exi_111 B := by
  have e := lattice_span_inf t hS.1 hS.2.1
  rw [invariant_iff_forall_mem hS, invariant_iff_forall_mem hK] at e
  linarith [submodule_dimension_mono hB (saturation_le_prime (T.matrix_mem_1 t S hS.1) hB h)]

theorem rel_shift_pow_ne_top (hS : T.PrincipalPartBasis S) (hn : n ∈ T.L Unit) (φ : ℝ) : T.rel (T.exists_uniform_valuation_bound_of_is_algebraic φ S) (n.pow ι) ≠
    ∞ := rel_ne_top_of_generic_fiberwise (T.iterate_mem_ratio_closure φ S hS.1) (Closed_1.pow_mem_of_trivial_reduction hn)

theorem relative_index_inf_ne_top (hS : T.PrincipalPartBasis S) (hn : n ∈ T.L Unit) (φ : ℝ) :
    T.rel (T.exists_uniform_valuation_bound_of_is_algebraic φ S) (n.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic φ S) ≠ ∞ := by
  rw [inf_comm, T.rel_inf_right]
  exact rel_shift_pow_ne_top hS hn φ

theorem relative_weight_finite_of_le (hS : T.PrincipalPartBasis S) {φ : ℝ} (h : X ≤ T.exists_uniform_valuation_bound_of_is_algebraic φ S) : T.rel X S ≠ ∞ :=
    ne_top_of_le_ne_top (by simp [measure_slice_to_zero hS]) (T.rel_monotone_left h S)

theorem rel_inf_shift_ne_top (hS : T.PrincipalPartBasis S) (hn : n ∈ T.L Unit) (φ : ℝ) :
    T.rel S (n.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic φ S) ≠ ∞ :=
    rel_ne_top_trans (by simp [measure_scaled_span_eq_of_real hS]) (relative_index_inf_ne_top hS hn φ)

theorem relative_weight_difference_formula (hS : T.PrincipalPartBasis S) (hn : n ∈ T.L Unit) (φ : ℝ) : T.exists_common_coordinate_indexing (n.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S) S =
    φ * T.exi_111 S - (T.rel (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S) (n.pow ι)).toReal := by
  have hQP : n.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S := inf_le_right
  rw [relative_index_add ((T.ree_100 hQP).trans_ne ENNReal.zero_ne_top) (relative_index_inf_ne_top hS hn _)
      (relative_weight_finite_of_le hS le_rfl) ((measure_scaled_span_eq_of_real hS _).trans_ne ENNReal.ofReal_ne_top),
    relative_dimension_of_le hQP, principal_rotation_pairing hS, inf_comm, T.rel_inf_right]
  ring

theorem intersection_index_le_relative_measure (hS : T.PrincipalPartBasis S) (hn : n ∈ T.L Unit) {φ : ℝ} (h : 0 ≤ φ) :
    T.exists_common_coordinate_indexing (n.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S) S ≤ (T.rel (n.pow ι) (T.o.pow ι)).toReal := by
  have hP : T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S ⊓ T.o.pow ι = S := by
    simpa only [zero_stage_eq_self origin_mem_unit_cone_1, zero_stage_eq_self hS.1] using filtration_inf_eq hS (neg_nonpos.2 h)
  have e : T.rel (n.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S) S = T.rel (n.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S) (T.o.pow ι) :=
    T.rel_eq_of_inf_eq (by rw [inf_assoc, inf_assoc, hP, inf_eq_right.2 (hP.symm.le.trans inf_le_left)])
  rw [Closed_1.exists_common_coordinate_indexing, e]
  exact (sub_le_self _ ENNReal.toReal_nonneg).trans
    (ENNReal.toReal_mono (T.fin _ (Closed_1.pow_mem_of_trivial_reduction hn)).1 (T.rel_monotone_left inf_le_left _))

theorem signed_indicator_eq_and_abs (hS : T.PrincipalPartBasis S) {φ ψ : ℝ} (h : n ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) T.o) (hψ : φ ≤ ψ) :
    n.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-ψ) S = n.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S := by
  have hn' : n.pow ι ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (T.o.pow ι) :=
    (int_102.Sub.base_pow_mono h).trans_eq (transform_pow _ (T.matrix_card_le Unit origin_mem_lattice)).symm
  rw [← filtration_inf_eq hS (neg_le_neg hψ), inf_comm (T.exists_uniform_valuation_bound_of_is_algebraic (-ψ) S), ← inf_assoc, inf_eq_left.2 hn']

theorem nonneg_of_shift_le_neg_shift {φ : ℝ} (h : T.exists_uniform_valuation_bound_of_is_algebraic φ T.o ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) T.o) : 0 ≤ φ := by
  obtain ⟨ho, hr⟩ := principal_part_basis_pow (T := T) (ι := Unit)
  rw [Closed_1.pow_unit_1] at ho hr
  have e := measure_slice_interval ho φ (-φ)
  rw [T.ree_100 h, hr, Fintype.card_unit, Nat.cast_one, mul_one, eq_comm,
    ENNReal.ofReal_eq_zero] at e
  linarith

theorem relative_measure_variation_bound (hS : T.PrincipalPartBasis S) (hS' : T.PrincipalPartBasis S') (h : S ≤ S') {φ : ℝ} (hφ : 0 ≤ φ)
    (hn : T.exists_uniform_valuation_bound_of_is_algebraic φ T.o ≤ n) : T.rel (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S') (n.pow ι) ≤
      ENNReal.ofReal (2 * φ * (T.exi_111 S' - T.exi_111 S)) + T.rel (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S) (n.pow ι) := by
  have hn' : T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι) ≤ n.pow ι :=
    (transform_pow _ (T.matrix_card_le Unit origin_mem_lattice)).trans_le (int_102.Sub.base_pow_mono hn)
  refine (T.rel_triangle_1 _ (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S ⊔ n.pow ι) _).trans ?_
  rw [T.rel_sup_right_1]
  refine add_le_add_left ((T.rel_antitone_right_1 _ (sup_le_sup_left hn' _)).trans ?_) _
  rw [T.shift_sup_initial (-φ) φ S hS.1, show φ - -φ = 2 * φ by ring,
    Closed_1.rel_transform_eq _ hS'.1 (T.matrix_card_le ι (T.matrix_mem _ S hS.1))]
  simpa only [inf_eq_right.2 h, Closed_1.exists_group_factorization] using hS'.principal_basis_estimate hS (mul_nonneg zero_le_two hφ)

end Ari_102.FiniteMatrixIntegration
