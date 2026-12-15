module

public import P.Core_M91773
public import P.BasePowMono_M19577

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace Ari_102.FiniteMatrixIntegration
open int_102 int_102.Sub Closed_1
variable {T : Closed_1} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' X Y : T.toint_102.Sub ι} {n : T.toint_102.Sub Unit}

theorem relative_dimension_self (X : T.toint_102.Sub ι) : T.exists_common_coordinate_indexing X X = 0 := sub_self _

theorem relative_dimension_of_le (h : X ≤ Y) : T.exists_common_coordinate_indexing X Y = -(T.rel Y X).toReal := by
  rw [exists_common_coordinate_indexing, T.ree_100 h, ENNReal.toReal_zero, zero_sub]

theorem relative_dimension_of_ge (h : Y ≤ X) : T.exists_common_coordinate_indexing X Y = (T.rel X Y).toReal := by
  rw [exists_common_coordinate_indexing, T.ree_100 h, ENNReal.toReal_zero, sub_zero]

theorem coordinate_index_comparison (h : X ≤ Y) (hX : T.rel S X ≠ ∞) (hY : T.rel Y S ≠ ∞) : T.exists_common_coordinate_indexing X S ≤ T.exists_common_coordinate_indexing Y S :=
  sub_le_sub (ENNReal.toReal_mono hY (T.rel_monotone_left h S)) (ENNReal.toReal_mono hX (T.rel_antitone_right_1 S h))

theorem rel_ne_top_trans {Z : T.toint_102.Sub ι} (h : T.rel X Y ≠ ∞) (h' : T.rel Y Z ≠ ∞) : T.rel X Z ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h, h'⟩) (T.rel_triangle_1 X Y Z)

theorem rel_ne_top_of_generic_fiberwise (hX : X ∈ T.C ι) (hY : Y ∈ T.L ι) : T.rel X Y ≠ ∞ :=
  rel_ne_top_trans (relation_to_origin_finite hX) (T.fin Y hY).2

theorem origin_mem_lattice : T.o ∈ T.L Unit := int_102.Sub.pow_unit_1 T.o ▸ T.mem_valuation_subring_of_is_integral_2 Unit

theorem rel_100 (S : T.toint_102.Sub ι) : 0 ≤ T.exi_111 S := ENNReal.toReal_nonneg

theorem submodule_dimension_mono (hS' : T.PrincipalPartBasis S') (h : S ≤ S') : T.exi_111 S ≤ T.exi_111 S' :=
  ENNReal.toReal_mono (rel_ne_top_of_generic_fiberwise hS'.1 (transform_mem_of_mem 1 (T.mem_valuation_subring_of_is_integral_2 ι))) (T.rel_monotone_left h _)

theorem invariant_iff_forall_mem (hS : T.PrincipalPartBasis S) : T.exists_nsmul_mem_lattice_span S = S :=
  le_antisymm (saturation_le_prime hS.1 hS le_rfl) (principal_part_basis_limit hS.1 hS.2.1).2.1

theorem filtration_inf_eq (hS : T.PrincipalPartBasis S) {r s : ℝ} (h : r ≤ s) : T.exists_uniform_valuation_bound_of_is_algebraic r S ⊓ T.exists_uniform_valuation_bound_of_is_algebraic s (T.o.pow ι) = T.exists_uniform_valuation_bound_of_is_algebraic s S := by
  have e : s = r + (s - r) := by ring
  rw [e, matrix_pow_prod_add_single _ _ hS.1, matrix_pow_prod_add_single _ _ origin_mem_unit_cone_1, ← shift_inf r hS.1 (T.iterate_mem_ratio_closure _ _ origin_mem_unit_cone_1), hS.2.2 _ (sub_nonneg.2 h)]

theorem measure_slice_interval (hS : T.PrincipalPartBasis S) (r s : ℝ) :
    T.rel (T.exists_uniform_valuation_bound_of_is_algebraic r S) (T.exists_uniform_valuation_bound_of_is_algebraic s S) = ENNReal.ofReal ((s - r) * T.exi_111 S) := by
  rcases le_total r s with h | h
  · have e : s = r + (s - r) := by ring
    rw [← hS.rel_transform_eq (sub_nonneg.2 h), ← rel_transform_eq r hS.1 (T.iterate_mem_ratio_closure _ _ hS.1), ← matrix_pow_prod_add_single _ _ hS.1, ← e]
  · rw [T.ree_100 (span_power_bound_antitone_1 h hS.1), ENNReal.ofReal_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (rel_100 S))]

theorem measure_slice_to_zero (hS : T.PrincipalPartBasis S) (r : ℝ) : T.rel (T.exists_uniform_valuation_bound_of_is_algebraic r S) S = ENNReal.ofReal (-r * T.exi_111 S) := by
  simpa only [zero_stage_eq_self hS.1, zero_sub] using measure_slice_interval hS r 0

theorem measure_scaled_span_eq_of_real (hS : T.PrincipalPartBasis S) (r : ℝ) : T.rel S (T.exists_uniform_valuation_bound_of_is_algebraic r S) = ENNReal.ofReal (r * T.exi_111 S) := by
  simpa only [zero_stage_eq_self hS.1, sub_zero] using measure_slice_interval hS 0 r

theorem principal_rotation_pairing (hS : T.PrincipalPartBasis S) (φ : ℝ) : T.exists_common_coordinate_indexing (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S) S = φ * T.exi_111 S := by
  rw [exists_common_coordinate_indexing, measure_slice_to_zero, measure_scaled_span_eq_of_real, neg_neg, neg_mul, ENNReal.toReal_ofReal', ENNReal.toReal_ofReal']
  · exact max_zero_sub_max_neg_zero_eq_self _
  all_goals exact hS

theorem rank_add_le_of_sup_le {S'' : T.toint_102.Sub ι} (hS : T.PrincipalPartBasis S) (hS' : T.PrincipalPartBasis S') (hS'' : T.PrincipalPartBasis S'') (h : S ⊔ S' ≤ S'') :
    T.exi_111 S + T.exi_111 S' ≤ T.exi_111 S'' + T.exi_111 (S ⊓ S') := by
  have e := lattice_span_rank_add hS.1 hS.2.1 hS'.1 hS'.2.1
  rw [invariant_iff_forall_mem hS, invariant_iff_forall_mem hS', invariant_iff_forall_mem (hS.log_quadratic_bound hS')] at e
  linarith [submodule_dimension_mono hS'' (saturation_le_prime ((T.C ι).sup_mem hS.1 hS'.1) hS'' h)]

theorem intersection_rank_add_bound (t : Matrix κ ι ℤ) {B : T.toint_102.Sub κ} (hS : T.PrincipalPartBasis S) (hK : T.PrincipalPartBasis (S ⊓ exi_108 t ⊥))
    (hB : T.PrincipalPartBasis B) (h : S.map t ≤ B) : T.exi_111 S ≤ T.exi_111 (S ⊓ exi_108 t ⊥) + T.exi_111 B := by
  have e := lattice_span_inf t hS.1 hS.2.1
  rw [invariant_iff_forall_mem hS, invariant_iff_forall_mem hK] at e
  linarith [submodule_dimension_mono hB (saturation_le_prime (T.matrix_mem_1 t S hS.1) hB h)]

theorem rel_shift_pow_ne_top (hS : T.PrincipalPartBasis S) (hn : n ∈ T.L Unit) (φ : ℝ) : T.rel (T.exists_uniform_valuation_bound_of_is_algebraic φ S) (n.pow ι) ≠ ∞ :=
  rel_ne_top_of_generic_fiberwise (T.iterate_mem_ratio_closure φ S hS.1) (pow_mem_of_trivial_reduction hn)

theorem relative_index_inf_ne_top (hS : T.PrincipalPartBasis S) (hn : n ∈ T.L Unit) (φ : ℝ) :
    T.rel (T.exists_uniform_valuation_bound_of_is_algebraic φ S) (n.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic φ S) ≠ ∞ := by
  rw [inf_comm, T.rel_inf_right]
  exact rel_shift_pow_ne_top hS hn φ

theorem relative_weight_finite_of_le (hS : T.PrincipalPartBasis S) {φ : ℝ} (h : X ≤ T.exists_uniform_valuation_bound_of_is_algebraic φ S) : T.rel X S ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((T.rel_monotone_left h S).trans (measure_slice_to_zero hS φ).le)

theorem rel_inf_shift_ne_top (hS : T.PrincipalPartBasis S) (hn : n ∈ T.L Unit) (φ : ℝ) : T.rel S (n.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic φ S) ≠ ∞ :=
  rel_ne_top_trans ((measure_scaled_span_eq_of_real hS φ).trans_ne ENNReal.ofReal_ne_top) (relative_index_inf_ne_top hS hn φ)

theorem relative_weight_difference_formula (hS : T.PrincipalPartBasis S) (hn : n ∈ T.L Unit) (φ : ℝ) : T.exists_common_coordinate_indexing (n.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S) S =
    φ * T.exi_111 S - (T.rel (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S) (n.pow ι)).toReal := by
  rw [relative_index_add (S' := T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S) ((T.ree_100 inf_le_right).trans_ne ENNReal.zero_ne_top)
    (relative_index_inf_ne_top hS hn _) (relative_weight_finite_of_le hS le_rfl)
    ((measure_scaled_span_eq_of_real hS _).trans_ne ENNReal.ofReal_ne_top), principal_rotation_pairing hS, relative_dimension_of_le inf_le_right, inf_comm, T.rel_inf_right]
  ring

theorem intersection_index_le_relative_measure (hS : T.PrincipalPartBasis S) (hn : n ∈ T.L Unit) {φ : ℝ} (h : 0 ≤ φ) :
    T.exists_common_coordinate_indexing (n.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S) S ≤ (T.rel (n.pow ι) (T.o.pow ι)).toReal := by
  refine (sub_le_self _ ENNReal.toReal_nonneg).trans (ENNReal.toReal_mono (T.fin _ (pow_mem_of_trivial_reduction hn)).1 ?_)
  have e := filtration_inf_eq hS (neg_nonpos.2 h)
  rw [zero_stage_eq_self origin_mem_unit_cone_1, zero_stage_eq_self hS.1] at e
  calc T.rel (n.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S) S ≤ T.rel (n.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S) (n.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S ⊓ T.o.pow ι) :=
        T.rel_antitone_right_1 _ ((inf_le_inf_right _ inf_le_right).trans e.le)
    _ ≤ T.rel (n.pow ι) (T.o.pow ι) := (T.rel_inf_right _ _).trans_le (T.rel_monotone_left inf_le_left _)

theorem signed_indicator_eq_and_abs (hS : T.PrincipalPartBasis S) {φ ψ : ℝ} (h : n ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) T.o) (hψ : φ ≤ ψ) :
    n.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-ψ) S = n.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S := by
  have hn : n.pow ι ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (T.o.pow ι) := by
    rw [transform_pow _ (T.matrix_card_le _ origin_mem_lattice)]
    exact base_pow_mono h
  rw [← filtration_inf_eq hS (neg_le_neg hψ), ← inf_assoc, inf_right_comm, inf_eq_left.2 hn]

theorem nonneg_of_shift_le_neg_shift {φ : ℝ} (h : T.exists_uniform_valuation_bound_of_is_algebraic φ T.o ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) T.o) : 0 ≤ φ := by
  have := (T.toCommensurableSublatticeFamily.chart_density_strict_mono Unit).monotone
    (show (⟨_, transform_mem_of_mem φ origin_mem_lattice⟩ : T.L Unit) ≤ ⟨_, transform_mem_of_mem (-φ) origin_mem_lattice⟩ from h)
  simp only [chart_density_shift _ origin_mem_lattice, Fintype.card_unit, Nat.cast_one] at this
  linarith

theorem relative_measure_variation_bound (hS : T.PrincipalPartBasis S) (hS' : T.PrincipalPartBasis S') (h : S ≤ S') {φ : ℝ} (hφ : 0 ≤ φ)
    (hn : T.exists_uniform_valuation_bound_of_is_algebraic φ T.o ≤ n) : T.rel (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S') (n.pow ι) ≤
      ENNReal.ofReal (2 * φ * (T.exi_111 S' - T.exi_111 S)) + T.rel (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S) (n.pow ι) := by
  have ho : T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι) ≤ n.pow ι := by
    rw [transform_pow _ (T.matrix_card_le _ origin_mem_lattice)]
    exact base_pow_mono hn
  refine (T.rel_triangle_1 _ (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) S ⊔ n.pow ι) _).trans (add_le_add ?_ (T.rel_sup_right_1 _ _).le)
  have hw := hS'.principal_basis_estimate hS (by positivity : 0 ≤ 2 * φ)
  rw [inf_eq_right.2 h, exists_group_factorization, ← rel_transform_eq (-φ) hS'.1 ((T.C ι).sup_mem hS.1 (T.iterate_mem_ratio_closure _ _ origin_mem_unit_cone_1)),
    transform_sup _ hS.1 (T.iterate_mem_ratio_closure _ _ origin_mem_unit_cone_1), ← matrix_pow_prod_add_single _ _ origin_mem_unit_cone_1, show -φ + 2 * φ = φ by ring] at hw
  exact (T.rel_antitone_right_1 _ (sup_le_sup_left ho _)).trans hw

end Ari_102.FiniteMatrixIntegration
