import P.IterateLeSuccLevel_M66021
import P.IterateActionNeZero_M45495
import P.ExistsUniformDegreeBound_M21649
set_option autoImplicit false

namespace ValuedPolynomialAlgebra.Z
open ArithmeticPolynomials_5 ArithmeticPolynomials_5.C Function
attribute [local irreducible] exists_ring_maps_with_nilpotent_images W T
variable {i c c' : ℕ} {f g : ℕ → ℕ}

theorem ack_succ_add (i n x : ℕ) : (ack i)^[n] x ≤ ack (i + 1) (x + n) := by
  induction n with
  | zero => exact (lt_ack_right _ _).le
  | succ n ih => rw [iterate_succ_apply', ← add_assoc, ack_succ_succ]; exact ack_mono_right i ih
def has_normalized_inverse_data (i c : ℕ) (f : ℕ → ℕ) : Prop := ∀ x, f x ≤ (ack i)^[c] x
theorem has_normalized_inverse_data.comp (h : has_normalized_inverse_data i c f) (h' : has_normalized_inverse_data i c' g) : has_normalized_inverse_data i (c + c') fun x => f (g x) := fun x =>
  ((h _).trans ((ack_mono_right i).iterate c (h' x))).trans_eq (iterate_add_apply _ _ _ _).symm
theorem norm_word_sum_le (h : 3 ≤ i) (k x : ℕ) : exists_ring_maps_with_nilpotent_images k x ≤ (ack i)^[k] x := by
  induction k with
  | zero => rw [exists_ring_maps_with_nilpotent_images]; rfl
  | succ k ih =>
    rw [iterate_succ_apply', refinement_succ_eq_mul]
    refine le_trans ?_ ((ack_mono_left _ h).trans (ack_mono_right i ih))
    have := Nat.one_le_two_pow (n := exists_ring_maps_with_nilpotent_images k x)
    show _ ≤ ack 3 _
    rw [ack_three, pow_add]
    omega
theorem arithmetic_bound_sq (h : 3 ≤ i) (k : ℕ) : has_normalized_inverse_data i (k + 6) (T k) := fun x => by
  have b : ContainsSpecialLinear_1 (exists_ring_maps_with_nilpotent_images 5 x) := le_trans (by simp [exists_ring_maps_with_nilpotent_images]) (matrix_diff_mono 5 x.zero_le)
  rw [T]
  exact ((matrix_diff_mono k ((Le.add (j := 0) (Le.measure_singleton_eq_zero (term_le_fibre_bound 5 x)) (Le.bounded_projection_nat_cast le_rfl) b).trans_eq (map_polynomial_map _ _ _))).trans_eq (map_polynomial_map _ _ _)).trans
    (norm_word_sum_le h _ _)
theorem has_normalized_inverse_data.valuation_le_aeval_pow (h : has_normalized_inverse_data i c f) (ite_102 : 3 ≤ i) (k : ℕ) (hc : c ≤ 65536 := by omega) : has_normalized_inverse_data (i + 1) (1 + (k + 2 + 6)) fun x => f^[T k x] x :=
  fun x => ((iterate_le_succ_level (ack_mono_right i) h _ x).trans ((ack_succ_add _ _ _).trans (ack_mono_right _ (flat_local_transfer_1 2 k ((Le.measure_singleton_eq_zero (le_iterate _ _)).add
    ((Le.bounded_projection_nat_cast hc).mul (Le.measure_singleton_eq_zero le_rfl))))))).trans (has_normalized_inverse_data.comp (c := 1) (f := ack (i + 1)) (fun _ => le_rfl) (arithmetic_bound_sq (by omega) (k + 2)) x)
theorem normalized_inverse_for_real_variables : has_normalized_inverse_data 4 17 W := fun x => by
  rw [W]
  exact ((norm_word_sum_le le_rfl _ _).trans ((ack_succ_add _ _ _).trans (ack_mono_right _ (flat_local_transfer_1 1 9 (Le.add Le.exists_exponential_counting_parameters (Le.measure_singleton_eq_zero le_rfl)))))).trans
    (has_normalized_inverse_data.comp (c := 1) (f := ack 4) (fun _ => le_rfl) (arithmetic_bound_sq (by omega) 10) x)
theorem small_index_finset_bound (k x : ℕ) (h : k ≤ 10 := by omega) : T k x ≤ ack 6 x := by
  have a : x + (k + 6) ≤ ack 5 x := by
    refine le_trans ?_ ((ack_succ_right_le_ack_succ_left 3 (x + 1)).trans (ack_succ_right_le_ack_succ_left 4 x))
    have := Nat.lt_two_pow_self (n := x)
    rw [ack_three, add_assoc, add_assoc, pow_add]
    omega
  exact ((arithmetic_bound_sq le_rfl k x).trans (ack_succ_add _ _ _)).trans (((ack_mono_right 4 a).trans_eq (ack_succ_succ 4 x).symm).trans
    (ack_succ_right_le_ack_succ_left 5 x))

theorem exists_exponential_counting_parameters {N δ d M : ℕ} (two : 2 ≤ δ) (d1 : 0 < d) (hM : M ≤ ((N + 1) * d) ^ d) :
    T 9 ((map_padic_matrix_to_complex norm_kronecker_eq_mul)^[M + 2] (M + δ + (d + 1))) + 2 ≤ ack 7 (N + δ + d) := by
  obtain ⟨n, hn⟩ : ∃ n, N + δ + d = n + 3 := Nat.exists_eq_add_of_le' (by omega)
  have b : has_normalized_inverse_data 5 _ (map_padic_matrix_to_complex norm_kronecker_eq_mul) := (arithmetic_bound_sq (by omega) 12).comp ((normalized_inverse_for_real_variables.valuation_le_aeval_pow (by omega) 110).comp (arithmetic_bound_sq (by omega) 40))
  replace hM : M ≤ T 4 (n + 3) := hM.trans (flat_local_transfer_1 4 0 ((((Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 0)).add Le.exists_exponential_counting_parameters).mul (Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 0))).pow (Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 0))))
  rw [hn, ack_succ_succ, ack_succ_succ, ack_succ_succ]
  exact ((flat_local_transfer_1 1 9 ((Le.measure_singleton_eq_zero le_rfl).add Le.exists_exponential_counting_parameters) le_rfl).trans (small_index_finset_bound _ _)).trans (ack_mono_right _ (((iterate_le_succ_level (ack_mono_right 5) b _ _).trans
    (ack_succ_add _ _ _)).trans (ack_mono_right _ (((flat_local_transfer_1 3 4 ((((Le.measure_singleton_eq_zero hM).add (Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 4))).add (Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 4))).add
      (Le.mul Le.exists_exponential_counting_parameters ((Le.measure_singleton_eq_zero hM).add Le.exists_exponential_counting_parameters))) le_rfl).trans (small_index_finset_bound _ _)).trans (ack_mono_right _ (by
        have := add_lt_ack (6 + 1) n; omega))))))

open HomogeneousFieldForms.CompatibleValuationFamily ValuedFieldExtensions_3.S in
theorem top : polynomial_filtration_condition_2 := fun red no N δ two K _ _ f => not_lt.1 fun h => by
  obtain ⟨M, hM, st⟩ := exists_uniform_degree_bound (k := E291425.base_field) N (Module.finrank ℚ K)
  have b := exists_exponential_counting_parameters two Module.finrank_pos hM
  generalize ack 7 _ = B at b h
  obtain ⟨b', rfl⟩ : ∃ b', B = b' + 1 := ⟨B - 1, by omega⟩
  obtain ⟨S⟩ := st δ (T 9 ((map_padic_matrix_to_complex norm_kronecker_eq_mul)^[M + 2] (M + δ + (Module.finrank ℚ K + 1)))) K f.F f.hom f.eq_zero_of_residue_pairings rfl ValuedFieldExtensions_6.affineHeight_1 _
    Height.logHeight_nonneg (fun e L hL => by
      choose P scaled_corrections_mem_valuation_subring BinaryPolynomial_1 using hL
      refine (HomogeneousFieldForms.norm_kernel_descent P scaled_corrections_mem_valuation_subring).imp fun C hC x => ?_
      rw [show L (ValuedFieldExtensions_3.CompatibleValuationFamily.exists_ring_model_of_product_independence fun s j => e s (x j)) = _ from funext fun t => (BinaryPolynomial_1 t _).symm]
      refine (hC _).trans (add_le_add (mul_le_mul_of_nonneg_left ((affine_height_prod_le_sum _ _).trans_eq ?_) (Nat.cast_nonneg _)) le_rfl)
      rw [Finset.sum_congr rfl fun s _ => affine_height_eq_normalized_log_height (e s) x, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Module.finrank_pos.ne')])
    ((lt_of_le_of_lt (Nat.cast_le.2 (by omega)) h).trans_le (Set.encard_le_encard fun x hx => by
      obtain ⟨C, hC⟩ := analytic_growth_of_local_bounds two f x.rep
      refine HomogeneousFieldForms.WeightedIrreducibilityBounds.mono Height.logHeight_nonneg (l := b') (by omega) ⟨(b' + 1) * C, fun n =>
        (mul_le_mul_of_nonneg_left (hC n) (by positivity)).trans ?_⟩
      rw [mul_add, ← mul_assoc, ← Nat.cast_succ]
      exact add_le_add (mul_le_of_le_one_left (by positivity) hx) le_rfl))
  obtain ⟨_, _, k, D, o⟩ := red norm_kronecker_eq_mul (fun _ _ h => iterate_le_iterate (transform_mono le_rfl h) h) (fun k => iterate_le_iterate (Nat.zero_le _) le_rfl) M δ _ _ _ two le_rfl
    le_rfl S
  exact no _ _ _ D k o

open ValuedFieldExtensions_3.S in
theorem exists_uniform_eventual_bound (h : projective_point_field_condition) : Uniform_1 := fun N δ two K _ _ f => le_trans (Set.encard_le_encard fun x ⟨m, n, c, l, e⟩ => by
  have a := congrArg f.iff_exists_bounded_block_data e
  rw [block_data_smul_eq f _ (left_ne_zero_of_smul (e.symm.trans_ne (iterate_action_ne_zero f x.rep_nonzero n))), height_of_iterated_action f two, height_of_iterated_action f two] at a
  rw [Set.mem_setOf_eq, (mul_eq_mul_right_iff.1 a).resolve_left (pow_lt_pow_right₀ (by exact_mod_cast two) l).ne', mul_zero]
  exact zero_le_one) (h N δ two K f)
open ValuedFieldExtensions_3.S in
theorem field_tower_derivation_property_of_uniformity (h : projective_point_field_condition) : BoundedSpecialization := fun N δ two K _ _ f x x0 valuation_eq_uniformizer_pow_2 => not_le.1 fun l => by
  replace h := h N δ two K f
  generalize ack 7 _ = B at h l
  have i : Injective fun j : Fin (B + 1) => Projectivization.mk K _ (iterate_action_ne_zero f x0 j) :=
    Injective.of_lt_imp_ne fun a b r e => ((Projectivization.mk_eq_mk_iff' K _ _ _ _).1 e.symm).elim fun c e => valuation_eq_uniformizer_pow_2 ⟨a, b, c, r, e.symm⟩
  have := (i.encard_range.ge.trans (Set.encard_le_encard (Set.range_subset_iff.2 fun j => ?_))).trans h
  · simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_le] at this
    omega
  obtain ⟨c, e⟩ := Projectivization.exists_smul_eq_mk_rep K _ (iterate_action_ne_zero f x0 j)
  rw [Set.mem_setOf_eq, ← e, Units.smul_def, block_data_smul_eq f _ c.ne_zero, height_of_iterated_action f two, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right ?_ (ge_of_tendsto' (conv f two x) fun n =>
    div_nonneg (Height.logHeight_nonneg _) (by positivity))).trans l
  exact_mod_cast Nat.mul_le_mul_left B (Nat.pow_le_pow_right (by omega) j.is_le)

end ValuedPolynomialAlgebra.Z
