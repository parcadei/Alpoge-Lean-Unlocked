import P.ExistsUniformAdjointResidualBound_M70619

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.fib_100
open Matrix Module finite_scale_index.L
variable {D : IsHypersurfacePresentation} {U U' V W : RootCorootAxioms D.n} {u u' : ℕ → transform_compatible D.n ℤ}

theorem ad_mul_vec_mem_extension (h : ∀ x ∈ U, ∀ x' ∈ V, ad D.L ℚ x *ᵥ x' ∈ W) {y z : complex_coordinate_condition D.n period_map_absolute_value_bound} (a : y ∈ variable_degree_and_coeff_le U) (b : z ∈ variable_degree_and_coeff_le V) :
    ad D.L period_map_absolute_value_bound y *ᵥ z ∈ variable_degree_and_coeff_le W := by
  rw [ad_mul_vec_eq_neg_swap]
  refine neg_mem (mat_101 (fun x c => ?_) y a)
  rw [ad_mul_vec_eq_neg_swap, adjoint_reduction_eq]
  exact neg_mem (mul_vec_mem_degree_bound (h x c) b)
theorem mem_extended_centralizer_iff {y : complex_coordinate_condition D.n period_map_absolute_value_bound} : y ∈ variable_degree_and_coeff_le (D.exists_common_valuation_denominator U) ↔ ∀ x ∈ variable_degree_and_coeff_le U, ad D.L period_map_absolute_value_bound x *ᵥ y = 0 :=
  ⟨fun h _ a => eq_zero_of_mem_bottom (ad_mul_vec_mem_extension (fun x b _ c => mem_matrix_centralizer_iff.1 c x b) a h),
    fun h φ => mem_matrix_centralizer_iff.2 fun x a => mul_vec_comp_eq_zero (by rw [← adjoint_reduction_eq]; exact h _ (mem_scalar_extension_iff.2 a)) φ⟩
def coordinate_eq_zero_of_single_mem_span (D : IsHypersurfacePresentation) (U : RootCorootAxioms D.n) : RootCorootAxioms D.n :=
  ⨅ x ∈ U, LinearMap.ker (replicateRow (Fin 1) (scaled_mul_mem_filtration D.L ℚ *ᵥ x)).mulVecLin
theorem mem_killing_orthogonal_iff {z : complex_coordinate_condition D.n ℚ} : z ∈ coordinate_eq_zero_of_single_mem_span D U ↔ ∀ x ∈ U, killing_pairing_ne_zero D z x = 0 := by
  simp only [coordinate_eq_zero_of_single_mem_span, Submodule.mem_iInf, LinearMap.mem_ker, killing_pairing_ne_zero, dotProduct_comm z]
  exact forall₂_congr fun _ _ => ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
theorem map_killing_pairing (φ : period_map_absolute_value_bound →ₗ[ℚ] ℚ) (y : complex_coordinate_condition D.n period_map_absolute_value_bound) (x : complex_coordinate_condition D.n ℚ) : φ (killing_pairing_ne_zero D y (skew_adjoint_of_hermitian_contraction x)) = killing_pairing_ne_zero D (φ ∘ y) x := by
  rw [killing_pairing_ne_zero, killing_pairing_ne_zero, filtration_map_mod_principal, skew_adjoint_equivariant, dotProduct_comm, dotProduct_comm (φ ∘ y)]
  exact congrFun (map_mul_vec_eq_mul_vec_map φ (replicateRow (Fin 1) (scaled_mul_mem_filtration D.L ℚ *ᵥ x)) y) 0
theorem mem_extended_orthogonal_iff {y : complex_coordinate_condition D.n period_map_absolute_value_bound} : y ∈ variable_degree_and_coeff_le (coordinate_eq_zero_of_single_mem_span D U) ↔ ∀ x ∈ variable_degree_and_coeff_le U, killing_pairing_ne_zero D y x = 0 := by
  refine ⟨fun h x a => ?_, fun h φ => mem_killing_orthogonal_iff.2 fun x a => by rw [← map_killing_pairing, h _ (mem_scalar_extension_iff.2 a), map_zero]⟩
  have := mat_101 (g := replicateRow (Fin 1) y * scaled_mul_mem_filtration D.L period_map_absolute_value_bound) (W := ⊥) (fun z b => by
    rw [← mulVec_mulVec]
    exact funext fun _ => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ =>
      (map_killing_pairing φ y z).trans (mem_killing_orthogonal_iff.1 (h φ) z b)) x a
  rw [← mulVec_mulVec] at this
  exact congrFun this 0
theorem sub_mul_vec_mem_coordinate_space {N : ℕ} {v : transform_compatible D.n ℤ} :
    D.HomogeneousMetricData U N v ↔ 0 < N ∧ ∀ x, pairing_condition_of_abs_det_le v *ᵥ x ∈ U ∧ ((N : ℚ) • (1 : transform_compatible D.n ℚ) - pairing_condition_of_abs_det_le v) *ᵥ x ∈ coordinate_eq_zero_of_single_mem_span D U := by
  have e : ∀ a, ((N : ℚ) • (1 : transform_compatible D.n ℚ) - pairing_condition_of_abs_det_le v) *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a = (N : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a - prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (v *ᵥ a) := fun a => by
    rw [sub_mulVec, smul_mulVec, one_mulVec, int_mul_vec_cast_rat]
  refine and_congr_right fun _ => ⟨fun h x => abs_le_one_of_is_integral (U := ⊤) (W := U.comap (pairing_condition_of_abs_det_le v).mulVecLin ⊓
    (coordinate_eq_zero_of_single_mem_span D U).comap ((N : ℚ) • (1 : transform_compatible D.n ℚ) - pairing_condition_of_abs_det_le v).mulVecLin) (fun a _ => ⟨?_, ?_⟩) trivial, fun h a => ⟨?_, ?_⟩⟩
  · exact (congrArg (· ∈ U) (int_mul_vec_cast_rat v a)).mp (h a).1
  · exact (congrArg (· ∈ coordinate_eq_zero_of_single_mem_span D U) (e a)).mpr (mem_killing_orthogonal_iff.2 (h a).2)
  · exact (congrArg (· ∈ U) (int_mul_vec_cast_rat v a)).mpr (h _).1
  · exact mem_killing_orthogonal_iff.1 (e a ▸ (h _).2)
theorem exists_homogeneous_metric_data_1 {N : ℕ} (h : D.subalgebra_compatibility U N) : ∃ v, D.HomogeneousMetricData U N v := by
  choose b p q using fun j => h.2 (Pi.single j 1)
  refine ⟨of fun i j => b j i, sub_mul_vec_mem_coordinate_space.2 ⟨h.1, fun x => ?_⟩⟩
  rw [pi_eq_sum_univ' x, mulVec_sum, mulVec_sum]
  refine ⟨sum_mem fun j _ => ?_, sum_mem fun j _ => ?_⟩ <;> rw [mulVec_smul] <;> refine Submodule.smul_mem _ _ ?_
  · rw [mulVec_single_one]; exact p j
  · refine (congrArg (· ∈ coordinate_eq_zero_of_single_mem_span D U) (funext fun i => ?_)).mp (mem_killing_orthogonal_iff.2 (q j))
    by_cases e : i = j <;> simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, e]
theorem inf_coordinate_kernel_le_bot {N : ℕ} {v : transform_compatible D.n ℤ} (h : D.HomogeneousMetricData U N v) : U ⊓ coordinate_eq_zero_of_single_mem_span D U ≤ ⊥ := fun z ⟨a, b⟩ =>
  eq_zero_of_mulVec_eq_zero (killing_det_ne_zero D.mem) (funext fun i => by
    have e := mem_killing_orthogonal_iff.1 ((sub_mul_vec_mem_coordinate_space.1 h).2 (Pi.single i 1)).2 z a
    have e' := mem_killing_orthogonal_iff.1 b _ ((sub_mul_vec_mem_coordinate_space.1 h).2 (Pi.single i 1)).1
    rw [killing_pairing_ne_zero, scaled_pairing_comm] at e'
    rw [killing_pairing_ne_zero, sub_mulVec, sub_dotProduct, e', sub_zero, smul_mulVec, one_mulVec, smul_dotProduct, single_dotProduct, one_mul] at e
    exact (mul_eq_zero.1 e).resolve_left (Nat.cast_ne_zero.2 h.1.ne'))

theorem k : K := fun D u u' w U U' h => by
  have g := (prefix_permutation_iff w.c).1 h
  refine ⟨exists_rank_bound_of_valuation_le w.i g, fun V V' h' => ?_, finite_prefix_permutation_of_congruence w.c fun x a => ?_, (prefix_permutation_iff w.symm.c).2 fun y a => mem_extended_centralizer_iff.2 fun x b => ?_,
    fun r => ?_⟩
  · have g' := (prefix_permutation_iff w.c).1 h'
    refine ⟨(prefix_permutation_iff w.c).2 fun y a => mem_extension_inf (g y (variable_degree_bound_mono inf_le_left a)) (g' y (variable_degree_bound_mono inf_le_right a)),
      finite_prefix_permutation_of_congruence w.c fun x a => ?_⟩
    obtain ⟨b, p, c, q, rfl⟩ := Submodule.mem_sup.1 a
    rw [map_add, mulVec_add]
    exact add_mem (variable_degree_bound_mono le_sup_left (g _ (mem_scalar_extension_iff.2 p))) (variable_degree_bound_mono le_sup_right (g' _ (mem_scalar_extension_iff.2 q)))
  · refine (Submodule.span_le (p := (((variable_degree_and_coeff_le (D.aev_100 U')).comap (rational_matrix_bound_base u).mulVecLin).restrictScalars ℚ).comap skew_adjoint_of_hermitian_contraction)).2 ?_ a
    rintro _ ⟨b, p, c, q, rfl⟩
    show rational_matrix_bound_base u *ᵥ skew_adjoint_of_hermitian_contraction _ ∈ variable_degree_and_coeff_le _
    rw [← skew_adjoint_equivariant, ← adjoint_reduction_eq, w.h.exists_integral_commutator_expansion]
    refine ad_mul_vec_mem_extension (fun x a x' b => ?_) (g _ (mem_scalar_extension_iff.2 p)) (g _ (mem_scalar_extension_iff.2 q))
    exact Submodule.subset_span ⟨x, a, x', b, rfl⟩
  · rw [← w.symm.exists_uniform_adjoint_residual_bound x, ← w.symm.h.exists_integral_commutator_expansion, mem_extended_centralizer_iff.1 a _ (g x b), mulVec_zero]
  have g' := (adjoin_generator_comparison w.i g r).1
  refine ⟨(prefix_permutation_iff w.symm.c).2 g', fun N v N' p d => ?_⟩
  obtain ⟨t, q⟩ := exists_homogeneous_metric_data_1 d
  obtain ⟨residue_comparison_coordinate_transform, p⟩ := sub_mul_vec_mem_coordinate_space.1 p
  obtain ⟨h_loc_20138, q'⟩ := sub_mul_vec_mem_coordinate_space.1 q
  have z : (N' : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h_loc_20138.ne'
  have s : ∀ x, ((N / N' : ℚ) • pairing_condition_of_abs_det_le t) *ᵥ x ∈ U' ∧ ((N : ℚ) • (1 : transform_compatible D.n ℚ) - (N / N' : ℚ) • pairing_condition_of_abs_det_le t) *ᵥ x ∈ coordinate_eq_zero_of_single_mem_span D U' := fun x => by
    rw [show (N : ℚ) • (1 : transform_compatible D.n ℚ) = (N / N' : ℚ) • (N' : ℚ) • 1 by rw [smul_smul, div_mul_cancel₀ _ z], ← smul_sub,
      smul_mulVec, smul_mulVec]
    exact ⟨U'.smul_mem _ (q' x).1, Submodule.smul_mem _ _ (q' x).2⟩
  have e : rational_matrix_bound_base (fun M => u M * v * u' M) = map_mod_principal ((N / N' : ℚ) • pairing_condition_of_abs_det_le t) := mulVec_injective (funext fun y => by
    rw [surjective_intertwiner_comp_automorphism, surjective_intertwiner_comp_automorphism, parabolic_lie_automorphism_transform, ← mulVec_mulVec, ← mulVec_mulVec, ← sub_eq_zero]
    refine eq_zero_of_mem_bottom (variable_degree_bound_mono (inf_coordinate_kernel_le_bot q) (mem_extension_inf (sub_mem (g _ (mul_vec_mem_degree_bound (fun x _ => (p x).1) (mem_top_degree_bound _)))
      (mul_vec_mem_degree_bound (fun x _ => (s x).1) (mem_top_degree_bound _))) ?_))
    have a := sub_mem (mul_vec_mem_degree_bound (fun x _ => (s x).2) (mem_top_degree_bound y)) (mem_extended_orthogonal_iff.2 fun x b => (congrArg _ (w.exists_uniform_adjoint_residual_bound x).symm).trans
      ((w.k _ _).trans (mem_extended_orthogonal_iff.1 (mul_vec_mem_degree_bound (fun x _ => (p x).2) (mem_top_degree_bound (rational_matrix_bound_base u' *ᵥ y))) _ (g' x b))))
    rwa [map_sub, map_sub, map_smul, map_rat_matrix_one, sub_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, one_mulVec,
      mulVec_sub, mulVec_smul, w.exists_uniform_adjoint_residual_bound, sub_sub_sub_cancel_left] at a)
  obtain ⟨v', ev⟩ := exists_integral_matrix_lift ((w.c.mul (.const v)).mul w.symm.c) e
  refine ⟨v', sub_mul_vec_mem_coordinate_space.2 ⟨residue_comparison_coordinate_transform, ev ▸ s⟩, (lattice_congruence_iff_reduction_eq w.c w.c).2 ?_⟩
  rw [← ev, ← e, surjective_intertwiner_comp_automorphism, surjective_intertwiner_comp_automorphism, parabolic_lie_automorphism_transform, mul_assoc, w.symm.i, mul_one]

end finite_scale_index.fib_100
