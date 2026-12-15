module
public import P.SumSumDiagonalOffDiagonal_M51047
public import P.MapAevalInt_M91920
public import P.AlgOfSizeMono_M77159

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.composite_growth_bound

open MvPolynomial w_arith.AbelianHeights_1 w_arith.AnalyticHypotheses w_arith.number_field_valuation_condition_1 Matrix Complex

variable {g M : ℕ}

theorem inverse_scalar_mem_localization (T : FramedConeData g M) {N : ℕ} (hN : 0 < N) (hc : T.c ∣ N) (o : Fin T.r) :
    (T.c : period_scalar_algebra g)⁻¹ ∈ localization_relation_of_weighted_sum_eq_zero (period_scalar_algebra g) (T.exists_denominator_of_polynomial_relation N o) := by
  obtain ⟨q, hq⟩ := hc
  have tan_101 : (q : period_scalar_algebra g) ≠ 0 := Nat.cast_ne_zero.2 fun h => by simp [h] at hq; omega
  have h_le_8713 : (T.c : period_scalar_algebra g) ≠ 0 := Nat.cast_ne_zero.2 T.constant_coeff_pos_of_quadratic.ne'
  have hch := T.cone_coordinate_ne_zero o
  have e : (T.c : period_scalar_algebra g)⁻¹ = (q : period_scalar_algebra g) *
      algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.cone.coordinate_ring_quotient_mk (T.ch o)) *
        (algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.exists_denominator_of_polynomial_relation N o))⁻¹ := by
    rw [T.map_character_coordinate, hq]
    push_cast
    field_simp
  rw [e]
  exact mul_mem (mul_mem (Subalgebra.natCast_mem _ q) (Subalgebra.algebraMap_mem _ _))
    (Algebra.subset_adjoin (Set.mem_singleton _))

theorem frame_index_mem_range (T : FramedConeData g M) {N : ℕ} (hN : 0 < N) (hc : T.c ∣ N) (o : Fin T.r)
    (f : Frame g M) :
    period_algebra_map g (frame_index M f) ∈ (algebraMap (T.polynomial_level_index_type N o) (period_scalar_algebra g)).range := by
  have h_le_8713 : (T.c : period_scalar_algebra g) ≠ 0 := Nat.cast_ne_zero.2 T.constant_coeff_pos_of_quadratic.ne'
  refine ⟨⟨(T.c : period_scalar_algebra g)⁻¹, inverse_scalar_mem_localization T hN hc o⟩ *
    algebraMap T.cone.generated_field_subalgebra (T.polynomial_level_index_type N o) (T.cone.coordinate_ring_quotient_mk (T.cone.W (T.frame_equiv.symm f))), ?_⟩
  rw [map_mul, T.map_intermediate_algebra_map]
  show (T.c : period_scalar_algebra g)⁻¹ * algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.cone.coordinate_ring_quotient_mk (T.cone.W (T.frame_equiv.symm f))) = _
  rw [T.map_coordinate_eq_period_fraction, T.map_cone_weight, Equiv.apply_symm_apply, period_map_smul, ← mul_assoc,
    inv_mul_cancel₀ h_le_8713, one_mul]

theorem period_map_variable_theta (T : FramedConeData g M) (a : T.cone.θ) :
    algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.cone.coordinate_ring_quotient_mk (X (.inl a))) = period_algebra_map g (theta_constant M (T.index_equiv_3 a)) := by
  simpa using PolynomialRelations_11.FramedConeData.period_map_inverse_index_theta T (T.index_equiv_3 a)

theorem cone_evaluation_eq_scaled_frame_index (T : FramedConeData g M) (φ : T.cone.Φ) :
    algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.cone.coordinate_ring_quotient_mk (T.cone.W φ)) =
      T.c * period_algebra_map g (frame_index M (T.frame_equiv φ)) := by
  rw [T.map_coordinate_eq_period_fraction, T.map_cone_weight, period_map_smul]

theorem frame_coordinate_sum {ι : Type} [Fintype ι] (f : Frame g M) (i : polynomial_grid g) (w : ι → polynomial_grid g → period_scalar_algebra g) :
    frame_coordinate_1 f i (∑ c, w c) = ∑ c, frame_coordinate_1 f i (w c) := by
  simp only [frame_coordinate_eq_sum, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem framed_cone_relation_evaluation (T : FramedConeData g M) (R : Der_100 g M → rank_condition_space g M →
    rank_condition_space g M → Der_100 g M → MvPolynomial (Option (Der_100 g M)) ℤ)
    (U : T.cone.A → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) (a : T.cone.θ) (e e' : rank_condition_space g M)
    (c : T.cone.θ) :
    algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (Ideal.Quotient.mk T.cone.I ((framed_cone_polynomial_condition T R U).R a e e' c)) =
      aeval (fun o : Option (Der_100 g M) => o.elim (algebraMap ℂ (period_scalar_algebra g) (residue_character_component M))
        fun b => period_algebra_map g (theta_constant M b)) (R (T.index_equiv_3 a) e e' (T.index_equiv_3 c)) := by
  show ((algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g)).comp (Ideal.Quotient.mk T.cone.I)) (aeval _ _) = _
  erw [map_aeval_int_3]
  congr 2
  funext o
  cases o with
  | none =>
    show algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.cone.coordinate_ring_quotient_mk T.root) = _
    rw [T.map_coordinate_eq_period_eval, T.map_root_1, period_map_complex_scalar]
    rfl
  | some b =>
    show algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.cone.coordinate_ring_quotient_mk (X (.inl (T.index_equiv_3.symm b)))) = _
    rw [period_map_variable_theta, Equiv.apply_symm_apply]
    rfl

theorem framed_cone_even_level_descent (T : FramedConeData g M) (hM : 0 < M) (h2 : 2 ∣ M) {N : ℕ} (hN : 0 < N) (hN2 : 2 * T.N₀ ∣ N)
    (hc : T.c ∣ N) {s : ℕ} {R : Der_100 g M → rank_condition_space g M → rank_condition_space g M →
      Der_100 g M → MvPolynomial (Option (Der_100 g M)) ℤ} (hR : iterated_rank_relation s R)
    (U : T.cone.A → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) (c₀ : Der_100 g M) (φ : T.cone.Φ)
    (i : polynomial_grid g) :
    ∃ (v : Matrix (Fin g) (Fin g) (period_scalar_algebra g)) (d : Der_100 g M → Derivation ℤ (period_scalar_algebra g) (period_scalar_algebra g)),
      (∀ c j, d c (algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.cone.coordinate_ring_quotient_mk (X (.inl (T.index_equiv_3.symm (T.frame_equiv φ j)))))) =
        if i = j then algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.cone.coordinate_ring_quotient_mk (T.cone.W φ)) else 0) ∧
      (∀ o c a, d c (period_scalar_of_rank_data_1 M a / period_scalar_of_rank_data_1 M c) ∈
        exists_chart_for_parameter_fiber (localization_relation_of_weighted_sum_eq_zero (period_scalar_algebra g) (T.exists_denominator_of_polynomial_relation N o)) (period_scalar_of_rank_data_1 M) c) ∧
      (∀ c z, d c z = d c₀ z - ∑ j, ∑ l, v j l *
        (period_coord_derivation l (period_scalar_of_rank_data_1 M c / period_scalar_of_rank_data_1 M c₀) /
          (period_scalar_of_rank_data_1 M c / period_scalar_of_rank_data_1 M c₀) * period_coord_derivation j z)) ∧
      (∀ o (e e' : Der_100 g M), period_generator M e ⬝ᵥ v *ᵥ period_generator M e' ∈
        localization_relation_of_weighted_sum_eq_zero (period_scalar_algebra g) (T.exists_denominator_of_polynomial_relation N o)) ∧
      ∀ a (e e' : rank_condition_space g M), 2 ^ g * algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g)
          (Ideal.Quotient.mk T.cone.I (X (.inl a))) ^ 2 * (period_generator M e.1 ⬝ᵥ v *ᵥ period_generator M e'.1) =
        ∑ c, algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (Ideal.Quotient.mk T.cone.I ((framed_cone_polynomial_condition T R U).R a e e' c)) *
          d c₀ (algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (Ideal.Quotient.mk T.cone.I (X (.inl c)))) := by
  set f := T.frame_equiv φ
  have B := fun o => (T.exists_cone_coordinates_2 (M := M) hN hN2 o).choose
  have hW := fun o => frame_index_mem_range T hN hc o
  let d : Der_100 g M → Derivation ℤ (period_scalar_algebra g) (period_scalar_algebra g) :=
    fun c => (T.c : ℤ) • (frame_derivation f i c).restrictScalars ℤ
  have hd : ∀ c z, d c z = (T.c : period_scalar_algebra g) * frame_derivation f i c z := by
    intro c z
    show (T.c : ℤ) • frame_derivation f i c z = _
    rw [zsmul_eq_mul, Int.cast_natCast]
  have wed_100 : ∀ e e' : Der_100 g M, period_generator M e ⬝ᵥ ((T.c : period_scalar_algebra g) • bordered_int_matrix f i) *ᵥ
      period_generator M e' = (T.c : period_scalar_algebra g) * frame_coordinate_1 f i (distinguished_period_scalar g • period_grid_scalar M e e') := by
    intro e e'
    rw [Matrix.smul_mulVec, dotProduct_smul, frame_coordinate_scaled_pair, smul_eq_mul]
  refine ⟨(T.c : period_scalar_algebra g) • bordered_int_matrix f i, d, fun c j => ?_, fun o c a => ?_, fun c z => ?_, fun o e e' => ?_,
    fun a e e' => ?_⟩
  · rw [hd, period_map_variable_theta, Equiv.apply_symm_apply, frame_coordinate_basis_delta, cone_evaluation_eq_scaled_frame_index]
    split_ifs
    · rfl
    · simp
  · rw [hd]
    exact mul_mem (Subalgebra.natCast_mem _ _) (frame_coordinate_mem_range hM h2 (B o) (hW o) f i c a)
  · rw [hd, hd, period_derivation_ratio_identity f i c c₀ z, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  · rw [wed_100]
    obtain ⟨b, hb⟩ := frame_submodule_membership (hW o) f i ((B o).period_scalar_smul_mem hM h2 e e')
    rw [← hb]
    exact mul_mem (Subalgebra.natCast_mem _ _) b.2
  · have key := theta_square_relation_identity hR (T.index_equiv_3 a) e e'
    rw [wed_100]
    simp only [framed_cone_relation_evaluation, hd, period_map_variable_theta, theta_frame_coordinate_identity]
    calc (2 : period_scalar_algebra g) ^ g * period_algebra_map g (theta_constant M (T.index_equiv_3 a)) ^ 2 *
          ((T.c : period_scalar_algebra g) * frame_coordinate_1 f i (distinguished_period_scalar g • period_grid_scalar M e.1 e'.1))
        = (T.c : period_scalar_algebra g) * frame_coordinate_1 f i
            (((2 : period_scalar_algebra g) ^ g * period_algebra_map g (theta_constant M (T.index_equiv_3 a)) ^ 2) •
              (distinguished_period_scalar g • period_grid_scalar M e.1 e'.1)) := by
          simp only [frame_coordinate_smul]
          ring
      _ = ∑ c', aeval (fun o : Option (Der_100 g M) => o.elim (algebraMap ℂ (period_scalar_algebra g) (residue_character_component M))
            fun b => period_algebra_map g (theta_constant M b)) (R (T.index_equiv_3 a) e e' c') *
              ((T.c : period_scalar_algebra g) * frame_coordinate_1 f i (grid_period_scalar M c')) := by
          rw [key, frame_coordinate_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c' _ => ?_
          rw [frame_coordinate_smul]
          ring
      _ = _ := (Equiv.sum_comp T.index_equiv_3 fun c' => aeval (fun o : Option (Der_100 g M) =>
            o.elim (algebraMap ℂ (period_scalar_algebra g) (residue_character_component M)) fun b => period_algebra_map g (theta_constant M b))
              (R (T.index_equiv_3 a) e e' c') * ((T.c : period_scalar_algebra g) * frame_coordinate_1 f i (grid_period_scalar M c'))).symm

end w_arith.AbelianHeights_1.GradedOperatorExpansion.composite_growth_bound
