import P.ExistsGeometricBoundOfGenerators_M57893
import P.TrdegOfIndependentCoordinatePolynomial_M99357

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.BoundedIntegralSolution
open Matrix finite_scale_index.L
variable {n : ℕ}

theorem invariant_subspace_isometry {Q : transform_compatible n ℝ} (hQ : Q.PosDef) (A : transform_compatible n ℤ) {β : transform_compatible n ℝ} (e : β = 1 + (3 : ℝ) • A.map (Int.cast : ℤ → ℝ))
    (W : Submodule ℝ (complex_coordinate_condition n ℝ)) (hW : ∀ v ∈ W, β *ᵥ v ∈ W) (iso : ∀ u ∈ W, ∀ v ∈ W, (β *ᵥ u) ⬝ᵥ Q *ᵥ β *ᵥ v = u ⬝ᵥ Q *ᵥ v)
    (z : complex_coordinate_condition n ℤ) (hz : (fun i => (z i : ℝ)) ∈ W) : β *ᵥ (fun i => (z i : ℝ)) = fun i => (z i : ℝ) := by
  obtain ⟨B, hB⟩ : ∃ B, B = A.map (Int.cast : ℤ → ℝ) := ⟨_, rfl⟩
  rw [← hB] at e
  have e1 : ∀ v, β *ᵥ v = v + (3 : ℝ) • B *ᵥ v := fun v => by rw [e, add_mulVec, one_mulVec, smul_mulVec]
  have m1 : ∀ v ∈ W, B *ᵥ v ∈ W := fun v h => (W.smul_mem_iff three_ne_zero).1 ((W.add_mem_iff_right h).1 (e1 v ▸ hW v h))
  have mk : ∀ k, ∀ v ∈ W, B ^ k *ᵥ v ∈ W := fun k v h => by
    induction k with
    | zero => rwa [pow_zero, one_mulVec]
    | succ k ih => rw [pow_succ', ← mulVec_mulVec]; exact m1 _ ih
  have pos : ∀ v, 0 ≤ v ⬝ᵥ Q *ᵥ v := fun v => hQ.posSemidef.dotProduct_mulVec_nonneg v
  have quotient_mem_of_not_exceptional : ∀ v, v ⬝ᵥ Q *ᵥ v = 0 → v = 0 := fun v h => by_contra fun ne => (hQ.dotProduct_mulVec_pos ne).ne' h
  have mat_110 : ∀ v ∈ W, (B *ᵥ v) ⬝ᵥ Q *ᵥ B *ᵥ v ≤ 2⁻¹ * (v ⬝ᵥ Q *ᵥ v) := fun v h => by
    have a := iso v h v h
    have b := pos ((2 : ℝ) • v + (3 : ℝ) • B *ᵥ v)
    have c := pos v
    rw [e1] at a
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul] at a b
    linarith
  have nil : ∀ v ∈ W, B *ᵥ B *ᵥ v = 0 → B *ᵥ v = 0 := fun v h k => quotient_mem_of_not_exceptional _ (by
    have a := iso v h _ (m1 v h)
    rw [e1, e1, k, smul_zero, add_zero, add_dotProduct, smul_dotProduct, smul_eq_mul] at a
    linarith)
  have nil' : ∀ k, ∀ v ∈ W, B ^ k *ᵥ v = 0 → B *ᵥ v = 0 := fun k => by
    induction k with
    | zero => intro v _ h; rw [pow_zero, one_mulVec] at h; rw [h, mulVec_zero]
    | succ k ih => intro v h a; rw [pow_succ, ← mulVec_mulVec] at a; exact nil v h (ih _ (m1 v h) a)
  obtain ⟨c, c0, hc⟩ : ∃ c : ℝ, 0 < c ∧ ∀ v : complex_coordinate_condition n ℝ, 1 ≤ ‖v‖ → c ≤ v ⬝ᵥ Q *ᵥ v := by
    obtain ⟨c, c0, hc⟩ := (isCompact_sphere (0 : complex_coordinate_condition n ℝ) 1).exists_forall_le' (f := fun v => v ⬝ᵥ Q *ᵥ v)
      (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)).continuousOn (a := 0)
      fun v wed_100 => hQ.dotProduct_mulVec_pos (ne_zero_of_mem_sphere one_ne_zero ⟨v, wed_100⟩)
    refine ⟨c, c0, fun v wed_100 => ?_⟩
    have p := one_pos.trans_le wed_100
    have := hc (‖v‖⁻¹ • v) (by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ p.ne'])
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at this
    have ist_101 := inv_le_one_of_one_le₀ wed_100
    have i0 := (inv_pos.2 p).le
    exact this.trans ((mul_le_of_le_one_left (mul_nonneg i0 (pos v)) ist_101).trans (mul_le_of_le_one_left (pos v) ist_101))
  generalize hw : (fun i => (z i : ℝ)) = w at hz
  have exists_iterate_stable_prime_subset : ∀ k, (B ^ k *ᵥ w) ⬝ᵥ Q *ᵥ B ^ k *ᵥ w ≤ 2⁻¹ ^ k * (w ⬝ᵥ Q *ᵥ w + 1) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec, pow_succ', mul_assoc]
      exact (mat_110 _ (mk k w hz)).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  have p1 : 0 < w ⬝ᵥ Q *ᵥ w + 1 := add_pos_of_nonneg_of_pos (pos w) one_pos
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos c0 p1) (show (2⁻¹ : ℝ) < 1 by norm_num)
  have lt := not_le.1 fun h => ((exists_iterate_stable_prime_subset k).trans_lt ((lt_div_iff₀ p1).1 hk)).not_ge (hc _ h)
  have specialize_integer_variables : ∀ i, (B ^ k *ᵥ w) i = ((A ^ k *ᵥ z) i : ℤ) := fun i => by
    rw [hB, ← hw, show A.map (Int.cast : ℤ → ℝ) ^ k = (A ^ k).map (Int.castRingHom ℝ) from
      (map_pow (Int.castRingHom ℝ).mapMatrix A k).symm]
    exact ((Int.castRingHom ℝ).map_mulVec (A ^ k) z i).symm
  rw [e1, nil' k w hz (funext fun i => ?_), smul_zero, add_zero]
  have := (norm_le_pi_norm _ i).trans_lt lt
  rw [specialize_integer_variables, Real.norm_eq_abs, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at this
  rw [specialize_integer_variables, this, Int.cast_zero, Pi.zero_apply]

theorem common_zero_bound_of_arithmetic_action (lv : F.CanonicalHeights_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) : F.card_common_zeros_le_of_not_dvd := by
  intro D U y β hβ t e
  obtain ⟨a, cg⟩ := ((lv D 3).1 β).1 hβ
  obtain ⟨n1, tez_100, -, -, t1⟩ := lie_compatible_arithmetic_action D D _ U y ((lv D 3).2 β a) t.1
  rw [local_approximation_bound.action_matrix_mul_vec, e] at tez_100
  have log_104 : U.map (inv_height_bound_iff_mul_mem β).mulVecLin = U :=
    le_antisymm (((lie_normalizer_reduction_1 D _ _).2 (t1 t)).2.2 U y t.1 tez_100.ge) (((lie_normalizer_reduction_1 D U y).2 t).2.2 _ _ n1 tez_100.le)
  refine ⟨log_104, fun z hz => ?_⟩
  have hm : SurjectiveParabolicLieEndomorphism D.L (exists_congruent_lift_of_small_coordinates ℝ β) := mul_ad_eq_ad_mul a
  have gi := lift_mul_inv_and_inv_mul (R := ℝ) β
  have arithmetic_action_block_formula : ∀ v, arithmeticAction_1 β v = exists_congruent_lift_of_small_coordinates ℝ β *ᵥ v := fun _ => rfl
  have hW : ∀ v ∈ derivation_residue_set (D.exists_common_valuation_denominator U), exists_congruent_lift_of_small_coordinates ℝ β *ᵥ v ∈ derivation_residue_set (D.exists_common_valuation_denominator U) := fun v wed_100 => mem_centralizer_iff_ad_mul_vec_eq_zero.2 fun x hx => by
    rw [← log_104, map_mem_of_generators_mem] at hx
    obtain ⟨x', h', rfl⟩ := hx
    rw [mulVecLin_apply, local_approximation_bound.action_matrix_mul_vec, arithmetic_action_block_formula, ← hm.exists_integral_commutator_expansion, mem_centralizer_iff_ad_mul_vec_eq_zero.1 wed_100 x' h', mulVec_zero]
  have not_countable_image_ball := (count_le_succ_height_mul_pi D U y t.1).2.2.2.1
  have d : exists_congruent_lift_of_small_coordinates ℝ β *ᵥ y - y ∈ derivation_residue_set U := (e.le ⟨y, local_approximation_bound.mem_analytic_sequence_of_transform t.1.1, rfl⟩).2
  have complex_linear_part_basis : ∀ v ∈ derivation_residue_set (D.exists_common_valuation_denominator U), ad D.L ℝ (exists_congruent_lift_of_small_coordinates ℝ β *ᵥ y) *ᵥ v = ad D.L ℝ y *ᵥ v := fun v wed_100 => by
    rw [← sub_eq_zero, ← sub_mulVec, ← ad_sub_1, mem_centralizer_iff_ad_mul_vec_eq_zero.1 wed_100 _ d]
  have exists_unique_adic_variable_lift : ∀ v ∈ derivation_residue_set (D.exists_common_valuation_denominator U), affine_map_intertwines D.L y *ᵥ exists_congruent_lift_of_small_coordinates ℝ β *ᵥ v = exists_congruent_lift_of_small_coordinates ℝ β *ᵥ affine_map_intertwines D.L y *ᵥ v := fun v wed_100 => by
    simp only [affine_map_intertwines, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, mulVec_add, mulVec_smul]
    rw [hm.exists_integral_commutator_expansion, hm.exists_integral_commutator_expansion, complex_linear_part_basis _ (hW v wed_100), complex_linear_part_basis _ (local_approximation_bound.ad_mul_vec_mem_2 not_countable_image_ball (hW v wed_100))]
  choose A hA using cg
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) z
  choose x hx using hb
  have ex : (fun i => (x i : ℝ)) = ((b : ℤ) : ℝ) • cartier_operator_of_perfect_field z := funext fun i => by
    have : ((x i : ℤ) : ℚ) = ((b : ℤ) : ℚ) * z i := (hx i).trans (zsmul_eq_mul _ _)
    show ((x i : ℤ) : ℝ) = ((b : ℤ) : ℝ) * (z i : ℝ)
    exact_mod_cast this
  have k := invariant_subspace_isometry (local_approximation_bound.matrix_pos_def_of_mem t.1.1) (Matrix.of A) (β := exists_congruent_lift_of_small_coordinates ℝ β) (Matrix.ext fun i j => by
      have := congrArg (Int.cast : ℤ → ℝ) (sub_eq_iff_eq_add'.1 (hA i j))
      simpa [Matrix.one_apply, apply_ite (Int.cast : ℤ → ℝ)] using this) _ hW (fun u _ v wed_100 => by
      rw [local_approximation_bound.bilinear_form_eq_trace, local_approximation_bound.bilinear_form_eq_trace, exists_unique_adic_variable_lift v wed_100, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, transpose_mul_form_mul_eq_1 a])
    x (ex ▸ Submodule.smul_mem _ _ (rational_cast_mem_real_span hz))
  rw [ex, mulVec_smul, smul_right_inj (Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero b)), ← arithmetic_action_block_formula, ← local_approximation_bound.action_matrix_mul_vec, lifted_matrix_mul_vec] at k
  exact funext fun i => Rat.cast_injective (α := ℝ) (congrFun k i)

end finite_scale_index.BoundedIntegralSolution
