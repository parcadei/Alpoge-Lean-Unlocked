import P.ExistsIntermediateFieldWithIndepGenera_M74516
import P.ExistsBoundedIntegerKernelGenerators_M06656
import P.SumSqNormInnerMatrixMulVecEq_M67266
import P.ArithmeticValuationConditionHolds_M06449
import P.IntegralFieldRealization_M20682

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.AdjointGeneratingTriple.polynomial_identity_property_1
open finite_scale_index finite_scale_index.IsHypersurfacePresentation Matrix finite_scale_index.L finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.polynomial_differentiation_condition_1.U finite_scale_index.is_adjoint_weight_basis.analytic_line_restriction Submodule
open NormedSpace (exp)
open scoped finite_scale_index.N.monodromy_comparison_condition
variable {H D : IsHypersurfacePresentation} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {z : complex_coordinate_condition D.n ℝ} {q : ℚ}

theorem projection_sum_smul_eq_self (c : ad D.L ℝ z * exists_positive_trace_ratio φ = 0) (x : complex_coordinate_condition H.n ℝ) : exp (ad D.L ℝ (exists_positive_trace_ratio φ *ᵥ x)) *ᵥ z = z := funext fun i => by
  have e : ad D.L ℝ (exists_positive_trace_ratio φ *ᵥ x) *ᵥ z = 0 := by rw [ad_mul_vec_eq_neg_swap, mulVec_mulVec, c, zero_mulVec, neg_zero]
  have : _ * _ = _ * _ := exp_pair_mem (intertwiner_subalgebra (replicateCol (Fin 1) z)) (A := ad D.L ℝ (exists_positive_trace_ratio φ *ᵥ x)) (B := 0)
    (show _ * _ = _ * _ from Matrix.ext fun i j => (congrFun e i).trans (by simp))
  rw [NormedSpace.exp_zero, Matrix.mul_one] at this
  exact congrFun (congrFun this i) 0
theorem eventually_bounded_family_relation_of_mem_adjoin (a : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (c : ad D.L ℝ z * exists_positive_trace_ratio φ = 0) (k : φᵀ * scaled_mul_mem_filtration D.L ℚ * φ = q • scaled_mul_mem_filtration H.L ℚ)
    (y u : complex_coordinate_condition H.n ℝ) : 𝐐[D, exists_positive_trace_ratio φ *ᵥ y + z] (exists_positive_trace_ratio φ *ᵥ u) (exists_positive_trace_ratio φ *ᵥ u) = q * 𝐐[H, y] u u := by
  have t : affine_map_intertwines D.L (exists_positive_trace_ratio φ *ᵥ y + z) * exists_positive_trace_ratio φ = exists_positive_trace_ratio φ * affine_map_intertwines H.L y :=
    intertwines_add intertwines_one (intertwine_smul _ (intertwine_sq (by rw [ad_add_3, Matrix.add_mul, homogeneous_eval_normalize a, c, add_zero])))
  have k' : (exists_positive_trace_ratio φ)ᵀ * scaled_mul_mem_filtration D.L ℝ * exists_positive_trace_ratio φ = (q : ℝ) • scaled_mul_mem_filtration H.L ℝ := by
    rw [← is_adjoint_weight_basis.LocalMatrixAlgebraData.form_matrix_rat_cast, ← is_adjoint_weight_basis.LocalMatrixAlgebraData.form_matrix_rat_cast, show (exists_positive_trace_ratio φ)ᵀ = exists_positive_trace_ratio φᵀ from rfl, ← matrix_transform_mul_1, ← matrix_transform_mul_1, k, is_adjoint_weight_basis.LocalMatrixAlgebraData.real_matrix_map_smul]
  show -((exists_positive_trace_ratio φ *ᵥ u) ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ affine_map_intertwines D.L _ *ᵥ exists_positive_trace_ratio φ *ᵥ u) = q * -(u ⬝ᵥ scaled_mul_mem_filtration H.L ℝ *ᵥ affine_map_intertwines H.L y *ᵥ u)
  rw [intertwine_mul_vec t, ← vecMul_transpose _ u, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, k', smul_mulVec, dotProduct_smul,
    smul_eq_mul, mul_neg]

theorem uniform_points_of_dehomogenization_2 {F : ℕ → ℕ} (g : GradedFractionGenerators F) (pow_100 : valuation_reduction_principle F) : auxiliary_polynomial_specialization_condition (mem_succ_of_bounded_iteration F) := fun H D φ z M R residue_fiber_transform h_loc_14320 cont_diff_at_smul_fderiv_apply lv sq az hm h_arg_910 m0 => by
  obtain ⟨q, triple_iterate_le_of_ack_bound⟩ := real_ring_condition H D φ cont_diff_at_smul_fderiv_apply hm
  have hq := fun i j => K.ValuedSubfields_1.arithmetic_valuation_condition_holds R _ (K.ValuedSubfields_1.dependent_map (Rat.castHom ℂ) (sq i j))
  choose k hk using fun i j => Nat.dvd_factorial (φ i j).den_pos ((hq i j).2.2.2.2.2.2 (φ i j) rfl).1
  obtain ⟨A, hA, extend_rational_matrix_algebra⟩ : ∃ A : Matrix (Fin D.n) (Fin H.n) ℤ, (∀ i j, (A i j : ℚ) = R.factorial * φ i j) ∧
      ∀ i j, |A i j| ≤ (R.factorial * R : ℕ) := ⟨of fun i j => k i j * (φ i j).num, fun i j => by
    rw [of_apply, hk i j]; push_cast; rw [← Rat.den_mul_eq_num]; ring, fun i j => by
    rw [of_apply, abs_mul, Nat.abs_cast, Nat.cast_mul]
    exact mul_le_mul (Nat.cast_le.2 (Nat.le_of_dvd R.factorial_pos (Dvd.intro_left _ (hk i j).symm)))
      ((hq i j).2.2.2.2.2.2 (φ i j) rfl).2 (abs_nonneg _) (Nat.cast_nonneg _)⟩
  have d0 : (R.factorial : ℚ) ≠ 0 := by positivity
  have divisor_section_space_1 : A.map (Int.castRingHom ℚ) = (R.factorial : ℚ) • φ := Matrix.ext hA
  have galois_equivariant_correspondence_growth : A.map (Int.cast : ℤ → ℝ) = (R.factorial : ℝ) • exists_positive_trace_ratio φ := Matrix.ext fun i j => by
    show ((A i j : ℤ) : ℝ) = R.factorial * (φ i j : ℝ)
    exact_mod_cast hA i j
  obtain ⟨a, bounded_aeval_int, a1, a2⟩ := exists_bounded_integer_kernel_generators (M := R * (R * (R.factorial * R))) (Set.range fun (p : Fin D.n × Fin H.n) i => (D.L.c i * A) p.1 p.2) (by
    rintro _ ⟨p, rfl⟩ i
    show |∑ l, D.L.c i p.1 l * A l p.2| ≤ _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((R : ℤ) * (R.factorial * R : ℕ)) fun l _ =>
      (abs_mul _ _).trans_le (mul_le_mul (h_loc_14320.2.1.2 ..) (extend_rational_matrix_algebra ..) (abs_nonneg _) (Nat.cast_nonneg _))).trans ?_)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact_mod_cast Nat.mul_le_mul_right _ h_loc_14320.2.1.1) h_loc_14320.2.1.1
  have e : ∀ (t : complex_coordinate_condition D.n ℚ) (p : Fin D.n × Fin H.n), ∑ i, ((D.L.c i * A) p.1 p.2 : ℤ) * t i = R.factorial * (ad D.L ℚ t * φ) p.1 p.2 :=
    fun t p => by
      rw [ad, Matrix.sum_mul, Matrix.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, Int.cast_sum, Int.cast_mul, hA, Matrix.map_apply, smul_eq_mul,
        Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by ring
  simp only [Set.forall_mem_range, e, mul_eq_zero_iff_left d0] at a1 a2
  replace a1 : ∀ j, ad D.L ℝ (projective_line_zero_count (a j)) * exists_positive_trace_ratio φ = 0 := fun j => by
    rw [projective_line_zero_count, ad_rat_cast_2, ← matrix_transform_mul_1]
    exact Matrix.ext fun i l => (congrArg Rat.cast (a1 j (i, l))).trans Rat.cast_zero
  replace hq := fun i j => (hq i j).1
  clear hk k e hA sq cont_diff_at_smul_fderiv_apply
  have n1 : R + 1 ≤ F R := (PolynomialMethods.N.le_iterate_bounded_step (F := ack 6) (k := 9) (R := R) _).trans (g.le R)
  have power_growth_estimate_of_le_pow : R.factorial * R ≤ F R := (PolynomialMethods.N.le_iterate_bounded_step (F := ack 6) (k := 9) (R := R) _).trans (g.le R)
  have polynomial_bound_by_sixth_power : (2 * (R * (R * (R * (R.factorial * R)))) + 1) ^ 2 ^ R ≤ F R := (PolynomialMethods.N.le_iterate_bounded_step (F := ack 6) (k := 9) (R := R) _).trans (g.le R)
  have eight_mul_sq_le_add_three_cube : (2 * F R ^ (1 + ((23 + 1) * F R + (23 + 1) + 2) + 1) + 1) ^ ((R + R + R) * R) ≤ mem_succ_of_bounded_iteration F R :=
    have := PolynomialMethods.N.scaled_from_cols_weight_le g; PolynomialMethods.N.le_iterate_bounded_step (F := F) (k := 99) (R := R) _
  have pow_100 := (pow_100 D R h_loc_14320).1
  generalize F R = b at n1 power_growth_estimate_of_le_pow polynomial_bound_by_sixth_power eight_mul_sq_le_add_three_cube pow_100
  have definable_vector_combination : 65536 ≤ R := h_loc_14320.1
  have degree_expression_le_exp := h_loc_14320.2.1.1
  have exponential_growth_index := residue_fiber_transform.2.1.1
  have t : (2 : ℝ) ≤ b := by exact_mod_cast (by omega : 2 ≤ b)
  have r1 : (R : ℝ) + 1 ≤ b ^ 1 := by rw [pow_one]; exact_mod_cast n1
  have al : ∀ {n} {y : complex_coordinate_condition n ℝ}, dependent_automorphy_entries ℝ R y → coordinate_scale_bound b 1 y := fun {n y} h i =>
    ((Complex.norm_real (y i)).ge.trans (K.ValuedSubfields_1.arithmetic_valuation_condition_holds R _ (K.ValuedSubfields_1.dependent_map Complex.ofRealHom (h (i, ())))).1).trans r1
  have analytic_action_of_algebraic_data : ∀ {v : complex_coordinate_condition D.n ℤ} {c : ℕ}, c ≤ b → (∀ i, |v i| ≤ c) → 𝐐[D, exists_positive_trace_ratio φ *ᵥ H.y₀ + z] (projective_line_zero_count v) (projective_line_zero_count v) ≤ b ^ (23 + 1) := fun l h =>
    rational_matrix_bound_of_similitude (by exact_mod_cast (by omega : D.n ≤ b)) t (fun i j k => le_trans (by exact_mod_cast (h_loc_14320.2.1.2 i j k).trans (lt_add_one _).le) r1)
      (fun i => (abs_add_le _ _).trans (zero_free_polydisc_add (i := 3) t (det_eq_vandermonde_sum (i := 1) (j := 1) (by exact_mod_cast (by omega : H.n ≤ b)) (u := exists_positive_trace_ratio φ i)
        (fun j => ((Complex.norm_ratCast (φ i j)).ge.trans (hq i j)).trans r1) (al residue_fiber_transform.2.2)) ((al az i).trans (pow_le_restrict_scalars t (by norm_num)))))
      fun i => by rw [cast_vector_apply, pow_one]; exact_mod_cast (h i).trans (Nat.cast_le.2 l)
  let v : matrix_transformation_group H.n → Fin H.n ⊕ Fin D.n → complex_coordinate_condition D.n ℤ := fun γ => Sum.elim (fun j => A *ᵥ γ.1 *ᵥ Pi.single j 1) a
  have mem_zero_locus_iff : ∀ (γ : matrix_transformation_group H.n) u, projective_line_zero_count (A *ᵥ γ.1 *ᵥ u) = exists_positive_trace_ratio φ *ᵥ exists_congruent_lift_of_small_coordinates ℝ γ *ᵥ ((R.factorial : ℝ) • projective_line_zero_count u) := fun γ u => by
    rw [cast_mul_vec, cast_mul_vec, galois_equivariant_correspondence_growth, smul_mulVec, mulVec_smul, mulVec_smul]
  have key : ∀ γ : H.norm_kronecker_eq_mul 3, ∃ δ ∈ D.norm_kronecker_eq_mul 3, ∀ s, coordinate_scale_bound b (1 + ((23 + 1) * b + (23 + 1) + 2) + 1) (projective_line_zero_count (δ.1 *ᵥ v γ s)) := fun γ => by
    have bounded_relation_complexity_of_section_coordinate := finite_family_of_congruent_lift γ.2
    obtain ⟨w, -, hw, -⟩ := finite_scale_index.polynomial_differentiation_condition_1.A.exists_polynomial_inverse_family analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients (bounded_relation_complexity_of_section_coordinate.2 _ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients)
    have G := exp_ad_preserves_locus D (exists_positive_trace_ratio φ *ᵥ w)
    have x1 : exists_positive_trace_ratio φ *ᵥ exists_congruent_lift_of_small_coordinates ℝ γ.1 *ᵥ H.y₀ + z = exp (ad D.L ℝ (exists_positive_trace_ratio φ *ᵥ w)) *ᵥ (exists_positive_trace_ratio φ *ᵥ H.y₀ + z) := by
      rw [mulVec_add, projection_sum_smul_eq_self h_arg_910, intertwine_mul_vec (show exp (ad D.L ℝ (exists_positive_trace_ratio φ *ᵥ w)) * exists_positive_trace_ratio φ = exists_positive_trace_ratio φ * exp (ad H.L ℝ w) from
        exp_pair_mem (intertwiner_subalgebra (exists_positive_trace_ratio φ)) (homogeneous_eval_normalize hm w)), hw]
    refine exists_bounded_span_witness (x := exists_positive_trace_ratio φ *ᵥ exists_congruent_lift_of_small_coordinates ℝ γ.1 *ᵥ H.y₀ + z) pow_100 (by omega) t _ (x1 ▸ G.2 _ m0) (fun s => ?_) (add_mem ?_ ?_)
    · rcases s with j | j
      · have := analytic_action_of_algebraic_data (v := A *ᵥ (1 : matrix_transformation_group H.n).1 *ᵥ Pi.single j 1) power_growth_estimate_of_le_pow fun i => by
          rw [Units.val_one, one_mulVec, mulVec_single_one]; exact extend_rational_matrix_algebra i j
        rw [mem_zero_locus_iff, matrix_lift_one, one_mulVec, eventually_bounded_family_relation_of_mem_adjoin hm h_arg_910 triple_iterate_le_of_ack_bound, ← quadratic_form_map_mul_vec bounded_relation_complexity_of_section_coordinate.1, ← eventually_bounded_family_relation_of_mem_adjoin hm h_arg_910 triple_iterate_le_of_ack_bound, ← mem_zero_locus_iff] at this
        exact this
      · have := analytic_action_of_algebraic_data polynomial_bound_by_sixth_power (bounded_aeval_int j)
        rw [← quadratic_form_map_mul_vec G.1, ← x1, projection_sum_smul_eq_self (a1 j)] at this
        exact this
    · rw [show H.y₀ = ∑ j, (H.y₀ j / R.factorial) • ((R.factorial : ℝ) • projective_line_zero_count (Pi.single j 1)) from funext fun i => by
        simp [Finset.sum_apply, Pi.single_apply, R.factorial_ne_zero], mulVec_sum, mulVec_sum]
      exact sum_mem fun j _ => by
        rw [mulVec_smul (exists_congruent_lift_of_small_coordinates ℝ γ.1), mulVec_smul (exists_positive_trace_ratio φ), ← mem_zero_locus_iff]; exact smul_mem _ _ (subset_span ⟨.inl j, rfl⟩)
    refine (mul_vec_mem_of_generators (U := finite_scale_index.N.monodromy_comparison_condition.exists_subst_hom_preserving_constant (span ℝ (Set.range fun s => projective_line_zero_count (v γ s))))).2 (fun _ => id) (mem_real_span_of_rational_duals.2 fun f => ?_)
    obtain ⟨c, hc⟩ := a2 (f ∘ z) fun p => by
      have := congrFun (linear_map_ad_mul_vec (L := D.L) f z (φ *ᵥ Pi.single p.2 1)) p.1
      rw [← lifted_matrix_mul_vec, mulVec_mulVec, h_arg_910, zero_mulVec, mulVec_mulVec, mulVec_single_one] at this
      exact this.symm.trans (map_zero f)
    rw [hc]
    exact sum_mem fun j _ => smul_mem _ _ (show projective_line_zero_count (a j) ∈ span ℝ (Set.range fun s => projective_line_zero_count (v γ s)) from subset_span ⟨.inr j, rfl⟩)
  choose δ d1 d2 using key
  let Γ : Subgroup (matrix_transformation_group H.n) :=
    { carrier := {γ ∈ H.norm_kronecker_eq_mul 3 | ∃ γ' ∈ D.norm_kronecker_eq_mul M, inv_height_bound_iff_mul_mem γ' * φ = φ * inv_height_bound_iff_mul_mem γ ∧ ∀ t, ad D.L ℚ t * φ = 0 → inv_height_bound_iff_mul_mem γ' *ᵥ t = t}
      mul_mem' := fun ⟨m, _, a, e, f⟩ ⟨m', _, a', e', f'⟩ => ⟨mul_mem m m', _, mul_mem a a', is_adjoint_weight_basis.LocalMatrixAlgebraData.intertwines_mul e e', fun t c =>
        (congrArg (· *ᵥ t) (lift_mul_eq_lift_add _ _)).trans ((mulVec_mulVec ..).symm.trans ((congrArg _ (f' t c)).trans (f t c)))⟩
      one_mem' := ⟨one_mem _, 1, one_mem _, by simp [inv_height_bound_iff_mul_mem], fun t _ => by simp [inv_height_bound_iff_mul_mem]⟩
      inv_mem' := fun ⟨m, γ', a, e, f⟩ => ⟨inv_mem m, _, inv_mem a, is_adjoint_weight_basis.LocalMatrixAlgebraData.inverse_intertwines e, fun t c => (congrArg _ (f t c).symm).trans
        ((mulVec_mulVec ..).trans ((congrArg (· *ᵥ t) (lift_mul_inv_and_inv_mul γ').2).trans (one_mulVec t)))⟩ }
  obtain ⟨ist_101, ite_101⟩ := finite_scale_index.polynomial_differentiation_condition_1.R.exists_common_coordinate_indexing Γ (H.norm_kronecker_eq_mul 3) (b ^ (1 + ((23 + 1) * b + (23 + 1) + 2) + 1))
    (fun γ (p : ((Fin H.n ⊕ Fin D.n) ⊕ Fin D.n) × Fin D.n) => p.1.elim (fun s => (δ γ).1 *ᵥ v γ s) (fun i j => (δ γ).1 i j % M) p.2) (by
      rintro γ ⟨s | i, j⟩
      · rw [Nat.cast_pow]; exact (congrArg abs (cast_vector_apply _ j)).ge.trans (d2 γ s j)
      have M0 : (0 : ℤ) < M := Nat.cast_pos.2 lv.1
      have := (abs_of_nonneg (Int.emod_nonneg ((δ γ).1 i j) M0.ne')).trans_le ((Int.emod_lt_of_pos _ M0).le.trans
        (Nat.cast_le.2 ((lv.2.2.trans (by omega : R ≤ b)).trans (Nat.le_self_pow (Nat.succ_ne_zero (1 + ((23 + 1) * b + (23 + 1) + 2))) b))))
      exact_mod_cast this) fun γ γ' h => by
      have h1 : ∀ s, ((δ γ)⁻¹ * δ γ').1 *ᵥ v γ' s = v γ s := fun s => by
        rw [Units.val_mul, ← mulVec_mulVec, ← show (δ γ).1 *ᵥ v γ s = (δ γ').1 *ᵥ v γ' s from funext fun j => congrFun h (.inl s, j),
          mulVec_mulVec, (δ γ).inv_mul, one_mulVec]
      refine ⟨mul_mem γ.2 (inv_mem γ'.2), (δ γ)⁻¹ * δ γ', ((canonical_heights D M).1 _).2 ⟨(((canonical_heights D 3).1 _).1
        (mul_mem (inv_mem (d1 γ)) (d1 γ'))).1, fun i j => ?_⟩, ?_, fun t c => ?_⟩
      · rw [Units.val_mul, ← (δ γ).inv_mul, ← mul_sub, Matrix.mul_apply]
        exact Finset.dvd_sum fun l _ => (Int.ModEq.dvd (show (δ γ).1 l j % M = (δ γ').1 l j % M from congrFun h (.inr l, j))).mul_left _
      · generalize (δ γ)⁻¹ * δ γ' = ε at h1
        have h2 : ε.1 * A * γ'.1.1 = A * γ.1.1 := ext_of_mulVec_single fun j => by
          rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]; exact h1 (.inl j)
        have h3 : ε.1 * A = A * (γ.1 * γ'.1⁻¹).1 := by
          rw [Units.val_mul, ← Matrix.mul_assoc, ← h2, Matrix.mul_assoc, γ'.1.mul_inv, Matrix.mul_one]
        have : (ε.1 * A).map (Int.castRingHom ℚ) = (A * (γ.1 * γ'.1⁻¹).1).map (Int.castRingHom ℚ) := by rw [h3]
        rw [Matrix.map_mul, Matrix.map_mul, divisor_section_space_1, Matrix.mul_smul, Matrix.smul_mul] at this
        exact smul_right_injective _ d0 this
      obtain ⟨c, rfl⟩ := a2 t fun p => by rw [c]; rfl
      rw [mulVec_sum]
      refine Finset.sum_congr rfl fun j _ => (mulVec_smul ..).trans (congrArg _ (funext fun i => ?_))
      exact ((Int.castRingHom ℚ).map_mulVec _ (a j) i).symm.trans (congrArg Int.cast (congrFun (h1 (.inr j)) i))
  refine ⟨Γ, ⟨fun _ m => m.1, ist_101, ite_101.trans (le_trans (Nat.pow_le_pow_right (Nat.succ_pos _) ?_) eight_mul_sq_le_add_three_cube)⟩, fun _ m => m.2⟩
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  exact Nat.mul_le_mul (by omega) degree_expression_le_exp

end PolynomialMethods.AdjointGeneratingTriple.polynomial_identity_property_1
