import P.ExistsQuarticDuplicationMatrix_M61164
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.AlgebraicSpectra
open Matrix Finset Polynomial

def Int_100 (f : ℕ → ℕ) : Prop := ∃ c, ∀ Y, 2 ≤ Y → f Y ≤ Y ^ c
theorem Int_100.const (n : ℕ) : Int_100 fun _ => n := ⟨n, fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h n)⟩
theorem Int_100.analytic_at_matrix_of : Int_100 fun Y => Y := ⟨1, fun _ _ => (pow_one _).ge⟩
theorem Int_100.mul {f g : ℕ → ℕ} : Int_100 f → Int_100 g → Int_100 fun Y => f Y * g Y := fun ⟨a, ha⟩ ⟨b, hb⟩ =>
  ⟨a + b, fun Y h => pow_add Y a b ▸ Nat.mul_le_mul (ha Y h) (hb Y h)⟩
theorem Int_100.add {f g : ℕ → ℕ} : Int_100 f → Int_100 g → Int_100 fun Y => f Y + g Y := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b + 1, fun Y h => by
  have := (ha Y h).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
  have := (hb Y h).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
  have := Nat.mul_le_mul_left (Y ^ (a + b)) h
  simp only [pow_succ]
  omega⟩
theorem Int_100.pow {f : ℕ → ℕ} (n : ℕ) : Int_100 f → Int_100 fun Y => f Y ^ n := fun ⟨a, ha⟩ => ⟨a * n, fun Y h => pow_mul Y a n ▸ Nat.pow_le_pow_left (ha Y h) n⟩

theorem weighted_monomial_mem {a b c d e : ℕ} (h : a + b + (c + d) ≤ e) : a ≤ e ∧ b ≤ e ∧ c ≤ e ∧ d ≤ e := by omega
def integral_matrix_candidates {g d : ℕ} (V : ℕ) (C : Matrix (Fin d) (Fin d) ℚ) (σ : Matrix (Fin g ⊕ Fin g) (Fin d) ℚ) (σ' : Matrix (Fin d) (Fin g ⊕ Fin g) ℚ) :
    Set (Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) := {A | ∃ (N : ℕ) (l : Fin d), N ≤ V * V ∧ A.map (algebraMap ℤ ℚ) = (N : ℚ) • (σ * Pol_101 C l * σ')}
theorem matrix_minor_of_permutation_data {g d T V : ℕ} [NeZero d] {C : Matrix (Fin d) (Fin d) ℚ} {G u : Matrix (Fin d) (Fin d) ℝ} {σ : Matrix (Fin g ⊕ Fin g) (Fin d) ℚ}
    {σ' : Matrix (Fin d) (Fin g ⊕ Fin g) ℚ} (bounded_relation_complexity_of_projection : auxiliary_matrix_minor 1 C) (exists_residue_unit_generator : PermutationTripleEncoding (R C)) (hG : BoundedMatrixComparison G) (b : matrix_pair_compatibility_1 G (R C) (-R C)) (t : -(R C * R C).trace ≤ T)
    (T1 : 1 ≤ T) (paired_coordinate_map_2 : 2 ≤ V) (double_variable_polynomial : d ≤ V) (valuation_extension_of_weighted_sequences : T ^ d ≤ V) (hp : Commute u (R C) ∧ u * u = -1) (y : BranchedFiberData V (-J (Fin g) ℚ) 1 σ σ')
    (dot_product_singleton_words : BoundedMatrixComparison (-(J (Fin g) ℝ * (R σ * u * R σ')))) (ad_cube_apply_eq_ad_apply : ∀ k, matrix_pair_compatibility_1 (J (Fin g) ℚ) (σ * Pol_101 C k * σ') (-(σ * Pol_101 C k * σ'))) :
    (R σ * u * R σ' * (R σ * u * R σ') = -1 ∧ BoundedMatrixComparison (-(J (Fin g) ℝ * (R σ * u * R σ')))) ∧
      R σ * u * R σ' ∈ Submodule.span ℝ ((·.map (Int.cast : ℤ → ℝ)) '' integral_matrix_candidates V C σ σ') ∧ ∀ A ∈ integral_matrix_candidates V C σ σ',
        -(J (Fin g) ℤ * Aᵀ * J (Fin g) ℤ * A).trace ≤ V ^ 8 ∧ Aᵀ * J (Fin g) ℤ + J (Fin g) ℤ * A = 0 ∧ ∀ A' ∈ integral_matrix_candidates V C σ σ', A * A' = A' * A := by
  obtain ⟨-, w, hw⟩ := exists_residue_unit_generator.exists_nonzero_unit_weight_parametrization hG b hp.1 hp.2
  have s := hp.2
  have mm : ∀ A B : Matrix (Fin d) (Fin d) ℚ, σ * A * σ' * (σ * B * σ') = σ * (A * B) * σ' := fun A B => by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc σ' σ, y.matrix_exponent_weight, Matrix.one_mul]
  refine ⟨⟨by simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (R σ') (R σ), maximal_valuation_difference y.matrix_exponent_weight, Matrix.one_mul, ← Matrix.mul_assoc u, s]
              simp [maximal_valuation_difference y.eventually_residue_span_bound], dot_product_singleton_words⟩, ?_, ?_⟩
  · rw [hw, Matrix.mul_sum, Matrix.sum_mul]
    refine sum_mem fun l _ => ?_
    obtain ⟨N, n0, n1, power_growth_estimate_of_le_pow⟩ := ((y.scaled_product_le.mul (auxiliary_minor_atlas bounded_relation_complexity_of_projection l)).mul y.exists_gl_of_dyadic_inverse).scalar_of_preserves_annihilator
    obtain ⟨A, hA⟩ := power_growth_estimate_of_le_pow.int
    have : R σ * w l • Pol_101 (R C) l * R σ' = (w l / N) • A.map (Int.cast : ℤ → ℝ) := by
      rw [show A.map (Int.cast : ℤ → ℝ) = R (A.map (algebraMap ℤ ℚ)) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, hA]
      simp [map_polynomial_atlas, smul_smul, n0.ne']
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨A, ⟨N, l, by rwa [mul_one] at n1, hA⟩, rfl⟩)
  rintro A ⟨N, l, n1, hA⟩
  have inj := Matrix.map_injective (m := Fin g ⊕ Fin g) (n := Fin g ⊕ Fin g) (algebraMap ℤ ℚ).injective_int
  have eval_tensor_polynomial : Aᵀ * J (Fin g) ℤ = J (Fin g) ℤ * -A := inj (by
    simpa only [Matrix.map_mul, map_J, transpose_map, Matrix.map_neg _ (map_neg (algebraMap ℤ ℚ)), hA, smul_neg, matrix_pair_compatibility_1] using (ad_cube_apply_eq_ad_apply l).smul (N : ℚ))
  refine ⟨?_, by rw [eval_tensor_polynomial, mul_neg, neg_add_cancel], ?_⟩
  · have z := number_field_generation_atlas hG b (by exact_mod_cast (by omega : 1 ≤ T)) t l
    have z' := (neg_le_abs _).trans (hG.trace_ratio_eq (z.mul z (by positivity)))
    have e : (((A * A).trace : ℤ) : ℚ) = N * N * (Pol_101 C l * Pol_101 C l).trace := by
      rw [show (((A * A).trace : ℤ) : ℚ) = ((A * A).map (algebraMap ℤ ℚ)).trace by simp [trace], Matrix.map_mul, hA, smul_mul_smul_comm, mm,
        trace_smul, trace_mul_cycle, y.matrix_exponent_weight, one_mul]; rfl
    rw [← map_polynomial_atlas, ← relation_mul, trace_transport, Fintype.card_fin] at z'
    rw [mul_assoc _ Aᵀ, eval_tensor_polynomial, ← mul_assoc, J_squared, neg_mul_neg, one_mul]
    have l1 : N * N * (d * (1 + T ^ d * T ^ d)) ≤ V ^ 8 := by
      calc _ ≤ V * V * (V * V) * (V * (V * V + V * V)) := by gcongr <;> first | omega | nlinarith
        _ = 2 * V ^ 7 := by ring
        _ ≤ _ := by rw [pow_succ' V 7]; gcongr
    have exists_square_decomposition_of_quartic : -(Pol_101 C l * Pol_101 C l).trace ≤ (d * (1 + T ^ d * T ^ d) : ℕ) := by exact_mod_cast z'
    have exi_119 : (-((A * A).trace : ℤ) : ℚ) ≤ (V ^ 8 : ℕ) := by
      rw [e, ← mul_neg]; exact (mul_le_mul_of_nonneg_left exists_square_decomposition_of_quartic (by positivity)).trans (by exact_mod_cast l1)
    exact_mod_cast exi_119
  · rintro A' ⟨N', l', -, hA'⟩
    exact inj (by simp only [Matrix.map_mul, hA, hA', smul_mul_smul_comm, mm, mul_comm (N : ℚ), (commute_polynomial_of_commute (commute_polynomial_of_commute (Commute.refl C) l).symm l').eq])

theorem irreducible_minpoly_of_pair_compatibility (auxiliary_polynomial_substitution_1 : ∀ m, ∃ c, approximate_orbit_set m c) (m d : ℕ) : ∃ c₀, ∀ c ≥ c₀, ∀ (ψ a : Matrix (Fin m) (Fin m) ℚ) (X : ℕ) (u : Fin 2 → Matrix (Fin m) (Fin m) ℝ),
    coefficient_bound_of_algebraic_independence a = d → ψᵀ = -ψ → ψ.det ≠ 0 → matrix_pair_compatibility_1 ψ a (-a) → Irreducible (minpoly ℚ a) → auxiliary_matrix_minor X ψ → auxiliary_matrix_minor X ψ⁻¹ → auxiliary_matrix_minor 1 a → -(a * a).trace ≤ X →
    (∀ i, u i ∈ Algebra.adjoin ℝ {R a} ∧ u i ^ 2 = -1) → (∃ Q, BoundedMatrixComparison Q ∧ matrix_pair_compatibility_1 Q (R a) (-R a)) →
    ∃ g ≤ m, ∃ (U : Fin 2 → Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) (Z : Fin 2 → Set (Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)),
      (∀ i, (U i * U i = -1 ∧ BoundedMatrixComparison (-(J (Fin g) ℝ * U i))) ∧ U i ∈ Submodule.span ℝ ((·.map (Int.cast : ℤ → ℝ)) '' Z i) ∧ ∀ A ∈ Z i,
        -(J (Fin g) ℤ * Aᵀ * J (Fin g) ℤ * A).trace ≤ (X + 2) ^ c ∧ Aᵀ * J (Fin g) ℤ + J (Fin g) ℤ * A = 0 ∧ ∀ A' ∈ Z i, A * A' = A' * A) ∧
      ∀ Q j (e : Fin 2 → Matrix (Fin m) (Fin m) ℚ) (B : ℕ), BoundedMatrixComparison Q → j * R a = R a * j → matrix_pair_compatibility_1 (R ψ) j (-j) → (∀ i, OrthogonalIdempotentDecomposition ψ a Q j B (e i)) →
        (e 0).rank = (e 1).rank → (e 0).rank ≤ (e 1 * e 0).rank + coefficient_bound_of_algebraic_independence a →
        ((u 0 = u 1 ∧ ∀ b ∈ Algebra.adjoin ℚ {a}, (R (b * (e 0 - e 1)) * j).trace = 0) ∨ (e 1 * e 0).rank < (e 0).rank ∧
          ∀ i v, R (e i) *ᵥ v = v → R (e (i + 1)) *ᵥ v = 0 → j *ᵥ v = u (i + 1) *ᵥ v) →
        LatticeSpanningWitness ((X + B + 2) ^ c) ψ (e 0) (e 1) (-J (Fin g) ℚ) j (U 0) (U 1) := by
  obtain ⟨c₁, s1⟩ := auxiliary_polynomial_substitution_1 d
  obtain ⟨c₂, s2⟩ := auxiliary_polynomial_substitution_1 m
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℕ, t = fun Y => (m.factorial + 4 * m) * (Y * Y) := ⟨_, rfl⟩
  have pt : Int_100 t := ht ▸ (Int_100.const _).mul (Int_100.analytic_at_matrix_of.mul Int_100.analytic_at_matrix_of)
  obtain ⟨k, hk⟩ := (((((((pt.pow d).pow 7).pow (2 * d + 2)).add (.const 2)).pow (c₁ + 1)).pow (6 * d + 8)).add (pt.pow d)).add
    (((((((pt.pow 2).mul (.const 2)).pow m).add (.const 2)).pow (c₂ + (d + 2))).pow (6 * d + 8)).add pt)
  replace hk := fun Y h => weighted_monomial_mem (hk Y h)
  refine ⟨k * 5 * 4, ?_⟩
  rintro c hc ψ a X u rfl hψ u0 uniform_bound_self_adjoint_integral_matrix ir h_loc_16586 h_arg_856 adjoin_bound_of_polynomial_relation ta hu ⟨Q₀, q0, bracket_quadratic_form_le⟩
  have d0 : 0 < coefficient_bound_of_algebraic_independence a := ir.natDegree_pos
  have : NeZero (coefficient_bound_of_algebraic_independence a) := ⟨d0.ne'⟩
  have mollify_support_and_fderiv : coefficient_bound_of_algebraic_independence a ≤ m := (natDegree_le_of_dvd (minpoly_dvd_charpoly a) a.charpoly_monic.ne_zero).trans_eq (by simp)
  have pair_eq_code_of_equality := m.factorial_pos
  have tb : ∀ Y, X + 2 ≤ Y → m.factorial + 4 * m ≤ t Y ∧ Y * Y ≤ t Y ∧ m * (1 + X * X) ≤ t Y := fun Y h => ht ▸
    ⟨Nat.le_mul_of_pos_right _ (by nlinarith), Nat.le_mul_of_pos_left _ (by omega), Nat.mul_le_mul (by omega) (by nlinarith)⟩
  have transfer_definable_iff_from_distinguished_model := Nat.factorial_le mollify_support_and_fderiv
  obtain ⟨C, bounded_relation_complexity_of_projection, dot_product_ad_eq⟩ := comp ir adjoin_bound_of_polynomial_relation
  obtain ⟨Y₀, frame_residual, -⟩ := monotone_scale_operator_estimate ir (mul_one 1) (Commute.one_right a) (v := 1) (fun z => one_ne_zero (congrFun z ⟨0, by omega⟩)) (one_mulVec _)
  have exists_bounded_integer_kernel_generators : R a * R (vector_column_matrix a 1) = R (vector_column_matrix a 1) * R C := by simpa using congrArg R (dot_product_ad_eq 1)
  have exists_residue_unit_generator : PermutationTripleEncoding (R C) := fun l => by
    have e : ∀ l : Fin (coefficient_bound_of_algebraic_independence a), R (vector_column_matrix a 1) *ᵥ Pi.single l 1 = R a ^ l.1 *ᵥ 1 := fun l => funext fun i => by
      rw [mulVec_single_one, ← valuation_relation_pow_1]; simp [R, vector_column_matrix, mulVec, dotProduct]
    rw [← one_mulVec (Pi.single l 1), ← maximal_valuation_difference frame_residual, ← mulVec_mulVec, e, ← show _ = (1 : Fin m → ℝ) from (e 0).trans (one_mulVec _),
      mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, show R a ^ l.1 * R (vector_column_matrix a 1) = R (vector_column_matrix a 1) * R C ^ l.1 by
        simpa using map_aeval_eq_aeval_map_of_compatible exists_bounded_integer_kernel_generators (Polynomial.X ^ l.1), ← Matrix.mul_assoc,
      maximal_valuation_difference frame_residual, Matrix.one_mul]
  have hG := q0.pull (maximal_valuation_difference frame_residual)
  have b := bracket_quadratic_form_le.exists_simple_lie_algebra_realization exists_bounded_integer_kernel_generators
  have o : NumberFieldGenerationBounds ((R (vector_column_matrix a 1))ᵀ * Q₀ * R (vector_column_matrix a 1)) (R C) X := fun x => by
    rw [q, q, pull, pull, mulVec_mulVec x, ← exists_bounded_integer_kernel_generators, ← mulVec_mulVec]
    exact (q0.power_series_lift_of_generators bracket_quadratic_form_le).2.mono q0 (by rw [neg_mul, trace_neg, ← relation_mul, trace_transport]; exact_mod_cast ta) _
  have scaled_matrix_product_expansion : ∀ T, m * (1 + X * X) ≤ T → -(R C * R C).trace ≤ T := fun T l => (neg_le_abs _).trans ((hG.trace_ratio_eq (o.mul o X.cast_nonneg)).trans (by
    rw [Fintype.card_fin]; exact_mod_cast (Nat.mul_le_mul_right _ mollify_support_and_fderiv).trans l))
  choose P hP using fun i => (Algebra.adjoin_singleton_eq_range_aeval ℝ (R a)).le (hu i).1
  have det_is_unit_1 : ∀ i, u i * R (vector_column_matrix a 1) = R (vector_column_matrix a 1) * aeval (R C) (P i) := fun i => hP i ▸ map_aeval_eq_aeval_map_of_compatible exists_bounded_integer_kernel_generators _
  have hp : ∀ i, Commute (aeval (R C) (P i)) (R C) ∧ aeval (R C) (P i) * aeval (R C) (P i) = -1 := fun i => ⟨map_aeval_eq_aeval_map_of_compatible rfl _, analytic_growth_of_local_bounds (maximal_valuation_difference frame_residual) (by
    rw [← Matrix.mul_assoc, ← det_is_unit_1, Matrix.mul_assoc, ← det_is_unit_1, ← Matrix.mul_assoc, ← sq, (hu i).2]; simp)⟩
  obtain ⟨g, g2⟩ : Even (coefficient_bound_of_algebraic_independence a) := Nat.not_odd_iff_even.1 fun z => by
    have := congrArg det (hp 0).2
    rw [det_mul, det_neg, Fintype.card_fin, z.neg_one_pow, det_one] at this
    nlinarith [mul_self_nonneg (aeval (R C) (P 0)).det]
  obtain ⟨t1, t2, matrix_submodule_bound_combined⟩ := tb _ le_rfl
  have com_109 := (hk (X + 2) (by omega)).2.2.2
  choose! σ σ' m1 dot_product_singleton_words ad_cube_apply_eq_ad_apply using lifted_constraint_subspace s1 (g2.trans (two_mul g).symm) bounded_relation_complexity_of_projection exists_residue_unit_generator hG b (scaled_matrix_product_expansion _ matrix_submodule_bound_combined) (by omega) (by omega)
  refine ⟨g, by omega, fun i => R (σ (aeval (R C) (P i))) * aeval (R C) (P i) * R (σ' (aeval (R C) (P i))), 
    fun i => integral_matrix_candidates ((X + 2) ^ k) C (σ (aeval (R C) (P i))) (σ' (aeval (R C) (P i))), fun i => ?_,
    fun Q j e B h ja sj x r r' ty => ?_⟩
  · exact (matrix_minor_of_permutation_data bounded_relation_complexity_of_projection exists_residue_unit_generator hG b (scaled_matrix_product_expansion _ matrix_submodule_bound_combined) (by omega) (by omega) (by omega) (hk _ (by omega)).2.1 (hp i) ((m1 _ (hp i)).mono (hk _ (by omega)).1) (dot_product_singleton_words _ (hp i))
      (ad_cube_apply_eq_ad_apply _ (hp i))).imp_right (.imp_right fun z A m => (z A m).imp_left (·.trans (by
        exact_mod_cast (pow_mul (X + 2) k 8).ge.trans (Nat.pow_le_pow_right (by omega) (by omega)))))
  obtain ⟨integral_base_of_positive_level, valuation_of_lie_reduction_1, polynomial_criterion_of_valuation_reduction⟩ := tb (X + B + 2) (by omega)
  have shifted_commutator_sandwich_eq_zero := (hk (X + B + 2) (by omega)).2.2.2
  have mul_106 := Nat.pow_le_pow_left (by omega : X + 2 ≤ X + B + 2) k
  have prime_condition_of_torsion_uniformization : t (X + B + 2) ≤ (t (X + B + 2) ^ 2 * 2) ^ m := le_trans (by nlinarith) (Nat.le_self_pow (by omega) _)
  have t8 : X ≤ t (X + B + 2) := le_trans (by nlinarith) valuation_of_lie_reduction_1
  obtain ⟨φ, φ', a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := exists_quartic_duplication_matrix (W := (X + B + 2) ^ k) (T := t (X + B + 2)) exists_residue_unit_generator hG b hψ u0.isUnit
    ((isUnit_iff_isUnit_det _).1 ((isUnit_iff_isUnit_det _).2 (isUnit_det_J (Fin g) ℚ)).neg) (by omega) (P 0) (P 1) ((m1 _ (hp 0)).mono ((hk _ (by omega)).1.trans mul_106))
    ((m1 _ (hp 1)).mono ((hk _ (by omega)).1.trans mul_106)) (by simp; omega) (le_trans (by nlinarith) valuation_of_lie_reduction_1) (by omega) (by omega) (by omega) (by simp; omega) h sj (x 0) (x 1)
    (fun π y p0 p1 => by
      rw [Fintype.card_fin] at y
      obtain ⟨K, Y, s, z, z'⟩ := exists_branched_fibers_and_pullback s2 ir adjoin_bound_of_polynomial_relation hψ u0 uniform_bound_self_adjoint_integral_matrix (g2.trans (two_mul g).symm) dot_product_ad_eq exists_residue_unit_generator (scaled_matrix_product_expansion _ (polynomial_criterion_of_valuation_reduction.trans prime_condition_of_torsion_uniformization)) (h_loc_16586.mono (t8.trans prime_condition_of_torsion_uniformization))
        (h_arg_856.mono (t8.trans prime_condition_of_torsion_uniformization)) (by omega) (by omega) ja h y p0 p1
      exact ⟨K, Y, s, z.mono (hk _ (by omega)).2.2.1, z'⟩) r r' (ty.imp (fun z => ⟨by rw [analytic_growth_of_local_bounds (maximal_valuation_difference frame_residual) ((det_is_unit_1 0).symm.trans (z.1 ▸ det_is_unit_1 1))],
        fun l => z.2 _ (pow_mem (Algebra.self_mem_adjoin_singleton ℚ a) l)⟩) fun z => ⟨z.1, fun v a b => (z.2 0 v a b).trans (congrArg (· *ᵥ v) (hP 1).symm),
          fun v a b => (z.2 1 v a b).trans (congrArg (· *ᵥ v) (hP 0).symm)⟩) rfl rfl
  have l : (((X + B + 2) ^ k) ^ 5) ^ 4 ≤ (X + B + 2) ^ c := by rw [← pow_mul, ← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
  exact ⟨φ, φ', a1.mono l, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack.trans (Nat.cast_le.2 l)⟩
end finite_scale_index.is_adjoint_weight_basis.AlgebraicSpectra
