import P.NormalizedWeightCoordinates_M71329
import P.ExistsKernelVectorOrBoundedMultiplier_M67318
import P.ExistsResidueSpecialization_M45429

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.AdjointGeneratingTriple.polynomial_identity_property_1
open finite_scale_index finite_scale_index.IsHypersurfacePresentation Matrix finite_scale_index.L finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.polynomial_differentiation_condition_1.U Submodule
open finite_scale_index.W (WronskianValuationBounds)
open scoped finite_scale_index.N.monodromy_comparison_condition

def coordinate_scale_bound (b : ℝ) (i : ℕ) {n : ℕ} (v : complex_coordinate_condition n ℝ) : Prop := ∀ k, |v k| ≤ b ^ i
section
variable {n i j : ℕ} {b : ℝ} {D : IsHypersurfacePresentation}
theorem det_eq_vandermonde_sum (l : (n : ℝ) ≤ b) {u v : complex_coordinate_condition n ℝ} (p : coordinate_scale_bound b i u) (q : coordinate_scale_bound b j v) : |u ⬝ᵥ v| ≤ b ^ (i + j + 1) :=
  have exi_122 := n.cast_nonneg.trans l
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (b ^ (i + j)) fun k _ => by
    rw [abs_mul, pow_add]; exact mul_le_mul (p k) (q k) (abs_nonneg _) (pow_nonneg exi_122 _)).trans (by
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ']; exact mul_le_mul_of_nonneg_right l (pow_nonneg exi_122 _)))
theorem rational_matrix_bound_of_similitude (l : (D.n : ℝ) ≤ b) (t : 2 ≤ b) (c : ∀ i j k, |(D.L.c i j k : ℝ)| ≤ b ^ 1) {x v : complex_coordinate_condition D.n ℝ} (p : coordinate_scale_bound b 4 x) (q : coordinate_scale_bound b 1 v) :
    𝐐[D, x] v v ≤ b ^ 24 := by
  have a : ∀ i, coordinate_scale_bound b 6 (ad D.L ℝ x i) := fun i j => by
    have := det_eq_vandermonde_sum l p (v := fun k => (D.L.c k i j : ℝ)) (j := 1) fun k => c k i j
    simpa [ad, Matrix.sum_apply, dotProduct] using this
  have k : ∀ i, coordinate_scale_bound b 4 (scaled_mul_mem_filtration D.L ℝ i) := fun i j => by
    have := det_eq_vandermonde_sum l (u := fun _ => 1) (i := 0) (v := fun k => (fun m => (D.L.c i k m : ℝ)) ⬝ᵥ fun m => (D.L.c j m k : ℝ)) (j := 3)
      (fun _ => by simp) fun k => det_eq_vandermonde_sum (i := 1) (j := 1) l (c i k) fun m => c j m k
    simpa [scaled_mul_mem_filtration, trace, mul_apply, dotProduct] using this
  have h : coordinate_scale_bound b 15 (ad D.L ℝ x *ᵥ ad D.L ℝ x *ᵥ v) := fun i => det_eq_vandermonde_sum (j := 8) l (a i) fun j => det_eq_vandermonde_sum l (a j) q
  have w : coordinate_scale_bound b 17 (affine_map_intertwines D.L x *ᵥ v) := fun i => by
    rw [affine_map_intertwines, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, two_smul]
    exact (abs_add_le _ _).trans (zero_free_polydisc_add (i := 16) t ((q i).trans (pow_le_restrict_scalars t (by norm_num))) ((abs_add_le _ _).trans (zero_free_polydisc_add t (h i) (h i))))
  exact (neg_le_abs (v ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ affine_map_intertwines D.L x *ᵥ v)).trans (det_eq_vandermonde_sum (j := 22) l q fun i => det_eq_vandermonde_sum l (k i) w)
end
variable {D : IsHypersurfacePresentation} {b i j : ℕ} {x : complex_coordinate_condition D.n ℝ}
theorem smooth_transition_chain_rule {P : matrix_transformation_group D.n} (r : D.CompatibleValuationFamily P (1 / b) x) (h : WronskianValuationBounds D (b ^ i) x) (exi_122 : (0 : ℝ) < b) (m : complex_coordinate_condition D.n ℤ)
    (q : 𝐐[D, x] (projective_line_zero_count (P.1 *ᵥ m)) (projective_line_zero_count (P.1 *ᵥ m)) ≤ b ^ j) : coordinate_scale_bound b (i + j + 2) (projective_line_zero_count m) := fun k => by
  obtain ⟨-, χ, -, c0, c1, c2⟩ := r
  have e : ∀ m : complex_coordinate_condition D.n ℤ, projective_line_zero_count m ⬝ᵥ ((exists_congruent_lift_of_small_coordinates ℝ P)ᵀ * D.exists_exponential_summability x * exists_congruent_lift_of_small_coordinates ℝ P) *ᵥ projective_line_zero_count m = projective_line_zero_count (P.1 *ᵥ m) ⬝ᵥ D.exists_exponential_summability x *ᵥ projective_line_zero_count (P.1 *ᵥ m) := fun m => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, cast_mul_vec]
  have h1 := h.2 (P.1 *ᵥ Pi.single k 1) fun z => by
    have := congrArg (P⁻¹.1 *ᵥ ·) z
    simp only [mulVec_mulVec, P.inv_mul, one_mulVec, mulVec_zero] at this
    simpa using congrFun this k
  have h2 := (e (Pi.single k 1)).symm
  rw [show projective_line_zero_count (Pi.single k 1 : complex_coordinate_condition D.n ℤ) = Pi.single k 1 from funext fun l => by simp [Pi.single_apply], mulVec_single_one (_ * _),
    single_dotProduct, one_mul] at h2
  replace h1 : (1 : ℝ) ≤ (b ^ i : ℕ) * _ := h1.trans_eq (congrArg _ h2)
  have h3 := (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun l => χ l * projective_line_zero_count m l ^ 2)
    (fun l _ => mul_nonneg (c0 l).le (sq_nonneg _)) (Finset.mem_univ k)) (one_div_pos.2 exi_122).le).trans
      ((c2 (projective_line_zero_count m)).trans ((e m).trans_le ((finite_scale_index.N.monodromy_comparison_condition.quotient_mk_eq_of_eventually_eq x _ _).ge.trans q)))
  have h4 := (mul_le_mul_of_nonneg_left (le_abs_self _) (one_div_pos.2 exi_122).le).trans (c1 k k)
  rw [one_div, inv_mul_le_iff₀ exi_122] at h3 h4
  have h5 : |projective_line_zero_count m k| ≤ projective_line_zero_count m k ^ 2 := by rw [cast_vector_apply, ← sq_abs]; exact_mod_cast Int.le_self_sq |m k|
  have abv_100 := h1.trans (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _))
  rw [Nat.cast_pow] at abv_100
  calc _ ≤ 1 * projective_line_zero_count m k ^ 2 := h5.trans_eq (one_mul _).symm
    _ ≤ b ^ i * (b * χ k) * projective_line_zero_count m k ^ 2 := mul_le_mul_of_nonneg_right abv_100 (sq_nonneg _)
    _ = b ^ i * b * (χ k * projective_line_zero_count m k ^ 2) := by ring
    _ ≤ b ^ i * b * (b * b ^ j) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring
theorem exists_bounded_span_witness (r : finite_transformation_bound D b) (l : D.n ≤ b) (t : (2 : ℝ) ≤ b) {ι : Type} (v : ι → complex_coordinate_condition D.n ℤ) (m : x ∈ D.X)
    (q : ∀ s, 𝐐[D, x] (projective_line_zero_count (v s)) (projective_line_zero_count (v s)) ≤ b ^ (j + 1)) (sp : x ∈ span ℝ (Set.range fun s => projective_line_zero_count (v s))) :
    ∃ δ ∈ D.norm_kronecker_eq_mul 3, ∀ s, coordinate_scale_bound b (1 + ((j + 1) * b + (j + 1) + 2) + 1) (projective_line_zero_count (δ.1 *ᵥ v s)) := by
  obtain ⟨δ, d, P, p, r⟩ := r x m
  have q' : ∀ s, 𝐐[D, arithmeticAction_1 δ x] (projective_line_zero_count (δ.1 *ᵥ v s)) (projective_line_zero_count (δ.1 *ᵥ v s)) ≤ b ^ (j + 1) := fun s => by
    rw [cast_mul_vec]; exact (quadratic_form_map_mul_vec (finite_family_of_congruent_lift d).1 x _ _).trans_le (q s)
  have h : WronskianValuationBounds D (b ^ ((j + 1) * b)) (arithmeticAction_1 δ x) := is_adjoint_weight_basis.LocalMatrixAlgebraData.wronskian_bounds_of_group_data (T := b ^ (j + 1)) l (t.trans (le_self_pow₀ (by linarith) j.succ_ne_zero)) r.1
    ((span_le (p := comap (exists_congruent_lift_of_small_coordinates ℝ δ).mulVecLin (span ℝ _))).2 (Set.range_subset_iff.2 fun s => subset_span
      (show exists_congruent_lift_of_small_coordinates ℝ δ *ᵥ projective_line_zero_count (v s) ∈ is_adjoint_weight_basis.LocalMatrixAlgebraData.EvenHeightInequalities D _ _ from cast_mul_vec δ.1 (v s) ▸ ⟨integer_point_mem_laurent_series _, q' s⟩)) sp) (by rw [Nat.cast_pow, pow_mul])
  refine ⟨δ, d, fun s k => ?_⟩
  have e : δ.1 *ᵥ v s = P.1 *ᵥ P⁻¹.1 *ᵥ δ.1 *ᵥ v s := by rw [mulVec_mulVec _ P.1, P.mul_inv, one_mulVec]
  rw [e, cast_mul_vec]
  exact det_eq_vandermonde_sum (Nat.cast_le.2 l) (u := exists_congruent_lift_of_small_coordinates ℝ P k) (fun i => show |((P.1 k i : ℤ) : ℝ)| ≤ b ^ 1 by
    rw [pow_one]; exact_mod_cast (p k i).1) (smooth_transition_chain_rule r h (by linarith) _ (e ▸ q' s))
theorem exists_bounded_integer_kernel_generators {n M R : ℕ} (𝓜 : Set (complex_coordinate_condition n ℤ)) (h : ∀ m ∈ 𝓜, ∀ i, |m i| ≤ M) (l : n ≤ R) : ∃ a : Fin n → complex_coordinate_condition n ℤ,
    (∀ j i, |a j i| ≤ ((2 * (R * M) + 1) ^ 2 ^ R : ℕ)) ∧ (∀ j, ∀ m ∈ 𝓜, ∑ i, m i * prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a j) i = 0) ∧
      ∀ x : complex_coordinate_condition n ℚ, (∀ m ∈ 𝓜, ∑ i, m i * x i = 0) → ∃ c : complex_coordinate_condition n ℚ, x = ∑ j, c j • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a j) := by
  obtain ⟨s, a, p, q, r⟩ := K.IntermediateFieldArithmetic_1.local_bound_matrix_image 𝓜 (C := 2 * (R * M) + 1) h (by
    have := Nat.mul_le_mul_right M l; rw [Fintype.card_fin]; omega) (by omega) R Finset.univ
    (fun j i => if j = i then 1 else 0) 1 (by simpa using l) fun j i => by split_ifs <;> simp
  rw [mul_one] at p
  refine ⟨fun j => if j ∈ s then a j else 0, fun j i => ?_, fun j m u => ?_, fun x u => ?_⟩
  · dsimp only
    split_ifs
    exacts [p j i, abs_zero.trans_le (Nat.cast_nonneg _)]
  · dsimp only
    split_ifs with k
    · simp only [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]
      exact_mod_cast q j k m u
    · simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]
  have : K.IntermediateFieldArithmetic_1.valuation_det_le_of_span Finset.univ (fun j i => if j = i then 1 else 0) x = x := funext fun i => by simp [K.IntermediateFieldArithmetic_1.valuation_det_le_of_span]
  obtain ⟨c, e⟩ := r x (by rw [this]; exact u)
  refine ⟨c, (e.trans this).symm.trans (funext fun i => ?_)⟩
  simp [K.IntermediateFieldArithmetic_1.valuation_det_le_of_span, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Finset.sum_apply, ite_apply]

end PolynomialMethods.AdjointGeneratingTriple.polynomial_identity_property_1
