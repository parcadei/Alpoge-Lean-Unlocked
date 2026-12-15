import P.FieldRangeLeOfRatiosGenerate_M20066
import P.ArithmeticValuationConditionHolds_M06449

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.adjoint_mem_and_neg_eigenvalue.MatrixEntryBound
open finite_scale_index finite_scale_index.IsHypersurfacePresentation finite_scale_index.L Matrix Finset
open Complex (I ofReal)
variable {n a X k k' : ℕ}
variable {D : IsHypersurfacePresentation} {x : complex_coordinate_condition D.n ℝ} {N : Fin a → complex_coordinate_condition D.n ℝ} {p : transform_compatible D.n ℝ}

theorem map_partial_sum (N : Fin a → complex_coordinate_condition D.n ℚ) (k) : cartier_operator_of_perfect_field (∑ j ∈ Iic k, N j) = U (cartier_operator_of_perfect_field ∘ N) (exi_103 k) := funext fun i => by
  rw [← filter_ge_eq_Iic, sum_filter]
  simp [cartier_operator_of_perfect_field, U, exi_103, apply_ite, ite_apply]
theorem exists_fixed_tripotent_of_idempotent (l : a ≤ X) (v : ∀ j, ‖N j‖ ≤ X) (k) : ‖U N (exi_103 k)‖ ≤ (X : ℝ) ^ 2 :=
  (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (X : ℝ) fun j _ => by rw [exi_103]; split_ifs <;> simp [v j]).trans
    (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul, sq]; gcongr))
theorem normalized_inverse_data_of_eval (b : ContainsSpecialLinear_1 X) (s : projective_point_field_condition D.L X) (v : has_normalized_inverse_data X 1 p) (u : ‖x‖ ≤ X) : has_normalized_inverse_data X 18 (q p x) :=
  have n := s.1
  have c := (reduction_of_canonical_height_hypotheses s (bilinear_map_mem_of_compatible u)).mul n (reduction_of_canonical_height_hypotheses s (bilinear_map_mem_of_compatible u))
  (v.trdeg_of_independent_coordinate_polynomials.mul n (k' := 14) (M' := D.exists_exponential_summability x) fun i j => (abs_neg _).trans_le ((normalized_inverse_of_filtration s).mul n (has_normalized_inverse_data.add (k := 8) b (fun i j => by
    have := thi_100 b (Nat.zero_le 8)
    rw [one_apply]; split_ifs
    exacts [by simpa using this, by simp]) (by rw [two_smul, sq]; exact c.add b c)) i j)).mul n v
theorem det_eq_vandermonde_sum (Q : transform_compatible n ℤ) : (SiegelGeometry.real_matrix_of_int Q).det = Q.det := ((Int.castRingHom ℝ).map_det Q).symm
theorem normalized_inverse_lie_matrix (b : ContainsSpecialLinear_1 X) (s : projective_point_field_condition D.L X) : has_normalized_inverse_data X (D.n + 4 * D.n) (scaled_mul_mem_filtration D.L ℝ)⁻¹ :=
  has_normalized_inverse_data.exi_104 (P := scaled_mul_mem_filtration D.L ℤ) b s.1 (fun e => killing_det_ne_zero (R := ℝ) D.mem ((det_eq_vandermonde_sum (scaled_mul_mem_filtration D.L ℤ)).trans (by rw [e, Int.cast_zero]))) (normalized_inverse_of_filtration s)
theorem quadratic_forms_eq_sum_embeddings {v : complex_coordinate_condition n ℚ} (s : ∀ i, is_dependent_over_set X (v i)) : ‖cartier_operator_of_perfect_field v‖ ≤ X + 1 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
  show |(v i : ℝ)| ≤ _
  simpa using (K.ValuedSubfields_1.arithmetic_valuation_condition_holds X _ (K.ValuedSubfields_1.dependent_map (Rat.castHom ℂ) (s i))).1
theorem eventually_cubic_difference_relation {e : complex_coordinate_condition D.n ℚ} (t : ad D.L ℚ e ^ 3 = 0) : ad D.L ℝ (cartier_operator_of_perfect_field e) ^ 3 = 0 := by
  rw [ad_rat_cast_2]
  exact (map_pow (Rat.castHom ℝ).mapMatrix _ 3).symm.trans (by rw [t, map_zero])
theorem dist_le_of_approximates_linear {t : Fin a → ℝ} (ana_103 : Antitone t) (t0 : ∀ j, 0 ≤ t j) : Antitone fun k => if c : k < a then t ⟨k, c⟩ else 0 := fun i j e => by
  dsimp only; split_ifs
  exacts [ana_103 e, by omega, t0 _, le_rfl]

end PolynomialMethods.adjoint_mem_and_neg_eigenvalue.MatrixEntryBound
