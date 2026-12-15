import P.AdjointOrbitApproximation_M31386
import P.ExistsUniformValuationBoundOfIsAlgebra_M02019
import P.SiegelHeightReduction_M52980

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.FiniteCoordinates
open finite_scale_index NumberFieldPolynomials_5 Matrix
open finite_scale_index.Top (is_admissible_form hypersurface_root_condition)
open SiegelGeometry (power_series_order_ideal)
open scoped IntermediateField
section
variable (S : DerivationEmbeddingInvariance) (D : IsHypersurfacePresentation) (U₀ : RootCorootAxioms D.n) (g : ℕ)
def absolute_value_family (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ) := norm_sq_mul_pow_le_sum_of_squares fun h : SiegelGeometry.obs_100 ∧ 0 < c => finite_scale_index.R.uniform_bound_self_adjoint_integral_matrix h.1 κ h.2
def polynomial_evaluation_hypothesis_2 := norm_sq_mul_pow_le_sum_of_squares fun h : False => ClosedProjectiveEmbedding.count_1 h.elim h.elim h.elim h.elim h.elim h.elim h.elim g
def level_absolute_value (M : ℕ) := norm_sq_mul_pow_le_sum_of_squares fun h : False => ClosedProjectiveEmbedding.finite_dimensional_lift_estimate (g := g) (M := M) (c := 1) (𝒯 := ∅) h.elim h.elim h.elim h.elim h.elim
def absolute_value_field := norm_sq_mul_pow_le_sum_of_squares fun h : False => ClosedProjectiveEmbedding.uniform_witt_coordinate_bound h.elim h.elim h.elim h.elim h.elim h.elim h.elim g
def field_height := norm_sq_mul_pow_le_sum_of_squares fun h : False => ClosedProjectiveEmbedding.den h.elim h.elim h.elim h.elim h.elim h.elim h.elim h.elim g
def embedding_bound_1 := norm_sq_mul_pow_le_sum_of_squares fun h : False => ClosedProjectiveEmbedding.matrix_polynomial_estimate_3 h.elim h.elim h.elim h.elim h.elim h.elim h.elim h.elim h.elim h.elim h.elim h.elim
  h.elim h.elim h.elim g
def restricted_absolute_value := norm_sq_mul_pow_le_sum_of_squares fun h : BinaryPolynomial_1.number_field_valuation_criterion => h g
def comparison_field := norm_sq_mul_pow_le_sum_of_squares fun h => ClosedProjectiveEmbedding.SiegelFieldExtensions.exists_cone_evaluation_witness h g
def intertwiner_condition := norm_sq_mul_pow_le_sum_of_squares fun h : ClosedProjectiveEmbedding.paired_representation_even_theta_condition S => h D g
def prime_matrix_specialization := norm_sq_mul_pow_le_sum_of_squares fun h : ClosedProjectiveEmbedding.paired_representation_preserving_relations => h D g
def absolute_height := norm_sq_mul_pow_le_sum_of_squares fun h => ClosedProjectiveEmbedding.exists_unit_intertwiner h D g
def absolute_value_field_data := norm_sq_mul_pow_le_sum_of_squares fun h : ClosedProjectiveEmbedding.square_corner_polynomial_hypothesis => h D g
def local_field_data := norm_sq_mul_pow_le_sum_of_squares fun h : ClosedProjectiveEmbedding.analytic_derivative_condition_6 => h D g
def finite_index_family_5 := norm_sq_mul_pow_le_sum_of_squares fun h : ClosedProjectiveEmbedding.prime_power_residue_ring => h D g
def subfield_absolute_value := norm_sq_mul_pow_le_sum_of_squares fun h : BinaryPolynomial_1.galois_compatible_lift_condition S => h D g
def height_constant_1 := norm_sq_mul_pow_le_sum_of_squares fun h => BinaryPolynomial_1.OrthogonalIdempotentDecomposition.conjugate_matrix_action_bound h D
def analytic_matrix_condition_at := norm_sq_mul_pow_le_sum_of_squares fun h : BinaryPolynomial_1.analytic_matrix_condition_2 => h D
def absolute_value_extension_8 := norm_sq_mul_pow_le_sum_of_squares fun h : BinaryPolynomial_1.prime_valuation_condition_2 => h D
def prime_absolute_value (l : ℕ) [Fact l.Prime] := norm_sq_mul_pow_le_sum_of_squares fun h : False => BinaryPolynomial_1.PeriodUniformization.rational_function_derivation_identity h.elim h.elim h.elim D l
def field_comparison := norm_sq_mul_pow_le_sum_of_squares fun h : False => BinaryPolynomial_1.PeriodUniformization.valuation_parameter_of_differential_span h.elim h.elim
def absolute_value_restriction := norm_sq_mul_pow_le_sum_of_squares fun h : indexed_polynomial_row.number_field_valuation_property S ∧ is_admissible_form D => integral_polynomial_hypothesis.B.exists_integral_tuple_nonvanishing h.1 h.2
def valued_field_embedding_2 := norm_sq_mul_pow_le_sum_of_squares fun h : BinaryPolynomial_1.rational_box_arithmetic_condition S ∧ hypersurface_root_condition D U₀ => h.1 D U₀ h.2
def intermediate_field_norm := norm_sq_mul_pow_le_sum_of_squares fun h : BinaryPolynomial_1.power_series_valuation_hypothesis S ∧ hypersurface_root_condition D U₀ => h.1 D U₀ h.2
def intertwiner_space := norm_sq_mul_pow_le_sum_of_squares fun h : BinaryPolynomial_1.valuation_subring_encard_bound S ∧ hypersurface_root_condition D U₀ => h.1 D U₀ h.2
def valued_field_embedding_1 := norm_sq_mul_pow_le_sum_of_squares fun h : BinaryPolynomial_1.differential_integrality_condition_2 S ∧ hypersurface_root_condition D U₀ => h.1 D U₀ h.2
def absolute_value_threshold (c₀ : ℕ) := norm_sq_mul_pow_le_sum_of_squares fun h : BinaryPolynomial_1.tagged_matrix_uniform_bound => h D.n D.L (power_series_order_ideal g) c₀ ⟨_, D.mem⟩
end
abbrev bounded_range_condition (k R : ℕ) (P : ℕ → Prop) : Prop := ∃ c ≤ A k R, P c
abbrev is_compatible_lie_extension (R : ℕ) (P : ℕ → Prop) : Prop := ∃ c ≤ R, P c

variable {x u v a b j R : ℕ}
theorem mul_le_pow_add_of_le_pow_3 (p : u ≤ (x + 2) ^ a) (q : v ≤ (x + 2) ^ b) : u * v ≤ (x + 2) ^ (a + b) := pow_add (x + 2) a b ▸ Nat.mul_le_mul p q
theorem pow_le_pow_mul_of_le_pow (p : u ≤ (x + 2) ^ a) (n : ℕ) : u ^ n ≤ (x + 2) ^ (a * n) := pow_mul (x + 2) a n ▸ Nat.pow_le_pow_left p n
theorem coordinate_field_condition_var : x ≤ (x + 2) ^ 1 := by rw [pow_one]; omega
theorem centralizer_commute_image (a : ℕ) : a ≤ (x + 2) ^ a := (Nat.lt_pow_self (by omega)).le
theorem add_le_pow_add_succ (p : u ≤ (x + 2) ^ a) (q : v ≤ (x + 2) ^ b) : u + v ≤ (x + 2) ^ (a + b + 1) := by
  have := p.trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
  have := q.trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
  rw [pow_succ]; nlinarith
theorem bounded_comparison_of_total_degree (p : a ≤ A j R) : a.primeFactors.card ≤ A j R := ((Finset.card_le_card fun _ h => Finset.mem_Icc.2
  ⟨Nat.pos_of_mem_primeFactors h, Nat.le_of_mem_primeFactors h⟩).trans_eq (by simp)).trans p
theorem exists_fraction_of_adjoin_eq {z : ℂ} {n : ℕ} (h : IsPrimitiveRoot z n) (p : 0 < n) : Module.finrank ℚ ℚ⟮z⟯ ≤ n := by
  rw [IntermediateField.adjoin.finrank (h.isIntegral p).tower_top]
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ z (p := Polynomial.X ^ n - Polynomial.C 1) (by simp [h.pow_eq_one]))
    (Polynomial.X_pow_sub_C_ne_zero p 1)).trans_eq Polynomial.natDegree_X_pow_sub_C
theorem mul_ad_eq_zero_of_weights {D : IsHypersurfacePresentation} (B : ContainsSpecialLinear_1 R) (s : PolynomialExpressionBound D R) : (scaled_mul_mem_filtration D.L ℤ).det.natAbs ≤ A 9 R := by
  have n := s.1
  have e : ∀ i j k, |D.L.c i j k| ≤ R := fun i j k => by rw [Int.abs_eq_natAbs]; exact_mod_cast s.2 i j k
  have := det_le (A := scaled_mul_mem_filtration D.L ℤ) (abv := AbsoluteValue.abs) (x := (D.n * (D.n * (R * R)) : ℕ)) fun i j => by
    show |∑ a, ∑ b, D.L.c i a b * D.L.c j b a| ≤ _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((D.n * (R * R) : ℕ) : ℤ) fun a _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((R * R : ℕ) : ℤ) fun b _ => ?_).trans_eq
        (by simp))).trans_eq (by simp))
    rw [abs_mul, Nat.cast_mul]
    exact mul_le_mul (e _ _ _) (e _ _ _) (abs_nonneg _) (Nat.cast_nonneg _)
  rw [Fintype.card_fin, AbsoluteValue.abs_apply, Int.abs_eq_natAbs, nsmul_eq_mul] at this
  exact (show _ ≤ D.n.factorial * (D.n * (D.n * (R * R))) ^ D.n by exact_mod_cast this).trans
    (exists_bounded_conjugate_cocharacter B (trace_mul_nilpotent_eq_zero B (polynomial_sum_range_bound n)) (exists_uniform_valuation_bound_of_is_algebraic B (exists_bounded_conjugate_cocharacter B (polynomial_sum_range_bound n) (exists_bounded_conjugate_cocharacter B (polynomial_sum_range_bound n) (exists_bounded_conjugate_cocharacter B (polynomial_sum_range_bound le_rfl) (polynomial_sum_range_bound le_rfl)))) (polynomial_sum_range_bound n)))
theorem det_pairing_change_frame {D : IsHypersurfacePresentation} {Γ : Subring ℚ} (h : (((scaled_mul_mem_filtration D.L ℤ).det.natAbs : ℕ) : ℚ)⁻¹ ∈ Γ) : (scaled_mul_mem_filtration D.L ℚ)⁻¹ ∈ Γ.matrix := fun i j => by
  have e : scaled_mul_mem_filtration D.L ℚ = (Int.castRingHom ℚ).mapMatrix (scaled_mul_mem_filtration D.L ℤ) := by ext; simp [scaled_mul_mem_filtration]
  rw [inv_def, Ring.inverse_eq_inv', e, ← RingHom.map_det, ← RingHom.map_adjugate]
  refine Γ.mul_mem ?_ (intCast_mem Γ _)
  rw [Nat.cast_natAbs] at h
  rcases abs_choice (scaled_mul_mem_filtration D.L ℤ).det with o | o <;> rw [o] at h
  · exact h
  · rw [Int.cast_neg, inv_neg] at h; exact neg_mem_iff.1 h
end PolynomialMethods.FiniteCoordinates
