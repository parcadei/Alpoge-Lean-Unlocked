import P.LastCoordinateIdentity_M25068
import P.LiftedFieldBasisOne_M14851

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

namespace residue_matrix_of_last_coordinate_identity
variable {p : ℕ} [Fact p.Prime]

theorem lifted_field_basis_of_witt [NeZero p] (y : witt_vector_ring p) : IntegralDifferentialBasis (residue_basis_matrix y) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h false
  simp [residue_basis_matrix] at this

end residue_matrix_of_last_coordinate_identity

open residue_matrix_of_last_coordinate_identity in
theorem residue_matrix_property_2 : residue_matrix_of_last_coordinate_identity := by
  intro lim exists_complementary_rank_minor levels h_arg_5840 p _ _ W _ D S U lam m hU hI ok o ho ξ coordinate_values ι coordinate_coefficient_family c t hξ h_loc_11991 h_loc_10644 hunif
  by_cases hc : o + 1 ≤ c ∨ t = 0
  · refine exists_complementary_rank_minor p W D S U lam m hU hI ok o ho ξ coordinate_values hξ h_loc_11991 _ _ hunif (lifted_field_basis_of_witt _) fun k => ?_
    cases k
    · exact ⟨1, by simp [residue_basis_matrix]⟩
    · refine ⟨0, ?_⟩
      simp only [residue_basis_matrix, Matrix.of_apply, ite_true, Int.cast_zero, sub_zero]
      rcases hc with hc | hc
      · exact dvd_mul_of_dvd_left (pow_dvd_pow _ hc) _
      · simp [hc]
  push Not at hc
  obtain ⟨hc, ht⟩ := hc
  have co_mul_vec_eq_map_of_real_mul_vec : c ≤ o := Nat.lt_succ_iff.1 hc
  set u : (padic_matrix_set_transform p)ˣ := Units.mk0 t ht
  set X := exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m)
  set V := binary_residue_family coordinate_coefficient_family X 0 with hV
  set V' : Bool → characteristic_locus → ZMod (p ^ (o + 1)) := fun b ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (V b ω) with hV'
  set e : Unit × Fin (m + 1) → ℝ≥0 := Pi.single ((), ⟨o, ho⟩) 1
  set e' : Unit × Fin (o + 1) → ℝ≥0 := Pi.single ((), Fin.last o) 1 with lie_bracket_eq_zero_of_ne
  set wei_121 : Matrix Unit Bool (witt_vector_ring p) := residue_basis_matrix ((p : witt_vector_ring p) ^ c) with hw0
  have h_loc_23543 : siegel_uniformization_1 fun ω b => V' b ω := uniformization_reduce_pow hunif (k := fun _ => o + 1) fun _ => by omega
  obtain ⟨⟨N, hN, h_le_634, h_loc_1758⟩, N', hN', h_le_3876, h_arg_7687⟩ :=
    levels p W D S U lam m hU hI ok o ho ξ coordinate_values ι coordinate_coefficient_family hξ h_loc_11991 h_loc_10644 hunif
  obtain ⟨C, hC⟩ := h_arg_5840 p W D S U lam m hU hI ok o ho ι c u coordinate_coefficient_family N N' co_mul_vec_eq_map_of_real_mul_vec h_loc_10644 hunif h_le_634 h_loc_1758 h_le_3876 h_arg_7687
  have hint : coordinate_values V' wei_121 e' = ξ V wei_121 e :=
    exists_complementary_rank_minor p W D S U lam m hU hI ok o ho ξ coordinate_values hξ h_loc_11991 V wei_121 hunif (lifted_field_basis_of_witt _) fun k => by
      cases k
      · exact ⟨1, by simp [hw0, residue_basis_matrix]⟩
      · exact ⟨(p : ℤ) ^ c, by simp [hw0, residue_basis_matrix]⟩
  have hy : coordinate_values V' wei_121 e' = S.G (recursive_weight_bound U) (o + 1) (o + 1)
      (fun ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (coordinate_coefficient_family ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)) := by
    set L : Bool → ℤ := fun b => if b then (p : ℤ) ^ c else 1 with hL
    have coefficient_norm_4 : L false = 1 := rfl
    have height_bihomogeneous_le : (Matrix.of fun (_ : Unit) β => ((L β : ℤ) : witt_vector_ring p)) = wei_121 := by
      ext _ b
      cases b <;> simp [hL, hw0, residue_basis_matrix]
    have hY := ResidueLinearMap.uniformization_linear_combination h_loc_23543 L coefficient_norm_4
    rw [← height_bihomogeneous_le, ResidueLinearMap.unit_label_weight_identity h_loc_11991.2 h_loc_23543 L coefficient_norm_4, lie_bracket_eq_zero_of_ne, S.eval_single_eq_coordinate ok.pf hY, Fin.val_last]
    congr 1
    funext ω
    have hle : o + 1 ≤ m + 1 := by omega
    simp only [Fintype.sum_bool, hL, hV', hV, binary_residue_family, ite_true, Bool.false_eq_true, ite_false, zero_mul, add_zero,
      Int.cast_one, one_mul, Int.cast_pow, Int.cast_natCast]
    rw [PrimeLocalAnalysis.residue_reduction_add hle, PrimeLocalAnalysis.reduce_prime_pow_mul hle, PrimeLocalAnalysis.prime_power_reduction_eq_cast_hom hle (_ ^ c), map_pow, map_natCast]
    ring
  have htu : ((u : (padic_matrix_set_transform p)ˣ) : padic_matrix_set_transform p) = t := rfl
  have hx : filtration_converges_at_prime p (fun D => unit_action_hom (N.tor p D (transform_padic_unit D u)) • S.G (recursive_weight_bound U) (o + 1) (o + 1)
      (fun ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (coordinate_coefficient_family ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)))
      (ξ V (residue_basis_matrix ((p : witt_vector_ring p) ^ c * WittVector.teichmuller p t)) e) := by
    have h : filtration_converges_at_prime p (fun D => unit_action_hom (N.tor p D (transform_padic_unit D u)) • ξ V wei_121 e) (ξ V (scale_witt_column true u wei_121) e) :=
      hN.2 wei_121 e u (lifted_field_basis_of_witt _)
    have aev_102 : scale_witt_column true u wei_121 = residue_basis_matrix ((p : witt_vector_ring p) ^ c * WittVector.teichmuller p t) := by
      ext _ b
      cases b <;> simp [scale_witt_column, hw0, residue_basis_matrix, htu, mul_comm]
    rw [aev_102, ← hint, hy] at h
    exact h
  have hx' : filtration_converges_at_prime p (fun D => unit_action_hom (N'.tor p D (transform_padic_unit D u⁻¹)) • S.G (recursive_weight_bound U) (o + 1) (o + 1)
      (fun ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (coordinate_coefficient_family ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)))
      (coordinate_values V' (residue_basis_matrix ((p : witt_vector_ring p) ^ c * WittVector.teichmuller p t)) e') := by
    have h : filtration_converges_at_prime p (fun D => unit_action_hom (N'.tor p D (transform_padic_unit D u⁻¹)) • coordinate_values V' wei_121 e')
        (coordinate_values V' (scale_witt_column false u⁻¹ wei_121) e') :=
      hN'.2 wei_121 e' u⁻¹ (lifted_field_basis_of_witt _)
    have hfr : IntegralDifferentialBasis (scale_witt_column false u⁻¹ wei_121) := by
      refine linearIndependent_unique_iff.2 fun h0 => ?_
      have := congrFun h0 false
      simp [scale_witt_column, hw0, residue_basis_matrix, htu, ht] at this
    have hunit : coordinate_values V' (Matrix.of fun α l => WittVector.teichmuller p t * scale_witt_column false u⁻¹ wei_121 α l) e' =
        coordinate_values V' (scale_witt_column false u⁻¹ wei_121) e' := h_loc_11991.2.unit V' (scale_witt_column false u⁻¹ wei_121) e' (fun _ => WittVector.teichmuller p t) h_loc_23543 hfr
      fun _ => (Ne.isUnit ht).map (WittVector.teichmuller p)
    have height_bihomogeneous_le : (Matrix.of fun α l => WittVector.teichmuller p t * scale_witt_column false u⁻¹ wei_121 α l) =
        residue_basis_matrix ((p : witt_vector_ring p) ^ c * WittVector.teichmuller p t) := by
      ext _ b
      cases b
      · simp [scale_witt_column, hw0, residue_basis_matrix, htu, ← map_mul, mul_inv_cancel₀ ht]
      · simp [scale_witt_column, hw0, residue_basis_matrix, mul_comm]
    rw [← hunit, height_bihomogeneous_le, hy] at h
    exact h
  exact ResidueLinearMap.eq_of_square_corner_bounds_1 lim hx' hx ⟨C, hC⟩

end w_arith.AllDegreesForm_1.ExactFibreBounds
