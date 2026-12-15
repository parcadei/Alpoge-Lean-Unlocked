import P.IntermediateFieldOfPolynomialHypothese_M66530
import P.ProjectionEqOfBracketEqZero_M34072
import P.MatrixFieldConditionHolds_M57956
import P.ExistsMatrixEntryBoundOfTraceLe_M22545
import P.DifferentialHeightDataMono_M70020

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.fib_100.bounded_integral_flat_relation
open Matrix finite_scale_index.L finite_scale_index.IsHypersurfacePresentation
open finite_scale_index.local_approximation_bound (int_mul_vec_cast_rat)
open MatrixSubmoduleGeometry (pairing_condition_of_abs_det_le)
attribute [local irreducible] PolynomialMethods.A PolynomialMatrix_4.E
variable {n : ℕ} {U V W : RootCorootAxioms n} {X Y : ℕ}
theorem centralizer_mem_span {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (l : n ≤ valuation_filtration_piece) : ∃ c ≤ PolynomialMethods.A 3 valuation_filtration_piece, ∀ (W : RootCorootAxioms n) X, CutOutInWeight_1 W X → finite_index_span_condition W ((X + 2) ^ c) := by
  obtain ⟨c, c1, H⟩ := MatrixSubmoduleGeometry.Z.matrix_field_condition_holds_1 (Fin n) valuation_filtration_piece definable_vector_combination (by simpa)
  refine ⟨c, PolynomialMethods.PolynomialGrowth.lie_preservation_equations definable_vector_combination c1, fun W X ⟨S, b, e⟩ x hx => ?_⟩
  have t : ∀ (A : transform_compatible n ℚ) s, (A * diagonal s).trace = A.diag ⬝ᵥ s := fun A s => by simp [trace, dotProduct]
  have := (H (Submodule.span ℚ ((fun s => diagonal (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero s)) '' S)) X X.cast_nonneg (Submodule.span_mono (by
    rintro _ ⟨s, m, rfl⟩
    refine ⟨Submodule.subset_span ⟨s, m, rfl⟩, diagonal s, (diagonal_map Int.cast_zero).symm, fun i j => ?_⟩
    rw [diagonal_apply]
    split_ifs
    · exact_mod_cast b s m i
    · simp))).1 (show diagonal x ∈ MatrixSubmoduleGeometry.coordinate_eq_zero_of_single_mem_span _ from fun _ => MatrixSubmoduleGeometry.Z.trace_mul_eq_zero_of_mem_span (by
      rintro _ ⟨s, m, rfl⟩
      rw [t, diag_diagonal]
      exact (e x).1 hx s m))
  rw [← diag_diagonal x]
  refine Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap (diagLinearMap _ ℚ ℚ) _)).2 ?_ this)
  rintro _ ⟨m, z, rfl, b'⟩
  exact Submodule.subset_span ⟨(e _).2 fun s k => (t (pairing_condition_of_abs_det_le z) (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero s)).symm.trans (m _ (Submodule.subset_span ⟨s, k, rfl⟩)), z.diag, rfl,
    fun i => by exact_mod_cast b' i i⟩
theorem exists_polynomial_cutout_weight {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (l : n ≤ valuation_filtration_piece) : ∃ c ≤ PolynomialMethods.A 3 valuation_filtration_piece, ∀ (V : RootCorootAxioms n) X, finite_index_span_condition V X → CutOutInWeight_1 V ((X + 2) ^ c) := by
  obtain ⟨c, c1, H⟩ := centralizer_mem_span definable_vector_combination l
  refine ⟨c, c1, fun V X h => ?_⟩
  have m : ∀ w, w ∈ ⨅ x ∈ V, dot_singleton_coordinate x ↔ ∀ x ∈ V, x ⬝ᵥ w = 0 := fun w => by simp only [Submodule.mem_iInf]; rfl
  have := H _ X ⟨{a | prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ V ∧ ∀ i, |a i| ≤ X}, fun _ => And.right, fun w => (m w).trans
    ⟨fun k s q => (dotProduct_comm _ _).trans (k _ q.1), fun k x q => (dotProduct_comm _ _).trans
      (algebraic_independent_of_adjoin_eq_top (W := dot_singleton_coordinate w) h (fun a p b => k a ⟨p, b⟩) q)⟩⟩
  refine ⟨{a | (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ ⨅ x ∈ V, dot_singleton_coordinate x) ∧ ∀ i, |a i| ≤ ((X + 2) ^ c : ℕ)}, fun _ => And.right,
    fun x => ⟨fun q s k => (m _).1 k.1 x q, fun k => by_contra fun q => ?_⟩⟩
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem q inferInstance
  have e : ∀ y, y ⬝ᵥ (fun i => f fun j => if i = j then 1 else 0) = f y := fun y => (f.pi_apply_eq_sum_univ y).symm
  exact f1 ((e x).symm.trans (algebraic_independent_of_adjoin_eq_top (W := dot_singleton_coordinate x) this (fun a p b => k a ⟨p, b⟩)
    ((m _).2 fun y q => (e y).trans (f2.le (Submodule.mem_map_of_mem q)))))
theorem abs_ad_entry_le {D : IsHypersurfacePresentation} {C : ℕ} (h : PolynomialMethods.NumberFieldPolynomials_5.PolynomialExpressionBound D C) (a : complex_coordinate_condition D.n ℤ) (X : ℕ) (b : ∀ i, |a i| ≤ X) (i j) : |ad D.L ℤ a i j| ≤ (D.n * (X * C) : ℕ) := by
  rw [ad, Matrix.sum_apply]
  exact norm_sq_mul_pow_le_sum_of_squares b fun l => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (h.2 l i j))
theorem polynomial_matrix_expression_bound {C : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 C) {D : IsHypersurfacePresentation} (s : PolynomialMethods.NumberFieldPolynomials_5.PolynomialExpressionBound D C) : ∃ c ≤ PolynomialMethods.A 3 C, ∀ U X y, finite_index_span_condition U X → D.lie_subspace_compatible U y →
    ∃ N ≤ (D.n * (X * C) + 2) ^ c * (scaled_mul_mem_filtration D.L ℤ).det.natAbs ^ 2, D.subalgebra_compatibility U N := by
  have hC := abs_ad_entry_le s
  obtain ⟨c, c1, H⟩ := MatrixSubmoduleGeometry.Z.matrix_field_condition_holds_1 (Fin D.n) C definable_vector_combination (by simpa using s.1)
  refine ⟨c, PolynomialMethods.PolynomialGrowth.lie_preservation_equations definable_vector_combination c1, fun U X y h o => ?_⟩
  obtain ⟨N, ⟨is_compatible_lie_extension, d⟩, b⟩ := (H (U.map (matrix_to_derivation_polynomial D.L ℚ)) (D.n * (X * C) : ℕ) (Nat.cast_nonneg _) (Submodule.map_le_iff_le_comap.2
    (algebraic_independent_of_adjoin_eq_top h fun a m b => Submodule.subset_span ⟨⟨_, m, rfl⟩, _, adjoint_int_cast a, fun i j => by exact_mod_cast hC a X b i j⟩))).2 (by
      rintro _ ⟨w, m, rfl⟩ k
      rw [local_approximation_bound.eq_zero_of_residue_pairings o m fun a q => (dot_killing_mul_vec_eq_trace_2 _ _).trans (k _ ⟨a, q, rfl⟩), map_zero])
  have com_109 : ((scaled_mul_mem_filtration D.L ℤ).det : ℚ) ≠ 0 := (Int.cast_det _).trans_ne (killing_det_ne_zero (R := ℚ) D.mem)
  refine ⟨N * _, Nat.mul_le_mul_right _ (by exact_mod_cast b),
    mul_pos is_compatible_lie_extension (pow_pos (Int.natAbs_pos.2 (Int.cast_ne_zero.1 com_109)) 2), fun a => ?_⟩
  obtain ⟨B, ⟨w, m, e⟩, k⟩ := d (ad D.L ℤ a)
  have e1 : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (fun i => (ad D.L ℤ (Pi.single i 1) * B).trace) = pairing_condition_of_abs_det_le (scaled_mul_mem_filtration D.L ℤ) *ᵥ w := funext fun i => by
    have := dot_killing_mul_vec_eq_trace_2 (L := D.L) (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Pi.single i 1)) w
    rw [adjoint_int_cast, ad_eq_structure_matrix w, e, MatrixSubmoduleGeometry.Z.trace_mul_cast, show prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Pi.single i 1) = Pi.single i 1 from funext fun j => by
      simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Pi.single_apply], single_one_dotProduct] at this
    exact this.symm
  have e2 : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (((scaled_mul_mem_filtration D.L ℤ).det • (scaled_mul_mem_filtration D.L ℤ).adjugate) *ᵥ fun i => (ad D.L ℤ (Pi.single i 1) * B).trace) =
      ((scaled_mul_mem_filtration D.L ℤ).det : ℚ) ^ 2 • w := by
    have := congrArg (Int.castRingHom ℚ).mapMatrix (smul_mul_assoc (scaled_mul_mem_filtration D.L ℤ).det (scaled_mul_mem_filtration D.L ℤ).adjugate (scaled_mul_mem_filtration D.L ℤ))
    rw [adjugate_mul, map_mul, map_zsmul _ _ (_ • 1), map_zsmul _ _ 1, map_one] at this
    rw [int_mul_vec_cast_rat, e1, mulVec_mulVec]
    refine (congrArg (· *ᵥ w) this).trans ?_
    simp only [smul_mulVec, one_mulVec, pow_two, mul_smul, Int.cast_smul_eq_zsmul]
  refine ⟨_, e2 ▸ U.smul_mem _ m, fun x q => ?_⟩
  have := k _ ⟨x, q, rfl⟩
  rw [← adjoint_int_cast, ← e, ad_eq_structure_matrix, ← map_smul, ← map_sub, ← ad_eq_structure_matrix, ← ad_eq_structure_matrix, ← dot_killing_mul_vec_eq_trace_2] at this
  rw [e2, Nat.cast_mul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, mul_comm, mul_smul, ← smul_sub, smul_dotProduct,
    this, smul_zero]
theorem finite_matrix_growth_bound : PolynomialMethods.PolynomialGrowth.finite_matrix_condition_2 := fun D e definable_vector_combination s => by
  obtain ⟨a, _, ha⟩ := centralizer_mem_span definable_vector_combination s.1
  obtain ⟨b, _, hb⟩ := exists_polynomial_cutout_weight definable_vector_combination s.1
  have he := abs_ad_entry_le s
  obtain ⟨g, _, hd⟩ := polynomial_matrix_expression_bound definable_vector_combination s
  have := s.1
  have := PolynomialMethods.NumberFieldPolynomials_5.abs_det_le_of_expression_bound definable_vector_combination s
  have : e ≤ e := le_rfl
  have H : ∀ X, (D.n * (X * e) + 2) ^ g * (scaled_mul_mem_filtration D.L ℤ).det.natAbs ^ 2 + ((X + 2) ^ b + 2) ^ a +
    (D.n * ((X + 2) ^ b * (D.n * (X * e))) + 2) ^ a ≤ (X + 2) ^ PolynomialMethods.A 30 e := fun X => by repeat' first | exact PolynomialMethods.PolynomialGrowth.le_add_two_pow definable_vector_combination | exact PolynomialMethods.PolynomialGrowth.intermediate_field_of_polynomial_hypotheses (PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_›) | exact PolynomialMethods.PolynomialGrowth.intermediate_field_of_polynomial_hypotheses (PolynomialMethods.NumberFieldPolynomials_5.up ‹_›) | exact PolynomialMethods.PolynomialGrowth.intermediate_field_of_polynomial_hypotheses (PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide)) | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.PolynomialGrowth.skew_adjoint_of_hermitian_contraction definable_vector_combination | apply PolynomialMethods.PolynomialGrowth.map_mod_principal definable_vector_combination | apply PolynomialMethods.PolynomialGrowth.matrix_condition_quadratic_update definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination
  refine ⟨_, le_rfl, fun U X h => ⟨fun y o => (hd U X y h o).imp fun N k => ⟨by have := H X; omega, k.2⟩, fun V h' => ?_⟩⟩
  obtain ⟨S, s1, s2⟩ := hb U X h
  obtain ⟨T, t1, t2⟩ := hb V X h'
  refine ⟨mono (ha _ ((X + 2) ^ b) ⟨S ∪ T, fun s m => m.elim (s1 s) (t1 s), fun x => ?_⟩) (by have := H X; omega),
    mono (ha _ (D.n * ((X + 2) ^ b * (D.n * (X * e)))) ⟨Set.image2 (fun s a => s ᵥ* ad D.L ℤ a) T
      {a | prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ U ∧ ∀ i, |a i| ≤ X}, ?_, fun z => ?_⟩) (by have := H X; omega)⟩
  · rw [Submodule.mem_inf, s2, t2, Set.forall_mem_union]
  · rintro _ ⟨s, m, a, q, rfl⟩ i
    exact norm_sq_mul_pow_le_sum_of_squares (t1 s m) fun l => he a X q.2 l i
  · have : ∀ s a, z ⬝ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (s ᵥ* ad D.L ℤ a) = (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) *ᵥ z) ⬝ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero s := fun s a => by
      rw [← mulVec_transpose, int_mul_vec_cast_rat, dotProduct_mulVec, ← mulVec_transpose, adjoint_int_cast]
      rfl
    simp only [mem_centralizer_bot_iff, Set.forall_mem_image2, this]
    refine ⟨fun k s m a q => (t2 _).1 (k _ q.1) s m, fun k x q => ?_⟩
    rw [ad_mul_vec_eq_neg_swap]
    exact neg_mem (algebraic_independent_of_adjoin_eq_top (W := V.comap (ad D.L ℚ z).mulVecLin) h (fun a p r => by
      rw [Submodule.mem_comap, mulVecLin_apply, ad_mul_vec_eq_neg_swap]; exact neg_mem ((t2 _).2 fun s m => k s m a ⟨p, r⟩)) q)
end finite_scale_index.fib_100.bounded_integral_flat_relation
namespace finite_scale_index.fib_100.InvariantSubmodule
open Matrix finite_scale_index.L finite_scale_index.IsHypersurfacePresentation finite_scale_index.fib_100.bounded_integral_flat_relation
open finite_scale_index.local_approximation_bound (int_mul_vec_cast_rat bilinear_form_eq_trace)
open SiegelGeometry (real_matrix_of_int)
open SiegelGeometry.finite_place_chordal_distance_properties.T (real_matrix_of_int_mul_3 exi_114 exists_idempotent_of_prime_components count_1)
attribute [local irreducible] PolynomialMethods.A PolynomialMatrix_4.E
variable {n : ℕ} {D : IsHypersurfacePresentation} {U W : RootCorootAxioms D.n} {x y w z : complex_coordinate_condition D.n ℝ} {N : ℕ} {v : transform_compatible D.n ℤ} {t : complex_coordinate_condition D.n ℤ} {γ : matrix_transformation_group D.n}
def matrix_pair_polynomial_bound (D : IsHypersurfacePresentation) (P P' : matrix_transformation_group D.n) (c : ℝ) := PolynomialMethods.NumberFieldPolynomials_5.norm_sq_mul_pow_le_sum_of_squares fun h : series_evaluation_algebra ∧ 0 < c => h.1 D P P' c h.2
def scaled_matrix_action_1 (D : IsHypersurfacePresentation) (P : matrix_transformation_group D.n) (c : ℝ) := PolynomialMethods.NumberFieldPolynomials_5.norm_sq_mul_pow_le_sum_of_squares fun h : unlikely_intersection_height_bound ∧ 0 < c => h.1 D P c h.2
theorem valuation_filtration_approximation {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) {P P' : matrix_transformation_group D.n} {c : ℝ} (hc : 0 < c) (_ : D.n ≤ valuation_filtration_piece) (l : c⁻¹ ≤ valuation_filtration_piece) (s : PolynomialMethods.Adj_101 valuation_filtration_piece P) (s' : PolynomialMethods.Adj_101 valuation_filtration_piece P') {b : ℕ}
    (u : PolynomialMethods.A 12 valuation_filtration_piece ≤ b) : matrix_pair_polynomial_bound D P P' c b := by
  obtain ⟨C, c1, H⟩ := SiegelGeometry.finite_place_chordal_distance_properties.T.exists_matrix_entry_bound_of_trace_le (κ := Fin D.n) SiegelGeometry.type_a_root_relations_1 hc (PolynomialMethods.NumberFieldPolynomials_5.exi_138 definable_vector_combination (j := 1)) (by simpa using PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination (j := 0) (PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_›) (PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_›))
    (l.trans (Nat.cast_le.2 (PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl)))
  have hp : ∀ q : Fin D.n × Fin D.n, |(P'.1 q.1 q.2 : ℝ)| ≤ valuation_filtration_piece := fun q => by exact_mod_cast (s' _ _).1
  have hp' : ∀ q : Fin D.n × Fin D.n, |(P⁻¹.1 q.1 q.2 : ℝ)| ≤ valuation_filtration_piece := fun q => by exact_mod_cast (s _ _).2
  have := (PolynomialMethods.PolynomialGrowth.lie_preservation_equations (PolynomialMethods.NumberFieldPolynomials_5.exi_138 definable_vector_combination (j := 1)) (j := 5) le_rfl).trans_eq PolynomialMethods.NumberFieldPolynomials_5.iterate_bound_add
  have : valuation_filtration_piece ≤ valuation_filtration_piece := le_rfl
  have k : D.n * (D.n * (valuation_filtration_piece * (PolynomialMatrix_4.E 5 (PolynomialMethods.A 1 valuation_filtration_piece) * 2)) * valuation_filtration_piece) ≤ PolynomialMethods.A 12 valuation_filtration_piece := by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination
  rintro x x' A B ν ⟨hx, χ, w⟩ ⟨hx', χ', w'⟩ e n0 t i j
  have b' := H _ _ χ χ' (P'⁻¹.1 * A * P.1) (P⁻¹.1 * B * P'.1) (2 * ν) w w' (by positivity) (by
    have c : ∀ (γ : matrix_transformation_group D.n) (Z : transform_compatible D.n ℝ), real_matrix_of_int γ.1 * (real_matrix_of_int γ⁻¹.1 * Z) = Z := fun γ Z => by
      rw [← mul_assoc, show real_matrix_of_int γ.1 * real_matrix_of_int γ⁻¹.1 = 1 from (lift_mul_inv_and_inv_mul γ).1, one_mul]
    change (real_matrix_of_int P.1)ᵀ * _ * real_matrix_of_int P.1 * _ = ((real_matrix_of_int P'.1)ᵀ * _ * real_matrix_of_int P'.1 * _)ᵀ
    simp only [real_matrix_of_int_mul_3, mul_assoc, c]
    simp only [transpose_mul, transpose_transpose, auxiliary_polynomial_substitution_1 hx', mul_assoc]
    rw [← mul_assoc (D.exists_exponential_summability x), ← e, mul_assoc]) (by
    rw [← real_matrix_of_int_mul_3, trace_real_matrix_of_int, ← mul_assoc, trace_mul_comm]
    simp only [← mul_assoc, Units.mul_inv, one_mul, Units.mul_inv_cancel_right]
    linarith)
  have := finite_span_pow_mul_and_finrank_le (B := P⁻¹.1) (finite_span_pow_mul_and_finrank_le (A := P'.1) (fun i j => hp (i, j)) b') (fun i j => hp' (i, j)) i j
  rw [show P'.1 * (P'⁻¹.1 * A * P.1) * P⁻¹.1 = A by
    simp only [← mul_assoc, Units.mul_inv, one_mul, Units.mul_inv_cancel_right]] at this
  refine this.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (k.trans u)) n0.le))
  rw [Fintype.card_fin]
  push_cast
  refine le_of_le_of_eq (b := D.n * (D.n * (valuation_filtration_piece * (PolynomialMatrix_4.E 5 (PolynomialMethods.A 1 valuation_filtration_piece) * (2 * ν))) * valuation_filtration_piece)) (by gcongr) (by ring)
theorem exists_bounded_metric_data {P : matrix_transformation_group D.n} {c : ℝ} {C : ℕ} (H : scaled_matrix_action_1 D P c C) : ∀ U y N, D.CompatibleValuationFamily P c y → D.lie_subspace_compatible U y → D.subalgebra_compatibility U N →
    finite_index_span_condition U (C * N ^ 2) ∧ ∃ v, D.HomogeneousMetricData U N v ∧ ∀ i j, |(v i j : ℝ)| ≤ (C * N ^ 2 : ℕ) := by
  intro U y N r o d
  obtain ⟨v, b, h⟩ := H U y N r o d
  have b' : ∀ i j, |(v i j : ℝ)| ≤ (C * N ^ 2 : ℕ) := fun i j => (b i j).trans_eq (by push_cast; rfl)
  refine ⟨pow_le_restrict_scalars ⟨d.1, h⟩ o fun i => Submodule.subset_span ⟨(h _).1, _, rfl, fun j => ?_⟩, v, ⟨d.1, h⟩, b'⟩
  rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
  exact_mod_cast b' j i
theorem polynomial_expression_comparison {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (lv : F.CanonicalHeights_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) (weighted_monomial_mem : tagged_matrix_inverse_separation_condition) (s : PolynomialMethods.NumberFieldPolynomials_5.PolynomialExpressionBound D valuation_filtration_piece) {P P' : matrix_transformation_group D.n} {c : ℝ}
    (h1 : scaled_matrix_action_1 D P c valuation_filtration_piece) (h2 : scaled_matrix_action_1 D P' c valuation_filtration_piece) (h3 : matrix_pair_polynomial_bound D P P' c valuation_filtration_piece) (h4 : matrix_pair_polynomial_bound D P' P' c valuation_filtration_piece) : PolynomialMethods.PolynomialGrowth.matrix_pair_weight D P P' c (PolynomialMethods.A 50 valuation_filtration_piece) := by
  obtain ⟨a, _, ha⟩ := finite_matrix_growth_bound D valuation_filtration_piece definable_vector_combination s
  replace h1 := exists_bounded_metric_data h1
  replace h2 := exists_bounded_metric_data h2
  have := s.1
  have : valuation_filtration_piece ≤ valuation_filtration_piece := le_rfl
  have : ⌈(valuation_filtration_piece : ℝ)⌉₊ ≤ valuation_filtration_piece := (Nat.ceil_natCast valuation_filtration_piece).le
  have : Fintype.card (Fin 3 × Fin D.n × Fin D.n) ≤ PolynomialMethods.A 2 valuation_filtration_piece := by
    simp only [Fintype.card_prod, Fintype.card_fin]; exact by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination
  have hk : ∀ X, (2 * (valuation_filtration_piece * X ^ 2 + ⌈(valuation_filtration_piece : ℝ)⌉₊ * (X + 1) + ⌈(valuation_filtration_piece : ℝ)⌉₊ * (D.n * (((valuation_filtration_piece * X ^ 2 + 2) ^ a + 2) ^ a) ^ 2 + 1)) + 1) ^
    Fintype.card (Fin 3 × Fin D.n × Fin D.n) ≤ (X + 2) ^ PolynomialMethods.A 50 valuation_filtration_piece := fun X => by repeat' first | exact PolynomialMethods.PolynomialGrowth.le_add_two_pow definable_vector_combination | exact PolynomialMethods.PolynomialGrowth.intermediate_field_of_polynomial_hypotheses (PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_›) | exact PolynomialMethods.PolynomialGrowth.intermediate_field_of_polynomial_hypotheses (PolynomialMethods.NumberFieldPolynomials_5.up ‹_›) | exact PolynomialMethods.PolynomialGrowth.intermediate_field_of_polynomial_hypotheses (PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide)) | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.PolynomialGrowth.skew_adjoint_of_hermitian_contraction definable_vector_combination | apply PolynomialMethods.PolynomialGrowth.map_mod_principal definable_vector_combination | apply PolynomialMethods.PolynomialGrowth.matrix_condition_quadratic_update definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination
  intro y U X Y r inu_100 d
  obtain ⟨-, -, ⟨u, hu, hz⟩, option_equiv_left_rename_some, -⟩ := count_le_succ_height_mul_pi D U y inu_100.1
  obtain ⟨N, nb, derivation_eq_on_transcendence_basis⟩ := (ha (D.exists_common_valuation_denominator U) _ ((ha U _ (h1 U y X r inu_100.1 d).1).2 ⊥ (show (⊥ : RootCorootAxioms D.n) ≤ _ from bot_le)).2).1 y option_equiv_left_rename_some
  obtain ⟨v, complex_coordinate_components⟩ := ((count_le_succ_height_mul_pi D _ y option_equiv_left_rename_some).2.1 N).1 derivation_eq_on_transcendence_basis
  obtain ⟨S, S1, paired_coordinate_locus_1⟩ := count_1 (valuation_filtration_piece * X ^ 2 + ⌈(valuation_filtration_piece : ℝ)⌉₊ * (Y + 1) + ⌈(valuation_filtration_piece : ℝ)⌉₊ * (D.n * N ^ 2 + 1))
    (fun (d : Fin 3 × Fin D.n × Fin D.n → ℤ) (p : complex_coordinate_condition D.n ℝ) => ∃ V t, D.lie_subspace_compatible V p ∧ D.HomogeneousMetricData V X (of fun i j => d (0, i, j)) ∧
      ComplexVectorPairData D V t p ∧ ad D.L ℤ t = (of fun i j => d (1, i, j)) ∧ (N : ℝ) • p - real_matrix_of_int (of fun i j => d (2, i, j)) *ᵥ y ∈ derivation_residue_set V) (by
    rintro d p q ⟨V, t, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ ⟨V', t', evr_100, blm_100, def_100, par_102, auxiliary_height_bound⟩
    obtain rfl := le_antisymm (pow_le_restrict_scalars a2 a1 fun _ => (blm_100.2 _).1) (pow_le_restrict_scalars blm_100 evr_100 fun _ => (a2.2 _).1)
    obtain rfl : t = t' := funext fun i => Int.cast_injective (α := ℚ) (congrFun (ad_injective_1 D.mem
      (by rw [adjoint_int_cast, adjoint_int_cast, le_one_sub_inv_mul, par_102] : ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) = ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t'))) i)
    refine complex_vector_pair_unique polynomial_continuity_2 evr_100 ⟨a1.1, ((derivation_residue_set V).smul_mem_iff (ad_sq_sub_two_i_smul_ad_eq_zero complex_coordinate_components).ne').1 ?_⟩ a3 def_100
    simpa only [smul_sub, sub_sub_sub_cancel_right] using sub_mem iterate_two_pow_le_ack auxiliary_height_bound)
  refine ⟨S, S1.trans (le_trans ?_ (hk _)), fun t x m γ hγ pi hY r' => ?_⟩
  · have := X.le_add_right Y
    have := Y.le_add_left X
    have : N ≤ ((valuation_filtration_piece * (X + Y) ^ 2 + 2) ^ a + 2) ^ a := nb.trans (by gcongr)
    gcongr
  have g := (((lv D 3).1 γ).1 hγ).1
  have h_loc_3758 := ((polynomial_continuity_2 D U y inu_100.1).1 x m).1
  have o' := (local_approximation_bound.trdeg_of_independent_coordinate_polynomials lv lie_compatible_arithmetic_action g h_loc_3758).1
  obtain ⟨-, v', h_loc_3365, evr_100⟩ := h2 _ _ X r' o' (local_approximation_bound.matrix_condition_map g d)
  have p' := vector_pair_action g pi
  have blm_100 := h4 _ _ _ _ (Y + 1 : ℕ) r' r' (ad_kernel_stable (exists_bounded_annihilating_polynomials p')) (by positivity) (by
    have : (γ.1 *ᵥ t) ⬝ᵥ scaled_mul_mem_filtration D.L ℤ *ᵥ γ.1 *ᵥ t = killing_pairing_ne_zero D t t := by
      conv_rhs => rw [killing_pairing_ne_zero, ← transpose_mul_form_mul_eq_1 g, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      rfl
    rw [neg_mul, trace_neg, ← dot_killing_mul_vec_eq_trace_2, this]
    exact_mod_cast ((neg_le_abs _).trans hY).trans (Int.le_add_one le_rfl))
  have def_100 := h3 _ _ (γ.1 * v) (v * γ⁻¹.1) (D.n * N ^ 2 + 1 : ℕ) r r' (by
    rw [real_matrix_of_int_mul_3, real_matrix_of_int_mul_3, transpose_mul, mul_assoc, form_matrix_transform g, ← mul_assoc, transpose_mul_form_eq_form_mul complex_coordinate_components (count_le_succ_height_mul_pi D U x h_loc_3758).2.2.2.1, ← mul_assoc]
    refine congrArg (· * _) (exists_endomorphism_of_transcendence_basis fun a b => ?_)
    rw [← mulVec_mulVec, ← mulVec_mulVec, bilinear_form_eq_trace, bilinear_form_eq_trace, local_approximation_bound.affine_mul_vec_eq_of_residue option_equiv_left_rename_some m.2 (analytic_composition_bound complex_coordinate_components b)]) (by positivity) (by
    rw [mul_assoc, Units.inv_mul_cancel_left]
    exact closed_pair_orbit_bound complex_coordinate_components option_equiv_left_rename_some)
  refine paired_coordinate_locus_1 (fun q => ![v', ad D.L ℤ (γ.1 *ᵥ t), γ.1 * v] q.1 q.2.1 q.2.2) _ ?_ ⟨_, _, o', h_loc_3365, p', rfl, ?_⟩
  · rintro ⟨l, i, j⟩
    fin_cases l
    exacts [(evr_100 i j).trans (Nat.cast_le.2 (by omega)), (conjugate_commutation_criterion (blm_100 i j)).trans (Nat.cast_le.2 (by omega)),
      (conjugate_commutation_criterion (def_100 i j)).trans (Nat.cast_le.2 (by omega))]
  · have e := projection_eq_of_bracket_eq_zero complex_coordinate_components option_equiv_left_rename_some hz
    rw [mulVec_sub, faithful_killing_representation option_equiv_left_rename_some (analytic_composition_bound complex_coordinate_components u) fun z k => (ana_101 complex_coordinate_components u k).trans (mul_eq_zero_of_right _
      (((weighted_monomial_mem D).2 y inu_100.1.1).2.2 U ((lie_normalizer_reduction_1 D U y).2 inu_100).2.1 u hu z k)), sub_zero] at e
    change (N : ℝ) • real_matrix_of_int γ.1 *ᵥ x - real_matrix_of_int (γ.1 * v) *ᵥ y ∈ _
    rw [real_matrix_of_int_mul_3, ← mulVec_mulVec, ← mulVec_smul, ← mulVec_sub, e, ← smul_sub, ← sub_add]
    exact local_approximation_bound.mem_residue_set_map (Submodule.smul_mem _ _ (add_mem m.2 hu))
theorem finite_linear_relation_bound {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (lv : F.CanonicalHeights_1) (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) (valuation_of_lie_reduction_1 : finite_prime_condition) (s : PolynomialMethods.NumberFieldPolynomials_5.PolynomialExpressionBound D valuation_filtration_piece) (pow_100 : PolynomialMethods.ArithmeticLinearRelations.matrix_action_reconstruction_condition D valuation_filtration_piece) : PolynomialMethods.PolynomialGrowth.graded_family_source D (PolynomialMethods.A 50 valuation_filtration_piece) := by
  obtain ⟨c, PP, ⟨hc, R⟩, -, h1⟩ := pow_100
  obtain ⟨a, _, ha⟩ := finite_matrix_growth_bound D valuation_filtration_piece definable_vector_combination s
  have : valuation_filtration_piece ≤ valuation_filtration_piece := le_rfl
  have hk : ∀ X, (((valuation_filtration_piece * X ^ 2 + 2) ^ a + valuation_filtration_piece * X ^ 2 + 2) ^ a + valuation_filtration_piece * X ^ 2 + 2) ^ a ≤ (X + 2) ^ PolynomialMethods.A 50 valuation_filtration_piece := fun X => by repeat' first | exact PolynomialMethods.PolynomialGrowth.le_add_two_pow definable_vector_combination | exact PolynomialMethods.PolynomialGrowth.intermediate_field_of_polynomial_hypotheses (PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_›) | exact PolynomialMethods.PolynomialGrowth.intermediate_field_of_polynomial_hypotheses (PolynomialMethods.NumberFieldPolynomials_5.up ‹_›) | exact PolynomialMethods.PolynomialGrowth.intermediate_field_of_polynomial_hypotheses (PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide)) | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.PolynomialGrowth.skew_adjoint_of_hermitian_contraction definable_vector_combination | apply PolynomialMethods.PolynomialGrowth.map_mod_principal definable_vector_combination | apply PolynomialMethods.PolynomialGrowth.matrix_condition_quadratic_update definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination
  intro U y x X N₁ o hm m d complex_of_rooted_direction_system
  obtain ⟨γ, hγ, P, hP, r⟩ := R x m.1
  have g := (((lv D 3).1 γ).1 hγ).1
  have o' := (local_approximation_bound.trdeg_of_independent_coordinate_polynomials lv lie_compatible_arithmetic_action g ((polynomial_continuity_2 D U y o).1 x m).1).1
  have e := (lie_compatible_arithmetic_action D D _ U y ((lv D 1).2 γ g) o).2.2.2.1
  rw [local_approximation_bound.action_matrix_mul_vec] at e
  obtain ⟨V, a1, a2, d'⟩ := (((valuation_of_lie_reduction_1 D).2 x m.1).2 N₁ complex_of_rooted_direction_system).1 γ hγ
  obtain ⟨evr_100, blm_100⟩ := valuation_bound_of_canonical_data o' (local_approximation_bound.aeval_mem_valuation_subring_2 g o.1) (e ▸ Submodule.map_mono hm) ((local_approximation_bound.trdeg_of_independent_coordinate_polynomials lv lie_compatible_arithmetic_action g o).2.1.le ⟨x, m, rfl⟩).2 a1 a2
  have s1 := mono (Y := valuation_filtration_piece * (X + N₁) ^ 2) (exists_bounded_metric_data (h1 P hP).1 _ _ X r o' (local_approximation_bound.matrix_condition_map g d)).1 (by gcongr; omega)
  have s2 := mono (Y := valuation_filtration_piece * (X + N₁) ^ 2) (exists_bounded_metric_data (h1 P hP).1 _ _ N₁ r (lie_compatible_of_small_range a1) d').1 (by gcongr; omega)
  obtain ⟨N, nb, exi_145⟩ := (ha _ _ (ana_100 (mono s1 (Nat.le_add_left _ _)) (mono ((ha _ _ (mono s2 (Nat.le_add_left _ _))).2 _
    (mono ((ha _ _ s1).2 _ s1).2 (Nat.le_add_right _ _))).1 (Nat.le_add_right _ _)))).1 _ (lie_compatible_of_small_range evr_100)
  have := (((valuation_of_lie_reduction_1 D).2 _ evr_100.1).2 N ⟨_, evr_100, blm_100, exi_145⟩).1 γ⁻¹ (inv_mem hγ)
  rw [← local_approximation_bound.matrix_mul_action_eq_comp_apply, inv_mul_cancel, local_approximation_bound.one_matrix_action] at this
  exact ⟨N, this, nb.trans (hk _)⟩
theorem matrix_reduction_of_height_bounds (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) : PolynomialMethods.PolynomialGrowth.arithmetic_valuation_of_modular_divisibility := fun F g re D R b s u => by
  classical
  have s' := PolynomialMethods.PolynomialGrowth.height_growth_bounds_mono_1 s (PolynomialMethods.PolynomialGrowth.indicator_transform_le_smul g R)
  have definable_vector_combination := s'.1
  have p : (0 : ℝ) < F R := Nat.cast_pos.2 (lt_of_lt_of_le (by decide) definable_vector_combination)
  have := s'.2.1.1
  have : F R ≤ F R := le_rfl
  obtain ⟨S, S1, paired_coordinate_locus_1⟩ := count_1 (F R) (fun (d : Fin D.n × Fin D.n → ℤ) (P : matrix_transformation_group D.n) => P.1 = of fun i j => d (i, j))
    fun d p q a b => Units.ext (a.trans b.symm)
  refine ⟨1 / F R, S.filter (PolynomialMethods.Adj_101 (F R)), ⟨one_div_pos.2 p, fun y m => ?_⟩, ((Finset.card_filter_le _ _).trans S1).trans
    ((PolynomialMethods.PolynomialGrowth.differential_elimination_bound g (i := 1) (j := 9) (by simp only [Fintype.card_prod, Fintype.card_fin, Function.iterate_one]; exact by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination)).trans u),
    fun P a => ⟨fun U y N r o d => ?_, fun P' a' => valuation_filtration_approximation definable_vector_combination (one_div_pos.2 p) ‹_› (by rw [one_div, inv_inv])
      (Finset.mem_filter.1 a).2 (Finset.mem_filter.1 a').2 ((PolynomialMethods.PolynomialGrowth.differential_elimination_bound g (i := 1) le_rfl).trans u)⟩⟩
  · obtain ⟨γ, a, P, k, r⟩ := (re D R s).1 y m
    exact ⟨γ, a, P, Finset.mem_filter.2 ⟨paired_coordinate_locus_1 (fun q => P.1 q.1 q.2) P (fun q => by exact_mod_cast (k _ _).1) rfl, k⟩, r⟩
  · obtain ⟨v, complex_coordinate_components⟩ := ((count_le_succ_height_mul_pi D U y o).2.1 N).1 d
    refine ⟨v, fun i j => ?_, complex_coordinate_components.2⟩
    have := ((re D _ s').2.1 U y N v ⟨P, (Finset.mem_filter.1 a).2, r⟩ o complex_coordinate_components i j).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 ((PolynomialMethods.PolynomialGrowth.differential_elimination_bound g (i := 2) (j := 0) (PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl)).trans u)) (sq_nonneg _))
    exact_mod_cast this
theorem finite_prime_condition_of_arithmetic_relations {b : ℕ} (h : PolynomialMethods.ArithmeticLinearRelations.matrix_action_reconstruction_condition D b) : PolynomialMethods.NumberFieldPolynomials_5.quadratic_metric_entry_bound D b := fun x m => by
  obtain ⟨c, PP, ⟨-, R⟩, -, h⟩ := h
  obtain ⟨γ, a, P, k, r⟩ := R x m
  exact ⟨γ, a, fun U N o d => (exists_bounded_metric_data (h P k).1 U _ N r o d).2⟩
end finite_scale_index.fib_100.InvariantSubmodule
