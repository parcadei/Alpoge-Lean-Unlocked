import P.ExistsUniformAdjointResidualBound_M47487

noncomputable section

open Complex
open Matrix hiding vec
open scoped ComplexOrder

namespace ProjectiveVarieties_1.centralizes_rational_vector
namespace level_subgroup
section ring
variable {R : Type} [Ring R] [Algebra ℂ R] {n : ℕ} {T x y z : R}

def smooth_bilinear_compact_bound (M : transform_compatible n) (x y : Fin n → R) : R := ∑ j, ∑ k, M j k • (x j * y k)

theorem bilinear_one (x y : Fin n → R) : smooth_bilinear_compact_bound 1 x y = ∑ j, x j * y j := by simp [smooth_bilinear_compact_bound, one_apply]

theorem bilinear_form_eq_double_sum (M : transform_compatible n) (x y : Fin n → R) : smooth_bilinear_compact_bound M x y = ∑ j, x j * ∑ k, M j k • y k := by
  simp only [smooth_bilinear_compact_bound, Finset.mul_sum, mul_smul_comm]

theorem bilinear_eq_sum_columns (M : transform_compatible n) (x y : Fin n → R) : smooth_bilinear_compact_bound M x y = ∑ k, (∑ j, M j k • x j) * y k := by
  rw [smooth_bilinear_compact_bound, Finset.sum_comm]
  simp only [Finset.sum_mul, smul_mul_assoc]

theorem exists_iterate_close_to_constant (P Q : transform_compatible n) (y : Fin n → R) (j : Fin n) : ∑ k, P j k • ∑ m, Q k m • y m = ∑ m, (P * Q) j m • y m := by
  simp only [Finset.smul_sum, smul_smul, mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

theorem exists_ring_maps_with_nilpotent_images (P M Q : transform_compatible n) (x y : Fin n → R) :
    smooth_bilinear_compact_bound M (fun j => ∑ l, P j l • x l) (fun k => ∑ m, Q k m • y m) = smooth_bilinear_compact_bound (Pᵀ * M * Q) x y := by
  rw [bilinear_form_eq_double_sum]
  simp only [exists_iterate_close_to_constant]
  refine ((bilinear_eq_sum_columns Pᵀ x fun j => ∑ m, (M * Q) j m • y m).symm.trans (bilinear_form_eq_double_sum _ _ _)).trans ?_
  simp only [exists_iterate_close_to_constant, bilinear_form_eq_double_sum, Matrix.mul_assoc]

theorem wt {x y : Fin n → R} {c d : ℂ} (h : ∀ j, DifferentialHeightData T (x j) c) (h' : ∀ j, DifferentialHeightData T (y j) d) (M : transform_compatible n) (s : ℂ) :
    DifferentialHeightData T (s • smooth_bilinear_compact_bound M x y) (c + d) := by
  have k : ∀ j k, T * (x j * y k) - x j * y k * T = (c + d) • (x j * y k) := fun j k => by
    rw [add_smul, ← smul_mul_assoc, ← mul_smul_comm, ← h j, ← h' k]
    noncomm_ring
  rw [DifferentialHeightData, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_comm (c + d)]
  simp only [smooth_bilinear_compact_bound, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ← Finset.sum_sub_distrib, ← smul_sub, k]
  simp only [Finset.smul_sum, smul_comm (c + d)]

omit [Algebra ℂ R] in
theorem smooth_mollifier_commutator_deriv_bound (h : x * z + z * x = 0) (h' : y * z + z * y = 0) : Commute (x * y) z := by
  show x * y * z = z * (x * y)
  rw [mul_assoc, eq_neg_of_add_eq_zero_left h', mul_neg, ← mul_assoc, eq_neg_of_add_eq_zero_left h, neg_mul, neg_neg, mul_assoc]

theorem exists_countable_algebraic_closure {x : Fin n → R} {c : Fin n → ℂ} (h : ∀ j, x j * z + z * x j = c j • 1) (d : Fin n → ℂ) :
    (∑ j, d j • x j) * z + z * ∑ j, d j • x j = (∑ j, d j * c j) • 1 := by
  simp only [Finset.sum_mul, Finset.mul_sum, mul_smul_comm, smul_mul_assoc, ← Finset.sum_add_distrib, ← smul_add, h, smul_smul, Finset.sum_smul]

theorem anticommute_linear_combination {x : Fin n → R} (h : ∀ j, x j * z + z * x j = 0) (d : Fin n → ℂ) : (∑ j, d j • x j) * z + z * ∑ j, d j • x j = 0 := by
  simpa using exists_countable_algebraic_closure (c := 0) (fun j => (h j).trans (zero_smul _ _).symm) d

theorem commute_local_parameter_pow {a b a' b' : Fin n → R} (directional_valuation_bounds : ∀ j k, a j * a' k + a' k * a j = (1 : transform_compatible n) j k • 1) (map_polynomial_family_comp : ∀ j k, b j * b' k + b' k * b j = (1 : transform_compatible n) j k • 1)
    (norm_bound_operator_action : ∀ j k, b' k * a j + a j * b' k = 0) (bounded_aeval_int : ∀ j k, b j * a' k + a' k * b j = 0) {g g' : transform_compatible n} (h : g * g' = 1) :
    smooth_bilinear_compact_bound g a b * smooth_bilinear_compact_bound g' b' a' - smooth_bilinear_compact_bound g' b' a' * smooth_bilinear_compact_bound g a b = ∑ j, (a j * a' j + b j * b' j - 1) := by
  have e : ∑ j, (∑ k, g' k j • b' k) * ∑ k, g j k • b k = ∑ j, b' j * b j := by
    have := exists_ring_maps_with_nilpotent_images g'ᵀ 1 g b' b
    rwa [transpose_transpose, Matrix.mul_one, mul_eq_one_comm.1 h, bilinear_one, bilinear_one] at this
  have k : ∀ j l, (∑ k, g j k • b k) * (∑ k, g' k l • b' k) + (∑ k, g' k l • b' k) * ∑ k, g j k • b k = (1 : transform_compatible n) j l • 1 := fun j l => by
    rw [← h, mul_apply]
    refine exists_countable_algebraic_closure (fun k => (add_comm _ _).trans ((exists_countable_algebraic_closure (fun m => (add_comm _ _).trans (map_polynomial_family_comp k m)) _).trans ?_)) _
    simp [one_apply]
  have shifted_commutator_sandwich_eq_zero := fun j l => anticommute_linear_combination (norm_bound_operator_action j) fun k => g' k l
  have mul_106 := fun j l => anticommute_linear_combination (fun k => bounded_aeval_int k l) (g j)
  rw [bilinear_form_eq_double_sum, bilinear_eq_sum_columns]
  generalize hβ : (fun j => ∑ k, g j k • b k) = β at k
  generalize hβ' : (fun j => ∑ k, g' k j • b' k) = β' at k
  simp only [congrFun hβ, congrFun hβ'] at e k shifted_commutator_sandwich_eq_zero mul_106 ⊢
  have t : ∀ j l, a j * β j * (β' l * a' l) - β' l * a' l * (a j * β j) = (1 : transform_compatible n) j l • (a j * a' l - β' l * β j) := fun j l => by
    calc _ = a j * (β j * β' l + β' l * β j) * a' l - β' l * (a j * a' l + a' l * a j) * β j
        - (β' l * a j + a j * β' l) * (β j * a' l) + β' l * a j * (β j * a' l + a' l * β j) := by noncomm_ring
      _ = _ := by simp only [k, directional_valuation_bounds, shifted_commutator_sandwich_eq_zero, mul_106, mul_smul_comm, smul_mul_assoc, mul_one, zero_mul, mul_zero, sub_zero, add_zero, smul_sub]
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (f := fun l j => β' l * a' l * (a j * β j))]
  simp only [← Finset.sum_sub_distrib, t, one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_sub_distrib, e, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := map_polynomial_family_comp j j
  rw [one_apply_eq, one_smul] at this
  rw [← this]
  abel

theorem aeval_zero_of_universal_vanishing {a b : Fin n → R} (directional_valuation_bounds : ∀ j k, a j * a k + a k * a j = 0) (map_polynomial_family_comp : ∀ j k, b j * b k + b k * b j = 0)
    (norm_bound_operator_action : ∀ j k, a j * b k + b k * a j = 0) (M : transform_compatible n) : IsNilpotent (smooth_bilinear_compact_bound M a b) := by
  have coeff_add_2 : ∀ j k l, Commute (a j * b k) (a l) := fun j k l => smooth_mollifier_commutator_deriv_bound (directional_valuation_bounds j l) ((add_comm _ _).trans (norm_bound_operator_action l k))
  rw [smooth_bilinear_compact_bound, ← Fintype.sum_prod_type']
  refine Commute.isNilpotent_sum (fun p _ => IsNilpotent.smul ⟨2, ?_⟩ _) fun p q _ _ =>
    (((coeff_add_2 _ _ _).mul_right (smooth_mollifier_commutator_deriv_bound (norm_bound_operator_action _ _) (map_polynomial_family_comp _ _))).smul_left _).smul_right _
  have : b p.2 * b p.2 = 0 := by
    rw [← one_smul ℂ (b p.2 * b p.2), ← add_halves (1 : ℂ), add_smul, ← smul_add, map_polynomial_family_comp, smul_zero]
  rw [sq, ← mul_assoc, (coeff_add_2 _ _ _).eq, mul_assoc, mul_assoc, this, mul_zero, mul_zero]

theorem linear_differential_operator_identity (sl : eq_zero_of_commute_lefschetz_negative_weight) {L Λ L' Λ' h P P' : R} (s : LefschetzTriple L Λ h) (s' : LefschetzTriple L' Λ' h) (p : P * P' = 1) (p' : P' * P = 1)
    (hL : P * L = L' * P) (hh : P * h = h * P) : P * Λ = Λ' * P := by
  have i : ∀ {X Y : R}, P * X = Y * P → P' * Y = X * P' := fun {X Y} e => by
    rw [← mul_one (P' * Y), ← p, mul_assoc, ← mul_assoc Y, ← e, ← mul_assoc, ← mul_assoc, p', one_mul]
  have c : ∀ {X Y : R}, P * X = Y * P → Y * (P * Λ * P') - P * Λ * P' * Y = P * (X * Λ - Λ * X) * P' := fun {X Y} e => by
    rw [← mul_assoc, ← mul_assoc, ← e, mul_assoc (P * Λ), i e]
    noncomm_ring
  have := sl R L' Λ' h (P * Λ * P' - Λ') 1 s' (sub_eq_zero.1 (by
    rw [mul_sub, sub_mul, sub_sub_sub_comm, c hL, s.lefschetz_commutator, s'.lefschetz_commutator, hh, mul_assoc, p, mul_one, sub_self])) (by
    rw [DifferentialHeightData, mul_sub, sub_mul, sub_sub_sub_comm, c hh, s.hΛ, s'.hΛ, mul_smul_comm, smul_mul_assoc, ← smul_sub]
    norm_num)
  rw [← sub_eq_zero.1 this, mul_assoc (P * Λ), p', mul_one]
end ring

variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : ExteriorOperatorData n V)

theorem skew_adjoint_of_hermitian_contraction {x y : Fin n → V →L[ℂ] V} (h : ∀ j, G.operator_pair_condition (x j) (y j)) {M : transform_compatible n} (hM : M.IsHermitian) {s : ℂ} (hs : starRingEnd ℂ s = -s) :
    G.operator_pair_condition (s • smooth_bilinear_compact_bound M x y) (-(s • smooth_bilinear_compact_bound M x y)) := fun u v => by
  have h' : ∀ j u v, G.q (y j u) v = G.q u (x j v) := fun j u v => by rw [← G.conj_apply_2 v, ← h j, G.conj_apply_2]
  have m : ∀ j k, starRingEnd ℂ (M j k) = M k j := fun j k => hM.apply k j
  simp only [smooth_bilinear_compact_bound, _root_.neg_apply, _root_.smul_apply, _root_.sum_apply, mul_apply_eq_comp,
    map_neg, map_sum, ContinuousLinearMap.map_smulₛₗ, RingHom.id_apply, h _ _ v, h', hs, m, neg_smul]
  rw [Finset.sum_comm]

theorem block_inclusions_transpose_recover (c c' d d' : ℂ) (w w' x x' : E n) : (c • (G.i w + d • G.i x)) * (c' • (G.i w' + d' • G.i x')) +
    (c' • (G.i w' + d' • G.i x')) * (c • (G.i w + d • G.i x)) = 0 := by
  have : _ = (c * c') • (G.i w * G.i w' + G.i w' * G.i w + d' • (G.i w * G.i x' + G.i x' * G.i w) + d • (G.i x * G.i w' + G.i w' * G.i x) +
    (d * d') • (G.i x * G.i x' + G.i x' * G.i x)) := rfl
  conv_lhs at this => simp only [G.ii, smul_zero, add_zero]
  rw [this]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  module

theorem relative_index_eq_nsmul_index (g : transform_compatible n) : G.L g = I • smooth_bilinear_compact_bound g G.a G.b := rfl
theorem lambda_eq_neg_smul_inverse (g : transform_compatible n) : G.Λ g = -I • smooth_bilinear_compact_bound g⁻¹ G.b' G.a' := by rw [ExteriorOperatorData.Λ, smooth_bilinear_compact_bound, Finset.sum_comm]
theorem complex_linear_part_basis (j : Fin n) : G.a' j = (1 / 2 : ℂ) • (G.i (Pi.single j 1) + -I • G.i (I • Pi.single j 1)) := by
  rw [neg_smul, ← sub_eq_add_neg, ExteriorOperatorData.a', ExteriorOperatorData.exists_uniform_adjoint_residual_bound]
theorem antilinear_part_eq (j : Fin n) : G.b' j = (1 / 2 : ℂ) • (G.i (Pi.single j 1) + I • G.i (I • Pi.single j 1)) := rfl
theorem directional_valuation_bounds (j k : Fin n) : G.a' j * G.a' k + G.a' k * G.a' j = 0 := by rw [complex_linear_part_basis, complex_linear_part_basis, block_inclusions_transpose_recover]
theorem bounded_aeval_int (j k : Fin n) : G.b' j * G.a' k + G.a' k * G.b' j = 0 := by rw [complex_linear_part_basis, antilinear_part_eq, block_inclusions_transpose_recover]
theorem map_polynomial_family_comp (j k : Fin n) : G.b' j * G.b' k + G.b' k * G.b' j = 0 := by rw [antilinear_part_eq, antilinear_part_eq, block_inclusions_transpose_recover]
theorem norm_bound_operator_action (j k : Fin n) : G.a j * G.b k + G.b k * G.a j = 0 := G.eval_product_coeff_relation _ _

theorem map_coefficients_of_algebra_compatibility (M : transform_compatible n) {x y : Fin n → V →L[ℂ] V} (h : ∀ j k, x j * y k + y k * x j = 0) {u : V} (h' : ∀ j, x j u = 0) : smooth_bilinear_compact_bound M x y u = 0 := by
  simp [smooth_bilinear_compact_bound, fun j k => eq_neg_of_add_eq_zero_left (h j k), h']

theorem gamma_mul_action_eq_pull_mul_gamma {A : E n →L[ℝ] E n} (l : ∀ w, A w = exists_section_derivative_matrix A *ᵥ w) (g : transform_compatible n) : G.Γ A * G.L g = G.L (pull A g) * G.Γ A := by
  have f1 : ∀ j, derivation_eq_on_transcendence_basis j ∘L A = ∑ l, exists_section_derivative_matrix A j l • derivation_eq_on_transcendence_basis l := fun j => ContinuousLinearMap.ext fun w => by simp [derivation_eq_on_transcendence_basis, l w, mulVec, dotProduct]
  have f2 : ∀ j, exists_alg_equiv_of_fixed_values (derivation_eq_on_transcendence_basis j) ∘L A = ∑ l, (exists_section_derivative_matrix A).map (starRingEnd ℂ) j l • exists_alg_equiv_of_fixed_values (derivation_eq_on_transcendence_basis l) := fun j => ContinuousLinearMap.ext fun w => by
    simp [derivation_eq_on_transcendence_basis, exists_alg_equiv_of_fixed_values, l w, mulVec, dotProduct]
  have e1 : ∀ j, G.Γ A * G.a j = (∑ l, exists_section_derivative_matrix A j l • G.a l) * G.Γ A := fun j => by simp only [ExteriorOperatorData.a, G.gamma_intertwines, f1, map_sum, map_smul]
  have e2 : ∀ j, G.Γ A * G.b j = (∑ l, (exists_section_derivative_matrix A).map (starRingEnd ℂ) j l • G.b l) * G.Γ A := fun j => by simp only [ExteriorOperatorData.b, G.gamma_intertwines, f2, map_sum, map_smul]
  rw [relative_index_eq_nsmul_index, relative_index_eq_nsmul_index, pull, ← exists_ring_maps_with_nilpotent_images, mul_smul_comm, smul_mul_assoc, smooth_bilinear_compact_bound, smooth_bilinear_compact_bound, Finset.mul_sum, Finset.sum_mul]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc, e1, mul_assoc, e2, mul_assoc]

variable [FiniteDimensional ℂ V] (aev_100 : adjoint_commutator_identity)
include aev_100

theorem operator_relations_of_anticommutation (j k : Fin n) : G.a j * G.a' k + G.a' k * G.a j = (1 : transform_compatible n) j k • 1 ∧ G.b j * G.b' k + G.b' k * G.b j = (1 : transform_compatible n) j k • 1 ∧
    G.a j * G.b' k + G.b' k * G.a j = 0 ∧ G.b j * G.a' k + G.a' k * G.b j = 0 := by
  have d := (aev_100 n V G).1
  rw [ExteriorOperatorData.a, ExteriorOperatorData.b, ExteriorOperatorData.a', ExteriorOperatorData.b', (d _ _).1, (d _ _).1, (d _ _).2.1, (d _ _).2.1]
  rcases eq_or_ne j k with rfl | e
  · simp [derivation_eq_on_transcendence_basis, exists_alg_equiv_of_fixed_values]
    norm_num
  · simp [derivation_eq_on_transcendence_basis, exists_alg_equiv_of_fixed_values, e]

theorem lefschetz_triple_of_pos_def {g : transform_compatible n} (hg : g.PosDef) : LefschetzTriple (G.L g) (G.Λ g) G.h := by
  have iterated_directional_deriv := (aev_100 n V G).2.2.2.2.2.2.1
  have tez_100 := wt (fun j => (iterated_directional_deriv j).2.2.2.2.1) (fun j => (iterated_directional_deriv j).2.2.2.2.2.1) g I
  have twm_100 := wt (fun j => (iterated_directional_deriv j).2.2.2.2.2.2.2) (fun j => (iterated_directional_deriv j).2.2.2.2.2.2.1) g⁻¹ (-I)
  rw [one_add_one_eq_two] at tez_100
  rw [← neg_add, one_add_one_eq_two] at twm_100
  rw [relative_index_eq_nsmul_index, lambda_eq_neg_smul_inverse]
  refine ⟨?_, tez_100, twm_100, (aeval_zero_of_universal_vanishing (map_polynomial_family_comp G) (directional_valuation_bounds G) (bounded_aeval_int G) _).smul _⟩
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (-I), mul_neg, I_mul_I, neg_neg, one_smul, one_smul, ExteriorOperatorData.h]
  exact commute_local_parameter_pow (fun j k => (operator_relations_of_anticommutation G aev_100 j k).1) (fun j k => (operator_relations_of_anticommutation G aev_100 j k).2.1) (fun j k => (add_comm _ _).trans (operator_relations_of_anticommutation G aev_100 j k).2.2.1)
    (fun j k => (operator_relations_of_anticommutation G aev_100 j k).2.2.2) (mul_nonsing_inv g ((isUnit_iff_isUnit_det g).1 hg.isUnit))

end level_subgroup

open level_subgroup in
theorem matrix_differential_of_smooth : height_data_analytic_differential_condition → eq_zero_of_commute_lefschetz_negative_weight → smooth_map_condition → smooth_antirepresentation_and_pullback_laws → adjoint_commutator_identity → smoothness_condition_5 := by
  intro frame_comp_inl sl lin recursive_weight_bound aev_100 n V _ _ _ G g hg
  obtain ⟨d1, -, -, analytic_complexity_bound, integral_exponent_matrix, is_homogeneous_det_1, iterated_directional_deriv, -, dt, -, d0, -⟩ := aev_100 n V G
  have tez_100 := wt (fun j => (iterated_directional_deriv j).1) (fun j => (iterated_directional_deriv j).2.1) g I
  have twm_100 := wt (fun j => (iterated_directional_deriv j).2.2.2.1) (fun j => (iterated_directional_deriv j).2.2.1) g⁻¹ (-I)
  rw [DifferentialHeightData, add_neg_cancel, zero_smul, sub_eq_zero] at tez_100 twm_100
  rw [← relative_index_eq_nsmul_index] at tez_100
  rw [← lambda_eq_neg_smul_inverse] at twm_100
  refine ⟨lefschetz_triple_of_pos_def G aev_100 hg, tez_100, twm_100, fun ξ => ?_, ?_, ?_, ?_, fun A hA a0 => ?_⟩
  · rw [ExteriorOperatorData.L]
    refine Commute.smul_left (Commute.sum_left _ _ _ fun j _ => Commute.sum_left _ _ _ fun k _ => Commute.smul_left ?_ _) _
    exact smooth_mollifier_commutator_deriv_bound (G.eval_product_coeff_relation (derivation_eq_on_transcendence_basis j) ξ) (G.eval_product_coeff_relation (exists_alg_equiv_of_fixed_values (derivation_eq_on_transcendence_basis k)) ξ)
  · rw [relative_index_eq_nsmul_index]
    exact skew_adjoint_of_hermitian_contraction G (fun j => G.matrix_intertwines_complexification (derivation_eq_on_transcendence_basis j)) hg.isHermitian conj_I
  · rw [lambda_eq_neg_smul_inverse]
    refine skew_adjoint_of_hermitian_contraction G (fun j u v => ?_) hg.isHermitian.inv (by rw [map_neg, conj_I])
    rw [← G.conj_apply_2 v, ExteriorOperatorData.b', ← (d1 0 _).2.2.1 v u, G.conj_apply_2, ExteriorOperatorData.a']
  · rw [ExteriorOperatorData.T, relative_index_eq_nsmul_index, lambda_eq_neg_smul_inverse]
    simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, map_coefficients_of_algebra_compatibility g (norm_bound_operator_action G) fun j => (d0 j).1, map_coefficients_of_algebra_compatibility g⁻¹ (bounded_aeval_int G) fun j => (d0 j).2, dt,
      smul_zero, sub_zero, add_zero]
  obtain ⟨-, exists_square_decomposition_of_quartic, -, -, -, height_succ_le_pow_two⟩ := (lin n).1 A hA
  obtain ⟨g1, g2, -⟩ := recursive_weight_bound n V G
  have pd := (height_succ_le_pow_two g).2.2.2 hg a0
  have hL := gamma_mul_action_eq_pull_mul_gamma G exists_square_decomposition_of_quartic g
  obtain ⟨B, evr_100, blm_100⟩ : ∃ B : E n →L[ℝ] E n, B ∘L A = .id ℝ _ ∧ A ∘L B = .id ℝ _ :=
    ⟨_, (A.toContinuousLinearEquivOfDetNeZero a0).coe_symm_comp_coe, (A.toContinuousLinearEquivOfDetNeZero a0).coe_comp_coe_symm⟩
  have hΛ : G.Γ A * G.Λ g = G.Λ (pull A g) * G.Γ A := by
    refine linear_differential_operator_identity sl (lefschetz_triple_of_pos_def G aev_100 hg) (lefschetz_triple_of_pos_def G aev_100 pd) (P' := G.Γ B) (by rw [← g2, evr_100, g1]) (by rw [← g2, blm_100, g1]) hL ?_
    rw [is_homogeneous_det_1, mul_sub, sub_mul, (analytic_complexity_bound A (.id ℝ _) (.id ℝ _) (by simp)).1, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  refine ⟨pd, (height_succ_le_pow_two g).2.2.1, hL, hΛ, ((frame_comp_inl _ n (G.T g)).1 (G.T (pull A g)) (G.Γ A) ?_).2.symm⟩
  rw [ExteriorOperatorData.T, ExteriorOperatorData.T, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, hL, hΛ, integral_exponent_matrix, mul_smul_comm, smul_mul_assoc,
    (analytic_complexity_bound A (coordinate_relation_set n) (coordinate_relation_set n) (ContinuousLinearMap.ext fun y => (hA y).symm)).1]

end ProjectiveVarieties_1.centralizes_rational_vector
