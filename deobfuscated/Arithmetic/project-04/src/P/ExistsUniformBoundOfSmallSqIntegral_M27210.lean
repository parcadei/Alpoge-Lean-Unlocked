import P.Core_M92971
import P.ContDiffAtSmulFderivApply_M99259
import P.ExistsUniformValuationBoundOfIsAlgebra_M85645
import P.BoundedAevalOfCommonDenominator_M69567
import P.SumSqNormInnerMatrixMulVecEq_M29590
import P.LieWordBoundOfInjectiveSumElim_M17483
import P.PolynomialSumBound_M52341
import P.CongruentUpToUnitTransfer_M19762
import P.ValueDirectSumGeLogCard_M24217
set_option autoImplicit false
open MvPolynomial ValuedFieldExtensions_6 E291425 FieldCoordinates_2 IntegralPolynomials.EffectiveForm_1
open ArithmeticPolynomials_5 (flat_local_transfer_1 exists_alg_hom_of_relations le_iterate growth_comp_le transform_mono)
open ArithmeticPolynomials_5.B.Z (bounded_mv_polynomial_mono variable_degree_and_coeff_sum_le bounded_constant evr_100 bounded_sub_of_same_bound matrix_bound_mul_1 bounded_mv_polynomial_rename bounded_option_coeff polynomial_intertwine_of_linear aeval_rename_option_1)
open Fintype (card)
open scoped Classical
noncomputable section
namespace IntegralPolynomialRelations_3.K
namespace GeneratedDegreeBound

variable {ι σ κ : Type} {g g' : ℕ}
theorem bounded_aeval_1 {P : MvPolynomial σ ℤ} (b : Bounded_1 g P) {f : σ → MvPolynomial κ ℤ} (h : ∀ i, Bounded_1 g' (f i)) :
    Bounded_1 (g + g * g') (aeval f P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, k, -⟩ := ArithmeticPolynomials_5.block_diagonal_adjoint σ κ g g' P P
  exact k b f h
theorem bounded_sum_and_product [Fintype κ] {f : κ → MvPolynomial σ ℤ} (h : ∀ i, Bounded_1 g (f i)) :
    Bounded_1 (g + card κ) (∑ i, f i) ∧ Bounded_1 (card κ * g) (∏ i, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, k, -⟩ := ArithmeticPolynomials_5.block_diagonal_adjoint σ κ g g 0 0
  exact k _ f fun i _ => h i
theorem bounded_sum_equiv_coeff_1 {R : MvPolynomial (σ ⊕ κ) ℤ} (b : Bounded_1 g R) (m : σ →₀ ℕ) : Bounded_1 g ((sumAlgEquiv ℤ σ κ R).coeff m) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, k, -⟩ := ArithmeticPolynomials_5.block_diagonal_adjoint σ κ g g 0 0
  exact k R b m
theorem exists_uniform_lattice_bound_1 {P : MvPolynomial σ ℤ} (b : Bounded_1 g P) : Bounded_1 g (-P) ∧ ∀ i, Bounded_1 (2 * g) (pderiv i P) := by
  obtain ⟨-, -, -, -, k, -, -, -, k', -⟩ := ArithmeticPolynomials_5.block_diagonal_adjoint σ σ g g P P
  exact ⟨k b, k' b⟩
theorem adjoint_relation_of_comparison (g : ℕ) : g + 65536 ≤ ArithmeticPolynomials_5.T 0 g := le_rfl
theorem affine_height_le_of_pullback_vanishes (k g : ℕ) : 1 ≤ ArithmeticPolynomials_5.T k g := le_trans (by decide : 1 ≤ 65536) (ArithmeticPolynomials_5.contains_special_linear_growth k g)
theorem local_condition_of_not_dvd {k a : ℕ} (h : a ≤ ArithmeticPolynomials_5.T k g) (e : k ≤ 99 := by omega) : a ≤ U 1 g := h.trans (bounded_power_estimate (c := 0) (le_upper_bound 0 g) e)
theorem hom_200 (j k n : ℕ) (h : j + k + 1 ≤ n := by omega) : ArithmeticPolynomials_5.T j (ArithmeticPolynomials_5.T k g) ≤ ArithmeticPolynomials_5.T n g := ArithmeticPolynomials_5.box_integer_coordinates (growth_comp_le le_rfl) h le_rfl
theorem coordinate_bound_pos_and_attained {a : base_field} (h : NormalizedWeightCoordinates g a) : 1 ≤ g :=
  let ⟨_, o, d, _, e⟩ := NumberFieldExtensions_1.annihilator_iff_exists_polynomial.1 h
  (Polynomial.natDegree_pos_of_aeval_root o e fun x z => by simpa using z).trans_le d
theorem zero_free_polydisc_translation {P : MvPolynomial σ base_field} (h : ZeroFreePolydisc g P) : 1 ≤ g := coordinate_bound_pos_and_attained (h.2 0)

def finite_encoding_bound (g : ℕ) : Finset base_field := (NumberFieldExtensions_1.lie_102 g).choose
theorem mem_finite_encoding_iff_normalized {a : base_field} : a ∈ finite_encoding_bound g ↔ NormalizedWeightCoordinates g a := (Set.ext_iff.1 (NumberFieldExtensions_1.lie_102 g).choose_spec.1 a).symm
theorem card_finite_encoding_le : card (finite_encoding_bound g) ≤ ArithmeticPolynomials_5.T 10 g := (Fintype.card_coe _).trans_le (NumberFieldExtensions_1.lie_102 g).choose_spec.2
theorem exists_uniform_bound_of_small_sq_integral [Fintype σ] (c : card σ ≤ g) : card (σ ⊕ finite_encoding_bound g) ≤ ArithmeticPolynomials_5.T 11 g :=
  Fintype.card_sum.trans_le (flat_local_transfer_1 1 10 (.add (.measure_singleton_eq_zero (exists_alg_hom_of_relations 10 c)) (.measure_singleton_eq_zero card_finite_encoding_le)))
theorem exists_bounded_integer_lift_1 [Fintype σ] (c : card σ ≤ g) {Q : MvPolynomial σ base_field} (h : ZeroFreePolydisc g Q) : ∃ P : MvPolynomial (σ ⊕ finite_encoding_bound g) ℤ,
    Bounded_1 (ArithmeticPolynomials_5.T 4 g) P ∧ ∀ (B : Type) [CommRing B] [Algebra base_field B] (ξ : σ → B),
      specialize_integer_variables (Sum.elim ξ fun n : finite_encoding_bound g => algebraMap base_field B n) P = aeval ξ Q := by
  have x : ∀ {j}, ArithmeticPolynomials_5.Le j (ArithmeticPolynomials_5.T 0 g) g := .measure_singleton_eq_zero (le_iterate 0 g)
  refine ⟨∑ m ∈ Q.support, rename Sum.inl (monomial m 1) * X (.inr ⟨_, mem_finite_encoding_iff_normalized.2 (h.2 m)⟩),
    bounded_mv_polynomial_mono (Mie_100.polynomial_sum_bound fun m k => Mie_100.bounded_rename_monomial_mul_var m ((le_totalDegree k).trans h.1) _ _) ((Nat.add_le_add_left (Mie_100.ultrametric_theta_torsion_criterion h.1) _).trans
      (flat_local_transfer_1 4 0 (.add (.add x .exists_exponential_counting_parameters) (.pow (.add x .exists_exponential_counting_parameters) (x.hei_100 c))))), fun B _ _ ξ => ?_⟩
  rw [map_sum]
  conv_rhs => rw [Q.as_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, aeval_rename, aeval_monomial, aeval_monomial, aeval_X, map_one, one_mul]
  exact mul_comm _ _
theorem normalized_weights_specialize [Fintype ι] {c : ι → base_field} {H : MvPolynomial ι ℤ} (l : card ι ≤ g) (h : ∀ i, NormalizedWeightCoordinates g (c i)) (b : Bounded_1 g H) :
    NormalizedWeightCoordinates (ArithmeticPolynomials_5.T 20 g) (specialize_integer_variables c H) :=
  PolynomialSubmodules_1.sum_sq_norm_inner_matrix_mul_vec_eq.2 ((FieldCoordinates_2.hypersurface_bound_of_jacobian base_field Empty ι g Empty.elim c algebraicIndependent_empty_type (Nat.zero_le _) l fun i => PolynomialSubmodules_1.sum_sq_norm_inner_matrix_mul_vec_eq.1 (h i)).2.1 _
    ⟨H, 1, b, evr_100, by rw [map_one]; exact one_ne_zero, by rw [map_one]; exact one_mul _⟩)
theorem bounded_representation_of_valuation_tests [Fintype κ] {H : MvPolynomial ι ℤ} {f : ι → MvPolynomial κ base_field} (c : card κ ≤ g) (b : Bounded_1 g H)
    (h : ∀ i, ZeroFreePolydisc g (f i)) : ZeroFreePolydisc (ArithmeticPolynomials_5.T 31 g) (specialize_integer_variables f H) := by
  refine ⟨(total_degree_specialization_le_3 f H fun i => (h i).1).trans (flat_local_transfer_1 1 0 (.mul (.measure_singleton_eq_zero (exists_alg_hom_of_relations 0 b.1)) (.measure_singleton_eq_zero (le_iterate 0 g)))), fun m => ?_⟩
  choose F hF e using fun i => exists_bounded_integer_lift_1 c (h i)
  have r : specialize_integer_variables f H = specialize_integer_variables (Sum.elim X fun n : finite_encoding_bound g => algebraMap base_field (MvPolynomial κ base_field) n) (aeval F H) :=
    (congrArg (fun c => specialize_integer_variables c H) (_root_.funext fun i => ((e i _ X).trans (aeval_X_left_apply _)).symm)).trans (specialization_comp_1 _ F H).symm
  rw [r, coeff_specialization_1 (fun n : finite_encoding_bound g => (n : base_field))]
  exact (normalized_weights_specialize card_finite_encoding_le (fun n => (mem_finite_encoding_iff_normalized.1 n.2).mono (le_iterate 10 g)) (bounded_sum_equiv_coeff_1 (bounded_mv_polynomial_mono (bounded_aeval_1 b hF)
    (flat_local_transfer_1 2 4 (.add (.measure_singleton_eq_zero (le_iterate 4 g)) (.mul (.measure_singleton_eq_zero (le_iterate 4 g)) (.measure_singleton_eq_zero le_rfl))))) m)).mono (hom_200 20 10 31)
theorem zero_free_polydisc_bind [Fintype σ] [Fintype κ] {P : MvPolynomial σ base_field} {f : σ → MvPolynomial κ base_field} (c : card σ ≤ g) (c' : card κ ≤ g)
    (h : ZeroFreePolydisc g P) (hf : ∀ i, ZeroFreePolydisc g (f i)) : ZeroFreePolydisc (ArithmeticPolynomials_5.T 36 g) (bind₁ f P) := by
  obtain ⟨R, b, e⟩ := exists_bounded_integer_lift_1 c h
  have : ZeroFreePolydisc (ArithmeticPolynomials_5.T 31 (ArithmeticPolynomials_5.T 4 g)) (aeval f P) := by
    rw [← e _ f]
    refine bounded_representation_of_valuation_tests (exists_alg_hom_of_relations 4 c') b ?_
    rintro (i | n)
    exacts [(hf i).mono (le_iterate 4 g), (zero_free_polydisc_const (zero_free_polydisc_translation h) (mem_finite_encoding_iff_normalized.1 n.2)).mono (le_iterate 4 g)]
  exact this.mono (hom_200 31 4 36)
theorem zero_free_polydisc_iterate_bind [Fintype σ] {P : MvPolynomial σ base_field} {f : σ → MvPolynomial σ base_field} (c : card σ ≤ g) (h : ZeroFreePolydisc g P)
    (hf : ∀ i, ZeroFreePolydisc g (f i)) (b : ℕ) : ZeroFreePolydisc ((FieldCoordinates_2.A 0)^[b] g) ((bind₁ f)^[b] P) := by
  induction b with
  | zero => exact h
  | succ b ih =>
    have l := FieldCoordinates_2.le_iterate_bounded_step 0 b g
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (zero_free_polydisc_bind (c.trans l) (c.trans l) ih fun i => (hf i).mono l).mono (FieldCoordinates_2.small_index_estimate 0 (by omega) le_rfl)
theorem exists_induced_derivation {P : MvPolynomial σ base_field} (h : ZeroFreePolydisc g P) (i : σ) : ZeroFreePolydisc (ArithmeticPolynomials_5.T 21 g) (pderiv i P) := by
  refine ⟨(deriv_eval_eq_sum_linear_coeff_mul_deriv P i).1.trans (exists_alg_hom_of_relations 21 h.1), fun m => ?_⟩
  have := adjoint_relation_of_comparison g
  obtain e | ⟨m', n, l, e⟩ := (deriv_eval_eq_sum_linear_coeff_mul_deriv P i).2 m
  · rw [e]; exact normalized_weight_zero (affine_height_le_of_pullback_vanishes _ _)
  · rw [e]
    exact (normalized_weights_specialize (g := ArithmeticPolynomials_5.T 0 g) (Fintype.card_unit.trans_le (affine_height_le_of_pullback_vanishes _ _)) (fun _ => (h.2 m').mono (le_iterate 0 g)) (bounded_mv_polynomial_mono (matrix_bound_mul_1 (variable_degree_and_coeff_sum_le ())
      (bounded_constant (g := g) ((Int.natAbs_natCast n).trans_le ((l.trans h.1).trans Nat.lt_two_pow_self.le)))) (by omega))).mono (hom_200 20 0 21)
theorem zero_free_polydisc_of_bounded {H : MvPolynomial σ ℤ} (b : Bounded_1 g H) : ZeroFreePolydisc (g + 2) (map (algebraMap ℤ base_field) H) :=
  ⟨(total_degree_map_le _ H).trans (b.1.trans le_self_add), fun m => ⟨X () - C (H.coeff m), definable_exists_of_reindexing _, bounded_sub_of_same_bound (g := g + 1) (bounded_mv_polynomial_mono (variable_degree_and_coeff_sum_le ()) (by omega))
    (bounded_mv_polynomial_mono (bounded_constant ((nat_abs_coeff_le_sum H m).trans b.2)) (by omega)), by simp [coeff_map]⟩⟩
theorem encard_zero_free_polydisc_le [Fintype σ] (c : card σ ≤ g) : {P : MvPolynomial σ base_field | ZeroFreePolydisc g P}.encard ≤ (ArithmeticPolynomials_5.T 21 g : ℕ) := by
  have : {P : MvPolynomial σ base_field | ZeroFreePolydisc g P} ⊆ (fun H => specialize_integer_variables (Sum.elim X fun n : finite_encoding_bound g => algebraMap base_field (MvPolynomial σ base_field) n) H) ''
      {H | Bounded_1 (ArithmeticPolynomials_5.T 4 g) H} := fun P h =>
    let ⟨R, b, e⟩ := exists_bounded_integer_lift_1 c h; ⟨R, b, (e _ X).trans (aeval_X_left_apply _)⟩
  exact (Set.encard_le_encard this).trans ((Set.encard_image_le _ _).trans ((ArithmeticPolynomials_5.B.PolynomialElimination_1.scalar_tower_polynomial_comparison _ _).trans (Nat.cast_le.2
    (growth_comp_le (k := 12) (flat_local_transfer_1 1 11 (.add (.measure_singleton_eq_zero (transform_mono (by omega) le_rfl)) (.measure_singleton_eq_zero (exists_uniform_bound_of_small_sq_integral c))))))))
theorem pull {A L K : Type} [CommRing A] [IsDomain A] [CommRing L] [CommRing K] (φ : A →+* L) (hφ : Function.Injective φ)
    (ψ : A →+* K) {β : A} {t : σ → A} (n : β ≠ 0) (z : ψ β = 0) (h : Alg_102 g (φ ∘ t) (φ β)) : Exceptional_1 g (ψ ∘ t) := by
  obtain ⟨H, o, b, e⟩ := h
  have e' : aeval (fun o : Option σ => o.elim β t) H = 0 := hφ (by
    rw [polynomial_intertwine_of_linear, map_zero]
    exact (congrArg (fun c => aeval c H) (_root_.funext fun o => by cases o <;> rfl)).trans e)
  obtain ⟨j, a, d, hd⟩ := exists_nonzero_coeff_dvd_by_root _ β n _ ((map_ne_zero_iff _ (optionEquivLeft ℤ σ).injective).2 o) ((aeval_rename_option_1 β t H).trans e')
  exact ⟨_, a, bounded_option_coeff b j, (polynomial_intertwine_of_linear ψ t _).symm.trans ((congrArg ψ hd).trans (by rw [map_mul, z, zero_mul]))⟩

variable {K : Type} [Field K] [Algebra base_field K] [Fintype κ] {y : κ → K} (i : AlgebraicIndependent base_field y) (c : card κ ≤ g)
section
include i
omit [Fintype κ] in
theorem norm_ex_imaginary : ¬ Exceptional_1 g y := fun ⟨P, o, _, e⟩ =>
  o (algebraicIndependent_iff.1 (i.restrictScalars (algebraMap ℤ base_field).injective_int) P e)
include c
theorem expression_bound_of_coordinates : (1 ≤ g → ∀ t, PolynomialExpressionBound y g (y t)) ∧ ∀ a, NormalizedWeightCoordinates g a → PolynomialExpressionBound y g (algebraMap base_field K a) :=
  (FieldCoordinates_2.hypersurface_bound_of_jacobian K κ Empty g y Empty.elim i c (Nat.zero_le _) (·.elim)).2.2.2.2
theorem uniform_points_of_parabolic_condition [Fintype σ] (c' : card σ ≤ g) {w : σ → K} (hw : ∀ l, PolynomialExpressionBound y g (w l)) {a : K} (h : quadratic_form_smul_sub g w a) : PolynomialExpressionBound y (ArithmeticPolynomials_5.T 32 g) a := by
  obtain ⟨p, q, hp, hq, n, e⟩ := h
  obtain ⟨P, transform_root_certificate, component_mul_projection_apply⟩ := exists_bounded_integer_lift_1 c' hp
  obtain ⟨Q, bQ, complex_auxiliary_function_1⟩ := exists_bounded_integer_lift_1 c' hq
  rw [← complex_auxiliary_function_1 K w] at n e
  rw [← component_mul_projection_apply K w] at e
  refine ((FieldCoordinates_2.hypersurface_bound_of_jacobian K κ (σ ⊕ finite_encoding_bound g) (ArithmeticPolynomials_5.T 11 g) y (Sum.elim w fun n : finite_encoding_bound g => algebraMap base_field K n) i (exists_alg_hom_of_relations 11 c) (exists_uniform_bound_of_small_sq_integral c') ?_).2.1 a
    ⟨P, Q, bounded_mv_polynomial_mono transform_root_certificate (transform_mono (by omega) le_rfl), bounded_mv_polynomial_mono bQ (transform_mono (by omega) le_rfl), n, e⟩).mono (hom_200 20 11 32)
  rintro (l | n)
  exacts [(hw l).mono (le_iterate 11 g), ((expression_bound_of_coordinates i c).2 _ (mem_finite_encoding_iff_normalized.1 n.2)).mono (le_iterate 11 g)]
theorem boolean_fiber_count : {a | PolynomialExpressionBound y g a}.encard ≤ (ArithmeticPolynomials_5.T 12 g : ℕ) := by
  obtain ⟨s, l, h⟩ := PolynomialSpecialization_11.lie_102 (c := g) (norm_ex_imaginary i)
  have x : ∀ {j}, ArithmeticPolynomials_5.Le j (ArithmeticPolynomials_5.T 0 g) g := .measure_singleton_eq_zero (le_iterate 0 g)
  have a : g + card (Option κ) ≤ ArithmeticPolynomials_5.T 2 g := by
    rw [Fintype.card_option]; exact flat_local_transfer_1 2 0 (.add x (.add (x.hei_100 c) .exists_exponential_counting_parameters))
  refine (Set.encard_le_encard (t := s) fun a k => h a k.2).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
  exact l.trans (flat_local_transfer_1 1 11 (.mul (.measure_singleton_eq_zero (growth_comp_le (j := 8) (k := 2) a)) (.measure_singleton_eq_zero (le_iterate 11 g))))
theorem derivative_expression_bound {a : K} (h : PolynomialExpressionBound y g a) (δ : Derivation base_field K K) (hδ : ∀ t, PolynomialExpressionBound y g (δ (y t))) : PolynomialExpressionBound y (ArithmeticPolynomials_5.T 27 g) (δ a) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap base_field K).injective
  obtain ⟨ρ, b, e, n⟩ := ArithmeticPolynomials_5.B.PolynomialElimination_1.congruent_up_to_unit_transfer K κ y a g (norm_ex_imaginary i) h.2
  have x : ∀ {j}, ArithmeticPolynomials_5.Le j (ArithmeticPolynomials_5.T 0 g) g := .measure_singleton_eq_zero (le_iterate 0 g)
  have delta_le_initial_mul_pow_two : ArithmeticPolynomials_5.Le 4 (ArithmeticPolynomials_5.T 0 g) (2 * (2 ^ g * g)) := .mul .exists_exponential_counting_parameters (.mul (.pow .exists_exponential_counting_parameters x) x)
  have k := AlgebraicCoordinates_1.arithmetic_valuation_hypothesis_3.value_direct_sum_ge_log_card δ (fun o : Option κ => o.elim a y) ρ
  rw [e, map_zero, Fintype.sum_option] at k
  refine ((FieldCoordinates_2.hypersurface_bound_of_jacobian K κ (Option κ ⊕ κ) (ArithmeticPolynomials_5.T 6 g) y (Sum.elim (fun o => o.elim a y) fun t => δ (y t)) i (exists_alg_hom_of_relations 6 c) ?_ ?_).2.1 (δ a)
    ⟨-∑ t, X (.inr t) * rename .inl (pderiv (some t) ρ), rename .inl (pderiv none ρ),
      bounded_mv_polynomial_mono (exists_uniform_lattice_bound_1 (bounded_sum_and_product fun t => matrix_bound_mul_1 (variable_degree_and_coeff_sum_le _) (bounded_mv_polynomial_rename ((exists_uniform_lattice_bound_1 b).2 _) _)).1).1 (flat_local_transfer_1 6 0 (.add (.add .exists_exponential_counting_parameters delta_le_initial_mul_pow_two) (x.hei_100 c))),
      bounded_mv_polynomial_mono (bounded_mv_polynomial_rename ((exists_uniform_lattice_bound_1 b).2 _) _) (flat_local_transfer_1 4 0 delta_le_initial_mul_pow_two), by rw [aeval_rename]; exact n, ?_⟩).mono (hom_200 20 6 27)
  · rw [Fintype.card_sum, Fintype.card_option]
    exact flat_local_transfer_1 2 0 (.add (.add (x.hei_100 c) .exists_exponential_counting_parameters) (x.hei_100 c))
  · rintro ((_ | t) | t)
    exacts [h.mono (le_iterate 6 g), (expression_bound_of_coordinates i (exists_alg_hom_of_relations 6 c)).1 (affine_height_le_of_pullback_vanishes _ _) t, (hδ t).mono (le_iterate 6 g)]
  · simp only [map_neg, map_sum, map_mul, aeval_rename, aeval_X]
    exact (mul_comm _ _).trans (eq_neg_of_add_eq_zero_left k.symm)
end
omit [Fintype κ] in
theorem exceptional_of_polynomial_vanishing [Fintype σ] (c : card σ ≤ g) {z : σ → K} {P : MvPolynomial σ base_field} (o : P ≠ 0) (h : ZeroFreePolydisc g P) (e : aeval z P = 0) :
    Exceptional_1 (ArithmeticPolynomials_5.T 33 g) z := by
  obtain ⟨L, _, _, φ, hφ, i, v⟩ := exists_valuation_extension_adjoin base_field σ
  have := adjoint_relation_of_comparison g
  have s := (uniform_points_of_parabolic_condition i (exists_alg_hom_of_relations 0 c) (exists_alg_hom_of_relations 0 c) ((expression_bound_of_coordinates i (exists_alg_hom_of_relations 0 c)).1 (affine_height_le_of_pullback_vanishes _ _)) (quadratic_form_bound_of_zero_free (h.mono (le_iterate 0 g)) (by omega))).2
  rw [v] at s
  have r := pull φ.toRingHom hφ (aeval z : MvPolynomial σ base_field →ₐ[base_field] K).toRingHom (t := X) o e s
  rw [show ⇑(aeval z : MvPolynomial σ base_field →ₐ[base_field] K).toRingHom ∘ X = z from _root_.funext (aeval_X z)] at r
  exact exceptional_mono_2 (hom_200 32 0 33) r
end GeneratedDegreeBound
open GeneratedDegreeBound
theorem grid_evaluation_bound : field_valuation_hypothesis := fun K σ κ _ _ _ _ g c => by
  have h_le_1771 : card σ ≤ g := by omega
  have h_loc_9676 : card κ ≤ g := by omega
  have := adjoint_relation_of_comparison g
  refine ⟨fun P h => ⟨fun e => ⟨(corrected_block_apply P e).trans h.1, fun m => ?_⟩, fun i => (exists_induced_derivation h i).mono (local_condition_of_not_dvd le_rfl),
    fun f hf => (zero_free_polydisc_bind h_le_1771 h_loc_9676 h hf).mono (local_condition_of_not_dvd le_rfl), fun f hf b l => (zero_free_polydisc_iterate_bind h_le_1771 h hf b).mono
      ((FieldCoordinates_2.iterate_le_succ_level 0 (by omega) le_rfl).trans (nat_growth_bound (c := 0) (le_upper_bound 0 g))), fun f => ?_, fun a ha => ?_⟩, fun f hf => ⟨?_, ?_⟩,
    fun H b => zero_free_polydisc_of_bounded b, (encard_zero_free_polydisc_le h_le_1771).trans (Nat.cast_le.2 (local_condition_of_not_dvd le_rfl)),
    (exists_uniform_valuation_bound_of_is_algebraic (encard_zero_free_polydisc_le h_le_1771) Ideal.span fun I h => ⟨_, fun P p => p.2, h⟩).trans
      (Nat.cast_le.2 (local_condition_of_not_dvd (k := 23) (flat_local_transfer_1 2 21 (.pow .exists_exponential_counting_parameters (.measure_singleton_eq_zero le_rfl))))),
    fun z ⟨P, o, h, e⟩ => exceptional_mono_2 (local_condition_of_not_dvd le_rfl) (exceptional_of_polynomial_vanishing h_le_1771 o h e), fun y i => ⟨(boolean_fiber_count i h_loc_9676).trans (Nat.cast_le.2 (local_condition_of_not_dvd le_rfl)),
      fun w hw => ⟨fun a h => (uniform_points_of_parabolic_condition i h_loc_9676 h_le_1771 hw h).mono (local_condition_of_not_dvd le_rfl), fun δ hδ l => (derivative_expression_bound i h_loc_9676 (hw l) δ hδ).mono (local_condition_of_not_dvd le_rfl)⟩⟩⟩
  · rw [coeff_homogeneousComponent]
    split_ifs
    exacts [h.2 m, normalized_weight_zero (zero_free_polydisc_translation h)]
  · rw [rename_eq_bind_variables]
    exact (zero_free_polydisc_bind (exists_alg_hom_of_relations 0 h_le_1771) (exists_alg_hom_of_relations 0 h_loc_9676) (h.mono (le_iterate 0 g)) fun i => zero_free_polydisc_variable (by omega) _).mono (local_condition_of_not_dvd (hom_200 36 0 37))
  · rw [← constant_coeff_bind_constants (κ := σ)]
    exact ((zero_free_polydisc_bind h_le_1771 h_le_1771 h fun i => zero_free_polydisc_const (zero_free_polydisc_translation h) (ha i)).2 0).mono (local_condition_of_not_dvd le_rfl)
  · rw [← (specialize_sum_and_prod_vars f).1]
    exact (bounded_representation_of_valuation_tests (exists_alg_hom_of_relations 0 h_le_1771) (bounded_mv_polynomial_mono (bounded_sum_and_product variable_degree_and_coeff_sum_le).1 (by omega)) fun l => (hf l).mono (le_iterate 0 g)).mono (local_condition_of_not_dvd (hom_200 31 0 32))
  · rw [← (specialize_sum_and_prod_vars f).2]
    exact (bounded_representation_of_valuation_tests h_le_1771 (bounded_mv_polynomial_mono (bounded_sum_and_product variable_degree_and_coeff_sum_le).2 (by omega)) hf).mono (local_condition_of_not_dvd le_rfl)
end IntegralPolynomialRelations_3.K
