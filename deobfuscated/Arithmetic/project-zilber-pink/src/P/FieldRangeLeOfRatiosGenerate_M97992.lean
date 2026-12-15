import P.ExistsSmallKernelVector_M30844
import P.ContDiffAndPolynomialOfLinearGenerator_M90223
import P.ExistsUniformValuationBoundOfIsAlgebra_M02019
import P.ContDiffAtSmulFderivApply_M47527

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PolynomialMethods
open AckermannBounds_1 Matrix
variable {F : ℕ → ℕ} (g : GradedFractionGenerators F) {R : ℕ}
include g
theorem GradedFractionGenerators.m768693 (R : ℕ) : R ≤ F R := (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl).trans (g.le R)
theorem GradedFractionGenerators.image_mem_of_dual_frames {j : ℕ} (h : j ≤ 9 := by decide) : A j R ≤ F R := (NumberFieldPolynomials_5.level_bound_mono h).trans (g.le R)
theorem GradedFractionGenerators.homogeneous_relation_matrix (j : ℕ) (h : j ≤ 99 := by decide) : F^[j] R ≤ mem_succ_of_bounded_iteration F R := Function.monotone_iterate_of_id_le g.m768693 h R
theorem GradedFractionGenerators.exi_103 (b : ContainsSpecialLinear_1 R) : 65536 ≤ R ∧ R ≤ F R ∧ F R ≤ F (F R) ∧ F (F R) ≤ F (F (F R)) ∧ F (F (F R)) ≤ F (F (F (F R))) ∧
    F (F (F (F R))) ≤ F (F (F (F (F R)))) ∧ F (F (F (F (F R)))) ≤ F (F (F (F (F (F R))))) ∧
    F (F (F (F (F (F R))))) ≤ F (F (F (F (F (F (F R)))))) ∧ F (F (F (F (F (F (F R)))))) ≤ F (F (F (F (F (F (F (F R))))))) ∧
    F (F (F (F (F (F (F (F R))))))) ≤ mem_succ_of_bounded_iteration F R :=
  ⟨b, g.m768693 _, g.m768693 _, g.m768693 _, g.m768693 _, g.m768693 _, g.m768693 _, g.m768693 _, g.m768693 _, g.homogeneous_relation_matrix 8⟩
variable (R) {a c : ℕ}
theorem GradedFractionGenerators.mul (x : a ≤ R := by omega) (y : c ≤ R := by omega) (b : 65536 ≤ R := by omega) : a * c ≤ F R := (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter (j := 0) b x y).trans g.image_mem_of_dual_frames
theorem GradedFractionGenerators.pow (x : a ≤ R := by omega) (y : c ≤ R := by omega) (b : 65536 ≤ R := by omega) : a ^ c ≤ F R := (NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic (j := 0) b x y).trans g.image_mem_of_dual_frames
theorem GradedFractionGenerators.factorial_mem_prime_of_log_norm_bound (x : a ≤ R := by omega) (b : 65536 ≤ R := by omega) : a.factorial ≤ F R := (NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero (j := 0) b x).trans g.image_mem_of_dual_frames
omit g
variable {R} {K : Type} [Field K] {x y : K} {n : Type} [Fintype n] [DecidableEq n]
theorem is_dependent_over_set.up (h : is_dependent_over_set R x) {R' : ℕ} (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : is_dependent_over_set R' x := is_dependent_over_set_mono_1 h l
theorem M.definable_matrix_mul_eq_one (b : ContainsSpecialLinear_1 R) (h : is_dependent_over_set R x) (k : is_dependent_over_set R y) : is_dependent_over_set (A 1 R) (x * y) := is_dependent_over_set_mono_1 (dependent_mul h k (PolynomialMethods.K.P.exists_rescaled_parameter_bounds b)) (special_linear_small_rank b)
theorem M.exists_quartic_theta_relation (b : ContainsSpecialLinear_1 R) (h : is_dependent_over_set R x) (k : is_dependent_over_set R y) : is_dependent_over_set (A 1 R) (x + y) := is_dependent_over_set_mono_1 (dependent_add_1 h k (PolynomialMethods.K.P.exists_rescaled_parameter_bounds b)) (special_linear_small_rank b)
theorem M.dependent_of_int_abs_le_one (b : ContainsSpecialLinear_1 R) {c : ℤ} (h : |c| ≤ 1) : is_dependent_over_set R (c : K) := exists_int_eq_coordinate (h.trans (by exact_mod_cast PolynomialMethods.K.P.exists_rescaled_parameter_bounds b)) (PolynomialMethods.K.P.exists_rescaled_parameter_bounds b)
theorem M.invariant_tensor_determinant_identity (b : ContainsSpecialLinear_1 R) (c : Fintype.card n ≤ R) {E : Matrix n n K} (h : ∀ i j, is_dependent_over_set R (E i j)) : is_dependent_over_set (A 3 R) E.det := by
  rw [det_apply']
  have evr_100 := NumberFieldPolynomials_5.exi_138 (j := 1) b
  refine is_dependent_over_set_mono_1 (dependent_sum_of_card_le_1 (R := A 2 R) (by rw [Finset.card_univ, Fintype.card_perm]; exact NumberFieldPolynomials_5.up (NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero (j := 0) b c)) fun σ _ => ?_)
    ((special_linear_small_rank (NumberFieldPolynomials_5.exi_138 b)).trans NumberFieldPolynomials_5.iterate_bound_add.le)
  exact NumberFieldPolynomials_5.iterate_bound_add (j := 1) (k := 1) ▸ M.definable_matrix_mul_eq_one evr_100 (M.dependent_of_int_abs_le_one evr_100 (by rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]))
    (is_dependent_over_set_mono_1 (dependent_finset_prod_1 c fun i _ => h _ _) (special_linear_small_rank b))
include g
theorem GradedFractionGenerators.siegel_arithmetic_action_mul (h : is_dependent_over_set R x) (k : is_dependent_over_set R y) (b : 65536 ≤ R := by omega) : is_dependent_over_set (F R) (x * y) := is_dependent_over_set_mono_1 (M.definable_matrix_mul_eq_one b h k) g.image_mem_of_dual_frames
theorem GradedFractionGenerators.joint_dependence_bound (h : is_dependent_over_set R x) (k : is_dependent_over_set R y) (b : 65536 ≤ R := by omega) : is_dependent_over_set (F R) (x / y) := div_eq_mul_inv x y ▸ g.siegel_arithmetic_action_mul h (dependent_inv k)
theorem GradedFractionGenerators.dependent_sub (h : is_dependent_over_set R x) (k : is_dependent_over_set R y) (b : 65536 ≤ R := by omega) : is_dependent_over_set (F R) (x - y) := by
  have := M.exists_quartic_theta_relation (NumberFieldPolynomials_5.exi_138 (j := 1) b) (is_dependent_over_set_mono_1 h (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl)) (M.definable_matrix_mul_eq_one b (M.dependent_of_int_abs_le_one (c := -1) b (by simp)) k)
  rw [NumberFieldPolynomials_5.iterate_bound_add] at this
  simpa [sub_eq_add_neg] using is_dependent_over_set_mono_1 this g.image_mem_of_dual_frames
theorem GradedFractionGenerators.analytic_at_det_of_entries {E : Matrix n n K} (h : ∀ i j, is_dependent_over_set R (E i j)) (c : Fintype.card n ≤ R) (b : 65536 ≤ R := by omega) : is_dependent_over_set (F R) E.det :=
  is_dependent_over_set_mono_1 (M.invariant_tensor_determinant_identity b c h) g.image_mem_of_dual_frames
theorem GradedFractionGenerators.valuation_matrix_mul {l m : Type} {E : Matrix l n K} {E' : Matrix n m K} (h : ∀ i j, is_dependent_over_set R (E i j)) (k : ∀ i j, is_dependent_over_set R (E' i j))
    (c : Fintype.card n ≤ R) (b : 65536 ≤ R := by omega) : ∀ i j, is_dependent_over_set (F R) ((E * E') i j) := fun i j =>
  is_dependent_over_set_mono_1 (dependent_sum_of_card_le_1 (R := A 1 R) (NumberFieldPolynomials_5.polynomial_sum_range_bound c) fun _ _ => M.definable_matrix_mul_eq_one b (h _ _) (k _ _)) (((special_linear_small_rank (NumberFieldPolynomials_5.exi_138 b)).trans NumberFieldPolynomials_5.iterate_bound_add.le).trans g.image_mem_of_dual_frames)
theorem GradedFractionGenerators.inst_matrix_inverse_regularity {E E' : Matrix n n K} (h : ∀ i j, is_dependent_over_set R (E i j)) (e : E' * E = 1) (c : Fintype.card n ≤ R) (b : 65536 ≤ R := by omega) :
    ∀ i j, is_dependent_over_set (F R) (E' i j) := fun i j => by
  rw [← inv_eq_left_inv e, inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', adjugate_apply, smul_eq_mul]
  refine is_dependent_over_set_mono_1 (M.definable_matrix_mul_eq_one (NumberFieldPolynomials_5.exi_138 b) (dependent_inv (M.invariant_tensor_determinant_identity b c h)) (M.invariant_tensor_determinant_identity b c fun s t => ?_)) (NumberFieldPolynomials_5.iterate_bound_add.le.trans g.image_mem_of_dual_frames)
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [by simpa using M.dependent_of_int_abs_le_one (K := K) (c := 1) b (by simp), zero_is_dependent (PolynomialMethods.K.P.exists_rescaled_parameter_bounds b), h s t]
end PolynomialMethods

namespace PolynomialMethods.M
open finite_scale_index finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.IntegralValuations finite_scale_index.ValuationLinearAlgebra Matrix AckermannBounds_1
open integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData pairing_condition_of_abs_det_le intermediate_field_of_polynomial_hypotheses trdeg_of_independent_coordinate_polynomials filtered_action_condition admissible_real_coordinates)
variable {F : ℕ → ℕ} {S : DerivationEmbeddingInvariance} {a b R R' N : ℕ} {c : ℂ}
theorem exists_bounded_annihilator_rat {q : ℚ} (h : is_dependent_over_set R q) : is_dependent_over_set R (q : ℂ) := PolynomialMethods.K.P.dependent_map (Rat.castHom ℂ) h
theorem dependence_int_cast {K : Type} [CommRing K] {q : ℤ} (h : is_dependent_over_set R q) : is_dependent_over_set R (q : K) := PolynomialMethods.K.P.dependent_map (Int.castRingHom K) h
theorem dependent_range_iff_algebraic (h : is_dependent_over_set R c) : IsAlgebraic ℚ c :=
  let ⟨P, p⟩ := h; IsAlgebraic.extendScalars (R := ℤ) (algebraMap ℤ ℚ).injective_int ⟨P, p.1, p.2.2.2⟩
theorem algebraic_of_dependent_1 (h : is_dependent_over_set R c) : c ∈ Alg_100 := mem_algebraicClosure_iff.2 (dependent_range_iff_algebraic h)
theorem dependence_mono (h : is_dependent_over_set R c) (l : R ≤ b := by first | with_reducible exact le_rfl | omega) : c ∈ exists_germ_in_orbit b := IntermediateField.subset_adjoin _ _ (is_dependent_over_set_mono_1 h l)
theorem valuation_interval_bound (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : exists_germ_in_orbit a ≤ exists_germ_in_orbit b := IntermediateField.adjoin.mono _ _ _ fun _ h => is_dependent_over_set_mono_1 h l
instance finite_dimensional_orbit_germ (b : ℕ) : FiniteDimensional ℚ (exists_germ_in_orbit b) :=
  have := (PolynomialMethods.K.IntermediateFieldArithmetic_1.finite_dependent_elements b).to_subtype; IntermediateField.finiteDimensional_adjoin fun _ h => (dependent_range_iff_algebraic h).isIntegral
theorem fixes_orbit_of_fixes_dependent {σ : ℂ ≃+* ℂ} (h : ∀ z, is_dependent_over_set b z → σ z = z) : ∀ z ∈ exists_germ_in_orbit b, σ z = z := fun _ k =>
  (IntermediateField.adjoin_le_iff (T := (σ.toRingHom.eqLocusField (.id ℂ)).toIntermediateField σ.toRingHom.toRatAlgHom.commutes)).2 h k
theorem weight_splitting_restrict {V p} (h : WeightFiltrationSplitting (exists_germ_in_orbit b) V p) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : WeightFiltrationSplitting (exists_germ_in_orbit a) V p := fun z k => h z (valuation_interval_bound l k)
section
variable {P Q : ℕ → ValuationSubring ℂ → Prop} {ι : Sort _}
theorem valuation_prime_mono (h : Ab a P) (k : ∀ p V, p.Prime → V.valuation p < 1 → P p V → Q p V) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : Ab b Q :=
  fun p hp t V v => k p V hp v (h p hp (l.trans_lt t) V v)
theorem absolute_bound_mono (h : Ab a P) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : Ab b P := valuation_prime_mono h (fun _ _ _ _ => id) l
theorem eventual_valuation_of_forall (k : ∀ p V, P p V) : Ab b P := fun _ _ _ _ _ => k _ _
theorem valuation_property_and (h : Ab a P) (k : Ab b Q) : Ab (max a b) fun p V => P p V ∧ Q p V :=
  fun p hp t V v => ⟨h p hp (max_lt_iff.1 t).1 V v, k p hp (max_lt_iff.1 t).2 V v⟩
theorem eventual_valuation_forall_1 {P : ι → ℕ → ValuationSubring ℂ → Prop} (h : ∀ i, Ab b (P i)) : Ab b fun p V => ∀ i, P i p V :=
  fun p hp t V v i => h i p hp t V v
theorem eventual_valuation_of_ab (h : Ab b P) : eventual_valuation_property P := ⟨_, b.factorial_pos, fun p hp n => h p hp (not_le.1 (mt hp.dvd_factorial.2 n))⟩
theorem eventually_ring_hom_of_prime_condition (h : Ab b P) : subgroup_coefficient_ring b fun p v => P p v.V := fun p hp t V v _ => h p hp t V v
theorem eventually_after_finite_extension (h : Ab b P) : AnalyticParametrization b fun p v => P p v.V := fun p hp t V v _ _ => h p hp t V v
theorem eventually_prime_gt (N : ℕ) : Ab N fun p _ => N < p := fun _ _ t _ _ => t
theorem eventually_coprime_primes (h : 0 < N) : Ab N fun p _ => N.Coprime p := fun _ hp t _ _ => (Nat.coprime_of_lt_prime h.ne' t hp).symm
theorem eventually_prime_not_dvd_1 (h : 0 < N) : Ab N fun p _ => ¬ p ∣ N := fun _ _ t _ _ => Nat.not_dvd_of_pos_of_lt h t
theorem algebraic_eventually_mem_valuation_ring (h : is_dependent_over_set b c) : Ab b fun _ V => c ∈ V := (PolynomialMethods.K.box_parametrization_principle.arithmetic_valuation_condition_holds b c h).2.2.2.2.2.1
theorem valuation_eq_one_of_dependent (h : is_dependent_over_set b c) (z : c ≠ 0) : Ab b fun _ V => V.valuation c = 1 := valuation_prime_mono (valuation_property_and (algebraic_eventually_mem_valuation_ring h) (algebraic_eventually_mem_valuation_ring (dependent_inv h))) fun _ V _ _ k =>
  (dist_le_of_observable_family_close.T.is_unit_at_iff_valuation_eq_one V k.1).2 fun l => ((dist_le_of_observable_family_close.T.norm_lt_one_iff_mem_of_fraction V).1 l).elim z fun n => n k.2
theorem eventually_mem_of_pos (g : GradedFractionGenerators F) (R n : ℕ) (h : 0 < N) (x : n ≤ R := by omega) (y : N ≤ R := by omega) (B : 65536 ≤ R := by omega) :
    Ab (F R) fun p _ => N ∈ filtered_action_condition n p := fun p _ t _ _ => ⟨h, fun l hl d => by
  have := Fact.mk hl
  have lR := (Nat.le_of_dvd h d).trans y
  refine Nat.not_dvd_of_pos_of_lt (Nat.mul_pos hl.pos Nat.card_pos) (lt_of_le_of_lt ?_ t)
  have : Nat.card (GL (Fin n) (ZMod l)) ≤ (l ^ n) ^ n := (Nat.card_le_card_of_injective _ Units.val_injective).trans_eq (by
    simp [Matrix])
  exact (NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter (j := 2) B (NumberFieldPolynomials_5.polynomial_sum_range_bound lR) (this.trans (NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic B (NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic (j := 0) B lR x) (NumberFieldPolynomials_5.polynomial_sum_range_bound x)))).trans g.image_mem_of_dual_frames⟩
end
section
variable {P Q : ∀ p, PadicComplexValuation p → Prop} {ι : Sort _}
theorem eventually_ring_hom_mono_1 (h : subgroup_coefficient_ring a P) (k : ∀ p v, p.Prime → P p v → Q p v) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : subgroup_coefficient_ring b Q :=
  fun p hp t V v w => k p _ hp (h p hp (l.trans_lt t) V v w)
theorem aeval_mul_vec_transform (h : subgroup_coefficient_ring a P) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : subgroup_coefficient_ring b P := eventually_ring_hom_mono_1 h (fun _ _ _ => id) l
theorem valuation_condition_and (h : subgroup_coefficient_ring a P) (k : subgroup_coefficient_ring b Q) : subgroup_coefficient_ring (max a b) fun p v => P p v ∧ Q p v :=
  fun p hp t V v w => ⟨h p hp (max_lt_iff.1 t).1 V v w, k p hp (max_lt_iff.1 t).2 V v w⟩
theorem eventually_ring_hom_forall {P : ι → ∀ p, PadicComplexValuation p → Prop} (h : ∀ i, subgroup_coefficient_ring b (P i)) : subgroup_coefficient_ring b fun p v => ∀ i, P i p v := fun p hp t V v w i => h i p hp t V v w
theorem analytic_parametrization_of_finite_data (h : subgroup_coefficient_ring b P) : AnalyticParametrization b P := fun p hp t V v w _ => h p hp t V v w
theorem analytic_parametrization_of_fin_condition (h : subgroup_coefficient_ring b P) : AnalyticParametrization b P := analytic_parametrization_of_finite_data h
theorem subgroup_coefficients_at_large_prime (h : subgroup_coefficient_ring b P) {p} (hp : p.Prime) (v : PadicComplexValuation p) (l : b < p := by omega) : P p v := h p hp l v.V v.lt v.lt
theorem holds_after_finite_extension_mono (h : AnalyticParametrization a P) (k : ∀ p v, p.Prime → P p v → Q p v) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : AnalyticParametrization b Q :=
  eventually_ring_hom_mono_1 h (fun p v hp x s => k p v hp (x (weight_splitting_restrict s l))) l
theorem analytic_parametrization_mono_1 (h : AnalyticParametrization a P) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : AnalyticParametrization b P := holds_after_finite_extension_mono h (fun _ _ _ => id) l
theorem analytic_parametrization_mono (h : AnalyticParametrization a P) (k : ∀ p v, p.Prime → b < p → P p v → Q p v) (l : a ≤ b := by first | with_reducible exact le_rfl | omega) : AnalyticParametrization b Q :=
  fun p hp t V v w s => k p _ hp t (analytic_parametrization_mono_1 h l p hp t V v w s)
theorem analytic_parametrization_and (h : AnalyticParametrization a P) (k : AnalyticParametrization b Q) : AnalyticParametrization (max a b) fun p v => P p v ∧ Q p v :=
  fun p hp t V v w s => ⟨analytic_parametrization_mono_1 h (le_max_left a b) p hp t V v w s, analytic_parametrization_mono_1 k (le_max_right a b) p hp t V v w s⟩
theorem finite_extension_of_finite_family {P : ι → ∀ p, PadicComplexValuation p → Prop} (h : ∀ i, AnalyticParametrization b (P i)) : AnalyticParametrization b fun p v => ∀ i, P i p v := fun p hp t V v w s i => h i p hp t V v w s
theorem weight_splitting_after_extension (b : ℕ) : AnalyticParametrization b fun p v => WeightFiltrationSplitting (exists_germ_in_orbit b) v.V p := fun _ _ _ _ _ _ s => s
theorem subgroup_coefficients_large_primes (N : ℕ) : subgroup_coefficient_ring N fun p _ => N < p := eventually_ring_hom_of_prime_condition (eventually_prime_gt N)
theorem analytic_parametrization_large_primes (N : ℕ) : AnalyticParametrization N fun p _ => N < p := eventually_after_finite_extension (eventually_prime_gt N)
theorem coefficient_ring_away_from_three : subgroup_coefficient_ring 3 fun p _ => p ≠ 3 := fun _ _ t _ _ _ => t.ne'
theorem coprime_subgroup_coefficient_ring (h : 0 < N) : subgroup_coefficient_ring N fun p _ => N.Coprime p := eventually_ring_hom_of_prime_condition (eventually_coprime_primes h)
theorem analytic_parametrization_not_dvd (h : 0 < N) : AnalyticParametrization N fun p _ => ¬ p ∣ N := eventually_after_finite_extension (eventually_prime_not_dvd_1 h)
theorem eventually_mem_of_is_algebraic (h : is_dependent_over_set b c) : subgroup_coefficient_ring b fun _ v => c ∈ v.V := eventually_ring_hom_of_prime_condition (algebraic_eventually_mem_valuation_ring h)
theorem eventually_valuation_eq_one_1 (h : is_dependent_over_set b c) (z : c ≠ 0) : AnalyticParametrization b fun _ v => v.V.valuation c = 1 := eventually_after_finite_extension (valuation_eq_one_of_dependent h z)
theorem eventually_ring_hom_of_subalgebra {l m : Type} {E : Matrix l m ℂ} (h : ∀ i j, is_dependent_over_set b (E i j)) : subgroup_coefficient_ring b fun _ v => analytic_index_list_1.PeriodGrowthBounds.LabelledRowArray v.V.toSubring E :=
  eventually_ring_hom_forall fun i => eventually_ring_hom_forall fun j => eventually_mem_of_is_algebraic (h i j)
theorem eventually_powers_mem_filtration (g : GradedFractionGenerators F) (R n : ℕ) (h : 0 < N) (x : n ≤ R := by omega) (y : N ≤ R := by omega) (B : 65536 ≤ R := by omega) :
    AnalyticParametrization (F R) fun p _ => ∀ j, N ^ j ∈ filtered_action_condition n p :=
  holds_after_finite_extension_mono (eventually_after_finite_extension (eventually_mem_of_pos g R n h)) fun _ _ _ k j => ⟨pow_pos h j, fun l t d => k.2 l t (t.dvd_of_dvd_pow d)⟩
theorem parametrization_local_height_condition.ex (coordinate_bound_of_growth : parametrization_local_height_condition F) (h : AnalyticParametrization a P) (R : ℕ) (l : a ≤ R := by omega) (B : 65536 ≤ R := by omega) :
    ∃ (r : ℕ) (w : PadicComplexValuation r), r.Prime ∧ R < r ∧ r ≤ F R ∧ P r w :=
  let ⟨r, w, hr, x, y, s⟩ := (coordinate_bound_of_growth R B).2; ⟨r, w, hr, x, y, analytic_parametrization_mono_1 h l r hr x w.V w.lt w.lt s⟩
theorem parametrization_local_height_condition.projection_sum_smul_eq_self (coordinate_bound_of_growth : parametrization_local_height_condition F) (R : ℕ) (B : 65536 ≤ R := by omega) :
    subgroup_coefficient_ring (F R) fun p v => ∀ σ, section_coordinate_condition v.V 1 σ ∨ (WeightFiltrationSplitting (exists_germ_in_orbit R) v.V p ∧ section_coordinate_condition v.V p σ) → ∀ a ∈ exists_germ_in_orbit R, σ a = a := eventually_ring_hom_mono_1 (coordinate_bound_of_growth R B).1 fun _ _ _ k => k.2
theorem parametrization_local_height_condition.sum_mul_vec_smul (coordinate_bound_of_growth : parametrization_local_height_condition F) (R : ℕ) (B : 65536 ≤ R := by omega) : AnalyticParametrization (max R (F R)) fun _ v => ∀ c ∈ exists_germ_in_orbit R, c ∈ v.V → c ∈ analytic_index_list_1.PeriodGrowthBounds.HermitianLieRepresentation v :=
  holds_after_finite_extension_mono (analytic_parametrization_and (weight_splitting_after_extension R) (analytic_parametrization_of_finite_data (coordinate_bound_of_growth R B).1)) fun p v hp k c h i =>
    let ⟨z, e⟩ := extended_lie_algebra.spanning_family_vanishing_criterion.exists_integer_of_frobenius_congruent hp v.lt i (k.1 c h i)
    ⟨z, _, k.2.1 _ (sub_mem h (intCast_mem _ z)) e, by rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hp.ne_zero), add_sub_cancel]⟩
theorem parametrization_local_height_condition.algebraic_mem_after_finite_extension (coordinate_bound_of_growth : parametrization_local_height_condition F) (h : is_dependent_over_set R c) (B : 65536 ≤ R := by omega) : AnalyticParametrization (max R (F R)) fun _ v => c ∈ analytic_index_list_1.PeriodGrowthBounds.HermitianLieRepresentation v :=
  holds_after_finite_extension_mono (analytic_parametrization_and (coordinate_bound_of_growth.sum_mul_vec_smul R) (analytic_parametrization_of_finite_data (eventually_mem_of_is_algebraic h))) fun _ _ _ k => k.1 c (dependence_mono h) k.2
theorem admissible_action (al : even_theta_integrality F S) {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} (e : C = S.C D) (s : HeightGrowthBounds D R) :
    subgroup_coefficient_ring (F R) fun _ v => ∀ d α y, WeightedPullbackData D D d α → admissible_real_coordinates v C y → admissible_real_coordinates v C (trdeg_of_independent_coordinate_polynomials α y) := e ▸ eventually_ring_hom_mono_1 (al D D R s s) fun _ _ _ k => k.2.1
end

variable {D D' : IsHypersurfacePresentation} {T : CompatibleLevelOperators} {m : T.PadicComplexRealization} {o : ProjectiveRealization T D} {C : D.LevelIndexedCoordinateFamily} {M r : ℕ} {y : complex_coordinate_condition D.n ℝ} {𝔱 : RootCorootAxioms D.n} {x : T.X} {f : T.R}
theorem projective_field_condition_mono_1 {n} {L : IntegralLieBracket n} (h : projective_point_field_condition L R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : projective_point_field_condition L R' :=
  ⟨h.1.trans l, fun i j k => (h.2 i j k).trans (Int.ofNat_le.2 l)⟩
theorem weight_condition_mono {K α : Type} [Field K] [WeightedAutomorphyFactor K α] {z : α} (h : dependent_automorphy_entries K R z) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : dependent_automorphy_entries K R' z := fun j => is_dependent_over_set_mono_1 (h j) l
theorem sq_le_sq_add_error {σ τ : Type} {α : Matrix σ τ ℚ} (h : IteratedIdealBounds R α) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : IteratedIdealBounds R' α := fun i j => is_dependent_over_set_mono_1 (h i j) l
theorem height_growth_bounds_mono_1 (h : HeightGrowthBounds D R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : HeightGrowthBounds D R' := ⟨h.1.trans l, projective_field_condition_mono_1 h.2.1 l, weight_condition_mono h.2.2 l⟩
theorem arithmetic_family_of_stabilizer_bounds (h : Ari_100 M R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : Ari_100 M R' := ⟨h.1, h.2.1, h.2.2.trans l⟩
theorem arithmetic_family_of_base (h : 65536 ≤ R := by omega) : Ari_100 3 R := ⟨three_pos, dvd_rfl, by omega⟩
theorem finite_index_span_mono {n} {U : RootCorootAxioms n} (h : fib_100.finite_index_span_condition U R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : fib_100.finite_index_span_condition U R' :=
  h.trans (Submodule.span_mono fun _ ⟨u, z, e, k⟩ => ⟨u, z, e, fun i => (k i).trans (Int.ofNat_le.2 l)⟩)
theorem TorsionUniformization_1.up (h : TorsionUniformization_1 D y 𝔱 R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : TorsionUniformization_1 D y 𝔱 R' := ⟨height_growth_bounds_mono_1 h.1 l, h.2.1, weight_condition_mono h.2.2.1 l, finite_index_span_mono h.2.2.2 l⟩
theorem RationalSymplecticTransport.up {ρ : IntegralValuations.ArithmeticProjectorData D 𝔱} (h : RationalSymplecticTransport ρ R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : RationalSymplecticTransport ρ R' :=
  ⟨h.1, finite_index_span_mono h.2.1 l, fun i => weight_condition_mono (h.2.2.1 i) l, sq_le_sq_add_error h.2.2.2 l⟩
theorem RationalSymplecticTransport.definable_vector_combination {ρ : IntegralValuations.ArithmeticProjectorData D 𝔱} (h : RationalSymplecticTransport ρ R) (s : HeightGrowthBounds D R) : TorsionUniformization_1 D D.y₀ 𝔱 R := ⟨s, h.1.1, s.2.2, h.2.1⟩
theorem GermExpressionBound.up (h : GermExpressionBound m R f) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : GermExpressionBound m R' f := h.imp fun _ k => ⟨closed_projective_embedding_mono k.1 l, k.2⟩
theorem lowering_eq_inv_smul_raising.up (h : lowering_eq_inv_smul_raising m R f) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : lowering_eq_inv_smul_raising m R' f := h.imp fun _ k => ⟨k.1, k.2.1.trans l, fun i => (k.2.2.1 i).up l, k.2.2.2⟩
theorem integer_exponent_data.up (h : integer_exponent_data m R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : integer_exponent_data m R' :=
  ⟨h.1.trans l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l, h.2.2.2.2.1.trans l, PolynomialMethods.K.P.expression_bound_condition_mono h.2.2.2.2.2 l⟩
theorem entrywise_finite_place_sum.up (h : entrywise_finite_place_sum m R) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : entrywise_finite_place_sum m R' := ⟨h.1.up l, fun I => (h.2 I).up l⟩
theorem sequence_index_bound.up (h : sequence_index_bound m R x) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : sequence_index_bound m R' x := weight_condition_mono h l
theorem IndependentResidueFamily.up {m' : T.PadicComplexRealization} {γ} (h : IndependentResidueFamily m R m' γ) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : IndependentResidueFamily m R' m' γ := fun j => (h j).up l
theorem iterated_ratio_closure.up {T₀ : CompatibleLevelOperators} {m₀ : T₀.PadicComplexRealization} {L} (h : iterated_ratio_closure m R m₀ L) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : iterated_ratio_closure m R' m₀ L := ⟨h.1.trans l, fun a i => (h.2 a i).up l⟩
theorem GeneratedFunctionAlgebra.up {α} {C : D'.LevelIndexedCoordinateFamily} (h : GeneratedFunctionAlgebra R o α C M m) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : GeneratedFunctionAlgebra R' o α C M m :=
  ⟨⟨height_growth_bounds_mono_1 h.sz.1 l, height_growth_bounds_mono_1 h.sz.2.1 l, arithmetic_family_of_stabilizer_bounds h.sz.2.2.1 l, h.sz.2.2.2.1.up l, h.sz.2.2.2.2⟩, h.is,
    fun σ y y' u k => h.compatible_correspondences_of_level σ y y' u fun z t => k z (valuation_interval_bound l t)⟩
theorem Z.up (h : Z S R o C M m) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : Z S R' o C M m := ⟨h.toGeneratedFunctionAlgebra.up l, h.eq⟩
theorem Z.sd (h : Z S R o C M m) : HeightGrowthBounds D R := h.sz.1
theorem Z.arithmetic_function_family_of_intertwining (h : Z S R o C M m) : Ari_100 M R := h.sz.2.2.1
theorem Z.lie_comparison_of_root_relations (h : Z S R o C M m) : entrywise_finite_place_sum m R := h.sz.2.2.2.1
theorem Z.split_frame_polynomial_bound (h : Z S R o C M m) : GeneratedFunctionAlgebra R o 1 (S.C D) M m := h.eq ▸ h.toGeneratedFunctionAlgebra
theorem Z.padic_complex_valuation_partial_deriv (h : Z S R o C M m) : 0 < M ∧ 3 ∣ M ∧ Is o 1 C M m ∧ M ≤ R ∧ D.n ≤ R := ⟨h.arithmetic_function_family_of_intertwining.1, h.arithmetic_function_family_of_intertwining.2.1, h.is, h.arithmetic_function_family_of_intertwining.2.2, h.sd.2.1.1⟩
theorem plane_map_condition.up (h : plane_map_condition R C y 𝔱) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : plane_map_condition R' C y 𝔱 := ⟨⟨aeval_mul_vec_transform h.1.1 l, analytic_parametrization_mono_1 h.1.2 l⟩, analytic_parametrization_mono_1 h.2 l⟩
theorem subalgebra_compatibility.up (h : subalgebra_compatibility R y o m M r) (l : R ≤ R' := by first | with_reducible exact le_rfl | omega) : subalgebra_compatibility R' y o m M r := analytic_parametrization_mono_1 h l
theorem sequence_index_bound.exists_bounded_projective_scaling (h : sequence_index_bound m R x) (i : m.κ) : is_dependent_over_set R (T.ev x (m.z i)) := h (i, ())
theorem sequence_index_bound.reindex_bounded_family (h : ∀ i, is_dependent_over_set R (T.ev x (m.z i))) : sequence_index_bound m R x := fun j => h j.1
theorem sequence_index_bound.exists_intermediate_field_with_indep_generators (h : sequence_index_bound m R x) : m.cartier_image_condition Alg_100 x := fun i => algebraic_of_dependent_1 (h.exists_bounded_projective_scaling i)
theorem sequence_index_bound.analytic_growth_bound_of_local_estimates (h : sequence_index_bound m R x) (l : R ≤ b := by first | with_reducible exact le_rfl | omega) : m.cartier_image_condition (exists_germ_in_orbit b) x := fun i => dependence_mono (h.exists_bounded_projective_scaling i) l
theorem sequence_index_bound.field_range_le_of_ratios_generate (h : sequence_index_bound m R x) : Ab R fun _ V => m.WittCoordinateLift V x := by
  obtain ⟨c, hc, n⟩ := ((m.homogeneous_system_of_integral_extension _).1 ⟨x, rfl⟩).1
  refine fun p hp t V v => ⟨fun i => algebraic_eventually_mem_valuation_ring (h.exists_bounded_projective_scaling i) p hp t V v, c, hc, ?_⟩
  simp only [PadicComplexRealization.compare_compatible_matrix_images, Finsupp.prod, map_prod, map_pow]
  exact Finset.prod_eq_one fun i q => by rw [valuation_eq_one_of_dependent (h.exists_bounded_projective_scaling i) (n i q) p hp t V v, one_pow]
theorem analytic_integrality_condition.exists_ring_maps_with_nilpotent_images (differential_system_pairing : analytic_integrality_condition F S) (e : C = S.C D) (s : HeightGrowthBounds D R) (l : Ari_100 M R) : ∃ (T : CompatibleLevelOperators) (o : ProjectiveRealization T D) (m : T.PadicComplexRealization), Z S (F R) o C M m :=
  let ⟨T, o, m, z, _⟩ := differential_system_pairing D M R s l; ⟨T, o, m, e ▸ z⟩
theorem parametrization_local_field_condition.at (trace_mul_nilpotent_eq_zero : parametrization_local_field_condition F S) (e : C = S.C D) (s : HeightGrowthBounds D R) (l : Ari_100 M R) (cm : D.complex_matrix_function_condition y) (k : dependent_automorphy_entries ℝ R y) (σ : ℂ ≃+* ℂ)
    (h : ∀ a ∈ exists_germ_in_orbit (F R), σ a = a) : σ (C.ζ 3) = C.ζ 3 ∧ (∃ u, C.GaloisLevelCompatibility σ y y u) ∧ ∀ u, C.GaloisLevelCompatibility σ y y u → ConjugatePeriodLattice M (u M) 1 :=
  e ▸ trace_mul_nilpotent_eq_zero D y M R s l cm k σ h
theorem factorial_clears_denominator {q : ℚ} (h : is_dependent_over_set R q) : ((R.factorial : ℚ) * q).den = 1 := by
  obtain ⟨k, e⟩ := Nat.dvd_factorial q.den_pos ((PolynomialMethods.K.box_parametrization_principle.arithmetic_valuation_condition_holds R _ (exists_bounded_annihilator_rat h)).2.2.2.2.2.2 q rfl).1
  rw [e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, ← Int.cast_natCast, ← Int.cast_mul, Rat.den_intCast]
theorem entry_bound_and_exists_pullback (g : GradedFractionGenerators F) {α d} (s : HeightGrowthBounds D R) (q : IteratedIdealBounds R α) (h : WeightedPullbackData D D d α) : WeightedPullbackData D D (F R).factorial α :=
  ⟨Nat.factorial_pos _, h.2.1, h.2.2.imp fun β k => ⟨k.1, k.2.1, k.2.2.1, fun i j => ⟨factorial_clears_denominator (is_dependent_over_set_mono_1 (q i j) (g.m768693 R)),
    factorial_clears_denominator (g.inst_matrix_inverse_regularity q k.2.1 ((Fintype.card_fin _).trans_le s.2.1.1) s.1 j i)⟩⟩⟩

end PolynomialMethods.M
