module

public import P.NonnegOfInvariantApproximation_M69628
public import P.TransformSubmoduleBot_M50951

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101.prime_power_bound_condition.PolynomialMeasure_5
open Fin_101 int_102

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

omit [DecidableEq ι] in
theorem relation_value_eq_sum (p : ℕ) (ω : ι → ℝ) (a : PolynomialElimination_2.Mat_100 dep) :
    PolynomialElimination_2.weighted_span_value p ω a = ∑ β : PolynomialElimination_2.RelationTerm dep, ω β.1.1 * (a β / (p : ℝ) ^ β.1.2) := by
  rw [PolynomialElimination_2.weighted_span_value, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [nsmul_eq_mul]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem restrict_support_le_of_monomials_mem {K : Type} [Field K] {s : Set (PolynomialElimination_2.Mat_100 dep)} {U : Submodule K (PolynomialElimination_2.Pol_101 K dep)}
    (h : ∀ a ∈ s, MvPolynomial.monomial a 1 ∈ U) : MvPolynomial.restrictSupport K s ≤ U := fun φ hφ => by
  rw [φ.as_sum]
  refine U.sum_mem fun a ha => ?_
  have := U.smul_mem (φ.coeff a) (h a (hφ ha))
  rwa [MvPolynomial.smul_monomial, smul_eq_mul, mul_one] at this

theorem coefficient_valuation_eq (T : Finset ι) (β : PolynomialElimination_2.RelationTerm dep) : (exists_bounded_eliminant_of_invariant_family (exists_field_extension_of_integral dep T) β : ℝ) = PolynomialElimination_2.coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T β.1.1 := by
  by_cases h : β.1.1 ∈ T <;> simp [exists_bounded_eliminant_of_invariant_family, exists_field_extension_of_integral, PolynomialElimination_2.coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, h]

theorem sum_indicator_mul_eq_sum {B : Type} [Fintype B] [DecidableEq B] (T : Finset B) (f : B → ℝ) :
    ∑ β, (exists_bounded_eliminant_of_invariant_family T β : ℝ) * f β = ∑ β ∈ T, f β := by
  rw [← Finset.sum_subset (Finset.subset_univ T) fun β _ h => by simp [exists_bounded_eliminant_of_invariant_family, h]]
  exact Finset.sum_congr rfl fun β h => by simp [exists_bounded_eliminant_of_invariant_family, h]

variable (S : LocalMatrixApproximation dep)

def lie_comparison_of_sequence_inclusion (t : PolynomialElimination_2.RelationTerm dep → ℕ) (L : S.m.N.Sub Unit) : Submodule (preserves_product_and_polynomial S.p) (PolynomialElimination_2.Pol_101 (preserves_product_and_polynomial S.p) dep) where
  carrier := {φ | (S.one_le_valuation_of_integral_ratios t).transform_submodule (S.h.ϱ φ) ≤ L}
  add_mem' {φ ψ} hφ hψ := by
    rw [Set.mem_ofPred_eq, map_add]
    exact (Sub.transform_add_le_sup _ _ _).trans (sup_le hφ hψ)
  zero_mem' := by
    rw [Set.mem_ofPred_eq, map_zero, Sub.transform_zero]
    exact bot_le
  smul_mem' c φ hφ := by
    rw [Set.mem_ofPred_eq, map_smul]
    exact (Sub.transform_smul_le _ _ _).trans hφ

theorem finite_place_prime_pos : (0 : ℝ) < S.p := Nat.cast_pos.2 S.hp.out.pos
theorem one_le_relation_prime_pow (k : ℕ) : (1 : ℝ) ≤ (S.p : ℝ) ^ k := one_le_pow₀ (Nat.one_le_cast.2 S.hp.out.pos)
theorem relation_complexity_nonneg (d : PolynomialElimination_2.RelationTerm dep → ℕ) (β : PolynomialElimination_2.RelationTerm dep) : 0 ≤ S.bounded_complexity_of_uniform_implication d β := by
  have := finite_place_prime_pos S
  unfold LocalMatrixApproximation.bounded_complexity_of_uniform_implication prime_power_bound_condition.bounded_complexity_of_uniform_implication
  positivity
theorem weighted_complexity_add (d w : PolynomialElimination_2.RelationTerm dep → ℕ) (β : PolynomialElimination_2.RelationTerm dep) :
    S.bounded_complexity_of_uniform_implication (d + w) β = S.bounded_complexity_of_uniform_implication d β + w β / (S.p : ℝ) ^ (S.exists_continuous_polynomial_divided_difference + β.1.2) := by
  simp only [LocalMatrixApproximation.bounded_complexity_of_uniform_implication, prime_power_bound_condition.bounded_complexity_of_uniform_implication, Pi.add_apply, Nat.cast_add, add_div]
theorem relation_card_mul_delta_le : Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.Δ ≤ S.P.N / 100 := by
  have := S.ok.epsilon_le_one_div_hundred
  have := S.ok.ε_pos
  have := S.period_index_pos
  rw [S.ok.discriminant_eq]
  nlinarith

variable {S} {t : PolynomialElimination_2.RelationTerm dep → ℕ} {C₀ : ℝ}
theorem uniform_complexity_bounds (h : S.GeneralPosition_1 t C₀) {s : PolynomialElimination_2.Mat_100 dep} {d : PolynomialElimination_2.RelationTerm dep → ℕ} (hd : d ∈ S.exists_uniform_bound_of_small_sq_integral (t + s)) (β : PolynomialElimination_2.RelationTerm dep) :
    2 * S.P.Δ + s β / (S.p : ℝ) ^ β.1.2 ≤ S.bounded_complexity_of_uniform_implication d β ∧ S.bounded_complexity_of_uniform_implication d β ≤ 3 * S.P.Δ + 1 + s β / (S.p : ℝ) ^ β.1.2 := by
  have hd := S.mem_cell_iff_scaled_bounds.1 hd β
  have one : 1 / (S.p : ℝ) ^ β.1.2 ≤ 1 := div_le_one_of_le₀ (one_le_relation_prime_pow S _) (pow_pos (finite_place_prime_pos S) _).le
  simp only [Pi.add_apply, Nat.cast_add, add_div] at hd
  constructor <;> linarith [h.low β, h.high β, hd.1, hd.2]

theorem unit_weight_filtration_le_lie (h : S.GeneralPosition_1 t C₀) : PolynomialElimination_2.weight_filtration_submodule_1 S.p dep (preserves_product_and_polynomial S.p) 1 S.P.N ≤ lie_comparison_of_sequence_inclusion S t (S.m.lift (S.X.Pol_101 S.P)) := by
  refine restrict_support_le_of_monomials_mem fun a (ha : S.P.N ≤ _) => ?_
  refine (S.weighted_span_value_congr a t).trans (le_trans (S.m.a.G.span_mono_of_nonzero_mem ?_) S.uniform_complexity_le_lift)
  rintro d ⟨s, hs, hd⟩ -
  have low := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => (uniform_complexity_bounds h hd β).1
  rw [← hs, relation_value_eq_sum] at ha
  simp only [Pi.one_apply, one_mul] at ha
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at low
  have : (Fintype.card (PolynomialElimination_2.RelationTerm dep) : ℝ) * (S.P.Δ + 2) ≤ Fintype.card (PolynomialElimination_2.RelationTerm dep) * (2 * S.P.Δ) :=
    mul_le_mul_of_nonneg_left (by linarith [S.eight_le_delta]) (Nat.cast_nonneg _)
  show _ ≤ _
  linarith

theorem homogeneous_gradient_le {Z : S.Ω.Sub Unit} {v : FiniteRelationWitnesses S.p dep S.P.N → preserves_product_and_polynomial S.p}
    (wed_100 : ∑ a, v a • MvPolynomial.monomial a.1 1 ∈ lie_comparison_of_sequence_inclusion S t (S.m.lift Z)) : (S.one_le_valuation_of_integral_ratios t).homogeneous_gradient_estimate v ≤ S.exists_compact_nonvanishing_control_1 t Z := by
  intro x hx
  obtain ⟨g, hg, rfl⟩ := Sub.mem_scalar_family_iff.1 hx
  refine ⟨Sub.aeval_mem_submodule_pow.2 fun a => (S.one_le_valuation_of_integral_ratios t).1.smul_mem (v a) hg, wed_100 ⟨_, hg, funext fun _ => ?_⟩⟩
  simp [endomorphism_matrix_apply, LocalMatrixApproximation.relation_witness_row]

theorem lift_le_lift_sup (Y : S.Ω.Sub Unit) : S.m.lift Y ≤ S.m.lift (S.X.M S.P ⊓ Y ⊔ S.X.Pol_101 S.P) := by
  rw [← S.m.lift_inf_sup Y, inf_comm]
  exact S.m.mono (sup_le_sup_left S.matrix_submodule_le_atlas _)

theorem valuation_derivation_change_le {f : S.m.N.toint_102.admissible_endomorphisms} (hf : f ∈ PolynomialElimination_2.local_sq_error_cutoff_estimate S.p (preserves_product_and_polynomial S.p) (dep := PolynomialElimination_2.relation_term_degree dep) S.m.a.T
    fun w => (S.p : ℝ) ≤ ∑ β, (w β : ℝ) / (S.p : ℝ) ^ (S.exists_continuous_polynomial_divided_difference + β.1.2)) (U : S.m.N.Sub Unit) :
    U.transform_submodule f ≤ S.m.lift (S.X.Pol_101 S.P) := by
  refine (Sub.transform_submodule_mono f (le_top.trans S.m.a.G.coordinate_subspace_univ.ge)).trans ((S.mem_local_error_cutoff hf _).trans ?_)
  refine le_trans (S.m.a.G.span_mono_of_nonzero_mem ?_) S.uniform_complexity_le_lift
  rintro _ ⟨d, -, w, hw, rfl⟩ -
  have : (Fintype.card (PolynomialElimination_2.RelationTerm dep) : ℝ) * (S.P.Δ + 2) ≤ Fintype.card (PolynomialElimination_2.RelationTerm dep) * (2 * S.P.Δ) :=
    mul_le_mul_of_nonneg_left (by linarith [S.eight_le_delta]) (Nat.cast_nonneg _)
  have nonneg : 0 ≤ ∑ β, S.bounded_complexity_of_uniform_implication d β := Finset.sum_nonneg fun β _ => relation_complexity_nonneg S d β
  show _ ≤ _
  simp only [weighted_complexity_add, Finset.sum_add_distrib]
  linarith [relation_card_mul_delta_le S, S.cut, S.ok.five_mul_le_radius, S.eight_le_delta, S.period_index_pos]

theorem relation_weight_gap_bound (h : S.GeneralPosition_1 t C₀) (z : PolynomialElimination_2.RelationTerm dep → ℤ) (T : Finset ι) {θ : ℝ} {a : PolynomialElimination_2.Mat_100 dep}
    (ha : PolynomialElimination_2.weighted_span_value S.p (PolynomialElimination_2.coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) a ≤ θ - 3 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.Δ) {J : S.m.N.toint_102.admissible_endomorphisms}
    (blo_104 : J ∈ PolynomialElimination_2.local_sq_error_cutoff_estimate S.p (preserves_product_and_polynomial S.p) (dep := PolynomialElimination_2.relation_term_degree dep) S.m.a.T fun w => ∀ β, w β ≤ 2 * S.p ^ (S.exists_continuous_polynomial_divided_difference + β.1.2)) :
    (S.one_le_valuation_of_integral_ratios t).transform_submodule
        (PolynomialElimination_2.val (dep := PolynomialElimination_2.relation_term_degree dep) S.m.a.T (PolynomialElimination_2.integer_witt_lift S.p (preserves_product_and_polynomial S.p) z) * J * S.h.ϱ (MvPolynomial.monomial a 1)) ≤
      S.m.lift (S.X.Y z (exists_bounded_eliminant_of_invariant_family (exists_field_extension_of_integral dep T)) 0 ((exists_field_extension_of_integral dep T).card * S.P.A - θ)) := by
  rw [Sub.transform_submodule_mul, Sub.transform_submodule_mul]
  refine (Sub.transform_submodule_mono _ ((Sub.transform_submodule_mono J (S.weighted_span_value_congr a t)).trans (S.mem_local_error_cutoff blo_104 _))).trans ?_
  refine S.m.a.G.transform_le_of_singletons ?_
  rintro _ ⟨d, ⟨s, hs, hd⟩, w, hw, rfl⟩
  refine S.m.move z _ _ _ ?_
  have theta_addition_condition_of_plane_curve : ∀ β ∈ exists_field_extension_of_integral dep T, S.P.A - (2 * S.P.Δ + 6) - s β / (S.p : ℝ) ^ β.1.2 ≤
      S.P.A + S.P.Δ - 3 - S.bounded_complexity_of_uniform_implication (d + w) β := fun β _ => by
    have two : w β / (S.p : ℝ) ^ (S.exists_continuous_polynomial_divided_difference + β.1.2) ≤ 2 :=
      (div_le_iff₀ (pow_pos (finite_place_prime_pos S) _)).2 (by exact_mod_cast hw β)
    linarith [weighted_complexity_add S d w β, (uniform_complexity_bounds h hd β).2]
  refine le_trans ?_ (Finset.sum_le_sum theta_addition_condition_of_plane_curve)
  rw [← hs, relation_value_eq_sum] at ha
  simp only [← coefficient_valuation_eq, sum_indicator_mul_eq_sum] at ha
  have card : ((exists_field_extension_of_integral dep T).card : ℝ) * (2 * S.P.Δ + 6) ≤ Fintype.card (PolynomialElimination_2.RelationTerm dep) * (3 * S.P.Δ) :=
    mul_le_mul (Nat.cast_le.2 (Finset.card_le_univ _)) (by linarith [S.eight_le_delta]) (by linarith [S.eight_le_delta])
      (Nat.cast_nonneg _)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith

theorem map_mul_left_relation_le (h : S.GeneralPosition_1 t C₀) (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    (PolynomialElimination_2.weighted_filtration S.p dep (preserves_product_and_polynomial S.p) (PolynomialElimination_2.coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) (θ - 3 * Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.Δ)).map
      (LinearMap.mulLeft (preserves_product_and_polynomial S.p) (S.h.e z)) ≤ lie_comparison_of_sequence_inclusion S t (S.m.lift (S.weighted_threshold_event z T θ)) := by
  refine Submodule.map_le_iff_le_comap.2 (restrict_support_le_of_monomials_mem fun a ha => ?_)
  obtain ⟨J, blo_104, err⟩ := S.h.lift.point z
  have main := (relation_weight_gap_bound h (fun β => z β.1.1) T ha blo_104).trans (lift_le_lift_sup _)
  have small := (valuation_derivation_change_le err ((S.one_le_valuation_of_integral_ratios t).transform_submodule (S.h.ϱ (MvPolynomial.monomial a 1)))).trans
    (S.m.mono (le_sup_right : _ ≤ S.weighted_threshold_event z T θ))
  rw [← Sub.transform_submodule_mul] at small
  have total := (Sub.transform_add_le_sup _ _ _).trans (sup_le main small)
  rw [← add_mul, add_sub_cancel, ← map_mul] at total
  exact total

theorem measurable_set_level_ge {B : Type} [Fintype B] (s t : B → ℝ≥0) (c : ℝ) :
    MeasurableSet {ω : Ari_100 B | c ≤ polynomial_expression_bound_map_of_monomials s t ω} := measurableSet_le measurable_const (measurable_fraction_generators s t)

theorem weight_filtration_le_lie (h : S.GeneralPosition_1 t C₀) (ω : ι → ℝ≥0) (γ : ℝ) :
    PolynomialElimination_2.weight_filtration_submodule_1 S.p dep (preserves_product_and_polynomial S.p) (fun l => ω l) γ ≤ lie_comparison_of_sequence_inclusion S t (S.m.lift (S.weighted_threshold_subspace ω γ)) := by
  refine restrict_support_le_of_monomials_mem fun a (ha : γ ≤ _) => ?_
  refine (S.weighted_span_value_congr a t).trans (S.m.a.G.functional_sub_le_of_replacement ?_)
  rintro d ⟨s, hs, hd⟩
  refine (S.m.singleton_le_lift_cell d).trans (le_trans (S.m.mono ?_) (lift_le_lift_sup _))
  have mea_102 : MeasurableSet {x : Ari_100 (PolynomialElimination_2.RelationTerm dep) | ∀ β, |S.P.y x β - S.bounded_complexity_of_uniform_implication d β| ≤ 2} := by
    have := S.P.measurable_coordinates (B := PolynomialElimination_2.RelationTerm dep)
    rw [Set.ofPred_forall]
    exact .iInter fun β => measurableSet_le (by fun_prop) measurable_const
  rw [S.X.value_zero_eq_one]
  refine S.X.C.cell_mono_of_ae_le (S.P.measurable_set_bounded_product_ring.inter mea_102) (measurable_set_level_ge _ _ _)
    (LE.le.eventuallySubset ?_)
  rintro x ⟨⟨box, -⟩, mab_100⟩
  rw [← hs, relation_value_eq_sum] at ha
  refine ha.trans (Finset.sum_le_sum fun β _ => ?_)
  have v : S.P.A ≤ (x β).1 + (x β).2 := (box β).1
  have y : -2 ≤ S.P.A + S.P.Δ - (x β).1 - S.bounded_complexity_of_uniform_implication d β := (abs_le.1 (mab_100 β)).1
  rw [Pi.zero_apply, NNReal.coe_zero, zero_mul, zero_add]
  exact mul_le_mul_of_nonneg_left (by linarith [(uniform_complexity_bounds h hd β).1, S.eight_le_delta]) (ω _).2

end Ari_102.Pri_101.prime_power_bound_condition.PolynomialMeasure_5
