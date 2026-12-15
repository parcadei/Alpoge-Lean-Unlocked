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
    PolynomialElimination_2.weighted_span_value p ω a = ∑ β : PolynomialElimination_2.RelationTerm dep, ω β.1.1 * (a β / (p : ℝ) ^ β.1.2)
        := by
  rw [PolynomialElimination_2.weighted_span_value, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  exact Finset.sum_congr rfl fun β _ => by rw [nsmul_eq_mul]; ring

omit [Fintype ι] [DecidableEq ι] in
theorem restrict_support_le_of_monomials_mem {K : Type} [Field K] {s : Set (PolynomialElimination_2.Mat_100 dep)} {U : Submodule
    K (PolynomialElimination_2.Pol_101 K dep)}
    (h : ∀ a ∈ s, MvPolynomial.monomial a 1 ∈ U) : MvPolynomial.restrictSupport K s ≤ U := by
  rw [MvPolynomial.restrictSupport_eq_span]
  exact Submodule.span_le.2 (Set.image_subset_iff.2 h)

theorem coefficient_valuation_eq (T : Finset ι) (β : PolynomialElimination_2.RelationTerm dep) : (exists_bounded_eliminant_of_invariant_family (exists_field_extension_of_integral dep T) β : ℝ) =
    PolynomialElimination_2.coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T β.1.1 := by
  by_cases h : β.1.1 ∈ T <;> simp [exists_bounded_eliminant_of_invariant_family, exists_field_extension_of_integral, PolynomialElimination_2.coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, h]

theorem sum_indicator_mul_eq_sum {B : Type} [Fintype B] [DecidableEq B] (T : Finset B) (f : B → ℝ) :
    ∑ β, (exists_bounded_eliminant_of_invariant_family T β : ℝ) * f β = ∑ β ∈ T, f β := by
  simp [exists_bounded_eliminant_of_invariant_family, apply_ite (fun x : ℝ≥0 => (x : ℝ)), ite_mul, Finset.sum_ite_mem]

variable (S : LocalMatrixApproximation dep)

def lie_comparison_of_sequence_inclusion (t : PolynomialElimination_2.RelationTerm dep → ℕ) (L : S.m.N.Sub Unit) : Submodule (preserves_product_and_polynomial S.p)
    (PolynomialElimination_2.Pol_101 (preserves_product_and_polynomial S.p) dep) where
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

private theorem condition_iff_transform_submodule_le {t : PolynomialElimination_2.RelationTerm dep → ℕ} {L : S.m.N.Sub Unit} {φ} :
    φ ∈ lie_comparison_of_sequence_inclusion S t L ↔ (S.one_le_valuation_of_integral_ratios t).transform_submodule (S.h.ϱ φ) ≤ L := Iff.rfl

theorem finite_place_prime_pos : (0 : ℝ) < S.p := by
  exact_mod_cast S.hp.out.pos
theorem one_le_relation_prime_pow (k : ℕ) : (1 : ℝ) ≤ (S.p : ℝ) ^ k := by
  exact one_le_pow₀ (by exact_mod_cast S.hp.out.one_lt.le)
theorem weighted_complexity_add (d w : PolynomialElimination_2.RelationTerm dep → ℕ) (β : PolynomialElimination_2.RelationTerm dep) :
    S.bounded_complexity_of_uniform_implication (d + w) β = S.bounded_complexity_of_uniform_implication d β + w β / (S.p : ℝ) ^ (S.exists_continuous_polynomial_divided_difference + β.1.2) := by
  simp [LocalMatrixApproximation.bounded_complexity_of_uniform_implication, prime_power_bound_condition.bounded_complexity_of_uniform_implication, add_div]
theorem relation_card_mul_delta_le : Fintype.card (PolynomialElimination_2.RelationTerm dep) * S.P.Δ ≤ S.P.N / 100 := by
  have h := mul_le_mul_of_nonneg_right S.ok.epsilon_le_one_div_hundred S.period_index_pos.le
  have := mul_pos S.ok.ε_pos S.period_index_pos
  rw [S.ok.discriminant_eq]
  nlinarith

private theorem scaled_error_le_of_pow_le :
    Fintype.card (PolynomialElimination_2.RelationTerm dep) * (S.P.Δ + 2) ≤ 2 * (Fintype.card (PolynomialElimination_2.RelationTerm
        dep) * S.P.Δ) := by
  nlinarith [S.eight_le_delta, (Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card (PolynomialElimination_2.RelationTerm dep))]

variable {S} {t : PolynomialElimination_2.RelationTerm dep → ℕ} {C₀ : ℝ}
theorem uniform_complexity_bounds (h : S.GeneralPosition_1 t C₀) {s : PolynomialElimination_2.Mat_100 dep} {d : PolynomialElimination_2.RelationTerm dep → ℕ}
    (hd : d ∈ S.exists_uniform_bound_of_small_sq_integral (t + s)) (β : PolynomialElimination_2.RelationTerm dep) :
    2 * S.P.Δ + s β / (S.p : ℝ) ^ β.1.2 ≤ S.bounded_complexity_of_uniform_implication d β ∧ S.bounded_complexity_of_uniform_implication d β ≤ 3 * S.P.Δ + 1 + s β / (S.p : ℝ) ^
        β.1.2 := by
  obtain ⟨h1, h2⟩ := S.mem_cell_iff_scaled_bounds.1 hd β
  have h3 : 1 / (S.p : ℝ) ^ β.1.2 ≤ 1 := div_le_one_of_le₀ (one_le_relation_prime_pow S _) (pow_pos (finite_place_prime_pos S) _).le
  simp only [Pi.add_apply, Nat.cast_add, add_div] at h1 h2
  constructor <;> linarith [h.low β, h.high β]

theorem unit_weight_filtration_le_lie (h : S.GeneralPosition_1 t C₀) : PolynomialElimination_2.weight_filtration_submodule_1 S.p dep (preserves_product_and_polynomial S.p) 1 S.P.N ≤ lie_comparison_of_sequence_inclusion S t
    (S.m.lift (S.X.Pol_101 S.P)) := by
  refine restrict_support_le_of_monomials_mem fun a ha => (S.weighted_span_value_congr a t).trans
    ((S.m.a.G.span_mono_of_nonzero_mem fun d hd _ => ?_).trans S.uniform_complexity_le_lift)
  obtain ⟨s, hs, hd⟩ := hd
  have key := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => (uniform_complexity_bounds h hd β).1
  have ha : S.P.N ≤ _ := ha
  rw [← hs 1, relation_value_eq_sum] at ha
  simp [Finset.sum_add_distrib] at key ha
  have := scaled_error_le_of_pow_le S
  show _ ≤ _
  linarith

theorem homogeneous_gradient_le {Z : S.Ω.Sub Unit} {v : FiniteRelationWitnesses S.p dep S.P.N → preserves_product_and_polynomial S.p}
    (wed_100 : ∑ a, v a • MvPolynomial.monomial a.1 1 ∈ lie_comparison_of_sequence_inclusion S t (S.m.lift Z)) : (S.one_le_valuation_of_integral_ratios t).homogeneous_gradient_estimate v ≤
             S.exists_compact_nonvanishing_control_1 t Z := by
  refine le_inf (Sub.le_iff_pointwise.2 fun x hx => ?_) (Sub.le_iff_pointwise.2 fun x hx => ?_) <;>
    obtain ⟨w, hw, rfl⟩ := Sub.mem_scalar_family_iff.1 hx
  · exact Sub.aeval_mem_submodule_pow.2 fun i => by simpa [Pi.smul_def] using (S.one_le_valuation_of_integral_ratios t).1.smul_mem (v i) hw
  · have := Sub.le_iff_pointwise.1 ((condition_iff_transform_submodule_le S).1 wed_100) (Submodule.mem_map_of_mem hw)
    refine Submodule.mem_comap.2 ?_
    convert this using 1
    funext u
    simp [endomorphism_matrix_apply, LocalMatrixApproximation.relation_witness_row, map_sum, map_smul]

theorem lift_le_lift_sup (Y : S.Ω.Sub Unit) : S.m.lift Y ≤ S.m.lift (S.X.M S.P ⊓ Y ⊔ S.X.Pol_101 S.P) := by
  exact (S.m.lift_inf_sup Y).ge.trans (S.m.mono (sup_le_sup (inf_comm _ _).le S.matrix_submodule_le_atlas))

theorem valuation_derivation_change_le {f : S.m.N.toint_102.admissible_endomorphisms} (hf : f ∈ PolynomialElimination_2.local_sq_error_cutoff_estimate S.p (preserves_product_and_polynomial S.p) (dep :=
    PolynomialElimination_2.relation_term_degree dep) S.m.a.T
    fun w => (S.p : ℝ) ≤ ∑ β, (w β : ℝ) / (S.p : ℝ) ^ (S.exists_continuous_polynomial_divided_difference + β.1.2)) (U : S.m.N.Sub Unit) :
    U.transform_submodule f ≤ S.m.lift (S.X.Pol_101 S.P) := by
  refine (Sub.transform_submodule_mono f le_top).trans ?_
  rw [← S.m.a.G.coordinate_subspace_univ]
  refine (S.mem_local_error_cutoff hf _).trans ((S.m.a.G.span_mono_of_nonzero_mem fun d hd _ => ?_).trans S.uniform_complexity_le_lift)
  obtain ⟨d', -, w, hw, rfl⟩ := hd
  have h0 : ∀ β, 0 ≤ S.bounded_complexity_of_uniform_implication d' β := fun β => by simp only [LocalMatrixApproximation.bounded_complexity_of_uniform_implication, prime_power_bound_condition.bounded_complexity_of_uniform_implication]; positivity
  have := scaled_error_le_of_pow_le S
  have := relation_card_mul_delta_le S
  show _ ≤ _
  simp only [weighted_complexity_add, Finset.sum_add_distrib]
  linarith [Finset.sum_nonneg fun β (_ : β ∈ Finset.univ) => h0 β, S.ok.five_mul_le_radius, S.cut, S.period_index_pos,
      S.eight_le_delta]

theorem relation_weight_gap_bound (h : S.GeneralPosition_1 t C₀) (z : PolynomialElimination_2.RelationTerm dep → ℤ) (T : Finset ι) {θ : ℝ} {a :
    PolynomialElimination_2.Mat_100 dep}
    (ha : PolynomialElimination_2.weighted_span_value S.p (PolynomialElimination_2.coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) a ≤ θ - 3 * Fintype.card
        (PolynomialElimination_2.RelationTerm dep) * S.P.Δ) {J : S.m.N.toint_102.admissible_endomorphisms}
    (blo_104 : J ∈ PolynomialElimination_2.local_sq_error_cutoff_estimate S.p (preserves_product_and_polynomial S.p) (dep := PolynomialElimination_2.relation_term_degree dep) S.m.a.T fun w =>
             ∀ β, w β ≤ 2 * S.p ^ (S.exists_continuous_polynomial_divided_difference + β.1.2)) :
    (S.one_le_valuation_of_integral_ratios t).transform_submodule
        (PolynomialElimination_2.val (dep := PolynomialElimination_2.relation_term_degree dep) S.m.a.T (PolynomialElimination_2.integer_witt_lift S.p (preserves_product_and_polynomial
            S.p) z) * J * S.h.ϱ (MvPolynomial.monomial a 1)) ≤
      S.m.lift (S.X.Y z (exists_bounded_eliminant_of_invariant_family (exists_field_extension_of_integral dep T)) 0 ((exists_field_extension_of_integral dep T).card * S.P.A - θ)) := by
  rw [Sub.transform_submodule_mul, Sub.transform_submodule_mul]
  refine (Sub.transform_submodule_mono _ (Sub.transform_submodule_mono _ (S.weighted_span_value_congr a t))).trans
    ((Sub.transform_submodule_mono _ (S.mem_local_error_cutoff blo_104 _)).trans (S.m.a.G.transform_le_of_singletons fun d hd => S.m.move _ _ d
        _ ?_))
  obtain ⟨d', ⟨s, hs, hd'⟩, w, hw, rfl⟩ := hd
  have hb : ∀ β, (w β : ℝ) / (S.p : ℝ) ^ (S.exists_continuous_polynomial_divided_difference + β.1.2) ≤ 2 := fun β => by
    rw [div_le_iff₀ (pow_pos (finite_place_prime_pos S) _)]; exact_mod_cast hw β
  have key : ∑ β ∈ exists_field_extension_of_integral dep T, (S.P.A - (2 * S.P.Δ + 6) - (s β : ℝ) / (S.p : ℝ) ^ β.1.2) ≤
      ∑ β ∈ exists_field_extension_of_integral dep T, (S.P.A + S.P.Δ - 3 - S.bounded_complexity_of_uniform_implication (d' + w) β) :=
    Finset.sum_le_sum fun β _ => by
      have := (uniform_complexity_bounds h hd' β).2; rw [weighted_complexity_add]; linarith [hb β]
  rw [← hs, relation_value_eq_sum] at ha
  simp only [← coefficient_valuation_eq, sum_indicator_mul_eq_sum] at ha
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at key
  have hc : ((exists_field_extension_of_integral dep T).card : ℝ) ≤ Fintype.card (PolynomialElimination_2.RelationTerm dep) := by
    exact_mod_cast Finset.card_le_univ _
  have := S.eight_le_delta
  simp only [Finset.sum_const, nsmul_eq_mul] at key
  nlinarith

theorem map_mul_left_relation_le (h : S.GeneralPosition_1 t C₀) (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    (PolynomialElimination_2.weighted_filtration S.p dep (preserves_product_and_polynomial S.p) (PolynomialElimination_2.coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) (θ - 3 * Fintype.card
        (PolynomialElimination_2.RelationTerm dep) * S.P.Δ)).map
      (LinearMap.mulLeft (preserves_product_and_polynomial S.p) (S.h.e z)) ≤ lie_comparison_of_sequence_inclusion S t (S.m.lift (S.weighted_threshold_event z T θ)) := by
  rw [Submodule.map_le_iff_le_comap]
  refine restrict_support_le_of_monomials_mem fun a ha => Submodule.mem_comap.2 ?_
  obtain ⟨J, blo_104, hlo_101⟩ := S.h.lift.point z
  refine (condition_iff_transform_submodule_le S).2 ?_
  rw [LinearMap.mulLeft_apply, map_mul, ← sub_add_cancel (S.h.ϱ (S.h.e z)) (_ * J), add_mul]
  exact (Sub.transform_add_le_sup _ _ _).trans (sup_le ((Sub.transform_submodule_mul _ _ _).le.trans
    ((valuation_derivation_change_le hlo_101 _).trans (S.m.mono le_sup_right)))
    ((relation_weight_gap_bound h (fun β => z β.1.1) T ha blo_104).trans (lift_le_lift_sup _)))

theorem measurable_set_level_ge {B : Type} [Fintype B] (s t : B → ℝ≥0) (c : ℝ) :
    MeasurableSet {ω : Ari_100 B | c ≤ polynomial_expression_bound_map_of_monomials s t ω} := by
  exact measurableSet_le measurable_const (measurable_fraction_generators s t)

theorem weight_filtration_le_lie (h : S.GeneralPosition_1 t C₀) (ω : ι → ℝ≥0) (γ : ℝ) :
    PolynomialElimination_2.weight_filtration_submodule_1 S.p dep (preserves_product_and_polynomial S.p) (fun l => ω l) γ ≤ lie_comparison_of_sequence_inclusion S t (S.m.lift (S.weighted_threshold_subspace ω γ)) := by
  refine restrict_support_le_of_monomials_mem fun a ha => (S.weighted_span_value_congr a t).trans (S.m.a.G.functional_sub_le_of_replacement fun d hd => ?_)
  obtain ⟨s, hs, hd⟩ := hd
  refine (S.m.singleton_le_lift_cell d).trans ((lift_le_lift_sup _).trans (S.m.mono (sup_le_sup_right (inf_le_inf_left
      _ ?_) _)))
  rw [S.X.value_zero_eq_one]
  have hy := S.P.measurable_coordinates (B := PolynomialElimination_2.RelationTerm dep)
  refine S.X.C.cell_mono_of_ae_le (S.P.measurable_set_bounded_product_ring.inter (by measurability)) (measurable_set_level_ge _ _
      _) (Filter.Eventually.of_forall fun x hx => ?_)
  obtain ⟨⟨wed_100, -⟩, hy⟩ := hx
  have ha : γ ≤ _ := ha
  rw [← hs, relation_value_eq_sum] at ha
  show γ ≤ ∑ β, _
  refine ha.trans (Finset.sum_le_sum fun β _ => ?_)
  have h1 := (uniform_complexity_bounds h hd β).1
  have h2 := (abs_le.1 (hy β)).1
  have h3 := (wed_100 β).1
  simp only [HomogeneousEliminationData.y, elliptic_quotient_parameter] at h2 h3
  simp only [Pi.zero_apply, NNReal.coe_zero, zero_mul, zero_add]
  exact mul_le_mul_of_nonneg_left (by linarith [S.eight_le_delta]) (NNReal.coe_nonneg _)

end Ari_102.Pri_101.prime_power_bound_condition.PolynomialMeasure_5
