import P.ProjectiveTupleConditionIff_M65392
import P.ExistsAlgebraicallyClosedLift_M01325

noncomputable section

open w_arith.V.SchemeSetting_1 w_arith.is_rational_affine_slice.BivariateSpecialization

namespace w_arith.ValuedFieldExtensions_1.SubfieldCoefficients

variable {L K : Type} [Field L] [Field K] [Algebra L K] {X : ProjectiveImageCriterion L K} {b : Fin (X.M + 1)}

theorem mem_default_multiple_iff {R : Set K} {ι : Type} [Fintype ι] [Unique ι] (z : ι → K) (w : K) :
    w ∈ is_unit_of_specialized_block_matrix R z ↔ ∃ c ∈ R, w = c * z default :=
  ⟨fun ⟨c, hc, h⟩ => ⟨c default, hc _, by simpa using h⟩, fun ⟨c, hc, h⟩ => ⟨fun _ => c, fun _ => hc, by simpa using h⟩⟩

theorem chart_eval_eq_affine_ratios (q : PrimeSpectrum (X.exists_chart_for_parameter_fiber b)) (g : X.exists_chart_for_parameter_fiber b) (hg : g ∈ q.asIdeal)
    (h : ∀ a ∈ q.asIdeal, ∃ t ∉ q.asIdeal, ∃ c, t * a = c * g) : is_unit_of_specialized_block_matrix (X.localRing_1 b q) ![(g : K)] = affine_ratio_relations X b q := by
  ext w
  rw [mem_default_multiple_iff]
  constructor
  · rintro ⟨c, ⟨s, hs, hc⟩, rfl⟩
    exact ⟨s, ⟨_, hc⟩ * g, hs, q.asIdeal.mul_mem_left _ hg, by simp [mul_assoc]⟩
  · rintro ⟨s, a, hs, ha, hw⟩
    obtain ⟨t, ht, c, hc⟩ := h a ha
    have hc' : (t : K) * a = c * g := congrArg Subtype.val hc
    have h1 := coe_ne_zero_of_not_mem_prime_2 hs
    have h2 := coe_ne_zero_of_not_mem_prime_2 ht
    refine ⟨c * (s : K)⁻¹ * (t : K)⁻¹, (exists_column_choice_for_det_product q).mul_mem ((exists_column_choice_for_det_product q).mul_mem (mem_local_ring_of_mem_ring q c.2)
      (inv_mem_local_ring hs)) (inv_mem_local_ring ht), ?_⟩
    rw [← hw] at hc'
    simp only [Matrix.cons_val_fin_one]
    field_simp
    linear_combination hc'

theorem exists_valuative_basis_change (Δ : GradedEquationFamily X) [Unique (Fin Δ.count)] [Unique (Fin Δ.size)]
    [IsPrincipalIdealRing (X.exists_chart_for_parameter_fiber b)] (e : X.exists_chart_for_parameter_fiber b) (he : Squarefree e) (hΔ : ∀ j l, exists_local_hypersurface_presentation Δ b j l = e)
    (q : PrimeSpectrum (X.exists_chart_for_parameter_fiber b)) : ∃ (z : Fin 1 → K) (ι : _), ChartParameterSystem Δ b q z ι := by
  obtain ⟨P, hP⟩ := (IsPrincipalIdealRing.principal q.asIdeal).principal
  have hmem : ∀ a, a ∈ q.asIdeal ↔ ∃ c, c * P = a := fun a => by rw [hP]; exact Ideal.mem_span_singleton'
  have h1 : (1 : X.exists_chart_for_parameter_fiber b) ∉ q.asIdeal := fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  by_cases hq : e ∈ q.asIdeal
  · obtain ⟨h, hh⟩ := (hmem e).1 hq
    have h_loc_12789 : h ∉ q.asIdeal := fun hn => by
      obtain ⟨c, hc⟩ := (hmem h).1 hn
      have hu : IsUnit P := he P ⟨c, by rw [← hh, ← hc]; ring⟩
      exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ ((hmem P).2 ⟨1, one_mul _⟩) hu)
    refine ⟨![(e : K)], fun _ => some 0, chart_eval_eq_affine_ratios q e hq fun a ha => ?_,
      fun j j' _ _ _ => Subsingleton.elim j j', fun j => ?_⟩
    · obtain ⟨c, hc⟩ := (hmem a).1 ha
      exact ⟨h, h_loc_12789, c, by rw [← hh, ← hc]; ring⟩
    · ext w
      simp [mem_default_multiple_iff, hΔ]
  · refine ⟨![(P : K)], fun _ => none, chart_eval_eq_affine_ratios q P ((hmem P).2 ⟨1, one_mul _⟩) fun a ha => ?_,
      fun j j' _ h _ => by simp at h, fun j => ?_⟩
    · obtain ⟨c, hc⟩ := (hmem a).1 ha
      exact ⟨1, h1, c, by rw [hc, one_mul]⟩
    · ext w
      rw [mem_default_multiple_iff, mem_default_multiple_iff, hΔ]
      constructor
      · rintro ⟨c, hc, rfl⟩
        exact ⟨c * e, (exists_column_choice_for_det_product q).mul_mem hc (mem_local_ring_of_mem_ring q e.2), by simp⟩
      · rintro ⟨c, hc, rfl⟩
        exact ⟨c * (e : K)⁻¹, (exists_column_choice_for_det_product q).mul_mem hc (inv_mem_local_ring hq), by simp [coe_ne_zero_of_not_mem_prime_2 hq]⟩

theorem exists_continuous_linear_equiv_uniformization {A : Subalgebra L K} {s : K} (hs : Transcendental L s) (hA : A = Algebra.adjoin L {s}) :
    ∃ φ : Polynomial L ≃ₐ[L] A, ∀ P, (φ P : K) = Polynomial.aeval s P := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hA
  subst hA
  exact ⟨AlgEquiv.ofInjective _ (transcendental_iff_injective.1 hs), fun _ => rfl⟩

theorem adjoin_range_eq_singleton (s : K) (v : Fin 2 → K) (h : ∀ i, v i = 1 ∨ v i = s) (hs : ∃ i, v i = s) :
    Algebra.adjoin L (Set.range v) = Algebra.adjoin L {s} := by
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_mono (Set.singleton_subset_iff.2 hs))
  rintro _ ⟨i, rfl⟩
  rcases h i with h | h <;> rw [h]
  exacts [one_mem _, Algebra.subset_adjoin rfl]

def log_height_ratio_le : GradedEquationFamily exists_branched_fibers_and_pullback :=
  ⟨1, 1, fun _ _ => rational_bivariate_polynomial, fun _ => 6, 2, fun _ => 1, two_pos, branched_equations.homogeneous, branched_equations.proper⟩

theorem measurable_corner_bounds (b : Fin 2) : ∃ (s : RatFunc ℚ) (ε : ℚ), Transcendental ℚ s ∧ exists_branched_fibers_and_pullback.exists_chart_for_parameter_fiber b = Algebra.adjoin ℚ {s} ∧
    ε ≠ 0 ∧ ∀ j l, exists_local_hypersurface_presentation log_height_ratio_le b j l = Polynomial.aeval s (Polynomial.C ε * (Polynomial.X ^ 6 - Polynomial.C 1)) := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have he : ∀ j l, exists_local_hypersurface_presentation log_height_ratio_le b j l = rational_parameter_function / (![1, RatFunc.X] : Fin 2 → RatFunc ℚ) b ^ 6 := fun j l => by
    rw [← aeval_branched_fiber_polynomial]; rfl
  have hc : exists_branched_fibers_and_pullback.exists_chart_for_parameter_fiber b = Algebra.adjoin ℚ (Set.range fun i : Fin 2 =>
    (![1, RatFunc.X] : Fin 2 → RatFunc ℚ) i / (![1, RatFunc.X] : Fin 2 → RatFunc ℚ) b) := rfl
  rw [hc]
  simp only [he]
  fin_cases b
  · refine ⟨RatFunc.X, 1, RatFunc.transcendental_X, adjoin_range_eq_singleton _ _ (fun i => ?_) ⟨1, by simp⟩, one_ne_zero,
      fun _ _ => by simp [rational_parameter_function]⟩
    fin_cases i <;> simp
  · refine ⟨RatFunc.X⁻¹, -1, fun h => RatFunc.transcendental_X (K := ℚ) (IsAlgebraic.inv_iff.1 h),
      adjoin_range_eq_singleton _ _ (fun i => ?_) ⟨0, by simp⟩, by norm_num, fun _ _ => ?_⟩
    · fin_cases i <;> simp [hX]
    · simp [rational_parameter_function]
      field_simp

theorem log_height_ratio_spec : indexed_number_field_valuation_condition log_height_ratio_le 1 := by
  refine ⟨⟨exists_valuation_adapted_coordinates, ?_⟩, fun b => ?_, fun _ => one_le_two, fun b q _ => ?_⟩
  · have hind : AlgebraicIndependent ℚ exists_valuation_adapted_coordinates :=
      algebraicIndependent_unique_type_iff.2 (RatFunc.transcendental_X (K := ℚ))
    have hr : Set.range exists_valuation_adapted_coordinates = {RatFunc.X} := Set.range_const
    rw [hind.isTranscendenceBasis_iff_isAlgebraic, ← IntermediateField.isAlgebraic_adjoin_iff_top, hr,
      RatFunc.adjoin_X]
    infer_instance
  · obtain ⟨s, ε, hs, hA, -⟩ := measurable_corner_bounds b
    obtain ⟨φ, -⟩ := exists_continuous_linear_equiv_uniformization hs hA
    have : Algebra.Smooth ℚ (Polynomial ℚ) := ⟨inferInstance, inferInstance⟩
    exact Algebra.Smooth.of_equiv φ
  · obtain ⟨s, ε, hs, hA, hε, he⟩ := measurable_corner_bounds b
    obtain ⟨φ, hφ⟩ := exists_continuous_linear_equiv_uniformization hs hA
    have : IsPrincipalIdealRing (exists_branched_fibers_and_pullback.exists_chart_for_parameter_fiber b) := IsPrincipalIdealRing.of_surjective φ φ.surjective
    let _ : Unique (Fin log_height_ratio_le.count) := inferInstanceAs (Unique (Fin 1))
    let _ : Unique (Fin log_height_ratio_le.size) := inferInstanceAs (Unique (Fin 1))
    refine exists_valuative_basis_change log_height_ratio_le (φ (Polynomial.C ε * (Polynomial.X ^ 6 - Polynomial.C 1))) ?_
      (fun j l => by rw [he, hφ]) q
    have hsq : Squarefree (Polynomial.C ε * (Polynomial.X ^ 6 - Polynomial.C (1 : ℚ))) :=
      (associated_unit_mul_left _ _ (Polynomial.isUnit_C.2 hε.isUnit)).squarefree_iff.2
        (Polynomial.separable_X_pow_sub_C 1 (by norm_num) one_ne_zero).squarefree
    intro a ⟨c, hc⟩
    have := hsq (φ.symm a) ⟨φ.symm c, by rw [← map_mul, ← map_mul, ← hc, φ.symm_apply_apply]⟩
    simpa using this.map φ

end w_arith.ValuedFieldExtensions_1.SubfieldCoefficients

namespace w_arith.ValuedFieldExtensions_1

theorem intermediate_polynomial_field_property : point_descent_condition := by
  intro h h₂
  obtain ⟨h₁, -⟩ := h ℚ (RatFunc ℚ) exists_branched_fibers_and_pullback SubfieldCoefficients.log_height_ratio_le 1 SubfieldCoefficients.log_height_ratio_spec
  refine ⟨RatFunc ℚ, inferInstance, h_arg_832, exists_branched_fibers_and_pullback, SubfieldCoefficients.log_height_ratio_le, rfl, fun _ => rfl, SubfieldCoefficients.log_height_ratio_spec,
    fun hs => h₁.1 hs ⟨1, 2, exists_valuation_adapted_coordinates, coeff, (h₂ _ _ _ _ 1 1 2 exists_valuation_adapted_coordinates coeff SubfieldCoefficients.log_height_ratio_spec).2 projective_pair_condition⟩,
    fun G e _ hG => ?_⟩
  have h0 : exists_algebraically_closed_lift G = 0 := Polynomial.funext fun t => by
    have := hG (![1, t] : Fin 2 → ℚ) (point_character_one_pair t)
    simpa using (eval_binary_dehomogenization G t).symm.trans this
  exact (eval_binary_dehomogenization G RatFunc.X).trans (by rw [h0, map_zero])

end w_arith.ValuedFieldExtensions_1
