import P.SiegelFamilyBounds_M63113
import P.ExistsUniformAdjointResidualBound_M84161
import P.MemBoxOfWeightGap_M66599
import P.BoundedAndZeroSmul_M44795
import P.PrimePowerLiftConditionReindex_M74183

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds_1
open Ari_102 Ari_102.number_field_zeta_condition

def measure_family_condition_1 : Prop := ∀ {τ : Type} [Fintype τ] (I : Finset prime_measure_index) (w : τ → ℝ),
  ∃ (V : τ → residue_measure) (I' : Finset prime_measure_index), Disjoint I I' ∧ weighted_residue_measure_family_condition V w I'

def finite_measure_comparison : Prop := ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → residue_measure)
  (z : σ → ℝ) (π π' : ℝ) (V Y : τ → residue_measure) (w N : τ → ℝ) (I I' : Finset prime_measure_index),
  weighted_residue_measure_family_condition V w I' → Disjoint I I' → (∀ β, DependsOn (Y β) (I : Set prime_measure_index)) →
  (∀ α, DependsOn (Z α) (I : Set prime_measure_index)) → modular_profile_condition Z z π → (∀ β, 0 ≤ N β) →
  thi_100 (fun ω => ∃ β, N β < |(Y β ω : ℝ)|) ≤ π' →
  modular_profile_condition (Sum.elim Z fun β ω => V β ω + Y β ω) (Sum.elim z w)
    (π + π' + ∑ β, 2 * N β / Real.exp (w β))

open Classical in
private theorem map_integer_coordinates_eq_pi {τ : Type} [Fintype τ] {w : τ → ℝ}
    {E : characteristic_locus → ∀ β, valuation_extension_hypothesis_4.box (w β)} (hE : PrimeLocalAnalysis.siegel_uniformization_1 E) :
    IntegralFieldRealization.map (fun ω β => (E ω β : ℤ)) = Measure.pi fun β => exists_threshold_for_log_bound (w β) := by
  have hm : Measurable fun ω β => (E ω β : ℤ) := measurable_of_loc (hE.1.comp fun x β => (x β : ℤ))
  refine Measure.ext_of_singleton fun x => ?_
  rw [Measure.map_apply hm MeasurableSet.of_discrete, Measure.pi_singleton]
  simp only [valuation_extension_hypothesis_4.box_measure_singleton]
  by_cases hx : ∀ β, x β ∈ valuation_extension_hypothesis_4.box (w β)
  · have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = {ω | E ω = fun β => ⟨x β, hx β⟩} := by
      ext ω
      simp [funext_iff, Subtype.ext_iff]
    have h : IntegralFieldRealization.real {ω | E ω = fun β => ⟨x β, hx β⟩} = _ := hE.2 _
    rw [e, ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.prod_ne_top fun β _ => by
      simp [hx β, Finset.ne_empty_of_mem (hx β)]), ← measureReal_def, h]
    simp [hx, ENNReal.toReal_prod]
  · obtain ⟨β, hβ⟩ := not_forall.1 hx
    have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => hβ (congrFun hω β ▸ (E ω β).2)
    rw [e, measure_empty, Finset.prod_eq_zero (Finset.mem_univ β) (by simp [hβ])]

open Classical in
theorem finite_measure_criterion_2 : measure_family_condition_1 := by
  intro τ _ I w
  have : Nonempty (∀ β, valuation_extension_hypothesis_4.box (w β)) := ⟨fun β => ⟨0, valuation_extension_hypothesis_4.zero_mem_box_1 _⟩⟩
  obtain ⟨E, J, hd, hE, h_linIndep_45⟩ := PrimeLocalAnalysis.WeightFiltrationSplitting.exists_disjoint_uniformization_support (∀ β, valuation_extension_hypothesis_4.box (w β)) I
  exact ⟨fun β ω => (E ω β : ℤ), J, hd,
    fun β _ _ h => congrArg (fun e => ((e β : valuation_extension_hypothesis_4.box (w β)) : ℤ)) (h_linIndep_45 h),
    map_integer_coordinates_eq_pi hE⟩

private theorem projection_bound_of_independence {α τ : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Countable α] [Fintype τ] (μ : Measure (α × (τ → ℤ))) [IsProbabilityMeasure μ] (w N : τ → ℝ)
    (hN : ∀ β, 0 ≤ N β) :
    valuation_bound_weighted_family (((Measure.pi fun β => exists_threshold_for_log_bound (w β)).prod μ).map fun c => (c.1 + c.2.2, c.2))
             ((Measure.pi fun β => exists_threshold_for_log_bound (w β)).prod μ) ≤
      (∑ β, 2 * N β / Real.exp (w β)) + μ.real {v | ∃ β, N β < |(v.2 β : ℝ)|} := by
  refine probability_comparison_bound (Measure.pi fun β => exists_threshold_for_log_bound (w β)) (Measure.pi fun β => exists_threshold_for_log_bound (w β)) μ
    (fun v x => x + v.2) _
    (Finset.sum_nonneg fun β _ => by have := hN β; positivity) fun v wed_100 => ?_
  have e : (Measure.pi fun β => exists_threshold_for_log_bound (w β)).map (fun x => x + v.2) =
      Measure.pi fun β => (exists_threshold_for_log_bound (w β)).map (· + v.2 β) := by
    rw [← Measure.pi_map_pi (f := fun β (x : ℤ) => x + v.2 β)
      fun _ => Measurable.of_discrete.aemeasurable]
    rfl
  rw [e]
  refine (product_measure_bound_le_sum _ _).trans
    (Finset.sum_le_sum fun β _ => (translation_distance_le_exp_ratio (w β) (v.2 β)).trans ?_)
  gcongr
  exact not_lt.1 fun h => wed_100 ⟨β, h⟩

theorem finite_measure_index_condition : finite_measure_comparison := by
  intro σ τ _ _ Z z π π' V Y w N I I' hV hd hY int_109 hc hN h_loc_9509
  set complex_valuation_condition : characteristic_locus → σ → ℤ := fun ω α => Z α ω
  set period_representation_condition_1 : characteristic_locus → τ → ℤ := fun ω β => Y β ω
  set linear_projection_condition : characteristic_locus → τ → ℤ := fun ω β => V β ω
  set P := Measure.pi fun β => exists_threshold_for_log_bound (w β)
  set μ := IntegralFieldRealization.map fun ω => (complex_valuation_condition ω, period_representation_condition_1 ω)
  have hermitian_coordinate_derivation : DependsOn complex_valuation_condition (I : Set prime_measure_index) := fun _ _ h => funext fun α => int_109 α h
  have lift_radius : DependsOn period_representation_condition_1 (I : Set prime_measure_index) := fun _ _ h => funext fun β => hY β h
  have double_variable_polynomial : DependsOn linear_projection_condition (I' : Set prime_measure_index) := fun _ _ h => funext fun β => hV.1 β h
  have dA : DependsOn (fun ω => (complex_valuation_condition ω, period_representation_condition_1 ω)) (I : Set prime_measure_index) := fun _ _ h =>
    Prod.ext (hermitian_coordinate_derivation h) (lift_radius h)
  have legendre_parameter : Loc fun ω => (complex_valuation_condition ω, period_representation_condition_1 ω) := ⟨I, dA⟩
  have hind : IntegralFieldRealization.map (fun ω => (linear_projection_condition ω, (complex_valuation_condition ω, period_representation_condition_1 ω))) = P.prod μ := by
    rw [(indep_fun_of_indep (PrimeLocalAnalysis.indep_of_disjoint_supports double_variable_polynomial dA hd.symm)).map_prod_eq_prod_map_map
      (measurable_of_loc ⟨I', double_variable_polynomial⟩).aemeasurable (measurable_of_loc legendre_parameter).aemeasurable]
    exact congrArg (·.prod μ) hV.2
  refine ⟨?_, ?_⟩
  · rintro (α | β)
    · exact hc.1 α
    · exact (PrimeLocalAnalysis.Loc.exi_114 ⟨I', hV.1 β⟩ ⟨I, hY β⟩).comp fun c => c.1 + c.2
  set g : (τ → ℤ) × ((σ → ℤ) × (τ → ℤ)) → (σ ⊕ τ → ℤ) := fun c => Sum.elim c.2.1 c.1
  set h : (σ → ℤ) × (τ → ℤ) → (σ ⊕ τ → ℤ) := fun c => Sum.elim c.1 c.2
  have h_measurable_37 : Measurable fun ω => (linear_projection_condition ω, (complex_valuation_condition ω, period_representation_condition_1 ω)) :=
    measurable_of_loc (PrimeLocalAnalysis.Loc.exi_114 ⟨I', double_variable_polynomial⟩ legendre_parameter)
  have e1 : integer_tuple_measure (Sum.elim Z fun β ω => V β ω + Y β ω) =
      ((P.prod μ).map fun c => (c.1 + c.2.2, c.2)).map g := by
    rw [← hind, Measure.map_map Measurable.of_discrete h_measurable_37,
      Measure.map_map Measurable.of_discrete (Measurable.of_discrete.comp h_measurable_37)]
    unfold integer_tuple_measure
    congr 1
    funext ω i
    cases i <;> rfl
  have e2 : (P.prod μ).map g = ((IntegralFieldRealization.map complex_valuation_condition).prod P).map h := by
    have h_loc_6922 : IntegralFieldRealization.map complex_valuation_condition = μ.map Prod.fst := by
      rw [Measure.map_map measurable_fst (measurable_of_loc legendre_parameter)]
      rfl
    have hfst := Measure.map_prod_map μ P measurable_fst measurable_id
    rw [Measure.map_id] at hfst
    rw [h_loc_6922, hfst, ← Measure.prod_swap, Measure.map_map Measurable.of_discrete
      Measurable.of_discrete, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    rfl
  have spe_100 : Measure.pi (fun i => exists_threshold_for_log_bound (Sum.elim z w i)) =
      ((Measure.pi fun α => exists_threshold_for_log_bound (z α)).prod P).map h := by
    rw [valuation_extension_hypothesis_4.map_prod_pi_sum]
    congr 1
    funext i
    cases i <;> rfl
  have h4 := measure_distance_prod_le (IntegralFieldRealization.map complex_valuation_condition) (Measure.pi fun α => exists_threshold_for_log_bound (z α)) P P
  rw [weighted_family_self, add_zero] at h4
  have h_loc_5640 : μ.real {v | ∃ β, N β < |(v.2 β : ℝ)|} ≤ π' := by
    rw [map_measureReal_apply (measurable_of_loc legendre_parameter) MeasurableSet.of_discrete]
    exact h_loc_9509
  rw [e1, spe_100]
  calc _ ≤ _ := valuation_bound_triangle _ ((P.prod μ).map g) _
    _ ≤ (∑ β, 2 * N β / Real.exp (w β) + μ.real {v | ∃ β, N β < |(v.2 β : ℝ)|}) + π := by
      refine add_le_add ((weight_distance_map_le _ _ g).trans (projection_bound_of_independence μ w N hN)) ?_
      rw [e2]
      exact (weight_distance_map_le _ _ h).trans (h4.trans hc.2)
    _ ≤ _ := by linarith

end ExplicitBounds_1
