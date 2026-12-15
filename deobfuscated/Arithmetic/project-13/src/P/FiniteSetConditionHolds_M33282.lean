import P.ResidueMeasureCondition_M94441
import P.PrimePowerLiftConditionReindex_M74183

open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
namespace w_arith.E.RelationTerm
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.number_field_zeta_condition.FinitePrimeMeasures

theorem depends_on_pi_biunion {ρ : Type} {Z : ρ → augmented_index_sum} {I : Finset prime_measure_index}
    (h : ∀ α, DependsOn (Z α) (I : Set prime_measure_index)) :
    DependsOn (fun ω α => Z α ω) (I : Set prime_measure_index) := by
  intro x y hxy
  exact funext fun α => h α hxy

theorem finite_coordinate_dependence_pair {Γ Δ : Type} [MeasurableSpace Γ] [MeasurableSpace Δ]
    [DiscreteMeasurableSpace Γ]
    [DiscreteMeasurableSpace Δ] [Countable Γ] [Countable Δ] {f : characteristic_locus → Γ} {g : characteristic_locus → Δ}
    {I I' : Finset prime_measure_index}
    (hf : DependsOn f (I : Set prime_measure_index)) (hg : DependsOn g (I' : Set prime_measure_index)) (hd : Disjoint I I') :
    IntegralFieldRealization.map (fun ω => (f ω, g ω)) = (IntegralFieldRealization.map f).prod (IntegralFieldRealization.map g) :=
  (indep_fun_of_indep (Ari_102.PrimeLocalAnalysis.indep_of_disjoint_supports hf hg hd)).map_prod_eq_prod_map_map
    (measurable_of_loc ⟨I, hf⟩).aemeasurable (measurable_of_loc ⟨I', hg⟩).aemeasurable

theorem projection_bound_of_independence {σ τ : Type} [Fintype σ] [Fintype τ] (complex_valuation_condition : characteristic_locus → σ → ℤ)
    (period_representation_condition_1 linear_projection_condition : characteristic_locus → τ → ℤ) (w N : τ → ℝ)
    (h_loc_24168 : Loc complex_valuation_condition) (prime_exponent : Loc period_representation_condition_1) (h_loc_5738 : Loc linear_projection_condition) (hN : ∀ β, 0 ≤ N β)
    (hind : IntegralFieldRealization.map (fun ω => (linear_projection_condition ω, (complex_valuation_condition ω, period_representation_condition_1 ω))) =
      (Measure.pi fun β => exists_threshold_for_log_bound (w β)).prod (IntegralFieldRealization.map fun ω => (complex_valuation_condition ω, period_representation_condition_1 ω))) :
    valuation_bound_weighted_family (IntegralFieldRealization.map fun ω => (linear_projection_condition ω + period_representation_condition_1 ω, (complex_valuation_condition ω, period_representation_condition_1 ω)))
             ((Measure.pi fun β => exists_threshold_for_log_bound (w β)).prod (IntegralFieldRealization.map fun ω => (complex_valuation_condition ω, period_representation_condition_1 ω))) ≤
      (∑ β, 2 * N β / Real.exp (w β)) + IntegralFieldRealization.real {ω | ∃ β, N β < |(period_representation_condition_1 ω β : ℝ)|} := by
  have legendre_parameter : Loc fun ω => (complex_valuation_condition ω, period_representation_condition_1 ω) := h_loc_24168.exi_114 prime_exponent
  have h_loc_4377 : Loc fun ω => (linear_projection_condition ω, (complex_valuation_condition ω, period_representation_condition_1 ω)) := h_loc_5738.exi_114 legendre_parameter
  have hm : (IntegralFieldRealization.map fun ω => (linear_projection_condition ω + period_representation_condition_1 ω, (complex_valuation_condition ω, period_representation_condition_1 ω))) =
      ((Measure.pi fun β => exists_threshold_for_log_bound (w β)).prod (IntegralFieldRealization.map fun ω => (complex_valuation_condition ω, period_representation_condition_1 ω))).map
        (fun c => (c.1 + c.2.2, c.2)) := by
    rw [← hind, Measure.map_map Measurable.of_discrete (measurable_of_loc h_loc_4377)]
    rfl
  have h_loc_9509 : (IntegralFieldRealization.map fun ω => (complex_valuation_condition ω, period_representation_condition_1 ω)).real {v | ∃ β, N β < |(v.2 β : ℝ)|} =
      IntegralFieldRealization.real {ω | ∃ β, N β < |(period_representation_condition_1 ω β : ℝ)|} := by
    rw [map_measureReal_apply (measurable_of_loc legendre_parameter) MeasurableSet.of_discrete]
    rfl
  rw [hm, ← h_loc_9509]
  refine probability_comparison_bound (Measure.pi fun β => exists_threshold_for_log_bound (w β)) (Measure.pi fun β => exists_threshold_for_log_bound (w β))
    (IntegralFieldRealization.map fun ω => (complex_valuation_condition ω, period_representation_condition_1 ω)) (fun v x => x + v.2) {v | ∃ β, N β < |(v.2 β : ℝ)|}
    (Finset.sum_nonneg fun β _ => by have := hN β; positivity) fun v wed_100 => ?_
  have hv' : ∀ β, |(v.2 β : ℝ)| ≤ N β := fun β => not_lt.1 fun h => wed_100 ⟨β, h⟩
  have e : (Measure.pi fun β => exists_threshold_for_log_bound (w β)).map (fun x => x + v.2) =
      Measure.pi fun β => (exists_threshold_for_log_bound (w β)).map (· + v.2 β) := by
    rw [← Measure.pi_map_pi (f := fun β (x : ℤ) => x + v.2 β) fun _ =>
        Measurable.of_discrete.aemeasurable]
    rfl
  rw [e]
  refine (product_measure_bound_le_sum _ _).trans (Finset.sum_le_sum fun β _ => (translation_distance_le_exp_ratio (w β) (v.2 β)).trans ?_)
  gcongr
  exact hv' β

theorem local_projection_measure_estimate {σ τ : Type} [Fintype σ] [Fintype τ] (complex_valuation_condition : characteristic_locus → σ → ℤ)
    (period_representation_condition_1 linear_projection_condition : characteristic_locus → τ → ℤ) (z : σ → ℝ)
    (w N : τ → ℝ) (π π' : ℝ) (h_loc_24168 : Loc complex_valuation_condition) (prime_exponent : Loc period_representation_condition_1) (h_loc_5738 : Loc linear_projection_condition) (hN : ∀ β, 0 ≤ N β)
    (hind : IntegralFieldRealization.map (fun ω => (linear_projection_condition ω, (complex_valuation_condition ω, period_representation_condition_1 ω))) =
      (Measure.pi fun β => exists_threshold_for_log_bound (w β)).prod (IntegralFieldRealization.map fun ω => (complex_valuation_condition ω, period_representation_condition_1 ω)))
    (hc : valuation_bound_weighted_family (IntegralFieldRealization.map complex_valuation_condition) (Measure.pi fun α => exists_threshold_for_log_bound (z α)) ≤ π)
    (h_loc_9509 : IntegralFieldRealization.real {ω | ∃ β, N β < |(period_representation_condition_1 ω β : ℝ)|} ≤ π') :
    valuation_bound_weighted_family (IntegralFieldRealization.map fun ω i => Sum.elim (complex_valuation_condition ω) (linear_projection_condition ω + period_representation_condition_1 ω) i)
             (Measure.pi fun i => exists_threshold_for_log_bound (Sum.elim z w i)) ≤
      π + π' + ∑ β, 2 * N β / Real.exp (w β) := by
  have legendre_parameter : Loc fun ω => (complex_valuation_condition ω, period_representation_condition_1 ω) := h_loc_24168.exi_114 prime_exponent
  have lift_of_bounded_product : Loc fun ω => (linear_projection_condition ω + period_representation_condition_1 ω, (complex_valuation_condition ω, period_representation_condition_1 ω)) :=
      (h_loc_5738.exi_114 legendre_parameter).comp fun c => (c.1 + c.2.2, c.2)
  set P := Measure.pi fun β => exists_threshold_for_log_bound (w β) with hP
  set g : (τ → ℤ) × ((σ → ℤ) × (τ → ℤ)) → (σ ⊕ τ → ℤ) := fun c => Sum.elim c.2.1 c.1 with hg
  set h : (σ → ℤ) × (τ → ℤ) → (σ ⊕ τ → ℤ) := fun c => Sum.elim c.1 c.2 with hh
  have h1 := projection_bound_of_independence complex_valuation_condition period_representation_condition_1 linear_projection_condition w N h_loc_24168 prime_exponent h_loc_5738 hN hind
  have h2 := weight_distance_map_le (IntegralFieldRealization.map fun ω => (linear_projection_condition ω + period_representation_condition_1 ω, (complex_valuation_condition ω, period_representation_condition_1 ω)))
      (P.prod (IntegralFieldRealization.map fun ω => (complex_valuation_condition ω, period_representation_condition_1 ω))) g
  have e1 : (IntegralFieldRealization.map fun ω => (linear_projection_condition ω + period_representation_condition_1 ω, (complex_valuation_condition ω, period_representation_condition_1 ω))).map g =
      IntegralFieldRealization.map fun ω i => Sum.elim (complex_valuation_condition ω) (linear_projection_condition ω + period_representation_condition_1 ω) i := by
    rw [Measure.map_map Measurable.of_discrete (measurable_of_loc lift_of_bounded_product)]
    rfl
  have e2 : (P.prod (IntegralFieldRealization.map fun ω => (complex_valuation_condition ω, period_representation_condition_1 ω))).map g = ((IntegralFieldRealization.map complex_valuation_condition).prod P).map h := by
    calc (P.prod (IntegralFieldRealization.map fun ω => (complex_valuation_condition ω, period_representation_condition_1 ω))).map g
        = ((P.prod (IntegralFieldRealization.map fun ω => (complex_valuation_condition ω, period_representation_condition_1 ω))).map Prod.swap).map
            (fun c : ((σ → ℤ) × (τ → ℤ)) × (τ → ℤ) => Sum.elim c.1.1 c.2) := by
          rw [Measure.map_map Measurable.of_discrete measurable_swap]
          rfl
      _ = ((IntegralFieldRealization.map fun ω => (complex_valuation_condition ω, period_representation_condition_1 ω)).prod P).map
            (fun c : ((σ → ℤ) × (τ → ℤ)) × (τ → ℤ) => Sum.elim c.1.1 c.2) := by
          rw [Measure.prod_swap]
      _ = (((IntegralFieldRealization.map fun ω => (complex_valuation_condition ω, period_representation_condition_1 ω)).prod P).map (Prod.map Prod.fst id)).map h := by
          rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
          rfl
      _ = (((IntegralFieldRealization.map fun ω => (complex_valuation_condition ω, period_representation_condition_1 ω)).map Prod.fst).prod (P.map id)).map h := by
          rw [Measure.map_prod_map _ _ Measurable.of_discrete measurable_id]
      _ = ((IntegralFieldRealization.map complex_valuation_condition).prod P).map h := by
          rw [Measure.map_id, Measure.map_map measurable_fst (measurable_of_loc legendre_parameter)]
          rfl
  have spe_100 : Measure.pi (fun i => exists_threshold_for_log_bound (Sum.elim z w i)) =
      ((Measure.pi fun α => exists_threshold_for_log_bound (z α)).prod P).map h := by
    rw [hh, hP, valuation_extension_hypothesis_4.map_prod_pi_sum]
    congr 1
    funext i
    cases i <;> rfl
  have h3 := weight_distance_map_le ((IntegralFieldRealization.map complex_valuation_condition).prod P) ((Measure.pi fun α => exists_threshold_for_log_bound (z α)).prod P) h
  have h4 := measure_distance_prod_le (IntegralFieldRealization.map complex_valuation_condition) (Measure.pi fun α => exists_threshold_for_log_bound (z α)) P P
  rw [weighted_family_self, add_zero] at h4
  rw [e1, e2] at h2
  rw [spe_100]
  have h5 := valuation_bound_triangle (IntegralFieldRealization.map fun ω i => Sum.elim (complex_valuation_condition ω) (linear_projection_condition ω + period_representation_condition_1 ω) i)
      (((IntegralFieldRealization.map complex_valuation_condition).prod P).map h)
    (((Measure.pi fun α => exists_threshold_for_log_bound (z α)).prod P).map h)
  linarith

theorem finite_set_condition_holds : residue_distribution_condition := by
  intro σ τ _ _ Z z π π' V Y w N I I' hV hd hY int_109 hc hN h_loc_9509
  have hermitian_coordinate_derivation := depends_on_pi_biunion int_109
  have lift_radius := depends_on_pi_biunion hY
  have double_variable_polynomial := depends_on_pi_biunion hV.1
  have dA : DependsOn (fun ω => ((fun α => Z α ω), fun β => Y β ω)) (I : Set prime_measure_index) := by
    intro x y hxy
    exact Prod.ext (hermitian_coordinate_derivation hxy) (lift_radius hxy)
  have hind := finite_coordinate_dependence_pair double_variable_polynomial dA hd.symm
  have hVl : (IntegralFieldRealization.map fun ω β => V β ω) = Measure.pi fun β => exists_threshold_for_log_bound (w β) := hV.2
  rw [hVl] at hind
  refine ⟨?_, ?_⟩
  · rintro (α | β)
    · exact hc.1 α
    · exact (PrimeLocalAnalysis.Loc.exi_114 ⟨I', hV.1 β⟩ ⟨I, hY β⟩).comp fun c => c.1 + c.2
  · have e : exists_computable_theta_level (Sum.elim Z fun β ω => V β ω + Y β ω) =
        IntegralFieldRealization.map fun ω i => Sum.elim (fun α => Z α ω) ((fun β => V β ω) + fun β => Y β ω) i := by
      unfold exists_computable_theta_level
      congr 1
      funext ω i
      cases i <;> rfl
    rw [e]
    exact local_projection_measure_estimate (fun ω α => Z α ω) (fun ω β => Y β ω) (fun ω β => V β ω) z w N π π'
        ⟨I, hermitian_coordinate_derivation⟩ ⟨I, lift_radius⟩
      ⟨I', double_variable_polynomial⟩ hN hind hc.2 h_loc_9509

end w_arith.E.RelationTerm
