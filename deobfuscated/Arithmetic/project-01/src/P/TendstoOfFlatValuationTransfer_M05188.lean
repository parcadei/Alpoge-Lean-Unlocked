import P.IsIntegralOfPrimeLocalTests_M62199
set_option autoImplicit false

noncomputable section
open Filter Topology MeasureTheory
open scoped ContDiff
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector
namespace ProjectiveVarieties_1.centralizes_rational_vector
namespace ContinuousIntegral_2
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : ExteriorOperatorData n V} {Z : CompactChartedSpace n}

theorem differential_anticommutes_with_action {f g : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] g) : G.deriv_adjoint_exponential f y = G.deriv_adjoint_exponential g y := by
  simp only [ExteriorOperatorData.deriv_adjoint_exponential, ExteriorOperatorData.transform_function_at, ExteriorOperatorData.extend_finsupp_equiv, dependent_pair_germ_bound, exists_simple_lie_algebra_realization, h.fderiv_eq]

theorem adjoin_right_coordinate_eq_one (y : E n) : G.deriv_adjoint_exponential (fun _ => 0) y = 0 := by
  simp [ExteriorOperatorData.deriv_adjoint_exponential, ExteriorOperatorData.transform_function_at, ExteriorOperatorData.extend_finsupp_equiv, dependent_pair_germ_bound, exists_simple_lie_algebra_realization]

variable [FiniteDimensional ℂ V] (C : DifferentialHypotheses) (K : ProjectiveImageCriterion G Z) {c : AnalyticLocalSection n Z.M} (sc : is_regular_section c) {A : Set (E n)} (a : A ⊆ c.target)
include C sc a

theorem exists_column_choice_for_det_product (s s' : K.S) {F g : E n → V} (z : ∀ x ∉ c.source, K.ι s' x = 0) (r : ∀ y ∈ c.target, G.rep (K.ι s') c y = g y) (symmetric_shear_conjugation : ∀ y ∉ A, g y = 0)
    (hF : ∀ y ∈ A, G.rep (K.ι s) c y = F y) : K.P.Q s s' = ∫ y, G.q (F y) (g y) := by
  have e1 : ∫ x in c.source, G.q (K.ι s x) (K.ι s' x) / (Z.g x).det ∂K.μ = ∫ x, G.q (K.ι s x) (K.ι s' x) / (Z.g x).det ∂K.μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x m => by rw [z x m, map_zero, zero_div]
  have e2 := ((C.NormContinuity_2 n V G Z).1 _ _ ((K.range _).1 ⟨s, rfl⟩) ((K.range _).1 ⟨s', rfl⟩)).2 K.μ K.compact_chart_density_gluing c sc _ Set.Subset.rfl c.open_source.measurableSet
  have spe_100 : ∫ y in c.target, G.q (F y) (g y) = ∫ y, G.q (F y) (g y) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y m => by rw [symmetric_shear_conjugation y fun w => m (a w), map_zero]
  rw [c.image_source_eq_target] at e2
  refine ((C.ContinuousDifferentiation n V G Z K).2.2.2.2.2.2.2.1 s s').trans (e1.symm.trans (e2.trans (Eq.trans (setIntegral_congr_fun c.open_target.measurableSet fun y m => ?_) spe_100)))
  change G.q (G.rep (K.ι s) c y) (G.rep (K.ι s') c y) = G.q (F y) (g y)
  by_cases w : y ∈ A
  · rw [r y m, hF y w]
  · rw [r y m, symmetric_shear_conjugation y w, map_zero, map_zero]

theorem tendsto_of_flat_valuation_transfer (u v : K.S) {f : E n → V} (t : supported_on A f) (e : K.ι v = G.ext c f) : K.P.Q (K.d u) v = -K.P.Q u (K.d v) := by
  have R := C.D2 n V G Z
  have exists_uniform_power_eq := (R.2.2.1 _ ((K.range _).1 ⟨u, rfl⟩)).2 c sc
  have is_analytic_over_of_involution_preserving := (R.2.2.1 _ ((K.range _).1 ⟨v, rfl⟩)).2 c sc
  obtain ⟨-, x1, deformed_anticommutator⟩ := R.2.2.2 c A f sc a t
  rw [← e] at x1 deformed_anticommutator
  obtain ⟨A₁, k, i, l⟩ := exists_compact_between t.1 c.open_target a
  obtain ⟨A', f', t', e'⟩ := (C.intermediate_field_property_2.2 n V A₁ c.target (G.rep (K.ι u) c) k c.open_target l fun y m => (exists_uniform_power_eq y m).1.contDiffWithinAt).1
  rw [exists_column_choice_for_det_product C K sc a (K.d u) v (F := G.deriv_adjoint_exponential f') (g := f) (fun x m => by rw [e]; exact Set.indicator_of_notMem m _) x1 t.2.2 fun y m => by
      rw [K.d_eq, (exists_uniform_power_eq y (a m)).2]
      exact differential_anticommutes_with_action (mem_of_superset (mem_interior_iff_mem_nhds.1 (i m)) fun z w => (e' z w).symm),
    exists_column_choice_for_det_product C K sc a u (K.d v) (F := f') (g := G.deriv_adjoint_exponential f) (fun x m => by rw [K.d_eq, deformed_anticommutator]; exact Set.indicator_of_notMem m _) (fun y m => by
      rw [K.d_eq, (is_analytic_over_of_involution_preserving y m).2]
      exact differential_anticommutes_with_action (mem_of_superset (c.open_target.mem_nhds m) x1)) (fun y m => (differential_anticommutes_with_action (mem_of_superset (t.1.isClosed.isOpen_compl.mem_nhds m) t.2.2)).trans (adjoin_right_coordinate_eq_one y))
      fun y m => (e' y (interior_subset (i m))).symm]
  exact C.indexed_polynomial_row n V G A' A f' f t' t

end ContinuousIntegral_2

theorem continuous_differential_of_hypotheses : DifferentialHypotheses → differentiability_condition_1 := by
  intro C n V _ _ _ G Z K u v
  have R := C.D2 n V G Z
  obtain ⟨m, x, A, χ, P, -⟩ := C.intermediate_field_property_2.1 n Z (fun x => chartAt (E n) x) (fun _ => Set.univ) fun x => ⟨Z.integral_of_derivation_valuation_bounds x, mem_chart_source _ x, univ_mem⟩
  generalize (fun l => chartAt (E n) (x l)) = c at P
  have sc : ∀ l, is_regular_section (c l) := fun l => ((C.D1 n Z).1 _ (P.integral_of_derivation_valuation_bounds l)).1
  have t : ∀ l, supported_on (A l) fun y => χ l y ^ 2 • G.rep (K.ι v) (c l) y := fun l =>
    (C.intermediate_field_property_2.2 n V (A l) (c l).target (G.rep (K.ι v) (c l)) (P.test l).1 (c l).open_target (P.sub l) fun y w =>
      ((R.2.2.1 _ ((K.range _).1 ⟨v, rfl⟩)).2 _ (sc l) y w).1.contDiffWithinAt).2 ℝ V (ContinuousLinearMap.lsmul ℝ ℝ) (fun y => χ l y ^ 2)
        ⟨(P.test l).1, (P.test l).2.1.pow 2, fun y w => by simp only [(P.test l).2.2 y w, zero_pow two_ne_zero]⟩
  choose s hs using fun l => (K.range _).2 (R.2.2.2 (c l) (A l) _ (sc l) (P.sub l) (t l)).1
  have e : v = ∑ l, s l := K.inj (funext fun z => by
    rw [map_sum, Finset.sum_apply, ← one_smul ℝ (K.ι v z), ← P.sum z, Finset.sum_smul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hs, ExteriorOperatorData.ext]
    by_cases w : z ∈ (c l).source
    · rw [Set.indicator_of_mem w, Set.indicator_of_mem w, ContinuousLinearMap.map_smul_of_tower, ← ((R.1 _ z).2 _ (sc l) w).1]
    · rw [Set.indicator_of_notMem w, Set.indicator_of_notMem w, zero_smul])
  have h := fun l => ContinuousIntegral_2.tendsto_of_flat_valuation_transfer C K (sc l) (P.sub l) u (s l) (t l) (hs l)
  have q : ∀ (a : K.S) (b : Fin m → K.S), K.P.Q a (∑ l, b l) = ∑ l, K.P.Q a (b l) := fun a b => by simp only [ComplexOperatorData.Q, map_sum, inner_sum]
  clear hs t
  rw [e, map_sum, q, q, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun l _ => h l

end ProjectiveVarieties_1.centralizes_rational_vector
