import Mathlib
import P.AnalyticFamilyPolynomialProperty_M16635
import P.IsIntegralOfPrimeLocalTests_M64909

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace analytic_valuation_criterion.log_discr_le_finrank_sq_mul_sum_log_primes

open Filter Topology AnalyticFieldExtensions_1.F AnalyticFieldExtensions_1.AnalyticFamilies AnalyticFieldExtensions_1.F.MetricLimit

noncomputable section

section definable_generated_function_algebra
variable {N ℓ : ℕ} {T : ℕ → ℝ} (hT : Tendsto T IrreducibleChartCriterion atTop) {S : UltrafilterSpecialization N ℓ}
include hT

theorem specialization_growth_const (a : ℕ → ℂ) : specialization_growth_condition_2 T S fun m _ => a m := by
  simpa using analytic_extension_polynomial_condition_holds N ℓ T hT S a _ (finite_parameter_condition_holds N ℓ T hT S).1

theorem specialization_growth_finset_sum {α : Type} (s : Finset α) (f : α → ℕ → X N ℓ → ℂ) (h : ∀ i, specialization_growth_condition_2 T S (f i)) :
    specialization_growth_condition_2 T S fun m x => ∑ i ∈ s, f i m x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using specialization_growth_const hT fun _ => 0
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using analytic_polynomial_holds N ℓ T hT S _ _ (h i) ih

theorem specialization_growth_sum {α : Type} (s : Finset α) (f : α → ℕ → X N ℓ → ℂ) (h : ∀ i, specialization_growth_condition_2 T S (f i)) :
    specialization_growth_condition_2 T S fun m x => ∏ i ∈ s, f i m x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using specialization_growth_const hT fun _ => 1
  | insert i s hi ih => simpa only [Finset.prod_insert hi] using analytic_field_extension_property_3 N ℓ T hT S _ _ (h i) ih

theorem specialization_growth_eval {ι : Type} [Fintype ι] (u : ℕ → X N ℓ → ι → ℂ) (h : ∀ e, specialization_growth_condition_2 T S fun m x => u m x e)
    (P : ℕ → MvPolynomial ι ℂ) {δ : ℕ} (hP : ∀ m, (P m).totalDegree ≤ δ) :
    specialization_growth_condition_2 T S fun m x => MvPolynomial.eval (u m x) (P m) := by
  classical
  have h1 : ∀ m x, MvPolynomial.eval (u m x) (P m) = ∑ μ ∈ Finset.Icc 0 (Finsupp.equivFunOnFinite.symm
      fun _ : ι => δ), (P m).coeff μ * ∏ e, ∏ _i ∈ Finset.range (μ e), u m x e := fun m x => by
    simp only [Finset.prod_const, Finset.card_range]
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_subset (fun μ hμ => Finset.mem_Icc.mpr ⟨bot_le, fun e => ?_⟩) fun μ _ hμ => by
      rw [MvPolynomial.notMem_support_iff.mp hμ, zero_mul]
    exact ((MvPolynomial.monomial_le_degreeOf e hμ).trans (MvPolynomial.degreeOf_le_totalDegree _ e)).trans (hP m)
  simp only [h1]
  exact specialization_growth_finset_sum hT _ _ fun μ => analytic_extension_polynomial_condition_holds N ℓ T hT S _ _ (specialization_growth_sum hT _ _ fun e => specialization_growth_sum hT _ _ fun _ => h e)

end definable_generated_function_algebra

theorem specialization_growth_of_analytic_at {N k : ℕ} {T : ℕ → ℝ} (hT : ∀ m, 1 ≤ T m) {S : UltrafilterSpecialization N 0} {z : ℕ → Fin k → ℂ} {p : Fin k → ℂ}
    (hz : Tendsto z IrreducibleChartCriterion (𝓝 p)) (q : Fin k → Fin N) {F : (Fin k → ℂ) → ℂ} (hF : AnalyticAt ℂ F p) :
    specialization_growth_condition_2 T S fun m x => F fun j => z m j + x.1 (q j) := by
  refine ⟨⟨k, 0, fun m => z m - p, fun _ => Fin.elim0, Fin.elim0, fun _ j => j.elim0,
    tendsto_sub_nhds_zero_iff.mpr hz⟩, fun w => F fun j => p j + w.1 j + w.2.2 (q j),
    fun C => Eventually.of_forall fun m x _ => (pi_norm_le_iff_of_nonneg
      (Real.rpow_nonneg (zero_le_one.trans (hT m)) _)).mpr fun j => j.elim0, ?_, fun _ => 1,
    fun _ => one_ne_zero, Eventually.of_forall fun m x _ => Eventually.of_forall fun y => by simp [HomogeneousEliminationData.arg]⟩
  refine hF.comp_of_eq (AnalyticAt.pi fun j => (analyticAt_const.add ?_).add ?_) (funext fun j => by simp)
  · exact ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℂ (Fin k → ℂ)
      ((Fin 0 → ℂ) × (Fin N → ℂ)))).analyticAt _
  · exact ((ContinuousLinearMap.proj (q j)).comp ((ContinuousLinearMap.snd ℂ (Fin 0 → ℂ) (Fin N → ℂ)).comp
      (ContinuousLinearMap.snd ℂ (Fin k → ℂ) _))).analyticAt _

variable {k c e : ℕ} (Z : Set (Fin k → ℂ)) (β : Fin e → ℂ) (ρ : ℝ) (T : ℕ → ℝ) (a : ℕ → Fin c → Fin k → ℂ)

abbrev exists_generators_and_derivations : ProjectiveImageCriterion where
  K := k
  ι := Fin c × Fin e
  L := Fin c
  CanonicalAnticommutationRelations m d ζ := ζ ∈ Z ∧ ∀ l, ∑ j, a m l j * ζ j = ∑ r, β r * d (l, r)
  PairedRepresentationBounds m d ζ := ζ ∈ Z ∧ ‖ζ‖ ≤ ρ ∧ (∀ u, |(d u : ℝ)| ≤ T m) ∧ ∀ l, ∑ j, a m l j * ζ j = ∑ r, β r * (d (l, r) : ℂ)
  R l m ζ := MvPolynomial.C (∑ j, a m l j * ζ j) - ∑ r, MvPolynomial.monomial (Finsupp.single (l, r) 1) (β r)

theorem exists_affine_relation_system_2 : (exists_generators_and_derivations Z β ρ T a).AffineRelationSystem := by
  have h : ∀ (l : Fin c) (w : ℂ) (d : Fin c × Fin e → ℂ), MvPolynomial.eval d (MvPolynomial.C w -
      ∑ r, MvPolynomial.monomial (Finsupp.single (l, r) 1) (β r)) = w - ∑ r, β r * d (l, r) :=
    fun l w d => by simp [MvPolynomial.eval_monomial]
  refine ⟨fun l m ζ => (MvPolynomial.totalDegree_sub _ _).trans (max_le ((MvPolynomial.totalDegree_C _).trans_le zero_le_one)
    (MvPolynomial.totalDegree_finsetSum_le fun r _ => (MvPolynomial.totalDegree_monomial_le _ _).trans
      (by simp))), fun m d ζ h1 l => (h _ _ _).trans (sub_eq_zero.mpr (h1.2 l)),
    fun m d d' ζ ζ' h1 h2 h3 => ⟨h1.1, h1.2.1, h2.2.2.1, fun l => sub_eq_zero.mp ((h _ _ _).symm.trans (h3 l))⟩⟩

theorem generator_image_growth (int_109 : complex_locus_condition Z) : projective_image_growth_condition_1 (exists_generators_and_derivations Z β ρ T a) T := by
  intro S g hT hR hB _ Pm δ hδ hP
  classical
  have adj_101 : ∀ m, (T m : ℂ) ≠ 0 := fun m => by exact_mod_cast (zero_lt_one.trans_le (hT.2 m)).ne'
  have pol_110 : ∀ m (η : ℝ), 0 < η → 1 ≤ T m ^ η := fun m η h => Real.one_le_rpow (hT.2 m) h.le
  have hρ : ∀ᶠ m in IrreducibleChartCriterion, ∀ x ∈ S m, ∀ j, ‖x.1 j‖ ≤ |ρ| := hR.mono fun m hm x hx j =>
    ((norm_le_pi_norm _ j).trans (hm x hx).1.2.1).trans (le_abs_self ρ)
  obtain ⟨GeometricallyPrimeLinearPresentation, ⟨q⟩⟩ := Finite.exists_equiv_fin ((Fin c × Fin e) ⊕ Fin k)
  let φ : Fin GeometricallyPrimeLinearPresentation → ℕ → X k 0 → ℂ := fun i m x => Sum.elim (fun u => (g m x u : ℂ) / T m) x.1 (q.symm i)
  obtain ⟨S', x0, η, hS, hB', hη, h0, h1⟩ := AnalyticFieldExtensions_1.GL.AbsoluteValueBasis.general_linear_finite_bound AnalyticFieldExtensions_1.F.AnalyticDifferential_3.analytic_polynomial_regularity_holds
    AnalyticFieldExtensions_1.F.AnalyticDifferential_3.analytic_extension_finset_condition _ T hT S GeometricallyPrimeLinearPresentation φ (fun i η hη => ⟨1 + |ρ|, (hR.and hρ).mono fun m hm =>
      ⟨0, fun x hx => by
        refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (pol_110 m η hη))
        obtain ⟨u | j, rfl⟩ := q.surjective i <;> simp only [φ, Equiv.symm_apply_apply, sub_zero]
        · refine le_add_of_le_of_nonneg ?_ (abs_nonneg ρ)
          rw [Sum.elim_inl, norm_div, Complex.norm_intCast, Complex.norm_real]
          exact div_le_one_of_le₀ (((hm.1 x hx).1.2.2.1 u).trans (le_abs_self _)) (norm_nonneg _)
        · exact le_add_of_nonneg_of_le zero_le_one (hm.2 x hx j)⟩⟩) hB
  have hR' := power_series_condition_restrict hR hS
  obtain ⟨p, -, hp⟩ := (isCompact_closedBall (0 : Fin k → ℂ) ρ).ultrafilter_le_nhds
    ((hyperfilter ℕ).map fun m => (x0 m).1) (le_principal_iff.mpr ((h0.and hR').mono fun m hm =>
      mem_closedBall_zero_iff.mpr (hm.2 _ hm.1).1.2.1))
  replace hp : Tendsto (fun m => (x0 m).1) IrreducibleChartCriterion (𝓝 p) := hp
  obtain ⟨N, F, hF, hU⟩ := int_109 p
  have h2 : ∀ᶠ m in IrreducibleChartCriterion, ∀ x ∈ S' m, ‖fun i => φ i m x - φ i m (x0 m)‖ ≤ T m ^ (-η) :=
    (eventually_all.mpr h1).mono fun m hm x hx => (pi_norm_le_iff_of_nonneg
      (Real.rpow_nonneg (zero_le_one.trans (hT.2 m)) _)).mpr fun i => hm i x hx
  have h3 : ∀ᶠ m in IrreducibleChartCriterion, ∀ x ∈ S' m, (∀ i, F i x.1 = 0) ∧ ∀ᶠ ζ in 𝓝 x.1, (∀ i, F i ζ = 0) → ζ ∈ Z := by
    obtain ⟨ε, hε, hU⟩ := Metric.eventually_nhds_iff.mp hU
    filter_upwards [eventually_all.mpr h1, hR', Metric.tendsto_nhds.mp hp _ (half_pos hε),
      ((tendsto_rpow_neg_atTop hη).comp hT.1).eventually_lt_const (half_pos hε)] with m e1 e2 spe_100 finite_prime_condition_of_max_valuation_diff x hx
    refine hU (((dist_triangle _ (x0 m).1 _).trans_lt (add_lt_add ((dist_pi_lt_iff (half_pos hε)).mpr
      fun j => ?_) spe_100)).trans_eq (add_halves ε)) (e2 x hx).1.1
    simpa [φ, dist_eq_norm] using (e1 (q (.inr j)) x hx).trans_lt finite_prime_condition_of_max_valuation_diff
  obtain ⟨nonarchimedean_sum_le_one_mul, ⟨r⟩⟩ := Finite.exists_equiv_fin ((Fin c × Fin e) ⊕ Fin c ⊕ Fin N)
  let valuation_matrix_structure : ℕ → X GeometricallyPrimeLinearPresentation 0 → Fin c × Fin e → ℂ := fun m y u => g m (x0 m) u + T m * y.1 (q (.inl u))
  let matrix_entry_mem_valuation_ring : ℕ → X GeometricallyPrimeLinearPresentation 0 → Fin k → ℂ := fun m y j => (x0 m).1 j + y.1 (q (.inr j))
  let f : (Fin c × Fin e) ⊕ Fin c ⊕ Fin N → ℕ → X GeometricallyPrimeLinearPresentation 0 → ℂ := Sum.elim
    (fun u m y => MvPolynomial.eval (valuation_matrix_structure m y) (Pm u m)) (Sum.elim
      (fun l m y => ∑ j, a m l j * matrix_entry_mem_valuation_ring m y j + -1 * ∑ s, β s * valuation_matrix_structure m y (l, s)) fun i m y => F i (matrix_entry_mem_valuation_ring m y))
  let emb : ℕ → X k 0 → X GeometricallyPrimeLinearPresentation 0 := fun m x => (fun i => φ i m x - φ i m (x0 m), 0)
  have hg : ∀ m x, valuation_matrix_structure m (emb m x) = nat_matrix_cast (g m x) := fun m x => funext fun u => by
    have := adj_101 m
    simp only [valuation_matrix_structure, emb, φ, nat_matrix_cast, Equiv.symm_apply_apply, Sum.elim_inl]; field_simp; ring
  have hz : ∀ m x, matrix_entry_mem_valuation_ring m (emb m x) = x.1 := fun m x => funext fun j => by simp [matrix_entry_mem_valuation_ring, emb, φ]
  have im : ∀ {P : ℕ → X GeometricallyPrimeLinearPresentation 0 → Prop}, power_series_evaluation_condition S' (fun m x => P m (emb m x)) →
      power_series_evaluation_condition (EmbeddingParameters.induced_specialization (M := exists_generators_and_derivations Z β ρ T a) ⟨GeometricallyPrimeLinearPresentation, 0, 0, nonarchimedean_sum_le_one_mul, emb, valuation_matrix_structure, matrix_entry_mem_valuation_ring, fun i => f (r.symm i), fun _ => 0,
        fun u => q (.inl u), fun m => g m (x0 m), Fin.elim0⟩ S') P := fun h => h.mono fun m hm y hy => by
    obtain ⟨x, hx, rfl⟩ := (@Finset.mem_image _ _ (_) _ _ _).mp hy
    exact hm x hx
  refine ⟨S', ⟨GeometricallyPrimeLinearPresentation, 0, 0, nonarchimedean_sum_le_one_mul, emb, valuation_matrix_structure, matrix_entry_mem_valuation_ring, fun i => f (r.symm i), fun _ => 0, fun u => q (.inl u),
    fun m => g m (x0 m), Fin.elim0⟩, hS, hB', fun m x _ y _ h => ?_, ⟨η, hη, im h2⟩, fun i => ?_, fun i => im ?_,
    fun u => ⟨r (.inl u), fun m y => by simp [f]⟩, fun m x _ => hg m x, fun m x _ => hz m x,
    fun u v h => Sum.inl_injective (q.injective h), fun _ _ _ => rfl,
    ⟨0, .of_forall fun m => ⟨(x0 m).1, (LinearMap.funLeft ℂ ℂ fun j => q (.inr j)).comp (LinearMap.fst ℂ _ _),
      fun _ => rfl, fun y => ?_⟩⟩, fun _ _ => Subsingleton.elim _ _, ?_,
    fun κ h => absurd (Subsingleton.elim _ _) h, le_rfl, .of_forall fun _ _ _ _ _ => rfl,
    fun _ => ⟨0, .of_forall fun m y y' => (pi_norm_le_iff_of_nonneg (by rw [Real.rpow_zero]; positivity)).mpr
      fun j => j.elim0⟩,
    im (h3.mono fun m hm x hx => ?_), .of_forall fun m y _ => .of_forall fun y' _ _ h4 h5 => ?_⟩
  · exact Prod.ext ((hz m x).symm.trans ((congrArg (matrix_entry_mem_valuation_ring m) h).trans (hz m y))) (Subsingleton.elim _ _)
  · have g1 := fun S u => analytic_polynomial_holds GeometricallyPrimeLinearPresentation 0 T hT.1 S _ _ (specialization_growth_const hT.1 fun m => (g m (x0 m) u : ℂ))
      (analytic_extension_polynomial_condition_holds GeometricallyPrimeLinearPresentation 0 T hT.1 S (fun m => T m) _ ((finite_parameter_condition_holds GeometricallyPrimeLinearPresentation 0 T hT.1 S).2 (q (.inl u))))
    show specialization_growth_condition_2 T _ (f (r.symm i))
    rcases r.symm i with u | l | i
    · exact specialization_growth_eval hT.1 valuation_matrix_structure (g1 _) _ (hδ u)
    · exact analytic_polynomial_holds GeometricallyPrimeLinearPresentation 0 T hT.1 _ _ _ (specialization_growth_finset_sum hT.1 _ _ fun j => analytic_extension_polynomial_condition_holds GeometricallyPrimeLinearPresentation 0 T hT.1 _ _ _
        (analytic_polynomial_holds GeometricallyPrimeLinearPresentation 0 T hT.1 _ _ _ (specialization_growth_const hT.1 _) ((finite_parameter_condition_holds GeometricallyPrimeLinearPresentation 0 T hT.1 _).2 _)))
        (analytic_extension_polynomial_condition_holds GeometricallyPrimeLinearPresentation 0 T hT.1 _ (fun _ => -1) _ (specialization_growth_finset_sum hT.1 _ _ fun s =>
          analytic_extension_polynomial_condition_holds GeometricallyPrimeLinearPresentation 0 T hT.1 _ (fun _ => β s) _ (g1 _ _)))
    · exact specialization_growth_of_analytic_at hT.2 hp _ (hF i)
  · show power_series_evaluation_condition S' fun m x => f (r.symm i) m (emb m x) = 0
    rcases r.symm i with u | l | i <;> simp only [f, Sum.elim_inl, Sum.elim_inr, hg, hz]
    · exact power_series_condition_restrict (hP u) hS
    · exact hR'.mono fun m hm x hx => by simp [(hm x hx).1.2.2.2 l, nat_matrix_cast]
    · exact h3.mono fun m hm x hx => (hm x hx).1 i
  · rw [Real.rpow_zero, one_mul]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => (norm_le_pi_norm y.1 _).trans (norm_fst_le y)
  · rw [show AnalyticFieldExtensions_1.GL.Loc T S = ⊤ from eq_top_iff.mpr fun μ _ η hη => ⟨∑ j, |(μ j : ℝ)| * |ρ|,
      hρ.mono fun m hm => ⟨0, fun x hx => by
        refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (pol_110 m η hη))
        rw [sub_zero]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => (abs_mul _ _).trans_le
          (mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans (hm x hx j)) (abs_nonneg _)))⟩⟩]
    simp
  · have g1 : Tendsto (matrix_entry_mem_valuation_ring m) (𝓝 (emb m x)) (𝓝 x.1) := Continuous.tendsto' (by fun_prop) _ _ (hz m x)
    refine (g1.eventually (hm x hx).2).mono fun y hy h4 _ => ⟨hy fun i => ?_, fun l => ?_⟩
    · simpa [f] using h4 (r (.inr (.inr i)))
    · simpa [f, add_neg_eq_zero] using h4 (r (.inr (.inl l)))
  · refine Prod.ext (funext fun i => ?_) (Subsingleton.elim _ _)
    obtain ⟨u | j, rfl⟩ := q.surjective i
    · exact mul_left_cancel₀ (adj_101 m) (add_left_cancel (congrFun h4 u))
    · exact add_left_cancel (congrFun h5 j)

theorem finite_index_bound_18 : affine_locus_parameter_of_large_finset := by
  intro k c e Z β ρ ε int_109 hε
  classical
  by_contra eva_108
  push Not at eva_108
  choose T hT a Adj_101 h_mem_2392 hc hA using fun m : ℕ => eva_108 m
  choose G hG using fun m ζ h => (h_mem_2392 m ζ h).2.2
  refine analytic_extension_of_exponential_coordinates AnalyticFieldExtensions_1.GL.MatrixRange_1.analytic_linear_group_condition AnalyticContinuation.analytic_family_polynomial_condition AnalyticContinuation.analytic_family_degree_bound AnalyticContinuation.analytic_level_subgroup
    AnalyticExtensions_1.analytic_family_evaluation AnalyticExtensions_1.analytic_family_specialization AnalyticExtensions_1.analytic_family_polynomial_bound AnalyticContinuation.analytic_family_coordinate_condition AnalyticContinuation.analytic_family_polynomial_condition_2
    AnalyticExtensions_1.analytic_family_polynomial_criterion AnalyticExtensions_1.exponential_coordinate_list_holds _ (fun m => max (T m) m) (exists_affine_relation_system_2 Z β ρ _ a) AnalyticFieldExtensions_1.local_derivation_condition.analytic_polynomial_hypothesis_holds_2
    AnalyticFieldExtensions_1.B.InvariantPairHypotheses.analytic_field_polynomial_criterion AnalyticDifferential_3.analytic_polynomial_regularity_holds AnalyticDifferential_3.analytic_extension_finset_condition (generator_image_growth Z β ρ _ a int_109)
    (fun m => (Adj_101 m).image fun z => (z, 0)) (fun m x => if h : x.1 ∈ Adj_101 m then G m x.1 h else 0)
    ⟨tendsto_atTop_mono (fun m => le_max_right _ _) (tendsto_natCast_atTop_atTop.mono_left
      Nat.hyperfilter_le_atTop), fun m => (hT m).trans (le_max_left _ _)⟩
    (.of_forall fun m x hx => ?_) ⟨min ε 1, lt_min hε one_pos, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    simp only [dif_pos hz]
    exact ⟨⟨(h_mem_2392 m z hz).1, (h_mem_2392 m z hz).2.1, fun u => ((hG m z hz).1 u).trans (le_max_left _ _),
      (hG m z hz).2⟩, hA m z hz⟩
  · filter_upwards [(eventually_ge_atTop 1).filter_mono Nat.hyperfilter_le_atTop] with m hm
    rw [Finset.card_image_of_injective _ fun z w h => (Prod.ext_iff.mp h).1]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h1 : 1 ≤ T m ^ ε := Real.one_le_rpow (hT m) hε.le
    refine le_trans ?_ (hc m).le
    rcases le_total (T m) (m : ℝ) with h | h
    · rw [max_eq_right h]
      exact ((Real.rpow_le_rpow_of_exponent_le hm1 (min_le_right _ _)).trans_eq (Real.rpow_one _)).trans
        (le_mul_of_one_le_right (by linarith) h1)
    · rw [max_eq_left h]
      exact (Real.rpow_le_rpow_of_exponent_le (hT m) (min_le_left _ _)).trans
        (le_mul_of_one_le_left (by linarith) hm1)

theorem exists_dvd_of_box_dimension_2 : ∀ E, exists_dvd_of_box_dimension E := by
  intro E n IndependentResidueFamily p
  let HolomorphicCoordinatePair : ((Fin n → ℂ) → ℂ) → Prop := fun g => ∃ w : (Fin n → ℂ) → ℂ, AnalyticAt ℂ w p ∧
    AnalyticAt ℂ (fun ζ => w ζ * g ζ) p ∧ ∀ ζ, (∀ i, ζ i ∉ E.L.lattice) → w ζ ≠ 0
  have hp : ∀ i, AnalyticAt ℂ (fun ζ : Fin n → ℂ => ζ i) p := fun i =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i).analyticAt p
  have h1 : ∀ (f : ℂ → ℂ) (i : Fin n), Meromorphic f → AnalyticOnNhd ℂ f E.L.latticeᶜ → HolomorphicCoordinatePair fun ζ => f (ζ i) := by
    intro f i h h'
    by_cases hi : p i ∈ E.L.lattice
    · obtain ⟨k, hk⟩ := h (p i)
      exact ⟨fun ζ => (ζ i - p i) ^ k, ((hp i).sub analyticAt_const).pow k, hk.comp_of_eq (hp i) rfl,
        fun ζ hζ => pow_ne_zero _ (sub_ne_zero.mpr fun e => hζ i (e ▸ hi))⟩
    · exact ⟨fun _ => 1, analyticAt_const, analyticAt_const.mul ((h' _ hi).comp_of_eq (hp i) rfl),
        fun _ _ => one_ne_zero⟩
  have h2 : ∀ G : MvPolynomial (Fin n ⊕ Fin n) ℚ,
      HolomorphicCoordinatePair fun ζ => MvPolynomial.aeval (Sum.elim (fun i => period_coordinate_eq_ratio E (ζ i)) fun i => weierstrass_function_component E (ζ i)) G := by
    intro G
    induction G using MvPolynomial.induction_on with
    | C a => exact ⟨fun _ => 1, analyticAt_const, by simpa using analyticAt_const, fun _ _ => one_ne_zero⟩
    | add G H hG hH =>
      obtain ⟨w, a1, a2, a3⟩ := hG
      obtain ⟨v, evr_100, blm_100, def_100⟩ := hH
      refine ⟨w * v, a1.mul evr_100, ((a2.mul evr_100).add (a1.mul blm_100)).congr (.of_forall fun ζ => ?_),
        fun ζ h => mul_ne_zero (a3 ζ h) (def_100 ζ h)⟩
      simp only [Pi.add_apply, Pi.mul_apply, map_add]; ring
    | mul_X G i hG =>
      obtain ⟨w, a1, a2, a3⟩ := hG
      obtain ⟨v, evr_100, blm_100, def_100⟩ : HolomorphicCoordinatePair fun ζ => Sum.elim (fun i => period_coordinate_eq_ratio E (ζ i)) (fun i => weierstrass_function_component E (ζ i)) i := by
        rcases i with i | i
        · exact h1 (period_coordinate_eq_ratio E) i (fun z => (E.L.meromorphic_weierstrassP z).add (.const _ _))
            (E.L.analyticOnNhd_weierstrassP.add analyticOnNhd_const)
        · exact h1 (weierstrass_function_component E) i (fun z => (E.L.meromorphic_derivWeierstrassP z).div (.const _ _))
            E.L.analyticOnNhd_derivWeierstrassP.div_const
      refine ⟨w * v, a1.mul evr_100, (a2.mul blm_100).congr (.of_forall fun ζ => ?_),
        fun ζ h => mul_ne_zero (a3 ζ h) (def_100 ζ h)⟩
      simp only [Pi.mul_apply, map_mul, MvPolynomial.aeval_X]; ring
  choose w _ h3 h4 using h2
  refine ⟨_, _, fun i => h3 (IndependentResidueFamily.equivFin.symm i), .of_forall fun ζ hζ =>
    ⟨fun i => mul_eq_zero_of_right _ (hζ.2 _ (IndependentResidueFamily.equivFin.symm i).2), ?_⟩⟩
  refine (eventually_all.mpr fun i => (continuous_apply i).continuousAt.eventually
    (E.L.isClosed_lattice.isOpen_compl.mem_nhds (hζ.1 i))).mono fun ζ' h5 abv_100 => ⟨h5, fun G hG => ?_⟩
  have h7 := abv_100 (IndependentResidueFamily.equivFin ⟨G, hG⟩)
  rw [Equiv.symm_apply_apply] at h7
  exact (mul_eq_zero.mp h7).resolve_left (h4 G ζ' h5)

end

end analytic_valuation_criterion.log_discr_le_finrank_sq_mul_sum_log_primes
