import Mathlib
import P.ExistsFixedTripotentOfIdempotent_M34023
import P.ValueDirectSumGeLogCard_M30706

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_2.B

open Filter Topology MvPolynomial
open AnalyticFieldExtensions_1.Z (analytic_on_complex_ball analytic_parameter_space)

noncomputable section

theorem exists_analytic_coordinate_family {n : ℕ} (k : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (J T1 I : Finset (Fin n))
    (hP : AlgebraicCoordinateData k x J T1 I) :
    ∃ z : Fin n → analytic_on_complex_ball, (∀ i s, 0 < ((z i : analytic_parameter_space → ℂ) s).im) ∧
      (∀ i, (fun s => AnalyticFieldExtensions_1.complex_differential_factor ((z i : analytic_parameter_space → ℂ) s)) ∈ analytic_on_complex_ball) ∧
      (∀ G : MvPolynomial (Fin n) k,
        (∀ s, aeval (fun i => AnalyticFieldExtensions_1.complex_differential_factor ((z i : analytic_parameter_space → ℂ) s)) G = 0) ↔ aeval x G = 0) ∧
      (∀ i ∈ I, ∃ u v : ℂ, ∀ s : analytic_parameter_space, (z i : analytic_parameter_space → ℂ) s = u + v * ((s : ℝ) : ℂ)) ∧
      ∀ i, (∃ c, ∀ s, (z i : analytic_parameter_space → ℂ) s = c) ↔ i ∈ J := by
  classical
  have : Countable k := hP.lie_102
  have hp : ∀ i, ∃ p : ℂ, 0 < p.im ∧ AnalyticFieldExtensions_1.complex_differential_factor p = x i := fun i => by
    obtain ⟨τ, hτ⟩ := EllipticFunctionArithmetic.J.mutual_dependence_and_separation (x i)
    exact ⟨τ, τ.im_pos, (dif_pos τ.im_pos).trans hτ⟩
  choose p p1 p2 using hp
  have blo_104 : ∀ i, i ∉ J → ¬ IsAlgebraic ℚ (x i) := fun i hi h => hi ((hP.mem i).2 (h.tower_top k))
  have hIJ : ∀ i ∈ I, i ∉ J := fun i hi hJi => hP.ind.transcendental ⟨i, hi⟩ ((hP.mem i).1 hJi)
  have h_loc_5449 : ∀ i, i ∉ J → deriv AnalyticFieldExtensions_1.complex_differential_factor (p i) ≠ 0 := fun i hi h =>
    blo_104 i hi (by simpa [p2] using differential_continuity_condition_7.scale_growth_condition.algebraic_differential_factor (p1 i) h)
  have halg : ∀ i, IsAlgebraic (IntermediateField.adjoin k (Set.range fun i : I => x i)) (x i) := fun i => by
    have := hP.alg i
    rwa [Set.image_eq_range] at this
  obtain ⟨μ, hμ⟩ : ∃ μ : I → ℂ, LinearIndependent (IntermediateField.adjoin k (Set.range x)) μ := by
    have h2 : Countable (IntermediateField.adjoin k (Set.range x)) := Cardinal.mk_le_aleph0_iff.1
      ((IntermediateField.cardinalMk_adjoin_le _ _).trans (by simp))
    obtain ⟨t, ht⟩ := AnalyticFieldExtensions_1.Z.IntermediateFieldPolynomials_2.analytic_field_extension_criterion_1 ((IntermediateField.adjoin k (Set.range x)).restrictScalars ℚ) h2
      (Fintype.card I)
    exact ⟨_, (ht.comp _ (Fintype.equivFin I).injective).linearIndependent⟩
  have coefficient_linear_map_3 : ∀ a b : ℂ, AnalyticAt ℂ (fun u => a + b * u) 0 := fun a b => by fun_prop
  obtain ⟨g, g1, g2, lift_compatibility_of_intertwining⟩ := AnalyticFieldExtensions_2.A.algebraic_coordinates_of_basis (K := k) x I hP.ind halg
    (fun i u => AnalyticFieldExtensions_1.complex_differential_factor (p i + μ i / deriv AnalyticFieldExtensions_1.complex_differential_factor (p i) * u)) fun i =>
      ⟨(differential_continuity_condition_7.scale_growth_condition.analytic_at_differential_factor (p1 i)).comp_of_eq (coefficient_linear_map_3 _ _) (by simp), by simp [p2]⟩
  have h_loc_511 : ∀ a : I, HasDerivAt (g a) (μ a) 0 := fun a => by
    refine (((differential_continuity_condition_7.scale_growth_condition.analytic_at_differential_factor (p1 a)).differentiableAt.hasDerivAt.comp_of_eq 0 (((hasDerivAt_id' (0 : ℂ)).const_mul
        _).const_add _) (by simp)).congr_deriv ?_).congr_of_eventuallyEq (g2 a)
    rw [mul_one, mul_div_cancel₀ _ (h_loc_5449 a (hIJ a a.2))]
  have hle_103 : ∀ f, f ∉ J → ∀ c, ¬ ∀ᶠ u in 𝓝 (0 : ℂ), g f u = c := by
    intro f hf c hc
    set ρ : Option I → Fin n := fun o => o.elim f fun a => a with hρ
    have h1 := AnalyticFieldExtensions_2.A.ofl_100 (K := k) (fun o : Option I => o.elim (x f) fun a : I => x a)
      (fun _ : Unit => (none : Option I)) (fun _ _ _ => rfl)
      (algebraicIndependent_unique_type_iff.2 ((hP.mem f).not.1 hf)) fun F hF o ho => by
        rcases o with _ | a
        · exact absurd ⟨(), rfl⟩ ho
        have e0 : x ∘ ρ = fun o : Option I => o.elim (x f) fun a : I => x a := by
          funext o; cases o <;> rfl
        have hF' : aeval x (rename ρ F) = 0 := by
          rw [aeval_rename, e0]; exact hF
        have h2 := AnalyticFieldExtensions_2.A.derivative_sum_of_eventually_zero (K := k) (H := fun o => g (ρ o)) (H' := fun o : Option I => o.elim 0 μ) (s := 0)
          (by
            rintro (_ | b)
            · exact (hasDerivAt_const 0 c).congr_of_eventuallyEq hc
            · exact h_loc_511 b) (F := F) ((lift_compatibility_of_intertwining _ hF').mono fun u hu => by rwa [aeval_rename] at hu)
        set L := IntermediateField.adjoin k (Set.range x)
        let matrix_entries_linear : Option I → L := fun o => ⟨x (ρ o), IntermediateField.subset_adjoin _ _ ⟨ρ o, rfl⟩⟩
        have h3 : ∀ G : MvPolynomial (Option I) k, aeval (fun o => g (ρ o) 0) G = ((aeval matrix_entries_linear G : L) : ℂ) := fun G => by
          rw [show (fun o => g (ρ o) 0) = fun o => ((matrix_entries_linear o : L) : ℂ) from funext fun o => (g1 _).2]
          exact (comp_aeval_apply matrix_entries_linear (IntermediateField.val L) G).symm
        simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, mul_zero, zero_add] at h2
        have h4 := Fintype.linearIndependent_iff.1 hμ _ ((Finset.sum_congr rfl fun b _ =>
          congrArg (· * μ b) (h3 (pderiv (some b) F))).symm.trans h2) a
        have h5 := h3 (pderiv (some a) F)
        rw [h4] at h5
        have e2 : (fun o : Option I => o.elim (x f) fun a : I => x a) = fun o => g (ρ o) 0 := by
          funext o; cases o <;> simp [ρ, (g1 _).2]
        rw [e2, h5]
        rfl
    exact (hP.ind.option_iff_transcendental (x f)).1 h1
      (IntermediateField.isAlgebraic_adjoin_iff.1 (halg f))
  have h_loc_7048 : ∀ i, i ∈ J → ∀ᶠ u in 𝓝 (0 : ℂ), g i u = x i := by
    intro i hi
    obtain ⟨m, hm0, hm⟩ := (hP.mem i).1 hi
    have h1 : ∀ᶠ u in 𝓝 (0 : ℂ), Polynomial.aeval (g i u) m = 0 := by
      have h0 : aeval x (Polynomial.aeval (X i : MvPolynomial (Fin n) k) m) = 0 := by
        rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]; exact hm
      filter_upwards [lift_compatibility_of_intertwining _ h0] with u hu
      rwa [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X] at hu
    rcases (g1 i).1.eventually_constant_or_nhds_le_map_nhds with h | h
    · simpa only [(g1 i).2] using h
    · exfalso
      have h2 : {w : ℂ | (m.map (algebraMap k ℂ)).IsRoot w} ∈ 𝓝 (g i 0) := h (Filter.mem_map.2 (h1.mono fun u hu => by
        simpa [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.aeval_def] using hu))
      exact hm0 ((Polynomial.map_eq_zero_iff (algebraMap k ℂ).injective).1
        (Polynomial.eq_zero_of_infinite_isRoot _ (infinite_of_mem_nhds _ h2)))
  have int_109 : ∀ i, ∃ Z : ℂ → ℂ, AnalyticAt ℂ Z 0 ∧ Z 0 = p i ∧ (∀ᶠ u in 𝓝 0, AnalyticFieldExtensions_1.complex_differential_factor (Z u) = g i u) ∧
      (i ∈ I → ∃ b, ∀ u, Z u = p i + b * u) ∧ (i ∈ J → ∀ u, Z u = p i) := fun i => by
    by_cases h1 : i ∈ I
    · exact ⟨_, coefficient_linear_map_3 _ _, by simp, (g2 ⟨i, h1⟩).symm, fun _ => ⟨_, fun _ => rfl⟩, fun h => absurd h (hIJ i h1)⟩
    by_cases h2 : i ∈ J
    · exact ⟨fun _ => p i, analyticAt_const, rfl, (h_loc_7048 i h2).mono fun u hu => by rw [hu, p2],
        fun h => absurd h h1, fun _ _ => rfl⟩
    · obtain ⟨Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le⟩ := differential_continuity_condition_7.scale_growth_condition.lift AnalyticFieldExtensions_1.complex_differential_factor (g i) (p i) (differential_continuity_condition_7.scale_growth_condition.analytic_at_differential_factor (p1 i)) (h_loc_5449 i h2) (g1 i).1
        ((g1 i).2.trans (p2 i).symm)
      exact ⟨Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le, fun h => absurd h h1, fun h => absurd h h2⟩
  choose Z map_zeta_ratio_inv_action determinant_product_equations_of_fintype unit_equation_ratio_height_le four_tuple_coordinates h_loc_6351 using int_109
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 ((eventually_all.2 fun i => (unit_equation_ratio_height_le i).and
    ((map_zeta_ratio_inv_action i).eventually_analyticAt.and (g1 i).1.eventually_analyticAt)).and (eventually_all.2 fun i =>
      (map_zeta_ratio_inv_action i).continuousAt.tendsto.eventually (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds
        (show 0 < (Z i 0).im from determinant_product_equations_of_fintype i ▸ p1 i))))
  have level_integer_value : ∀ i, AnalyticOnNhd ℂ (Z i) (Metric.ball 0 δ) := fun i u hu => ((hb u hu).1 i).2.1
  have integral_projection_criterion : ∀ i, AnalyticOnNhd ℂ (g i) (Metric.ball 0 δ) := fun i u hu => ((hb u hu).1 i).2.2
  refine ⟨fun i => differential_continuity_condition_7.scale_growth_condition.analytic_at_orbit_coordinates hδ _ (level_integer_value i), fun i s => (hb _ (differential_continuity_condition_7.scale_growth_condition.mem_place_ideal_iff hδ s.2)).2 i, fun i => ?_,
    fun G => ?_, fun i hi => ?_, fun i => ?_⟩
  · convert (differential_continuity_condition_7.scale_growth_condition.analytic_at_orbit_coordinates hδ _ (integral_projection_criterion i)).2 using 1
    funext s
    exact ((hb _ (differential_continuity_condition_7.scale_growth_condition.mem_place_ideal_iff hδ s.2)).1 i).1
  · have e1 : ∀ s : analytic_parameter_space, (fun i => AnalyticFieldExtensions_1.complex_differential_factor ((differential_continuity_condition_7.scale_growth_condition.analytic_at_orbit_coordinates hδ _ (level_integer_value i) : analytic_parameter_space → ℂ) s)) =
        fun i => g i ((δ * s : ℝ) : ℂ) := fun s => funext fun i => ((hb _ (differential_continuity_condition_7.scale_growth_condition.mem_place_ideal_iff hδ s.2)).1 i).1
    refine Iff.trans (forall_congr' fun s => Eq.congr_left (congrArg (aeval · G) (e1 s)))
      ((differential_continuity_condition_7.scale_growth_condition.constant_on_parameters_iff_eventually hδ (fun u => aeval (fun i => g i u) G)
        (fun u hu => AnalyticFieldExtensions_1.Z.AnalyticExtensions.analytic_at_aeval_1 _ u (fun i => integral_projection_criterion i u hu) G) 0).trans ⟨fun h => ?_, lift_compatibility_of_intertwining G⟩)
    simpa only [(g1 _).2] using h.self_of_nhds
  · obtain ⟨b, h⟩ := four_tuple_coordinates i hi
    exact ⟨p i, b * δ, fun s => (h _).trans (by push_cast; ring)⟩
  · refine ⟨fun ⟨c, h⟩ => by_contra fun hi => hle_103 i hi (AnalyticFieldExtensions_1.complex_differential_factor c) ?_, fun h => ⟨p i, fun s => h_loc_6351 i h _⟩⟩
    filter_upwards [(differential_continuity_condition_7.scale_growth_condition.constant_on_parameters_iff_eventually hδ _ (level_integer_value i) c).1 h, unit_equation_ratio_height_le i] with u h1 h2
    rw [← h2, h1]

end

end AnalyticFieldExtensions_2.B
