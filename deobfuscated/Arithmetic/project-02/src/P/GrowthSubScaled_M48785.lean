import P.ModelLiftingPrinciples_M50454

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Count_1

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

namespace differentiability_hypothesis_holds

theorem order_nonpos_of_regular {X : Type} (Ω : Set X) (σ : ℂ → X) (θ : X → ℝ) (t K : ℝ)
    (h_mem_2487 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), σ s ∈ Ω) (hK : ∀ x ∈ Ω, 0 ≤ θ x + K)
    (ht : complex_pullback_growth_condition σ θ t) : t ≤ 0 := by
  by_contra h
  replace h := not_le.mp h
  obtain ⟨c, hc⟩ := ht
  have exh_100 : Tendsto (fun s : ℂ => Real.log (‖s‖ ^ 2)) (𝓝[≠] (0 : ℂ)) atBot := by
    simp_rw [Real.log_pow]
    push_cast
    exact (Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero).const_mul_atBot two_pos
  obtain ⟨s, hs1, det_eq_weight_two_minor, h_le_7763⟩ :=
    ((exh_100.eventually_lt_atBot ((-K - c - 1) / t)).and (hc.and h_mem_2487)).exists
  have h1 := (lt_div_iff₀ h).mp hs1
  have h2 := (abs_le.mp det_eq_weight_two_minor).2
  have h3 := hK _ h_le_7763
  nlinarith

theorem growth_sub_scaled {X : Type} (σ : ℂ → X) (κ θ : X → ℝ) (a t ε : ℝ) (hκ : complex_pullback_growth_condition σ κ a)
    (hθ : complex_pullback_growth_condition σ θ t) : complex_pullback_growth_condition σ (fun x => κ x - ε * θ x) (a - ε * t) := by
  obtain ⟨c1, h1⟩ := hκ
  obtain ⟨c2, h2⟩ := hθ
  refine ⟨c1 + |ε| * c2, ?_⟩
  filter_upwards [h1, h2] with s hs1 det_eq_weight_two_minor
  have e : κ (σ s) - ε * θ (σ s) - (a - ε * t) * Real.log (‖s‖ ^ 2) =
      (κ (σ s) - a * Real.log (‖s‖ ^ 2)) - ε * (θ (σ s) - t * Real.log (‖s‖ ^ 2)) := by ring
  rw [e]
  calc _ ≤ |κ (σ s) - a * Real.log (‖s‖ ^ 2)| + |ε * (θ (σ s) - t * Real.log (‖s‖ ^ 2))| :=
        abs_sub _ _
    _ ≤ c1 + |ε| * c2 := by rw [abs_mul]; gcongr

theorem scaled_integer_le (a t o : ℤ) (ε : ℝ) (ht : t ≤ 0)
    (h : -1 < (a : ℝ) - ε * t + o) : (1 + ε) * (t : ℝ) ≤ (a : ℝ) + o := by
  rcases lt_or_eq_of_le ht with ht' | ht'
  · have h1 : t ≤ 0 - 1 := Int.le_sub_one_of_lt ht'
    have h2 : (t : ℝ) ≤ -1 := by exact_mod_cast h1
    nlinarith
  · subst ht'
    have h1 : (-1 : ℝ) < ((a + o : ℤ) : ℝ) := by push_cast; simpa using h
    have h2 : (-1 : ℤ) < a + o := by exact_mod_cast h1
    have h3 : (0 : ℤ) ≤ a + o := by omega
    have h4 : (0 : ℝ) ≤ ((a + o : ℤ) : ℝ) := by exact_mod_cast h3
    push_cast at h4
    simpa using h4

end differentiability_hypothesis_holds

theorem differentiability_hypothesis_holds : differentiability_hypothesis_1 := by
  intro l h_loc_4432 h_loc_9028 X _ C κ θ ε hC hκ hθ h_ne_zero_1249 hε h_loc_18941
  obtain ⟨k, β, e, σ, r, hE⟩ := l.level_seven_fiber_relations X C hC
  obtain ⟨hr, -, h_loc_24041, -⟩ := id hE
  obtain ⟨-, -, hInt, -, h_loc_12608, -, -⟩ := l.meromorphic_differential_condition_2 X C k β e σ r hC hE
  obtain ⟨-, -, -, -, -, h_arg_926, -, -, h_arg_6852⟩ := l.germ_control_of_bounded_norm 1 X C hC
  obtain ⟨h_loc_2315, -, -, -, h_arg_11460⟩ := l.degree X C hC
  have inertia_action_of_finite_order : ∀ φ, C.regular_real_function φ → C.IsMeromorphicUnitAtCusp φ := by
    rintro φ ⟨B, B', hB, hB', rfl⟩
    exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')
  have h_loc_9676 := (h_arg_6852 κ (inertia_action_of_finite_order κ hκ)).1
  have h_loc_23885 := (h_arg_6852 θ (inertia_action_of_finite_order θ hθ)).1
  choose h_arg_516 h_loc_17806 using fun i => hInt κ i hκ
  choose h_loc_12206 h_arg_4851 using fun i => hInt θ i hθ
  have hφc : ContinuousOn (fun x => κ x - ε * θ x) C.Ω := h_loc_9676.sub (continuousOn_const.mul h_loc_23885)
  have h_loc_11950 := (h_loc_4432 X C k β e σ r (fun x => κ x - ε * θ x) hC hE hφc).1
    (fun i => (h_arg_516 i : ℝ) - ε * h_loc_12206 i)
    (fun i => differentiability_hypothesis_holds.growth_sub_scaled _ _ _ _ _ _ (h_loc_17806 i) (h_arg_4851 i))
  have hlt := h_loc_11950.mp h_loc_18941
  obtain ⟨K, hK⟩ : ∃ K, ∀ x ∈ C.Ω, (0 : X → ℝ) x ≤ θ x + K := h_ne_zero_1249
  have h_le_4756 : ∀ i, h_loc_12206 i ≤ 0 := by
    intro i
    have combine_arithmetic_bounds : ∀ᶠ s in 𝓝[≠] (0 : ℂ), σ i s ∈ C.Ω := by
      have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ≠ 0 := self_mem_nhdsWithin
      have hc : Continuous fun s : ℂ => ‖s‖ ^ e i := continuous_norm.pow _
      have h0 : ‖(0 : ℂ)‖ ^ e i < r := by
        rw [norm_zero, zero_pow (ne_of_gt (h_loc_24041 i).1)]
        exact hr
      have h2 : ∀ᶠ s in 𝓝 (0 : ℂ), ‖s‖ ^ e i < r := (hc.tendsto 0).eventually (gt_mem_nhds h0)
      filter_upwards [h1, nhdsWithin_le_nhds h2] with s hs1 det_eq_weight_two_minor
      have hs : s ∈ meromorphic_domain (e i) r := by
        exact ⟨hs1, det_eq_weight_two_minor⟩
      exact ((h_loc_24041 i).2.2.2 s hs).1
    have := differentiability_hypothesis_holds.order_nonpos_of_regular C.Ω (σ i) θ (h_loc_12206 i) K combine_arithmetic_bounds (fun x hx => hK x hx) (h_arg_4851 i)
    exact_mod_cast this
  have exists_square_parameter_configuration : ∀ i, (1 + ε) * (h_loc_12206 i : ℝ) ≤ h_arg_516 i + complex_order (β i) (e i) := fun i =>
    differentiability_hypothesis_holds.scaled_integer_le _ _ _ ε (h_le_4756 i) (hlt i)
  have h_loc_9719 : C.residue_degree_eq_finrank_of_surjective κ = -∑ i, (h_arg_516 i : ℝ) :=
    h_loc_2315 _ _ (h_loc_12608 κ (fun i => (h_arg_516 i : ℝ)) h_loc_9676 h_loc_17806)
  have h_loc_23986 : C.residue_degree_eq_finrank_of_surjective θ = -∑ i, (h_loc_12206 i : ℝ) :=
    h_loc_2315 _ _ (h_loc_12608 θ (fun i => (h_loc_12206 i : ℝ)) h_loc_23885 h_arg_4851)
  have hg := h_loc_9028 X C k β e σ r 0 1 hC hE h_arg_926 le_rfl
  have d0 : C.residue_degree_eq_finrank_of_surjective 0 = 0 := by
    have := (h_arg_11460 0 (Submodule.zero_mem _)).2.1 0
    simpa using this
  simp only [Nat.cast_one, one_smul, zero_add, d0] at hg
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => exists_square_parameter_configuration i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  unfold BoundaryClosedFlags.prime_matrix_condition_of_siegel_geometry
  rw [h_loc_9719, h_loc_23986]
  push_cast
  linarith

end w_arith.PolynomialLinearAlgebra_1.Count_1
