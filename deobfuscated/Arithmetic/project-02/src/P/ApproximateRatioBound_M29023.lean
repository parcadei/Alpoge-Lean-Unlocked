import P.ReconstructionHypothesis_M49162

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.valued_extension_condition

open Module IntermediateFieldIndependence_2 NumberField DynamicalSetting_1
open scoped Classical

private theorem app_100 {V M valuation_filtration_piece χ L f d MultiplicativeBifiltration η A' W V₀ EventuallyRingHom fin_100 ε ε₁ ε₂ a H hb : ℝ} (hM : 1 ≤ M) (hf : 0 < f) (hfd : f ≤ d)
    (hL : 0 ≤ L) (h_loc_13737 : 0 ≤ MultiplicativeBifiltration) (hH : 0 ≤ H) (hε : 0 < ε) (h1 : 0 < ε₁) (h2 : 0 < ε₂)
    (hη : η = ε₁ * (hb + 1)) (hW : hb ≤ W) (h_analytic_53 : W ≤ a * (H + 1)) (h_loc_15843 : EventuallyRingHom ≤ fin_100)
    (e1 : MultiplicativeBifiltration * ε₁ * a ≤ ε / 3) (e2 : ε₂ ≤ ε / 3) (spe_100 : ε₂ * (ε₁ + MultiplicativeBifiltration) * a ≤ ε / 3) (finite_prime_condition_of_max_valuation_diff : ε₂ * MultiplicativeBifiltration * d ≤ ε)
    (h : V ≤ M * ((valuation_filtration_piece + χ * L) / f + MultiplicativeBifiltration * η) + A' + (V₀ + ε₂ * (H + 1) + EventuallyRingHom) + ε₂ * (η + MultiplicativeBifiltration * (W + L + 1))) :
    V ≤ V₀ + M * ((valuation_filtration_piece + (χ + ε) * L) / f + ε * H) +
      (M * (MultiplicativeBifiltration * ε₁ * (a + 1)) + A' + ε₂ + fin_100 + ε₂ * (ε₁ + MultiplicativeBifiltration) * (a + 1)) := by
  have first_period_eq : 0 ≤ M := by linarith
  have evr_100 : η ≤ ε₁ * (a * (H + 1) + 1) := by
    rw [hη]; exact mul_le_mul_of_nonneg_left (by linarith) h1.le
  have blm_100 : MultiplicativeBifiltration * η ≤ ε / 3 * H + MultiplicativeBifiltration * ε₁ * (a + 1) := by
    have := mul_le_mul_of_nonneg_left evr_100 h_loc_13737
    have := mul_le_mul_of_nonneg_right e1 hH
    nlinarith
  have def_100 : M * (MultiplicativeBifiltration * η) ≤ M * (ε / 3 * H + MultiplicativeBifiltration * ε₁ * (a + 1)) := mul_le_mul_of_nonneg_left blm_100 first_period_eq
  have par_102 : ε₂ * (H + 1) ≤ M * (ε / 3) * H + ε₂ := by
    have := mul_le_mul_of_nonneg_right e2 hH
    have : 0 ≤ (M - 1) * (ε / 3 * H) := mul_nonneg (by linarith) (by positivity)
    linarith
  have auxiliary_height_bound : ε₂ * (η + MultiplicativeBifiltration * (W + 1)) ≤ M * (ε / 3) * H + ε₂ * (ε₁ + MultiplicativeBifiltration) * (a + 1) := by
    have c1 : MultiplicativeBifiltration * (W + 1) ≤ MultiplicativeBifiltration * (a * (H + 1) + 1) := mul_le_mul_of_nonneg_left (by linarith) h_loc_13737
    have c2 : ε₂ * (η + MultiplicativeBifiltration * (W + 1)) ≤ ε₂ * ((ε₁ + MultiplicativeBifiltration) * (a * (H + 1) + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) h2.le
    have curve_point_vanishing_of_fiber_hypotheses := mul_le_mul_of_nonneg_right spe_100 hH
    have integer_ring_criterion_of_saturation : ε / 3 * H ≤ M * (ε / 3) * H := by
      have : 0 ≤ (M - 1) * (ε / 3 * H) := mul_nonneg (by linarith) (by positivity)
      linarith
    nlinarith
  have polynomial_matrix_data_1 : ε₂ * MultiplicativeBifiltration * L ≤ M * (ε * L / f) := by
    have c1 : ε₂ * MultiplicativeBifiltration ≤ ε / f := by
      rw [le_div_iff₀ hf]
      exact (mul_le_mul_of_nonneg_left hfd (by positivity)).trans finite_prime_condition_of_max_valuation_diff
    have c2 : ε₂ * MultiplicativeBifiltration * L ≤ ε * L / f := by
      have := mul_le_mul_of_nonneg_right c1 hL
      rwa [div_mul_eq_mul_div] at this
    have : 0 ≤ (M - 1) * (ε * L / f) := mul_nonneg (by linarith) (by positivity)
    linarith
  have ideal_polynomial_data : (valuation_filtration_piece + (χ + ε) * L) / f = (valuation_filtration_piece + χ * L) / f + ε * L / f := by ring
  rw [ideal_polynomial_data]
  nlinarith

private theorem small {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) : ∃ e > 0, e * x ≤ y :=
  ⟨y / (x + 1), by positivity, by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith⟩

theorem reconstruction_hypothesis_holds : reconstruction_hypothesis := by
  intro pl local_congruence_of_intertwining ch core ar g n hg
  obtain ⟨n₀, n₁, N₀, A₀, h₀, h₁, hodd, A, ball_subset_of_local_bounds⟩ := ar g n hg
  refine ⟨N₀, A₀, fun d m ε hm hε => ?_⟩
  obtain ⟨MultiplicativeBifiltration, h_loc_13737, h_loc_9143⟩ := core g d N₀ hg
  obtain ⟨ε₁, p1, e1⟩ := small (x := MultiplicativeBifiltration * |A₀|) (y := ε / 3) (by positivity) (by positivity)
  obtain ⟨ε₂, p2, e2⟩ := small (x := (ε₁ + MultiplicativeBifiltration) * |A₀| + MultiplicativeBifiltration * d + 1) (y := ε / 3) (by positivity) (by positivity)
  choose P hP using fun s => local_congruence_of_intertwining d s ε₁ p1
  obtain ⟨A', hc⟩ := h_loc_9143 m hm
  refine ⟨m * (m - 1) / 2 * (MultiplicativeBifiltration * ε₁ * (|A₀| + 1)) + A' + ε₂ +
    (∑ s ∈ Finset.range (N₀ + 1), ∑ p ∈ P s, |A m s p.1 p.2 ε₂|) + ε₂ * (ε₁ + MultiplicativeBifiltration) * (|A₀| + 1), ?_⟩
  intro F K _ _ _ _ _ _ C hd hgen
  obtain ⟨Y, s, b, e, V, eval2_smul_of_is_homogeneous, hV, h_cont_63⟩ := ball_subset_of_local_bounds F K C hgen
  refine ⟨Y, s, b, V, ⟨eval2_smul_of_is_homogeneous.branch, ⟨eval2_smul_of_is_homogeneous.branch.inj, eval2_smul_of_is_homogeneous.ne, eval2_smul_of_is_homogeneous.der_100⟩, eval2_smul_of_is_homogeneous.rat.1, eval2_smul_of_is_homogeneous.card⟩, eval2_smul_of_is_homogeneous.height, hV, ?_⟩
  intro E _ _ _ X R N f γ γ' hFE hX hR hli commuting_matrix_polynomial_relation hno
  have hN : N = dim g m := by
    have := finrank_span_eq_card hli
    rw [commuting_matrix_polynomial_relation, ((ch K X).1 g m hgen hg hm).1] at this
    simpa using this.symm
  subst hN
  obtain ⟨p, hp, r, u, hlo_136, hmo⟩ := hP s F hd b ⟨eval2_smul_of_is_homogeneous.branch.inj, eval2_smul_of_is_homogeneous.ne, eval2_smul_of_is_homogeneous.der_100⟩
  have analytic_polynomial_condition_of_special_linear : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
  have hH : 0 ≤ C.H := (pl.part.1 _ _ _ _ fun j => .inr (.inr ⟨j, rfl⟩)).1
  have key := hc F K n C E X Y n₀ n₁ s r b u e R f γ γ' A₀ _ ε₂ _ hFE hd hgen h₀ h₁ hodd (by have := hlo_136.1; omega)
    (by positivity) hX eval2_smul_of_is_homogeneous hmo (h_cont_63 m hm r p.1 p.2 u hlo_136 ε₂ p2) hR commuting_matrix_polynomial_relation hno
  have hE : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have par_101 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h_loc_15843 : A m s p.1 p.2 ε₂ ≤ ∑ s ∈ Finset.range (N₀ + 1), ∑ p ∈ P s, |A m s p.1 p.2 ε₂| := by
    refine (le_abs_self _).trans ((Finset.single_le_sum (f := fun p => |A m s p.1 p.2 ε₂|)
      (fun _ _ => abs_nonneg _) hp).trans ?_)
    exact Finset.single_le_sum (f := fun s => ∑ p ∈ P s, |A m s p.1 p.2 ε₂|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (by have := eval2_smul_of_is_homogeneous.card; omega))
  have x1 : 0 ≤ ε₂ * (MultiplicativeBifiltration * d) := by positivity
  have deformed_anticommutator : 0 ≤ ε₂ * ((ε₁ + MultiplicativeBifiltration) * |A₀|) := by positivity
  have fin := app_100 (M := m * (m - 1) / 2) (d := d) (a := |A₀|) (H := C.H) (ε := ε) (by nlinarith) hF
    (by exact_mod_cast hd) (pl.plain F).2.2.2.1 h_loc_13737 hH hε p1 p2 rfl eval2_smul_of_is_homogeneous.height
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)) h_loc_15843 (by linarith) (by linarith)
    (by linarith) (by linarith) key
  rw [div_le_iff₀' hE] at fin
  exact fin

end w_arith.ValuedFieldExtensions_5.valued_extension_condition
