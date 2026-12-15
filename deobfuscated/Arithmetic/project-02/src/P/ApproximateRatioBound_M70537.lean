import P.AdmissibleScale_M56606

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.valued_extension_condition

open Module IntermediateFieldIndependence_2 NumberField DynamicalSetting_1
open scoped Classical

private theorem app_100 {V M valuation_filtration_piece χ L f d MultiplicativeBifiltration η A' W EventuallyRingHom fin_100 ε ε₁ ε₂ a H hb : ℝ} (hM : 2 ≤ M) (hf : 0 < f) (hfd : f ≤ d)
    (hL : 0 ≤ L) (h_loc_13737 : 0 ≤ MultiplicativeBifiltration) (hH : 0 ≤ H) (hε : 0 < ε) (h1 : 0 < ε₁) (h2 : 0 < ε₂)
    (hη : η = ε₁ * (hb + 1)) (hW : hb ≤ W) (h_analytic_53 : W ≤ a * (H + 1)) (h_loc_15843 : EventuallyRingHom ≤ fin_100)
    (e1 : MultiplicativeBifiltration * ε₁ * a ≤ ε / 3) (e2 : a ≤ M * (ε / 3)) (spe_100 : ε₂ * (ε₁ + MultiplicativeBifiltration) * a ≤ ε / 3) (finite_prime_condition_of_max_valuation_diff : ε₂ * MultiplicativeBifiltration * d ≤ ε)
    (h : V ≤ M * ((valuation_filtration_piece + χ * L) / f + MultiplicativeBifiltration * η) + A' + (W + EventuallyRingHom) + ε₂ * (η + MultiplicativeBifiltration * (W + L + 1))) :
    V ≤ M * ((valuation_filtration_piece + (χ + ε) * L) / f + ε * H) +
      (M * (MultiplicativeBifiltration * ε₁ * (a + 1)) + A' + a + fin_100 + ε₂ * (ε₁ + MultiplicativeBifiltration) * (a + 1)) := by
  have first_period_eq : 0 ≤ M := by linarith
  have evr_100 : η ≤ ε₁ * (a * (H + 1) + 1) := by
    rw [hη]; exact mul_le_mul_of_nonneg_left (by linarith) h1.le
  have blm_100 : MultiplicativeBifiltration * η ≤ ε / 3 * H + MultiplicativeBifiltration * ε₁ * (a + 1) := by
    have := mul_le_mul_of_nonneg_left evr_100 h_loc_13737
    have := mul_le_mul_of_nonneg_right e1 hH
    nlinarith
  have def_100 : M * (MultiplicativeBifiltration * η) ≤ M * (ε / 3 * H + MultiplicativeBifiltration * ε₁ * (a + 1)) := mul_le_mul_of_nonneg_left blm_100 first_period_eq
  have par_102 : W ≤ M * (ε / 3) * H + a := by
    have := mul_le_mul_of_nonneg_right e2 hH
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

theorem finite_polynomial_height_estimate : dedekind_weight_of_arithmetic_subgroup := by
  intro pl local_congruence_of_intertwining ch core ar g d n ε hg hε
  obtain ⟨n₀, n₁, N₀, A₀, h₀, h₁, hodd, A, ball_subset_of_local_bounds⟩ := ar g n hg
  obtain ⟨MultiplicativeBifiltration, h_loc_13737, h_loc_9143⟩ := core g d N₀ hg
  obtain ⟨ε₁, p1, e1⟩ := small (x := MultiplicativeBifiltration * |A₀|) (y := ε / 3) (by positivity) (by positivity)
  obtain ⟨ε₂, p2, e2⟩ := small (x := (ε₁ + MultiplicativeBifiltration) * |A₀| + MultiplicativeBifiltration * d) (y := ε / 3) (by positivity) (by positivity)
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge (|A₀| / (ε / 3))
  choose P hP using fun s => local_congruence_of_intertwining d s ε₁ p1
  refine ⟨m₀ + 2, fun m hm => ?_⟩
  obtain ⟨A', hc⟩ := h_loc_9143 m (by omega)
  refine ⟨m ^ 2 / 2 * (MultiplicativeBifiltration * ε₁ * (|A₀| + 1)) + A' + |A₀| +
    (∑ s ∈ Finset.range (N₀ + 1), ∑ p ∈ P s, |A m s p.1 p.2 ε₂|) + ε₂ * (ε₁ + MultiplicativeBifiltration) * (|A₀| + 1), ?_⟩
  intro F E K _ _ _ _ _ _ _ _ _ C X R N f γ γ' hFE hd hgen hX hR _ hli commuting_matrix_polynomial_relation hinf hfin h_loc_23147
  have hN : N = dim g m := by
    have := finrank_span_eq_card hli
    rw [commuting_matrix_polynomial_relation, ((ch K X).1 g m hgen hg (by omega)).1] at this
    simpa using this.symm
  subst hN
  obtain ⟨Y, s, b, e, eval2_smul_of_is_homogeneous, h_cont_63⟩ := ball_subset_of_local_bounds F K C hgen
  obtain ⟨p, hp, r, u, hlo_136, hmo⟩ := hP s F hd b ⟨eval2_smul_of_is_homogeneous.branch.inj, eval2_smul_of_is_homogeneous.ne, eval2_smul_of_is_homogeneous.der_100⟩
  have analytic_polynomial_condition_of_special_linear : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
  have hH : 0 ≤ C.H := (pl.part.1 _ _ _ _ fun j => .inr (.inr ⟨j, rfl⟩)).1
  have key := hc F K n C E X Y n₀ n₁ s r b u e R f γ γ' A₀ _ ε₂ _ hFE hd hgen h₀ h₁ hodd (by have := hlo_136.1; omega)
    (by positivity) hX eval2_smul_of_is_homogeneous hmo (h_cont_63 m (by omega) r p.1 p.2 u hlo_136 ε₂ p2) hR commuting_matrix_polynomial_relation ⟨hinf, hfin, h_loc_23147⟩
  have hE : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have par_101 : (m₀ + 2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m₀ := by positivity
  have h_loc_15843 : A m s p.1 p.2 ε₂ ≤ ∑ s ∈ Finset.range (N₀ + 1), ∑ p ∈ P s, |A m s p.1 p.2 ε₂| := by
    refine (le_abs_self _).trans ((Finset.single_le_sum (f := fun p => |A m s p.1 p.2 ε₂|)
      (fun _ _ => abs_nonneg _) hp).trans ?_)
    exact Finset.single_le_sum (f := fun s => ∑ p ∈ P s, |A m s p.1 p.2 ε₂|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (by have := eval2_smul_of_is_homogeneous.card; omega))
  have hχ : (0 : ℝ) ≤ 2 * g - 2 := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  have hY : 0 ≤ (R.sum (fun l k => k * sum_sq_norm_inner_matrix_mul_vec_eq l) + (2 * g - 2) * algebraic_dependence_over_tower F) / finrank ℚ F + MultiplicativeBifiltration * (ε₁ * (ht b + 1)) :=
    add_nonneg (div_nonneg (add_nonneg (Finset.sum_nonneg fun l _ => mul_nonneg (Nat.cast_nonneg _)
      (Real.log_natCast_nonneg _)) (mul_nonneg hχ (pl.plain F).2.2.2.1)) hF.le) (by positivity)
  replace key := key.trans (add_le_add_left (add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_right
    (show (m : ℝ) * (m - 1) / 2 ≤ m ^ 2 / 2 by nlinarith) hY) _) _) _)
  have x1 : 0 ≤ ε₂ * (MultiplicativeBifiltration * d) := by positivity
  have deformed_anticommutator : 0 ≤ ε₂ * ((ε₁ + MultiplicativeBifiltration) * |A₀|) := by positivity
  have fin := app_100 (M := m ^ 2 / 2) (d := d) (a := |A₀|) (H := C.H) (ε := ε) (by nlinarith) hF
    (by exact_mod_cast hd) (pl.plain F).2.2.2.1 h_loc_13737 hH hε p1 p2 rfl eval2_smul_of_is_homogeneous.height
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)) h_loc_15843 (by linarith)
    (by rw [div_le_iff₀ (by positivity)] at hm₀
        exact hm₀.trans (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)))
    (by linarith) (by linarith) key
  rw [div_le_iff₀' hE] at fin
  exact fin

end w_arith.ValuedFieldExtensions_5.valued_extension_condition
