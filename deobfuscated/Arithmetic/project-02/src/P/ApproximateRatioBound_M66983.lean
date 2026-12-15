import P.UniformFrameBoundOfLocalBounds_M32405
import P.AdmissibleScale_M56606

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.valued_extension_condition

open Module IntermediateFieldIndependence_2 NumberField DynamicalSetting_1
open scoped Classical

def conditional_map_complexity_bound : Prop := number_field_descent fun F _ _ _ => number_field_descent fun E _ _ _ => ∀ (P : FinitePlaceParameters F) (T : Ext E) (D : rooted_direction_relation F T)
  (R : FinitePlace F →₀ ℝ) (n : ℕ) (χ a : ℝ), n ≠ 0 → 0 ≤ χ → ∃ y : AbsoluteValue base_field ℝ → ℝ,
    (Function.support fun v => y (T.fin v)).Finite ∧ (∀ v, y (T.inf v) = a) ∧
    (∀ v, y (T.fin v) = D.t v * (R (D.fin v) * sum_sq_norm_inner_matrix_mul_vec_eq (D.fin v) + χ * (P.exists_integral_tuple_nonvanishing (D.fin v) - Real.log (D.fin v n)))) ∧
    T.lie_word_functional_of_graph_condition y ≤ finrank ℚ E * ((R.sum (fun l k => k * sum_sq_norm_inner_matrix_mul_vec_eq l) + χ * algebraic_dependence_over_tower F) / finrank ℚ F + χ * Real.log n + a)

def absolute_value_estimate_7 : Prop := ∀ g d N₀ J : ℕ, 2 ≤ g → ∃ A : ℝ, 0 ≤ A ∧ ∀ m ≥ 2, ∃ A' : ℝ, uniform_galois_plane_property fun F K _ _ _ _ _ _ C =>
  number_field_descent fun E _ _ _ => ∀ (Y : Frame base_field K) (n₀ n₁ s r : ℕ) (b : Fin s → base_field) (u : Fin r → Fin s → base_field)
  (e : ∀ w, Fin (dim g w) → K) (R : FinitePlace F →₀ ℝ) (f : Fin (dim g m) → K)
  (γ : InfinitePlace E → Matrix (Fin (dim g m)) (Fin (dim g m)) E)
  (γ' : FinitePlace E → Matrix (Fin (dim g m)) (Fin (dim g m)) E) (A₀ η ε B : ℝ), GeneratedFunctionAlgebra F ≤ GeneratedFunctionAlgebra E → finrank ℚ F ≤ d →
  prime_matrix_condition_of_siegel_geometry base_field K = g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → r ≤ s → 0 ≤ η → projective_point_field_condition C g n₀ n₁ N₀ Y b e A₀ →
  EquivariantHeightBounds F b u η → basis_approximation_condition g n₀ n₁ N₀ J m Y b e u ε B → (∀ l, rational_functional_bound C Y g l J (R l)) →
  Submodule.span base_field (.range f) = Y.R m 0 → LocalBasisConditions C Y m f γ γ' → compact_chart_density_gluing γ γ' / finrank ℚ E ≤
    m * (m - 1) / 2 * ((R.sum (fun l k => k * sum_sq_norm_inner_matrix_mul_vec_eq l) + (2 * g - 2) * algebraic_dependence_over_tower F) / finrank ℚ F + A * η) + A' + B +
      ε * (η + A * (A₀ * (C.H + 1) + algebraic_dependence_over_tower F + 1))

theorem log_bound_of_extension_laws (pl : AbsoluteValueExtensionLaws) (zero_free_polydisc_iff_ring_bifiltration : exists_bounded_complexity_absolute_data) : conditional_map_complexity_bound := by
  intro F _ _ _ E _ _ _ P T D R n χ a hn hχ
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472, distinguished_value_2⟩ := zero_free_polydisc_iff_ring_bifiltration F E P T D 0 n χ a hn hχ
  obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := (pl.plain E).1 T 0 fun v => D.t v * (R (D.fin v) * sum_sq_norm_inner_matrix_mul_vec_eq (D.fin v))
  have s0 : (Function.support fun l => R l * sum_sq_norm_inner_matrix_mul_vec_eq l) ⊆ R.support := fun l hl =>
    Finsupp.mem_support_iff.2 (left_ne_zero_of_mul hl)
  have pair_eq_code_of_equality := R.support.finite_toSet.subset s0
  have f1 : (Function.support fun v => z (T.fin v)).Finite :=
    (pair_eq_code_of_equality.preimage' fun w _ => D.fibre w).subset fun v wed_100 => right_ne_zero_of_mul ((determinant_product_equations_of_fintype v).symm.trans_ne wed_100)
  have s1 := D.finite_place_fiber_formula _ pair_eq_code_of_equality
  have d0 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  rw [finsum_eq_sum_of_support_subset _ s0, mul_comm, ← eq_div_iff d0.ne'] at s1
  refine ⟨y + z, (mixed_anticommutator_eq_scaled_delta.union f1).subset (Function.support_add _ _), fun v => by simp [y2, map_zeta_ratio_inv_action],
    fun v => by simp [h_le_4472, determinant_product_equations_of_fintype, mul_add, add_comm], ?_⟩
  simp only [Ext.lie_word_functional_of_graph_condition, Pi.add_apply, map_zeta_ratio_inv_action, Pi.zero_apply, add_zero, Finsupp.sum_zero_index, zero_add] at distinguished_value_2 ⊢
  rw [finsum_add_distrib mixed_anticommutator_eq_scaled_delta f1, ← add_assoc]
  simp only [determinant_product_equations_of_fintype, s1]
  refine (add_le_add_left distinguished_value_2 _).trans_eq ?_
  rw [Finsupp.sum]
  ring

private theorem app_100 {V m e is_dependent_over_set tendsto_coeff_sum_smul ty Y c h_arg_13681 η A B t : ℝ} (he : 0 < e) (hm : 2 ≤ m)
    (hη : 0 ≤ η) (hA : h_arg_13681 ≤ A) (h1 : e * (V - is_dependent_over_set) ≤ tendsto_coeff_sum_smul) (h2 : tendsto_coeff_sum_smul ≤ m * (m - 1) / 2 * ty + e * (B + t))
    (h3 : ty ≤ e * (Y + c + h_arg_13681 * η)) : 
    V ≤ m * (m - 1) / 2 * (Y + A * η) + (is_dependent_over_set + m * (m - 1) / 2 * c) + B + t := by
  have evr_100 : m * (m - 1) / 2 * ty ≤ m * (m - 1) / 2 * (e * (Y + c + h_arg_13681 * η)) :=
    mul_le_mul_of_nonneg_left h3 (by nlinarith)
  have blm_100 : m * (m - 1) / 2 * (Y + c + h_arg_13681 * η) ≤ m * (m - 1) / 2 * (Y + c + A * η) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by nlinarith)
  have def_100 := mul_le_mul_of_nonneg_left blm_100 he.le
  refine le_of_mul_le_mul_left ?_ he
  nlinarith

theorem matrix_bound_of_sum_bound (pl : AbsoluteValueExtensionLaws) (local_congruence_of_intertwining : SpectralCoordinateHypotheses) (ch : DifferentialExactnessHypotheses) (st : absolute_value_condition_3) (left : absolute_value_extension_property) (modular_coordinate_value : absolute_value_extension_condition_12)
    (psum : conditional_map_complexity_bound) : absolute_value_estimate_7 := by
  intro g d N₀ J hg
  obtain ⟨EventuallyRingHom, h_loc_15843, h_loc_21325⟩ := modular_coordinate_value d N₀ J
  choose ScaledLaurentMonomialData h_le_3895 h_loc_19600 using fun s => local_congruence_of_intertwining.height d s
  have hχ : (0 : ℝ) ≤ 2 * g - 2 := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  have hS : 0 ≤ ∑ s ∈ Finset.range (N₀ + 1), ScaledLaurentMonomialData s := Finset.sum_nonneg fun s _ => h_le_3895 s
  refine ⟨EventuallyRingHom * (d * d + 1) + ∑ s ∈ Finset.range (N₀ + 1), ScaledLaurentMonomialData s + (2 * g - 2) * N₀, by positivity, fun m hm => ?_⟩
  obtain ⟨is_dependent_over_set, hleft⟩ := left N₀ m (dim g m) (by omega)
  refine ⟨is_dependent_over_set + m * (m - 1) / 2 * ((2 * g - 2) * Real.log N₀.factorial + (2 * g - 2) * (N₀ * N₀)), ?_⟩
  intro F K _ _ _ _ _ _ n C E _ _ _ Y n₀ n₁ s r b u e R f γ γ' A₀ η ε B hFE hd hgen h₀ h₁ hodd hrs hη eval2_smul_of_is_homogeneous hmo h_cont_63
    hR commuting_matrix_polynomial_relation hno
  obtain ⟨hex_100, h_le_8740⟩ := st F K n C g n₀ n₁ N₀ s Y b e A₀ eval2_smul_of_is_homogeneous
  obtain ⟨P⟩ := pl.finite_place_sum_bound F
  obtain ⟨c, q, ⟨hq, hq', hc⟩, h_loc_21504⟩ := h_loc_21325 F K n C hd P Y s r g n₀ n₁ b u η _ e R hex_100 hmo hgen hg h₀ h₁ hodd
    eval2_smul_of_is_homogeneous.rat.2 h_le_8740 hR
  obtain ⟨Z, int_109⟩ := h_cont_63 _ ((((ch K Y).2.2 Y).2.2 m).2.2 _ f commuting_matrix_polynomial_relation)
  obtain ⟨E', _, _, _, h_loc_108, h_loc_11651⟩ := (pl.plain E).2.1 Z
  obtain ⟨T, hT⟩ := pl.ext E'
  obtain ⟨D⟩ := pl.below F E' T (hFE.trans h_loc_108)
  choose ι hι using fun a : F => (hFE.trans h_loc_108) (up a) ⟨a, rfl⟩
  obtain ⟨y, hy, hyi, hyf, field_condition_of_dehomogenization_1⟩ := psum F E' P T D R N₀.factorial (2 * g - 2) ((2 * g - 2) * (N₀ * (N₀ + η)))
    N₀.factorial_ne_zero hχ
  obtain ⟨l, hl, hlv, hlt⟩ := hleft F K n C E E' T Y Y s b f γ γ' hT h_loc_108 hex_100
    (fun j => commuting_matrix_polynomial_relation ▸ Submodule.subset_span ⟨j, rfl⟩) hno
  have analytic_polynomial_condition_of_special_linear : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
  have hW := eval2_smul_of_is_homogeneous.height
  have hL := (pl.plain F).2.2.2.1
  have hsN : s ≤ N₀ := by have := eval2_smul_of_is_homogeneous.card; omega
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hE : (0 : ℝ) < finrank ℚ E' := by exact_mod_cast finrank_pos
  have hd' : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hd
  generalize A₀ * (C.H + 1) = W at *
  have h_ne_zero_699 : 0 ≤ W := analytic_polynomial_condition_of_special_linear.trans hW
  have x0 : 0 ≤ W + algebraic_dependence_over_tower F + 1 := by positivity
  have x1 : 0 ≤ EventuallyRingHom * (d * d + 1) * (W + algebraic_dependence_over_tower F + 1) := by positivity
  have deformed_anticommutator := mul_nonneg hS x0
  have cubic_parameter_bound : 0 ≤ (2 * g - 2) * N₀ * (W + algebraic_dependence_over_tower F + 1) := by positivity
  have hh : EventuallyRingHom * (finrank ℚ F * (finrank ℚ F * W) + ht b + algebraic_dependence_over_tower F + 1) ≤ η + (EventuallyRingHom * (d * d + 1) +
      ∑ s ∈ Finset.range (N₀ + 1), ScaledLaurentMonomialData s + (2 * g - 2) * N₀) * (W + algebraic_dependence_over_tower F + 1) := by
    have mixed_anticommutator_eq_scaled_delta : (finrank ℚ F : ℝ) * (finrank ℚ F * W) ≤ d * (d * W) := by gcongr
    have y2 : 0 ≤ (d : ℝ) * d * (algebraic_dependence_over_tower F + 1) := by positivity
    have h_le_4472 : EventuallyRingHom * (finrank ℚ F * (finrank ℚ F * W) + ht b + algebraic_dependence_over_tower F + 1) ≤ EventuallyRingHom * ((d * d + 1) * (W + algebraic_dependence_over_tower F + 1)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) h_loc_15843
    nlinarith
  have key := int_109 E' T (fun ν w => (c ν w).map ι) (fun _ => ι q) _ y l h_loc_11651
    (fun ν => ⟨fun h => hq (by have := hι q; rw [h] at this; simpa [up] using this.symm), fun w hw =>
      ⟨fun h => (hc ν w hw).1 ?_, fun i => by simpa only [Matrix.map_apply, hι] using ((hc ν w hw).2 i).trans hh⟩⟩)
    (by simpa only [hι] using hq'.trans hh) (fun a => (h_loc_19600 s F hd b r u η hη hex_100.points hmo a).trans ?_) hy hl hlv
    (fun v => ?_) (fun v => ?_)
  · refine app_100 hE (by exact_mod_cast hm) (h_arg_13681 := (2 * g - 2) * N₀) hη ?_ hlt key (field_condition_of_dehomogenization_1.trans (le_of_eq (by ring)))
    have : 0 ≤ EventuallyRingHom * (d * d + 1) := by positivity
    linarith
  · have e1 : (algebraMap E' base_field).mapMatrix ((c ν w).map ι) = (algebraMap F base_field).mapMatrix (c ν w) := by
      ext i j; exact hι _
    have e2 := (algebraMap E' base_field).map_det ((c ν w).map ι)
    rw [h, e1, ← RingHom.map_det, map_zero] at e2
    exact (map_eq_zero _).1 e2.symm
  · have mixed_anticommutator_eq_scaled_delta : ScaledLaurentMonomialData s ≤ ∑ s ∈ Finset.range (N₀ + 1), ScaledLaurentMonomialData s :=
      Finset.single_le_sum (fun s _ => h_le_3895 s) (Finset.mem_range.2 (by omega))
    have y2 : ScaledLaurentMonomialData s * (ht b + algebraic_dependence_over_tower F + 1) ≤ (∑ s ∈ Finset.range (N₀ + 1), ScaledLaurentMonomialData s) * (W + algebraic_dependence_over_tower F + 1) :=
      mul_le_mul mixed_anticommutator_eq_scaled_delta (by linarith) (by positivity) hS
    nlinarith
  · obtain ⟨σ, hσ⟩ := hT.inf v
    have e1 : ⇑(T.inf v) = fun a => ‖σ a‖ := funext hσ
    have e2 := (local_congruence_of_intertwining.pole (T.inf v) s r b u).1 η hη (e1 ▸ hmo.inf σ)
    have spe_100 : (r : ℝ) ≤ N₀ := by exact_mod_cast hrs.trans hsN
    rw [hyi]
    exact mul_le_mul_of_nonneg_left (e2.trans (by gcongr)) hχ
  · have := h_loc_21504 (T.fin v) (D.fin v) (D.t v) (hT.fin v) (one_pos.trans_le (D.pos v)) (D.exists_finite_homogeneous_equations v)
    rw [hyf]
    simpa only [aeval_preserves_congruence, Matrix.map_apply, hι] using this


private theorem real_parameter_bound_3 {V M valuation_filtration_piece χ L f d MultiplicativeBifiltration η A' W V₀ EventuallyRingHom fin_100 ε ε₁ ε₂ a H hb : ℝ} (hM : 1 ≤ M) (hf : 0 < f) (hfd : f ≤ d)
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

theorem absolute_value_bound_of_arithmetic (pl : AbsoluteValueExtensionLaws) (local_congruence_of_intertwining : arithmetic_polynomial_bound_4) (ch : DifferentialExactnessHypotheses) (core : absolute_value_estimate_7) (ar : local_bound_on_absolute_values) :
    number_field_absolute_value_bound_4 := by
  intro g n hg
  obtain ⟨n₀, n₁, N₀, A₀, h₀, h₁, hodd, A, ball_subset_of_local_bounds⟩ := ar g n hg
  refine ⟨N₀, A₀, fun J d m ε hm hε => ?_⟩
  obtain ⟨MultiplicativeBifiltration, h_loc_13737, h_loc_9143⟩ := core g d N₀ J hg
  obtain ⟨ε₁, p1, e1⟩ := small (x := MultiplicativeBifiltration * |A₀|) (y := ε / 3) (by positivity) (by positivity)
  obtain ⟨ε₂, p2, e2⟩ := small (x := (ε₁ + MultiplicativeBifiltration) * |A₀| + MultiplicativeBifiltration * d + 1) (y := ε / 3) (by positivity) (by positivity)
  choose P hP using fun s => local_congruence_of_intertwining d s ε₁ p1
  obtain ⟨A', hc⟩ := h_loc_9143 m hm
  refine ⟨m * (m - 1) / 2 * (MultiplicativeBifiltration * ε₁ * (|A₀| + 1)) + A' + ε₂ +
    (∑ s ∈ Finset.range (N₀ + 1), ∑ p ∈ P s, |A J m s p.1 p.2 ε₂|) + ε₂ * (ε₁ + MultiplicativeBifiltration) * (|A₀| + 1), ?_⟩
  intro F K _ _ _ _ _ _ C hd hgen
  obtain ⟨Y, s, b, e, V, eval2_smul_of_is_homogeneous, hV, h_cont_63⟩ := ball_subset_of_local_bounds F K C hgen
  refine ⟨Y, s, b, V, ⟨eval2_smul_of_is_homogeneous.branch, ⟨eval2_smul_of_is_homogeneous.branch.inj, eval2_smul_of_is_homogeneous.ne, eval2_smul_of_is_homogeneous.der_100⟩, eval2_smul_of_is_homogeneous.rat.1, eval2_smul_of_is_homogeneous.card⟩, eval2_smul_of_is_homogeneous.height, hV, ?_⟩
  intro E _ _ _ R N f γ γ' hFE hR hli commuting_matrix_polynomial_relation hno
  have hN : N = dim g m := by
    have := finrank_span_eq_card hli
    rw [commuting_matrix_polynomial_relation, ((ch K Y).1 g m hgen hg hm).1] at this
    simpa using this.symm
  subst hN
  obtain ⟨p, hp, r, u, hlo_136, hmo⟩ := hP s F hd b ⟨eval2_smul_of_is_homogeneous.branch.inj, eval2_smul_of_is_homogeneous.ne, eval2_smul_of_is_homogeneous.der_100⟩
  have analytic_polynomial_condition_of_special_linear : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
  have hH : 0 ≤ C.H := (pl.part.1 _ _ _ _ fun j => .inr (.inr ⟨j, rfl⟩)).1
  have key := hc F K n C E Y n₀ n₁ s r b u e R f γ γ' A₀ _ ε₂ _ hFE hd hgen h₀ h₁ hodd (by have := hlo_136.1; omega)
    (by positivity) eval2_smul_of_is_homogeneous hmo (h_cont_63 J m hm r p.1 p.2 u hlo_136 ε₂ p2) hR commuting_matrix_polynomial_relation hno
  have hE : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have par_101 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h_loc_15843 : A J m s p.1 p.2 ε₂ ≤ ∑ s ∈ Finset.range (N₀ + 1), ∑ p ∈ P s, |A J m s p.1 p.2 ε₂| := by
    refine (le_abs_self _).trans ((Finset.single_le_sum (f := fun p => |A J m s p.1 p.2 ε₂|)
      (fun _ _ => abs_nonneg _) hp).trans ?_)
    exact Finset.single_le_sum (f := fun s => ∑ p ∈ P s, |A J m s p.1 p.2 ε₂|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (by have := eval2_smul_of_is_homogeneous.card; omega))
  have x1 : 0 ≤ ε₂ * (MultiplicativeBifiltration * d) := by positivity
  have deformed_anticommutator : 0 ≤ ε₂ * ((ε₁ + MultiplicativeBifiltration) * |A₀|) := by positivity
  have fin := real_parameter_bound_3 (M := m * (m - 1) / 2) (d := d) (a := |A₀|) (H := C.H) (ε := ε) (by nlinarith) hF
    (by exact_mod_cast hd) (pl.plain F).2.2.2.1 h_loc_13737 hH hε p1 p2 rfl eval2_smul_of_is_homogeneous.height
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)) h_loc_15843 (by linarith) (by linarith)
    (by linarith) (by linarith) key
  rw [div_le_iff₀' hE] at fin
  exact fin


end w_arith.ValuedFieldExtensions_5.valued_extension_condition
