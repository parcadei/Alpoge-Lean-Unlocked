import P.CompactChartDensityGluing_M89898

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.valued_extension_condition

open Module IntermediateFieldIndependence_2 NumberField DynamicalSetting_1
open scoped Classical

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

theorem core_of_filtered_valuation_hypotheses : valuation_extension_condition_5 := by
  intro pl local_congruence_of_intertwining ch st left modular_coordinate_value psum g d N₀ hg
  obtain ⟨EventuallyRingHom, h_loc_15843, h_loc_21325⟩ := modular_coordinate_value d N₀
  choose ScaledLaurentMonomialData h_le_3895 h_loc_19600 using fun s => local_congruence_of_intertwining.height d s
  have hχ : (0 : ℝ) ≤ 2 * g - 2 := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  have hS : 0 ≤ ∑ s ∈ Finset.range (N₀ + 1), ScaledLaurentMonomialData s := Finset.sum_nonneg fun s _ => h_le_3895 s
  refine ⟨EventuallyRingHom * (d * d + 1) + ∑ s ∈ Finset.range (N₀ + 1), ScaledLaurentMonomialData s + (2 * g - 2) * N₀, by positivity, fun m hm => ?_⟩
  obtain ⟨is_dependent_over_set, hleft⟩ := left N₀ m (dim g m) (by omega)
  refine ⟨is_dependent_over_set + m * (m - 1) / 2 * ((2 * g - 2) * Real.log N₀.factorial + (2 * g - 2) * (N₀ * N₀)), ?_⟩
  intro F K _ _ _ _ _ _ n C E _ _ _ X Y n₀ n₁ s r b u e R f γ γ' A₀ η ε B hFE hd hgen h₀ h₁ hodd hrs hη hX eval2_smul_of_is_homogeneous hmo h_cont_63
    hR commuting_matrix_polynomial_relation hno
  obtain ⟨hex_100, h_le_8740⟩ := st F K n C g n₀ n₁ N₀ s Y b e A₀ eval2_smul_of_is_homogeneous
  obtain ⟨P⟩ := pl.finite_place_sum_bound F
  obtain ⟨c, q, ⟨hq, hq', hc⟩, h_loc_21504⟩ := h_loc_21325 F K n C hd P Y s r g n₀ n₁ b u η _ e R hex_100 hmo hgen hg h₀ h₁ hodd
    eval2_smul_of_is_homogeneous.rat.2 h_le_8740 fun l => (hR l).imp id fun ⟨ν, h, h'⟩ => ⟨ν, ch.number_field_abs_value_condition_5 F K n C X Y g ν l hX hex_100.rat h, h'⟩
  obtain ⟨Z, int_109⟩ := h_cont_63 _ ((((ch.form K X).2.2 Y).2.2 m).2.2 _ f commuting_matrix_polynomial_relation)
  obtain ⟨E', _, _, _, h_loc_108, h_loc_11651⟩ := (pl.plain E).2.1 Z
  obtain ⟨T, hT⟩ := pl.ext E'
  obtain ⟨D⟩ := pl.below F E' T (hFE.trans h_loc_108)
  choose ι hι using fun a : F => (hFE.trans h_loc_108) (up a) ⟨a, rfl⟩
  obtain ⟨y, hy, hyi, hyf, field_condition_of_dehomogenization_1⟩ := psum F E' P T D R N₀.factorial (2 * g - 2) ((2 * g - 2) * (N₀ * (N₀ + η)))
    N₀.factorial_ne_zero hχ
  obtain ⟨l, hl, hlv, hlt⟩ := hleft F K n C E E' T X Y s b f γ γ' hT h_loc_108 hex_100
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
    simpa only [uniform_pair_approximation, aeval_preserves_congruence, Matrix.map_apply, hι] using this

end w_arith.ValuedFieldExtensions_5.valued_extension_condition
