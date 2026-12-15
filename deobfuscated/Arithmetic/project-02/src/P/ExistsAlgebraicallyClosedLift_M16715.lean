module
public import P.ExistsRadiusOfNormalizedScaling_M42319
public import P.PlaceSelectionHeightOfConstantValues_M41762
public import P.DiscrPowLeExp_M50762
public import P.ExistsIntegralLeftInverse_M55197
public import P.FinitePlaceRelationBound_M25690

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {hT : FramePoleHypotheses} {s : WeightedBasisData} {d : ℕ} {Ω : Type}

theorem LocalMarkedLineData.exists_uniform_marked_line_radius (h_loc_22416 : padic_number_field_polynomial_condition) (hs : s.SeparatedBasisData) {V : LocalHeightFamily hT s d Ω}
    {pivot : Fin (two_mul_sub_one_mul_pred s.σ.g 4)} {A : ℕ} {c δ : ℝ} (hδ : 0 < δ) {Λ : Set (MarkedLineFamily s)}
    (h : ∀ o, LocalMarkedLineData V pivot A c δ o) (hΛ : ∀ o, (h o).filtration_pair_component = Λ) :
    ∃ ρ > (0 : ℝ), ∀ o, ¬(V.X o).size ≤ ρ * V.J o := by
  obtain ⟨D, hD⟩ := LocalMarkedLineData.exists_weighted_monomial_system hs h hΛ
  obtain ⟨c', h_ne_zero_1184, hc'⟩ := LocalMarkedLineData.exists_uniform_marked_line_bound s c
  obtain ⟨ρ₀, h_le_1312, hρ⟩ := WeightedThetaTable.exists_radius_of_normalized_scaling h_loc_22416 (fun o => (V.X o).finrank_eq) V.one_le_log_norm_discr_sum
    (MarkedLineFamily.affine_chart_of_stalk_condition Λ A pivot) D (fun o => (hD o).1) (div_pos hδ (by norm_num : (0 : ℝ) < 8))
  refine ⟨min ρ₀ (ρ₀ / c'), lt_min h_le_1312 (div_pos h_le_1312 h_ne_zero_1184), fun o hsize => ?_⟩
  have blo_104 := V.one_le_log_norm_discr_sum o
  have h_loc_322 : ∀ l, (h o).number_field_extension_identity l ∈ Λ := fun l => hΛ o ▸ Or.inl ⟨l, rfl⟩
  have h_loc_17787 : ∀ v, (h o).dedekind_extension_identity v ∈ Λ := fun v => hΛ o ▸ Or.inr ⟨v, rfl⟩
  have h_le_2422 : (V.X o).size ≤ ρ₀ * V.J o :=
    hsize.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith))
  have h_le_4494 : c' * (V.X o).size ≤ ρ₀ * V.J o := by
    have := hsize.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith))
    rw [div_mul_eq_mul_div, le_div_iff₀ h_ne_zero_1184] at this
    linarith
  have hlt := hρ o (fun v => ⟨_, h_loc_17787 v⟩) (fun w => ⟨_, h_loc_322 w.maximalIdeal⟩)
    ((ApproximateRootTranslations.number_field_log_bound_le_size _).trans h_le_2422)
    (fun w z hz => by
      have := ((hD o).2.finite_place_relation_bound (h_loc_322 w.maximalIdeal)).1 z hz
      rwa [FinitePlace.mk_maximalIdeal] at this)
    (fun v z hz => ((hc' (hD o).2 (h_loc_17787 v)).1 z hz).trans (Real.exp_le_exp.2 h_le_4494))
  have hU := (h o).dedekind_data_eq
  have hq := (h o).q_pos
  rw [place_selection_height_of_constant_values hU (r := (((h o).U * (h o).q : ℕ) : ℚ)⁻¹) (by positivity)
    (fun w => ((hD o).2.finite_place_relation_bound (h_loc_322 w.maximalIdeal)).2)
    (fun v => (hc' (hD o).2 (h_loc_17787 v)).2)] at hlt
  have exh_100 : Real.log (((((h o).U * (h o).q : ℕ) : ℚ)⁻¹ : ℚ) : ℝ) + Real.log (h o).U = -Real.log (h o).q := by
    push_cast
    rw [Real.log_inv, Real.log_mul (by positivity) (by positivity)]
    ring
  rw [exh_100] at hlt
  have hd : (1 : ℝ) ≤ finrank ℚ (V.X o).F := by exact_mod_cast Module.finrank_pos
  have hq' := (h o).local_data_eq_1
  have hlq : 0 ≤ Real.log (h o).q := le_trans (by positivity) hq'
  nlinarith [mul_le_mul_of_nonneg_right hd hlq]

private def LocalMarkedLineData.exists_algebraically_closed_lift {V : LocalHeightFamily hT s d Ω} {pivot : Fin (two_mul_sub_one_mul_pred s.σ.g 4)} {A : ℕ}
    {c δ : ℝ} {p : Ω → Prop} {o : Subtype p} (h : LocalMarkedLineData V pivot A c δ o.1) :
    LocalMarkedLineData (V.exi_108 Subtype.val) pivot A c δ o where
  q := h.q
  U := h.U
  t := h.t
  number_field_extension_identity := h.number_field_extension_identity
  dedekind_extension_identity := h.dedekind_extension_identity
  q_pos := h.q_pos
  dedekind_data_eq := h.dedekind_data_eq
  laurent_single_one_ne_zero := h.laurent_single_one_ne_zero
  log_modulus_le := h.log_modulus_le
  log_height_parameter_bound := h.log_height_parameter_bound
  field_data_eq := h.field_data_eq
  local_data_eq_1 := h.local_data_eq_1
  power_bound_of_exponent_cases := h.power_bound_of_exponent_cases
  ideal_data_eq := h.ideal_data_eq
  inherited_eq := h.inherited_eq

theorem LocalHeightFamily.chart_scale_le_exp (h_loc_22416 : padic_number_field_polynomial_condition) (hs : s.SeparatedBasisData) (V : LocalHeightFamily hT s d Ω)
    {δ : ℝ} (hδ : 0 < δ) : ∃ ρ > (0 : ℝ), ∀ o, (V.X o).size ≤ ρ * V.J o →
      ∀ a, V.lam o ⟨ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le, a⟩ ≤ Real.exp (δ * V.J o) := by
  classical
  obtain ⟨A, c, -, hch⟩ := V.exp_le_lambda_of_pivot hδ
  obtain ⟨ρ, hρ, hP⟩ := exists_uniform_radius_of_fiberwise (S := Fin (two_mul_sub_one_mul_pred s.σ.g 4) × Set (MarkedLineFamily s)) id
    (P := fun ρ pl => ∀ o : {o : Ω // ∃ h : LocalMarkedLineData V pl.1 A c δ o, h.filtration_pair_component = pl.2},
      ¬(V.X o.1).size ≤ ρ * V.J o.1)
    (fun ρ ρ' pl _ h_le_462 hP o hle => hP o
      (hle.trans (mul_le_mul_of_nonneg_right h_le_462 (by linarith [V.one_le_log_norm_discr_sum o.1]))))
    (fun pl => by
      obtain ⟨ρ, hρ, hP⟩ := LocalMarkedLineData.exists_uniform_marked_line_radius h_loc_22416 hs (V := V.exi_108 Subtype.val) hδ
        (Λ := pl.2)
        (fun (o : {o : Ω // ∃ h : LocalMarkedLineData V pl.1 A c δ o, h.filtration_pair_component = pl.2}) =>
          LocalMarkedLineData.exists_algebraically_closed_lift (Classical.choose o.2))
        (fun o => Classical.choose_spec o.2)
      exact ⟨ρ, hρ, fun determinant_equations_of_special_linear mat_106 => by obtain rfl : determinant_equations_of_special_linear = pl := mat_106; exact hP⟩)
  refine ⟨ρ, hρ, fun o hsize a => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have := Nonempty.intro a
  obtain ⟨pivot, hmax⟩ := Finite.exists_max fun b => V.lam o ⟨ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le, b⟩
  obtain ⟨hc⟩ := hch o pivot hmax (hlt.le.trans (hmax a))
  exact hP (pivot, hc.filtration_pair_component) ⟨o, hc, rfl⟩ hsize

end w_arith.scalar_extension_condition_1
