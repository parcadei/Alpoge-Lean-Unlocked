import P.ModelLiftingPrinciples_M89658
import P.ResidueMeasureTheorem_M77512

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.E (augmented_index_sum CharZeroCoordinateData uniform_polynomial_criterion permute_configuration modular_observable_condition)
open w_arith.E.RationalUltrascale (cont_diff_at_complex_linear_apply)

variable {A : MaskedCoefficientBounds} {n : ℕ}

private theorem scale_separation_lower_bound {L : ArithmeticScaleData A n} (hL : L.ScaleSeparationBounds) : 101 ≤ L.J := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.hundred_le_u_of_scale_separation.1
  have hx : (100 : ℝ) ≤ L.x := hU.trans hL.size.2.2.2
  have hH : (1 : ℝ) ≤ L.H := hL.size.2.2.1
  have ten_101 : (1 : ℝ) ≤ (L.U : ℝ) ^ 36 := one_le_pow₀ (by linarith)
  have := mul_le_mul ten_101 (le_refl (L.H + L.x)) (by linarith) (by linarith)
  linarith [hL.size.1]

private theorem height_nonneg_of_separation {L : ArithmeticScaleData A n} (hL : L.ScaleSeparationBounds) : 0 ≤ L.h := by
  have := scale_separation_lower_bound hL
  unfold ArithmeticScaleData.h
  exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)

private theorem local_log_height_eq_sum {L : ArithmeticScaleData A n} (hL : L.ScaleSeparationBounds) : L.local_log_height = (L.U : ℝ) ^ 2 * L.h := by
  have hU : (0 : ℝ) < L.U := by exact_mod_cast (by have := hL.hundred_le_u_of_scale_separation.1; omega : 0 < L.U)
  unfold ArithmeticScaleData.local_log_height ArithmeticScaleData.h
  field_simp

private theorem weighted_log_sum_nonneg {L : ArithmeticScaleData A n} (hL : L.ScaleSeparationBounds) : 0 ≤ L.local_log_height := by
  rw [local_log_height_eq_sum hL]
  exact mul_nonneg (by positivity) (height_nonneg_of_separation hL)

private theorem epsilon_nonneg_1 (L : ArithmeticScaleData A n) : 0 ≤ L.ε := by
  unfold ArithmeticScaleData.ε
  positivity

private theorem first_scale_nonneg {L : ArithmeticScaleData A n} (hL : L.ScaleSeparationBounds) : 0 ≤ L.μ₁ :=
  (by positivity : (0 : ℝ) ≤ (L.U : ℝ) ^ 15 * L.J ^ 2).trans hL.prime_density_constant.2.2.1

private theorem twice_step_le_scale {L : ArithmeticScaleData A n} (hL : L.ScaleSeparationBounds) : 2 * L.J ≤ L.μ₁ := by
  have blo_104 := scale_separation_lower_bound hL
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.hundred_le_u_of_scale_separation.1
  have ten_101 : (1 : ℝ) ≤ (L.U : ℝ) ^ 15 := one_le_pow₀ (by linarith)
  have h1 : 2 * L.J ≤ L.J ^ 2 := by nlinarith
  have h2 : L.J ^ 2 ≤ (L.U : ℝ) ^ 15 * L.J ^ 2 := le_mul_of_one_le_left (by positivity) ten_101
  linarith [hL.prime_density_constant.2.2.1]

private theorem periodic_submodule_mono (S : SubobjectIntervalQuotient A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    {Z : 𝒜 → augmented_index_sum} {w : σ → 𝒜 → A.Pol_101} {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e e' p p' m m' : ℝ}
    (h : S.PeriodicSubmodule Z w a y e p m) (he : e ≤ e') (hp : p' ≤ p) (hm : m ≤ m') :
    S.PeriodicSubmodule Z w a y e' p' m' := by
  unfold SubobjectIntervalQuotient.PeriodicSubmodule SubobjectIntervalQuotient.hol_101 SubobjectIntervalQuotient.weighted_realization_estimate at *
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB.trans (mul_le_mul_of_nonneg_right hm (zero_le_one.trans A.one_le_dim)),
    fun P hP h_loc_24806 => ⟨(hq P hP h_loc_24806).1, fun E hE => ((hq P hP h_loc_24806).2 E ?_).trans he⟩⟩
  unfold modular_observable_condition at *
  exact ⟨hE.1, hE.2.trans hp⟩

private theorem smooth_homogeneous_pair (hb : number_field_prime_condition_13) {L : ArithmeticScaleData A n} (hL : L.ScaleSeparationBounds) {𝒜 : Type}
    [Fintype 𝒜] [DecidableEq 𝒜] {Z : 𝒜 → augmented_index_sum} {z : 𝒜 → ℝ} (int_109 : CharZeroCoordinateData Z z 0)
    (hz : ∀ α, L.x ≤ z α) (hN : Fintype.card 𝒜 ≤ L.N) : L.S.Inv_100 Z L.π := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.hundred_le_u_of_scale_separation.1
  have ten_101 : (2 : ℝ) ≤ (L.U : ℝ) ^ 20 := by
    have : (L.U : ℝ) ≤ (L.U : ℝ) ^ 20 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hcard : (Fintype.card 𝒜 : ℝ) ≤ L.N := by exact_mod_cast hN
  have lie_103 : (0 : ℝ) ≤ L.N := Nat.cast_nonneg _
  have h2 : 2 * (Fintype.card 𝒜 : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by nlinarith
  have hle : 2 * (Fintype.card 𝒜 : ℝ) * Real.exp (n * L.S.residue_polynomial_1 - L.x) ≤ L.π :=
    (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans hL.analytic_component_size.2.2.1
  intro P hP
  obtain ⟨E, hE⟩ := (hb Z z L.x int_109).1 L.S hz P hP
  unfold modular_observable_condition at *
  exact ⟨E, hE.1, hE.2.trans hle⟩

private theorem sum_weights_relation {σ σ' : Type} (o : σ → ℕ) (o' : σ' → ℕ) :
    sum_weights (relation_of_nonmembership (n := n) o) (relation_of_nonmembership o') = relation_of_nonmembership (Sum.elim o o') := by
  funext q
  rcases q with ⟨α | α, j⟩ <;> rfl

variable {L : ArithmeticScaleData A n} {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
  {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.Pol_101} {o : σ → ℕ} {D : ℝ} {c : ℕ}

private theorem weighted_order_bound_zero (hlb : prime_degree_condition_3) (hL : L.ScaleSeparationBounds) (hw : ∀ P, projective_direction_relation P w) :
    L.weighted_order_bound z w 0 0 0 := by
  classical
  have h0 : relation_of_nonmembership (n := n) (0 : σ → ℕ) = 0 := by
    funext q
    simp [relation_of_nonmembership]
  unfold ArithmeticScaleData.weighted_order_bound
  rw [h0]
  simpa using ((hlb L hL).2 z w).1 hw

private theorem weighted_order_bound_mono (hlb : prime_degree_condition_3) (hL : L.ScaleSeparationBounds) (h : L.weighted_order_bound z w o D c) {D' : ℝ}
    {c' : ℕ} (hD : D ≤ D') (hc : c ≤ c') : L.weighted_order_bound z w o D' c' := by
  classical
  unfold ArithmeticScaleData.weighted_order_bound at *
  refine (((hlb L hL).2 z w).2 _ _ _ h).1 _ _ ?_ hc
  have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
  have h1 := mul_le_mul_of_nonneg_left hD L.S.parameter_nonneg_4
  have h2 := mul_le_mul_of_nonneg_right hc' (weighted_log_sum_nonneg hL)
  have h3 := mul_le_mul_of_nonneg_right hc' (height_nonneg_of_separation hL)
  linarith

private theorem weighted_order_bound_step (hlb : prime_degree_condition_3) (hL : L.ScaleSeparationBounds) (h : L.weighted_order_bound z w o D c) :
    L.weighted_order_bound z w o (D - (L.U : ℝ) ^ 30 * L.x) (c + 1) := by
  classical
  unfold ArithmeticScaleData.weighted_order_bound at *
  refine (((hlb L hL).2 z w).2 _ _ _ h).1 _ _ ?_ (Nat.le_succ c)
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.hundred_le_u_of_scale_separation.1
  have hx : (0 : ℝ) ≤ L.x := by linarith [hL.size.2.2.2]
  have hH : (0 : ℝ) ≤ L.H := by linarith [hL.size.2.2.1]
  have ten_101 : (L.U : ℝ) ^ 31 ≤ (L.U : ℝ) ^ 36 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hJx : (L.U : ℝ) ^ 30 * L.x * L.U ≤ L.J := by
    have e : (L.U : ℝ) ^ 30 * L.x * L.U = (L.U : ℝ) ^ 31 * L.x := by ring
    have h1 := mul_le_mul_of_nonneg_right ten_101 hx
    have h2 : (L.U : ℝ) ^ 36 * L.x ≤ (L.U : ℝ) ^ 36 * (L.H + L.x) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [hL.size.1]
  have hκ : L.S.κ ≤ (L.S.lam : ℝ) ^ 2 := by
    have : (0 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 := by positivity
    linarith [hL.lam.2.2]
  have h_loc_7893 : (0 : ℝ) < L.U := by linarith
  have key : L.S.κ * ((L.U : ℝ) ^ 30 * L.x) ≤ L.local_log_height := by
    unfold ArithmeticScaleData.local_log_height
    rw [le_div_iff₀ h_loc_7893]
    have := mul_le_mul hκ hJx (by positivity) (by positivity)
    linarith
  have e : L.S.κ * (D - (L.U : ℝ) ^ 30 * L.x) = L.S.κ * D - L.S.κ * ((L.U : ℝ) ^ 30 * L.x) := by
    ring
  push_cast
  rw [e]
  linarith [height_nonneg_of_separation hL]

private theorem weighted_order_bound_comp (hlb : prime_degree_condition_3) (hL : L.ScaleSeparationBounds) (h : L.weighted_order_bound z w o D c) {τ : Type}
    [Fintype τ] (f : τ → σ) (hf : Function.Injective f)
    (ho : ∀ α, α ∉ Set.range f → o α = 0) : L.weighted_order_bound z (w ∘ f) (o ∘ f) D c := by
  classical
  unfold ArithmeticScaleData.weighted_order_bound at *
  refine (((hlb L hL).2 z w).2 _ _ _ h).2.1 f hf fun q hq => ?_
  simp [relation_of_nonmembership, ho q.1 hq]

private theorem weighted_order_matrix_bound [DecidableEq σ] (uniform_intermediate_valuation_condition_1 : subobject_interval_small_exception_laws) (hb : number_field_prime_condition_13) (eventually_det_norm_controls_sum : local_factor_prime_field_condition)
    (hL : L.ScaleSeparationBounds) (h : L.weighted_order_bound z w o D c) (g : Matrix σ σ A.Pol_101) (ho : ∀ α, o α ≤ n)
    (dif_105 : g.det ≠ 0) (exh_100 : log_residue_norm g.det ≤ L.J) (hg : ∀ α β, g α β ≠ 0 → o α ≤ o β) (hz : ∀ α, L.x ≤ z α)
    (hN : Fintype.card 𝒜 ≤ L.N) : L.weighted_order_bound z (g * Matrix.of w) o D (c + 1) := by
  unfold ArithmeticScaleData.weighted_order_bound ArithmeticScaleData.Lift SubobjectIntervalQuotient.PeriodicSubmodule SubobjectIntervalQuotient.weighted_realization_estimate at *
  intro Z int_109
  obtain ⟨y, ⟨exists_map_of_commuting_action, h_loc_19286, exists_gl_of_dyadic_inverse⟩, hr⟩ := h Z int_109
  have extended_function_family := smooth_homogeneous_pair hb hL int_109 hz hN
  refine ⟨y, ⟨exists_map_of_commuting_action, h_loc_19286, ?_⟩, ?_⟩
  · push_cast
    linarith [weighted_log_sum_nonneg hL, height_nonneg_of_separation hL]
  · have hunit := (uniform_intermediate_valuation_condition_1 L.S).unit g.det L.J dif_105 exh_100
    refine (uniform_intermediate_valuation_condition_1 L.S).mono ((uniform_intermediate_valuation_condition_1 L.S).and hr hunit) ?_ ?_
    · push_cast
      linarith [twice_step_le_scale hL]
    · intro P hP hq
      obtain ⟨⟨hfr, hrep⟩, hu⟩ := hq
      obtain ⟨E₀, h_loc_16118⟩ := extended_function_family P hP
      refine ⟨(eventually_det_norm_controls_sum L.S P w E₀ o g hP hfr h_loc_16118.1 ho hu hg).1, fun E hE => ?_⟩
      rw [(eventually_det_norm_controls_sum L.S P w E o g hP hfr hE.1 ho hu hg).2]
      refine (hrep E hE).trans ?_
      push_cast
      linarith [epsilon_nonneg_1 L]

private theorem weighted_order_injective_reindex (hb : number_field_prime_condition_13) (hf : prime_decomposition_condition) (h_loc_9962 : arithmetic_mv_polynomial_condition) (hL : L.ScaleSeparationBounds)
    (h : L.weighted_order_bound z w o D c) {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜' → 𝒜)
    (w' : σ → 𝒜' → A.Pol_101) (hf' : Function.Injective f) (hw : ∀ α v, gram_form_eq_quadratic_of_sum w α v = gram_form_eq_quadratic_of_sum w' α (v ∘ f))
    (hz : ∀ α, L.x ≤ z α) (hN : Fintype.card 𝒜 ≤ L.N) (ho : ∀ α, o α ≤ n)
    (hs : ∑ α, o α ≤ L.U) : L.weighted_order_bound (z ∘ f) w' o D (c + 1) := by
  classical
  obtain ⟨finite_measure_spec, -, -, -, -, -, -, finite_measure_condition_holds, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, finite_type_condition_holds⟩ := w_arith.E.residue_measure_theorem
  unfold ArithmeticScaleData.weighted_order_bound ArithmeticScaleData.Lift at *
  intro Z' hZ'
  obtain ⟨V, I, -, hV⟩ := finite_measure_condition_holds ∅ z
  have hV0 : CharZeroCoordinateData V z 0 := ⟨fun b => ⟨I, hV.1 b⟩, le_of_eq (by rw [hV.2, weighted_family_self])⟩
  have h_loc_1837 : CharZeroCoordinateData (V ∘ f) (z ∘ f) 0 := finite_measure_spec V z 0 hV0 ⟨f, hf'⟩
  obtain ⟨g, hg⟩ := finite_type_condition_holds (V ∘ f) Z' (z ∘ f) 0 0 h_loc_1837 hZ'
  obtain ⟨y, ⟨exists_map_of_commuting_action, -, exists_gl_of_dyadic_inverse⟩, hr⟩ := h V hV0
  have hD : A.D y ≤ ((1 : ℝ≥0) : ℝ) *
      (L.S.κ * D + ((c + 1 : ℕ) : ℝ) * L.local_log_height + ((c + 1 : ℕ) : ℝ) * L.h) := by
    rw [NNReal.coe_one, one_mul]
    push_cast
    linarith [weighted_log_sum_nonneg hL, height_nonneg_of_separation hL]
  have hrep : L.S.PeriodicSubmodule V w ((1 : ℝ≥0) • relation_of_nonmembership o) y (((1 : ℝ≥0) : ℝ) * (c * L.ε)) (90 * L.π)
      (c * L.μ₁) := by
    rw [one_smul, NNReal.coe_one, one_mul]
    exact periodic_submodule_mono _ hr le_rfl (by linarith [hL.analytic_component_size.1]) le_rfl
  have hoff : uniform_polynomial_criterion (permute_configuration g (cont_diff_at_complex_linear_apply (fun v : 𝒜 → ℤ => v ∘ f) V)) Z' L.π := by
    unfold uniform_polynomial_criterion at hg ⊢
    exact hg.trans (by linarith [hL.analytic_component_size.1])
  have h_loc_4294 : weight_map_compatible (fun v : 𝒜 → ℤ => v ∘ f) w' w :=
    ⟨⟨fun _ _ => rfl, fun u => ⟨Function.extend f u 0, funext fun α => hf'.extend_apply u 0 α⟩⟩,
      hw⟩
  have hcard : Fintype.card 𝒜' ≤ L.N := (Fintype.card_le_of_injective f hf').trans hN
  have hsum : ∑ q, (relation_of_nonmembership o q : ℝ) ≤ L.U := (h_loc_9962 L.S o ho).2.1.trans (by exact_mod_cast hs)
  obtain ⟨y', hy', hr'⟩ := hf L hL V Z' (fun v => v ∘ f) w w' (relation_of_nonmembership o) y g 1 _ _ _ one_pos exists_map_of_commuting_action hD
    hrep (smooth_homogeneous_pair hb hL hV0 hz hN) (fun α => hV0.1 α) hoff h_loc_4294 hcard hsum
  refine ⟨y', hy', periodic_submodule_mono _ hr' ?_ le_rfl ?_⟩
  · push_cast
    linarith [epsilon_nonneg_1 L]
  · push_cast
    linarith [first_scale_nonneg hL]

private theorem weighted_order_combine (hlb : prime_degree_condition_3) (hls : scale_lift_block_sum_laws) (hL : L.ScaleSeparationBounds) (h : L.weighted_order_bound z w o D c)
    {𝒜' σ' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] [Fintype σ'] {z' : 𝒜' → ℝ}
    {w' : σ' → 𝒜' → A.Pol_101} {o' : σ' → ℕ} {D' : ℝ} {c' : ℕ} (h' : L.weighted_order_bound z' w' o' D' c')
    (h_loc_2816 : L.AffineRelationSystem (Sum.elim z z') (relation_of_nonmembership (Sum.elim o o'))
      (L.S.κ * (D + D') + (c + c' + 1 : ℕ) * L.local_log_height) (c + c')) :
    L.weighted_order_bound (Sum.elim z z') (block_sum_weights w w') (Sum.elim o o') (D + D') (c + c' + 2) := by
  classical
  obtain ⟨finite_measure_spec, -⟩ := w_arith.E.residue_measure_theorem
  have hU : (2 : ℝ) ≤ L.U := by exact_mod_cast (by have := hL.hundred_le_u_of_scale_separation.1; omega : 2 ≤ L.U)
  have h0 := height_nonneg_of_separation hL
  have mat_110 : ∀ k : ℕ, k ≤ L.U → (k : ℝ) * L.h ≤ L.local_log_height / 2 := by
    intro k hk
    have hk' : (k : ℝ) ≤ L.U := by exact_mod_cast hk
    rw [local_log_height_eq_sum hL]
    have h1 := mul_le_mul_of_nonneg_right hk' h0
    have h3 : 0 ≤ (L.U : ℝ) * ((L.U : ℝ) - 2) * L.h :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) h0
    have h2 : (L.U : ℝ) * L.h ≤ (L.U : ℝ) ^ 2 * L.h / 2 := by nlinarith
    linarith
  have hc : c ≤ L.U := le_trans (Nat.le_add_right c c') h_loc_2816.lie_102
  have hc' : c' ≤ L.U := le_trans (Nat.le_add_left c' c) h_loc_2816.lie_102
  unfold ArithmeticScaleData.weighted_order_bound at *
  intro Z int_109
  have h_loc_18142 : CharZeroCoordinateData (Z ∘ Sum.inl) z 0 := finite_measure_spec Z (Sum.elim z z') 0 int_109 Function.Embedding.inl
  have h_loc_12931 : CharZeroCoordinateData (Z ∘ Sum.inr) z' 0 := finite_measure_spec Z (Sum.elim z z') 0 int_109 Function.Embedding.inr
  obtain ⟨y₁, ⟨h_arg_4194, -, h_loc_14359⟩, -⟩ := h _ h_loc_18142
  obtain ⟨y₂, ⟨h_arg_5468, -, h_loc_17760⟩, -⟩ := h' _ h_loc_12931
  have n₁ := A.degree_nonneg_of_rank_zero h_arg_4194
  have n₂ := A.degree_nonneg_of_rank_zero h_arg_5468
  have hl₁ : L.Lift z w (relation_of_nonmembership o) (L.S.κ * D + c * L.local_log_height + L.local_log_height / 2) c :=
    (((hlb L hL).2 z w).2 _ _ _ h).1 _ _ (by linarith [weighted_log_sum_nonneg hL]) le_rfl
  have hl₂ : L.Lift z' w' (relation_of_nonmembership o') (L.S.κ * D' + c' * L.local_log_height + L.local_log_height / 2) c' :=
    (((hlb L hL).2 z' w').2 _ _ _ h').1 _ _ (by linarith [weighted_log_sum_nonneg hL]) le_rfl
  have e : L.S.κ * D + c * L.local_log_height + L.local_log_height / 2 + (L.S.κ * D' + c' * L.local_log_height + L.local_log_height / 2) =
      L.S.κ * (D + D') + ((c + c' + 1 : ℕ) : ℝ) * L.local_log_height := by
    push_cast
    ring
  have h_loc_12685 := h_loc_2816
  rw [← e, ← sum_weights_relation o o'] at h_loc_12685
  have hsum := hls L hL z z' w w' _ _ _ _ c c' (by linarith [mat_110 c hc])
    (by linarith [mat_110 c' hc']) h_loc_12685 hl₁ hl₂
  rw [e, sum_weights_relation o o'] at hsum
  refine (((hlb L hL).2 _ _).2 _ _ _ hsum).1 _ _ ?_ (by omega) Z int_109
  push_cast
  linarith [weighted_log_sum_nonneg hL]

theorem compatibility_condition_holds_1 : compatibility_condition_13 := by
  intro uniform_intermediate_valuation_condition_1 _ hb hf hlb hls h_loc_9962 eventually_det_norm_controls_sum A n L hL 𝒜 σ _ _ _ _ z w o D c
  exact ⟨weighted_order_bound_zero hlb hL, fun h => ⟨fun _ _ hD hc => weighted_order_bound_mono hlb hL h hD hc,
    weighted_order_bound_step hlb hL h,
    fun g ho dif_105 exh_100 hg hz hN => weighted_order_matrix_bound uniform_intermediate_valuation_condition_1 hb eventually_det_norm_controls_sum hL h g ho dif_105 exh_100 hg hz hN,
    fun f hf' ho => weighted_order_bound_comp hlb hL h f hf' ho,
    fun f w' hf' hw hz hN ho hs => weighted_order_injective_reindex hb hf h_loc_9962 hL h f w' hf' hw hz hN ho hs,
    fun _ _ _ _ _ h_loc_2816 h' => weighted_order_combine hlb hls hL h h' h_loc_2816⟩⟩

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
