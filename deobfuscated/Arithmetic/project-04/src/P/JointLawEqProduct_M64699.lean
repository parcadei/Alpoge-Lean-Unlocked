module

public import P.FlatBoundOfSurjectiveTests_M91480

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition.FiniteMeasureSpaces
open UltrafilterScale FinitePrimeMeasures

variable {R : UltrafilterScale} {σ κ τ : Type} [Fintype σ] [Fintype κ] [Fintype τ]

theorem tendsto_log_div_scale : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp index_tendsto_at_top

theorem eventually_one_le_log : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Real.log (R.J i) :=
  (Real.tendsto_log_atTop.comp index_tendsto_at_top).eventually_ge_atTop 1

theorem eventually_le_exp_of_valuation_condition {z : ℕ → ℝ} (hz : R.max_valuation_eq_pow_mul_max_valuation z) : ∀ᶠ i in (R.U : Filter ℕ), R.J i ≤ Real.exp (z i) := by
  filter_upwards [hz.1, eventually_one_le_log, eventually_index_pos] with i h₁ h₂ blo_104
  rw [← Real.log_le_iff_le_exp blo_104]
  rw [ultrafilter_scale_value] at h₁
  nlinarith

theorem joint_law_eq_product {x y : ℕ → ℝ} {a c : ℕ → ℕ} (hx : R.max_valuation_eq_pow_mul_max_valuation x) (h : ∀ᶠ i in (R.U : Filter ℕ),
    1 ≤ c i ∧ R.J i * c i ≤ Real.exp (y i) ∧ R.J i * (a i * Real.exp (y i)) ≤ c i * Real.exp (x i)) :
    R.admissible_error_sequence fun i => 2 * (a i * Real.exp (y i) / c i + 1) / Real.exp (x i) + 2 * c i / Real.exp (y i) +
      2 * c i / Real.exp (x i + Real.log (c i)) := by
  refine admissible_error_sequence.add (admissible_error_sequence.add ?_ (admissible_error_of_exp_bound (h.mono fun _ h => h.2.1))) (admissible_error_of_exp_bound ?_)
  · refine is_big_o_of_nonneg_of_eventually_le (admissible_error_const_div 4) (fun i => by positivity) ?_
    filter_upwards [h, eventually_le_exp_of_valuation_condition hx, eventually_index_pos] with i h hx blo_104
    have hc : (0 : ℝ) < c i := by exact_mod_cast h.1
    have h₁ : R.J i * (a i * Real.exp (y i) / c i) ≤ Real.exp (x i) := by
      rw [← mul_div_assoc, div_le_iff₀' hc]
      exact h.2.2
    rw [div_le_div_iff₀ (Real.exp_pos _) blo_104]
    linarith
  · filter_upwards [h, eventually_le_exp_of_valuation_condition hx] with i h hx
    have hc : (0 : ℝ) < c i := by exact_mod_cast h.1
    rw [Real.exp_add, Real.exp_log hc]
    gcongr

theorem map_pair_eq_prod_of_ne (μ : σ → Measure ℤ) [∀ α, IsProbabilityMeasure (μ α)] {α γ : σ} (eva_108 : α ≠ γ) :
    (Measure.pi μ).map (fun v => (v α, v γ)) = (μ α).prod (μ γ) := by
  have h := (iIndepFun_pi (μ := μ) (X := fun _ x => x) fun _ => aemeasurable_id).indepFun eva_108
  rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply α).aemeasurable
    (measurable_pi_apply γ).aemeasurable).1 h, (measurePreserving_eval μ α).map_eq, (measurePreserving_eval μ γ).map_eq]

theorem eventually_coprime_residue_bound {Z : σ → prime_residue_family} {z : σ → ℕ → ℝ} (h : R.prime_residue_bounds Z z) {α γ : σ} (eva_108 : α ≠ γ) {a c : ℕ → ℕ}
    (hac : ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (a i) (c i))
    (hc : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ c i ∧ R.J i * c i ≤ Real.exp (z γ i) ∧
      R.J i * (a i * Real.exp (z γ i)) ≤ c i * Real.exp (z α i))
    (hs : R.max_valuation_eq_pow_mul_max_valuation fun i => z α i + Real.log (c i)) :
    R.locus_weight_bound (algebraic_relation_of_cofinite_specializations c • Z α + algebraic_relation_of_cofinite_specializations a • Z γ) fun i => z α i + Real.log (c i) := by
  refine locus_weight_bound_of_local (fun i => ((h.1 α i).exi_114 (h.1 γ i)).comp fun v => c i * v.1 + a i * v.2) hs ?_
  refine ((h.product_measure_weight_bound fun i v => (c i : ℤ) * v α + a i * v γ).add (joint_law_eq_product (h.2.1 α) hc)).mono'
    (Eventually.of_forall fun _ => measure_weight_nonneg_1 _ _) ?_
  filter_upwards [hac, hc] with i hac hc
  refine (valuation_bound_triangle _ _ _).trans (add_le_add le_rfl ?_)
  have := exponential_threshold_estimate (z α i) (z γ i) hc.1 hac
  rwa [← map_pair_eq_prod_of_ne (fun α => exists_threshold_for_log_bound (z α i)) eva_108, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    at this

theorem admissible_error_of_log_bound {z : ℕ → ℝ} {t : ℝ} (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) {Q : ℕ → ℕ}
    (h1 : ∀ i, 1 ≤ Q i) (hE : R.finite_family_count_condition (algebraic_relation_of_cofinite_specializations Q)) (hQ : Q = 1 ∨ R.hom_100 (fun i => Real.log (Q i)) < t) :
    R.admissible_error_sequence fun i => valuation_bound_weighted_family ((exists_threshold_for_log_bound (z i)).map fun x => x % (Q i : ℤ)) (integer_measure (Q i)) := by
  rcases hQ with hQ | hQ
  · simp only [hQ, Pi.one_apply, Nat.cast_one, map_mod_one, weighted_family_self]
    exact admissible_error_zero
  refine (admissible_error_of_exp_bound ?_).mono (fun _ => measure_weight_nonneg_1 _ _) fun i => residue_measure_error_le _ (h1 i)
  have h₁ := tendsto_log_div_scale.add hE.tendsto_log_ratio_and_nonneg.1
  rw [zero_add] at h₁
  filter_upwards [h₁.eventually_lt hz hQ, eventually_index_pos] with i hi blo_104
  have h_ne_zero_368 : (0 : ℝ) < Q i := by exact_mod_cast h1 i
  rw [← add_div, div_lt_div_iff_of_pos_right blo_104, ← Real.log_mul blo_104.ne' h_ne_zero_368.ne'] at hi
  exact ((Real.log_lt_iff_lt_exp (mul_pos blo_104 h_ne_zero_368)).1 hi).le

theorem weighted_residue_sum_bound_1 {X Y : κ → prime_residue_family} {W : τ → prime_residue_family} {x y : ℕ → ℝ} {w : τ → ℕ → ℝ} {u : ℕ → ℕ}
    (h : R.prime_residue_bounds (Sum.elim X (Sum.elim Y W)) (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w)))
    (hu : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧ R.J i * u i ≤ Real.exp (y i) ∧
      R.J i * ((1 : ℕ) * Real.exp (y i)) ≤ u i * Real.exp (x i)) {t t' : ℝ}
    (ht : Tendsto (fun i => (x i + Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 t))
    (ht' : Tendsto (fun i => (y i - Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 t')) :
    R.PeriodIsogenyData (Sum.elim (fun k => algebraic_relation_of_cofinite_specializations u • X k + Y k) (Sum.elim X W))
      (Sum.elim (fun _ => t) (Sum.elim (fun _ => t') fun β => R.hom_100 (w β))) := by
  intro Q h1 hE hQ
  have h_loc_21736 : ∀ s i, (1 : ℤ) ≤ Q s i := fun s i => by exact_mod_cast h1 s i
  let φ : ℕ → κ → ℤ × ℤ → ℤ × ℤ := fun i k v => ((u i * v.1 + v.2) % Q (.inl k) i, v.1 % Q (.inr (.inl k)) i)
  let ψ : ℕ → τ → ℤ → ℤ := fun i β v => v % Q (.inr (.inr β)) i
  have h_loc_7251 : ∀ k, R.admissible_error_sequence fun i => valuation_bound_weighted_family (((exists_threshold_for_log_bound (x i)).prod (exists_threshold_for_log_bound (y i))).map (φ i k))
      ((integer_measure (Q (.inl k) i)).prod (integer_measure (Q (.inr (.inl k)) i))) := fun k => by
    have hx : R.max_valuation_eq_pow_mul_max_valuation x := h.2.1 (.inl k)
    refine ((joint_law_eq_product (a := fun _ => 1) hx hu).add ((admissible_error_of_log_bound ht (h1 (.inl k)) (hE _) (hQ _)).add
      (admissible_error_of_log_bound ht' (h1 (.inr (.inl k))) (hE _) (hQ _)))).mono' (Eventually.of_forall fun _ => measure_weight_nonneg_1 _ _) ?_
    filter_upwards [hu] with i hu using residue_pair_measure_bound _ _ hu.1 (h_loc_21736 _ _) (h_loc_21736 _ _)
  have hW : ∀ β, R.admissible_error_sequence fun i => valuation_bound_weighted_family ((exists_threshold_for_log_bound (w β i)).map (ψ i β)) (integer_measure (Q (.inr (.inr β)) i)) := fun β =>
    have hw : R.max_valuation_eq_pow_mul_max_valuation (w β) := h.2.1 (.inr (.inr β))
    admissible_error_of_log_bound hw.tendsto_of_controlled_product (h1 _) (hE _) (hQ (.inr (.inr β)))
  have is_unit_of_matrix_base_change := h.product_measure_weight_bound fun i v =>
    flat_bound_of_surjective_tests (fun k => φ i k (v (.inl k), v (.inr (.inl k))), fun β => ψ i β (v (.inr (.inr β))))
  refine (is_unit_of_matrix_base_change.add ((admissible_error_sequence.pol_100 h_loc_7251).add (admissible_error_sequence.pol_100 hW))).mono (fun _ => measure_weight_nonneg_1 _ _) fun i => ?_
  have := fun s => is_probability_measure_of_one_le (h_loc_21736 s i)
  have h_loc_1676 := product_measure_pushforward (fun s => exists_threshold_for_log_bound (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w) s i))
    (fun s => integer_measure (Q s i)) (φ i) (ψ i)
  simp only [Sum.elim_inl, Sum.elim_inr] at h_loc_1676
  refine (valuation_bound_triangle _ _ _).trans (add_le_add (le_of_eq ?_) h_loc_1676)
  refine congrArg (fun F => valuation_bound_weighted_family (IntegralFieldRealization.map F) _) (funext fun ω => funext fun s => ?_)
  rcases s with k | k | β <;> rfl

end Ari_102.number_field_zeta_condition.FiniteMeasureSpaces
