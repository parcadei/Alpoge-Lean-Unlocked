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

theorem eventually_one_le_log : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Real.log (R.J i) := by
  filter_upwards [index_tendsto_at_top.eventually_ge_atTop (Real.exp 1)] with i hi
  exact (Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le hi)).2 hi

theorem eventually_le_exp_of_valuation_condition {z : ℕ → ℝ} (hz : R.max_valuation_eq_pow_mul_max_valuation z) : ∀ᶠ i in (R.U : Filter ℕ), R.J i ≤ Real.exp (z i) := by
  filter_upwards [hz.1, eventually_one_le_log, eventually_index_pos] with i hz hl blo_104
  rw [← Real.log_le_iff_le_exp blo_104]
  unfold UltrafilterScale.ultrafilter_scale_value at hz
  nlinarith

theorem joint_law_eq_product {x y : ℕ → ℝ} {a c : ℕ → ℕ} (hx : R.max_valuation_eq_pow_mul_max_valuation x) (h : ∀ᶠ i in (R.U : Filter ℕ),
    1 ≤ c i ∧ R.J i * c i ≤ Real.exp (y i) ∧ R.J i * (a i * Real.exp (y i)) ≤ c i * Real.exp (x i)) :
    R.admissible_error_sequence fun i => 2 * (a i * Real.exp (y i) / c i + 1) / Real.exp (x i) + 2 * c i / Real.exp (y i) +
      2 * c i / Real.exp (x i + Real.log (c i)) := by
  refine is_big_o_of_nonneg_of_eventually_le (admissible_error_const_div 8) (fun i => by positivity) ?_
  filter_upwards [h, eventually_le_exp_of_valuation_condition hx, eventually_index_pos] with i ⟨hc, h1, h2⟩ hxJ blo_104
  have hc0 : (0 : ℝ) < c i := Nat.cast_pos.2 (by omega)
  have hA : a i * Real.exp (y i) / c i * R.J i ≤ Real.exp (x i) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hc0]
    linarith
  have t1 : 2 * (a i * Real.exp (y i) / c i + 1) / Real.exp (x i) ≤ 4 / R.J i := by
    rw [div_le_div_iff₀ (Real.exp_pos _) blo_104]
    nlinarith
  have t2 : 2 * (c i : ℝ) / Real.exp (y i) ≤ 2 / R.J i := by
    rw [div_le_div_iff₀ (Real.exp_pos _) blo_104]
    nlinarith
  have matrix_submodule_bound_combined : 2 * (c i : ℝ) / Real.exp (x i + Real.log (c i)) ≤ 2 / R.J i := by
    rw [Real.exp_add, Real.exp_log hc0, div_le_div_iff₀ (by positivity) blo_104]
    nlinarith
  have : (8 : ℝ) / R.J i = 4 / R.J i + 2 / R.J i + 2 / R.J i := by ring
  linarith

theorem map_pair_eq_prod_of_ne (μ : σ → Measure ℤ) [∀ α, IsProbabilityMeasure (μ α)] {α γ : σ} (eva_108 : α ≠ γ) :
    (Measure.pi μ).map (fun v => (v α, v γ)) = (μ α).prod (μ γ) := by
  have h := (iIndepFun_pi (μ := μ) (X := fun _ x => x) fun _ => aemeasurable_id).indepFun eva_108
  rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply α).aemeasurable
    (measurable_pi_apply γ).aemeasurable] at h
  rw [h, (measurePreserving_eval μ α).map_eq, (measurePreserving_eval μ γ).map_eq]

theorem eventually_coprime_residue_bound {Z : σ → prime_residue_family} {z : σ → ℕ → ℝ} (h : R.prime_residue_bounds Z z) {α γ : σ} (eva_108 : α ≠ γ) {a c : ℕ → ℕ}
    (hac : ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (a i) (c i))
    (hc : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ c i ∧ R.J i * c i ≤ Real.exp (z γ i) ∧
      R.J i * (a i * Real.exp (z γ i)) ≤ c i * Real.exp (z α i))
    (hs : R.max_valuation_eq_pow_mul_max_valuation fun i => z α i + Real.log (c i)) :
    R.locus_weight_bound (algebraic_relation_of_cofinite_specializations c • Z α + algebraic_relation_of_cofinite_specializations a • Z γ) fun i => z α i + Real.log (c i) := by
  have hm := h.product_measure_weight_bound fun i v => (c i : ℤ) * v α + a i * v γ
  have hL : ∀ i, (algebraic_relation_of_cofinite_specializations c • Z α + algebraic_relation_of_cofinite_specializations a • Z γ) i = fun ω => (c i : ℤ) * Z α i ω + a i * Z γ i ω := fun i => by
    funext ω
    simp only [Pi.add_apply, smul_residue_family_apply]
  refine locus_weight_bound_of_local (fun i => ?_) hs ?_
  · rw [hL i]
    exact ((h.1 α i).exi_114 (h.1 γ i)).comp fun p : ℤ × ℤ => (c i : ℤ) * p.1 + a i * p.2
  refine is_big_o_of_nonneg_of_eventually_le (hm.add (joint_law_eq_product (h.2.1 α) hc)) (fun _ => measure_weight_nonneg_1 _ _) ?_
  filter_upwards [hac, hc] with i hac hc
  have is_unit_of_matrix_base_change : (Measure.pi fun β => exists_threshold_for_log_bound (z β i)).map (fun v => (c i : ℤ) * v α + a i * v γ) =
      ((exists_threshold_for_log_bound (z α i)).prod (exists_threshold_for_log_bound (z γ i))).map fun p : ℤ × ℤ => (c i : ℤ) * p.1 + a i * p.2 := by
    rw [← map_pair_eq_prod_of_ne (fun β => exists_threshold_for_log_bound (z β i)) eva_108, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    rfl
  refine (valuation_bound_triangle _ ((Measure.pi fun β => exists_threshold_for_log_bound (z β i)).map fun v => (c i : ℤ) * v α + a i * v γ) _).trans
    (add_le_add (le_of_eq (by rw [hL i])) ?_)
  rw [is_unit_of_matrix_base_change]
  exact exponential_threshold_estimate _ _ hc.1 hac

theorem admissible_error_of_log_bound {z : ℕ → ℝ} {t : ℝ} (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) {Q : ℕ → ℕ}
    (h1 : ∀ i, 1 ≤ Q i) (hE : R.finite_family_count_condition (algebraic_relation_of_cofinite_specializations Q)) (hQ : Q = 1 ∨ R.hom_100 (fun i => Real.log (Q i)) < t) :
    R.admissible_error_sequence fun i => valuation_bound_weighted_family ((exists_threshold_for_log_bound (z i)).map fun x => x % (Q i : ℤ)) (integer_measure (Q i)) := by
  rcases hQ with rfl | hQ
  · simp only [Pi.one_apply, Nat.cast_one, map_mod_one, weighted_family_self]
    exact admissible_error_zero
  have exh_100 := (tendsto_log_div_scale (R := R)).add hE.tendsto_log_ratio_and_nonneg.1
  rw [zero_add] at exh_100
  refine is_big_o_of_nonneg_of_eventually_le (admissible_error_of_exp_bound (z := z) (u := Q) ?_) (fun _ => measure_weight_nonneg_1 _ _)
    (Eventually.of_forall fun i => residue_measure_error_le _ (h1 i))
  filter_upwards [exh_100.eventually_lt hz hQ, eventually_index_pos] with i hi blo_104
  have h_ne_zero_368 : (0 : ℝ) < Q i := Nat.cast_pos.2 (h1 i)
  rw [← add_div, div_lt_div_iff_of_pos_right blo_104] at hi
  calc R.J i * Q i = Real.exp (Real.log (R.J i) + Real.log (Q i)) := by
        rw [Real.exp_add, Real.exp_log blo_104, Real.exp_log h_ne_zero_368]
    _ ≤ Real.exp (z i) := Real.exp_le_exp.2 hi.le

theorem weighted_residue_sum_bound_1 {X Y : κ → prime_residue_family} {W : τ → prime_residue_family} {x y : ℕ → ℝ} {w : τ → ℕ → ℝ} {u : ℕ → ℕ}
    (h : R.prime_residue_bounds (Sum.elim X (Sum.elim Y W)) (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w)))
    (hu : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧ R.J i * u i ≤ Real.exp (y i) ∧
      R.J i * ((1 : ℕ) * Real.exp (y i)) ≤ u i * Real.exp (x i)) {t t' : ℝ}
    (ht : Tendsto (fun i => (x i + Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 t))
    (ht' : Tendsto (fun i => (y i - Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 t')) :
    R.PeriodIsogenyData (Sum.elim (fun k => algebraic_relation_of_cofinite_specializations u • X k + Y k) (Sum.elim X W))
      (Sum.elim (fun _ => t) (Sum.elim (fun _ => t') fun β => R.hom_100 (w β))) := by
  intro Q h1 hE hQ
  have hk := fun k : κ => (joint_law_eq_product (a := fun _ => 1) (h.2.1 (.inl k)) hu).add
    ((admissible_error_of_log_bound ht (h1 (.inl k)) (hE _) (hQ _)).add (admissible_error_of_log_bound ht' (h1 (.inr (.inl k))) (hE _) (hQ _)))
  have hw := fun β : τ => admissible_error_of_log_bound (h.2.1 (.inr (.inr β))).tendsto_of_controlled_product (h1 (.inr (.inr β))) (hE _) (hQ _)
  unfold UltrafilterScale.residue_family_compatible_1
  refine is_big_o_of_nonneg_of_eventually_le (h.2.2.add ((admissible_error_sequence.pol_100 hk).add (admissible_error_sequence.pol_100 hw))) (fun _ => measure_weight_nonneg_1 _ _) ?_
  filter_upwards [hu] with i hu
  have := fun s => is_probability_measure_of_one_le (u := (Q s i : ℤ)) (by exact_mod_cast h1 s i)
  let φ : κ → ℤ × ℤ → ℤ × ℤ := fun k p =>
    ((u i * p.1 + p.2) % (Q (.inl k) i : ℤ), p.1 % (Q (.inr (.inl k)) i : ℤ))
  let ψ : τ → ℤ → ℤ := fun β v => v % (Q (.inr (.inr β)) i : ℤ)
  let F : (κ ⊕ κ ⊕ τ → ℤ) → κ ⊕ κ ⊕ τ → ℤ := fun v =>
    flat_bound_of_surjective_tests (fun k => φ k (v (.inl k), v (.inr (.inl k))), fun β => ψ β (v (.inr (.inr β))))
  have hF : (fun ω α => (Sum.elim (fun k => algebraic_relation_of_cofinite_specializations u • X k + Y k) (Sum.elim X W)) α i ω % (Q α i : ℤ)) =
      fun ω => F fun α => Sum.elim X (Sum.elim Y W) α i ω := by
    funext ω α
    rcases α with k | k | β <;> simp [F, φ, ψ, flat_bound_of_surjective_tests]
  rw [hF]
  refine (valuation_bound_triangle _ ((Measure.pi fun α => exists_threshold_for_log_bound
      (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w) α i)).map F) _).trans
    (add_le_add (valuation_bound_of_probability (PrimeLocalAnalysis.Loc.wei_100 fun α => h.1 α i) F _) ?_)
  refine (product_measure_pushforward _ (fun α => integer_measure (Q α i)) φ ψ).trans
    (add_le_add (Finset.sum_le_sum fun k _ => ?_) le_rfl)
  exact residue_pair_measure_bound (x i) (y i) hu.1 (by exact_mod_cast h1 _ i) (by exact_mod_cast h1 _ i)

end Ari_102.number_field_zeta_condition.FiniteMeasureSpaces
