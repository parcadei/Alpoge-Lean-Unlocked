import P.IsIntegralOfPrimeLocalTests_M62199
noncomputable section
open MeasureTheory Complex
open scoped InnerProductSpace ComplexOrder
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector
namespace ProjectiveVarieties_1.centralizes_rational_vector.lie_trace_nondegeneracy
theorem continuous_matrix_intertwining {S S₀ : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [NormedAddCommGroup S₀] [InnerProductSpace ℂ S₀] {P : ComplexOperatorData S} {P₀ : ComplexOperatorData S₀}
    (a : P.CommutingLefschetzData) (a₀ : P₀.CommutingLefschetzData) {e : S →L[ℂ] S₀} {e' : S₀ →L[ℂ] S} (i : P.ContinuousOperatorIsomorphism P₀ e e') (padic_value_prime_zpow : ComplexOperatorData.operator_compatibility P₀.d (compare_local_sections e e' P.L - P₀.L))
    {v : S} (wed_100 : P.d v = 0) (k : ℕ) : P.Q v ((P.L ^ k) v) = P₀.Q (e v) ((P₀.L ^ k) (e v)) := by
  obtain ⟨w, hw⟩ := padic_value_prime_zpow
  have h : P.d ((P.L ^ k) v) = 0 ∧ ∃ u, e ((P.L ^ k) v) = (P₀.L ^ k) (e v) + P₀.d u := by
    induction k with
    | zero => exact ⟨wed_100, 0, by simp⟩
    | succ k ih =>
      obtain ⟨c, u, hu⟩ := ih
      have h1 : P.L (P.d ((P.L ^ k) v)) = P.d (P.L ((P.L ^ k) v)) := LinearMap.congr_fun a.LocalMatrixAlgebraData.eq _
      have h2 : P₀.L (P₀.d u) = P₀.d (P₀.L u) := LinearMap.congr_fun a₀.LocalMatrixAlgebraData.eq _
      have h3 : e (P.L (e' (e ((P.L ^ k) v)))) - P₀.L (e ((P.L ^ k) v)) = P₀.d (w (e ((P.L ^ k) v))) + w (P₀.d (e ((P.L ^ k) v))) :=
        LinearMap.congr_fun hw _
      rw [i.left, ← i.d, c, map_zero, map_zero, add_zero, sub_eq_iff_eq_add'] at h3
      rw [pow_succ', pow_succ', ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]
      refine ⟨by rw [← h1, c, map_zero], P₀.L u + w (e ((P.L ^ k) v)), ?_⟩
      rw [h3, map_add P₀.d, ← h2, ← add_assoc, ← map_add, ← hu]
  obtain ⟨-, u, hu⟩ := h
  have s := a₀.d_skew_adjoint (e v) u
  rw [← i.d, wed_100, map_zero, ComplexOperatorData.Q, inner_zero_left, zero_eq_neg, ComplexOperatorData.Q] at s
  rw [← i.Q, hu, ComplexOperatorData.Q, ComplexOperatorData.Q, map_add, inner_add_right, s, add_zero]

variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {G : ExteriorOperatorData n V}
theorem nz (H : AnalyticHypotheses) (G : ExteriorOperatorData n V) : ∃ k, G.q G.inner_monomial_action ((G.L 1 ^ k) G.inner_monomial_action) ≠ 0 := by
  by_contra! z
  obtain ⟨-, -, d0, -, hN, hh, -⟩ := H.assemble_complex_blocks n V G
  obtain ⟨sl, padic_value_prime_zpow, -⟩ := H.level_subgroup n V G 1 Matrix.PosDef.one
  have v0 : G.inner_monomial_action ≠ 0 := fun e => by simpa [e] using G.q_top_top
  let W := Submodule.span ℂ (Set.range fun k => (G.L 1 ^ k) G.inner_monomial_action)
  have st : ∀ X : V →L[ℂ] V, (∀ k, X ((G.L 1 ^ k) G.inner_monomial_action) ∈ W) → ∀ u ∈ W, X u ∈ W := fun X h =>
    (Submodule.span_le (p := W.comap X.toLinearMap)).2 (Set.range_subset_iff.2 h)
  have m : ∀ k, (G.L 1 ^ k) G.inner_monomial_action ∈ W := fun k => Submodule.subset_span ⟨k, rfl⟩
  have zero_free_polydisc_iff_ring_bifiltration : ∀ k, (G.L 1 ^ (k + 1)) G.inner_monomial_action = G.L 1 ((G.L 1 ^ k) G.inner_monomial_action) := fun k => by rw [pow_succ']; rfl
  have witt_pullback := st (G.L 1) fun k => zero_free_polydisc_iff_ring_bifiltration k ▸ m (k + 1)
  have finite_sequence_average := st G.N fun k => by
    have : G.N ((G.L 1 ^ k) G.inner_monomial_action) = (G.L 1 ^ k) (G.N G.inner_monomial_action) := ContinuousLinearMap.ext_iff.1 (padic_value_prime_zpow.pow_right k).eq _
    rw [this, hN, ContinuousLinearMap.smul_apply, d0, smul_zero, map_zero]
    exact zero_mem _
  have sh := st G.h fun k => by
    induction k with
    | zero =>
      rw [hh, ContinuousLinearMap.sub_apply]
      exact sub_mem ((d0 _).symm ▸ zero_mem _ : G.aev_100 _ G.inner_monomial_action ∈ W) (W.smul_mem _ (m 0))
    | succ k ih =>
      have : G.h (G.L 1 ((G.L 1 ^ k) G.inner_monomial_action)) - G.L 1 (G.h ((G.L 1 ^ k) G.inner_monomial_action)) = (2 : ℂ) • G.L 1 ((G.L 1 ^ k) G.inner_monomial_action) :=
        ContinuousLinearMap.ext_iff.1 sl.hL _
      rw [zero_free_polydisc_iff_ring_bifiltration, sub_eq_iff_eq_add.1 this]
      exact add_mem (W.smul_mem _ (witt_pullback _ (m k))) (witt_pullback _ ih)
  have h_loc_2575 := st (G.Λ 1) fun k => by
    induction k with
    | zero => simp [ExteriorOperatorData.Λ, ExteriorOperatorData.a', ExteriorOperatorData.exists_uniform_adjoint_residual_bound, G.vanish_at_distinguished_index]
    | succ k ih =>
      have : G.L 1 (G.Λ 1 ((G.L 1 ^ k) G.inner_monomial_action)) - G.Λ 1 (G.L 1 ((G.L 1 ^ k) G.inner_monomial_action)) = G.h ((G.L 1 ^ k) G.inner_monomial_action) :=
        ContinuousLinearMap.ext_iff.1 sl.lefschetz_commutator _
      rw [zero_free_polydisc_iff_ring_bifiltration, ← sub_eq_iff_comm.1 this]
      exact sub_mem (witt_pullback _ ih) (sh _ (m k))
  have h_loc_15320 : ∀ j, (G.T 1 ^ j) G.inner_monomial_action ∈ W := fun j => by
    induction j with
    | zero => exact m 0
    | succ j ih =>
      rw [pow_succ']
      exact add_mem (finite_sequence_average _ ih) (W.smul_mem _ (sub_mem (witt_pullback _ ih) (h_loc_2575 _ ih)))
  have sp : ∀ p : Polynomial ℂ, Polynomial.aeval (G.T 1) p G.inner_monomial_action ∈ W := fun p => by
    rw [Polynomial.aeval_eq_sum_range, ContinuousLinearMap.sum_apply]
    exact sum_mem fun j _ => W.smul_mem _ (h_loc_15320 j)
  have sσ : G.σ 1 G.inner_monomial_action ∈ W := by
    rw [ExteriorOperatorData.σ, exists_combined_theta_data, ContinuousLinearMap.sum_apply]
    exact sum_mem fun j _ => W.smul_mem _ (sp _)
  have : G.q G.inner_monomial_action (G.σ 1 G.inner_monomial_action) = 0 := (Submodule.span_le (p := LinearMap.ker (G.q G.inner_monomial_action).toLinearMap)).2 (Set.range_subset_iff.2 z) sσ
  simpa [this] using (H.bounded_integral_relation_of_rational n V G 1 Matrix.PosDef.one).2.2.1 _ v0
theorem field_range_le_of_ratios_generate (H : AnalyticHypotheses) {g : transform_compatible n} (hg : g.PosDef) (k : ℕ) : G.q G.inner_monomial_action ((G.L g ^ k) G.inner_monomial_action) / g.det = G.q G.inner_monomial_action ((G.L 1 ^ k) G.inner_monomial_action) := by
  obtain ⟨-, -, A, -, legendre_parameter, -, -, -, dA, rfl⟩ := (H.period_function_space n).2.1 g hg
  obtain ⟨-, d, l, -⟩ := (H.level_subgroup n V G 1 Matrix.PosDef.one).2.2.2.2.2.2.2 A legendre_parameter dA.ne'
  have e : G.Γ A ((G.L 1 ^ k) G.inner_monomial_action) = (G.L (pull A 1) ^ k) (G.Γ A G.inner_monomial_action) := ContinuousLinearMap.ext_iff.1 (SemiconjBy.pow_right l k) _
  have q := (H.G2 n V G).2.2.2.2.1 A G.inner_monomial_action ((G.L 1 ^ k) G.inner_monomial_action)
  rw [e, G.fixed_point_1] at q
  rw [q, d, Matrix.det_one, mul_one, mul_div_cancel_left₀ _ (ofReal_ne_zero.2 dA.ne')]
theorem exists_adjoin_coeffs_of_valuation_cover (H : DifferentialHypotheses) {Z : CompactChartedSpace n} (K : ProjectiveImageCriterion G Z) : ∃ v : K.S, (K.ι v = fun _ => G.inner_monomial_action) ∧ K.P.d v = 0 ∧
    ∀ k, K.P.Q v ((K.P.L ^ k) v) = K.μ.real Set.univ • G.q G.inner_monomial_action ((G.L 1 ^ k) G.inner_monomial_action) := by
  have r : ∀ c : AnalyticLocalSection n Z.M, G.rep (fun _ => G.inner_monomial_action) c = fun _ => G.inner_monomial_action := fun c => funext fun y => G.fixed_point_1 _
  obtain ⟨v, wed_100⟩ := (K.range fun _ => G.inner_monomial_action).2 fun x => ⟨_, Z.integral_of_derivation_valuation_bounds x, mem_chart_source _ x, .of_forall fun y => r _ ▸ contDiffAt_const⟩
  obtain ⟨def_101, -, -, -, -, -, -, ist_100, -⟩ := H.ContinuousDifferentiation n V G Z K
  have galois_integral_label : K.ContinuousAutomorphismLift K.P.L fun x => G.L (Z.g x) := def_101 _ ((H.number_field_extension_property n V G Z).2.2.2.1 _ (.tail _ (.tail _ (.head _))))
  refine ⟨v, wed_100, K.inj ((K.d_eq v).trans (funext fun x => ?_)), fun k => ?_⟩
  · simp [wed_100, ExteriorOperatorData.matrix_directional_derivative, r, ExteriorOperatorData.deriv_adjoint_exponential, ExteriorOperatorData.transform_function_at, ExteriorOperatorData.extend_finsupp_equiv, dependent_pair_germ_bound, exists_simple_lie_algebra_realization]
  · have a : ∀ x, K.ι ((K.P.L ^ k) v) x = (G.L (Z.g x) ^ k) G.inner_monomial_action := fun x => by
      induction k with
      | zero => exact congrFun wed_100 x
      | succ k ih => rw [pow_succ', pow_succ', ContinuousLinearMap.mul_apply, galois_integral_label, ih, ContinuousLinearMap.mul_apply]
    simp only [ist_100, a, wed_100, field_range_le_of_ratios_generate H.toAnalyticHypotheses (Z.pos _), integral_const]
theorem prime_specialization_of_uniformizer (H : ExtendedDifferentialHypotheses) {Z₀ Z : CompactChartedSpace n} (K₀ : ProjectiveImageCriterion G Z₀) (K : ProjectiveImageCriterion G Z) (Φ : Z₀.M ≃ₜ Z.M) (d : chart_homeomorphism_compatible Φ) (c : chart_compatible Φ) :
    K₀.μ.real Set.univ = K.μ.real Set.univ := by
  obtain ⟨e, he, -⟩ := H.BinaryPolynomial_1 n V G Z K Z₀ K₀ Φ d
  obtain ⟨e', lie_bracket_eq_zero_of_ne, -⟩ := H.BinaryPolynomial_1 n V G Z₀ K₀ Z K Φ.symm ((H.scaled_corrections_mem_valuation_subring n Z₀ Z Φ).1 d).1
  obtain ⟨v, v1, v2, v3⟩ := exists_adjoin_coeffs_of_valuation_cover H.toDifferentialHypotheses K
  obtain ⟨v₀, tez_100, -, analytic_tensor_entry⟩ := exists_adjoin_coeffs_of_valuation_cover H.toDifferentialHypotheses K₀
  obtain ⟨k, hk⟩ := nz H.toDifferentialHypotheses.toAnalyticHypotheses G
  have ev : e v = v₀ := K₀.inj (funext fun x => by
    have := he _ ((H.D1 n Z).1 _ (Z.integral_of_derivation_valuation_bounds (Φ x))).1 v (adjoin_generator_comparison Φ (chartAt (E n) (Φ x)) x) (mem_chart_target _ (Φ x))
    rw [(((H.D2 n V G Z₀).1 (K₀.ι (e v)) x).2 _ (d (Φ x)) ⟨trivial, mem_chart_source _ (Φ x)⟩).1, this, v1, tez_100, ExteriorOperatorData.rep, G.fixed_point_1, G.fixed_point_1])
  have := continuous_matrix_intertwining ((H.finite_witnesses_for_derivation_defect_drop n V G Z).2 K).1.1 ((H.finite_witnesses_for_derivation_defect_drop n V G Z₀).2 K₀).1.1 (H.finite_place_chordal_distance_properties n V G Z K Z₀ K₀ Φ d e e' he lie_bracket_eq_zero_of_ne).1
    (H.height_condition_finitely_generated_subfield n V G Z K Z₀ K₀ Φ d e e' he lie_bracket_eq_zero_of_ne c) v2 k
  rw [ev, v3, analytic_tensor_entry] at this
  exact (smul_left_injective ℝ hk this).symm
end ProjectiveVarieties_1.centralizes_rational_vector.lie_trace_nondegeneracy
