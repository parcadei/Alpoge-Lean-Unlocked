module

public import P.ProjectiveWeightedValue_M69870
public import P.SiegelUniformizationRowAdd_M03355
public import P.JointUniformizationOption_M04606
public import P.SiegelUniformizationRowAdd_M09271
public import P.SiegelUniformizationUnitShear_M44414
public import P.EventuallyNormSubFderivLeSecondVariabl_M49789
public import P.IntegrableMulOfMeasurableBounded_M37273

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : Ari_102.Pri_101.DerivationEmbeddingInvariance D)
  {n : ℕ} {T pair_indexed_matrix lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))


private theorem scale_product_estimate_2 {k pair_indexed_matrix T φ BoundedTranscendenceData ScaleDominates nu bounded_hypersurface_transform lo : ℝ} (hk : 3 ≤ k) (weight_le : 0 ≤ pair_indexed_matrix) (hT : 1 ≤ T) (hφ : 0 ≤ φ)
    (h_loc_19869 : BoundedTranscendenceData ≤ 4 * pair_indexed_matrix * T * φ) (h_ne_zero_212 : 0 ≤ ScaleDominates) (h_le_2509 : ScaleDominates ≤ pair_indexed_matrix * T) (h_le_8425 : 0 ≤ nu)
    (h_loc_6260 : nu ≤ 2 * pair_indexed_matrix * T) (hle_130 : 0 ≤ lo) (hlo : lo ≤ pair_indexed_matrix) (h_ne_zero_173 : 0 ≤ bounded_hypersurface_transform) (hH : bounded_hypersurface_transform ≤ T ^ 2) :
    (k * BoundedTranscendenceData) * (k * (2 * ScaleDominates)) + ((k + 1) * BoundedTranscendenceData) * ((k + 1) * (2 * (ScaleDominates + nu))) + lo ^ 2 * bounded_hypersurface_transform + 20 * pair_indexed_matrix ^ 2 * T ≤
      10 ^ 4 * pair_indexed_matrix ^ 2 * T ^ 4 * (1 + k ^ 2 * φ) := by
  have matrix_comparison_of_local_data : 0 ≤ k := by linarith
  have adj_101 : 0 ≤ T := by linarith
  have polynomial_relation_iff : T ≤ T ^ 2 := by nlinarith
  have h_le_6386 : T ^ 2 ≤ T ^ 4 := by nlinarith
  have e1 : (k * BoundedTranscendenceData) * (k * (2 * ScaleDominates)) ≤ (k * (4 * pair_indexed_matrix * T * φ)) * (k * (2 * (pair_indexed_matrix * T))) := by gcongr
  have e2 : ((k + 1) * BoundedTranscendenceData) * ((k + 1) * (2 * (ScaleDominates + nu))) ≤
      ((k + 1) * (4 * pair_indexed_matrix * T * φ)) * ((k + 1) * (2 * (pair_indexed_matrix * T + 2 * pair_indexed_matrix * T))) := by gcongr
  have spe_100 : lo ^ 2 * bounded_hypersurface_transform ≤ pair_indexed_matrix ^ 2 * T ^ 2 := by gcongr
  have val_151 : (k + 1) ^ 2 ≤ 4 * k ^ 2 := by nlinarith
  have hB : 0 ≤ pair_indexed_matrix ^ 2 * T ^ 2 * φ := by positivity
  have finite_prime_condition_of_max_valuation_diff : ((k + 1) * (4 * pair_indexed_matrix * T * φ)) * ((k + 1) * (2 * (pair_indexed_matrix * T + 2 * pair_indexed_matrix * T))) =
      24 * (k + 1) ^ 2 * (pair_indexed_matrix ^ 2 * T ^ 2 * φ) := by ring
  have integral_polynomial_hypothesis_of_aux_conditions : (k * (4 * pair_indexed_matrix * T * φ)) * (k * (2 * (pair_indexed_matrix * T))) = 8 * k ^ 2 * (pair_indexed_matrix ^ 2 * T ^ 2 * φ) := by ring
  have eval_zero_combination_eq_sq : 24 * (k + 1) ^ 2 * (pair_indexed_matrix ^ 2 * T ^ 2 * φ) ≤ 96 * k ^ 2 * (pair_indexed_matrix ^ 2 * T ^ 2 * φ) := by nlinarith
  have h_loc_14860 : pair_indexed_matrix ^ 2 * T ^ 2 * φ ≤ pair_indexed_matrix ^ 2 * T ^ 4 * φ := by
    have : pair_indexed_matrix ^ 2 * φ * T ^ 2 ≤ pair_indexed_matrix ^ 2 * φ * T ^ 4 := mul_le_mul_of_nonneg_left h_le_6386 (by positivity)
    linarith
  have differential_control_of_integrality : pair_indexed_matrix ^ 2 * T ≤ pair_indexed_matrix ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_left (polynomial_relation_iff.trans h_le_6386) (by positivity)
  have field_condition_of_matrix_valuation : pair_indexed_matrix ^ 2 * T ^ 2 ≤ pair_indexed_matrix ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_left h_le_6386 (by positivity)
  have valuation_condition_of_analytic_hypotheses : 0 ≤ k ^ 2 := by positivity
  have frame_sub_ne_zero : k ^ 2 * (pair_indexed_matrix ^ 2 * T ^ 2 * φ) ≤ k ^ 2 * (pair_indexed_matrix ^ 2 * T ^ 4 * φ) := mul_le_mul_of_nonneg_left h_loc_14860 valuation_condition_of_analytic_hypotheses
  nlinarith

private theorem log_card_equivariant_maps_le {p n M c₀ q : ℕ} [Fact p.Prime] [NeZero M] {T : ℝ} (hT : 1 ≤ T)
    (hn : n * Real.log p ≤ T) (hc₀ : (c₀ : ℝ) ≤ T) (hM : (M : ℝ) ≤ Real.exp T) (hq : (q : ℝ) ≤ Real.exp T) :
    Real.log ((p ^ n * (M * ((p ^ n) ^ c₀ * q)) : ℕ) : ℝ) ≤ (2 * T) ^ 2 := by
  have adj_101 : 0 ≤ T := by linarith
  have h_le_6259 : ∀ y : ℝ, 0 ≤ y → y ≤ Real.exp T → Real.log y ≤ T := fun y hy h => by
    rcases hy.eq_or_lt with h0 | h0
    · rw [← h0, Real.log_zero]; exact adj_101
    · exact (Real.log_le_iff_le_exp h0).2 h
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have first_period_eq : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have h_le_912 := h_le_6259 M first_period_eq.le hM
  have hlq := h_le_6259 _ (Nat.cast_nonneg _) hq
  have h_le_7154 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have h_loc_25213 : 0 ≤ (n : ℝ) * Real.log p := mul_nonneg (Nat.cast_nonneg _) h_le_7154
  have polynomial_relation_iff : T ≤ T ^ 2 := le_self_pow₀ hT two_ne_zero
  have hc : (c₀ : ℝ) * (n * Real.log p) ≤ T * T := mul_le_mul hc₀ hn h_loc_25213 adj_101
  rcases Nat.eq_zero_or_pos q with h0 | h0
  · subst h0; simp only [mul_zero, Nat.cast_zero, Real.log_zero]; positivity
  · have tan_101 : (0 : ℝ) < q := by exact_mod_cast h0
    push_cast
    rw [Real.log_mul (pow_pos hp0     _).ne' (mul_pos first_period_eq (mul_pos (pow_pos (pow_pos hp0 _) _) tan_101)).ne',
      Real.log_mul first_period_eq.ne' (mul_pos (pow_pos (pow_pos hp0 _) _) tan_101).ne',
      Real.log_mul (pow_pos (pow_pos  hp0 _) _).ne' tan_101.ne']
    simp only [Real.log_pow]
    linarith only [hc, h_le_912, hlq, hn, polynomial_relation_iff, hT]

open Classical in
theorem prime_profile_bound_of_support_1 (hW : pri_102) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T)
    (hb : ∀ α, nonnegative_function_family_bound n (b α)) (weight_le : ∀ α m μ, (b α m μ : ℝ) ≤ pair_indexed_matrix)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ)
    (h_loc_20540 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (weight_difference_bound : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ pair_indexed_matrix)
    {τ : ℝ} (hτ : 0 ≤ τ) (h_loc_6168 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ ≤ 1 / 2)
    {M : ℕ} [NeZero M] {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [Fintype h_arg_10458] (X : characteristic_locus → ZMod M) (T₀ : characteristic_locus → h_arg_11094) (T₁ : characteristic_locus → h_arg_10458)
    (h_loc_732 : siegel_uniformization_1 fun ω => (X ω, T₀ ω, T₁ ω)) (hM : (M : ℝ) ≤ Real.exp T)
    (h_mem_2028 : (Fintype.card h_arg_11094 : ℝ) ≤ Real.exp T) (h_loc_22292 : (Fintype.card h_arg_10458 : ℝ) ≤ Real.exp T)
    (V : Option (σ₀ ⊕ σ₁) → characteristic_locus → ℤ) (hV : V none = exists_uniform_adjoint_residual_bound X)
    (h_ne_zero_1096 : ∀ a, Loc (V (some (.inl a))) ∧ observable_relation (V (some (.inl a))) T₀)
    (hV₁ : ∀ b', Loc (V (some (.inr b'))) ∧ observable_relation (V (some (.inr b'))) T₁)
    (E : Option (σ₀ ⊕ σ₁) → characteristic_locus → ZMod (p ^ n)) (hE : prime_power_residue_condition_1 τ E V)
    (v' : ℤ) (hv' : ((v' : ZMod p) : OnePoint (ZMod p)) ∉ N)
    (h_loc_1740 : thi_100 (fun ω => exists_uniform_adjoint_residual_bound (valuation_of_directional_difference X (fun ω => v' * V (some (.inr j)) ω)) ω ≠ exists_uniform_adjoint_residual_bound X ω + v' * V (some (.inr j)) ω) ≤ τ) :
    let x := residue_pair_measure_1 S n b E none (some (.inr j))
    ∀ r, isi_100 (real_place_factor p N (projective_weighted_value x) r) ^ 2 + 2 * N.card * lo * (Cone.paired_integrals_eq_diagonal p n (b none) +
        prime_family_estimate_2 p n (fun a : σ₀ => b (some (.inl a)))) - residue_error_bound pair_indexed_matrix T τ (Fintype.card (Option (σ₀ ⊕ σ₁))) N.card ≤
      isi_100 (real_place_factor p (insert ((v' : ZMod p) : OnePoint (ZMod p)) N)
        (Function.update (projective_weighted_value x) ((v' : ZMod p) : OnePoint (ZMod p))
          (lo.toNNReal • witt_lift_matrix_condition W fun ω => (valuation_of_directional_difference X (fun ω => v' * V (some (.inr j)) ω) ω, T₀ ω))) r) ^ 2 := by
  intro x r
  classical
  obtain ⟨R₀, R₁, R₂, E'', Z₀, Z₁, Z₂, h_loc_7275, h_integrable_31, h_loc_7155, contains_special_linear_2, homogeneous_component_mem_move, -, -, hf1, hf2⟩ :=
    joint_uniformization_option j X T₀ T₁ h_loc_732 V hV h_ne_zero_1096 hV₁ E hE v' h_loc_1740
  set v : OnePoint (ZMod p) := ((v' : ZMod p) : OnePoint (ZMod p)) with h_arg_12360
  set L : characteristic_locus → ZMod (p ^ n) := fun ω => E'' none ω + (v' : ZMod (p ^ n)) * E'' (some (.inr j)) ω with hL
  set Z' := fun ω => (Z₂ ω, (fun a => E'' (some (.inl a)) ω), Z₀ ω) with hZ'
  have eva_108 : (none : Option (σ₀ ⊕ σ₁)) ≠ some (.inr j) := (Option.some_ne_none _).symm
  have h_le_8635 : v ∉ N := hv'
  have hF : com_125.Cone.projective_direction_relation (E'' none) (E'' (some (.inr j))) v L (E'' (some (.inr j))) := by
    refine ⟨!![1, (v' : ZMod (p ^ n)); 0, 1], by simp [Matrix.det_fin_two], ?_, ?_, 1, fun ω => ?_⟩
    · funext ω; simp [polynomial_expression_bound_map_of_monomials, Fin.sum_univ_two, L]
    · funext ω; simp [polynomial_expression_bound_map_of_monomials, Fin.sum_univ_two]
    · rcases n with _ | n'
      · have hs : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
        rw [Subsingleton.elim (L ω) (projective_linear_combination (E'' none) (E'' (some (.inr j))) v ω), Units.val_one, one_mul]
      · rw [admissible_ray_zero_eq_cast, admissible_ray_zero_eq_cast, Units.val_one, one_mul]
        simp [L, projective_linear_combination, v, map_add, map_mul, map_intCast, ZMod.natCast_val]
  have h_loc_18745 : Indep L Z' := by
    let e : ((ZMod (p ^ n) × ZMod M) × ((σ₀ → ZMod (p ^ n)) × h_arg_11094) × ((σ₁ → ZMod (p ^ n)) × h_arg_10458)) ≃
        (ZMod (p ^ n) × ((ZMod M × (σ₀ → ZMod (p ^ n)) × h_arg_11094) × (σ₁ → ZMod (p ^ n)) × h_arg_10458)) :=
      { toFun := fun w => (w.1.1, (w.1.2, w.2.1.1, w.2.1.2), w.2.2.1, w.2.2.2)
        invFun := fun w => ((w.1, w.2.1.1), (w.2.1.2.1, w.2.1.2.2), (w.2.2.1, w.2.2.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h1 := FiniteMeasureModels.siegel_uniformization_comp_equiv contains_special_linear_2 e
    have h2 : siegel_uniformization_1 (exi_114 L fun ω => (Z' ω, (fun b' => E'' (some (.inr b')) ω), Z₁ ω)) := h1
    exact (uniform_pair_iff.1 h2).2.2.mono (FiniteMeasureModels.random_variable_relation_refl _) fun ω ω' h => congrArg Prod.fst h
  have hA : ∀ α ∈ (Finset.univ.image fun a : σ₀ => (some (.inl a) : Option (σ₀ ⊕ σ₁))),
      ∃ (Δ : Type) (h_arg_7083 : characteristic_locus → Δ), Indep (E'' α) h_arg_7083 ∧ observable_relation (exi_114 L Z') (exi_114 (E'' α) h_arg_7083) ∧
        observable_relation (exi_114 (E'' α) h_arg_7083) (exi_114 L Z') := by
    intro α hα
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hα
    let sp := Equiv.piSplitAt a fun _ : σ₀ => ZMod (p ^ n)
    let e : ((ZMod (p ^ n) × ZMod M) × ((σ₀ → ZMod (p ^ n)) × h_arg_11094) × ((σ₁ → ZMod (p ^ n)) × h_arg_10458)) ≃
        (ZMod (p ^ n) × (ZMod (p ^ n) × ZMod M × h_arg_11094 × ({a' // a' ≠ a} → ZMod (p ^ n))) ×
          ((σ₁ → ZMod (p ^ n)) × h_arg_10458)) :=
      { toFun := fun w => ((sp w.2.1.1).1, (w.1.1, w.1.2, w.2.1.2, (sp w.2.1.1).2), w.2.2)
        invFun := fun y => ((y.2.1.1, y.2.1.2.1), (sp.symm (y.1, y.2.1.2.2.2), y.2.1.2.2.1), y.2.2)
        left_inv := fun w => by simp
        right_inv := fun y => by simp }
    have h1 := FiniteMeasureModels.siegel_uniformization_comp_equiv contains_special_linear_2 e
    refine ⟨_, fun ω => (L ω, Z₂ ω, Z₀ ω, fun a' : {a' // a' ≠ a} => E'' (some (.inl a'.1)) ω), ?_, ?_, ?_⟩
    · have h2 : siegel_uniformization_1 (exi_114 (E'' (some (.inl a))) fun ω =>
          ((L ω, Z₂ ω, Z₀ ω, fun a' : {a' // a' ≠ a} => E'' (some (.inl a'.1)) ω),
            (fun b' => E'' (some (.inr b')) ω), Z₁ ω)) := h1
      exact (uniform_pair_iff.1 h2).2.2.mono (FiniteMeasureModels.random_variable_relation_refl _) fun ω ω' h => congrArg Prod.fst h
    · intro ω ω' h
      have h0 : E'' (some (.inl a)) ω = E'' (some (.inl a)) ω' := congrArg Prod.fst h
      have hL' : L ω = L ω' := congrArg (fun q => q.2.1) h
      have hz2 : Z₂ ω = Z₂ ω' := congrArg (fun q => q.2.2.1) h
      have h_loc_8439 : Z₀ ω = Z₀ ω' := congrArg (fun q => q.2.2.2.1) h
      have h4 : (fun a' : {a' // a' ≠ a} => E'' (some (.inl a'.1)) ω) = fun a' => E'' (some (.inl a'.1)) ω' :=
        congrArg (fun q => q.2.2.2.2) h
      refine Prod.ext hL' (Prod.ext hz2 (Prod.ext (funext fun a' => ?_) h_loc_8439))
      by_cases ha : a' = a
      · subst ha; exact h0
      · exact congrFun h4 ⟨a', ha⟩
    · intro ω ω' h
      have hL' : L ω = L ω' := congrArg Prod.fst h
      have hz2 : Z₂ ω = Z₂ ω' := congrArg (fun q => q.2.1) h
      have h_loc_1940 : (fun a => E'' (some (.inl a)) ω) = fun a => E'' (some (.inl a)) ω' :=
        congrArg (fun q => q.2.2.1) h
      have h_loc_8439 : Z₀ ω = Z₀ ω' := congrArg (fun q => q.2.2.2) h
      exact Prod.ext (congrFun h_loc_1940 a) (Prod.ext hL' (Prod.ext hz2 (Prod.ext h_loc_8439 (funext fun a' => congrFun h_loc_1940 a'.1))))
  have h_loc_22401 := prime_weight_eq_or_gap S none (some (.inr j)) b N hW eva_108 hb
    (fun m μ _ => hint m μ) (fun m μ _ => by
      by_cases hd : (b none m μ : ℝ) - b (some (.inr j)) m μ = 0
      · exact Or.inl (NNReal.coe_injective (sub_eq_zero.1 hd))
      · exact Or.inr (weight_difference_bound m μ hd).2) h_loc_20540 hk E'' h_loc_7155 h_le_8635 hF h_loc_18745
    (Finset.univ.image fun a : σ₀ => (some (.inl a) : Option (σ₀ ⊕ σ₁))) (by simp) (by simp) hA lo.toNNReal r
  set c : ℕ := Fintype.card (Option (σ₀ ⊕ σ₁)) with hc
  set x'' := residue_pair_measure_1 S n b E'' none (some (.inr j)) with hx''
  have h_le_3142 : 0 ≤ pair_indexed_matrix := le_trans (NNReal.coe_nonneg _) (weight_le none 0 0)
  have adj_101 : 0 ≤ T := by linarith
  have h_le_7154 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have h_loc_25213 : 0 ≤ (n : ℝ) * Real.log p := mul_nonneg (Nat.cast_nonneg _) h_le_7154
  have h_loc_7673 : ((pair_indexed_matrix.toNNReal : ℝ≥0) : ℝ) = pair_indexed_matrix := Real.coe_toNNReal _ h_le_3142
  have h_loc_1054 : ∀ α, ∀ μ ∈ Ari_102.Pri_101.ima_100 p, b α 0 μ ≤ pair_indexed_matrix.toNNReal := fun α μ _ => by
    rw [← NNReal.coe_le_coe, h_loc_7673]; exact weight_le α 0 μ
  have hε0 : (0 : ℝ) ≤ 8 * c * τ := by positivity
  set BoundedTranscendenceData : ℝ := 4 * (pair_indexed_matrix.toNNReal : ℝ) * (√(c : ℝ) * exists_uniform_approximation_exponent (8 * c * τ) (n * Real.log p)) with h_loc_19869
  set ScaleDominates : ℝ := (pair_indexed_matrix.toNNReal : ℝ) * √((c : ℝ) * n * Real.log p) with h_le_2509
  have h_le_890 : 0 ≤ BoundedTranscendenceData := by rw [h_loc_19869, exists_uniform_approximation_exponent]; positivity
  have h_ne_zero_212 : 0 ≤ ScaleDominates := by rw [h_le_2509]; positivity
  have hdist : ∀ w, dist (projective_weighted_value x w) (projective_weighted_value x'' w) ≤ BoundedTranscendenceData := by
    intro w
    rcases w with _ | s
    · show dist (0 : W.M.F) 0 ≤ BoundedTranscendenceData
      simpa using h_le_890
    · exact uniform_residue_family_estimate S b hb h_loc_1054 eva_108 hE.1 h_loc_7155 hε0 h_loc_6168 homogeneous_component_mem_move (s.val : ℤ)
  have h_loc_6445 : ∀ {F : Option (σ₀ ⊕ σ₁) → characteristic_locus → ZMod (p ^ n)}, (siegel_uniformization_1 fun ω α => F α ω) →
      ∀ w, isi_100 (projective_weighted_value (residue_pair_measure_1 S n b F none (some (.inr j))) w) ≤ ScaleDominates := by
    intro F hF w
    rcases w with _ | s
    · show isi_100 (0 : W.M.F) ≤ ScaleDominates
      simpa [isi_100] using h_ne_zero_212
    · exact com_125.Cone.uniform_family_integral_bound S hb h_loc_1054 (siegel_uniformization_row_add eva_108 hF _)
  have hsum : ∀ (s : Finset (OnePoint (ZMod p))) (f : OnePoint (ZMod p) → ℝ) (B : ℝ), (∀ w, f w ≤ B) →
      ∑ w ∈ s, f w ≤ s.card * B := fun s f B h => by
    simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul s f B fun w _ => h w
  have h1 : isi_100 (real_place_factor p N (projective_weighted_value x) r) ^ 2 ≤
      isi_100 (real_place_factor p N (projective_weighted_value x'') r) ^ 2 + ((N.card : ℝ) * BoundedTranscendenceData) * ((N.card : ℝ) * (2 * ScaleDominates)) := by
    have e := real_place_factor_sq_sub_le N (projective_weighted_value x) (projective_weighted_value x'') r
    have s1 := hsum N _ BoundedTranscendenceData hdist
    have s2 := hsum N (fun w => isi_100 (projective_weighted_value x w) + isi_100 (projective_weighted_value x'' w)) (2 * ScaleDominates) fun w => by
      have := h_loc_6445 hE.1 w; have := h_loc_6445 h_loc_7155 w; linarith
    have mul_vec_eq_zero_of_det_ne_zero : (∑ w ∈ N, dist (projective_weighted_value x w) (projective_weighted_value x'' w)) * ∑ w ∈ N, (isi_100 (projective_weighted_value x w) + isi_100 (projective_weighted_value x'' w))
        ≤ ((N.card : ℝ) * BoundedTranscendenceData) * ((N.card : ℝ) * (2 * ScaleDominates)) :=
      mul_le_mul s1 s2 (Finset.sum_nonneg fun w _ => add_nonneg dist_nonneg dist_nonneg) (by positivity)
    linarith
  set u : W.M.F := lo.toNNReal • witt_lift_matrix_condition W (exi_114 L Z') with hu
  have h2 : isi_100 (real_place_factor p (insert v N) (Function.update (projective_weighted_value x'') v u) r) ^ 2 ≤
      isi_100 (real_place_factor p (insert v N) (Function.update (projective_weighted_value x) v u) r) ^ 2 +
        (((N.card : ℝ) + 1) * BoundedTranscendenceData) * (((N.card : ℝ) + 1) * (2 * (ScaleDominates + isi_100 u))) := by
    have e := real_place_factor_sq_sub_le (insert v N) (Function.update (projective_weighted_value x'') v u)
      (Function.update (projective_weighted_value x) v u) r
    have hcard : ((insert v N).card : ℝ) = N.card + 1 := by
      rw [Finset.card_insert_of_notMem h_le_8635]; push_cast; ring
    have hu0 : 0 ≤ isi_100 u := dist_nonneg
    have s1 := hsum (insert v N) (fun w => dist (Function.update (projective_weighted_value x'') v u w)
      (Function.update (projective_weighted_value x) v u w)) BoundedTranscendenceData fun w => by
        by_cases hw : w = v
        · subst hw; simp [h_le_890]
        · simp only [Function.update_of_ne hw]; rw [dist_comm]; exact hdist w
    have s2 := hsum (insert v N) (fun w => isi_100 (Function.update (projective_weighted_value x'') v u w) +
      isi_100 (Function.update (projective_weighted_value x) v u w)) (2 * (ScaleDominates + isi_100 u)) fun w => by
        by_cases hw : w = v
        · subst hw; simp only [Function.update_self]; linarith
        · simp only [Function.update_of_ne hw]; have := h_loc_6445 hE.1 w; have := h_loc_6445 h_loc_7155 w; linarith
    rw [hcard] at s1 s2
    have mul_vec_eq_zero_of_det_ne_zero := mul_le_mul s1 s2 (Finset.sum_nonneg fun w _ => add_nonneg dist_nonneg dist_nonneg) (by positivity)
    linarith
  have h_loc_4242 : Loc X := by
    have := h_loc_732.1.comp fun q : ZMod M × h_arg_11094 × h_arg_10458 => q.1
    exact this
  have h_loc_959 : Loc T₀ := h_loc_732.1.comp fun q : ZMod M × h_arg_11094 × h_arg_10458 => q.2.1
  have h_loc_11770 : Loc (exi_114 (valuation_of_directional_difference X fun ω => v' * V (some (.inr j)) ω) T₀) := by
    have hl := (Loc.exi_114 (Loc.exi_114 h_loc_4242 (hV₁ j).1) h_loc_959).comp
      fun q : (ZMod M × ℤ) × h_arg_11094 => (q.1.1 + ((v' * q.1.2 : ℤ) : ZMod M), q.2)
    convert hl using 1
    funext ω
    simp [exi_114, valuation_of_directional_difference, Function.comp]
  set AnalyticActionHypotheses := fun ω => ((fun α => E α ω), X ω, T₀ ω, T₁ ω) with h_le_452
  have h_loc_15205 : siegel_uniformization_1 (fun ω => (R₂ ω, R₀ ω)) := by
    have h := FiniteMeasureModels.siegel_uniformization_comp_equiv h_loc_7275 (Equiv.prodAssoc _ _ _).symm
    exact (uniform_pair_iff.1 (show siegel_uniformization_1 (exi_114 (fun ω => (R₂ ω, R₀ ω)) R₁) from h)).1
  have h_loc_23023 : Indep AnalyticActionHypotheses (fun ω => (R₂ ω, R₀ ω)) := h_integrable_31.mono (FiniteMeasureModels.random_variable_relation_refl _) fun ω ω' h => by
    have a1 : R₂ ω = R₂ ω' := congrArg Prod.fst h
    have a2 : R₀ ω = R₀ ω' := congrArg (fun q => q.2.1) h
    exact Prod.ext a1 a2
  have h_subset_72 : observable_relation (fun ω α => E α ω) AnalyticActionHypotheses := fun ω ω' h => congrArg Prod.fst h
  have h_le_5885 : observable_relation (exi_114 (valuation_of_directional_difference X fun ω => v' * V (some (.inr j)) ω) T₀) AnalyticActionHypotheses := by
    intro ω ω' h
    have hX : X ω = X ω' := congrArg (fun q => q.2.1) h
    have h0 : T₀ ω = T₀ ω' := congrArg (fun q => q.2.2.1) h
    have h1 : T₁ ω = T₁ ω' := congrArg (fun q => q.2.2.2) h
    have h_loc_652 : V (some (.inr j)) ω = V (some (.inr j)) ω' := (hV₁ j).2 ω ω' h1
    simp only [exi_114, valuation_of_directional_difference, hX, h0, h_loc_652]
  have h_loc_17884 : witt_lift_matrix_condition W (exi_114 L Z') = witt_lift_matrix_condition W (exi_114 (exi_114 (valuation_of_directional_difference X fun ω => v' * V (some (.inr j)) ω) T₀)
      (fun ω => (R₂ ω, R₀ ω))) := by
    refine ResidueIntegration_2.valuation_matrix_congr (fun ω ω' h => hf1 ω ω' ?_) (fun ω ω' h => ?_)
    · have a1 := congrArg (fun q => q.1.1) h
      have a2 := congrArg (fun q => q.1.2) h
      have a3 := congrArg (fun q => q.2.1) h
      have le_one_sub_inv_mul := congrArg (fun q => q.2.2) h
      exact Prod.ext a1 (Prod.ext a3 (Prod.ext a2 le_one_sub_inv_mul))
    · have e := hf2 ω ω' h
      have a1 := congrArg (fun q => q.1) e
      have a2 := congrArg (fun q => q.2.1) e
      have a3 := congrArg (fun q => q.2.2.1) e
      have le_one_sub_inv_mul := congrArg (fun q => q.2.2.2) e
      exact Prod.ext (Prod.ext a1 a3) (Prod.ext a2 le_one_sub_inv_mul)
  have hcomp : isi_100 (real_place_factor p (insert v N) (Function.update (projective_weighted_value x) v u) r) ^ 2 =
      isi_100 (real_place_factor p (insert v N) (Function.update (projective_weighted_value x) v
        (lo.toNNReal • witt_lift_matrix_condition W fun ω => (valuation_of_directional_difference X (fun ω => v' * V (some (.inr j)) ω) ω, T₀ ω))) r) ^ 2 +
        ((lo.toNNReal : ℝ≥0) : ℝ) ^ 2 * H (fun ω => (R₂ ω, R₀ ω)) := by
    rw [hu, h_loc_17884]
    exact ResidueIntegration_2.local_projective_uniformization_bound S j b N h_le_8635 hb hE.1 h_loc_11770 h_loc_15205 h_loc_23023 h_subset_72 h_le_5885 lo.toNNReal r
  have ht : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ hlo.le
  have h_cont_24 := ResidueIntegration_2.projective_weight_bound_of_interlacing (N := N) (hb none) (hb (some (.inr j))) hT hn (weight_le none) hint hk
    weight_difference_bound hlo hlh hhi
  have hsA : ∑ α ∈ (Finset.univ.image fun a : σ₀ => (some (.inl a) : Option (σ₀ ⊕ σ₁))), Cone.paired_integrals_eq_diagonal p n (b α) =
      prime_family_estimate_2 p n (fun a : σ₀ => b (some (.inl a))) := by
    rw [Finset.sum_image (fun a _ a' _ h => by simpa using h)]
    rfl
  rw [hsA] at h_loc_22401
  have h_le_6259 : ∀ y : ℝ, 0 ≤ y → y ≤ Real.exp T → Real.log y ≤ T := fun y hy h => by
    rcases hy.eq_or_lt with h0 | h0
    · rw [← h0, Real.log_zero]; exact adj_101
    · exact (Real.log_le_iff_le_exp h0).2 h
  have h_loc_986 : (1 + Fintype.card σ₀ : ℝ) ≤ c := by
    rw [hc, Fintype.card_option, Fintype.card_sum]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card σ₁) : (0:ℝ) ≤ _)]
  have h_ne_zero_819 : (Fintype.card σ₀ : ℝ) ≤ T := by linarith
  have h_mem_2352 : H (fun ω => (R₂ ω, R₀ ω)) ≤ T ^ 2 := by
    have e : H (fun ω => (R₂ ω, R₀ ω)) = (1 + Fintype.card σ₀ : ℝ) * (n * Real.log p) := by
      rw [siegel_uniformization_1.H h_loc_15205, Fintype.card_prod, Fintype.card_fun, ZMod.card, ← pow_succ']
      push_cast
      rw [Real.log_pow, Real.log_pow]
      push_cast
      ring
    have : (1 + Fintype.card σ₀ : ℝ) * (n * Real.log p) ≤ T * T := mul_le_mul (h_loc_986.trans hcard) hn h_loc_25213 adj_101
    rw [e, _root_.sq]
    exact this
  have h_le_2039 : 0 ≤ H (fun ω => (R₂ ω, R₀ ω)) := by
    rw [siegel_uniformization_1.H h_loc_15205]; exact Real.log_natCast_nonneg _
  have h_loc_17753 : siegel_uniformization_1 (exi_114 L Z') := by
    let e : ((ZMod (p ^ n) × ZMod M) × ((σ₀ → ZMod (p ^ n)) × h_arg_11094) × ((σ₁ → ZMod (p ^ n)) × h_arg_10458)) ≃
        ((ZMod (p ^ n) × ZMod M × (σ₀ → ZMod (p ^ n)) × h_arg_11094) × ((σ₁ → ZMod (p ^ n)) × h_arg_10458)) :=
      { toFun := fun w => ((w.1.1, w.1.2, w.2.1.1, w.2.1.2), w.2.2)
        invFun := fun w => ((w.1.1, w.1.2.1), (w.1.2.2.1, w.1.2.2.2), w.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h := FiniteMeasureModels.siegel_uniformization_comp_equiv contains_special_linear_2 e
    exact (uniform_pair_iff.1 (show siegel_uniformization_1 (exi_114 (exi_114 L Z') fun ω => ((fun b' => E'' (some (.inr b')) ω), Z₁ ω))
      from h)).1
  have h_loc_9366 : isi_100 (witt_lift_matrix_condition W (exi_114 L Z')) ^ 2 ≤ (2 * T) ^ 2 := by
    rw [local_value_sq_eq h_loc_17753.1, siegel_uniformization_1.H h_loc_17753, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun,
      ZMod.card, ZMod.card]
    exact log_card_equivariant_maps_le hT hn h_ne_zero_819 hM h_mem_2028
  have h_loc_6260 : isi_100 u ≤ 2 * pair_indexed_matrix * T := by
    have hF0 : 0 ≤ isi_100 (witt_lift_matrix_condition W (exi_114 L Z')) := dist_nonneg
    have dimension_eq : isi_100 (witt_lift_matrix_condition W (exi_114 L Z')) ≤ 2 * T := (pow_le_pow_iff_left₀ hF0 (by linarith) two_ne_zero).1 h_loc_9366
    rw [hu, MetricCone.gauss_valuation_smul, ht]
    have := mul_le_mul (hlh.trans hhi) dimension_eq hF0 h_le_3142
    linarith only [this]
  have h_le_170 : 0 ≤ exists_uniform_approximation_exponent (8 * c * τ) (3 * T ^ 2) := Real.sqrt_nonneg _
  have aev_102 : √(c : ℝ) ≤ T := by
    calc √(c : ℝ) ≤ √(T ^ 2) := Real.sqrt_le_sqrt (hcard.trans (le_self_pow₀ hT two_ne_zero))
      _ = T := Real.sqrt_sq adj_101
  have h_loc_11946 : exists_uniform_approximation_exponent (8 * c * τ) (n * Real.log p) ≤ exists_uniform_approximation_exponent (8 * c * τ) (3 * T ^ 2) := by
    unfold exists_uniform_approximation_exponent
    have polynomial_relation_iff : T ≤ T ^ 2 := le_self_pow₀ hT two_ne_zero
    have h_le_4595 : (n : ℝ) * Real.log p ≤ 3 * T ^ 2 := by linarith only [hn, polynomial_relation_iff, hT]
    have h_loc_9582 := mul_le_mul_of_nonneg_left h_le_4595 hε0
    exact Real.sqrt_le_sqrt (by linarith only [h_loc_9582])
  have h_le_2703 : BoundedTranscendenceData ≤ 4 * pair_indexed_matrix * T * exists_uniform_approximation_exponent (8 * c * τ) (3 * T ^ 2) := by
    rw [h_loc_19869, h_loc_7673]
    have : √(c : ℝ) * exists_uniform_approximation_exponent (8 * c * τ) (n * Real.log p) ≤ T * exists_uniform_approximation_exponent (8 * c * τ) (3 * T ^ 2) :=
      mul_le_mul aev_102 h_loc_11946 (Real.sqrt_nonneg _) adj_101
    have h4 := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 4 * pair_indexed_matrix)
    linarith only [h4]
  have h_le_6273 : ScaleDominates ≤ pair_indexed_matrix * T := by
    rw [h_le_2509, h_loc_7673]
    have hs : √((c : ℝ) * n * Real.log p) ≤ T := by
      calc √((c : ℝ) * n * Real.log p) ≤ √(T ^ 2) := by
            refine Real.sqrt_le_sqrt ?_
            have : (c : ℝ) * (n * Real.log p) ≤ T * T := mul_le_mul hcard hn h_loc_25213 adj_101
            rw [_root_.sq]
            linarith only [this]
        _ = T := Real.sqrt_sq adj_101
    exact mul_le_mul_of_nonneg_left hs h_le_3142
  have h_loc_18314 := scale_product_estimate_2 (k := (N.card : ℝ)) (nu := isi_100 u) (by exact_mod_cast hk) h_le_3142 hT h_le_170 h_le_2703 h_ne_zero_212 h_le_6273 dist_nonneg h_loc_6260
    hlo.le (hlh.trans hhi) h_le_2039 h_mem_2352
  rw [ht] at h_loc_22401 h_cont_24 hcomp
  unfold residue_error_bound
  clear * - h_loc_22401 h_cont_24 h1 h2 hcomp h_loc_18314
  linarith only [h_loc_22401, h_cont_24, h1, h2, hcomp, h_loc_18314]

end com_125
