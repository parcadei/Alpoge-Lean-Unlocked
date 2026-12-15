import P.FiniteSetWithZeroAndFinset_M01546
import P.Core_M11301
import P.TransferOfSurjectiveReindexing_M22874

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.wit_100

open Module IntermediateFieldIndependence_2 NumberField DynamicalSetting_1 valued_extension_condition ConePolynomialSystem
open scoped Classical

variable {K : Type} [Field K] [Algebra base_field K] {X : Frame base_field K} {s r : ℕ} {b : Fin s → base_field}

theorem weighted_height_le_of_local_bounds {v : base_field → ℝ} {N w : ℕ} {f : Fin r → K} {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : ∀ Q : Fin r → Place_1 base_field K, (∀ j, (Q j).finrank_le_sum_local_contributions 0 X.x) → a * frame_local_height v X b w f Q ≤ c) : a * weighted_coordinate_height v X b N w f ≤ c := by
  rw [weighted_coordinate_height, Real.mul_iSup_of_nonneg ha]
  exact Real.iSup_le (fun Q => h _ fun j => (Q.2 j).1) hc

theorem place_matrix_compatibility [IsCurveFunctionField base_field K] (c : Bou_101) (eq : global_absolute_value_condition) (hb : PolynomialIdentityWitness X b) (v : AbsoluteValue base_field ℝ) {w : ℕ}
    (hw : 0 < w) {f : Fin r → K} (hf : ∀ j, f j ∈ X.R w 0) (γ : Matrix (Fin r) (Fin r) base_field) {Q : Fin r → Place_1 base_field K}
    (hQ : ∀ j, (Q j).finrank_le_sum_local_contributions 0 X.x) : frame_local_height v X b w (fun i => ∑ j, γ i j • f j) Q = v γ.det * frame_local_height v X b w f Q := by
  unfold frame_local_height
  by_cases h : ∃ j, (Q j).val X.x ∈ Set.range b
  · obtain ⟨j, l, hl⟩ := h
    have h0 : (⨅ l, v ((Q j).val X.x - b l)) = 0 := le_antisymm
      ((ciInf_le (Set.finite_range _).bddBelow l).trans_eq (by rw [hl, sub_self, map_zero]))
      (Real.iInf_nonneg fun l => v.nonneg _)
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by rw [h0]; exact zero_pow hw.ne'), mul_zero, mul_zero, mul_zero]
  rw [← mul_assoc, ← map_mul, ← Matrix.det_mul]
  congr 3
  ext i j
  rw [Matrix.mul_apply, Matrix.of_apply, arithmetic_height_of_global_bound.place_val_linear_combination c (Q j) f (γ i) fun k =>
    (eq K X s b hb w (f k) (hf k) (Q j) (hQ j) fun e => h ⟨j, e⟩).1]
  simp

theorem constant_weight_log_bound (G : ConePolynomialSystem.ValuationGrowthHypotheses) : marked_node_nonarchimedean_realization := by
  intro g N₀
  have fl := absolute_value_integrality G.val G.valuation_finset_condition_2 (number_field_abs_value_estimate G.has_100 G.val G.extend_absolute_value.eq local_norm_condition_of_archimedean_bound)
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = (33 * N₀ ^ 2).factorial ^ (33 * N₀ ^ 2 + 1) := ⟨_, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c : ℕ, c = N₀.factorial ^ (N₀ ^ 2 * 32 + 1) := ⟨_, rfl⟩
  have c0 : c ≠ 0 := hc ▸ pow_ne_zero _ (Nat.factorial_ne_zero _)
  have h_loc_2249 : c' ≠ 0 := hc' ▸ pow_ne_zero _ (Nat.factorial_ne_zero _)
  refine ⟨(c ^ 3 * c') ^ dim g 32, by positivity, fun F K _ _ _ _ _ _ n C X s b v y hP wed_100 hS a ha => ?_⟩
  have hN := Nat.le_self_pow two_ne_zero N₀
  have one : ∀ (w : ℕ) φ, 0 < w → w ≤ 32 → φ ∈ X.R w 0 ∧ WittCoordinateLift v X b (33 * N₀ ^ 2) w φ → (c : base_field) • φ ∈ X.R w 0 ∧
      ∀ V : ValuationSubring K, compatible_field_maps V v → ∃ d ∈ V, ∃ u ∈ Finset.univ.image fun i => X.x - algebraMap base_field K (b i),
        (c : base_field) • φ = d * (X.D u / u) ^ w := fun w φ h0 h1 h => ⟨Submodule.smul_mem _ _ h.1, fun V hV => by
    obtain ⟨i, hi⟩ := fl N₀ _ w K X s b hP.branch hP.le (by nlinarith) h0 v wed_100 φ h.1 h.2 V hV
    have hD : X.D (X.x - algebraMap base_field K (b i)) = 1 := by rw [map_sub, X.hD, X.D.map_algebraMap, sub_zero]
    have hu : X.x - algebraMap base_field K (b i) ≠ 0 := fun e => by simp [e] at hD
    refine ⟨_, hi, _, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩, ?_⟩
    rw [hD, mul_assoc, ← mul_pow, mul_one_div_cancel hu, one_pow, mul_one, Algebra.smul_def, map_natCast, hc]
    push_cast
    rfl⟩
  obtain ⟨e, γ, he, hγ, hy⟩ := hS (fun i => (c : base_field) • a i) _ fun i => ⟨one 7 _ (by omega) (by omega) (ha i).1,
    one 7 _ (by omega) (by omega) (ha i).2.1, one 17 _ (by omega) (by omega) (ha i).2.2⟩
  have q0 : (c : base_field) ≠ 0 := Nat.cast_ne_zero.2 c0
  have p0 := v.pos q0
  have p1 : 0 < v c' := v.pos (Nat.cast_ne_zero.2 h_loc_2249)
  have hw : (fun i => exists_auxiliary_polynomial_degree_bound X (a i)) = fun i => ∑ j, (((c : base_field) ^ 3)⁻¹ • γ) i j • e j := funext fun i => by
    simp only [Matrix.smul_apply, smul_assoc, ← Finset.smul_sum, ← hγ]
    rw [eq_inv_smul_iff₀ (pow_ne_zero 3 q0)]
    simp only [exists_auxiliary_polynomial_degree_bound, Prod.smul_fst, Prod.smul_snd, Derivation.map_smul]
    simp only [Algebra.smul_def, map_pow]
    ring
  refine weighted_height_le_of_local_bounds (Real.exp_pos _).le one_pos.le fun Q hQ => ?_
  have h := (G.matrix_absolute_value_condition K X s b hP.branch v 32 _ e 1 (v c')⁻¹ (by omega) (by positivity) (fun j => (he j).1)
    (fun i Q hQ ρ hρ hb => by
      have h := G.extend_absolute_value.fin K X s b hP.branch v N₀ 32 wed_100 (le_self_add.trans hP.le) _ (he i).1 (he i).2 Q hQ ρ hρ hb
      simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rwa [← one_div, le_div_iff₀' p1, hc', Nat.cast_pow, map_pow]) Q hQ).2 wed_100
  rw [Matrix.det_one, map_one, one_mul] at h
  rw [hw, place_matrix_compatibility G.has_100 G.extend_absolute_value.eq hP.branch v (w := 32) (by omega) (fun j => (he j).1) _ hQ, Matrix.det_smul, Real.exp_add,
    Real.exp_log (v.pos (Nat.cast_ne_zero.2 (by positivity)))]
  simp only [Nat.cast_pow, Nat.cast_mul, map_mul, map_pow, map_inv₀, Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)).trans
    (hy.trans_eq' ?_)
  rw [mul_pow, inv_pow, inv_pow]
  field_simp

end w_arith.ValuedFieldExtensions_5.wit_100
