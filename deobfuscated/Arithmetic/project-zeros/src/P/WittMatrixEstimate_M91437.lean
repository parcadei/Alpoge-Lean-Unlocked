module
public import P.ExistsMultipleOfEigenvalueMem_M18644
public import P.AffineRelationSystem_M23717
public import P.WeightLeOfValuationLe_M51727

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.IntegralBounds

variable {p : ℕ} [Fact p.Prime] {r n : ℕ}

def projective_coefficient (a : SignOrderData r) (μ : ℝ) : Fin (r + 1) → ℕ → ℝ≥0 := fun i j => a i j μ / μ.toNNReal

set_option maxHeartbeats 800000 in
theorem witt_matrix_estimate (hW : com_125.pri_102) {J : Type} [Fintype J] (a : J → SignOrderData r)
    (ha : ∀ j, sign_order_condition_1 n (a j)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ι : Type) (_ : Fintype ι) (U : ι → Set ℝ) (μ : ι → ℝ),
      (∀ k, IsOpen (U k) ∧ U k ⊆ ima_100 p ∧ ∃ lam : ℝ≥0, AffineRelationSystem p (recursive_weight_bound (U k)) lam) ∧ Pairwise (Function.onFun Disjoint U) ∧
      (∀ k, ∃ lo : ℝ, 0 < lo ∧ U k ⊆ Set.Icc lo ((1 + δ) * lo)) ∧ (∀ k, μ k ∈ U k) ∧
      ∀ j, ∑ i, com_125.Cone.subspace_comparison p n (a j i) (∑ k, eq_zero_of_forall_lie_eq_zero (projective_coefficient (a j) (μ k)) (U k) i) ≤ δ := by
  classical
  have h_loc_7172 : ima_100 p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have h_measurable_15 : MeasurableSet (ima_100 p) := by rw [h_loc_7172]; exact measurableSet_Ioo
  have hb : ∀ q : J × Fin (r + 1), ∃ B : ℝ≥0, ∀ m μ, a q.1 q.2 m μ ≤ B := fun q => (ha q.1 q.2).2.1
  choose matrix_radius_condition h_loc_10351 using hb
  set B : ℝ≥0 := ∑ q, matrix_radius_condition q with h_arg_4920
  have hB : ∀ j i m μ, a j i m μ ≤ B := fun j i m μ =>
    (h_loc_10351 (j, i) m μ).trans (Finset.single_le_sum (fun q _ => zero_le) (Finset.mem_univ (j, i)))
  set C : ℝ := (B : ℝ) * (1 + p) with hC
  set ε0 : ℝ := δ / ((r + 1) * n + 1) with h_arg_5920
  have hε0 : 0 < ε0 := by positivity
  set h_loc_22067 : ℝ := min (1 / p) (ε0 / (2 * p ^ 2)) with h_arg_9984
  have congruent_one_pow : 0 < h_loc_22067 := lt_min (by positivity) (by positivity)
  set h : ℝ := δ / 3 with h_arg_10915
  have hh : 0 < h := by positivity
  let g : Option (J × Fin (r + 1) × Fin n) → ℝ → ℝ := fun o μ =>
    o.elim (μ / h) fun t => (a t.1 t.2.1 t.2.2 μ : ℝ) / μ / h_loc_22067
  have hgm : ∀ o, Measurable (g o) := by
    intro o
    cases o with
    | none => exact measurable_id.div_const _
    | some t => exact (((ha t.1 t.2.1).1 t.2.2).coe_nnreal_real.div measurable_id).div_const _
  have hgb : ∀ o, ∃ B' : ℝ, ∀ μ ∈ ima_100 p, |g o μ| ≤ B' := by
    intro o
    cases o with
    | none =>
      refine ⟨p / h, fun μ hμ => ?_⟩
      rw [h_loc_7172] at hμ
      change |μ / h| ≤ p / h
      rw [abs_of_pos (div_pos (by linarith [hμ.1]) hh)]
      exact div_le_div_of_nonneg_right hμ.2.le hh.le
    | some t =>
      refine ⟨B / h_loc_22067, fun μ hμ => ?_⟩
      rw [h_loc_7172] at hμ
      change |(a t.1 t.2.1 t.2.2 μ : ℝ) / μ / h_loc_22067| ≤ B / h_loc_22067
      have h0 : 0 ≤ (a t.1 t.2.1 t.2.2 μ : ℝ) / μ / h_loc_22067 :=
        div_nonneg (div_nonneg (NNReal.coe_nonneg _) (by linarith [hμ.1])) congruent_one_pow.le
      rw [abs_of_nonneg h0]
      refine div_le_div_of_nonneg_right ?_ congruent_one_pow.le
      exact (div_le_self (NNReal.coe_nonneg _) hμ.1.le).trans (NNReal.coe_le_coe.2 (hB _ _ _ _))
  obtain ⟨h_loc_25129, _, V, h_mem_291, h_mem_425, hVU, hfl⟩ := exists_measurable_finite_partition h_measurable_15 g hgm hgb
  choose valuation_subring_coordinate_criterion hzf using hfl
  set h_loc_16105 : ℝ := ε0 / (2 * (C ^ 2 + 1) * (Fintype.card h_loc_25129 + 1)) with h_arg_4943
  have hε2 : 0 < h_loc_16105 := by positivity
  have h_loc_1727 : ∀ σ, V σ ⊆ ima_100 p := fun σ => hVU ▸ Set.subset_iUnion V σ
  have hK : ∀ σ, ∃ K ⊆ V σ, IsCompact K ∧ volume (V σ \ K) < ENNReal.ofReal h_loc_16105 := by
    intro σ
    refine (h_mem_291 σ).exists_isCompact_sdiff_lt ?_ (by simpa using hε2)
    refine ne_top_of_le_ne_top (b := volume (Set.Ioo 1 (p : ℝ))) ?_
      (measure_mono ((h_loc_1727 σ).trans h_loc_7172.le))
    simp [Real.volume_Ioo]
  choose K hKV hKc h_loc_19339 using hK
  have h_loc_6184 : Pairwise (Function.onFun Disjoint K) := fun σ τ eva_108 => (h_mem_425 eva_108).mono (hKV σ) (hKV τ)
  obtain ⟨Wo, h_loc_22970, h_loc_999⟩ := exists_pairwise_disjoint_open_supersets K hKc h_loc_6184
  let ι := {σ : h_loc_25129 // (K σ).Nonempty}
  let h_loc_14822 : ι → ℝ := fun k => k.2.some
  let U : ι → Set ℝ := fun k =>
    Wo k.1 ∩ ima_100 p ∩ Set.Ioo (h * (valuation_subring_coordinate_criterion none k.1 - 1)) (h * (valuation_subring_coordinate_criterion none k.1 + 2))
  have h_mem_1970 : ∀ (σ : h_loc_25129) (μ : ℝ) (hμ : μ ∈ K σ), μ ∈ U ⟨σ, ⟨μ, hμ⟩⟩ := by
    intro σ μ hμ
    have hV := hKV σ hμ
    have hfl := hzf none σ μ hV
    have h1 := Int.floor_le (μ / h)
    have h2 := Int.lt_floor_add_one (μ / h)
    change ⌊μ / h⌋ = _ at hfl
    rw [hfl] at h1 h2
    have e1 : h * valuation_subring_coordinate_criterion none σ ≤ μ := by rw [le_div_iff₀ hh] at h1; linarith
    have e2 : μ < h * (valuation_subring_coordinate_criterion none σ + 1) := by rw [div_lt_iff₀ hh] at h2; linarith
    exact ⟨⟨((h_loc_22970 σ).2 hμ), h_loc_1727 σ hV⟩, by nlinarith, by nlinarith⟩
  have h_mem_1485 : ∀ k, h_loc_14822 k ∈ U k := fun k => h_mem_1970 k.1 _ k.2.some_mem
  have hUI : ∀ k, U k ⊆ Set.Ioo 1 (p : ℝ) := fun k μ hμ => h_loc_7172 ▸ hμ.1.2
  have pairwise_disjoint_1 : Pairwise (Function.onFun Disjoint U) := by
    intro k l exists_compatible_local_transform
    have : k.1 ≠ l.1 := fun e => exists_compatible_local_transform (Subtype.ext e)
    exact (h_loc_999 this).mono (fun μ hμ => hμ.1.1) (fun μ hμ => hμ.1.1)
  have h_loc_13642 : ∀ j i m k, projective_coefficient (a j) (h_loc_14822 k) i m ≤ B := by
    intro j i m k
    have h1 : 1 < h_loc_14822 k := (hUI k (h_mem_1485 k)).1
    have h_loc_21736 : (1 : ℝ≥0) ≤ (h_loc_14822 k).toNNReal := by simpa using Real.toNNReal_le_toNNReal h1.le
    exact (div_le_self zero_le h_loc_21736).trans (hB _ _ _ _)

  refine ⟨ι, inferInstance, U, h_loc_14822, fun k => ?_, pairwise_disjoint_1, fun k => ?_, h_mem_1485, fun j => ?_⟩
  · have hUo : IsOpen (U k) := ((h_loc_22970 k.1).1.inter (by rw [h_loc_7172]; exact isOpen_Ioo)).inter isOpen_Ioo
    have h_subset_43 : U k ⊆ ima_100 p := fun μ hμ => hμ.1.2
    exact ⟨hUo, h_subset_43, (p : ℝ).toNNReal,
      ⟨residue_comparison_of_measurable_subset hUo.measurableSet h_subset_43, weight_le_of_valuation_le (hUI k), profile_indicator_self_pairing hUo ⟨h_loc_14822 k, h_mem_1485 k⟩ (hUI k)⟩⟩
  · refine ⟨max (h * (valuation_subring_coordinate_criterion none k.1 - 1)) 1, by positivity, fun μ hμ => ⟨?_, ?_⟩⟩
    · exact max_le hμ.2.1.le (hUI k hμ).1.le
    · have hm1 : (1 : ℝ) ≤ max (h * (valuation_subring_coordinate_criterion none k.1 - 1)) 1 := le_max_right _ _
      have par_101 : h * (valuation_subring_coordinate_criterion none k.1 - 1) ≤ max (h * (valuation_subring_coordinate_criterion none k.1 - 1)) 1 := le_max_left _ _
      have thr_100 := mul_le_mul_of_nonneg_left hm1 hδ.le
      have h_le_8774 := hμ.2.2
      nlinarith
  · have hG : ∀ i m μ, (∑ k, eq_zero_of_forall_lie_eq_zero (projective_coefficient (a j) (h_loc_14822 k)) (U k) i) m μ =
        ∑ k, projective_coefficient (a j) (h_loc_14822 k) i m * recursive_weight_bound (U k) μ := by
      intro i m μ
      simp only [Finset.sum_apply, eq_zero_of_forall_lie_eq_zero, Pi.smul_apply, smul_eq_mul]
    let Z : Set ℝ := ima_100 p \ ⋃ σ, K σ
    have h_exists_100 : MeasurableSet Z := h_measurable_15.diff (MeasurableSet.iUnion fun σ => (hKc σ).isClosed.measurableSet)
    have hfin := finite_real_line_measure (p := p)
    have h_le_6929 : (rea_101 p).real Z ≤ ε0 / (2 * (C ^ 2 + 1)) := by
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
      have hsub : Z ∩ Set.Ico 1 (p : ℝ) ⊆ ⋃ σ, V σ \ K σ := by
        intro μ hμ
        have h_loc_21540 : μ ∈ ⋃ σ, V σ := hVU ▸ hμ.1.1
        obtain ⟨σ, hσ⟩ := Set.mem_iUnion.1 h_loc_21540
        exact Set.mem_iUnion.2 ⟨σ, hσ, fun hK => hμ.1.2 (Set.mem_iUnion.2 ⟨σ, hK⟩)⟩
      calc rea_101 p Z ≤ volume (Z ∩ Set.Ico 1 (p : ℝ)) := real_line_measure_le_volume Z h_exists_100
        _ ≤ volume (⋃ σ, V σ \ K σ) := measure_mono hsub
        _ ≤ ∑ σ, volume (V σ \ K σ) := measure_iUnion_fintype_le _ _
        _ ≤ ∑ _σ : h_loc_25129, ENNReal.ofReal h_loc_16105 := Finset.sum_le_sum fun σ _ => (h_loc_19339 σ).le
        _ = ENNReal.ofReal (Fintype.card h_loc_25129 * h_loc_16105) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (ε0 / (2 * (C ^ 2 + 1))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have e : ((Fintype.card h_loc_25129 : ℝ) + 1) * h_loc_16105 = ε0 / (2 * (C ^ 2 + 1)) := by
            rw [h_arg_4943]; field_simp
          nlinarith

    have h_loc_5629 : ∀ (i : Fin (r + 1)) (m : ℕ), m < n →
        summable_on_cone_of_polynomial_bound p (com_125.mat_100 p (a j i m)) (com_125.mat_100 p ((∑ k, eq_zero_of_forall_lie_eq_zero (projective_coefficient (a j) (h_loc_14822 k)) (U k) i) m)) ≤ ε0 := by
      intro i m hm
      have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ μ, ((com_125.mat_100 p (a j i m) μ : ℝ) - com_125.mat_100 p ((∑ k, eq_zero_of_forall_lie_eq_zero (projective_coefficient (a j) (h_loc_14822 k)) (U k) i) m) μ) ^ 2
          ≤ (p * h_loc_22067) ^ 2 + C ^ 2 * Z.indicator 1 μ := by
        intro μ
        by_cases h_loc_18809 : μ ∈ ima_100 p
        swap
        · simp only [com_125.mat_100, Set.indicator_of_notMem h_loc_18809, NNReal.coe_zero, sub_zero]
          have : 0 ≤ C ^ 2 * Z.indicator 1 μ :=
            mul_nonneg (sq_nonneg _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
          nlinarith [sq_nonneg ((p : ℝ) * h_loc_22067)]
        simp only [com_125.mat_100, Set.indicator_of_mem h_loc_18809]
        rw [hG]
        have hμ1 : 1 < μ := (h_loc_7172 ▸ h_loc_18809).1
        have hμp : μ < p := (h_loc_7172 ▸ h_loc_18809).2
        by_cases h_arg_10012 : ∃ σ, μ ∈ K σ
        · obtain ⟨σ, hσ⟩ := h_arg_10012
          have int_109 : μ ∉ Z := fun hz => hz.2 (Set.mem_iUnion.2 ⟨σ, hσ⟩)
          rw [Set.indicator_of_notMem int_109, mul_zero, add_zero]
          let k : ι := ⟨σ, μ, hσ⟩
          rw [sum_disjoint_weights_apply pairwise_disjoint_1 _ (h_mem_1970 σ μ hσ : μ ∈ U k)]
          have h_le_7841 : h_loc_14822 k ∈ K σ := k.2.some_mem
          have val_151 : 1 < h_loc_14822 k := (hUI k (h_mem_1485 k)).1
          have e1 := hzf (some (j, i, ⟨m, hm⟩)) σ μ (hKV σ hσ)
          have e2 := hzf (some (j, i, ⟨m, hm⟩)) σ (h_loc_14822 k) (hKV σ h_le_7841)
          have hlt := Int.abs_sub_lt_one_of_floor_eq_floor (e1.trans e2.symm)
          change |(a j i m μ : ℝ) / μ / h_loc_22067 - (a j i m (h_loc_14822 k) : ℝ) / (h_loc_14822 k) / h_loc_22067| < 1 at hlt
          rw [← sub_div, abs_div, abs_of_pos congruent_one_pow, div_lt_one congruent_one_pow] at hlt
          have hc : ((projective_coefficient (a j) (h_loc_14822 k) i m * μ.toNNReal : ℝ≥0) : ℝ) = (a j i m (h_loc_14822 k) : ℝ) / h_loc_14822 k * μ := by
            simp only [projective_coefficient, NNReal.coe_mul, NNReal.coe_div, Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ h_loc_14822 k),
              Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ μ)]
          rw [hc]
          have habs : |(a j i m μ : ℝ) - (a j i m (h_loc_14822 k) : ℝ) / h_loc_14822 k * μ| ≤ p * h_loc_22067 := by
            have : (a j i m μ : ℝ) - (a j i m (h_loc_14822 k) : ℝ) / h_loc_14822 k * μ =
                ((a j i m μ : ℝ) / μ - (a j i m (h_loc_14822 k) : ℝ) / h_loc_14822 k) * μ := by
              rw [sub_mul, div_mul_cancel₀ _ (by linarith : μ ≠ 0)]
            rw [this, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < μ)]
            nlinarith [abs_nonneg ((a j i m μ : ℝ) / μ - (a j i m (h_loc_14822 k) : ℝ) / h_loc_14822 k)]
          calc _ = |(a j i m μ : ℝ) - (a j i m (h_loc_14822 k) : ℝ) / h_loc_14822 k * μ| ^ 2 := (sq_abs _).symm
            _ ≤ (p * h_loc_22067) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        · have int_109 : μ ∈ Z := ⟨h_loc_18809, fun hu => h_arg_10012 (Set.mem_iUnion.1 hu)⟩
          rw [Set.indicator_of_mem int_109, Pi.one_apply, mul_one]
          have hlo_167 : (∑ k, projective_coefficient (a j) (h_loc_14822 k) i m * recursive_weight_bound (U k) μ) ≤ B * (p : ℝ).toNNReal := by
            by_cases hU : ∃ k, μ ∈ U k
            · obtain ⟨k, hk⟩ := hU
              rw [sum_disjoint_weights_apply pairwise_disjoint_1 _ hk]
              exact mul_le_mul' (h_loc_13642 j i m k) (Real.toNNReal_le_toNNReal (hUI k hk).2.le)
            · rw [weighted_sum_eq_zero_off_union _ fun k hk => hU ⟨k, hk⟩]
              exact zero_le
          have h_mem_2016 : ((∑ k, projective_coefficient (a j) (h_loc_14822 k) i m * recursive_weight_bound (U k) μ : ℝ≥0) : ℝ) ≤ B * p := by
            have := NNReal.coe_le_coe.2 hlo_167
            rwa [NNReal.coe_mul, Real.coe_toNNReal _ hp0.le] at this
          have hne_106 := NNReal.coe_nonneg (∑ k, projective_coefficient (a j) (h_loc_14822 k) i m * recursive_weight_bound (U k) μ)
          have hA := NNReal.coe_le_coe.2 (hB j i m μ)
          have h_ne_zero_861 := NNReal.coe_nonneg (a j i m μ)
          have hB0 := NNReal.coe_nonneg B
          have hsq : ((a j i m μ : ℝ) - (∑ k, projective_coefficient (a j) (h_loc_14822 k) i m * recursive_weight_bound (U k) μ : ℝ≥0)) ^ 2 ≤ C ^ 2 := by
            refine sq_le_sq' ?_ ?_ <;> rw [hC] <;> nlinarith
          nlinarith [sq_nonneg ((p : ℝ) * h_loc_22067)]
      have h_le_6477 : h_loc_22067 ≤ 1 / p := min_le_left _ _
      have h_le_935 : h_loc_22067 ≤ ε0 / (2 * p ^ 2) := min_le_right _ _
      have hu1 : (p : ℝ) * h_loc_22067 ≤ 1 := by
        calc (p : ℝ) * h_loc_22067 ≤ p * (1 / p) := mul_le_mul_of_nonneg_left h_le_6477 hp0.le
          _ = 1 := by field_simp
      have hu2 : (p : ℝ) * h_loc_22067 ≤ ε0 / (2 * p) := by
        calc (p : ℝ) * h_loc_22067 ≤ p * (ε0 / (2 * p ^ 2)) := mul_le_mul_of_nonneg_left h_le_935 hp0.le
          _ = ε0 / (2 * p) := by field_simp
      have hu0 : 0 ≤ (p : ℝ) * h_loc_22067 := by positivity
      have hL := real_line_measure_univ_le (p := p)
      have h_lt_325 : 0 ≤ (rea_101 p).real Set.univ := measureReal_nonneg
      have h_diff : 0 ≤ (rea_101 p).real Z := measureReal_nonneg
      have hi1 : Integrable (fun μ => C ^ 2 * Z.indicator (1 : ℝ → ℝ) μ) (rea_101 p) :=
        ((integrable_const (1 : ℝ)).indicator h_exists_100).const_mul _
      have hint : Integrable (fun μ => (p * h_loc_22067) ^ 2 + C ^ 2 * Z.indicator (1 : ℝ → ℝ) μ) (rea_101 p) :=
        (integrable_const _).add hi1
      unfold summable_on_cone_of_polynomial_bound
      calc _ ≤ ∫ μ, ((p * h_loc_22067) ^ 2 + C ^ 2 * Z.indicator 1 μ) ∂rea_101 p :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => sq_nonneg _) hint
              (Filter.Eventually.of_forall exists_ad_nilpotent_eigenvector_of_row_pairings)
        _ = (p * h_loc_22067) ^ 2 * (rea_101 p).real Set.univ + C ^ 2 * (rea_101 p).real Z := by
          rw [integral_add (integrable_const _) hi1,
            integral_const, integral_const_mul, integral_indicator_one h_exists_100, smul_eq_mul]
          ring
        _ ≤ ε0 / 2 + ε0 / 2 := by
          refine add_le_add ?_ ?_
          · have s1 : (p * h_loc_22067) ^ 2 * (rea_101 p).real Set.univ ≤ (p * h_loc_22067) * p := by
              nlinarith [mul_le_mul_of_nonneg_left hL hu0, mul_nonneg hu0 h_lt_325]
            have s2 : (p * h_loc_22067) * p ≤ ε0 / (2 * p) * p := mul_le_mul_of_nonneg_right hu2 hp0.le
            have mul_vec_eq_zero_of_det_ne_zero : ε0 / (2 * p) * p = ε0 / 2 := by field_simp
            linarith
          · have s1 : C ^ 2 * (rea_101 p).real Z ≤ (C ^ 2 + 1) * (rea_101 p).real Z := by nlinarith
            have s2 := mul_le_mul_of_nonneg_left h_le_6929 (by positivity : (0 : ℝ) ≤ C ^    2 + 1)
            have mul_vec_eq_zero_of_det_ne_zero : (C ^ 2 + 1) * (ε0 / (2 * (C ^ 2 + 1))) = ε0 / 2 := by field_simp
            linarith
        _ = ε0 := by ring
    calc ∑ i, com_125.Cone.subspace_comparison p n (a j i) (∑ k, eq_zero_of_forall_lie_eq_zero (projective_coefficient (a j) (h_loc_14822 k)) (U k) i)
        ≤ ∑ _i : Fin (r + 1), ∑ _m ∈ Finset.range n, ε0 := by
          refine Finset.sum_le_sum fun i _ => ?_
          simp only [com_125.Cone.subspace_comparison]
          exact Finset.sum_le_sum fun m hm => h_loc_5629 i m (Finset.mem_range.1 hm)
      _ = ((r : ℝ) + 1) * n * ε0 := by
          simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
      _ ≤ δ := by
          have hden : (0 : ℝ) < ((r : ℝ) + 1) * n + 1 := by positivity
          have e : (((r : ℝ) + 1) * n + 1) * ε0 = δ := by rw [h_arg_5920]; exact mul_div_cancel₀ δ hden.ne'
          nlinarith

theorem projective_coefficient_level_condition {a : SignOrderData r} (ha : sign_order_condition_1 n a) (μ : ℝ) : coefficient_level_condition n (projective_coefficient a μ) := by
  refine ⟨fun i => antitone_nat_of_succ_le fun j => ?_, fun i j hj => ?_⟩
  · exact div_le_div_of_nonneg_right ((ha i).2.2.1 j μ) zero_le
  · simp only [projective_coefficient, (ha i).2.2.2 j hj, Pi.zero_apply, zero_div]

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory
