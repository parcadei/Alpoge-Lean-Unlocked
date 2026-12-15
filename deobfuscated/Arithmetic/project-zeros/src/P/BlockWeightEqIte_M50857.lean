module
public import P.WittGaloisParameters_M21911
public import P.DisjointOfIndexNe_M04793

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.GaloisDistribution
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field ExtendedRiemannHypothesis_1.GaloisAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def witt_rank_one_bounds (E : BlowupSequenceOpenCover L) (F : ℕ → BlowupSequenceOpenCover.PolynomialListBounds L) (r i : ℕ) (τ : L ≃ₐ[ℚ] L) : ValuativeRankOneBounds E.g where
  φ := fun _ => 1
  f := fun t => if t % E.N₁ < E.N₁ - 1 ∧ t / E.N₁ < E.preserves_product_and_polynomial then F (min i r) τ (t / E.N₁) else 0
  pointwise_le := fun _ => le_rfl
  φ_one := fun _ _ => rfl

theorem block_weight_eq_ite (E : BlowupSequenceOpenCover L) (F : ℕ → BlowupSequenceOpenCover.PolynomialListBounds L) (r i : ℕ) (τ : L ≃ₐ[ℚ] L) (t : ℕ) :
    (witt_rank_one_bounds E F r i τ).f t =
      if t % E.N₁ < E.N₁ - 1 ∧ t / E.N₁ < E.preserves_product_and_polynomial then F (min i r) τ (t / E.N₁) else 0 := rfl

theorem galois_profile_eq_one (E : BlowupSequenceOpenCover L) (F : ℕ → BlowupSequenceOpenCover.PolynomialListBounds L) (r i : ℕ) (τ : L ≃ₐ[ℚ] L) (t : ℕ) :
    (witt_rank_one_bounds E F r i τ).φ t = 1 := rfl

theorem block_interval_iff_div_mod {N j t : ℕ} (hN : 0 < N) :
    (j * N ≤ t ∧ t < j * N + (N - 1)) ↔ (t / N = j ∧ t % N < N - 1) := by
  have e := Nat.div_add_mod t N
  have hm := Nat.mod_lt t hN
  have spe_100 : j * N = N * j := mul_comm _ _
  constructor
  · rintro ⟨h1, h2⟩
    have hd : t / N = j := by
      refine Nat.div_eq_of_lt_le h1 ?_
      have h3 : t < j * N + N := by omega
      simpa [Nat.succ_mul, add_mul] using h3
    refine ⟨hd, ?_⟩
    rw [hd] at e
    omega
  · rintro ⟨hd, h2⟩
    rw [hd] at e
    omega

theorem galois_weight_indicator_apply (E : BlowupSequenceOpenCover L) (f : BlowupSequenceOpenCover.PolynomialListBounds L) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    (∑ t ∈ Finset.range E.g.K, if k < (if t % E.N₁ < E.N₁ - 1 ∧ t / E.N₁ < E.preserves_product_and_polynomial then f τ (t / E.N₁) else 0)
      then (1 : ℝ≥0) * (E.g.tendsto_centered_value_log t).indicator 1 μ else 0) =
    ∑ j ∈ Finset.range E.preserves_product_and_polynomial, if k < f τ j then (E.real_slice j).indicator 1 μ else 0 := by
  have hN : 0 < E.N₁ := by have := E.two_le_threshold; omega
  rw [E.canonical_order_change_frame, ← Finset.sum_fiberwise_of_maps_to (t := Finset.range E.preserves_product_and_polynomial) (g := fun t => t / E.N₁)
    (fun t ht => by
      rw [Finset.mem_range] at ht ⊢
      exact Nat.div_lt_of_lt_mul ht)]
  beta_reduce
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have h_loc_8839 : (E.real_slice j).indicator (1 : ℝ → ℝ≥0) μ = ∑ t ∈ E.eli_100 j, (E.g.tendsto_centered_value_log t).indicator 1 μ := by
    unfold BlowupSequenceOpenCover.real_slice
    exact Finset.indicator_biUnion_apply _ _ (fun a _ b _ hab => E.g.disjoint_of_index_ne hab) μ
  have hmem : ∀ t, t ∈ E.eli_100 j ↔ (t / E.N₁ = j ∧ t % E.N₁ < E.N₁ - 1) := fun t => by
    unfold BlowupSequenceOpenCover.eli_100
    have e1 : (j + 1) * E.N₁ - 1 = j * E.N₁ + (E.N₁ - 1) := by
      rw [add_mul, one_mul]
      omega
    rw [Finset.mem_Ico, e1]
    exact block_interval_iff_div_mod hN
  have hsub : E.eli_100 j ⊆ (Finset.range (E.N₁ * E.preserves_product_and_polynomial)).filter (fun t => t / E.N₁ = j) := by
    intro t ht
    obtain ⟨hd, hm⟩ := (hmem t).1 ht
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hd⟩
    have e := Nat.div_add_mod t E.N₁
    rw [hd] at e
    have h1 : E.N₁ * (j + 1) ≤ E.N₁ * E.preserves_product_and_polynomial := Nat.mul_le_mul_left _ hj
    have e2 : E.N₁ * (j + 1) = E.N₁ * j + E.N₁ := by ring
    omega
  rw [← Finset.sum_subset hsub ?_]
  · rw [h_loc_8839]
    split_ifs with hk
    · refine Finset.sum_congr rfl fun t ht => ?_
      obtain ⟨hd, hm⟩ := (hmem t).1 ht
      have hA : t % E.N₁ < E.N₁ - 1 ∧ t / E.N₁ < E.preserves_product_and_polynomial := ⟨hm, by rw [hd]; exact hj⟩
      rw [if_pos hA, hd, if_pos hk, one_mul]
    · refine Finset.sum_eq_zero fun t ht => ?_
      obtain ⟨hd, hm⟩ := (hmem t).1 ht
      have hA : t % E.N₁ < E.N₁ - 1 ∧ t / E.N₁ < E.preserves_product_and_polynomial := ⟨hm, by rw [hd]; exact hj⟩
      rw [if_pos hA, hd, if_neg hk]
  · intro t ht hnot
    rw [Finset.mem_filter] at ht
    have hm : ¬ t % E.N₁ < E.N₁ - 1 := fun hm => hnot ((hmem t).2 ⟨ht.2, hm⟩)
    rw [if_neg (show ¬ (t % E.N₁ < E.N₁ - 1 ∧ t / E.N₁ < E.preserves_product_and_polynomial) from fun h => hm h.1)]
    simp

theorem exists_galois_ball_family (E : BlowupSequenceOpenCover L) {m r : ℕ} {F : ℕ → BlowupSequenceOpenCover.PolynomialListBounds L} (hF : E.filtered_submodule_condition m r F) :
    ∃ scaled_pair_sum : ℕ → (L ≃ₐ[ℚ] L), ∀ (n : ℕ) (ϑ : ℝ), n = r → (E.P : ℝ) * (1 - 1 / E.sc.T) ≤ ϑ →
      ∃ C : GaloisBallFamily E.g m n scaled_pair_sum ϑ, ∀ i ≤ n, C.frame_vanishing_and_independence i = E.exists_multiple_of_eigenvalue_mem (F i) := by
  classical
  obtain ⟨hF0, hFs, h_le_3971⟩ := hF
  choose! scaled_pair_sum sec_103 h_loc_15441 exists_square_parameter_configuration using hFs
  refine ⟨scaled_pair_sum, fun n ϑ hn theta_pos_1 => ?_⟩
  have hN : 0 < E.N₁ := by have := E.two_le_threshold; omega
  have h_mem_156 : Real.exp (((E.N₁ - 1 : ℕ) : ℝ) * E.g.η) ≤ ϑ := by
    have hη := E.g.inv_sq_pos
    have h1 : ((E.N₁ - 1 : ℕ) : ℝ) * E.g.η ≤ 1 / 50 := by
      have h0 : ((E.N₁ - 1 : ℕ) : ℝ) ≤ E.N₁ := by exact_mod_cast Nat.sub_le _ _
      nlinarith [E.mul_eta_le]
    have h2 : Real.exp (1 / 50 : ℝ) ≤ 2 := by
      have h := Real.abs_exp_sub_one_sub_id_le (x := 1 / 50) (by rw [abs_le]; constructor <;> norm_num)
      rw [abs_le] at h
      nlinarith [h.2]
    have hT : (1 : ℝ) / E.sc.T ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by linarith [E.sc.hundred_le_thirtieth_power]) (by norm_num)]
      linarith [E.sc.hundred_le_thirtieth_power]
    have hP : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.five_le_of_matrix_bound
    calc Real.exp (((E.N₁ - 1 : ℕ) : ℝ) * E.g.η) ≤ Real.exp (1 / 50) := Real.exp_le_exp.2 h1
      _ ≤ 2 := h2
      _ ≤ (E.P : ℝ) * (1 - 1 / E.sc.T) := by nlinarith
      _ ≤ ϑ := theta_pos_1
  refine ⟨{
      S := fun i τ => witt_rank_one_bounds E F r i τ
      l := fun i => sec_103 i * E.N₁
      Lw := fun _ => E.N₁ - 1
      residue_field_map_factorization_1 := fun _ _ _ => rfl
      valuation_eval_le_one := ?_
      eq_zero_of_ne_nonzero := ?_
      weight_sequence_bounds := fun _ _ => h_mem_156
      siegel_generator_step_pow := ?_
      integer_data_eq_1 := ?_ }, ?_⟩
  · intro i τ t
    simp only [block_weight_eq_ite]
    split_ifs
    · exact h_le_3971 _ (min_le_right _ _) _ _
    · exact Nat.zero_le _
  · intro τ t
    simp only [block_weight_eq_ite, Nat.zero_min, hF0]
    simp
  · intro i hi t
    have hir : i < r := by omega
    have hjk := h_loc_15441 i hir
    have hw : (sec_103 i * E.N₁ ≤ t ∧ t < sec_103 i * E.N₁ + (E.N₁ - 1)) ↔ (t / E.N₁ = sec_103 i ∧ t % E.N₁ < E.N₁ - 1) :=
      block_interval_iff_div_mod hN
    simp only [block_weight_eq_ite, min_eq_left (show i + 1 ≤ r by omega), min_eq_left hir.le, exists_square_parameter_configuration i hir,
      Function.update_self, Function.update_apply, hw]
    clear exists_square_parameter_configuration h_le_3971 hw
    split_ifs <;> simp_all <;> omega
  · intro i hi τ' hτ'
    have hir : i < r := by omega
    funext t
    simp only [block_weight_eq_ite, min_eq_left (show i + 1 ≤ r by omega), min_eq_left hir.le, exists_square_parameter_configuration i hir,
      Function.update_apply, if_neg hτ']
  · intro i hi
    funext τ k μ
    simp only [GaloisBallFamily.frame_vanishing_and_independence, ValuativeRankOneBounds.concatenate_intervals, BlowupSequenceOpenCover.exists_multiple_of_eigenvalue_mem, block_weight_eq_ite, galois_profile_eq_one,
      min_eq_left (show i ≤ r by omega)]
    exact galois_weight_indicator_apply E (F i) τ k μ

end ExtendedRiemannHypothesis_1.GaloisDistribution

end
