module

public import P.ExistsMultipleOfEigenvalueMem_M18644
public import P.BoundedParameterSetZero_M18810
public import P.PairingResidueWeights_M05742
public import P.CardOnePointTriple_M03176
public import P.TendstoOfFlatValuationTransfer_M30314
public import P.PrimePowerLiftConditionReindex_M74183
public import P.PolynomialExpressionBoundMapOfMonomial_M47207
public import P.MatrixBoundsOfEntrywiseApprox_M14974

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.PrimeModularArithmetic

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W}

omit [W.IsDense] in
theorem zero_bounded_parameter {Γ : Type} (Z : characteristic_locus → Γ) : bou_100 Z (0 : W.M.F) := by
  intro g _
  calc g • (0 : W.M.F) = g • ((0 : ℝ≥0) • (0 : W.M.F)) := by rw [MetricCone.nnreal_zero_smul]
    _ = (0 : ℝ≥0) • (g • (0 : W.M.F)) := smul_comm _ _ _
    _ = 0 := by rw [MetricCone.nnreal_zero_smul]

omit [Fact p.Prime] [W.IsDense] in
theorem nonnegative_family_bound_smul_2 {n : ℕ} {f : ℕ → ℝ → ℝ≥0} (hf : com_125.nonnegative_function_family_bound n f) (t : ℝ≥0) :
    com_125.nonnegative_function_family_bound n (t • f) := by
  obtain ⟨hm, ⟨B, hB⟩, hmono, hz⟩ := hf
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hmono m μ) (by positivity)
  · rw [Pi.smul_apply, hz m hm', _root_.smul_zero]

omit [Fact p.Prime] [W.IsDense] in
theorem sign_order_of_bounded_weights {n r : ℕ} {ω c : ℕ → ℝ → ℝ≥0} (hω : com_125.nonnegative_function_family_bound n ω) (hc : com_125.nonnegative_function_family_bound n c) :
    sign_order_condition_1 n (sign_order_of_weights_1 r ω c) := by
  intro i
  obtain ⟨hm, ⟨B, hB⟩, hmono, hz⟩ := hω
  obtain ⟨hm', ⟨B', hB'⟩, h_loc_11765, hz'⟩ := hc
  refine ⟨fun m => ((hm m).const_smul _).add (hm' m), ⟨((r - (i : ℕ) : ℕ) : ℝ≥0) * B + B', fun m μ => ?_⟩,
    fun m μ => ?_, fun m h_lt_340 => ?_⟩
  · simp only [sign_order_of_weights_1, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    exact add_le_add (mul_le_mul_of_nonneg_left (hB m μ) (by positivity)) (hB' m μ)
  · simp only [sign_order_of_weights_1, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    exact add_le_add (mul_le_mul_of_nonneg_left (hmono m μ) (by positivity)) (h_loc_11765 m μ)
  · funext μ
    simp [sign_order_of_weights_1, hz m h_lt_340, hz' m h_lt_340]

open Classical in
theorem even_theta_uniform_estimate (S : DerivationEmbeddingInvariance D) (hW : com_125.pri_102) {n r : ℕ} (hn : 1 ≤ n) (hp : 3 < p) (hrp : r < p)
    {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅] {Z : characteristic_locus → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (int_109 : siegel_uniformization_1 Z) {a : ℝ≥0}
    (ha : 0 < a) (b c : 𝔅 → ℕ → ℝ → ℝ≥0) (hb : ∀ β, com_125.nonnegative_function_family_bound n (b β)) (hc : ∀ β, com_125.nonnegative_function_family_bound n (c β))
    (hb01 : ∀ β j μ, b β j μ = 0 ∨ b β j μ = 1)
    (hbs : ∀ β j μ, b β j μ ≠ 0 → μ ∈ ima_100 p ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a)
    (hcb : ∀ β j μ, b β j μ + c β (j + 1) μ ≤ c β j μ) (K AnalyticMatrixFamilies : 𝔅 → SignOrderData r)
    (hK : ∀ β i j μ, K β i j μ = ((r - (i : ℕ) : ℕ) : ℝ≥0) * b β j μ + c β j μ)
    (h_le_1210 : ∀ β i j μ, AnalyticMatrixFamilies β i j μ = c β j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * lie_representation_of_adjoint_generation r i).toNNReal * b β j μ)
    (ν : OnePoint (ZMod p) → ℤ) (h_loc_14326 : ν (OnePoint.some 1) = 1) (h_le_6071 : ν (OnePoint.some 2) = 2)
    (h_le_1983 : ν (OnePoint.some 3) = 3) (s : ℤ) :
    isi_100 (real_place_factor p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
            (fun v => prime_power_fiber_scaling_finset_sum Finset.univ fun β => theta_signed_value S n (a • K β) (fun ω => Z ω β) (ν v)) (OnePoint.some (s : ZMod p))) ^ 2 ≤ ∑ β, isi_100 (theta_signed_value S n ((3 * a) • AnalyticMatrixFamilies β) (fun ω => Z ω β) s) ^ 2 := by
  set N : Finset (OnePoint (ZMod p)) := {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3} with hN
  have hcan : ∀ v : OnePoint (ZMod p), ∃ k : marked_geometric_fiber, k.exists_multiple_of_eigenvalue_mem p = v := by
    intro v
    cases v with
    | infty => exact ⟨none, rfl⟩
    | coe x => exact ⟨some (x.val : ℤ), by simp [marked_geometric_fiber.exists_multiple_of_eigenvalue_mem]⟩
  choose h_ne_zero_959 h_ne_zero_134 using hcan
  let ℓ : OnePoint (ZMod p) → marked_geometric_fiber := fun v => if v ∈ N then some (ν v) else h_ne_zero_959 v
  have hℓ : ∀ v, (ℓ v).exists_multiple_of_eigenvalue_mem p = v := by
    intro v
    by_cases wed_100 : v ∈ N
    · simp only [ℓ, if_pos wed_100]
      rw [hN] at wed_100
      simp only [Finset.mem_insert, Finset.mem_singleton] at wed_100
      rcases wed_100 with rfl | rfl | rfl
      · simp [marked_geometric_fiber.exists_multiple_of_eigenvalue_mem, h_loc_14326]
      · simp [marked_geometric_fiber.exists_multiple_of_eigenvalue_mem, h_le_6071]
      · simp [marked_geometric_fiber.exists_multiple_of_eigenvalue_mem, h_le_1983]
    · simp only [ℓ, if_neg wed_100]
      exact h_ne_zero_134 v
  have h_loc_2692 : ∀ β, siegel_uniformization_1 (fun ω => Z ω β) := ((joint_iff_marginals_and_independence (E := fun β ω => Z ω β)).mp int_109).1
  have h_loc_14938 : ∀ β, a • K β = sign_order_of_weights_1 r (a • b β) (a • c β) := by
    intro β
    funext i j μ
    simp only [Pi.smul_apply, sign_order_of_weights_1, Pi.add_apply, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply,
      Pi.natCast_apply, hK]
    ring
  have h_le_1872 : ∀ β, sign_order_condition_1 n (a • K β) := fun β => by
    rw [h_loc_14938 β]
    exact sign_order_of_bounded_weights (nonnegative_family_bound_smul_2 (hb β) a) (nonnegative_family_bound_smul_2 (hc β) a)
  let scaled_pair_sum : List 𝔅 → OnePoint (ZMod p) → W.M.F := fun l v =>
    (l.map fun β => theta_signed_value S n (a • K β) (fun ω => Z ω β) (ν v)).foldr (· ⊞₂ ·) 0
  have hfix : ∀ (l : List 𝔅) {Y : Type} (Z' : characteristic_locus → Y), (∀ β ∈ l, observable_relation (fun ω => Z ω β) Z') →
      ∀ v, bou_100 Z' (scaled_pair_sum l v) := by
    intro l
    induction l with
    | nil => intro Y Z' _ v; exact zero_bounded_parameter Z'
    | cons β l ih =>
      intro Y Z' hf v
      show bou_100 Z' (theta_signed_value S n (a • K β) (fun ω => Z ω β) (ν v) ⊞₂ scaled_pair_sum l v)
      exact ModularMeasures.exists_uniform_witt_bound_1 ((bounded_optional_residue_weight S (h_le_1872 β) (h_loc_2692 β) (some (ν v))).mono (hf β (by simp)))
        (ih Z' (fun β' hβ' => hf β' (by simp [hβ'])) v)
  have key : ∀ l : List 𝔅, l.Nodup → isi_100 (real_place_factor p N (scaled_pair_sum l) (OnePoint.some (s : ZMod p))) ^ 2 ≤
      (l.map fun β => isi_100 (theta_signed_value S n ((3 * a) • AnalyticMatrixFamilies β) (fun ω => Z ω β) s) ^ 2).sum := by
    intro l hl
    induction l with
    | nil =>
      show isi_100 (real_place_factor p N (fun _ => (0 : W.M.F)) (OnePoint.some (s : ZMod p))) ^ 2 ≤ 0
      rw [ContinuousMeasureTheory_1.finite_point_modification_zero_1]
      simp
    | cons β l ih =>
      rw [List.nodup_cons] at hl
      have h_integrable_5 : ∀ t : {x // x ∈ l}, t.1 ≠ β := fun t ht => hl.1 (ht ▸ t.2)
      have hind := siegel_uniformization_1.indep_of_distinct_indices (E := fun β ω => Z ω β) int_109 h_integrable_5
      have hy : ∀ v ∈ N, bou_100 (fun ω (t : {x // x ∈ l}) => Z ω t.1) (scaled_pair_sum l v) :=
        fun v _ => hfix l _ (fun β' hβ' ω ω' h => congrFun h ⟨β', hβ'⟩) v
      have h_loc_24305 : real_place_factor p N (scaled_pair_sum (β :: l)) (OnePoint.some (s : ZMod p)) =
          real_place_factor p N (fun v => optional_residue_weight S n (sign_order_of_weights_1 r (a • b β) (a • c β)) (fun ω => Z ω β) (ℓ v) ⊞₂ scaled_pair_sum l v)
            (OnePoint.some (s : ZMod p)) := by
        apply ContinuousMeasureTheory_1.real_place_factor_congr_1
        intro v wed_100
        simp only [ℓ, if_pos wed_100]
        show theta_signed_value S n (a • K β) (fun ω => Z ω β) (ν v) ⊞₂ scaled_pair_sum l v =
          theta_signed_value S n (sign_order_of_weights_1 r (a • b β) (a • c β)) (fun ω => Z ω β) (ν v) ⊞₂ scaled_pair_sum l v
        rw [h_loc_14938 β]
      have h3 := prime_measure_family_estimate S hW hn (h_loc_2692 β) hind N (fun _ => a • b β) (fun _ => a • c β)
        (fun _ => nonnegative_family_bound_smul_2 (hb β) a) (fun _ => nonnegative_family_bound_smul_2 (hc β) a) ℓ hℓ hy
        (OnePoint.some (s : ZMod p))
      have h4 := MeasureIntegration_1.even_theta_binary_family_bound S hp (h_loc_2692 β) ha (hb β) (hc β) (hb01 β) (hbs β) (AnalyticMatrixFamilies β)
        (h_le_1210 β) s
      rw [← hN] at h4
      rw [h_loc_24305]
      simp only [List.map_cons, List.sum_cons]
      linarith [ih hl.2]
  have h_loc_3471 := key Finset.univ.toList (Finset.nodup_toList _)
  rw [Finset.sum_map_toList] at h_loc_3471
  exact h_loc_3471

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.PrimeModularArithmetic
