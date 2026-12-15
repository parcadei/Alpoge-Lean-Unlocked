import P.NumberFieldCoordinateConditions_M09847

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.valued_extension_condition

open Module IntermediateFieldIndependence_2 NumberField DynamicalSetting_1 Polynomial Val
open scoped NNReal Classical

namespace witt_span_auxiliary_condition

variable {K : Type} [Field K] [Algebra base_field K] [IsCurveFunctionField base_field K]

omit [IsCurveFunctionField base_field K] in
theorem galois_rank_mul (n : ℤ) (D : CartierDivisor base_field K) : (n • D).finrank_adjoin_le_card_of_galois_labels = n * D.finrank_adjoin_le_card_of_galois_labels := by
  unfold CartierDivisor.finrank_adjoin_le_card_of_galois_labels
  rw [Finsupp.sum_smul_index' (fun _ => rfl), Finsupp.mul_sum]
  rfl

omit [IsCurveFunctionField base_field K] in
theorem place_exponent_zero (P : Place_1 base_field K) : P.valuation_pow_degree_le_of_total_degree_le 0 = 0 := by
  have h : {n : ℕ | ∃ h : (0 : K) ∈ P.R,
      (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = Set.univ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨P.R.zero_mem, Ideal.zero_mem _⟩
  have h0 : P.valuation_index 0 = 0 := by
    unfold Place_1.valuation_index
    rw [h]
    exact Nat.sSup_of_not_bddAbove not_bddAbove_univ
  simp [Place_1.valuation_pow_degree_le_of_total_degree_le, P.R.zero_mem, h0]

theorem valuation_exponent_one (L : Bou_101) (P : Place_1 base_field K) : P.valuation_pow_degree_le_of_total_degree_le 1 = 0 := by
  have := L.intermediate_field_polynomial_condition_holds_6 base_field K P 1 1 one_ne_zero one_ne_zero
  rw [mul_one] at this
  omega

theorem valuation_exponent_pow_1 (L : Bou_101) (P : Place_1 base_field K) (a : K) (ha : a ≠ 0) (i : ℕ) :
    P.valuation_pow_degree_le_of_total_degree_le (a ^ i) = i * P.valuation_pow_degree_le_of_total_degree_le a := by
  induction i with
  | zero => simp [valuation_exponent_one L P]
  | succ i ih =>
    rw [pow_succ, L.intermediate_field_polynomial_condition_holds_6 base_field K P _ _ (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem derivation_uniformizer_ne_zero (L : Bou_101) (X : Frame base_field K) (P : Place_1 base_field K) (z : K)
    (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) : X.D z ≠ 0 := by
  intro h0
  have hc : ∀ c : base_field, z ≠ algebraMap base_field K c := by
    intro c hc
    by_cases h : c = 0
    · rw [hc, h, map_zero, place_exponent_zero] at hz
      exact absurd hz (by norm_num)
    · rw [hc, L.field_algebra_condition base_field K P c h] at hz
      exact absurd hz (by norm_num)
  obtain ⟨D, hD⟩ := L.continuous_polynomial_eq base_field K z hc
  have h1 := L.field_algebra_condition_10 base_field K D X.D z hD
  rw [h0, zero_smul] at h1
  have h2 : X.D X.x = 0 := by rw [h1]; exact Derivation.zero_apply _
  exact one_ne_zero (X.hD.symm.trans h2)

theorem analytic_realization_of_field_relations (L : Bou_101) (X Y : Frame base_field K) (u : K) :
    Y.D u = Y.D X.x * X.D u := by
  have h := L.field_algebra_condition_10 base_field K X.D Y.D X.x X.hD
  rw [DFunLike.congr_fun h u, Derivation.smul_apply, smul_eq_mul]

theorem scalar_ne_zero_of_coord_ne_zero (L : Bou_101) (X Y : Frame base_field K) : Y.D X.x ≠ 0 := by
  intro h0
  have h := analytic_realization_of_field_relations L X Y Y.x
  rw [h0, zero_mul, Y.hD] at h
  exact one_ne_zero h

theorem canonical_order_change_frame (L : Bou_101) (X Y : Frame base_field K) (P : Place_1 base_field K) :
    Y.K P = X.K P - P.valuation_pow_degree_le_of_total_degree_le (Y.D X.x) := by
  obtain ⟨z, hz⟩ := L.algebraic_extension_condition_3 base_field K P
  rw [L.field_extension_condition_11 base_field K Y P z hz, L.field_extension_condition_11 base_field K X P z hz, analytic_realization_of_field_relations L X Y z,
    L.intermediate_field_polynomial_condition_holds_6 base_field K P _ _ (scalar_ne_zero_of_coord_ne_zero L X Y) (derivation_uniformizer_ne_zero L X P z hz)]
  ring

theorem mem_place_ring_iff (L : Bou_101) (X : Frame base_field K) (w : ℤ) (φ : K) :
    φ ∈ X.R w 0 ↔ ∀ P : Place_1 base_field K, φ = 0 ∨ -(w * X.K P) ≤ P.valuation_pow_degree_le_of_total_degree_le φ := by
  show φ ∈ galois_double_theta_translate base_field (w • X.K + 0) ↔ _
  rw [L.algebraic_extension_condition_1]
  simp only [add_zero, Finsupp.smul_apply, smul_eq_mul, Place_1.finrank_le_sum_local_contributions]

theorem pow_mem_witt_evaluation_submodule (L : Bou_101) (X : Frame base_field K) (w i : ℕ) (φ : K) (h : φ ∈ X.R w 0) :
    φ ^ i ∈ X.R (w * i : ℕ) 0 := by
  rw [mem_place_ring_iff L] at h ⊢
  intro P
  rcases i.eq_zero_or_pos with rfl | hi
  · right
    simp [valuation_exponent_one L P]
  by_cases hφ : φ = 0
  · left
    rw [hφ]
    exact zero_pow hi.ne'
  rcases h P with h0 | h1
  · exact absurd h0 hφ
  right
  rw [valuation_exponent_pow_1 L P φ hφ]
  push_cast
  have hi' : (0 : ℤ) ≤ i := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 hi']

theorem membership_iff_local_bounds (L : Bou_101) (X Y : Frame base_field K) (w : ℕ) (φ : K) :
    φ ∈ X.R w 0 ↔ φ * Y.D X.x ^ w ∈ Y.R w 0 := by
  rw [mem_place_ring_iff L, mem_place_ring_iff L]
  apply forall_congr'
  intro P
  have ht := scalar_ne_zero_of_coord_ne_zero L X Y
  by_cases hφ : φ = 0
  · simp [hφ]
  have h1 : φ * Y.D X.x ^ w ≠ 0 := mul_ne_zero hφ (pow_ne_zero _ ht)
  rw [L.intermediate_field_polynomial_condition_holds_6 base_field K P _ _ hφ (pow_ne_zero _ ht), valuation_exponent_pow_1 L P _ ht, canonical_order_change_frame L X Y P]
  simp only [hφ, h1, false_or]
  constructor <;> intro h <;> linarith

theorem change_frame_mul_deriv_pow (L : Bou_101) (X Y : Frame base_field K) (w : ℕ) (A : Set K) (φ : K)
    (h : weighted_membership_condition X A w φ) : weighted_membership_condition Y A w (φ * Y.D X.x ^ w) := by
  obtain ⟨c, hc, u, rfl⟩ := h
  refine ⟨c, hc, u, ?_⟩
  rw [analytic_realization_of_field_relations L X Y u]
  ring

theorem span_mul_weight_eq (L : Bou_101) (X Y : Frame base_field K) (w r : ℕ) (e : Fin r → K)
    (h : Submodule.span base_field (.range e) = X.R w 0) :
    Submodule.span base_field (.range fun j => e j * Y.D X.x ^ w) = Y.R w 0 := by
  have hr : Set.range (fun j => e j * Y.D X.x ^ w) =
      (LinearMap.mulRight base_field (Y.D X.x ^ w)) '' Set.range e := by
    rw [← Set.range_comp]
    congr 1
  rw [hr, Submodule.span_image, h]
  ext ψ
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    exact (membership_iff_local_bounds L X Y w φ).1 hφ
  · intro hψ
    have ht := pow_ne_zero w (scalar_ne_zero_of_coord_ne_zero L X Y)
    refine ⟨ψ / Y.D X.x ^ w, (membership_iff_local_bounds L X Y w _).2 ?_, ?_⟩
    · rwa [div_mul_cancel₀ _ ht]
    · rw [LinearMap.mulRight_apply, div_mul_cancel₀ _ ht]

theorem finrank_and_independence_of_span (L : Bou_101) (X : Frame base_field K) (g w : ℕ) (hg : prime_matrix_condition_of_siegel_geometry base_field K = g)
    (g2 : 2 ≤ g) (twm_100 : 2 ≤ w) :
    finrank base_field (X.R w 0) = dim g w ∧ ∀ e : Fin (dim g w) → K,
      Submodule.span base_field (.range e) = X.R w 0 → LinearIndependent base_field e := by
  have hw : (2 : ℤ) ≤ w := by exact_mod_cast twm_100
  have hg2 : (2 : ℤ) ≤ g := by exact_mod_cast g2
  have exists_weighted_homogeneous_monic_relation : ((w : ℤ) • X.K + 0).finrank_adjoin_le_card_of_galois_labels = w * (2 * (g : ℤ) - 2) := by
    rw [add_zero, galois_rank_mul, L.algebraic_extension_condition_2 base_field K X, hg]
  have hlt : 2 * (prime_matrix_condition_of_siegel_geometry base_field K : ℤ) - 2 < ((w : ℤ) • X.K + 0).finrank_adjoin_le_card_of_galois_labels := by
    rw [exists_weighted_homogeneous_monic_relation, hg]
    nlinarith
  have hfr := L.field_algebra_condition_16 base_field K _ hlt
  rw [exists_weighted_homogeneous_monic_relation, hg] at hfr
  have hfin : finrank base_field (X.R w 0) = dim g w := by
    have : (finrank base_field (X.R w 0) : ℤ) = ((dim g w : ℕ) : ℤ) := by
      rw [show X.R (w : ℤ) 0 = galois_double_theta_translate base_field ((w : ℤ) • X.K + 0) from rfl, hfr]
      simp only [dim]
      push_cast [Nat.cast_sub (show 1 ≤ 2 * w by omega), Nat.cast_sub (show 1 ≤ g by omega)]
      ring
    exact_mod_cast this
  refine ⟨hfin, fun e he => ?_⟩
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank, he, hfin]

end witt_span_auxiliary_condition

theorem witt_span_auxiliary_condition : polynomial_elimination_auxiliary_condition := by
  intro L K _ _ _ X
  refine ⟨fun g w hg g2 twm_100 => witt_span_auxiliary_condition.finrank_and_independence_of_span L X g w hg g2 twm_100,
    fun w i φ hφ => witt_span_auxiliary_condition.pow_mem_witt_evaluation_submodule L X w i φ hφ, fun Y => ?_⟩
  exact ⟨witt_span_auxiliary_condition.scalar_ne_zero_of_coord_ne_zero L X Y, fun u => witt_span_auxiliary_condition.analytic_realization_of_field_relations L X Y u,
    fun w => ⟨fun φ => witt_span_auxiliary_condition.membership_iff_local_bounds L X Y w φ,
      fun A φ h => witt_span_auxiliary_condition.change_frame_mul_deriv_pow L X Y w A φ h,
      fun r e h => witt_span_auxiliary_condition.span_mul_weight_eq L X Y w r e h⟩⟩

end w_arith.ValuedFieldExtensions_5.valued_extension_condition
