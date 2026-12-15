import P.ExistsRationalShiftDiagonal_M83051

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical

namespace GaloisIdealAction

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
  [IsScalarTower k F E]

private theorem place_ext_of_ring_eq {P P' : Place_1 k E} (h : P.R = P'.R) : P = P' := by
  cases P; cases P'; cases h; rfl

private noncomputable abbrev galois_action_on_places : MulAction (E ≃ₐ[F] E) (Place_1 k E) where
  smul σ Q := Q.eventually_siegel_family_estimate (SemilinearFieldEquiv.restrict_scalar_automorphism σ)
  one_smul Q := place_ext_of_ring_eq <| by
    ext x
    exact Iff.rfl
  mul_smul σ τ Q := place_ext_of_ring_eq <| by
    ext x
    exact Iff.rfl

attribute [local instance] galois_action_on_places

private theorem filtered_lift_smul [FiniteDimensional F E] (σ : E ≃ₐ[F] E) (Q : Place_1 k E) :
    (σ • Q).rank_preserving_evaluation_bound F = Q.rank_preserving_evaluation_bound F := place_ext_of_ring_eq <| by
  ext a
  change algebraMap F E a ∈ Q.R.comap _ ↔ algebraMap F E a ∈ Q.R
  simp [SemilinearFieldEquiv.restrict_scalar_automorphism]

private theorem valuation_galois_action (h_loc_9731 : polynomial_extension_condition_11) [IsCurveFunctionField k E] (σ : E ≃ₐ[F] E) (Q : Place_1 k E)
    (f : E) : (σ • Q).valuation_pow_degree_le_of_total_degree_le (σ f) = Q.valuation_pow_degree_le_of_total_degree_le f :=
  (h_loc_9731 k E E (SemilinearFieldEquiv.restrict_scalar_automorphism σ) Q f).1

private theorem place_index_smul_invariant (h_loc_9731 : polynomial_extension_condition_11) [IsCurveFunctionField k E] [FiniteDimensional F E]
    (σ : E ≃ₐ[F] E) (Q : Place_1 k E) : (σ • Q).exists_integral_tuple_nonvanishing F = Q.exists_integral_tuple_nonvanishing F := by
  unfold Place_1.exists_integral_tuple_nonvanishing
  rw [filtered_lift_smul]
  have h := valuation_galois_action h_loc_9731 σ Q (algebraMap F E (Q.rank_preserving_evaluation_bound F).exists_bounded_homogeneous_reduction)
  rw [AlgEquiv.commutes] at h
  rw [h]

private theorem card_stabilizer_eq_place_index (h_loc_5913 : galois_transitive_on_places_above) (hSR : interpolation_intermediate_field_poly_condition) (h_loc_9731 : polynomial_extension_condition_11)
    [FiniteDimensional F E] [IsGalois F E] [IsCurveFunctionField k F] [IsCurveFunctionField k E] (Q : Place_1 k E) :
    Nat.card (MulAction.stabilizer (E ≃ₐ[F] E) Q) = Q.exists_integral_tuple_nonvanishing F := by
  obtain ⟨S, hS, hsum⟩ := hSR k F E (Q.rank_preserving_evaluation_bound F)
  have h_loc_2301 : ∀ Q' ∈ S, Q'.exists_integral_tuple_nonvanishing F = Q.exists_integral_tuple_nonvanishing F := by
    intro Q' hQ'
    obtain ⟨σ, rfl⟩ := h_loc_5913 k F E Q Q' ((hS Q').2 hQ').symm
    exact place_index_smul_invariant h_loc_9731 σ Q
  rw [Finset.sum_congr rfl h_loc_2301, Finset.sum_const, smul_eq_mul] at hsum
  have h_mem_439 : MulAction.orbit (E ≃ₐ[F] E) Q = (S : Set (Place_1 k E)) := by
    ext Q'
    simp only [MulAction.mem_orbit_iff, Finset.mem_coe, ← hS]
    constructor
    · rintro ⟨σ, rfl⟩
      exact filtered_lift_smul σ Q
    · intro h
      exact h_loc_5913 k F E Q Q' h.symm
  have hidx := MulAction.index_stabilizer (E ≃ₐ[F] E) Q
  rw [h_mem_439, Set.ncard_coe_finset] at hidx
  have hmul := (MulAction.stabilizer (E ≃ₐ[F] E) Q).card_mul_index
  rw [hidx, IsGalois.card_aut_eq_finrank, ← hsum, mul_comm (S.card)] at hmul
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨Q, (hS Q).1 rfl⟩
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

private theorem valuation_eq_exp_neg_order (Q : Place_1 k E) : Q.valuation_pow_degree_le_of_total_degree_le 0 = 0 := by
  have h_loc_4613 : {n : ℕ | ∃ h : (0 : E) ∈ Q.R, (⟨0, h⟩ : Q.R) ∈ (IsLocalRing.maximalIdeal Q.R) ^ n} =
      Set.univ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨Q.R.zero_mem, Submodule.zero_mem _⟩
  unfold Place_1.valuation_pow_degree_le_of_total_degree_le Place_1.valuation_index
  split_ifs with h0
  · rw [h_loc_4613, Nat.sSup_of_not_bddAbove not_bddAbove_univ, Nat.cast_zero]
  · exact absurd Q.R.zero_mem h0

section ideal_growth_bound

variable (h_loc_4432 : intermediate_field_polynomial_condition_52) (h_diff_76 : place_level_closed_under_add) (h_mem_1787 : place_order_of_nonzero_constant_eq_zero) [IsCurveFunctionField k E] (Q : Place_1 k E)
include h_loc_4432 h_mem_1787

omit h_loc_4432 in
private theorem neighborhood_condition_prod : Q.valuation_pow_degree_le_of_total_degree_le (1 : E) = 0 := by
  simpa using h_mem_1787 k E Q 1 one_ne_zero

private theorem valuation_exponent_inv_3 {a : E} (ha : a ≠ 0) : Q.valuation_pow_degree_le_of_total_degree_le a⁻¹ = -Q.valuation_pow_degree_le_of_total_degree_le a := by
  have h := h_loc_4432 k E Q a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, neighborhood_condition_prod h_mem_1787] at h
  omega

private theorem local_bound_neg {n : ℤ} {a : E} (h : Q.finrank_le_sum_local_contributions n a) : Q.finrank_le_sum_local_contributions n (-a) := by
  unfold Place_1.finrank_le_sum_local_contributions at *
  by_cases ha : a = 0
  · left
    simp [ha]
  right
  have hm1 : Q.valuation_pow_degree_le_of_total_degree_le (-1 : E) = 0 := by simpa using h_mem_1787 k E Q (-1) (by norm_num)
  rw [neg_eq_neg_one_mul, h_loc_4432 k E Q _ _ (by norm_num) ha, hm1, zero_add]
  exact h.resolve_left ha

include h_diff_76 in
private theorem local_bound_sub {n : ℤ} {a b : E} (ha : Q.finrank_le_sum_local_contributions n a) (hb : Q.finrank_le_sum_local_contributions n b) : Q.finrank_le_sum_local_contributions n (a - b) := by
  rw [sub_eq_add_neg]
  exact h_diff_76 k E Q n a (-b) ha (local_bound_neg h_loc_4432 h_mem_1787 Q hb)

omit h_mem_1787 in
private theorem place_bound_const_mul {m n : ℤ} {a b : E} (ha : Q.finrank_le_sum_local_contributions m a) (hb : Q.finrank_le_sum_local_contributions n b) :
    Q.finrank_le_sum_local_contributions (m + n) (a * b) := by
  unfold Place_1.finrank_le_sum_local_contributions at *
  by_cases a0 : a = 0
  · left
    simp [a0]
  by_cases exi_122 : b = 0
  · left
    simp [exi_122]
  right
  rw [h_loc_4432 k E Q a b a0 exi_122]
  have := ha.resolve_left a0
  have := hb.resolve_left exi_122
  omega

omit h_loc_4432 h_mem_1787 [IsCurveFunctionField k E] in
private theorem place_order_antitone {m n : ℤ} {a : E} (hmn : m ≤ n) (h : Q.finrank_le_sum_local_contributions n a) : Q.finrank_le_sum_local_contributions m a := by
  unfold Place_1.finrank_le_sum_local_contributions at *
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (hmn.trans h)

omit h_loc_4432 h_mem_1787 [IsCurveFunctionField k E] in
private theorem eq_zero_of_all_orders {d : E} (h : ∀ j : ℕ, Q.finrank_le_sum_local_contributions j d) : d = 0 := by
  by_contra hd
  have h1 := (h ((Q.valuation_pow_degree_le_of_total_degree_le d).toNat + 1)).resolve_left hd
  have h2 := Int.self_le_toNat (Q.valuation_pow_degree_le_of_total_degree_le d)
  push_cast at h1
  omega

include h_diff_76 in
private theorem order_one_of_higher_perturbation {a b : E} (ha : Q.valuation_pow_degree_le_of_total_degree_le a = 1) (a0 : a ≠ 0) (hb : Q.finrank_le_sum_local_contributions 2 b) :
    a + b ≠ 0 ∧ Q.valuation_pow_degree_le_of_total_degree_le (a + b) = 1 := by
  have hnot : ¬ Q.finrank_le_sum_local_contributions 2 (a + b) := by
    intro h
    have h' : Q.finrank_le_sum_local_contributions 2 a := by simpa using local_bound_sub h_loc_4432 h_diff_76 h_mem_1787 Q h hb
    have := h'.resolve_left a0
    omega
  have hab : a + b ≠ 0 := fun h => hnot (Or.inl h)
  have h1 : Q.finrank_le_sum_local_contributions 1 (a + b) :=
    h_diff_76 k E Q 1 a b (Or.inr ha.ge) (place_order_antitone Q (by norm_num) hb)
  refine ⟨hab, ?_⟩
  have := h1.resolve_left hab
  have : ¬ 2 ≤ Q.valuation_pow_degree_le_of_total_degree_le (a + b) := fun h => hnot (Or.inr h)
  omega

end ideal_growth_bound

section Fix

variable (h_loc_9731 : polynomial_extension_condition_11) (h_loc_4432 : intermediate_field_polynomial_condition_52) (h_diff_76 : place_level_closed_under_add) (h_mem_1787 : place_order_of_nonzero_constant_eq_zero) (h_le_3214 : intermediate_polynomial_condition_4)
  [IsCurveFunctionField k E] (Q : Place_1 k E)

include h_loc_9731 in
private theorem valuation_exponent_invariant {σ : E ≃ₐ[F] E} (hσ : σ • Q = Q) (f : E) : Q.valuation_pow_degree_le_of_total_degree_le (σ f) = Q.valuation_pow_degree_le_of_total_degree_le f := by
  have h := valuation_galois_action h_loc_9731 σ Q f
  rwa [hσ] at h

include h_loc_9731 in
private theorem local_bound_map {σ : E ≃ₐ[F] E} (hσ : σ • Q = Q) {n : ℤ} {a : E} (h : Q.finrank_le_sum_local_contributions n a) :
    Q.finrank_le_sum_local_contributions n (σ a) := by
  unfold Place_1.finrank_le_sum_local_contributions at *
  rcases h with h | h
  · left
    simp [h]
  · right
    rwa [valuation_exponent_invariant h_loc_9731 Q hσ]

include h_loc_9731 h_loc_4432 h_diff_76 h_mem_1787 h_le_3214 in
private theorem stabilizer_eq_one_of_second_order [FiniteDimensional F E] (z : E) (hz : Q.valuation_pow_degree_le_of_total_degree_le z = 1)
    (ρ : E ≃ₐ[F] E) (hρ : ρ • Q = Q) (h2 : Q.finrank_le_sum_local_contributions 2 (ρ z - z)) : ρ = 1 := by
  have z0 : z ≠ 0 := by
    rintro rfl
    rw [valuation_eq_exp_neg_order] at hz
    exact zero_ne_one hz
  have ten_101 : ∀ n : ℕ, (ρ ^ n) • Q = Q ∧ Q.finrank_le_sum_local_contributions 2 ((ρ ^ n) z - z) := by
    intro n
    induction n with
    | zero => exact ⟨one_smul _ Q, Or.inl (by simp)⟩
    | succ n ih =>
      refine ⟨by rw [pow_succ', mul_smul, ih.1, hρ], ?_⟩
      have he : (ρ ^ (n + 1)) z - z = ρ ((ρ ^ n) z - z) + (ρ z - z) := by
        rw [pow_succ', AlgEquiv.mul_apply, map_sub]
        ring
      rw [he]
      exact h_diff_76 k E Q 2 _ _ (local_bound_map h_loc_9731 Q hρ ih.2) h2
  set m := orderOf ρ with hm
  have hm0 : 0 < m := orderOf_pos ρ
  set w := ∑ n ∈ Finset.range m, (ρ ^ n) z with hw
  have h_loc_345 : ρ w = w := by
    have h1 := Finset.sum_range_succ' (fun n => (ρ ^ n) z) m
    rw [Finset.sum_range_succ, pow_orderOf_eq_one, pow_zero] at h1
    rw [hw, map_sum]
    simp only [← AlgEquiv.mul_apply, ← pow_succ']
    exact (add_right_cancel h1).symm
  have hwz : w = algebraMap k E (m : k) * z + ∑ n ∈ Finset.range m, ((ρ ^ n) z - z) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, map_natCast, nsmul_eq_mul,
      hw]
    ring
  have uniform_intermediate_valuation_condition_1 : (m : k) ≠ 0 := by
    have := (inferInstance : IsCurveFunctionField k E).field_identity_eq
    exact_mod_cast hm0.ne'
  have h_le_8158 : Q.valuation_pow_degree_le_of_total_degree_le (algebraMap k E (m : k) * z) = 1 := by
    rw [h_loc_4432 k E Q _ _ ((map_ne_zero _).mpr uniform_intermediate_valuation_condition_1) z0, h_mem_1787 k E Q _ uniform_intermediate_valuation_condition_1, hz, zero_add]
  have hsum : Q.finrank_le_sum_local_contributions 2 (∑ n ∈ Finset.range m, ((ρ ^ n) z - z)) :=
    Finset.sum_induction _ (Q.finrank_le_sum_local_contributions 2) (fun a b ha hb => h_diff_76 k E Q 2 a b ha hb) (Or.inl rfl)
      (fun n _ => (ten_101 n).2)
  obtain ⟨wei_121, hw1⟩ := order_one_of_higher_perturbation h_loc_4432 h_diff_76 h_mem_1787 Q h_le_8158
    (mul_ne_zero ((map_ne_zero _).mpr uniform_intermediate_valuation_condition_1) z0) hsum
  rw [← hwz] at wei_121 hw1
  have hconst : ∀ c : k, ρ (algebraMap k E c) = algebraMap k E c := fun c => by
    rw [IsScalarTower.algebraMap_apply k F E, AlgEquiv.commutes]
  have exists_square_parameter_configuration : ∀ j : ℕ, ∀ f : E, Q.finrank_le_sum_local_contributions 0 f → Q.finrank_le_sum_local_contributions j (ρ f - f) := by
    intro j
    induction j with
    | zero =>
      intro f hf
      simpa using local_bound_sub h_loc_4432 h_diff_76 h_mem_1787 Q (local_bound_map h_loc_9731 Q hρ hf) hf
    | succ j ih =>
      intro f hf
      have hc := h_le_3214 k E Q f hf
      obtain ⟨f1, hf1⟩ : ∃ f1, f1 = (f - algebraMap k E (Q.val f)) / w := ⟨_, rfl⟩
      have hfe : f = algebraMap k E (Q.val f) + w * f1 := by
        rw [hf1, mul_div_cancel₀ _ wei_121]
        ring
      have h_loc_13600 : Q.finrank_le_sum_local_contributions 0 f1 := by
        have hwi : Q.finrank_le_sum_local_contributions (-1) w⁻¹ := Or.inr (by rw [valuation_exponent_inv_3 h_loc_4432 h_mem_1787 Q wei_121, hw1])
        have := place_bound_const_mul h_loc_4432 Q hc hwi
        rw [hf1, div_eq_mul_inv]
        simpa using this
      have key : ρ f - f = w * (ρ f1 - f1) := by
        rw [hfe, map_add, map_mul, h_loc_345, hconst]
        ring
      rw [key]
      have := place_bound_const_mul h_loc_4432 Q (Or.inr hw1.ge : Q.finrank_le_sum_local_contributions 1 w) (ih f1 h_loc_13600)
      push_cast
      rwa [add_comm]
  have hfix : ∀ f : E, Q.finrank_le_sum_local_contributions 0 f → ρ f = f := fun f hf =>
    sub_eq_zero.mp (eq_zero_of_all_orders Q fun j => exists_square_parameter_configuration j f hf)
  ext f
  rw [AlgEquiv.one_apply]
  by_cases hf : Q.finrank_le_sum_local_contributions 0 f
  · exact hfix f hf
  have pair_eq_code_of_equality : f ≠ 0 := fun h => hf (Or.inl h)
  have hfi : Q.finrank_le_sum_local_contributions 0 f⁻¹ := by
    right
    have : Q.valuation_pow_degree_le_of_total_degree_le f < 0 := by
      by_contra h
      exact hf (Or.inr (not_lt.mp h))
    rw [valuation_exponent_inv_3 h_loc_4432 h_mem_1787 Q pair_eq_code_of_equality]
    omega
  have := hfix f⁻¹ hfi
  rwa [map_inv₀, inv_inj] at this

include h_loc_9731 h_loc_4432 h_diff_76 h_mem_1787 h_le_3214 in
private theorem stabilizer_character_injective [FiniteDimensional F E] (z : E) (hz : Q.valuation_pow_degree_le_of_total_degree_le z = 1)
    (σ τ : E ≃ₐ[F] E) (hσ : σ • Q = Q) (hτ : τ • Q = Q)
    (wed_100 : Q.val (σ z / z) = Q.val (τ z / z)) : σ = τ := by
  have z0 : z ≠ 0 := by
    rintro rfl
    rw [valuation_eq_exp_neg_order] at hz
    exact zero_ne_one hz
  have hτi : τ⁻¹ • Q = Q := by rw [inv_smul_eq_iff, hτ]
  have hρ : (τ⁻¹ * σ) • Q = Q := by rw [mul_smul, hσ, hτi]
  have hunit : ∀ {φ : E ≃ₐ[F] E}, φ • Q = Q → Q.finrank_le_sum_local_contributions 0 (φ z / z) := by
    intro φ hφ
    right
    have base_change_morphism : φ z ≠ 0 := (map_ne_zero φ).mpr z0
    rw [div_eq_mul_inv, h_loc_4432 k E Q _ _ base_change_morphism (inv_ne_zero z0), valuation_exponent_inv_3 h_loc_4432 h_mem_1787 Q z0,
      valuation_exponent_invariant h_loc_9731 Q hφ, hz]
    norm_num
  have hu := h_le_3214 k E Q _ (hunit hσ)
  have hv' := h_le_3214 k E Q _ (hunit hτ)
  rw [wed_100] at hu
  have hd : Q.finrank_le_sum_local_contributions 1 (σ z / z - τ z / z) := by
    have := local_bound_sub h_loc_4432 h_diff_76 h_mem_1787 Q hu hv'
    simpa using this
  have h2 : Q.finrank_le_sum_local_contributions 2 (σ z - τ z) := by
    have := place_bound_const_mul h_loc_4432 Q (Or.inr hz.ge : Q.finrank_le_sum_local_contributions 1 z) hd
    have he : z * (σ z / z - τ z / z) = σ z - τ z := by
      field_simp
    rw [he] at this
    simpa using this
  have h2' : Q.finrank_le_sum_local_contributions 2 ((τ⁻¹ * σ) z - z) := by
    have := local_bound_map h_loc_9731 Q hτi h2
    rwa [map_sub, ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, inv_mul_cancel,
      AlgEquiv.one_apply] at this
  have := stabilizer_eq_one_of_second_order h_loc_9731 h_loc_4432 h_diff_76 h_mem_1787 h_le_3214 Q z hz (τ⁻¹ * σ) hρ h2'
  exact (inv_mul_eq_one.mp this).symm

end Fix

end GaloisIdealAction

theorem intermediate_valuation_estimate : place_stabilizer_condition := by
  intro h_loc_5913 hSR _ h_loc_9731 _ _ _ h_loc_4432 h_diff_76 h_mem_1787 _ h_le_3214 k F E _ _ _ _ _ _ _ _ _ _ _ Q z hz
  exact ⟨GaloisIdealAction.card_stabilizer_eq_place_index h_loc_5913 hSR h_loc_9731 Q, fun σ τ hσ hτ wed_100 =>
    GaloisIdealAction.stabilizer_character_injective h_loc_9731 h_loc_4432 h_diff_76 h_mem_1787 h_le_3214 Q z hz σ τ hσ hτ wed_100⟩

end w_arith.IntermediateFieldIndependence_2
