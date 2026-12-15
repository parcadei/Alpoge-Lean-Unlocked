import P.ResidueBasisLifts_M39371
import P.Place_M37035

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Cone
open w_arith.V.EffectiveForm_1

private lemma alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, ⟨exists_weighted_homogeneous_monic_relation, hsum⟩, house_zero_2⟩ := hx
  exact ⟨H, hH, ⟨exists_weighted_homogeneous_monic_relation.trans h, hsum.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, house_zero_2⟩

private lemma prime_power_window_bounds_1 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b ≤ G b := by
  have h1 : b < (b + 2) ^ (b + 2) := lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) (b + 2))
  exact (h1.trans_le (hG.2 b)).le

private lemma double_apply_le_iterate_1 {G : ℕ → ℕ} (hG : Num_100 G) (s : ℕ) : G (G s) ≤ G^[99] s := by
  have local_valuation_transfer_of_variable_family : id ≤ G := prime_power_window_bounds_1 hG
  exact Function.monotone_iterate_of_id_le local_valuation_transfer_of_variable_family (show 2 ≤ 99 by norm_num) s

private lemma ne_zero_of_zpow_eq_nonzero {K : Type} [Field K] {a b : K} {w : ℤ} (hw : 0 < w) (h : a ^ w = b) (hb : b ≠ 0) :
    a ≠ 0 := by
  rintro rfl
  exact hb (h ▸ zero_zpow w hw.ne')

private lemma valuation_zpow_mono {K : Type} [Field K] (O : ValuationSubring K) {a c : K} {w : ℤ} (hw : 0 ≤ w)
    (h : O.valuation a ≤ O.valuation c) : O.valuation (a ^ w) ≤ O.valuation (c ^ w) := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hw
  simp only [zpow_natCast, map_pow]
  exact pow_le_pow_left' h k

namespace System
variable (Q : System) {n : ℕ} (X : Mie_100 n)

private lemma exists_bounded_weighted_roots {Γ : Type} [LinearOrder Γ] (v : X.K → Γ) (s : ℕ) (z : Fin Q.r × (Fin Q.N → X.K))
    (hw : ∀ p ∈ Q.scaled_ball_mean_le_integral, 0 < Q.wt p) (eva_108 : ∃ p ∈ Q.scaled_ball_mean_le_integral, z.2 p ≠ 0)
    (scaled_root_bound : ∀ p ∈ Q.scaled_ball_mean_le_integral, ∃ a, Alg_102 s X.τ a ∧ a ^ Q.wt p = z.2 p) :
    ∃ m : X.K, m ≠ 0 ∧ Alg_102 s X.τ m ∧ (∃ p ∈ Q.scaled_ball_mean_le_integral, m ^ Q.wt p = z.2 p) ∧
      ∀ p ∈ Q.scaled_ball_mean_le_integral, z.2 p = 0 ∨ ∃ a', Alg_102 s X.τ a' ∧ a' ^ Q.wt p = z.2 p ∧ v a' ≤ v m := by
  classical
  choose! definable_coordinate_bounds exists_log_height_bound_of_monic using scaled_root_bound
  set S := Q.scaled_ball_mean_le_integral.filter fun p => z.2 p ≠ 0
  have h_loc_22759 : S.Nonempty := by
    obtain ⟨p, hp, hz⟩ := eva_108
    exact ⟨p, Finset.mem_filter.2 ⟨hp, hz⟩⟩
  obtain ⟨p₁, hp₁, hmax⟩ := S.exists_max_image (fun p => v (definable_coordinate_bounds p)) h_loc_22759
  obtain ⟨h_arg_7987, h_arg_13695⟩ := Finset.mem_filter.1 hp₁
  refine ⟨definable_coordinate_bounds p₁, ne_zero_of_zpow_eq_nonzero (hw p₁ h_arg_7987) (exists_log_height_bound_of_monic p₁ h_arg_7987).2 h_arg_13695, (exists_log_height_bound_of_monic p₁ h_arg_7987).1,
    ⟨p₁, h_arg_7987, (exists_log_height_bound_of_monic p₁ h_arg_7987).2⟩, fun p hp => ?_⟩
  by_cases hz : z.2 p = 0
  · exact Or.inl hz
  · exact Or.inr ⟨definable_coordinate_bounds p, (exists_log_height_bound_of_monic p hp).1, (exists_log_height_bound_of_monic p hp).2, hmax p (Finset.mem_filter.2 ⟨hp, hz⟩)⟩

end System

theorem finite_valuation_polynomial_bound_1 : polynomial_uniformity_condition_3 := by
  classical
  intro G G' h_le_8207 h_loc_2020 s n Q X x Γ _ v hQ hR
  obtain ⟨_, h_arg_13967, ⟨h_loc_11712, -, hcard, -, -⟩, h_loc_17562⟩ := hR
  have hw : ∀ p ∈ Q.scaled_ball_mean_le_integral, 0 < Q.wt p := hQ.weights.2.2
  have h_loc_7363 := hQ.point X.K x h_loc_11712
  have hM : ∀ z ∈ Q.filtered_piece_le_homogeneous_image x, ∃ m : X.K, m ≠ 0 ∧ Alg_102 s X.τ m ∧ (∃ p ∈ Q.scaled_ball_mean_le_integral, m ^ Q.wt p = z.2 p) ∧
      ∀ p ∈ Q.scaled_ball_mean_le_integral, z.2 p = 0 ∨ ∃ a', Alg_102 s X.τ a' ∧ a' ^ Q.wt p = z.2 p ∧ v a' ≤ v m :=
    fun z hz => Q.exists_bounded_weighted_roots X v s z hw (h_loc_7363.2.2.1 z hz) (h_loc_17562 z hz).2
  choose! M h_loc_24394 h_loc_4604 h_arg_429 h_loc_1444 using hM
  have hfin : (Q.filtered_piece_le_homogeneous_image x).Finite := Set.finite_of_encard_le_coe hcard
  set T := hfin.toFinset
  have h_ne_zero_192 : T.Nonempty := ⟨(Q.base, x), hfin.mem_toFinset.2 h_loc_7363.1⟩
  obtain ⟨z₀, h_arg_3250, stable_subspace_of_commuting_span⟩ := T.exists_min_image (fun z => v (M z)) h_ne_zero_192
  have hz₀ : z₀ ∈ Q.filtered_piece_le_homogeneous_image x := hfin.mem_toFinset.1 h_arg_3250
  have hTcard : T.card ≤ s := by
    have := hfin.encard_eq_coe_toFinset_card ▸ hcard
    exact_mod_cast this
  let c : Fin T.card → X.K := fun i => M (T.equivFin.symm i).1
  have hme_104 : ∀ i, (T.equivFin.symm i).1 ∈ Q.filtered_piece_le_homogeneous_image x := fun i => hfin.mem_toFinset.1 (T.equivFin.symm i).2
  let E : FinitelyIndexedField := { K := X.K, τ := Fin n, y := X.τ, indep := h_arg_13967.1 }
  have h_le_5658 : G (G s) ≤ G' s := (double_apply_le_iterate_1 h_le_8207.1 s).trans (h_le_8207.2 s)
  have hsG : s ≤ G' s := (prime_power_window_bounds_1 h_le_8207.1 s).trans ((prime_power_window_bounds_1 h_le_8207.1 (G s)).trans h_le_5658)
  refine ⟨M z₀, T.card, c, h_loc_24394 z₀ hz₀, h_loc_4604 z₀ hz₀, ⟨hTcard, fun i => h_loc_4604 _ (hme_104 i)⟩,
    ⟨hTcard.trans hsG, fun i => ?_⟩, fun i => ⟨h_loc_24394 _ (hme_104 i), stable_subspace_of_commuting_span _ (T.equivFin.symm i).2⟩, ?_,
    z₀, hz₀, h_loc_1444 z₀ hz₀⟩
  ·
    have log_height_add_le_of_finrank_le := h_loc_2020.1 E
    have hinv : Alg_102 (G s) X.τ (c i)⁻¹ := (log_height_add_le_of_finrank_le s (c i) (c i) (h_loc_4604 _ (hme_104 i)) (h_loc_4604 _ (hme_104 i))).2.2.2.1
    have ha : Alg_102 (G s) X.τ (M z₀) := alg_111 (prime_power_window_bounds_1 h_le_8207.1 s) (h_loc_4604 z₀ hz₀)
    have hmul := (log_height_add_le_of_finrank_le (G s) (M z₀) (c i)⁻¹ ha hinv).2.1
    show Alg_102 (G' s) X.τ (M z₀ / c i)
    rw [div_eq_mul_inv]
    exact alg_111 h_le_5658 hmul
  ·
    intro O hO z hz
    obtain ⟨p, hp, hpz⟩ := h_arg_429 z hz
    refine ⟨p, hp, ?_⟩
    set i := T.equivFin ⟨z, hfin.mem_toFinset.2 hz⟩
    have hci : c i = M z := by simp [c, i]
    have hq : O.valuation (M z₀ / M z) ≤ 1 := hci ▸ O.valuation_le_one ⟨M z₀ / c i, hO.2 i⟩
    have h_loc_5860 : O.valuation (M z) ≠ 0 := by simpa using h_loc_24394 z hz
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 h_loc_5860)] at hq
    rw [← hpz]
    exact valuation_zpow_mono O (hw p hp).le hq

end w_arith.PolynomialLinearAlgebra_1.Cone
