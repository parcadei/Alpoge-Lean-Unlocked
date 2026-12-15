import P.ResidueBasisLifts_M39371
import P.Place_M37035

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Cone
open MvPolynomial NumberField Height Module Real w_arith.V.EffectiveForm_1 residue_model_polynomial_vector_condition DenseRationalPlaceSystem

private lemma effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private lemma alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, effective_form_bound_mono h hb, he⟩

private lemma invariant_siegel_family_mono_2 {n r : ℕ} {X : Mie_100 n} {e : Fin r → X.K} {s s' : ℕ} (h : s ≤ s') (he : X.Inv_100 s e) :
    X.Inv_100 s' e :=
  ⟨he.1.trans h, fun i => alg_111 h (he.2 i)⟩

private lemma system_condition_mono {K : Type} [Field K] [CharZero K] {n : ℕ} {z : Fin n → K} {g g' : ℕ} (h : g ≤ g')
    (hz : polynomial_direction_condition_1 g z) : polynomial_direction_condition_1 g' z := by
  obtain ⟨hi, hn, k, hk, w, hw, hg⟩ := hz
  exact ⟨hi, hn.trans h, k, hk.trans h, w, fun l => alg_111 h (hw l), hg⟩

private lemma polynomial_size_bounds_mono_2 {Q : System} {s s' : ℕ} (h : s ≤ s') (hQ : Q.Pol_100 s) : Q.Pol_100 s' :=
  ⟨hQ.1.trans h, fun i => ⟨effective_form_bound_mono h (hQ.2 i).1,
    fun S => ⟨effective_form_bound_mono h ((hQ.2 i).2 S).1, effective_form_bound_mono h ((hQ.2 i).2 S).2⟩⟩⟩

private lemma arithmetic_scale_of_bound_le {Q : System} {n : ℕ} {X : Mie_100 n} {x : Fin Q.N → X.K} {s s' : ℕ} (h : s ≤ s')
    (hx : Q.ArithmeticScaleConditions X s x) : Q.ArithmeticScaleConditions X s' x := by
  obtain ⟨hQ, commuting_matrix_polynomial_relation, ⟨h1, h2, h3, h4, h5⟩, hz⟩ := hx
  refine ⟨polynomial_size_bounds_mono_2 h hQ, system_condition_mono h commuting_matrix_polynomial_relation, ⟨h1, h2, h3.trans (by exact_mod_cast h), h4, h5⟩, fun w hw => ?_⟩
  obtain ⟨hf, hd⟩ := hz w hw
  exact ⟨invariant_siegel_family_mono_2 h hf, fun p hp => (hd p hp).imp fun a ha => ⟨alg_111 h ha.1, ha.2⟩⟩

private lemma weighted_frame_polynomials_antitone {Q : System} {n : ℕ} {X : Mie_100 n} {x : Fin Q.N → X.K} {s s' m j L : ℕ} {f : X.K}
    (h : s' ≤ s) (hf : Q.Wei_100 X x s m j L f) : Q.Wei_100 X x s' m j L f := by
  intro p a ha hp is_unit_of_invertible_change
  obtain ⟨h1, h2⟩ := hf p a ha hp (alg_111 h is_unit_of_invertible_change)
  exact ⟨fun r t ht hb => h1 r t (invariant_siegel_family_mono_2 h ht) hb, h2⟩

private lemma differential_coordinates_mono {n : ℕ} {X : Mie_100 n} {E : Type} [Field E] {z : AbsoluteValueExtensionPoint X.K E} {e e' : ℕ} (h : e' ≤ e)
    (hz : X.DifferentialCoordinateSystem z e) : X.DifferentialCoordinateSystem z e' :=
  fun f hf => hz f (alg_111 h hf)

private lemma over_mono {n : ℕ} {X : Mie_100 n} {F E : Type} [Field F] [Field E] [Algebra F E] {z : AbsoluteValueExtensionPoint X.K E}
    {s s' : ℕ} (h : s ≤ s') (hz : X.Over z F s) : X.Over z F s' := by
  obtain ⟨hn, wed_100, r, w, hw, hg, ha⟩ := hz
  exact ⟨hn.trans h, wed_100, r, w, invariant_siegel_family_mono_2 h hw, hg, ha⟩

private lemma three_mul_add_one_le_window_1 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : 3 * b + 1 ≤ G b := by
  have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have := hG.2 b
  nlinarith

private lemma polynomial_cost_le_iterate {G G' : ℕ → ℕ} (hG : Lift G G') {s s₁ k : ℕ} (hs₁ : s₁ ≤ G s) (hk : k ≤ G (s₁ + 1)) :
    G (s₁ + k + G (s₁ + 1)) ≤ G (G (s₁ + k + G (s₁ + 1))) ∧ G (G (s₁ + k + G (s₁ + 1))) ≤ G' s := by
  have hmono := hG.1.1
  have hle := three_mul_add_one_le_window_1 hG.1
  refine ⟨by have := hle (G (s₁ + k + G (s₁ + 1))); omega, ?_⟩
  have h1 : s₁ + 1 ≤ G (G s) := by have := hle (G s); omega
  have h2 : G (s₁ + 1) ≤ G (G (G s)) := hmono h1
  have h3 : G s ≤ G (G (G s)) := by have := hle (G s); have := hle (G (G s)); omega
  have h4 : s₁ + k + G (s₁ + 1) ≤ G (G (G (G s))) := by have := hle (G (G (G s))); omega
  have h5 : G (G (s₁ + k + G (s₁ + 1))) ≤ G (G (G (G (G (G s))))) := hmono (hmono h4)
  have abv_100 : G^[6] s ≤ G^[99] s := by
    have local_valuation_transfer_of_variable_family : id ≤ G := fun b => by have := hle b; simp only [id]; omega
    have := Function.id_le_iterate_of_id_le local_valuation_transfer_of_variable_family 93 (G^[6] s)
    rw [id, ← Function.iterate_add_apply] at this
    exact this
  exact h5.trans (abv_100.trans (hG.2 s))


private lemma AbsoluteValueExtensionPoint.val_eq_hom_of_mem {K F : Type} [Field K] [Field F] {z : AbsoluteValueExtensionPoint K F} {y : K} (h : y ∈ z.A) :
    z.val y = z.φ ⟨y, h⟩ := by
  simp [AbsoluteValueExtensionPoint.val, h]

private lemma AbsoluteValueExtensionPoint.residue_congr_mul {K F : Type} [Field K] [Field F] {z : AbsoluteValueExtensionPoint K F} {y y' : K} (h : y ∈ z.A)
    (h' : y' ∈ z.A) : z.val (y * y') = z.val y * z.val y' := by
  rw [AbsoluteValueExtensionPoint.val_eq_hom_of_mem (z.A.mul_mem h h'), AbsoluteValueExtensionPoint.val_eq_hom_of_mem h, AbsoluteValueExtensionPoint.val_eq_hom_of_mem h', ← map_mul]
  rfl

private lemma AbsoluteValueExtensionPoint.valuation_bound_of_curve_expansion {K F : Type} [Field K] [Field F] {z : AbsoluteValueExtensionPoint K F} {y : K} (h : y ∈ z.A) (k : ℕ) :
    z.val (y ^ k) = z.val y ^ k := by
  rw [AbsoluteValueExtensionPoint.val_eq_hom_of_mem (z.A.pow_mem h k), AbsoluteValueExtensionPoint.val_eq_hom_of_mem h, ← map_pow]
  rfl

private lemma AbsoluteValueExtensionPoint.val_100 {K F : Type} [Field K] [Field F] (z : AbsoluteValueExtensionPoint K F) : z.val 1 = 1 := by
  rw [AbsoluteValueExtensionPoint.val_eq_hom_of_mem z.A.one_mem, ← map_one z.φ]
  rfl

private lemma AbsoluteValueExtensionPoint.place_val_zero {K F : Type} [Field K] [Field F] (z : AbsoluteValueExtensionPoint K F) : z.val 0 = 0 := by
  rw [AbsoluteValueExtensionPoint.val_eq_hom_of_mem z.A.zero_mem, ← map_zero z.φ]
  rfl

private lemma System.pow_mem_witt_evaluation_submodule {Q : System} {K F : Type} [Field K] [Field F] {z : AbsoluteValueExtensionPoint K F} {x : Fin Q.N → K}
    {p : Fin Q.N} (h : x p ∈ z.A) : Q.pow x p ∈ z.A := by
  unfold System.pow
  split_ifs
  · exact z.A.pow_mem h _
  · exact z.A.zero_mem

private lemma System.valuation_bound_of_curve_expansion {Q : System} {K F : Type} [Field K] [Field F] {z : AbsoluteValueExtensionPoint K F} {x : Fin Q.N → K}
    {p : Fin Q.N} (h : x p ∈ z.A) : z.val (Q.pow x p) = Q.pow (z.val ∘ x) p := by
  unfold System.pow
  split_ifs
  · exact AbsoluteValueExtensionPoint.valuation_bound_of_curve_expansion h _
  · exact AbsoluteValueExtensionPoint.place_val_zero z

private lemma Place_1.norm_pow_eq_norm_combine (hPL : AbsoluteValueExtensionLaws) {E : Type} [Field E] [NumberField E] (w : Place_1 E) (y : E) (k : ℕ) :
    w.norm (y ^ k) = w.norm y ^ k := by
  induction k with
  | zero =>
    have h₁ : w.norm 1 = w.norm 1 * w.norm 1 := by simpa using ((hPL E).1 w 1 1).1
    have h₂ : w.norm 1 ≠ 0 := fun h => one_ne_zero ((((hPL E).1 w 1 1).2.2.2.1).1 h)
    rw [pow_zero, pow_zero]
    exact mul_left_cancel₀ h₂ (by rw [mul_one, ← h₁])
  | succ k ih => rw [pow_succ, ((hPL E).1 w _ _).1, ih, pow_succ]

private lemma abs_eq_one_of_dvd (hPL : AbsoluteValueExtensionLaws) {E : Type} [Field E] [NumberField E] (v : FinitePlace E)
    {W N : ℕ} (hW : 0 < W) (h_loc_14161 : W ∣ N) (hN : v (N : E) = 1) : v (W : E) = 1 := by
  obtain ⟨c, rfl⟩ := h_loc_14161
  have house_zero_2 : ∀ y : E, v y = 0 ↔ y = 0 := fun y => ((hPL E).1 (Sum.inr v) y 0).2.2.2.1
  have hc : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · subst h
      rw [mul_zero, Nat.cast_zero, (house_zero_2 0).2 rfl] at hN
      exact absurd hN zero_ne_one
    · exact h
  have h_loc_23921 := (hPL E).2.1 (Sum.inr v) ⟨W, hW⟩ ⟨c, hc⟩
  have hc1 := ((hPL E).2.1 (Sum.inr v) ⟨c, hc⟩ ⟨c, hc⟩).1
  have hb : Place_1.bound (Sum.inr v : Place_1 E) (⟨W, hW⟩ * ⟨c, hc⟩) = 1 := by
    have he : (((⟨W, hW⟩ * ⟨c, hc⟩ : ℕ+) : ℕ) : E) = ((W * c : ℕ) : E) := rfl
    simp only [Place_1.bound, Place_1.norm]
    rw [he, hN, inv_one, max_self]
  rw [h_loc_23921.2.1] at hb
  have polynomial_condition_6 : Place_1.bound (Sum.inr v : Place_1 E) ⟨W, hW⟩ = 1 := by nlinarith [h_loc_23921.1]
  simp only [Place_1.bound, Place_1.norm, PNat.mk_coe] at polynomial_condition_6
  have hpos : 0 < v (W : E) := lt_of_le_of_ne (((hPL E).1 (Sum.inr v) (W : E) 0).2.2.1)
    (fun h => (Nat.cast_ne_zero.2 hW.ne') ((house_zero_2 _).1 h.symm))
  have h₁ : v (W : E) ≤ 1 := (le_max_left _ _).trans polynomial_condition_6.le
  have h₂ : (v (W : E))⁻¹ ≤ 1 := (le_max_right _ _).trans polynomial_condition_6.le
  exact le_antisymm h₁ ((inv_le_one₀ hpos).1 h₂)

private lemma sum_log_block_bounds_le (hPL : AbsoluteValueExtensionLaws) {E : Type} [Field E] [NumberField E] {k : ℕ} (P A : Place_1 E → E) (φ : E)
    (h : Fin (k + 1) → E) (T : Set (Place_1 E)) (L j : ℕ) (c : ℝ) (hT : T.Finite) (hP : ∀ w, P w ≠ 0)
    (hA : ∀ w, A w ≠ 0) (hφ : φ ≠ 0) (hh : h 0 = 1) (hle : ∀ (w : Place_1 E) i, w.norm (h i) ≤ w.norm (P w))
    (hout : ∀ w ∉ T, w.norm (P w) = 1 ∧ w.norm (A w) = 1) (hL : 1 ≤ L)
    (hV : ∑ᶠ w : Place_1 E, log (w.norm (P w ^ L * A w ^ j * φ)) ≤ c + logHeight h) :
    j * (∑ v : InfinitePlace E, v.mult * log (v (A (.inl v))) + ∑ᶠ v : FinitePlace E, log (v (A (.inr v)))) ≤ c := by
  have h_loc_8980 := hPL E
  have hmul : ∀ (w : Place_1 E) (x y : E), w.norm (x * y) = w.norm x * w.norm y := fun w x y => (h_loc_8980.1 w x y).1
  have hpos : ∀ (w : Place_1 E) (x : E), x ≠ 0 → 0 < w.norm x := fun w x hx =>
    lt_of_le_of_ne (h_loc_8980.1 w x x).2.2.1 (fun h' => hx ((h_loc_8980.1 w x x).2.2.2.1.1 h'.symm))
  have bounded_field_representation_one : ∀ w : Place_1 E, w.norm 1 = 1 := by
    intro w
    have h₁ := (h_loc_8980.1 w 1 1).1
    rw [one_mul] at h₁
    exact (mul_left_cancel₀ (hpos w 1 one_ne_zero).ne' (by rw [mul_one]; exact h₁)).symm
  have hsplit : ∀ w : Place_1 E, log (w.norm (P w ^ L * A w ^ j * φ)) =
      L * log (w.norm (P w)) + j * log (w.norm (A w)) + log (w.norm φ) := by
    intro w
    have h₁ := hpos w _ (hP w)
    have h₂ := hpos w _ (hA w)
    have h₃ := hpos w _ hφ
    rw [hmul, hmul, Place_1.norm_pow_eq_norm_combine hPL, Place_1.norm_pow_eq_norm_combine hPL, Real.log_mul (by positivity) h₃.ne',
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have h_loc_1514 : (Function.support fun w : Place_1 E => log (w.norm (P w))) ⊆ T := by
    intro w hw
    by_contra h_mem_1890
    exact hw (by simp [(hout w h_mem_1890).1])
  have h_loc_10277 : (Function.support fun w : Place_1 E => log (w.norm (A w))) ⊆ T := by
    intro w hw
    by_contra h_mem_1890
    exact hw (by simp [(hout w h_mem_1890).2])
  have he : (Function.support fun w : Place_1 E => log (w.norm φ)).Finite := by
    refine ((h_loc_8980.2.2.1 φ hφ).1).subset fun w hw => ?_
    intro h₁
    exact hw (by simp [h₁])
  have hg : (Function.support fun w : Place_1 E => log (w.norm (P w))).Finite := hT.subset h_loc_1514
  have ha : (Function.support fun w : Place_1 E => log (w.norm (A w))).Finite := hT.subset h_loc_10277
  have h0 : h ≠ 0 := fun h₀ => by
    have := congrFun h₀ 0
    rw [hh] at this
    exact one_ne_zero this
  have hH : logHeight h = ∑ᶠ w : Place_1 E, log (⨆ i, w.norm (h i)) := h_loc_8980.2.2.2.2 (Fin (k + 1)) h h0
  have hbdd : ∀ w : Place_1 E, BddAbove (Set.range fun i => w.norm (h i)) := fun w => (Set.finite_range _).bddAbove
  have h_loc_4243 : ∀ w : Place_1 E, 1 ≤ ⨆ i, w.norm (h i) := fun w => by
    have := le_ciSup (hbdd w) 0
    rwa [hh, bounded_field_representation_one] at this
  have h_loc_19813 : ∀ w : Place_1 E, log (⨆ i, w.norm (h i)) ≤ log (w.norm (P w)) := fun w =>
    Real.log_le_log (by linarith [h_loc_4243 w]) (ciSup_le fun i => hle w i)
  have h_ne_zero_173 : ∀ w : Place_1 E, 0 ≤ log (⨆ i, w.norm (h i)) := fun w => Real.log_nonneg (h_loc_4243 w)
  have hg0 : ∀ w : Place_1 E, 0 ≤ log (w.norm (P w)) := fun w => (h_ne_zero_173 w).trans (h_loc_19813 w)
  have hHs : (Function.support fun w : Place_1 E => log (⨆ i, w.norm (h i))).Finite := by
    refine hg.subset fun w hw => ?_
    intro h₁
    exact hw (le_antisymm ((h_loc_19813 w).trans_eq h₁) (h_ne_zero_173 w))
  have h_loc_12861 : ∑ᶠ w : Place_1 E, log (⨆ i, w.norm (h i)) ≤ ∑ᶠ w : Place_1 E, log (w.norm (P w)) :=
    finsum_le_finsum hHs hg h_loc_19813
  have h_le_7824 : 0 ≤ ∑ᶠ w : Place_1 E, log (w.norm (P w)) := finsum_nonneg hg0
  have he0 : ∑ᶠ w : Place_1 E, log (w.norm φ) = 0 := (h_loc_8980.2.2.1 φ hφ).2
  have eval2_smul_of_is_homogeneous : ∀ (r : ℝ) (u : Place_1 E → ℝ), u.support.Finite → (Function.support fun w => r * u w).Finite :=
    fun r u hu => hu.subset (Function.support_mul_subset_right (fun _ => r) u)
  simp_rw [hsplit] at hV
  rw [finsum_add_distrib (((eval2_smul_of_is_homogeneous _ _ hg).union (eval2_smul_of_is_homogeneous _ _ ha)).subset (Function.support_add _ _)) he,
    finsum_add_distrib (eval2_smul_of_is_homogeneous _ _ hg) (eval2_smul_of_is_homogeneous _ _ ha),
    ← mul_finsum, ← mul_finsum, he0, hH] at hV
  have h_loc_21703 : ∑ᶠ w : Place_1 E, log (w.norm (P w)) ≤ L * ∑ᶠ w : Place_1 E, log (w.norm (P w)) := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL
    nlinarith
  have hsum : ∑ᶠ w : Place_1 E, log (w.norm (A w)) =
      ∑ v : InfinitePlace E, v.mult * log (v (A (.inl v))) + ∑ᶠ v : FinitePlace E, log (v (A (.inr v))) := by
    rw [← finsum_mem_univ, ← Set.range_inl_union_range_inr,
      finsum_mem_union' Set.isCompl_range_inl_range_inr.disjoint (ha.subset Set.inter_subset_right)
        (ha.subset Set.inter_subset_right), finsum_mem_range Sum.inl_injective, finsum_mem_range Sum.inr_injective,
      finsum_eq_sum_of_fintype]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    show log (v (A (.inl v)) ^ v.mult) = _
    rw [Real.log_pow]
  rw [← hsum]
  linarith

private lemma slope_le_of_mul_le {s t m j : ℕ} {d K C C' σ : ℝ} (polynomial_criterion_of_level_bounds : s + 1 ≤ t) (h_le_2117 : t * m ≤ (t + 1) * j) (hj : 0 < j)
    (hd : 1 ≤ d) (hK : 0 ≤ K) (hC : C ≤ C') (hC' : 0 ≤ C') (h : j * σ ≤ m * (d * K) + C) :
    σ ≤ d * ((1 + 1 / (s + 1)) * K + C') := by
  have log_height_nat_cast_le_finrank_mul : (s + 1) * m ≤ (s + 2) * j := by
    by_contra hc
    push Not at hc
    have h1 : (s + 1) * (t * m) ≤ (s + 1) * ((t + 1) * j) := Nat.mul_le_mul_left _ h_le_2117
    nlinarith
  have hs : (0 : ℝ) < s + 1 := by positivity
  have h_loc_17545 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hm : (m : ℝ) ≤ j * (1 + 1 / (s + 1)) := by
    have : ((s : ℝ) + 1) * m ≤ (s + 2) * j := by exact_mod_cast log_height_nat_cast_le_finrank_mul
    have e : (j : ℝ) * (1 + 1 / (s + 1)) = j * (s + 2) / (s + 1) := by field_simp; ring
    rw [e, le_div_iff₀ hs]
    linarith
  have h_loc_1026 : 0 ≤ d * K := mul_nonneg (by linarith) hK
  have h2 : (j : ℝ) * σ ≤ j * ((1 + 1 / (s + 1)) * (d * K) + C') := by
    have := mul_le_mul_of_nonneg_right hm h_loc_1026
    nlinarith
  have h3 : σ ≤ (1 + 1 / (s + 1)) * (d * K) + C' := le_of_mul_le_mul_left h2 (by linarith)
  nlinarith

theorem arithmetic_polynomial_bound_17 : arithmetic_polynomial_condition_67 := by
  classical
  intro hPL h_loc_14536 G G' h_le_8207 h_arg_9843 h_arg_5218 h_subset_62 h_loc_3106 h_loc_20694 h_mem_2400 s n Q X F E _ _ _ _ _ _ z x S hQ hQF hR h_loc_24236 exists_weighted_homogeneous_monic_relation
    h_loc_8050 hS h_loc_17562 hlo_168
  have hR₀ := hR
  obtain ⟨hQs, commuting_matrix_polynomial_relation, ⟨exists_ad_nilpotent_eigenvector_of_row_pairings, -, -, ⟨p₀, h_arg_614, h_ne_zero_357⟩, hτ⟩, hfm⟩ := hR
  obtain ⟨s₁, hss₁, h_arg_14297, h_loc_6968⟩ := h_loc_20694 s
  obtain ⟨m, j, L, f, hm, hj, hL, h_arg_7448, h_loc_23441, eq_zero_of_rat_mul_integral, h_loc_10954, h_loc_2874⟩ :=
    h_loc_3106 (s₁ + 1) n Q X x hQ hQF (arithmetic_scale_of_bound_le (by omega) hR₀)
  have h_loc_22198 : Q.Wei_100 X x s₁ m j L f := weighted_frame_polynomials_antitone (by omega) h_loc_2874
  obtain ⟨s₂, hs₂⟩ : ∃ s₂, s₂ = s₁ + (j + L) + G (s₁ + 1) := ⟨_, rfl⟩
  obtain ⟨h_le_3453, h_arg_89⟩ := polynomial_cost_le_iterate h_le_8207 h_arg_14297 (k := j + L) (by omega)
  rw [← hs₂] at h_le_3453 h_arg_89
  have h_le_8810 : s₂ ≤ G s₂ := by have := three_mul_add_one_le_window_1 h_le_8207.1 s₂; omega
  have h_loc_20646 : X.DifferentialCoordinateSystem z (G s₂) := differential_coordinates_mono (h_le_3453.trans h_arg_89) h_loc_8050
  have h_loc_8272 : X.DifferentialCoordinateSystem z (G (G s₂)) := differential_coordinates_mono h_arg_89 h_loc_8050
  have h_le_8659 : s ≤ s₂ := by omega
  have hn : n ≤ s := commuting_matrix_polynomial_relation.2.1
  have hW : Q.W ≤ s := by have := hQs.1; omega
  have h_ne_zero_699 : 0 < Q.W := hQ.weights.1
  have hbase : (Q.base, x) ∈ Q.filtered_piece_le_homogeneous_image x := (hQ.point X.K x exists_ad_nilpotent_eigenvector_of_row_pairings).1
  have hxs : ∀ p, Alg_102 s X.τ (x p) := fun p => (hfm _ hbase).1.2 p
  have hfs₂ : Alg_102 s₂ X.τ f := alg_111 (by omega) h_loc_10954
  have h_iff_13 : ∀ y, Alg_102 s₂ X.τ y → y ∈ z.A := fun y hy => h_loc_20646 y (alg_111 h_le_8810 hy)
  have hxA : ∀ p, x p ∈ z.A := fun p => h_iff_13 _ (alg_111 h_le_8659 (hxs p))
  have h_loc_3417 : ∀ y, y ≠ 0 → Alg_102 s₂ X.τ y → z.val y ≠ 0 :=
    fun y hy uniform_points_of_torsion_orbit_sum => ((h_subset_62 s₂ n X E z (by omega) h_loc_20646).2.1 y hy uniform_points_of_torsion_orbit_sum).1
  have h_loc_4964 : Q.pow x p₀ = 1 := by simp [System.pow, h_arg_614, h_ne_zero_357]
  have h_ne_zero_579 : ∀ p, Q.pow x p ≠ 0 → z.val (Q.pow x p) ≠ 0 := by
    intro p hp
    rw [System.valuation_bound_of_curve_expansion (hxA p)]
    unfold System.pow at hp ⊢
    split_ifs at hp ⊢
    · rcases eq_or_ne (x p) 0 with h0 | h0
      · rw [h0] at hp
        rw [Function.comp_apply, h0, AbsoluteValueExtensionPoint.place_val_zero]
        have hk : Q.W / (Q.wt p).toNat = 0 := by
          by_contra hk
          exact hp (zero_pow hk)
        rw [hk, pow_zero]
        exact one_ne_zero
      · exact pow_ne_zero _ (h_loc_3417 _ h0 (alg_111 h_le_8659 (hxs p)))
    · exact absurd rfl hp
  have h_loc_12976 : ∀ w : Place_1 E, w.norm 0 = 0 := fun w => ((hPL E).1 w 0 0).2.2.2.1.2 rfl
  have h_mem_2091 : ∀ w : Place_1 E, ∃ p, Q.pow x p ≠ 0 ∧
      ∀ p', w.norm (z.val (Q.pow x p')) ≤ w.norm (z.val (Q.pow x p)) := by
    intro w
    obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun p => Q.pow x p ≠ 0)
      (fun p => w.norm (z.val (Q.pow x p))) ⟨p₀, by simp [h_loc_4964]⟩
    refine ⟨p, (Finset.mem_filter.1 hp).2, fun p' => ?_⟩
    by_cases hp' : Q.pow x p' = 0
    · rw [hp', AbsoluteValueExtensionPoint.place_val_zero, h_loc_12976]
      exact ((hPL E).1 w _ 0).2.2.1
    · exact hmax p' (by simp [hp'])
  choose p hp0 h_loc_6878 using h_mem_2091
  obtain ⟨N, h_loc_4293, h_arg_2201⟩ := h_mem_2400 (G s₂)
  have h_loc_14161 : Q.W ∣ N := (Nat.dvd_factorial h_ne_zero_699 (hW.trans (h_le_8659.trans h_le_8810))).trans h_loc_4293
  have h_loc_9486 := fun q (hq : Q.pow x q ≠ 0) => h_loc_6968 s₂ n m j L Q X F E z x f q hQ hR₀ h_loc_22198 (by omega) eq_zero_of_rat_mul_integral hfs₂
    h_loc_20646 h_loc_17562 hq
  have hinf : ∀ v : InfinitePlace E, ∃ a, Alg_102 s X.τ a ∧ Q.UniformSectionFrameBounds (z.val ∘ x) v.1 (z.val a) ∧
      X.EtaleSolution X.valuation_subring_derivation_condition z.val (.inl v) (G s₂) m (Q.pow x (p (.inl v)) ^ L * a ^ j * f) :=
    fun v => (h_loc_9486 (p (.inl v)) (hp0 _)).1 v
  have hfin : ∀ v : FinitePlace E, ∃ a, Alg_102 s X.τ a ∧ Q.UniformSectionFrameBounds (z.val ∘ x) v.1 (z.val a) ∧
      ((v ∈ exists_field_extension_of_integral E S ∨ v (N : E) ≠ 1) →
        X.EtaleSolution X.valuation_subring_derivation_condition z.val (.inr v) (G s₂) m (Q.pow x (p (.inr v)) ^ L * a ^ j * f)) ∧
      (v ∉ exists_field_extension_of_integral E S → v (N : E) = 1 → X.local_vojta_condition z F v (G s₂) m (Q.pow x (p (.inr v)) ^ L * a ^ j * f)) := by
    intro v
    obtain ⟨exh_100, hreg⟩ := (h_loc_9486 (p (.inr v)) (hp0 _)).2 v
    by_cases wed_100 : v ∉ exists_field_extension_of_integral E S ∧ v (N : E) = 1
    · obtain ⟨a, ha, hab, ball_subset_of_local_bounds⟩ := hreg (hlo_168 v wed_100.1 (abs_eq_one_of_dvd hPL v h_ne_zero_699 h_loc_14161 wed_100.2))
      exact ⟨a, ha, hab, fun h => h.elim (fun h' => absurd h' wed_100.1) (fun h' => absurd wed_100.2 h'),
        fun _ _ => ball_subset_of_local_bounds⟩
    · obtain ⟨a, ha, hab, dependent_of_height_axioms⟩ := exh_100
      exact ⟨a, ha, hab, fun _ => dependent_of_height_axioms, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ wed_100⟩
  choose definable_formula_forall_of_reindex h_arg_8802 h_arg_10446 h_arg_7328 using hinf
  choose prepend_two_weights h_arg_5065 h_arg_7800 h_arg_8151 h_arg_4388 using hfin
  let a : Place_1 E → X.K := Sum.elim definable_formula_forall_of_reindex prepend_two_weights
  have haS : ∀ w, Alg_102 s X.τ (a w) := fun w => by cases w <;> simp [a, h_arg_8802, h_arg_5065]
  have ha0 : ∀ w, z.val (a w) ≠ 0 := fun w => by
    cases w with
    | inl v => exact (h_arg_10446 v).1
    | inr v => exact (h_arg_7800 v).1
  have h_le_6884 : ∀ w, a w ∈ z.A := fun w => h_iff_13 _ (alg_111 h_le_8659 (haS w))
  let C : Set X.K := {y | y ≠ 0 ∧ Alg_102 s₂ X.τ y}
  let B : FinitelyIndexedField := { K := X.K, τ := Fin n, y := X.τ, indep := X.basis.1 }
  have hC : C.Finite := ((h_arg_5218 B s₂ (by simp [B]; omega)).1).subset fun y hy => hy.2
  let T : Set (Place_1 E) := ⋃ y ∈ C, {w : Place_1 E | w.norm (z.val y) ≠ 1}
  have hT : T.Finite := hC.biUnion fun y hy => ((hPL E).2.2.1 (z.val y) (h_loc_3417 y hy.1 hy.2)).1
  have hunit : ∀ w ∉ T, ∀ y, y ≠ 0 → Alg_102 s₂ X.τ y → w.norm (z.val y) = 1 := by
    intro w hw y hy uniform_points_of_torsion_orbit_sum
    by_contra h
    exact hw (Set.mem_biUnion (x := y) ⟨hy, uniform_points_of_torsion_orbit_sum⟩ h)
  have hout : ∀ w ∉ T, w.norm (z.val (Q.pow x (p w))) = 1 ∧ w.norm (z.val (a w)) = 1 := by
    intro w hw
    refine ⟨?_, hunit w hw _ (fun h => ha0 w (by rw [h, AbsoluteValueExtensionPoint.place_val_zero])) (alg_111 h_le_8659 (haS w))⟩
    have hq := hp0 w
    rw [System.valuation_bound_of_curve_expansion (hxA _)]
    unfold System.pow at hq ⊢
    split_ifs at hq ⊢
    · rw [Place_1.norm_pow_eq_norm_combine hPL]
      rcases eq_or_ne (x (p w)) 0 with h0 | h0
      · rw [h0] at hq
        rw [Function.comp_apply, h0, AbsoluteValueExtensionPoint.place_val_zero]
        have hk : Q.W / (Q.wt (p w)).toNat = 0 := by
          by_contra hk
          exact hq (zero_pow hk)
        rw [hk, pow_zero]
      · rw [Function.comp_apply, hunit w hw _ h0 (alg_111 h_le_8659 (hxs _)), one_pow]
    · exact absurd rfl hq
  have hfA : f ∈ z.A := h_iff_13 f hfs₂
  let b : Place_1 E → X.K := fun w => Q.pow x (p w) ^ L * a w ^ j * f
  have hb : ∀ w, z.val (b w) = z.val (Q.pow x (p w)) ^ L * z.val (a w) ^ j * z.val f := by
    intro w
    have h₁ := z.A.pow_mem (System.pow_mem_witt_evaluation_submodule (hxA (p w))) L
    have h₂ := z.A.pow_mem (h_le_6884 w) j
    rw [AbsoluteValueExtensionPoint.residue_congr_mul (z.A.mul_mem h₁ h₂) hfA, AbsoluteValueExtensionPoint.residue_congr_mul h₁ h₂, AbsoluteValueExtensionPoint.valuation_bound_of_curve_expansion (System.pow_mem_witt_evaluation_submodule (hxA (p w))),
      AbsoluteValueExtensionPoint.valuation_bound_of_curve_expansion (h_le_6884 w)]
  have h_finite_27 : {w : Place_1 E | w.norm (z.val (b w)) ≠ 1}.Finite := by
    refine hT.subset fun w hw => ?_
    by_contra h_mem_1890
    apply hw
    rw [hb w, ((hPL E).1 w _ _).1, ((hPL E).1 w _ _).1, Place_1.norm_pow_eq_norm_combine hPL, Place_1.norm_pow_eq_norm_combine hPL,
      (hout w h_mem_1890).1, (hout w h_mem_1890).2, hunit w h_mem_1890 f eq_zero_of_rat_mul_integral hfs₂]
    simp
  have hV := h_arg_2201 n m X F E z S b (over_mono (by omega) h_loc_24236) hm (by omega) (by omega) h_loc_8272 hS h_finite_27
    (fun v => h_arg_7328 v) (fun v => ⟨h_arg_8151 v, h_arg_4388 v⟩)
  simp_rw [hb] at hV
  unfold Mie_100.height_1 at hV
  have h_loc_9143 := sum_log_block_bounds_le hPL (fun w => z.val (Q.pow x (p w))) (fun w => z.val (a w)) (z.val f)
    (Fin.cons 1 (z.val ∘ X.τ)) T L j
    (m * (finrank F E * (finite_place_set_weight S + log |(discr F : ℝ)|)) + G (G s₂)) hT (fun w => h_ne_zero_579 _ (hp0 w)) ha0
    (h_loc_3417 f eq_zero_of_rat_mul_integral hfs₂) rfl (fun w i => by
      refine Fin.cases ?_ (fun l => ?_) i
      · rw [Fin.cons_zero, ← AbsoluteValueExtensionPoint.val_100 z, ← h_loc_4964]
        exact h_loc_6878 w p₀
      · obtain ⟨q, hq⟩ := hτ l
        rw [Fin.cons_succ, Function.comp_apply, ← hq]
        exact h_loc_6878 w q) hout hL (by linarith)
  refine ⟨fun v => z.val (definable_formula_forall_of_reindex v), fun v => z.val (prepend_two_weights v), h_arg_10446, h_arg_7800, ?_, ?_⟩
  · refine (hT.preimage Sum.inr_injective.injOn).subset fun v wed_100 => ?_
    by_contra h
    exact wed_100 (hout (.inr v) h).2
  · have hd : (1 : ℝ) ≤ finrank F E := by exact_mod_cast Module.finrank_pos
    have hK : 0 ≤ finite_place_set_weight S + log |(discr  F : ℝ)| := by
      refine add_nonneg (h_loc_14536.1 F S S).1 (Real.log_nonneg ?_)
      exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
    exact slope_le_of_mul_le (t := s₁ + 1) (by omega) h_loc_23441 hj hd hK (by exact_mod_cast h_arg_89) (Nat.cast_nonneg _) h_loc_9143

end w_arith.PolynomialLinearAlgebra_1.Cone
