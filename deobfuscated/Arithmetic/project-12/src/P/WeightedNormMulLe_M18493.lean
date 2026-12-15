module

public import P.FgAdjoinAndIsTranscendenceBasis_M02841

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open Fintype (card)
noncomputable section

section
variable {S A B J C C' : Type} [Fintype S] [Fintype A] [Fintype B] [Fintype J]

def differential_height_compatibility (c : S → C) (v : S → DifferentialHeightData) (n : A → C) (v' : A → DifferentialHeightData) : Prop :=
  ∀ k, ∑ s, algebraic_independent_of_adjoin_eq_top (c s = k) * v s = ∑ a, algebraic_independent_of_adjoin_eq_top (n a = k) * v' a

namespace differential_height_compatibility
variable {c : S → C} {v : S → DifferentialHeightData} {n : A → C} {v' : A → DifferentialHeightData}

private lemma sum_pair_weights_eq_difference (G : C → DifferentialHeightData) {T : Finset C} (hT : ∀ s, c s ∈ T) :
    ∑ s, G (c s) * v s = ∑ k ∈ T, G k * ∑ s, algebraic_independent_of_adjoin_eq_top (c s = k) * v s := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_eq_single_of_mem (c s) (hT s) fun k _ hk => by rw [indicator_eq_zero_of_not hk.symm, zero_mul, mul_zero], indicator_eq_one_of_true rfl,
    one_mul]

lemma weighted_norm_mul_le (h : differential_height_compatibility c v n v') (G : C → DifferentialHeightData) : ∑ s, G (c s) * v s = ∑ a, G (n a) * v' a := by
  rw [sum_pair_weights_eq_difference G (T := univ.image c ∪ univ.image n) (by simp),
    sum_pair_weights_eq_difference G (T := univ.image c ∪ univ.image n) (by simp)]
  exact sum_congr rfl fun k _ => by rw [h k]

lemma wei_100 {S : J → Type} [∀ j, Fintype (S j)] {c : ∀ j, S j → C} {v : ∀ j, S j → DifferentialHeightData} {n : J → A → C}
    {v' : J → A → DifferentialHeightData} (h : ∀ j, differential_height_compatibility (c j) (v j) (n j) (v' j)) :
    differential_height_compatibility (fun (s : ∀ j, S j) j => c j (s j)) (fun s => ∏ j, v j (s j)) (fun (a : J → A) j => n j (a j))
      fun a => ∏ j, v' j (a j) := by
  intro k
  simp only [funext_iff, ← prod_indicator_eq_indicator_forall, ← prod_mul_distrib]
  rw [sum_pi_prod_eq_prod_sum fun j s => algebraic_independent_of_adjoin_eq_top (c j s = k j) * v j s, sum_pi_prod_eq_prod_sum fun j a => algebraic_independent_of_adjoin_eq_top (n j a = k j) * v' j a]
  exact prod_congr rfl fun j _ => h j (k j)
end differential_height_compatibility
end

def state_count {U : Type} [Fintype U] (st : U → finite_support_data) (c : Bool) : ℕ := #{v | st v = some c}

def weighted_state_count_identity (D i : ℕ) (p : MonomialParameters) (U : Type) [Fintype U] (m : ℕ) {A : Type} [Fintype A] (w : DifferentialHeightData) (w' : A → DifferentialHeightData)
    (n : A → Bool → ℕ) : Prop :=
  ∃ (Y : Type) (_ : Fintype Y) (L : Y → DifferentialHeightData) (I : Y → U → Prop) (g : Y → U → finite_support_data → DifferentialHeightData),
    (∀ y, LieSupportProjector 0 i (L y)) ∧ ∑ y, isi_100 D (L y) ≤ 2 ^ m ∧ (∀ y v, IndicatorDecomposition D i p (I y v) (g y v)) ∧
    w = ∑ y, L y * ∏ v, algebraic_independent_of_adjoin_eq_top (I y v) ∧
    ∀ G : (Bool → ℕ) → DifferentialHeightData, ∑ y, L y * ∑ st : U → finite_support_data, G (state_count st) * ∏ v, g y v (st v) = ∑ a, G (n a) * w' a

section
variable {U U' J Y : Type} [Fintype U] [Fintype U'] [Fintype J] [Fintype Y]
lemma state_count_equiv (e : U' ≃ U) (st : U → finite_support_data) : state_count (fun v => st (e v)) = state_count st := by
  funext c
  simp only [state_count, card_filter]
  exact e.sum_comp fun v => if st v = some c then 1 else 0
lemma state_count_extend_none (st : U → finite_support_data) : state_count (Sum.elim st fun _ : U' => none) = state_count st := by
  funext c
  simp only [state_count, card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ite_false,
    sum_const_zero, add_zero]
  rfl
lemma state_count_prod (st : J × U → finite_support_data) : state_count st = ∑ j, state_count fun v => st (j, v) := by
  funext c
  simp only [state_count, card_filter, Fintype.sum_prod_type, Finset.sum_apply]

lemma sum_product_eq_sum_states (L : Y → DifferentialHeightData) (g : Y → U → finite_support_data → DifferentialHeightData) (G : (Bool → ℕ) → DifferentialHeightData) :
    ∑ y, L y * ∑ st : U → finite_support_data, G (state_count st) * ∏ v, g y v (st v) =
      ∑ t : Y × (U → finite_support_data), G (state_count t.2) * (L t.1 * ∏ v, g t.1 v (t.2 v)) := by
  simp only [Fintype.sum_prod_type, mul_sum, mul_left_comm]
end

namespace weighted_state_count_identity
variable {D i u m m' : ℕ} {p : MonomialParameters} {U U' A B J : Type} [Fintype U] [Fintype U'] [Fintype A] [Fintype B]
  [Fintype J] {w : DifferentialHeightData} {w' : A → DifferentialHeightData} {n : A → Bool → ℕ}

lemma rename (h : weighted_state_count_identity D i p U m w w' n) (e : U' ≃ U) : weighted_state_count_identity D i p U' m w w' n := by
  obtain ⟨Y, iY, L, I, g, hL, hn, hg, hw, hG⟩ := h
  refine ⟨Y, iY, L, fun y v => I y (e v), fun y v => g y (e v), hL, hn, fun y v => hg y (e v), ?_, fun G => ?_⟩
  · rw [hw]
    exact sum_congr rfl fun y _ => by rw [e.prod_comp fun v => algebraic_independent_of_adjoin_eq_top (I y v)]
  · rw [← hG]
    refine sum_congr rfl fun y _ => congrArg _ (Fintype.sum_equiv (e.arrowCongr (.refl _)) _ _ fun st => ?_)
    rw [← state_count_equiv e, ← e.prod_comp]
    simp

lemma generic_point_degree_comparison (h : weighted_state_count_identity D i p U m w w' n) (U' : Type) [Fintype U'] : weighted_state_count_identity D i p (U ⊕ U') m w w' n := by
  obtain ⟨Y, iY, L, I, g, hL, hn, hg, hw, hG⟩ := h
  refine ⟨Y, iY, L, fun y => Sum.elim (I y) fun _ => True, fun y => Sum.elim (g y) fun _ s => algebraic_independent_of_adjoin_eq_top (s = none), hL, hn,
    ?_, ?_, fun G => ?_⟩
  · rintro y (v | v)
    exacts [hg y v, IndicatorDecomposition.prime_measure_scale_estimate p]
  · simpa [Fintype.prod_sum_type] using hw
  · rw [← hG]
    refine sum_congr rfl fun y _ => congrArg _ ?_
    rw [sum_pi_sum_type_mul]
    refine sum_congr rfl fun st _ => ?_
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, prod_indicator_eq_indicator_forall, ← funext_iff, ← mul_assoc,
      mul_comm _ (algebraic_independent_of_adjoin_eq_top _)]
    simp only [mul_assoc]
    rw [sum_indicator_eq_mul (fun _ => none) fun st' : U' → finite_support_data => G (state_count (Sum.elim st st')) * ∏ v, g y v (st v),
      state_count_extend_none]

lemma fin (h : weighted_state_count_identity D i p U m w w' n) (hu : card U ≤ u) : weighted_state_count_identity D i p (Fin u) m w w' n :=
  (h.generic_point_degree_comparison (Fin (u - card U))).rename (Fintype.equivOfCardEq (by simp; omega))

lemma witt_filtration_finset_prod {w : J → DifferentialHeightData} {w' : J → A → DifferentialHeightData} {n : J → A → Bool → ℕ} (h : ∀ j, weighted_state_count_identity D i p U m (w j) (w' j) (n j)) :
    weighted_state_count_identity D i p (J × U) (card J * m) (∏ j, w j) (fun a : J → A => ∏ j, w' j (a j)) fun a => ∑ j, n j (a j) := by
  choose Y iY L I g hL hn hg hw hG using h
  refine ⟨∀ j, Y j, inferInstance, fun y => ∏ j, L j (y j), fun y v => I v.1 (y v.1) v.2,
    fun y v => g v.1 (y v.1) v.2, fun y => LieSupportProjector.witt_filtration_finset_prod fun j _ => hL j _, ?_, fun y v => hg _ _ _, ?_, fun G => ?_⟩
  · calc _ ≤ ∑ y : ∀ j, Y j, ∏ j, isi_100 D (L j (y j)) := sum_le_sum fun y _ => size_prod_le _ _
      _ = ∏ j, ∑ y, isi_100 D (L j y) := sum_pi_prod_eq_prod_sum fun j y => isi_100 D (L j y)
      _ ≤ ∏ _j : J, (2 : ℝ) ^ m := prod_le_prod₀ (fun j _ => sum_nonneg fun y _ => matrix_norm_nonneg _ _) fun j _ => hn j
      _ = _ := by rw [prod_const, card_univ, ← pow_mul, mul_comm]
  · simp only [hw, ← sum_pi_prod_eq_prod_sum, prod_mul_distrib, Fintype.prod_prod_type]
  · have h_loc_3412 j : differential_height_compatibility (fun t : Y j × (U → finite_support_data) => state_count t.2) (fun t => L j t.1 * ∏ v, g j t.1 v (t.2 v))
        (n j) (w' j) :=
      fun k => (sum_product_eq_sum_states (L j) (g j) fun c => algebraic_independent_of_adjoin_eq_top (c = k)).symm.trans (hG j fun c => algebraic_independent_of_adjoin_eq_top (c = k))
    rw [← (differential_height_compatibility.wei_100 h_loc_3412).weighted_norm_mul_le fun k => G (∑ j, k j), sum_product_eq_sum_states]
    refine Fintype.sum_equiv ⟨fun t j => (t.1 j, fun v => t.2 (j, v)),
      fun t => (fun j => (t j).1, fun v => (t v.1).2 v.2), fun _ => rfl, fun _ => rfl⟩ _ _ fun t => ?_
    simp only [Equiv.coe_fn_mk, state_count_prod t.2, Fintype.prod_prod_type, prod_mul_distrib]

lemma combine_projector_height_bounds {w : B → DifferentialHeightData} {w' : B → A → DifferentialHeightData} {n : B → A → Bool → ℕ} (h : ∀ b, weighted_state_count_identity D i p U m (w b) (w' b) (n b))
    (M : B → DifferentialHeightData) (he : ∀ b, LieSupportProjector 0 i (M b)) (hM : ∑ b, isi_100 D (M b) ≤ 2 ^ m') :
    weighted_state_count_identity D i p U (m' + m) (∑ b, M b * w b) (fun a : B × A => M a.1 * w' a.1 a.2) fun a => n a.1 a.2 := by
  choose Y iY L I g hL hn hg hw hG using h
  refine ⟨Σ b, Y b, inferInstance, fun y => M y.1 * L y.1 y.2, fun y => I y.1 y.2, fun y => g y.1 y.2,
    fun y => (he _).mul (hL _ _), ?_, fun y v => hg _ _ _, ?_, fun G => ?_⟩
  · calc _ ≤ ∑ y : Σ b, Y b, isi_100 D (M y.1) * isi_100 D (L y.1 y.2) := sum_le_sum fun y _ => nonarchimedean_matrix_mul_bound
      _ = ∑ b, isi_100 D (M b) * ∑ y, isi_100 D (L b y) := by simp only [Fintype.sum_sigma, mul_sum]
      _ ≤ ∑ b, isi_100 D (M b) * 2 ^ m := sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hn b) (matrix_norm_nonneg _ _)
      _ ≤ _ := by
          rw [← sum_mul, pow_add]
          exact mul_le_mul_of_nonneg_right hM (by positivity)
  · simp only [hw, Fintype.sum_sigma, mul_sum, mul_assoc]
  · simp only [Fintype.sum_sigma, Fintype.sum_prod_type, mul_assoc, mul_left_comm _ (M _), ← mul_sum, hG]
end weighted_state_count_identity

end
end Ari_102.PolynomialEliminationData
