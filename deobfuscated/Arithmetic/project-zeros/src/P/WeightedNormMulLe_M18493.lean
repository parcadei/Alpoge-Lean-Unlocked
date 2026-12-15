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
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_eq_single_of_mem (c s) (hT s)]
  · rw [indicator_eq_one_of_true rfl, one_mul]
  · intro k _ hk
    rw [indicator_eq_zero_of_not (Ne.symm hk), zero_mul, mul_zero]

lemma weighted_norm_mul_le (h : differential_height_compatibility c v n v') (G : C → DifferentialHeightData) : ∑ s, G (c s) * v s = ∑ a, G (n a) * v' a := by
  rw [sum_pair_weights_eq_difference G (T := univ.image c ∪ univ.image n) fun s => mem_union_left _ (mem_image_of_mem _ (mem_univ _)),
    sum_pair_weights_eq_difference (c := n) (v := v') G fun a => mem_union_right _ (mem_image_of_mem _ (mem_univ _))]
  exact sum_congr rfl fun k _ => by rw [h k]

lemma wei_100 {S : J → Type} [∀ j, Fintype (S j)] {c : ∀ j, S j → C} {v : ∀ j, S j → DifferentialHeightData} {n : J → A → C}
    {v' : J → A → DifferentialHeightData} (h : ∀ j, differential_height_compatibility (c j) (v j) (n j) (v' j)) :
    differential_height_compatibility (fun (s : ∀ j, S j) j => c j (s j)) (fun s => ∏ j, v j (s j)) (fun (a : J → A) j => n j (a j))
      fun a => ∏ j, v' j (a j) := by
  intro k
  have e1 : ∀ s : ∀ j, S j, (algebraic_independent_of_adjoin_eq_top ((fun j => c j (s j)) = k) : DifferentialHeightData) * ∏ j, v j (s j) =
      ∏ j, algebraic_independent_of_adjoin_eq_top (c j (s j) = k j) * v j (s j) := fun s => by
    rw [prod_mul_distrib, prod_indicator_eq_indicator_forall, indicator_congr funext_iff]
  have e2 : ∀ a : J → A, (algebraic_independent_of_adjoin_eq_top ((fun j => n j (a j)) = k) : DifferentialHeightData) * ∏ j, v' j (a j) =
      ∏ j, algebraic_independent_of_adjoin_eq_top (n j (a j) = k j) * v' j (a j) := fun a => by
    rw [prod_mul_distrib, prod_indicator_eq_indicator_forall, indicator_congr funext_iff]
  rw [sum_congr rfl fun s _ => e1 s, sum_congr rfl fun a _ => e2 a,
    sum_pi_prod_eq_prod_sum (fun j x => (algebraic_independent_of_adjoin_eq_top (c j x = k j) : DifferentialHeightData) * v j x),
    sum_pi_prod_eq_prod_sum (X := fun _ => A) (fun j x => (algebraic_independent_of_adjoin_eq_top (n j x = k j) : DifferentialHeightData) * v' j x)]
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
  funext b
  simp only [state_count, card_filter]
  exact e.sum_comp fun v => if st v = some b then 1 else 0
lemma state_count_extend_none (st : U → finite_support_data) : state_count (Sum.elim st fun _ : U' => none) = state_count st := by
  funext b
  simp only [state_count, card_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte,
    sum_const_zero, add_zero]
  exact sum_congr rfl fun a _ => by congr
lemma state_count_prod (st : J × U → finite_support_data) : state_count st = ∑ j, state_count fun v => st (j, v) := by
  funext b
  simp only [state_count, card_filter, Finset.sum_apply, Fintype.sum_prod_type]

lemma sum_product_eq_sum_states (L : Y → DifferentialHeightData) (g : Y → U → finite_support_data → DifferentialHeightData) (G : (Bool → ℕ) → DifferentialHeightData) :
    ∑ y, L y * ∑ st : U → finite_support_data, G (state_count st) * ∏ v, g y v (st v) =
      ∑ t : Y × (U → finite_support_data), G (state_count t.2) * (L t.1 * ∏ v, g t.1 v (t.2 v)) := by
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun y _ => by rw [mul_sum]; exact sum_congr rfl fun st _ => mul_left_comm _ _ _
end

namespace weighted_state_count_identity
variable {D i u m m' : ℕ} {p : MonomialParameters} {U U' A B J : Type} [Fintype U] [Fintype U'] [Fintype A] [Fintype B]
  [Fintype J] {w : DifferentialHeightData} {w' : A → DifferentialHeightData} {n : A → Bool → ℕ}

lemma rename (h : weighted_state_count_identity D i p U m w w' n) (e : U' ≃ U) : weighted_state_count_identity D i p U' m w w' n := by
  obtain ⟨Y, _, L, I, g, hL, hN, hT, hw, hG⟩ := h
  refine ⟨Y, inferInstance, L, fun y v => I y (e v), fun y v => g y (e v), hL, hN, fun y v => hT y (e v), ?_, ?_⟩
  · rw [hw]
    exact sum_congr rfl fun y _ => by rw [e.prod_comp fun v => (algebraic_independent_of_adjoin_eq_top (I y v) : DifferentialHeightData)]
  · intro G
    rw [← hG G]
    refine sum_congr rfl fun y _ => congrArg (L y * ·) ?_
    refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl finite_support_data)) _ _ fun st => ?_
    show _ = G (state_count fun v => st (e.symm v)) * ∏ v, g y v (st (e.symm v))
    rw [state_count_equiv e.symm st, ← e.prod_comp fun v => g y v (st (e.symm v))]
    simp

lemma generic_point_degree_comparison (h : weighted_state_count_identity D i p U m w w' n) (U' : Type) [Fintype U'] : weighted_state_count_identity D i p (U ⊕ U') m w w' n := by
  obtain ⟨Y, _, L, I, g, hL, hN, hT, hw, hG⟩ := h
  refine ⟨Y, inferInstance, L, fun y => Sum.elim (I y) fun _ => True,
    fun y => Sum.elim (g y) fun _ s => algebraic_independent_of_adjoin_eq_top (s = none), hL, hN, fun y v => ?_, ?_, ?_⟩
  · cases v with
    | inl u => exact hT y u
    | inr _ => exact IndicatorDecomposition.prime_measure_scale_estimate p
  · rw [hw]
    refine sum_congr rfl fun y _ => ?_
    rw [Fintype.prod_sum_type]
    simp
  · intro G
    rw [← hG G]
    refine sum_congr rfl fun y _ => congrArg (L y * ·) ?_
    rw [sum_pi_sum_type_mul]
    refine sum_congr rfl fun s _ => ?_
    have key : ∀ t : U' → finite_support_data,
        G (state_count (Sum.elim s t)) * ∏ v, Sum.elim (g y) (fun _ (x : finite_support_data) => (algebraic_independent_of_adjoin_eq_top (x = none) : DifferentialHeightData)) v (Sum.elim s t v)
          = algebraic_independent_of_adjoin_eq_top (t = fun _ => none) * (G (state_count (Sum.elim s t)) * ∏ u, g y u (s u)) := fun t => by
      rw [Fintype.prod_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [prod_indicator_eq_indicator_forall, indicator_congr (p := ∀ x, t x = none) (q := t = fun _ => none)
        ⟨fun h => funext h, fun h x => by rw [h]⟩]
      ring
    refine (sum_congr rfl fun t _ => key t).trans ?_
    rw [sum_indicator_eq_mul, state_count_extend_none]

lemma fin (h : weighted_state_count_identity D i p U m w w' n) (hu : card U ≤ u) : weighted_state_count_identity D i p (Fin u) m w w' n := by
  exact (h.generic_point_degree_comparison (Fin (u - card U))).rename
    (Fintype.equivOfCardEq (by simp only [Fintype.card_fin, Fintype.card_sum]; omega))

lemma witt_filtration_finset_prod {w : J → DifferentialHeightData} {w' : J → A → DifferentialHeightData} {n : J → A → Bool → ℕ} (h : ∀ j, weighted_state_count_identity D i p U m (w j) (w' j) (n j)) :
    weighted_state_count_identity D i p (J × U) (card J * m) (∏ j, w j) (fun a : J → A => ∏ j, w' j (a j)) fun a => ∑ j, n j (a j) := by
  choose Y hY L I g hL hN hT hw hG using h
  let _ : ∀ j, Fintype (Y j) := hY
  refine ⟨∀ j, Y j, inferInstance, fun y => ∏ j, L j (y j), fun y v => I v.1 (y v.1) v.2,
    fun y v => g v.1 (y v.1) v.2, fun y => LieSupportProjector.witt_filtration_finset_prod fun j _ => hL j (y j), ?_, fun y v => hT v.1 (y v.1) v.2, ?_, ?_⟩
  · calc ∑ y : (∀ j, Y j), isi_100 D (∏ j, L j (y j)) ≤ ∑ y : (∀ j, Y j), ∏ j, isi_100 D (L j (y j)) :=
          sum_le_sum fun y _ => size_prod_le _ _
      _ = ∏ j, ∑ y, isi_100 D (L j y) := sum_pi_prod_eq_prod_sum fun j y => isi_100 D (L j y)
      _ ≤ ∏ _j : J, (2 : ℝ) ^ m := prod_le_prod₀ (fun j _ => sum_nonneg fun y _ => matrix_norm_nonneg _ _) fun j _ => hN j
      _ = 2 ^ (card J * m) := by rw [prod_const, card_univ, ← pow_mul, mul_comm m]
  · rw [prod_congr rfl fun j _ => hw j, ← sum_pi_prod_eq_prod_sum fun j y => L j y * ∏ v, (algebraic_independent_of_adjoin_eq_top (I j y v) : DifferentialHeightData)]
    refine sum_congr rfl fun y _ => ?_
    rw [prod_mul_distrib, Fintype.prod_prod_type]
  · intro G
    have ht : ∀ j, differential_height_compatibility (fun t : Y j × (U → finite_support_data) => state_count t.2) (fun t => L j t.1 * ∏ u, g j t.1 u (t.2 u))
        (n j) (w' j) := fun j k => by
      have hk := hG j fun x => algebraic_independent_of_adjoin_eq_top (x = k)
      rw [sum_product_eq_sum_states (L j) (g j) fun x => algebraic_independent_of_adjoin_eq_top (x = k)] at hk
      exact hk
    have exists_norm_reduction := (differential_height_compatibility.wei_100 ht).weighted_norm_mul_le fun f => G (∑ j, f j)
    let e : (∀ j, Y j × (U → finite_support_data)) ≃ (∀ j, Y j) × (J × U → finite_support_data) :=
      { toFun := fun s => (fun j => (s j).1, fun v => (s v.1).2 v.2)
        invFun := fun t j => (t.1 j, fun u => t.2 (j, u))
        left_inv := fun s => rfl
        right_inv := fun t => rfl }
    rw [sum_product_eq_sum_states]
    refine (Fintype.sum_equiv e _ _ fun s => ?_).symm.trans exists_norm_reduction
    show _ = G (state_count fun v : J × U => (s v.1).2 v.2) *
      ((∏ j, L j (s j).1) * ∏ v : J × U, g v.1 (s v.1).1 v.2 ((s v.1).2 v.2))
    rw [state_count_prod, prod_mul_distrib, Fintype.prod_prod_type]

lemma combine_projector_height_bounds {w : B → DifferentialHeightData} {w' : B → A → DifferentialHeightData} {n : B → A → Bool → ℕ} (h : ∀ b, weighted_state_count_identity D i p U m (w b) (w' b) (n b))
    (M : B → DifferentialHeightData) (he : ∀ b, LieSupportProjector 0 i (M b)) (hM : ∑ b, isi_100 D (M b) ≤ 2 ^ m') :
    weighted_state_count_identity D i p U (m' + m) (∑ b, M b * w b) (fun a : B × A => M a.1 * w' a.1 a.2) fun a => n a.1 a.2 := by
  choose Y hY L I g hL hN hT hw hG using h
  let _ : ∀ b, Fintype (Y b) := hY
  refine ⟨Σ b, Y b, inferInstance, fun x => M x.1 * L x.1 x.2, fun x => I x.1 x.2, fun x => g x.1 x.2,
    fun x => (he x.1).mul (hL x.1 x.2), ?_, fun x => hT x.1 x.2, ?_, ?_⟩
  · calc ∑ x : (Σ b, Y b), isi_100 D (M x.1 * L x.1 x.2) ≤ ∑ x : (Σ b, Y b), isi_100 D (M x.1) * isi_100 D (L x.1 x.2) :=
          sum_le_sum fun x _ => nonarchimedean_matrix_mul_bound
      _ = ∑ b, isi_100 D (M b) * ∑ y, isi_100 D (L b y) := by rw [Fintype.sum_sigma]; simp_rw [mul_sum]
      _ ≤ ∑ b, isi_100 D (M b) * 2 ^ m := sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hN b) (matrix_norm_nonneg _ _)
      _ = (∑ b, isi_100 D (M b)) * 2 ^ m := (sum_mul ..).symm
      _ ≤ 2 ^ m' * 2 ^ m := mul_le_mul_of_nonneg_right hM (by positivity)
      _ = 2 ^ (m' + m) := (pow_add ..).symm
  · rw [Fintype.sum_sigma]
    refine sum_congr rfl fun b _ => ?_
    rw [hw b, mul_sum]
    simp only [mul_assoc]
  · intro G
    rw [Fintype.sum_sigma, Fintype.sum_prod_type]
    refine sum_congr rfl fun b _ => ?_
    calc ∑ y, M b * L b y * ∑ st : U → finite_support_data, G (state_count st) * ∏ v, g b y v (st v)
        = M b * ∑ y, L b y * ∑ st : U → finite_support_data, G (state_count st) * ∏ v, g b y v (st v) := by
          rw [mul_sum]; simp only [mul_assoc]
      _ = ∑ a, G (n b a) * (M b * w' b a) := by
          rw [hG b G, mul_sum]; exact sum_congr rfl fun a _ => mul_left_comm _ _ _
end weighted_state_count_identity

end
end Ari_102.PolynomialEliminationData
