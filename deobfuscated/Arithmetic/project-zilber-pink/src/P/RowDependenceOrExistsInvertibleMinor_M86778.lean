module
public import P.ProjectiveImageCriterion_M11438

@[expose] public section

noncomputable section
namespace w_arith.V.ValuationIntegralityCriterion.PolynomialAbsoluteValues
open MvPolynomial Finset

variable (S : System)

def row_100 {F : Type} [Field F] (v : S.σ → S.σ ⊕ S.ν → F) (I : S.σ → S.σ ⊕ S.ν) : F :=
  (Matrix.of fun s t => v s (I t)).det

theorem sum_single_of_aeval_zero {F : Type} [Field F] (x : S.σ ⊕ S.ν → F)
    (hx : ∀ i, aeval x (S.ρ i) = 0) (B : S.B) (i : S.ν) :
    ∑ l ∈ univ.filter (fun l => S.β l = B), x l * aeval x (pderiv l (S.ρ i)) = 0 := by
  obtain ⟨k, hk⟩ := S.homogeneous i
  have hB : (S.ρ i).IsWeightedHomogeneous (fun l => (Pi.single (S.β l) 1 : S.B → ℕ) B) (k B) := by
    intro d hd
    rw [← hk hd, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.sum_apply]
    simp only [Pi.smul_apply]
  have e := congrArg (aeval x) hB.sum_weight_X_mul_pderiv
  simp only [map_sum, map_nsmul, map_mul, aeval_X, hx i, smul_zero] at e
  rw [← e, Finset.sum_filter]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : S.β l = B
  · simp [hl]
  · simp [hl, Pi.single_apply, Ne.symm hl]

theorem filtered_block_sum_eq_indicator {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F}
    (h : S.CubicSplittingHeightData x v) (B : S.B) (l : S.σ ⊕ S.ν) :
    ∑ r ∈ univ.filter (fun r => S.β (.inl r) = B), x (.inl r) * v r l =
      if S.β l = B then x l else 0 := by
  obtain ⟨hz, dif_105, wed_100, htan⟩ := h
  obtain ⟨w, hw⟩ : ∃ w : S.σ ⊕ S.ν → F, ∀ l, w l = (if S.β l = B then x l else 0) -
      ∑ r ∈ univ.filter (fun r => S.β (.inl r) = B), x (.inl r) * v r l := ⟨_, fun _ => rfl⟩
  have hwl : ∀ t, w (.inl t) = 0 := by
    intro t
    rw [hw]
    simp only [wed_100, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ,
      true_and]
    split_ifs <;> simp
  have hwt : ∀ i, ∑ l, w l * aeval x (pderiv l (S.ρ i)) = 0 := by
    intro i
    simp only [hw, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [Finset.sum_comm]
    have h1 : ∑ l, (if S.β l = B then x l else 0) * aeval x (pderiv l (S.ρ i)) = 0 := by
      have e0 := sum_single_of_aeval_zero S x hz B i
      rw [Finset.sum_filter] at e0
      exact Eq.trans (Finset.sum_congr rfl fun l _ => by split_ifs <;> simp) e0
    have h2 : ∀ r, ∑ l, x (.inl r) * v r l * aeval x (pderiv l (S.ρ i)) = 0 := fun r => by
      simp only [mul_assoc, ← Finset.mul_sum, htan r i, mul_zero]
    rw [h1, Finset.sum_eq_zero fun r _ => h2 r, sub_zero]
  have hwr : (fun j => w (.inr j)) = 0 := by
    apply Matrix.eq_zero_of_mulVec_eq_zero dif_105
    funext i
    have e := hwt i
    rw [Fintype.sum_sum_type] at e
    simp only [hwl, zero_mul, Finset.sum_const_zero, zero_add] at e
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← e]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hw0 : w l = 0 := by
    cases l with
    | inl t => exact hwl t
    | inr j => exact congrFun hwr j
  rw [hw] at hw0
  exact (sub_eq_zero.mp hw0).symm

theorem absolute_value_cubic_splitting_bound {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F}
    (h : S.CubicSplittingHeightData x v) (abv : AbsoluteValue F ℝ) (κ : ℝ)
    (hκ : ∀ (f : S.σ → F) (m : ℝ), 0 ≤ m → (∀ i, abv (f i) ≤ m) → abv (∑ i, f i) ≤ κ * m)
    {I : S.σ → S.σ ⊕ S.ν} (hI : ∀ t, S.β (I t) = S.β (.inl t)) (s : S.σ) {b : S.σ ⊕ S.ν}
    (hb : S.β b = S.β (.inl s)) (hmax : ∀ l, S.β l = S.β (.inl s) → abv (x l) ≤ abv (x b))
    (hxb : x b ≠ 0) :
    ∃ t, S.β (.inl t) = S.β (.inl s) ∧
      abv (row_100 S v I) ≤ κ * abv (row_100 S v (Function.update I t b)) := by
  classical
  set A : Matrix S.σ S.σ F := Matrix.of fun r t => v r (I t) with hA
  have hc : ∀ t, Matrix.cramer A (fun r => v r b) t = row_100 S v (Function.update I t b) := by
    intro t
    rw [Matrix.cramer_apply, row_100]
    congr 1
    ext r t'
    by_cases ht : t' = t
    · subst ht
      simp [Matrix.updateCol_apply]
    · simp [Matrix.updateCol_apply, hA, ht, Function.update_of_ne ht]
  have key : row_100 S v I * x b = ∑ t, (if S.β (I t) = S.β (.inl s) then x (I t) else 0) *
      row_100 S v (Function.update I t b) := by
    have e := congrArg (fun y : S.σ → F =>
      ∑ r ∈ univ.filter (fun r => S.β (.inl r) = S.β (.inl s)), x (.inl r) * y r)
      (Matrix.mulVec_cramer A (fun r => v r b))
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, hc] at e
    have lhs : ∑ r ∈ univ.filter (fun r => S.β (.inl r) = S.β (.inl s)),
        x (.inl r) * ∑ t, A r t * row_100 S v (Function.update I t b) =
        ∑ t, (if S.β (I t) = S.β (.inl s) then x (I t) else 0) * row_100 S v (Function.update I t b) := by
      simp only [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.sum_mul, ← filtered_block_sum_eq_indicator S h]
      rfl
    have rhs : ∑ r ∈ univ.filter (fun r => S.β (.inl r) = S.β (.inl s)), x (.inl r) * (A.det * v r b) =
        row_100 S v I * x b := by
      simp only [mul_left_comm _ A.det, ← Finset.mul_sum, filtered_block_sum_eq_indicator S h, hb, if_true]
      rfl
    rw [← lhs, ← rhs]
    exact e.symm
  obtain ⟨t0, exc_101, h_arg_13487⟩ := Finset.exists_max_image (univ.filter fun t => S.β (.inl t) = S.β (.inl s))
    (fun t => abv (row_100 S v (Function.update I t b))) ⟨s, by simp⟩
  refine ⟨t0, (Finset.mem_filter.mp exc_101).2, ?_⟩
  have h_loc_7375 : 0 < abv (x b) := abv.pos hxb
  have hsum := hκ (fun t => (if S.β (I t) = S.β (.inl s) then x (I t) else 0) *
      row_100 S v (Function.update I t b)) (abv (x b) * abv (row_100 S v (Function.update I t0 b)))
    (by positivity) (fun t => by
      split_ifs with h_loc_24784
      · rw [map_mul]
        exact mul_le_mul (hmax _ h_loc_24784) (h_arg_13487 t (by simp [← hI t, h_loc_24784])) (abv.nonneg _) (abv.nonneg _)
      · simp only [zero_mul, map_zero]
        positivity)
  rw [← key, map_mul] at hsum
  have h2 : abv (row_100 S v I) * abv (x b) ≤
      (κ * abv (row_100 S v (Function.update I t0 b))) * abv (x b) := by
    calc _ ≤ κ * (abv (x b) * abv (row_100 S v (Function.update I t0 b))) := hsum
      _ = _ := by ring
  exact le_of_mul_le_mul_right h2 h_loc_7375

theorem abs_det_reindex_1 {F : Type} [Field F] (abv : AbsoluteValue F ℝ) (v : S.σ → S.σ ⊕ S.ν → F)
    (I : S.σ → S.σ ⊕ S.ν) (e : Equiv.Perm S.σ) : abv (row_100 S v (I ∘ e)) = abv (row_100 S v I) := by
  have h : row_100 S v (I ∘ e) = (Equiv.Perm.sign e : ℤ) * row_100 S v I := by
    rw [row_100, row_100, ← Matrix.det_permute']
    rfl
  rw [h, map_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign e) with he | he <;> simp [he]

theorem absolute_value_polynomial_system_bound {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F}
    (h : S.CubicSplittingHeightData x v) {lead : S.B → S.σ} (abv : AbsoluteValue F ℝ) (κ : ℝ) (h_le_1469 : 1 ≤ κ)
    (hκ : ∀ (f : S.σ → F) (m : ℝ), 0 ≤ m → (∀ i, abv (f i) ≤ m) → abv (∑ i, f i) ≤ κ * m)
    (b : S.B → S.σ ⊕ S.ν) (hb : ∀ s, S.β (b (S.β (.inl s))) = S.β (.inl s))
    (hmax : ∀ s l, S.β l = S.β (.inl s) → abv (x l) ≤ abv (x (b (S.β (.inl s)))))
    (hxb : ∀ s, x (b (S.β (.inl s))) ≠ 0) :
    ∃ I : S.σ → S.σ ⊕ S.ν, (∀ t, S.β (I t) = S.β (.inl t)) ∧
      (∀ s, lead (S.β (.inl s)) = s → I s = b (S.β (.inl s))) ∧
      ∀ J : S.σ → S.σ ⊕ S.ν, (∀ t, S.β (J t) = S.β (.inl t)) →
        abv (row_100 S v J) ≤ κ ^ Fintype.card S.σ * abv (row_100 S v I) := by
  classical
  set good : Finset (S.σ → S.σ ⊕ S.ν) := univ.filter fun I => (∀ t, S.β (I t) = S.β (.inl t)) ∧
    ∀ s, lead (S.β (.inl s)) = s → I s = b (S.β (.inl s)) with hlo_168
  have eva_108 : good.Nonempty := by
    refine ⟨fun t => if lead (S.β (.inl t)) = t then b (S.β (.inl t)) else .inl t, ?_⟩
    simp only [hlo_168, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun t => ?_, fun s hs => by simp [hs]⟩
    split_ifs
    · exact hb t
    · rfl
  obtain ⟨I, h_integrable_83, h_loc_16466⟩ := Finset.exists_max_image good (fun I => abv (row_100 S v I)) eva_108
  have h_loc_23062 := h_integrable_83
  simp only [hlo_168, Finset.mem_filter, Finset.mem_univ, true_and] at h_loc_23062
  refine ⟨I, h_loc_23062.1, h_loc_23062.2, ?_⟩
  set reduction_of_canonical_height_hypotheses : (S.σ → S.σ ⊕ S.ν) → Finset S.σ := fun J =>
    univ.filter fun r => lead (S.β (.inl r)) = r ∧ J r ≠ b (S.β (.inl r)) with h_loc_9509
  have first_period_eq : 0 ≤ abv (row_100 S v I) := abv.nonneg _
  have prime_window_of_map : ∀ J, (∀ t, S.β (J t) = S.β (.inl t)) → reduction_of_canonical_height_hypotheses J = ∅ → abv (row_100 S v J) ≤ abv (row_100 S v I) := by
    intro J blo_104 h_loc_13515
    apply h_loc_16466
    simp only [hlo_168, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨blo_104, fun s hs => ?_⟩
    by_contra eva_108
    have hmem : s ∈ reduction_of_canonical_height_hypotheses J := by simp [h_loc_9509, hs, eva_108]
    rw [h_loc_13515] at hmem
    simp at hmem
  have step : ∀ n : ℕ, ∀ J, (∀ t, S.β (J t) = S.β (.inl t)) → (reduction_of_canonical_height_hypotheses J).card ≤ n →
      abv (row_100 S v J) ≤ κ ^ n * abv (row_100 S v I) := by
    intro n
    induction n with
    | zero =>
      intro J blo_104 hc
      simpa using prime_window_of_map J blo_104 (Finset.card_eq_zero.mp (Nat.le_zero.mp hc))
    | succ n ih =>
      intro J blo_104 hc
      by_cases h_loc_13515 : reduction_of_canonical_height_hypotheses J = ∅
      · calc abv (row_100 S v J) ≤ abv (row_100 S v I) := prime_window_of_map J blo_104 h_loc_13515
          _ ≤ κ ^ (n + 1) * abv (row_100 S v I) := le_mul_of_one_le_left first_period_eq (one_le_pow₀ h_le_1469)
      obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr h_loc_13515
      have hs' : lead (S.β (.inl s)) = s ∧ J s ≠ b (S.β (.inl s)) := by simpa [h_loc_9509] using hs
      obtain ⟨t, ht, hle⟩ := absolute_value_cubic_splitting_bound S h abv κ hκ blo_104 s (hb s) (hmax s) (hxb s)
      set J' : S.σ → S.σ ⊕ S.ν := Function.update J t (b (S.β (.inl s))) ∘ Equiv.swap s t with hJ'
      have h_le_5164 : ∀ r, S.β (J' r) = S.β (.inl r) := by
        intro r
        simp only [hJ', Function.comp_apply]
        by_cases hrs : r = s
        · rw [hrs, Equiv.swap_apply_left, Function.update_self, hb s]
        by_cases exists_log_height_bound_of_monic : r = t
        · have hst : s ≠ t := fun hh => hrs (exists_log_height_bound_of_monic.trans hh.symm)
          rw [exists_log_height_bound_of_monic, Equiv.swap_apply_right, Function.update_of_ne hst, blo_104 s, ← ht]
        · rw [Equiv.swap_apply_of_ne_of_ne hrs exists_log_height_bound_of_monic, Function.update_of_ne exists_log_height_bound_of_monic, blo_104 r]
      have hsub : reduction_of_canonical_height_hypotheses J' ⊆ (reduction_of_canonical_height_hypotheses J).erase s := by
        intro r hr
        have hr' : lead (S.β (.inl r)) = r ∧ J' r ≠ b (S.β (.inl r)) := by simpa [h_loc_9509] using hr
        have hrs : r ≠ s := by
          intro hh
          apply hr'.2
          rw [hh, hJ', Function.comp_apply, Equiv.swap_apply_left, Function.update_self]
        have exists_log_height_bound_of_monic : r ≠ t := by
          intro hh
          apply hrs
          rw [← hr'.1, hh, ht, hs'.1]
        have h_loc_12550 : J' r = J r := by
          rw [hJ', Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hrs exists_log_height_bound_of_monic, Function.update_of_ne exists_log_height_bound_of_monic]
        rw [Finset.mem_erase]
        refine ⟨hrs, ?_⟩
        simp only [h_loc_9509, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hr'.1, h_loc_12550 ▸ hr'.2⟩
      have hc' : (reduction_of_canonical_height_hypotheses J').card ≤ n := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hs] at h1
        omega
      have h2 := ih J' h_le_5164 hc'
      rw [hJ', abs_det_reindex_1 S] at h2
      calc abv (row_100 S v J) ≤ κ * abv (row_100 S v (Function.update J t (b (S.β (.inl s))))) := hle
        _ ≤ κ * (κ ^ n * abv (row_100 S v I)) := mul_le_mul_of_nonneg_left h2 (by linarith)
        _ = κ ^ (n + 1) * abv (row_100 S v I) := by ring
  intro J blo_104
  exact step _ J blo_104 (Finset.card_le_univ _)

end w_arith.V.ValuationIntegralityCriterion.PolynomialAbsoluteValues
