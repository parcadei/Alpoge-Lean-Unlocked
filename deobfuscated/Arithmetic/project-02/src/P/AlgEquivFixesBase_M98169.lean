import P.ExistsBoundedCounterexampleCondition_M53770

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.IndependentSpans

open w_arith.IntermediateFieldIndependence_2
open scoped NNReal

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup V] [Module Ω V]

theorem alg_equiv_fixes_base {N : IterateUpperBound L t} (σ : Ω ≃ₐ[N.1] Ω) {a : Ω} (ha : a ∈ N.1) : σ a = a :=
  σ.commutes ⟨a, ha⟩

theorem sub_sum_smul_eq_sum_sub {k r : ℕ} (e : Fin r → V) (g : Fin k → Fin r → Ω) (p : Fin r → Ω) (a : Fin k → Ω) :
    ∑ j, p j • e j - ∑ i, a i • ∑ j, g i j • e j = ∑ j, (p j - ∑ i, a i * g i j) • e j := by
  simp only [Finset.smul_sum, smul_smul, sub_smul, Finset.sum_smul, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]

theorem sup_fin_succ_2 {k : ℕ} (f : Fin (k + 1) → ℝ≥0) :
    Finset.univ.sup f = max (Finset.univ.sup fun i => f (Fin.castSucc i)) (f (Fin.last k)) := by
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (max_le ?_ (Finset.le_sup (Finset.mem_univ _)))
  · refine Fin.lastCases (le_max_right _ _) (fun i => ?_) i
    exact le_max_of_le_left (Finset.le_sup (f := fun i => f (Fin.castSucc i)) (Finset.mem_univ i))
  · exact Finset.sup_le fun i _ => Finset.le_sup (Finset.mem_univ _)

theorem ultrametric_span_estimate (N : IterateUpperBound L t) (b : AbsoluteValueExtensionPoint L t) (μ : V → ℝ≥0) {r : ℕ} (e : Fin r → V)
    (hU : UltrametricSubmoduleNorm b.1 μ (Submodule.span Ω (Set.range e)))
    (h_loc_2824 : ∀ U : Submodule Ω V, U ≤ Submodule.span Ω (Set.range e) →
      ∀ y ∈ Submodule.span Ω (Set.range e), ∃ u ∈ U, ∀ u' ∈ U, μ (y - u) ≤ μ (y - u'))
    (hli : LinearIndependent Ω e)
    (hinv : ∀ γ : Ω ≃ₐ[N.1] Ω, b.TranslatedFrame γ b → ∀ a : Fin r → Ω, μ (∑ i, a i • e i) = μ (∑ i, γ (a i) • e i))
    (bounded_field_representation_one : ∀ n : ℕ, n ≠ 0 → b.1 (n : Ω) = 1)
    (happ : ∀ s : Finset Ω, ∃ (K : Subfield Ω) (n : ℕ) (γ : Ω ≃ₐ[N.1] Ω), 0 < n ∧ (∀ a ∈ s, a ∈ K) ∧
      b.TranslatedFrame γ b ∧ (∀ a ∈ K, γ a ∈ K) ∧ (∀ a ∈ K, (γ ^ n) a = a) ∧
      ∀ a ∈ K, γ a = a → ∀ ε : ℝ≥0, 0 < ε → ∃ a' ∈ N.1, b.1 (a - a') < ε) :
    ∀ k ≤ r, ∃ g : Fin k → Fin r → Ω, (∀ i j, g i j ∈ N.1) ∧ (∀ i (j : Fin r), k ≤ j.1 → g i j = 0) ∧
      (∀ i, ∑ j, g i j • e j ≠ 0) ∧
      ∀ a : Fin k → Ω, μ (∑ i, a i • ∑ j, g i j • e j) =
        Finset.univ.sup fun i => b.1 (a i) * μ (∑ j, g i j • e j) := by
  classical
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun a => ?_⟩
    simp [hU.map_zero_1]
  | succ k ih =>
    intro hk
    obtain ⟨g, h_loc_11898, hg0, hgne, h_loc_20591⟩ := ih (Nat.le_of_succ_le hk)
    set W := Submodule.span Ω (Set.range e)
    have h_le_6316 : ∀ c : Fin r → Ω, ∑ j, c j • e j ∈ W := fun c =>
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    set x : Fin k → V := fun i => ∑ j, g i j • e j
    set U := Submodule.span Ω (Set.range x)
    have hUW : U ≤ W := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact h_le_6316 _)
    have h_mem_1572 : ∀ a : Fin k → Ω, ∑ i, a i • x i ∈ U := fun a =>
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    set transfer_of_algebraic_independent_images : Fin r := ⟨k, hk⟩
    set p : Fin r → Ω := Pi.single transfer_of_algebraic_independent_images 1
    have h_loc_6042 : ∀ j, p j ∈ N.1 := by
      intro j
      by_cases h : j = transfer_of_algebraic_independent_images
      · subst h; simp [p]
      · simp [p, h]
    have hD : ∀ a : Fin k → Ω, ∑ j, p j • e j - ∑ i, a i • x i = ∑ j, (p j - ∑ i, a i * g i j) • e j :=
      fun a => sub_sum_smul_eq_sum_sub e g p a
    obtain ⟨u, hu, hbu⟩ := h_loc_2824 U hUW _ (h_le_6316 p)
    obtain ⟨a0, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hu
    set d := μ (∑ j, p j • e j - ∑ i, a0 i • x i) with hd
    have h_loc_9470 : 0 < d := by
      refine pos_iff_ne_zero.mpr fun h0 => ?_
      have hz := hU.eq_zero _ (W.sub_mem (h_le_6316 p) (hUW (h_mem_1572 a0))) h0
      rw [hD] at hz
      have := Fintype.linearIndependent_iff.mp hli _ hz transfer_of_algebraic_independent_images
      simp [p, hg0 _ transfer_of_algebraic_independent_images le_rfl] at this
    obtain ⟨K, n, γ, hn, hsK, h_cont_63, h_mem_88, h_lt_128, h_arg_12948⟩ := happ (Finset.univ.image a0)
    have h_mem_275 : ∀ i, a0 i ∈ K := fun i => hsK _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have h_loc_8673 : ∀ m : ℕ, ∀ a ∈ K, (γ ^ m) a ∈ K := by
      intro m
      induction m with
      | zero => intro a ha; simpa using ha
      | succ m ih => intro a ha; rw [pow_succ, AlgEquiv.mul_apply]; exact ih _ (h_mem_88 a ha)
    have h_loc_11743 : ∀ m : ℕ, b.TranslatedFrame (⇑(γ ^ m)) b := by
      intro m
      induction m with
      | zero => intro a; simp
      | succ m ih => intro a; rw [pow_succ, AlgEquiv.mul_apply, ← ih (γ a)]; exact h_cont_63 a
    have hdm : ∀ m : ℕ, μ (∑ j, p j • e j - ∑ i, (γ ^ m) (a0 i) • x i) = d := by
      intro m
      rw [hd, hD, hD, hinv (γ ^ m) (h_loc_11743 m) (fun j => p j - ∑ i, a0 i * g i j)]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      rw [map_sub, map_sum, alg_equiv_fixes_base _ (h_loc_6042 j)]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, alg_equiv_fixes_base _ (h_loc_11898 i j)]
    have form_nonneg_of_mem : (n : Ω) ≠ 0 := by
      intro h
      have h1 := bounded_field_representation_one n hn.ne'
      rw [h, map_zero] at h1
      exact zero_ne_one h1
    set h_loc_20560 : Fin k → Ω := fun i => (n : Ω)⁻¹ * ∑ m ∈ Finset.range n, (γ ^ m) (a0 i)
    have h_mem_2200 : ∀ i, h_loc_20560 i ∈ K := fun i =>
      mul_mem (inv_mem (natCast_mem K n)) (sum_mem fun m _ => h_loc_8673 m _ (h_mem_275 i))
    have h_loc_18667 : ∀ i, γ (h_loc_20560 i) = h_loc_20560 i := by
      intro i
      simp only [h_loc_20560, map_mul, map_inv₀, map_natCast, map_sum]
      congr 1
      have h1 : ∀ m : ℕ, γ ((γ ^ m) (a0 i)) = (γ ^ (m + 1)) (a0 i) := by
        intro m; rw [pow_succ', AlgEquiv.mul_apply]
      simp_rw [h1]
      have e1 := Finset.sum_range_succ' (fun m => (γ ^ m) (a0 i)) n
      have e2 := Finset.sum_range_succ (fun m => (γ ^ m) (a0 i)) n
      simp only [pow_zero, AlgEquiv.one_apply, h_lt_128 _ (h_mem_275 i)] at e1 e2
      linear_combination e2 - e1
    have h_le_3420 : μ (∑ j, p j • e j - ∑ i, h_loc_20560 i • x i) ≤ d := by
      have int_109 : ∀ j, p j - ∑ i, h_loc_20560 i * g i j =
          (n : Ω)⁻¹ * ∑ m ∈ Finset.range n, (p j - ∑ i, (γ ^ m) (a0 i) * g i j) := by
        intro j
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub,
          ← mul_assoc, inv_mul_cancel₀ form_nonneg_of_mem, one_mul, Finset.sum_comm, Finset.mul_sum]
        simp only [h_loc_20560, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      have hsum : ∑ j, p j • e j - ∑ i, h_loc_20560 i • x i =
          (n : Ω)⁻¹ • ∑ m ∈ Finset.range n, (∑ j, p j • e j - ∑ i, (γ ^ m) (a0 i) • x i) := by
        simp only [hD, int_109, mul_smul, Finset.sum_smul, Finset.smul_sum]
        rw [Finset.sum_comm]
      rw [hsum, hU.smul _ _ (Submodule.sum_mem _ fun m _ => W.sub_mem (h_le_6316 p) (hUW (h_mem_1572 _))),
        map_inv₀, bounded_field_representation_one n hn.ne', inv_one, one_mul]
      refine (hU.bound_of_disjoint_prime_supports _ _ fun m => W.sub_mem (h_le_6316 p) (hUW (h_mem_1572 _))).trans (Finset.sup_le fun m _ => ?_)
      rw [hdm m]
    set C := Finset.univ.sup fun i => μ (x i)
    set ε := d / (C + 1) with hε
    have h_lt_1201 : 0 < ε := div_pos h_loc_9470 (by positivity)
    choose a' h_loc_3328 h_arg_8388 using fun i => h_arg_12948 (h_loc_20560 i) (h_mem_2200 i) (h_loc_18667 i) ε h_lt_1201
    set adjoin_image_eq_top_of_base_change : Fin r → Ω := fun j => p j - ∑ i, a' i * g i j
    have h_mem_2511 : ∀ j, adjoin_image_eq_top_of_base_change j ∈ N.1 := fun j =>
      sub_mem (h_loc_6042 j) (sum_mem fun i _ => mul_mem (h_loc_3328 i) (h_loc_11898 i j))
    have h_loc_17801 : ∀ j : Fin r, k + 1 ≤ j.1 → adjoin_image_eq_top_of_base_change j = 0 := by
      intro j hj
      have hjk : j ≠ transfer_of_algebraic_independent_images := fun h => by rw [h] at hj; simp [transfer_of_algebraic_independent_images] at hj
      simp [adjoin_image_eq_top_of_base_change, p, hjk, fun i => hg0 i j (by omega)]
    set definable_bounded_exists := ∑ j, adjoin_image_eq_top_of_base_change j • e j
    have h_loc_7790 : definable_bounded_exists = ∑ j, p j • e j - ∑ i, a' i • x i := (hD a').symm
    have h_mem_1084 : definable_bounded_exists ∈ W := h_le_6316 adjoin_image_eq_top_of_base_change
    have h_le_4904 : ∀ u ∈ U, d ≤ μ (definable_bounded_exists + u) := by
      intro u hu
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hu
      have h1 := hbu (∑ i, (a' i - c i) • x i) (h_mem_1572 _)
      have h2 : ∑ j, p j • e j - ∑ i, (a' i - c i) • x i = definable_bounded_exists + ∑ i, c i • x i := by
        rw [h_loc_7790]; simp only [sub_smul, Finset.sum_sub_distrib]; abel
      rw [h2] at h1
      exact h1
    have h_le_5042 : μ definable_bounded_exists ≤ d := by
      have h1 : definable_bounded_exists = (∑ j, p j • e j - ∑ i, h_loc_20560 i • x i) + ∑ i, (h_loc_20560 i - a' i) • x i := by
        rw [h_loc_7790]; simp only [sub_smul, Finset.sum_sub_distrib]; abel
      rw [h1]
      refine (hU.add_le _ (W.sub_mem (h_le_6316 p) (hUW (h_mem_1572 _))) _ (hUW (h_mem_1572 _))).trans (max_le h_le_3420 ?_)
      rw [h_loc_20591]
      refine Finset.sup_le fun i _ => ?_
      calc b.1 (h_loc_20560 i - a' i) * μ (∑ j, g i j • e j) ≤ ε * C :=
            mul_le_mul' (h_arg_8388 i).le (Finset.le_sup (f := fun i => μ (x i)) (Finset.mem_univ i))
        _ ≤ d := by
          rw [hε, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          exact mul_le_mul_right le_self_add d
    have h_le_1432 : ∀ u ∈ U, μ definable_bounded_exists ≤ μ (definable_bounded_exists + u) := fun u hu => h_le_5042.trans (h_le_4904 u hu)
    have h_ne_zero_1192 : definable_bounded_exists ≠ 0 := by
      intro h0
      have h1 := h_le_4904 0 U.zero_mem
      rw [h0, add_zero, hU.map_zero_1] at h1
      exact (not_le.mpr h_loc_9470) h1
    refine ⟨Fin.snoc g adjoin_image_eq_top_of_base_change, ?_, ?_, ?_, ?_⟩
    · intro i j
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using h_mem_2511 j
      · simpa using h_loc_11898 i j
    · intro i j hj
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using h_loc_17801 j hj
      · simpa using hg0 i j (by omega)
    · intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using h_ne_zero_1192
      · simpa using hgne i
    · intro a
      rw [Fin.sum_univ_castSucc, sup_fin_succ_2]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [← h_loc_20591 fun i => a (Fin.castSucc i)]
      set c := a (Fin.last k)
      change μ (∑ i, a (Fin.castSucc i) • x i + c • definable_bounded_exists) = max (μ (∑ i, a (Fin.castSucc i) • x i)) (b.1 c * μ definable_bounded_exists)
      by_cases hc0 : c = 0
      · rw [hc0, zero_smul, add_zero, map_zero, zero_mul, max_eq_left (by positivity)]
      have hcs : c • ∑ i, (c⁻¹ * a (Fin.castSucc i)) • x i = ∑ i, a (Fin.castSucc i) • x i := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
      have hrw : ∑ i, a (Fin.castSucc i) • x i + c • definable_bounded_exists =
          c • (definable_bounded_exists + ∑ i, (c⁻¹ * a (Fin.castSucc i)) • x i) := by
        rw [smul_add, hcs, add_comm]
      have hlo_120 : b.1 c * μ (∑ i, (c⁻¹ * a (Fin.castSucc i)) • x i) = μ (∑ i, a (Fin.castSucc i) • x i) := by
        rw [← hU.smul c _ (hUW (h_mem_1572 _)), hcs]
      rw [hrw, hU.smul c _ (W.add_mem h_mem_1084 (hUW (h_mem_1572 _))), hU.norm_add_eq_max_of_minimal hUW h_mem_1084 h_le_1432 (h_mem_1572 _),
        mul_max_of_nonneg _ _ (by positivity), hlo_120, max_comm]

end w_arith.IntermediateFieldIndependence_2.IndependentSpans
