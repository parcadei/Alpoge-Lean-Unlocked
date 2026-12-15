import P.Core_M30414

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Val.PolynomialValuation_1

open Polynomial
open scoped NNReal

theorem prod_max_pow_eq {ι Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (S : Finset ι) (δ : ι → Γ)
    (τ ρ : Γ) (m : ℕ) (hI : ∀ l ∈ S, δ l ≤ τ → δ l ≤ ρ) (blo_104 : ∀ l ∈ S, ¬δ l ≤ τ → ρ ≤ δ l) :
    ∏ l ∈ S, max ρ (δ l) ^ m =
      ρ ^ ((S.filter fun l => δ l ≤ τ).card * m) * ∏ l ∈ S.filter (fun l => ¬δ l ≤ τ), δ l ^ m := by
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun l => δ l ≤ τ)]
  congr 1
  · rw [Finset.prod_congr rfl (g := fun _ => ρ ^ m) fun l hl => by
      rw [Finset.mem_filter] at hl
      rw [max_eq_left (hI l hl.1 hl.2)], Finset.prod_const, ← pow_mul, mul_comm]
  · refine Finset.prod_congr rfl fun l hl => ?_
    rw [Finset.mem_filter] at hl
    rw [max_eq_right (blo_104 l hl.1 hl.2)]

theorem le_of_mul_le_mul_left_ne_zero {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {a b c : Γ} (hc : c ≠ 0)
    (h : c * a ≤ c * b) : a ≤ b := by
  have h' : c⁻¹ * (c * a) ≤ c⁻¹ * (c * b) := by gcongr
  simpa [inv_mul_cancel_left₀ hc] using h'

theorem abelian_variety_field_bound {ι Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (S : Finset ι) (δ : ι → Γ)
    (τ γ : Γ) (m j : ℕ) (hδ : ∀ l ∈ S, δ l ≠ 0) (hS : S.Nonempty)
    (exists_weighted_homogeneous_monic_relation : γ ≠ 0 → j ≤ S.card * m)
    (H : ∀ j' ∈ S, γ * δ j' ^ j ≤ ∏ l ∈ S, max (δ j') (δ l) ^ m) :
    γ * τ ^ j ≤ ∏ l ∈ S, max τ (δ l) ^ m := by
  by_cases hγ : γ = 0
  · rw [hγ, zero_mul]; exact zero_le
  set I := S.filter fun l => δ l ≤ τ with h_arg_6165
  set J := S.filter fun l => ¬δ l ≤ τ with h_loc_2352
  set P := ∏ l ∈ J, δ l ^ m with h_loc_20177
  have h_mem_1844 : ∏ l ∈ S, max τ (δ l) ^ m = τ ^ (I.card * m) * P :=
    prod_max_pow_eq S δ τ τ m (fun _ _ h => h) (fun _ _ h => (not_le.mp h).le)
  rw [h_mem_1844]
  by_cases hA : J.Nonempty ∧ I.card * m ≤ j
  · obtain ⟨h_exists_25, hle⟩ := hA
    obtain ⟨j', h_arg_3055, stable_subspace_of_commuting_span⟩ := J.exists_min_image δ h_exists_25
    have h_mem_889 : j' ∈ S := (Finset.mem_filter.mp h_arg_3055).1
    have h_le_5603 : τ ≤ δ j' := (not_le.mp (Finset.mem_filter.mp h_arg_3055).2).le
    have hsplit : ∏ l ∈ S, max (δ j') (δ l) ^ m = δ j' ^ (I.card * m) * P :=
      prod_max_pow_eq S δ τ (δ j') m (fun _ _ h => h.trans h_le_5603)
        (fun l hl h => stable_subspace_of_commuting_span l (Finset.mem_filter.mpr ⟨hl, h⟩))
    have H' := H j' h_mem_889
    rw [hsplit] at H'
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hle
    have eva_108 : δ j' ^ (I.card * m) ≠ 0 := pow_ne_zero _ (hδ j' h_mem_889)
    have h1 : γ * δ j' ^ e ≤ P := by
      rw [pow_add] at H'
      have : δ j' ^ (I.card * m) * (γ * δ j' ^ e) ≤ δ j' ^ (I.card * m) * P := by
        calc δ j' ^ (I.card * m) * (γ * δ j' ^ e) = γ * (δ j' ^ (I.card * m) * δ j' ^ e) := by
              rw [mul_left_comm]
          _ ≤ δ j' ^ (I.card * m) * P := H'
      exact le_of_mul_le_mul_left_ne_zero eva_108 this
    calc γ * τ ^ (I.card * m + e) = τ ^ (I.card * m) * (γ * τ ^ e) := by rw [pow_add]; ac_rfl
      _ ≤ τ ^ (I.card * m) * (γ * δ j' ^ e) := by gcongr
      _ ≤ τ ^ (I.card * m) * P := by gcongr
  · have hIn : I.Nonempty := by
      by_contra hI
      rw [Finset.not_nonempty_iff_eq_empty] at hI
      apply hA
      refine ⟨?_, by rw [hI]; simp⟩
      obtain ⟨l, hl⟩ := hS
      by_cases h : δ l ≤ τ
      · exact absurd (Finset.mem_filter.mpr ⟨hl, h⟩) (hI ▸ Finset.notMem_empty l)
      · exact ⟨l, Finset.mem_filter.mpr ⟨hl, h⟩⟩
    have hle : j ≤ I.card * m := by
      by_cases h_exists_25 : J.Nonempty
      · exact (not_le.mp fun h => hA ⟨h_exists_25, h⟩).le
      · rw [Finset.not_nonempty_iff_eq_empty] at h_exists_25
        have hIS : I = S := by
          rw [h_arg_6165, Finset.filter_eq_self]
          intro l hl
          by_contra h
          have : l ∈ J := Finset.mem_filter.mpr ⟨hl, h⟩
          rw [h_exists_25] at this
          exact Finset.notMem_empty l this
        rw [hIS]; exact exists_weighted_homogeneous_monic_relation hγ
    obtain ⟨j', h_arg_11763, hmax⟩ := I.exists_max_image δ hIn
    have h_mem_889 : j' ∈ S := (Finset.mem_filter.mp h_arg_11763).1
    have h_le_4162 : δ j' ≤ τ := (Finset.mem_filter.mp h_arg_11763).2
    have hsplit : ∏ l ∈ S, max (δ j') (δ l) ^ m = δ j' ^ (I.card * m) * P :=
      prod_max_pow_eq S δ τ (δ j') m (fun l hl h => hmax l (Finset.mem_filter.mpr ⟨hl, h⟩))
        (fun _ _ h => h_le_4162.trans (not_le.mp h).le)
    have H' := H j' h_mem_889
    rw [hsplit] at H'
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hle
    rw [he] at H' ⊢
    have h1 : γ ≤ δ j' ^ e * P := by
      have : δ j' ^ j * γ ≤ δ j' ^ j * (δ j' ^ e * P) := by
        calc δ j' ^ j * γ = γ * δ j' ^ j := mul_comm _ _
          _ ≤ δ j' ^ (j + e) * P := H'
          _ = δ j' ^ j * (δ j' ^ e * P) := by rw [pow_add, mul_assoc]
      exact le_of_mul_le_mul_left_ne_zero (pow_ne_zero _ (hδ j' h_mem_889)) this
    calc γ * τ ^ j ≤ δ j' ^ e * P * τ ^ j := by gcongr
      _ ≤ τ ^ e * P * τ ^ j := by gcongr
      _ = τ ^ (j + e) * P := by rw [pow_add]; ac_rfl

theorem valuation_le_iff_map_le {k K : Type} [Field k] [Field K] [Algebra k K] (β : Valuation k ℝ≥0)
    (V : ValuationSubring K) (hV : ∀ a, algebraMap k K a ∈ V ↔ β a ≤ 1) (a a' : k) :
    β a ≤ β a' ↔ V.valuation (algebraMap k K a) ≤ V.valuation (algebraMap k K a') := by
  by_cases ha' : a' = 0
  · subst ha'
    simp
  have h1 : β a' ≠ 0 := (Valuation.ne_zero_iff β).mpr ha'
  have h2 : V.valuation (algebraMap k K a') ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr ((map_ne_zero_iff _ (algebraMap k K).injective).mpr ha')
  rw [← div_le_one₀ (pos_iff_ne_zero.mpr h1), ← Valuation.map_div, ← hV,
    ← V.valuation_le_one_iff, map_div₀, Valuation.map_div, div_le_one₀ (pos_iff_ne_zero.mpr h2)]

theorem valuation_sub_eq_max_1 {k K : Type} [Field k] [Field K] [Algebra k K] (V : ValuationSubring K) (x : K)
    (c c' : k) (h_loc_19040 : V.valuation (x - algebraMap k K c) ≤ V.valuation (x - algebraMap k K c')) :
    V.valuation (x - algebraMap k K c') =
      max (V.valuation (x - algebraMap k K c)) (V.valuation (algebraMap k K (c - c'))) := by
  have he : x - algebraMap k K c' = (x - algebraMap k K c) + algebraMap k K (c - c') := by
    rw [map_sub]; ring
  rw [he]
  by_cases h : V.valuation (x - algebraMap k K c) = V.valuation (algebraMap k K (c - c'))
  · rw [← h, max_self]
    refine le_antisymm ?_ ?_
    · exact (Valuation.map_add _ _ _).trans (by rw [← h, max_self])
    · rw [← he]; exact h_loc_19040
  · exact Valuation.map_add_of_distinct_val _ h

theorem aeval_eq_taylor_sum {k K : Type} [Field k] [Field K] [Algebra k K] (x : K) (c : k) (p : k[X]) :
    aeval x p = ∑ j ∈ Finset.range ((taylor c p).natDegree + 1),
      algebraMap k K ((taylor c p).coeff j) * (x - algebraMap k K c) ^ j := by
  have h : aeval x p = aeval (x - algebraMap k K c) (taylor c p) := by
    rw [taylor_apply, aeval_comp]; simp
  rw [h, aeval_eq_sum_range]
  simp only [Algebra.smul_def]

end w_arith.ValuedFieldExtensions_5.Val.PolynomialValuation_1

namespace w_arith.ValuedFieldExtensions_5.Val

open Polynomial PolynomialValuation_1
open scoped NNReal

theorem absolute_value_valuation_compatibility_holds_1 : vanishing_bound_abs_value_valuation_compatibility := by
  intro hPL k K _ _ _ β V x s m b i p hV hb hs hx exists_weighted_homogeneous_monic_relation h_loc_19040 h_loc_17349
  set t := x - algebraMap k K (b i) with h_arg_10601
  set S := Finset.univ.erase i with h_loc_17124
  set q := taylor (b i) p with h_arg_1052
  have ht : t ≠ 0 := sub_ne_zero.mpr (hx _)
  have hne_101 : ∀ l ∈ S, b i - b l ≠ 0 := fun l hl =>
    sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hl).1 (hb h).symm
  have hSc : S.card = s - 1 := by
    rw [h_loc_17124, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hSn : S.Nonempty := by
    rw [← Finset.card_pos, hSc]; omega
  have hD : ∀ l, x - algebraMap k K (b l) ≠ 0 := fun l => sub_ne_zero.mpr (hx _)
  have h_loc_22464 : V.valuation ((∏ l ∈ S, (x - algebraMap k K (b l))) ^ m) =
      ∏ l ∈ S, max (V.valuation t) (V.valuation (algebraMap k K (b i - b l))) ^ m := by
    rw [map_pow, map_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [valuation_sub_eq_max_1 V x (b i) (b l) (h_loc_19040 l)]
  have h_loc_14352 : (∏ l ∈ S, (x - algebraMap k K (b l))) ^ m ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun l _ => hD l)
  rw [← V.valuation_le_one_iff, map_div₀, div_le_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr h_loc_14352)),
    h_loc_22464, aeval_eq_taylor_sum x (b i) p]
  refine Valuation.map_sum_le _ fun j hj => ?_
  rw [map_mul, map_pow]
  refine abelian_variety_field_bound S (fun l => V.valuation (algebraMap k K (b i - b l))) (V.valuation t) (V.valuation (algebraMap k K (q.coeff j))) m j
    (fun l hl => (Valuation.ne_zero_iff _).mpr ((map_ne_zero_iff _ (algebraMap k K).injective).mpr (hne_101 l hl)))
    hSn ?_ ?_
  · intro hγ
    have hc : q.coeff j ≠ 0 := fun h => hγ (by rw [h, map_zero, map_zero])
    have := le_natDegree_of_ne_zero hc
    rw [h_arg_1052, natDegree_taylor] at this
    rw [hSc]; omega
  · intro j' hj'
    have h_ne_46 : j' ≠ i := (Finset.mem_erase.mp hj').1
    set d := b i - b j' with h_arg_3825
    have hd : d ≠ 0 := hne_101 j' hj'
    have hρ : (0 : ℝ) < (β d : ℝ) := by
      rw [NNReal.coe_pos, pos_iff_ne_zero]; exact (Valuation.ne_zero_iff β).mpr hd
    have hc := (hPL k β (b i) (β d) hρ).coeff p j
    have hg := h_loc_17349 j' h_ne_46
    set e : k → k := fun a => if β d ≤ β a then a else d with h_arg_11472
    have he : ∀ a, β (e a) = max (β d) (β a) := fun a => by
      by_cases h : β d ≤ β a
      · simp [h_arg_11472, h]
      · simp [h_arg_11472, h, max_eq_left (not_le.mp h).le]
    have h_loc_20351 : ∀ a, V.valuation (algebraMap k K (e a)) = max (V.valuation (algebraMap k K d)) (V.valuation (algebraMap k K a)) := fun a => by
      by_cases h : β d ≤ β a
      · have h' := (valuation_le_iff_map_le β V hV d a).mp h
        simp [h_arg_11472, h, h']
      · have h' : ¬ V.valuation (algebraMap k K d) ≤ V.valuation (algebraMap k K a) := fun h' => h ((valuation_le_iff_map_le β V hV d a).mpr h')
        simp [h_arg_11472, h, max_eq_left (not_le.mp h').le]
    have hR : β (q.coeff j * d ^ j) ≤ β (∏ l ∈ S, e (b i - b l) ^ m) := by
      have h1 : ((β (q.coeff j) * β d ^ j : ℝ≥0) : ℝ) ≤ ((∏ l ∈ S, max (β d) (β (b i - b l))) ^ m : ℝ≥0) := by
        push_cast
        exact hc.trans (by exact_mod_cast hg)
      rw [map_mul, map_pow, map_prod]
      simp only [map_pow, he]
      rw [Finset.prod_pow]
      exact_mod_cast h1
    have hV' := (valuation_le_iff_map_le β V hV _ _).mp hR
    simp only [map_mul, map_pow, map_prod] at hV'
    simpa only [h_loc_20351] using hV'

end w_arith.ValuedFieldExtensions_5.Val
