module
public import P.IntermediateValuationConditionHolds_M50325

@[expose] public section

namespace w_arith.AbelianHeights_1

open Module

section Trace

variable {K N : Type*} [Field K] [Field N]

private lemma mem_comap_iff_valuation_le_one (h_arg_13499 : ValuationSubring N) (f : K →+* N) (x : K) :
    x ∈ h_arg_13499.comap f ↔ h_arg_13499.valuation (f x) ≤ 1 := by
  rw [ValuationSubring.mem_comap, ValuationSubring.valuation_le_one_iff]

private lemma is_unit_comap_iff_valuation_eq_one (h_arg_13499 : ValuationSubring N) (f : K →+* N) (b : h_arg_13499.comap f) :
    IsUnit b ↔ h_arg_13499.valuation (f b) = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 := (mem_comap_iff_valuation_le_one h_arg_13499 f _).1 (u : h_arg_13499.comap f).2
    have h2 := (mem_comap_iff_valuation_le_one h_arg_13499 f _).1
      ((u⁻¹ : (h_arg_13499.comap f)ˣ) : h_arg_13499.comap f).2
    have hmul : (u : h_arg_13499.comap f) * ((u⁻¹ : (h_arg_13499.comap f)ˣ) : h_arg_13499.comap f) = 1 := u.mul_inv
    have h3 := congrArg (fun z : h_arg_13499.comap f => h_arg_13499.valuation (f (z : K))) hmul
    simp only [MulMemClass.coe_mul, OneMemClass.coe_one, map_mul, map_one] at h3
    refine le_antisymm h1 ?_
    calc (1 : h_arg_13499.ValueGroup) = _ := h3.symm
      _ ≤ h_arg_13499.valuation (f ((u : h_arg_13499.comap f) : K)) * 1 := by gcongr
      _ = _ := mul_one _
  · intro h
    have analytic_polynomial_condition_of_special_linear : (b : K) ≠ 0 := by
      intro h0
      rw [h0, map_zero, map_zero] at h
      exact zero_ne_one h
    have hinv : (b : K)⁻¹ ∈ h_arg_13499.comap f := by
      rw [mem_comap_iff_valuation_le_one, map_inv₀, map_inv₀, h, inv_one]
    have hm : b * ⟨_, hinv⟩ = 1 := Subtype.ext (by simp [mul_inv_cancel₀ analytic_polynomial_condition_of_special_linear])
    exact ⟨⟨b, ⟨_, hinv⟩, hm, by rw [mul_comm]; exact hm⟩, rfl⟩

private lemma valuation_power_cofinality (h_arg_13499 : ValuationSubring N) (f : K →+* N)
    (hA : IsDiscreteValuationRing (h_arg_13499.comap f)) :
    ∃ p : K, p ≠ 0 ∧ h_arg_13499.valuation (f p) < 1 ∧ ∀ c : K, c ≠ 0 → h_arg_13499.valuation (f c) ≤ 1 →
      ∃ m : ℕ, h_arg_13499.valuation (f c) = h_arg_13499.valuation (f p) ^ m := by
  have := hA
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (h_arg_13499.comap f)
  refine ⟨π, fun h => hπ.ne_zero (Subtype.ext (by simpa using h)), ?_, ?_⟩
  · exact lt_of_le_of_ne ((mem_comap_iff_valuation_le_one h_arg_13499 f _).1 π.2)
      (fun h => hπ.not_isUnit ((is_unit_comap_iff_valuation_eq_one h_arg_13499 f π).2 h))
  · intro c hc hc1
    have h_loc_24499 : c ∈ h_arg_13499.comap f := (mem_comap_iff_valuation_le_one h_arg_13499 f c).2 hc1
    obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (x := (⟨c, h_loc_24499⟩ : h_arg_13499.comap f)) (fun h => hc (by simpa using congrArg Subtype.val h)) hπ
    have hu1 := (is_unit_comap_iff_valuation_eq_one h_arg_13499 f (u : h_arg_13499.comap f)).1 u.isUnit
    have h3 := congrArg (fun z : h_arg_13499.comap f => h_arg_13499.valuation (f (z : K))) hu
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, map_mul, map_pow] at h3
    refine ⟨m, ?_⟩
    calc h_arg_13499.valuation (f c) = _ := h3
      _ = _ := by rw [hu1, one_mul]

end Trace

section Independence

variable {F N : Type*} [Field F] [Field N] [Algebra F N]

private lemma linear_independent_of_distinct_valuations (h_arg_13499 : ValuationSubring N) {ι : Type*}
    (x : ι → N) (hx : ∀ i, x i ≠ 0)
    (hd : ∀ i j (a b : F), a ≠ 0 → b ≠ 0 →
      h_arg_13499.valuation (algebraMap F N a * x i) = h_arg_13499.valuation (algebraMap F N b * x j) → i = j) :
    LinearIndependent F x := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum i hi
  by_contra hgi
  have h_loc_5629 : ∀ j, g j • x j = algebraMap F N (g j) * x j := fun j => Algebra.smul_def _ _
  set t := s.filter (fun j => g j ≠ 0) with ht
  have exists_strip_exp_power : i ∈ t := Finset.mem_filter.2 ⟨hi, hgi⟩
  obtain ⟨k, prime_condition_of_integral_matrix, h_arg_5432⟩ :=
    t.exists_max_image (fun j => h_arg_13499.valuation (algebraMap F N (g j) * x j)) ⟨i, exists_strip_exp_power⟩
  have hk : g k ≠ 0 := (Finset.mem_filter.1 prime_condition_of_integral_matrix).2
  have h_loc_19716 : ∑ j ∈ t, algebraMap F N (g j) * x j = 0 := by
    simp_rw [h_loc_5629] at hsum
    rw [← hsum, ht, Finset.sum_filter_of_ne]
    intro j _ hj h0
    exact hj (by rw [h0, map_zero, zero_mul])
  have matrix_comparison_of_local_data : h_arg_13499.valuation (algebraMap F N (g k) * x k) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (mul_ne_zero ((map_ne_zero _).2 hk) (hx k))
  have h_mem_588 : h_arg_13499.valuation (∑ j ∈ t.erase k, algebraMap F N (g j) * x j) <
      h_arg_13499.valuation (algebraMap F N (g k) * x k) := by
    refine Valuation.map_sum_lt _ matrix_comparison_of_local_data (fun j hj => lt_of_le_of_ne ?_ ?_)
    · exact h_arg_5432 j (Finset.mem_of_mem_erase hj)
    · intro h
      exact Finset.ne_of_mem_erase hj
        (hd j k (g j) (g k) (Finset.mem_filter.1 (Finset.mem_of_mem_erase hj)).2 hk h)
  rw [← Finset.add_sum_erase t _ prime_condition_of_integral_matrix] at h_loc_19716
  have := Valuation.map_add_eq_of_lt_left _ h_mem_588
  rw [h_loc_19716, map_zero] at this
  exact matrix_comparison_of_local_data this.symm

private lemma valuation_pow_of_collision (h_arg_13499 : ValuationSubring N) {x : N} (hx : x ≠ 0) (a b : F)
    (hb : b ≠ 0) (i d : ℕ)
    (h : h_arg_13499.valuation (algebraMap F N a * x ^ i) = h_arg_13499.valuation (algebraMap F N b * x ^ (i + d))) :
    h_arg_13499.valuation (x ^ d) = h_arg_13499.valuation (algebraMap F N (a / b)) := by
  have hxi : h_arg_13499.valuation (x ^ i) ≠ 0 := (Valuation.ne_zero_iff _).2 (pow_ne_zero _ hx)
  have hb' : h_arg_13499.valuation (algebraMap F N b) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hb)
  simp only [pow_add, map_mul] at h
  rw [← mul_assoc, mul_right_comm (h_arg_13499.valuation (algebraMap F N b))] at h
  have h2 := mul_right_cancel₀ hxi h
  rw [map_div₀, map_div₀, h2, mul_div_cancel_left₀ _ hb']

private lemma exists_power_valuation_eq_base [FiniteDimensional F N] (h_arg_13499 : ValuationSubring N) {x : N}
    (hx : x ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ ∃ a : F, a ≠ 0 ∧ h_arg_13499.valuation (x ^ k) = h_arg_13499.valuation (algebraMap F N a) := by
  by_contra hno
  push Not at hno
  have hli : LinearIndependent F (fun i : Fin (finrank F N + 1) => x ^ (i : ℕ)) := by
    refine linear_independent_of_distinct_valuations h_arg_13499 _ (fun i => pow_ne_zero _ hx) ?_
    intro i j a b ha hb h
    by_contra hij
    rcases lt_or_gt_of_ne (Fin.val_injective.ne hij) with hlt | hlt
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
      rw [hd, add_assoc] at h
      exact hno (d + 1) (Nat.succ_pos d) (a / b) (div_ne_zero ha hb)
        (valuation_pow_of_collision h_arg_13499 hx a b hb _ _ h)
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
      rw [hd, add_assoc] at h
      exact hno (d + 1) (Nat.succ_pos d) (b / a) (div_ne_zero hb ha)
        (valuation_pow_of_collision h_arg_13499 hx b a ha _ _ h.symm)
  have := hli.fintype_card_le_finrank
  simp at this

end Independence

private theorem discrete_valuation_on_intermediate_field {L' N : Type} [Field L'] [Field N]
    [Algebra L' N] (F : IntermediateField L' N) (h_arg_13499 : ValuationSubring N) [FiniteDimensional F N]
    (hA : IsDiscreteValuationRing (h_arg_13499.comap (algebraMap F N)))
    (E : IntermediateField L' N) (hFE : F ≤ E) :
    IsDiscreteValuationRing (h_arg_13499.comap (algebraMap E N)) := by
  classical
  obtain ⟨p, hp0, hp1, h_loc_17082⟩ := valuation_power_cofinality h_arg_13499 (algebraMap F N) hA
  set P : N := algebraMap F N p with hP
  have hP0 : h_arg_13499.valuation P ≠ 0 := (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hp0)
  have h_ne_zero_828 : P ∈ E := hFE p.2
  have dimension_eq : ∀ c : F, c ≠ 0 → h_arg_13499.valuation (algebraMap F N c) < 1 →
      h_arg_13499.valuation (algebraMap F N c) ≤ h_arg_13499.valuation P := by
    intro c hc hc1
    obtain ⟨m, hm⟩ := h_loc_17082 c hc hc1.le
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · rw [hm, h0, pow_zero] at hc1
      exact absurd hc1 (lt_irrefl 1)
    · rw [hm]
      calc _ ≤ h_arg_13499.valuation P ^ 1 := pow_le_pow_right_of_le_one' hp1.le hpos
        _ = _ := pow_one _
  have hsep : ∀ γ δ : h_arg_13499.ValueGroup, h_arg_13499.valuation P ≤ γ → δ < 1 → γ < δ →
      ∀ a b : F, a ≠ 0 → b ≠ 0 →
        h_arg_13499.valuation (algebraMap F N a) * γ ≠ h_arg_13499.valuation (algebraMap F N b) * δ := by
    intro γ δ hγ hδ h_loc_24492 a b ha hb h
    have hva : h_arg_13499.valuation (algebraMap F N a) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 ha)
    have hc : h_arg_13499.valuation (algebraMap F N (b / a)) * δ = γ := by
      rw [map_div₀, map_div₀, div_mul_eq_mul_div, ← h, mul_div_cancel_left₀ _ hva]
    have hc1 : h_arg_13499.valuation (algebraMap F N (b / a)) < 1 := by
      by_contra has_independent_restrictions
      push Not at has_independent_restrictions
      have : δ ≤ γ := by
        rw [← hc]
        exact le_mul_of_one_le_left' has_independent_restrictions
      exact absurd h_loc_24492 (not_lt.2 this)
    have hcp := dimension_eq _ (div_ne_zero hb ha) hc1
    have : γ < h_arg_13499.valuation P :=
      calc γ = _ := hc.symm
        _ ≤ h_arg_13499.valuation P * δ := by gcongr
        _ < h_arg_13499.valuation P := mul_lt_of_lt_one_right (zero_lt_iff.2 hP0) hδ
    exact absurd hγ (not_le.2 this)
  set T : Set h_arg_13499.ValueGroup :=
    {γ | ∃ y ∈ E, h_arg_13499.valuation y = γ ∧ h_arg_13499.valuation P ≤ γ ∧ γ < 1} with hT
  have hTfin : T.Finite := by
    by_contra hinf
    obtain ⟨s, h_loc_23778, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (finrank F N + 1)
    have hmem : ∀ γ : s, ∃ y ∈ E, h_arg_13499.valuation y = γ ∧ h_arg_13499.valuation P ≤ γ ∧
        (γ : h_arg_13499.ValueGroup) < 1 :=
      fun γ => h_loc_23778 γ.2
    choose y h_loc_18099 hyv hyp hy1 using hmem
    have hli : LinearIndependent F y := by
      refine linear_independent_of_distinct_valuations h_arg_13499 y (fun γ h => ?_) ?_
      · have := hyv γ
        rw [h, map_zero] at this
        exact hP0 (le_antisymm (this ▸ hyp γ) zero_le)
      · intro γ δ a b ha hb h
        rw [map_mul, map_mul, hyv, hyv] at h
        rcases lt_trichotomy (γ : h_arg_13499.ValueGroup) δ with hlt | heq | hgt
        · exact absurd h (hsep _ _ (hyp γ) (hy1 δ) hlt a b ha hb)
        · exact Subtype.ext heq
        · exact absurd h.symm (hsep _ _ (hyp δ) (hy1 γ) hgt b a hb ha)
    have := hli.fintype_card_le_finrank
    simp [hcard] at this
  have h_le_7061 : h_arg_13499.valuation P ∈ T := ⟨P, h_ne_zero_828, rfl, le_rfl, hp1⟩
  obtain ⟨γ₀, ⟨ϖ, h_loc_25245, h_loc_11459, h_loc_2914, h_loc_14981⟩, hmax⟩ := Set.exists_max_image T id hTfin ⟨_, h_le_7061⟩
  have h_ne_zero_669 : γ₀ ≠ 0 := fun h => hP0 (le_antisymm (h ▸ h_loc_2914) zero_le)
  have h_ne_zero_1094 : ϖ ≠ 0 := fun h => h_ne_zero_669 (by rw [← h_loc_11459, h, map_zero])
  have h_le_2150 : ∀ y ∈ E, h_arg_13499.valuation y < 1 → h_arg_13499.valuation y ≤ γ₀ := by
    intro y hy hy1
    by_cases h_loc_15097 : h_arg_13499.valuation P ≤ h_arg_13499.valuation y
    · exact hmax _ ⟨y, hy, rfl, h_loc_15097, hy1⟩
    · exact (lt_of_not_ge h_loc_15097).le.trans h_loc_2914
  have hei_109 : ∀ y : N, y ≠ 0 → h_arg_13499.valuation y ≤ 1 → ∃ M : ℕ, γ₀ ^ M ≤ h_arg_13499.valuation y := by
    intro y hy0 hy1
    obtain ⟨k, hk, a, ha, hya⟩ := exists_power_valuation_eq_base (F := F) h_arg_13499 hy0
    rw [map_pow] at hya
    obtain ⟨m, hm⟩ := h_loc_17082 a ha (by rw [← hya]; exact pow_le_one' hy1 k)
    obtain ⟨k', hk', c, hc, h_arg_14338⟩ := exists_power_valuation_eq_base (F := F) h_arg_13499 h_ne_zero_1094
    rw [map_pow, h_loc_11459] at h_arg_14338
    have hc1 : h_arg_13499.valuation (algebraMap F N c) < 1 := by
      rw [← h_arg_14338]
      exact pow_lt_one₀ zero_le h_loc_14981 hk'.ne'
    have h_loc_21733 := dimension_eq c hc hc1
    refine ⟨k' * m, ?_⟩
    calc γ₀ ^ (k' * m) = (γ₀ ^ k') ^ m := pow_mul _ _ _
      _ ≤ h_arg_13499.valuation P ^ m := by rw [h_arg_14338]; gcongr
      _ = h_arg_13499.valuation y ^ k := by rw [← hm, hya]
      _ ≤ h_arg_13499.valuation y ^ 1 := pow_le_pow_right_of_le_one' hy1 hk
      _ = h_arg_13499.valuation y := pow_one _
  have ten_101 : ∀ y ∈ E, y ≠ 0 → h_arg_13499.valuation y ≤ 1 → ∃ n : ℕ, h_arg_13499.valuation y = γ₀ ^ n := by
    intro y h_loc_18099 hy0 hy1
    have hex : ∃ M : ℕ, ¬ h_arg_13499.valuation y ≤ γ₀ ^ (M + 1) := by
      obtain ⟨M, hM⟩ := hei_109 y hy0 hy1
      exact ⟨M, not_le.2 ((pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.2 h_ne_zero_669) h_loc_14981
        (Nat.lt_succ_self M)).trans_le hM)⟩
    refine ⟨Nat.find hex, ?_⟩
    set n := Nat.find hex with hn
    have projection_app_unit : h_arg_13499.valuation y ≤ γ₀ ^ n := by
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · rw [h0, pow_zero]
        exact hy1
      · obtain ⟨n', hn'⟩ := Nat.exists_eq_add_of_lt hpos
        have := Nat.find_min hex (show n' < Nat.find hex by omega)
        rw [not_not] at this
        rw [hn', zero_add]
        exact this
    refine le_antisymm projection_app_unit (not_lt.1 fun hlt => ?_)
    have h_loc_8389 : y / ϖ ^ n ∈ E := div_mem h_loc_18099 (pow_mem h_loc_25245 n)
    have hyz : h_arg_13499.valuation y = h_arg_13499.valuation (y / ϖ ^ n) * γ₀ ^ n := by
      have h5 : h_arg_13499.valuation (y / ϖ ^ n * ϖ ^ n) = h_arg_13499.valuation y := by
        rw [div_mul_cancel₀ _ (pow_ne_zero _ h_ne_zero_1094)]
      rw [map_mul, map_pow, h_loc_11459] at h5
      exact h5.symm
    have coordinate_height_bound_one : h_arg_13499.valuation (y / ϖ ^ n) < 1 := by
      by_contra has_independent_restrictions
      push Not at has_independent_restrictions
      have : γ₀ ^ n ≤ h_arg_13499.valuation y := by
        rw [hyz]
        exact le_mul_of_one_le_left' has_independent_restrictions
      exact absurd hlt (not_lt.2 this)
    have h_loc_20654 := h_le_2150 _ h_loc_8389 coordinate_height_bound_one
    have hfin : h_arg_13499.valuation y ≤ γ₀ ^ (n + 1) := by
      rw [hyz, pow_succ']
      gcongr
    exact Nat.find_spec hex hfin
  have h_loc_5684 : (⟨ϖ, h_loc_25245⟩ : E) ∈ h_arg_13499.comap (algebraMap E N) :=
    (mem_comap_iff_valuation_le_one h_arg_13499 _ _).2 (h_loc_11459 ▸ h_loc_14981.le)
  set B := h_arg_13499.comap (algebraMap E N) with hB
  let w : B := ⟨⟨ϖ, h_loc_25245⟩, h_loc_5684⟩
  have hwv : h_arg_13499.valuation (algebraMap E N (w : E)) = γ₀ := h_loc_11459
  have h_le_3549 : ∀ b : B, h_arg_13499.valuation (algebraMap E N (b : E)) ≤ 1 :=
    fun b => (mem_comap_iff_valuation_le_one h_arg_13499 _ _).1 b.2
  have hirr : Irreducible w := by
    refine irreducible_iff.2 ⟨fun hu => ?_, fun a b hab => ?_⟩
    · rw [is_unit_comap_iff_valuation_eq_one, hwv] at hu
      exact absurd hu h_loc_14981.ne
    · by_contra h_loc_6260
      push Not at h_loc_6260
      have harnack_imaginary_part : h_arg_13499.valuation (algebraMap E N (a : E)) < 1 :=
        lt_of_le_of_ne (h_le_3549 a) (fun h => h_loc_6260.1 ((is_unit_comap_iff_valuation_eq_one h_arg_13499 _ a).2 h))
      have hb1 : h_arg_13499.valuation (algebraMap E N (b : E)) < 1 :=
        lt_of_le_of_ne (h_le_3549 b) (fun h => h_loc_6260.2 ((is_unit_comap_iff_valuation_eq_one h_arg_13499 _ b).2 h))
      have polynomial_differentiation := h_le_2150 _ (a : E).2 harnack_imaginary_part
      have hb2 := h_le_2150 _ (b : E).2 hb1
      have h3 := congrArg (fun z : B => h_arg_13499.valuation (algebraMap E N (z : E))) hab
      simp only [MulMemClass.coe_mul, map_mul] at h3
      rw [hwv] at h3
      have : γ₀ < γ₀ :=
        calc γ₀ = _ := h3
          _ ≤ γ₀ * γ₀ := mul_le_mul' polynomial_differentiation hb2
          _ < γ₀ := mul_lt_of_lt_one_right (zero_lt_iff.2 h_ne_zero_669) h_loc_14981
      exact lt_irrefl _ this
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨w, hirr, fun {x} hx => ?_⟩
  have hxE : ((x : E) : N) ∈ E := (x : E).2
  have hx0 : ((x : E) : N) ≠ 0 := by
    intro h
    apply hx
    ext
    simpa using h
  obtain ⟨n, hn⟩ := ten_101 _ hxE hx0 (h_le_3549 x)
  have hw0 : (w : E) ≠ 0 := by
    intro h
    apply h_ne_zero_1094
    simpa [w] using congrArg (fun e : E => (e : N)) h
  have hn' : h_arg_13499.valuation (algebraMap E N (x : E)) = γ₀ ^ n := hn
  have com_102 : h_arg_13499.valuation (algebraMap E N ((x : E) / (w : E) ^ n)) = 1 := by
    rw [map_div₀, map_pow, map_div₀, map_pow, hwv, hn', div_self (pow_ne_zero _ h_ne_zero_669)]
  have huB : (x : E) / (w : E) ^ n ∈ B := (mem_comap_iff_valuation_le_one h_arg_13499 _ _).2 com_102.le
  have hu : IsUnit (⟨_, huB⟩ : B) := (is_unit_comap_iff_valuation_eq_one h_arg_13499 _ _).2 com_102
  refine ⟨n, hu.unit, Subtype.ext ?_⟩
  simp only [IsUnit.unit_spec, MulMemClass.coe_mul, SubmonoidClass.coe_pow]
  field_simp

theorem valuation_intermediate_field_theorem : valuation_integrality_condition_5 := by
  intro L' N _ _ _ _ F h_arg_13499 hfin hA E hFE
  exact discrete_valuation_on_intermediate_field F h_arg_13499 hA E hFE

end w_arith.AbelianHeights_1
