module
public import P.EffectivePrimeSquareSelection_M32268
public import P.PrimeLeSqOfBounds_M03016

@[expose] public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

open AbcStatement_1 Corollaries_1

namespace effective_prime_square_selection

theorem prime_le_sq_of_bounds (J q M R C : ℕ) (x : ℝ) (hx : 0 < x) (h_monic_15 : q * R ≤ M)
    (hR : x ^ ((J : ℝ) - 1 - 1 / 2) ≤ C * R) (hM : (M : ℝ) ≤ (4 * x) ^ J)
    (hC : (4 : ℝ) ^ J * C ≤ Real.sqrt x) : (q : ℝ) ≤ x ^ 2 := by
  have hy : 0 < x ^ ((J : ℝ) - 1 - 1 / 2) := Real.rpow_pos_of_pos hx _
  have e1 : x * Real.sqrt x = x ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hx,
      Real.rpow_one]
  have hxJ : x ^ J = x ^ ((J : ℝ) - 1 - 1 / 2) * (x * Real.sqrt x) := by
    rw [e1, ← Real.rpow_add hx, ← Real.rpow_natCast]
    congr 1
    ring
  have h_loc_7298 : (q : ℝ) * R ≤ M := by exact_mod_cast h_monic_15
  have analytic_geometry : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  have h1 : (q : ℝ) * x ^ ((J : ℝ) - 1 - 1 / 2) ≤
      4 ^ J * C * (x * Real.sqrt x) * x ^ ((J : ℝ) - 1 - 1 / 2) :=
    calc (q : ℝ) * x ^ ((J : ℝ) - 1 - 1 / 2) ≤ q * (C * R) :=
          mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg _)
      _ = C * (q * R) := by ring
      _ ≤ C * M := mul_le_mul_of_nonneg_left h_loc_7298 analytic_geometry
      _ ≤ C * (4 * x) ^ J := mul_le_mul_of_nonneg_left hM analytic_geometry
      _ = 4 ^ J * C * (x * Real.sqrt x) * x ^ ((J : ℝ) - 1 - 1 / 2) := by
          rw [mul_pow, hxJ]; ring
  have h2 : (q : ℝ) ≤ 4 ^ J * C * (x * Real.sqrt x) := le_of_mul_le_mul_right h1 hy
  have hs : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  calc (q : ℝ) ≤ 4 ^ J * C * (x * Real.sqrt x) := h2
    _ ≤ Real.sqrt x * (x * Real.sqrt x) :=
        mul_le_mul_of_nonneg_right hC (mul_nonneg hx.le (Real.sqrt_nonneg x))
    _ = x * (Real.sqrt x * Real.sqrt x) := by ring
    _ = x ^ 2 := by rw [hs]; ring

end effective_prime_square_selection

open exists_distinct_prime_square_divisors effective_prime_square_selection in
theorem effective_prime_square_selection_holds : effective_prime_square_selection := by
  intro c h_loc_2468 h_loc_20917 h_loc_16225 h_loc_20798 h_loc_5159 k hk x t m hx ht hxm par_101 h_loc_22908
  set J := 60 * k with h_loc_2352
  set C := c J 1
  have hJ1 : 1 ≤ J := by omega
  have h_loc_14141 : (J : ℝ) = 60 * k := by rw [h_loc_2352]; push_cast; ring
  have h_loc_23798 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_le_3341 : (4 ^ J * C) ^ 2 ≤ x := le_trans (Nat.le_succ _) hx
  have hx1 : 1 ≤ x := le_trans (Nat.le_add_left 1 _) hx
  have h_loc_18083 : 100 ≤ t := le_trans (Nat.le_add_left 100 (J ^ 2)) ht
  have htm : t < m := squarefree_gap_lt_start m t (by omega) h_loc_22908
  classical
  set S : Finset ℕ := (Finset.Icc 1 t).filter
    (fun i => ∃ p : ℕ, p.Prime ∧ t < 10 * p ∧ p ^ 2 ∣ m + i) with hS
  have h_le_2444 : (t : ℝ) ≤ 7 * S.card := by
    have h := h_loc_20917 m t (by omega) h_loc_22908
    have h_loc_4613 : {i : ℕ | 1 ≤ i ∧ i ≤ t ∧ ∃ p : ℕ, p.Prime ∧ t < 10 * p ∧ p ^ 2 ∣ m + i} = ↑S := by
      ext i
      simp [hS, and_assoc]
    rwa [h_loc_4613, Set.ncard_coe_finset] at h
  have h_mem_1565 : ∀ i ∈ S, 1 ≤ i ∧ i ≤ t := fun i hi => Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1
  have h_le_2896 : ∀ i ∈ S, ∃ p : ℕ, p.Prime ∧ t < 10 * p ∧ p ^ 2 ∣ m + i :=
    fun i hi => (Finset.mem_filter.mp hi).2
  choose! P hPp h_loc_11712 h_loc_13041 using h_le_2896
  have h_inj_2 : Set.InjOn P ↑S := by
    intro i hi i' hi' he
    have norm_inv_two_mul_i_le_one := h_mem_1565 i hi
    have h_loc_10810 := h_mem_1565 i' hi'
    exact square_divisor_offset_unique h_loc_18083 (h_loc_11712 i hi) norm_inv_two_mul_i_le_one.1 norm_inv_two_mul_i_le_one.2 h_loc_10810.1 h_loc_10810.2 (h_loc_13041 i hi) (he ▸ h_loc_13041 i' hi')
  obtain ⟨b, h_loc_21236, h_arg_14742⟩ := h_loc_20798 J t S hJ1 (le_trans (Nat.le_add_right _ _) ht) h_mem_1565 h_le_2444
  set B := S.filter (fun i => b < i ∧ i ≤ b + J)
  have hBS : B ⊆ S := Finset.filter_subset _ _
  have h_le_2768 : 4 * k ≤ B.card := by
    have h : ((4 * k : ℕ) : ℝ) ≤ B.card := by
      rw [h_loc_14141] at h_arg_14742
      push_cast
      linarith
    exact_mod_cast h
  set s := B.image P with hs
  have h_inj_157 : Set.InjOn P ↑B := Set.InjOn.mono (Finset.coe_subset.mpr hBS) h_inj_2
  have hscard : s.card = B.card := Finset.card_image_of_injOn h_inj_157
  have h_mem_1525 : ∀ p ∈ s, p.Prime := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact hPp i (hBS hi)
  set M := ∏ j ∈ Finset.Ioc (m + b) (m + b + J), j
  have h_lt_1269 : 0 < M := Finset.prod_pos fun j hj => by
    have := (Finset.mem_Ioc.mp hj).1
    omega
  have h_mem_334 : Squarefree (∏ p ∈ s, p) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp p' hp' eva_108 => ?_)
      (fun p hp => (h_mem_1525 p hp).squarefree)
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (h_mem_1525 p hp) (h_mem_1525 p' hp')).mpr eva_108)
  have hqdvd : (∏ p ∈ s, p) ^ 2 ∣ M := by
    rw [← Finset.prod_pow, hs, Finset.prod_image h_inj_157]
    calc ∏ i ∈ B, P i ^ 2 ∣ ∏ i ∈ B, (m + i) :=
          Finset.prod_dvd_prod_of_dvd _ _ (fun i hi => h_loc_13041 i (hBS hi))
      _ = ∏ j ∈ B.image (fun i => m + i), j :=
          by rw [Finset.prod_image (fun i _ i' _ h => Nat.add_left_cancel h)]
      _ ∣ M := by
          refine Finset.prod_dvd_prod_of_subset _ _ _ (fun j hj => ?_)
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
          have := (Finset.mem_filter.mp hi).2
          rw [Finset.mem_Ioc]
          omega
  have h_loc_1568 : ((m + b : ℕ) : ℝ) ^ ((J : ℝ) - 1 - 1 / 2) ≤ C * naturalRadical_1 M := by
    have h := h_loc_2468 J hJ1 1 (m + b) (by omega)
    rwa [Nat.cast_one, one_add_one_eq_two] at h
  have h_monic_15 := h_loc_16225 M _ h_lt_1269 h_mem_334 hqdvd
  have h_le_5587 : (M : ℝ) ≤ (4 * x) ^ J := by
    have h : M ≤ (4 * x) ^ J :=
      calc M ≤ (m + b + J) ^ J := by
            have h := Finset.prod_le_pow_card (Finset.Ioc (m + b) (m + b + J)) (fun j => j) (m + b + J)
              (fun j hj => (Finset.mem_Ioc.mp hj).2)
            simpa using h
        _ ≤ (4 * x) ^ J := Nat.pow_le_pow_left (by omega) J
    exact_mod_cast h
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (0 : ℝ) ≤ (J : ℝ) - 1 - 1 / 2 := by rw [h_loc_14141]; linarith
  have h_loc_6434 : (x : ℝ) ≤ ((m + b : ℕ) : ℝ) := by exact_mod_cast (by omega : x ≤ m + b)
  have h_loc_17947 : (x : ℝ) ^ ((J : ℝ) - 1 - 1 / 2) ≤ C * naturalRadical_1 M :=
    le_trans (Real.rpow_le_rpow (Nat.cast_nonneg _) h_loc_6434 parabolic_lie_automorphism_exp_of_nilpotent_ad) h_loc_1568
  have h_loc_16694 : (4 : ℝ) ^ J * C ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact_mod_cast h_le_3341
  have hq : ((∏ p ∈ s, p : ℕ) : ℝ) ≤ (x : ℝ) ^ 2 :=
    prime_le_sq_of_bounds J _ M (naturalRadical_1 M) C x (by positivity) h_monic_15 h_loc_17947 h_le_5587 h_loc_16694
  have hq' : ∏ p ∈ s, p ≤ x ^ 2 := by exact_mod_cast hq
  obtain ⟨u, hus, hucard, h_lt_332⟩ :=
    h_loc_5159 s k (hscard ▸ h_le_2768) (fun p hp => (h_mem_1525 p hp).one_lt.le)
  have hu2 : (∏ p ∈ u, p) ^ 2 ≤ x := by
    have h : ((∏ p ∈ u, p) ^ 2) ^ 2 ≤ x ^ 2 := by
      rw [← pow_mul]
      exact le_trans h_lt_332 hq'
    exact (Nat.pow_le_pow_iff_left two_ne_zero).mp h
  set e := u.orderEmbOfFin hucard
  have hex : ∀ j : Fin k, ∃ i ∈ B, P i = e j :=
    fun j => Finset.mem_image.mp (hus (u.orderEmbOfFin_mem hucard j))
  choose I hIB hIP using hex
  refine ⟨m + b + 1, fun j => I j - b - 1, ⇑e, by omega, by omega, ?_, ?_, e.injective,
    ?_, ?_, ?_⟩
  · intro j
    have := (Finset.mem_filter.mp (hIB j)).2
    show I j - b - 1 < J
    omega
  · intro j
    rw [← hIP j]
    exact hPp _ (hBS (hIB j))
  · intro j
    rw [← hIP j]
    exact h_loc_11712 _ (hBS (hIB j))
  · calc ∏ j, e j ^ 2 = ∏ p ∈ u, p ^ 2 := by
          conv_rhs => rw [← u.image_orderEmbOfFin_univ hucard]
          rw [Finset.prod_image (fun a _ a' _ h => e.injective h)]
      _ = (∏ p ∈ u, p) ^ 2 := Finset.prod_pow _ _ _
      _ ≤ x := hu2
  · intro j
    have := (Finset.mem_filter.mp (hIB j)).2
    have h : m + b + 1 + (I j - b - 1) = m + I j := by omega
    dsimp only
    rw [h, ← hIP j]
    exact h_loc_13041 _ (hBS (hIB j))

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
