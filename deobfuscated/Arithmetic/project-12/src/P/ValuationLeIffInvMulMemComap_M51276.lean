import P.FieldValuedPoint_M60787

noncomputable section

namespace w_arith.ExtValProp

open Classical w_arith.PolyValuations w_arith.BaseValGeom IntermediateField

namespace fermionic_vacuum_relations_1

theorem eq_of_power_series_of_neg_coeff_zero {γ : Γ} (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (eta_100 γ, -sum_109 γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [eta_100, sum_109]

theorem valuation_le_iff_inv_mul_mem_comap {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : eta_100 γ = eta_100 γ') :
    γ ≤ γ' ↔ sum_109 γ' ≤ sum_109 γ := by
  have e : γ ≤ γ' ↔ toLex (eta_100 γ, -sum_109 γ) ≤ toLex (eta_100 γ', -sum_109 γ') := by
    conv_lhs => rw [eq_of_power_series_of_neg_coeff_zero h, eq_of_power_series_of_neg_coeff_zero h']
    rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rw [e, Prod.Lex.toLex_le_toLex]
  constructor
  · rintro (h1 | ⟨-, h2⟩)
    · exact absurd hl (ne_of_lt h1)
    · omega
  · intro h2
    exact Or.inr ⟨hl, by omega⟩

theorem eq_limit_of_normalized_gap {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : eta_100 γ = eta_100 γ') (ho : sum_109 γ = sum_109 γ') :
    γ = γ' := by
  rw [eq_of_power_series_of_neg_coeff_zero h, eq_of_power_series_of_neg_coeff_zero h', hl, ho]

theorem directional_orders_zero {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData p K F D) (g : F) (h : ∀ d, 0 ≤ sum_109 (S.w d g)) (d : S.Dir) :
    sum_109 (S.w d g) = 0 := by
  by_contra eva_108
  have hp := finsum_pos h ⟨d, lt_of_le_of_ne (h d) (Ne.symm eva_108)⟩ (S.fin g)
  rw [S.sum g] at hp
  exact lt_irrefl _ hp

theorem directional_family_uniform_bound {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData p K F D) (Y : Γ) (hY : Y ≠ 0) (finite_criterion_of_specialization : sum_109 Y = 0)
    (f : S.Dir → Γ) (eq_zero_of_rat_mul_integral : ∀ d, f d ≠ 0) (hf : ∀ d, f d ≤ Y) (hlg : ∀ d, eta_100 (f d) = eta_100 Y)
    (g : F) (hg0 : g ≠ 0) (hgl : eta_100 (S.wei_121 g) = eta_100 Y) (hg : ∀ d, S.w d g ≤ f d) (d : S.Dir) :
    f d = Y := by
  have hw0 : ∀ d, S.w d g ≠ 0 := fun d => by simpa using hg0
  have hwl : ∀ d, eta_100 (S.w d g) = eta_100 (f d) := fun d => by rw [S.size, hgl, hlg]
  have h1 : ∀ d, 0 ≤ sum_109 (f d) := fun d => by
    have := (valuation_le_iff_inv_mul_mem_comap (eq_zero_of_rat_mul_integral d) hY (hlg d)).mp (hf d); omega
  have h2 : ∀ d, sum_109 (f d) ≤ sum_109 (S.w d g) := fun d => (valuation_le_iff_inv_mul_mem_comap (hw0 d) (eq_zero_of_rat_mul_integral d) (hwl d)).mp (hg d)
  have h3 := directional_orders_zero S g (fun d => le_trans (h1 d) (h2 d)) d
  exact eq_limit_of_normalized_gap (eq_zero_of_rat_mul_integral d) hY (hlg d) (by have := h1 d; have := h2 d; omega)

theorem directional_valuation_bound_of_top {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (ζ : F) (X : Γ) (ht : Top S a ζ X)
    (hR : ∀ d, ¬ ∃ q, measure_regular_on D (S.w d) (S.δ d) (exi_103 a ζ q))
    (hx : ∀ d, X ^ 2 ≤ valuation_parameter_1 D (S.w d) (S.δ d) a ζ) (d : S.Dir) :
    LatticeSpanningWitness D (S.w d) (S.δ d) a ζ X :=
  ⟨hR d, le_antisymm (ht.1.2.2.2 d) (hx d), ht.2.2.2 d⟩


theorem quad_sup_eq_max {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    n746359 w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold n746359
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp
  · have h := fun i => Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
    exact max_le (max_le (h 0) (h 1)) (max_le (h 2) (h 3))

theorem valuation_eq_one_of_eighth_pow_eq_neg_one {F : Type} [Field F] (w : Valuation F Γ) (ζ : F) (hz : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← map_pow, hz, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with h1 | h1 | h1
  · exact absurd h (ne_of_lt (pow_lt_one' h1 (by norm_num)))
  · exact h1
  · exact absurd h (ne_of_gt (one_lt_pow' h1 (by norm_num)))

theorem derivation_algebra_map_mul {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (z : K) (x : F) : D (algebraMap K F z * x) = algebraMap K F z * D x := by
  rw [Derivation.leibniz, Derivation.map_algebraMap]
  simp

theorem transformed_coordinates_eq_scaled_permutation {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    ∃ (σ τ : Fin 4 → Fin 4) (c : Fin 4 → F), (∀ i, σ (τ i) = i) ∧ (∀ i, c i = 1 ∨ c i = ζ) ∧
      ∀ i, exi_103 a ζ q i = c i * a (σ i) := by
  rcases q with ⟨i, s⟩
  fin_cases i <;> cases s
  · exact ⟨![0, 1, 2, 3], ![0, 1, 2, 3], ![1, 1, 1, 1], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [exi_103, max_101, pro_100]⟩
  · exact ⟨![2, 3, 0, 1], ![2, 3, 0, 1], ![1, 1, 1, 1], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [exi_103, max_101, pro_100, exi_116]⟩
  · exact ⟨![0, 2, 1, 3], ![0, 2, 1, 3], ![1, 1, 1, 1], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [exi_103, max_101, pro_100]⟩
  · exact ⟨![1, 3, 0, 2], ![2, 0, 3, 1], ![1, 1, 1, 1], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [exi_103, max_101, pro_100, exi_116]⟩
  · exact ⟨![0, 3, 2, 1], ![0, 3, 2, 1], ![1, ζ, 1, ζ], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [exi_103, max_101, pro_100]⟩
  · exact ⟨![2, 1, 0, 3], ![2, 1, 0, 3], ![1, ζ, 1, ζ], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [exi_103, max_101, pro_100, exi_116]⟩

theorem height_twist_eq {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F)
    (hζ : w ζ = 1) (q : Fin 3 × Bool) : n746359 w (exi_103 a ζ q) = n746359 w a := by
  obtain ⟨σ, τ, c, hστ, hc, hb⟩ := transformed_coordinates_eq_scaled_permutation a ζ q
  have hw : ∀ i, w (exi_103 a ζ q i) = w (a (σ i)) := fun i => by
    rw [hb, map_mul]
    rcases hc i with h | h <;> simp [h, hζ]
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ =>
      (hw i).trans_le (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _))
  · refine Finset.sup_le fun i _ => ?_
    rw [← hστ i, ← hw]
    exact Finset.le_sup (f := fun i => w (exi_103 a ζ q i)) (Finset.mem_univ _)

theorem differential_height_twist_eq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hζ : w (algebraMap K F z) = 1)
    (q : Fin 3 × Bool) : f670928 D w (exi_103 a (algebraMap K F z) q) = f670928 D w a := by
  obtain ⟨σ, τ, c, hστ, hc, hb⟩ := transformed_coordinates_eq_scaled_permutation a (algebraMap K F z) q
  have hD : ∀ i, D (exi_103 a (algebraMap K F z) q i) = c i * D (a (σ i)) := fun i => by
    rw [hb]
    rcases hc i with h | h
    · simp [h]
    · rw [h, derivation_algebra_map_mul]
  have hw : ∀ i j, w (exi_101 D (exi_103 a (algebraMap K F z) q) i j) = w (exi_101 D a (σ i) (σ j)) :=
    fun i j => by
    have e : exi_101 D (exi_103 a (algebraMap K F z) q) i j = c i * c j * exi_101 D a (σ i) (σ j) := by
      unfold exi_101
      rw [hD i, hD j, hb i, hb j]
      ring
    rw [e, map_mul, map_mul]
    rcases hc i with h | h <;> rcases hc j with h' | h' <;> simp [h, h', hζ]
  unfold f670928
  rw [height_twist_eq w a _ hζ q]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun p _ => (hw p.1 p.2).trans_le
      (Finset.le_sup (f := fun p : Fin 4 × Fin 4 => w (exi_101 D a p.1 p.2))
        (Finset.mem_univ (σ p.1, σ p.2)))
  · refine Finset.sup_le fun p _ => ?_
    have := Finset.le_sup
      (f := fun p : Fin 4 × Fin 4 => w (exi_101 D (exi_103 a (algebraMap K F z) q) p.1 p.2))
      (Finset.mem_univ (τ p.1, τ p.2))
    calc w (exi_101 D a p.1 p.2) = w (exi_101 D (exi_103 a (algebraMap K F z) q) (τ p.1) (τ p.2)) := by
          rw [hw, hστ, hστ]
      _ ≤ _ := this

theorem wronskian_swap_1 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (i j : Fin 4) : exi_101 D b j i = - exi_101 D b i j := by
  unfold exi_101; ring


theorem valuation_summand_le_max {F : Type} [Field F] (w : Valuation F Γ) (g A B : F) (G : Γ)
    (hg : w g ≤ G) (e : g = A + B) : w A ≤ max G (w B) := by
  have h : A = g - B := by rw [e]; ring
  rw [h]
  exact (Valuation.map_sub w g B).trans (max_le_max hg le_rfl)

theorem valuation_middle_summand_le_max {F : Type} [Field F] (w : Valuation F Γ) (g A B C : F) (G : Γ)
    (hg : w g ≤ G) (e : g = A + B + C) : w B ≤ max G (max (w A) (w C)) := by
  have h : B = g - A - C := by rw [e]; ring
  rw [h]
  calc w (g - A - C) ≤ max (w (g - A)) (w C) := Valuation.map_sub w _ _
    _ ≤ max (max (w g) (w A)) (w C) := max_le_max (Valuation.map_sub w _ _) le_rfl
    _ ≤ max G (max (w A) (w C)) :=
      max_le (max_le (le_max_of_le_left hg) (le_max_of_le_right (le_max_left _ _)))
        (le_max_of_le_right (le_max_right _ _))

theorem valuation_add_sub_lt {F : Type} [Field F] (w : Valuation F Γ) (x y z : F) (g : Γ)
    (hx : w x < g) (hy : w y < g) (hz : w z < g) : w (x + y - z) < g := by
  rw [sub_eq_add_neg]
  exact Valuation.map_add_lt w (Valuation.map_add_lt w hx hy) (by rwa [Valuation.map_neg])

theorem eighth_power_relation_coordinate_bounds {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (h_loc_9582 : (8 : F) ≠ 0) (μ n m : Γ) (h0 : w (b 0) ≤ μ) (h1 : w (b 1) ≤ μ) (hμ : μ < n)
    (h2 : w (b 2) = n) (h3 : w (b 3) = n) (par_101 : w (exi_101 D b 0 2) ≤ m) (thr_100 : w (exi_101 D b 1 3) ≤ m)
    (i j : Fin 4) : w (exi_101 D b i j) ≤ m := by
  have hn : 0 < n := lt_of_le_of_lt zero_le hμ
  have h_loc_15466 : 0 < n ^ 7 := pow_pos hn 7
  have h_le_4722 : μ ^ 7 ≤ n ^ 7 := pow_le_pow_left' hμ.le 7
  have hS : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) - b 2 ^ 7 * D (b 2) = 0 := by
    have hd := congrArg D heq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.reduceSub] at hd
    have h_loc_429 : (8 : F) * (b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) -
        b 2 ^ 7 * D (b 2)) = 0 := by
      push_cast at hd
      linear_combination hd
    exact (mul_eq_zero.mp h_loc_429).resolve_left h_loc_9582
  have tendsto_inv_pow_at_top_zero : b 3 ^ 7 * exi_101 D b 0 3 = b 1 ^ 7 * exi_101 D b 0 1 + b 2 ^ 7 * exi_101 D b 0 2 := by
    unfold exi_101; linear_combination b 0 * hS - D (b 0) * heq
  have r1 : b 2 ^ 7 * exi_101 D b 1 2 = b 0 ^ 7 * exi_101 D b 1 0 + b 3 ^ 7 * exi_101 D b 1 3 := by
    unfold exi_101; linear_combination -(b 1) * hS + D (b 1) * heq
  have r2 : b 3 ^ 7 * exi_101 D b 2 3 = b 1 ^ 7 * exi_101 D b 2 1 - b 0 ^ 7 * exi_101 D b 2 0 := by
    unfold exi_101; linear_combination b 2 * hS - D (b 2) * heq
  have exists_integral_regular_representation : b 2 * exi_101 D b 0 1 = b 0 * exi_101 D b 2 1 - b 1 * exi_101 D b 2 0 := by
    unfold exi_101; ring
  have hp : ∀ i j, w (exi_101 D b j i) = w (exi_101 D b i j) := fun i j => by
    rw [wronskian_swap_1, Valuation.map_neg]
  have hs : ∀ i j, w (exi_101 D b i j) ≤ m → w (exi_101 D b j i) ≤ m := fun i j h => by rw [hp]; exact h
  have e1 : n ^ 7 * w (exi_101 D b 1 2) ≤ max (μ ^ 7 * w (exi_101 D b 0 1)) (n ^ 7 * m) := by
    have h := congrArg w r1
    rw [map_mul, map_pow, h2] at h
    rw [h]
    refine (Valuation.map_add _ _ _).trans (max_le_max ?_ ?_)
    · rw [map_mul, map_pow, hp 0 1]; exact mul_le_mul_left (pow_le_pow_left' h0 7) _
    · rw [map_mul, map_pow, h3]; exact mul_le_mul_right thr_100 _
  have e2 : n * w (exi_101 D b 0 1) ≤ μ * max (w (exi_101 D b 1 2)) m := by
    have h := congrArg w exists_integral_regular_representation
    rw [map_mul, h2] at h
    rw [h]
    refine (Valuation.map_sub _ _ _).trans ?_
    rw [map_mul, map_mul, hp 1 2, hp 0 2, mul_max]
    exact max_le_max (mul_le_mul' h0 le_rfl) (mul_le_mul' h1 par_101)
  have hei_103 : w (exi_101 D b 0 1) ≤ m := by
    by_contra hc
    push Not at hc
    have h12 : w (exi_101 D b 1 2) ≤ w (exi_101 D b 0 1) := by
      have h : n ^ 7 * w (exi_101 D b 1 2) ≤ n ^ 7 * w (exi_101 D b 0 1) :=
        e1.trans (max_le (mul_le_mul_left h_le_4722 _) (mul_le_mul_right hc.le _))
      exact le_of_mul_le_mul_left h h_loc_15466
    have hp0 : 0 < w (exi_101 D b 0 1) := lt_of_le_of_lt zero_le hc
    have h : n * w (exi_101 D b 0 1) ≤ μ * w (exi_101 D b 0 1) :=
      e2.trans (mul_le_mul_right (max_le h12 hc.le) _)
    exact absurd h (not_le.mpr (mul_lt_mul_of_pos_right hμ hp0))
  have h12 : w (exi_101 D b 1 2) ≤ m := by
    have h : n ^ 7 * w (exi_101 D b 1 2) ≤ n ^ 7 * m :=
      e1.trans (max_le (mul_le_mul' h_le_4722 hei_103) le_rfl)
    exact le_of_mul_le_mul_left h h_loc_15466
  have h_loc_5483 : w (exi_101 D b 0 3) ≤ m := by
    have h := congrArg w tendsto_inv_pow_at_top_zero
    rw [map_mul, map_pow, h3] at h
    have h' : n ^ 7 * w (exi_101 D b 0 3) ≤ n ^ 7 * m := by
      rw [h]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · rw [map_mul, map_pow]; exact mul_le_mul' ((pow_le_pow_left' h1 7).trans h_le_4722) hei_103
      · rw [map_mul, map_pow, h2]; exact mul_le_mul_right par_101 _
    exact le_of_mul_le_mul_left h' h_loc_15466
  have h23 : w (exi_101 D b 2 3) ≤ m := by
    have h := congrArg w r2
    rw [map_mul, map_pow, h3] at h
    have h' : n ^ 7 * w (exi_101 D b 2 3) ≤ n ^ 7 * m := by
      rw [h]
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
      · rw [map_mul, map_pow, hp 1 2]; exact mul_le_mul' ((pow_le_pow_left' h1 7).trans h_le_4722) h12
      · rw [map_mul, map_pow, hp 0 2]; exact mul_le_mul' ((pow_le_pow_left' h0 7).trans h_le_4722) par_101
    exact le_of_mul_le_mul_left h' h_loc_15466
  have hd : ∀ i, w (exi_101 D b i i) ≤ m := fun i => by simp [exi_101]
  fin_cases i <;> fin_cases j <;>
    first
    | exact hd _ | exact hei_103 | exact h12 | exact h_loc_5483 | exact h23 | exact par_101 | exact thr_100
    | exact hs _ _ hei_103 | exact hs _ _ h12 | exact hs _ _ h_loc_5483 | exact hs _ _ h23
    | exact hs _ _ par_101 | exact hs _ _ thr_100

theorem coupled_square_bounds (t X M T p dot_product_singleton_words ad_cube_apply_eq_ad_apply A B : Γ) (ht : t < 1) (hM : M < 1) (hX : X ≠ 0)
    (hx : max (p * T) (dot_product_singleton_words ^ 2) = X) (hR : ¬ (p < M * T ∧ dot_product_singleton_words < M * T))
    (h1 : dot_product_singleton_words ^ 2 ≤ max (t * X) (M * T * p)) (h2 : ad_cube_apply_eq_ad_apply ^ 2 ≤ max (t * X) (M * T * p))
    (hA : A * p ≤ max (t * X) (max (M ^ 7 * ad_cube_apply_eq_ad_apply ^ 2) (M ^ 9 * T ^ 2)))
    (hB : B * p ≤ max (t * X) (max (M ^ 7 * dot_product_singleton_words ^ 2) (M ^ 9 * T ^ 2)))
    (hT : T ≤ max A B) : False := by
  have h_loc_24386 : 0 < X := zero_lt_iff.mpr hX
  have htX : t * X < X := mul_lt_of_lt_one_left h_loc_24386 ht
  have hlt : ∀ (k : ℕ) (y : Γ), k ≠ 0 → y ≤ X → M ^ k * y < X := fun k y hk hy =>
    lt_of_le_of_lt (mul_le_mul_right hy _) (mul_lt_of_lt_one_left h_loc_24386 (pow_lt_one' hM hk))
  have hpT : p * T ≤ X := hx ▸ le_max_left _ _
  have h_lt_1012 : M * T * p < X := by
    have h := hlt 1 (p * T) one_ne_zero hpT
    rwa [pow_one, mul_comm p T, ← mul_assoc] at h
  have par_101 : dot_product_singleton_words ^ 2 < X := lt_of_le_of_lt h1 (max_lt htX h_lt_1012)
  have thr_100 : ad_cube_apply_eq_ad_apply ^ 2 < X := lt_of_le_of_lt h2 (max_lt htX h_lt_1012)
  have hXe : p * T = X := by
    rcases max_choice (p * T) (dot_product_singleton_words ^ 2) with h | h
    · rw [h] at hx; exact hx
    · rw [h] at hx; exact absurd hx (ne_of_lt par_101)
  have hc : M ^ 9 * T ^ 2 < X := by
    rcases not_and_or.mp hR with h | h <;> push Not at h
    · have e : M ^ 9 * T ^ 2 = M ^ 8 * (M * T * T) := by
        rw [mul_assoc M, ← sq, ← mul_assoc, ← pow_succ]
      rw [e]
      exact hlt 8 _ (by norm_num) (le_trans (mul_le_mul_left h T) hpT)
    · have e : M ^ 9 * T ^ 2 = M ^ 7 * (M * T) ^ 2 := by
        rw [mul_pow, ← mul_assoc, ← pow_add]
      rw [e]
      exact lt_of_le_of_lt (mul_le_mul_right (pow_le_pow_left' h 2) _)
        (hlt 7 _ (by norm_num) par_101.le)
  have h_mem_2162 : p * A < X := by
    rw [mul_comm]
    exact lt_of_le_of_lt hA (max_lt htX (max_lt (hlt 7 _ (by norm_num) thr_100.le) hc))
  have h_monic_25 : p * B < X := by
    rw [mul_comm]
    exact lt_of_le_of_lt hB (max_lt htX (max_lt (hlt 7 _ (by norm_num) par_101.le) hc))
  have h : p * T < X := by
    refine lt_of_le_of_lt (mul_le_mul_right hT p) ?_
    rw [mul_max]
    exact max_lt h_mem_2162 h_monic_25
  exact absurd hXe (ne_of_lt h)

theorem minor_half_turn_zero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : m768693 D δ ![b 2, b 3, b 0, b 1] 0 = m768693 D δ b 2 := by
  simp only [m768693]
  congr 1
  simp only [row_100, Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem minor_reversal_zero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : m768693 D δ ![b 3, b 2, b 1, b 0] 0 = - m768693 D δ b 3 := by
  simp only [m768693, row_100, Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem minor_pair_swap_two {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : m768693 D δ ![b 1, b 0, b 3, b 2] 2 = - m768693 D δ b 3 := by
  simp only [m768693, row_100, Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem generic_fiber_small_ratio_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (X : Γ)
    (hs : Com_101 D b) (h_loc_9582 : (8 : F) ≠ 0) (ht : w 2 < 1) (hX : X ≠ 0) (hM : e721402 w b < 1)
    (hR : ¬ measure_regular_on D w δ b) (hx : max (exists_factorial_unit_bound D w b * f670928 D w b) (exi_136 D w δ b 2 ^ 2) = X)
    (hn : dis_105 D w δ b ≤ w 2 * X) : False := by
  obtain ⟨heq, eva_108, -, -⟩ := hs
  have hb : ∀ i, w (b i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).mpr (eva_108 i)
  obtain ⟨n, hnA⟩ : ∃ n, n746359 w b = n := ⟨_, rfl⟩
  obtain ⟨μ, h_loc_13164⟩ : ∃ μ, max (w (b 0)) (w (b 1)) = μ := ⟨_, rfl⟩
  have h0 : w (b 0) ≤ μ := h_loc_13164 ▸ le_max_left _ _
  have h1 : w (b 1) ≤ μ := h_loc_13164 ▸ le_max_right _ _
  have h_le_4618 := quad_sup_eq_max w b
  rw [hnA, h_loc_13164] at h_le_4618
  have analytic_polynomial_condition_of_special_linear : w (b 0) ≤ n := h_le_4618 ▸ le_max_of_le_left h0
  have form_nonneg_of_mem : 0 < n := lt_of_lt_of_le (zero_lt_iff.mpr (hb 0)) analytic_polynomial_condition_of_special_linear
  have hem : e721402 w b = μ / n := by unfold e721402; rw [hnA, h_loc_13164]
  have hμ : μ < n := by
    have h := hM
    rw [hem, div_lt_iff₀ form_nonneg_of_mem, one_mul] at h
    exact h
  have h23 : max (w (b 2)) (w (b 3)) = n := by
    rcases max_choice μ (max (w (b 2)) (w (b 3))) with h | h
    · rw [h] at h_le_4618; exact absurd h_le_4618 (ne_of_gt hμ)
    · rw [h] at h_le_4618; exact h_le_4618.symm
  have h_lt_193 : ∀ i, w (b i) < n → w (b i ^ 8) < n ^ 8 := fun i h => by
    rw [map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
  have h2n : w (b 2) = n := by
    by_contra hc
    have hl : w (b 2) < n := lt_of_le_of_ne (h23 ▸ le_max_left _ _) hc
    have h3 : w (b 3) = n := by
      rcases max_choice (w (b 2)) (w (b 3)) with h | h
      · rw [h] at h23; exact absurd h23 hc
      · rw [h] at h23; exact h23
    have e : b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 - b 0 ^ 8 := by linear_combination heq
    have h := congrArg w e
    rw [map_pow, h3] at h
    exact absurd h (ne_of_gt (valuation_add_sub_lt w _ _ _ _ (h_lt_193 1 (lt_of_le_of_lt h1 hμ))
      (h_lt_193 2 hl) (h_lt_193 0 (lt_of_le_of_lt h0 hμ))))
  have h_loc_12458 : w (b 3) = n := by
    by_contra hc
    have hl : w (b 3) < n := lt_of_le_of_ne (h23 ▸ le_max_right _ _) hc
    have e : b 2 ^ 8 = b 0 ^ 8 + b 3 ^ 8 - b 1 ^ 8 := by linear_combination -heq
    have h := congrArg w e
    rw [map_pow, h2n] at h
    exact absurd h (ne_of_gt (valuation_add_sub_lt w _ _ _ _ (h_lt_193 0 (lt_of_le_of_lt h0 hμ))
      (h_lt_193 3 hl) (h_lt_193 1 (lt_of_le_of_lt h1 hμ))))
  have polynomial_span_condition_holds : ∀ (x : F) (k : ℕ), w (x / b 2 ^ k) = w x / n ^ k := fun x k => by
    rw [Valuation.map_div, map_pow, h2n]
  have h_le_6051 : ∀ (x : F) (k : ℕ), w (x / b 3 ^ k) = w x / n ^ k := fun x k => by
    rw [Valuation.map_div, map_pow, h_loc_12458]
  have eval2_smul_of_is_homogeneous : ∀ (x : Γ) (k : ℕ), x ≤ μ ^ k → x / n ^ k ≤ (μ / n) ^ k := fun x k h => by
    rw [div_pow, div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _
  have det_eq_weight_two_minor : ∀ i, w (b i) ≤ μ → w (b i / b 2) ≤ μ / n := fun i h => by
    rw [Valuation.map_div, h2n, div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _
  have h_le_7763 : ∀ i, w (b i) ≤ μ → w (b i / b 3) ≤ μ / n := fun i h => by
    rw [Valuation.map_div, h_loc_12458, div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _
  have h_loc_2319 : w (b 3 / b 2) = 1 := by rw [Valuation.map_div, h2n, h_loc_12458, div_self form_nonneg_of_mem.ne']
  have h_loc_20703 : w (b 2 / b 3) = 1 := by rw [Valuation.map_div, h2n, h_loc_12458, div_self form_nonneg_of_mem.ne']
  have hT : ∀ i j, w (exi_101 D b i j) / n ^ 2 ≤ f670928 D w b := fun i j => by
    unfold f670928
    rw [hnA, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_left (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2))
      (Finset.mem_univ (i, j))) _
  have hp : w (exi_101 D b 0 1) / n ^ 2 = exists_factorial_unit_bound D w b := by unfold exists_factorial_unit_bound; rw [hnA]
  have hp' : w (exi_101 D b 1 0) / n ^ 2 = exists_factorial_unit_bound D w b := by
    rw [wronskian_swap_1, Valuation.map_neg, hp]
  have par_101 : w (m768693 D δ b 2) / n ^ 3 = exi_136 D w δ b 2 := by unfold exi_136; rw [hnA]
  have thr_100 : w (m768693 D δ b 3) / n ^ 3 = exi_136 D w δ b 3 := by unfold exi_136; rw [hnA]
  have hbe : ∀ x y : F, w x ≤ μ → w y ≤ μ → w (x ^ 8 - y ^ 8) / n ^ 8 ≤ (μ / n) ^ 8 :=
    fun x y hx hy => eval2_smul_of_is_homogeneous _ 8 ((Valuation.map_sub w _ _).trans
      (by rw [map_pow, map_pow]; exact max_le (pow_le_pow_left' hx 8) (pow_le_pow_left' hy 8)))
  unfold dis_105 at hn
  have hk : ∀ k, val_173 D w δ (tra_100 k b) ≤ w 2 * X := fun k =>
    le_trans (Finset.le_sup (f := fun k => val_173 D w δ (tra_100 k b)) (Finset.mem_univ k)) hn
  have h_loc_513 : ¬ w (b 0) = n := ne_of_lt (lt_of_le_of_lt h0 hμ)
  have h_loc_12395 : ¬ w (b 1) = n := ne_of_lt (lt_of_le_of_lt h1 hμ)
  have h_loc_11211 : μ ≤ n := hμ.le
  have pair_eq_code_of_equality : w (b 2 * dis_108 D δ b) ≤ w 2 * X := by
    have h := hk 0
    rw [show tra_100 0 b = b from rfl] at h
    unfold val_173 at h
    rw [hnA, ite_cond_eq_false _ _ (eq_false h_loc_513), ite_cond_eq_true _ _ (eq_true h2n)]
      at h
    rwa [map_mul, h2n]
  have f1 : w (b 3 * dis_108 D δ ![b 1, b 0, b 3, b 2]) ≤ w 2 * X := by
    have h := hk 1
    rw [show tra_100 1 b = ![b 1, b 0, b 3, b 2] from rfl] at h
    have hA : n746359 w ![b 1, b 0, b 3, b 2] = n := by
      rw [quad_sup_eq_max]
      show max (max (w (b 1)) (w (b 0))) (max (w (b 3)) (w (b 2))) = n
      rw [h2n, h_loc_12458, max_self, max_eq_right (max_le (h1.trans h_loc_11211) (h0.trans h_loc_11211))]
    unfold val_173 at h
    rw [hA,
      ite_cond_eq_false _ _ (eq_false (show ¬ w (![b 1, b 0, b 3, b 2] 0) = n from h_loc_12395)),
      ite_cond_eq_true _ _ (eq_true (show w (![b 1, b 0, b 3, b 2] 2) = n from h_loc_12458))] at h
    rwa [map_mul, h_loc_12458]
  have f2 : w (b 2 * gro_100 D δ ![b 2, b 3, b 0, b 1]) ≤ w 2 * X := by
    have h := hk 2
    rw [show tra_100 2 b = ![b 2, b 3, b 0, b 1] from rfl] at h
    have hA : n746359 w ![b 2, b 3, b 0, b 1] = n := by
      rw [quad_sup_eq_max]
      show max (max (w (b 2)) (w (b 3))) (max (w (b 0)) (w (b 1))) = n
      rw [h2n, h_loc_12458, max_self, max_eq_left (max_le (h0.trans h_loc_11211) (h1.trans h_loc_11211))]
    unfold val_173 at h
    rw [hA, ite_cond_eq_true _ _ (eq_true (show w (![b 2, b 3, b 0, b 1] 0) = n from h2n))]
      at h
    rwa [map_mul, h2n]
  have map_ring_bifiltration_exp_mul_exp : w (b 3 * gro_100 D δ ![b 3, b 2, b 1, b 0]) ≤ w 2 * X := by
    have h := hk 3
    rw [show tra_100 3 b = ![b 3, b 2, b 1, b 0] from rfl] at h
    have hA : n746359 w ![b 3, b 2, b 1, b 0] = n := by
      rw [quad_sup_eq_max]
      show max (max (w (b 3)) (w (b 2))) (max (w (b 1)) (w (b 0))) = n
      rw [h2n, h_loc_12458, max_self, max_eq_left (max_le (h1.trans h_loc_11211) (h0.trans h_loc_11211))]
    unfold val_173 at h
    rw [hA, ite_cond_eq_true _ _ (eq_true (show w (![b 3, b 2, b 1, b 0] 0) = n from h_loc_12458))]
      at h
    rwa [map_mul, h_loc_12458]
  have hb2 := eva_108 2
  have h_mem_2364 := eva_108 3
  have field_absolute_value : b 2 * dis_108 D δ b = (b 0 / b 2) ^ 7 * (m768693 D δ b 2 / b 2 ^ 3) ^ 2 +
      exi_101 D b 1 3 / b 2 ^ 2 * (b 3 / b 2) * (exi_101 D b 0 1 / b 2 ^ 2) +
      loc_100 b / b 2 ^ 8 * (b 0 / b 2) * (exi_101 D b 1 3 / b 2 ^ 2) ^ 2 := by
    unfold dis_108; field_simp; ring
  have sublattice_degree_inequalities : b 3 * dis_108 D δ ![b 1, b 0, b 3, b 2] =
      (b 1 / b 3) ^ 7 * (m768693 D δ ![b 1, b 0, b 3, b 2] 2 / b 3 ^ 3) ^ 2 +
      exi_101 D b 0 2 / b 3 ^ 2 * (b 2 / b 3) * (exi_101 D b 1 0 / b 3 ^ 2) +
      loc_100 ![b 1, b 0, b 3, b 2] / b 3 ^ 8 * (b 1 / b 3) * (exi_101 D b 0 2 / b 3 ^ 2) ^ 2 := by
    rw [show dis_108 D δ ![b 1, b 0, b 3, b 2] = (b 1 ^ 7 * m768693 D δ ![b 1, b 0, b 3, b 2] 2 ^ 2 +
      exi_101 D b 0 2 * (b 3 ^ 8 * b 2 * exi_101 D b 1 0 + loc_100 ![b 1, b 0, b 3, b 2] * b 1 * exi_101 D b 0 2)) /
        b 3 ^ 14 from rfl]
    field_simp; ring
  have two_mul_I_ne_zero : b 2 * gro_100 D δ ![b 2, b 3, b 0, b 1] = (m768693 D δ ![b 2, b 3, b 0, b 1] 0 / b 2 ^ 3) ^ 2 +
      b 3 / b 2 * (b 0 / b 2) * (exi_101 D b 3 1 / b 2 ^ 2) * (exi_101 D b 0 1 / b 2 ^ 2) := by
    rw [show gro_100 D δ ![b 2, b 3, b 0, b 1] = (m768693 D δ ![b 2, b 3, b 0, b 1] 0 ^ 2 +
      b 3 * b 0 * exi_101 D b 3 1 * exi_101 D b 0 1) / b 2 ^ 7 from rfl]
    field_simp
  have modular_matrix_family : b 3 * gro_100 D δ ![b 3, b 2, b 1, b 0] = (m768693 D δ ![b 3, b 2, b 1, b 0] 0 / b 3 ^ 3) ^ 2 +
      b 2 / b 3 * (b 1 / b 3) * (exi_101 D b 2 0 / b 3 ^ 2) * (exi_101 D b 1 0 / b 3 ^ 2) := by
    rw [show gro_100 D δ ![b 3, b 2, b 1, b 0] = (m768693 D δ ![b 3, b 2, b 1, b 0] 0 ^ 2 +
      b 2 * b 1 * exi_101 D b 2 0 * exi_101 D b 1 0) / b 3 ^ 7 from rfl]
    field_simp
  have e2 : exi_136 D w δ b 2 ^ 2 ≤ max (w 2 * X) (μ / n * f670928 D w b * exists_factorial_unit_bound D w b) := by
    have g := valuation_summand_le_max w _ _ _ _ f2 two_mul_I_ne_zero
    rw [map_pow, polynomial_span_condition_holds, minor_half_turn_zero, par_101] at g
    refine g.trans (max_le_max le_rfl ?_)
    rw [map_mul, map_mul, map_mul, h_loc_2319, one_mul, polynomial_span_condition_holds, polynomial_span_condition_holds, hp]
    exact mul_le_mul_left (mul_le_mul' (det_eq_weight_two_minor 0 h0) (hT 3 1)) _
  have spe_100 : exi_136 D w δ b 3 ^ 2 ≤ max (w 2 * X) (μ / n * f670928 D w b * exists_factorial_unit_bound D w b) := by
    have g := valuation_summand_le_max w _ _ _ _ map_ring_bifiltration_exp_mul_exp modular_matrix_family
    rw [map_pow, h_le_6051, minor_reversal_zero, Valuation.map_neg, thr_100] at g
    refine g.trans (max_le_max le_rfl ?_)
    rw [map_mul, map_mul, map_mul, h_loc_20703, one_mul, h_le_6051, h_le_6051, hp']
    exact mul_le_mul_left (mul_le_mul' (h_le_7763 1 h1) (hT 2 0)) _
  have h_le_7004 : ∀ x y z : Γ, x ≤ (μ / n) ^ 8 → y ≤ μ / n → z ≤ f670928 D w b →
      x * y * z ^ 2 ≤ (μ / n) ^ 9 * f670928 D w b ^ 2 := fun x y z hx hy hz => by
    rw [pow_succ (μ / n) 8]
    exact mul_le_mul' (mul_le_mul' hx hy) (pow_le_pow_left' hz 2)
  have eB : w (exi_101 D b 1 3) / n ^ 2 * exists_factorial_unit_bound D w b ≤ max (w 2 * X)
      (max ((μ / n) ^ 7 * exi_136 D w δ b 2 ^ 2) ((μ / n) ^ 9 * f670928 D w b ^ 2)) := by
    have g := valuation_middle_summand_le_max w _ _ _ _ _ pair_eq_code_of_equality field_absolute_value
    rw [map_mul, map_mul, h_loc_2319, mul_one, polynomial_span_condition_holds, polynomial_span_condition_holds, hp] at g
    refine g.trans (max_le_max le_rfl (max_le_max ?_ ?_))
    · rw [map_mul, map_pow, map_pow, polynomial_span_condition_holds, par_101]
      exact mul_le_mul_left (pow_le_pow_left' (det_eq_weight_two_minor 0 h0) 7) _
    · rw [map_mul, map_mul, map_pow, polynomial_span_condition_holds]
      exact h_le_7004 _ _ _ (hbe _ _ h0 h1) (det_eq_weight_two_minor 0 h0) (by rw [polynomial_span_condition_holds]; exact hT 1 3)
  have eA : w (exi_101 D b 0 2) / n ^ 2 * exists_factorial_unit_bound D w b ≤ max (w 2 * X)
      (max ((μ / n) ^ 7 * exi_136 D w δ b 3 ^ 2) ((μ / n) ^ 9 * f670928 D w b ^ 2)) := by
    have g := valuation_middle_summand_le_max w _ _ _ _ _ f1 sublattice_degree_inequalities
    rw [map_mul, map_mul, h_loc_20703, mul_one, h_le_6051, h_le_6051, hp'] at g
    refine g.trans (max_le_max le_rfl (max_le_max ?_ ?_))
    · rw [map_mul, map_pow, map_pow, h_le_6051, minor_pair_swap_two, Valuation.map_neg, thr_100]
      exact mul_le_mul_left (pow_le_pow_left' (h_le_7763 1 h1) 7) _
    · rw [map_mul, map_mul, map_pow, h_le_6051]
      exact h_le_7004 _ _ _ (hbe _ _ h1 h0) (h_le_7763 1 h1) (by rw [h_le_6051]; exact hT 0 2)
  have hTm : f670928 D w b ≤ max (w (exi_101 D b 0 2) / n ^ 2) (w (exi_101 D b 1 3) / n ^ 2) := by
    unfold f670928
    rw [hnA, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, max_mul_mul_right]
    refine mul_le_mul_left (Finset.sup_le fun q _ => ?_) _
    exact eighth_power_relation_coordinate_bounds D w b heq h_loc_9582 μ n _ h0 h1 hμ h2n h_loc_12458 (le_max_left _ _)
      (le_max_right _ _) q.1 q.2
  unfold measure_regular_on at hR
  rw [ite_cond_eq_true _ _ (eq_true hM), hem] at hR
  rw [hem] at hM
  exact coupled_square_bounds _ X (μ / n) (f670928 D w b) (exists_factorial_unit_bound D w b) (exi_136 D w δ b 2) (exi_136 D w δ b 3) _ _ ht
    hM hX hx hR e2 spe_100 eA eB hTm

theorem directional_bound_of_correspondence_17 (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X) (ho : LatticeSpanningWitness D S.wei_121 S.δ0 a (algebraMap K F z) X) :
    ∀ q, ¬ e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1 := by
  intro q hq
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hζ : S.wei_121 (algebraMap K F z) = 1 := valuation_eq_one_of_eighth_pow_eq_neg_one _ _ hz'
  have h2 : S.wei_121 2 < 1 := by simpa using S.small
  have h_loc_9582 : (8 : F) ≠ 0 := by
    have h : algebraMap K F 8 ≠ 0 := (map_ne_zero _).mpr (by norm_num)
    rwa [map_ofNat] at h
  have hex : ∃ q, e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1 := ⟨q, hq⟩
  obtain ⟨hnR, hxi, smo_100⟩ := ho
  unfold valuation_parameter_1 at hxi
  unfold zpow_mul_mem_padic_int_iff at smo_100
  rw [dif_neg hnR, dif_pos hex] at hxi smo_100
  rw [← differential_height_twist_eq D S.wei_121 a z hζ hex.choose] at hxi
  have hme_100 := (h_le_3895 K F D S.wei_121 S.δ0 a (algebraMap K F z) h2 S.mul_vec_projection hz' hs hex.choose).1
  exact generic_fiber_small_ratio_bound D S.wei_121 S.δ0 _ X hme_100 h_loc_9582 h2 ht.1.1 hex.choose_spec
    (fun h => hnR ⟨_, h⟩) (pow_left_injective (n := 2) (by norm_num) hxi) smo_100

theorem weighted_derivation_sum_1 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a b E : Fin 4 → F) (h_loc_17364 : E 0 * a 0 + E 1 * a 1 + E 2 * a 2 + E 3 * a 3 = 0)
    (h_le_3797 : E 0 * D (a 0) + E 1 * D (a 1) + E 2 * D (a 2) + E 3 * D (a 3) = 0) (i j : Fin 4) :
    ∃ (s t : F) (k l : Fin 4), (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
      E i * row_100 D a b j = s * (E j * row_100 D a b i) +
        t * ((E 0 * b 0 + E 1 * b 1 + E 2 * b 2 + E 3 * b 3) * exi_101 D a k l) := by
  fin_cases i <;> fin_cases j
  · exact ⟨1, 1, 0, 0, Or.inl rfl, Or.inl rfl, by simp [exi_101]⟩
  · refine ⟨-1, 1, 2, 3, Or.inr rfl, Or.inl rfl, ?_⟩
    simp [row_100, exi_101, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 2*D (a 3) + b 3*D (a 2)) * h_loc_17364 + (-a 2*b 3 + a 3*b 2) * h_le_3797
  · refine ⟨1, 1, 1, 3, Or.inl rfl, Or.inl rfl, ?_⟩
    simp [row_100, exi_101, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 1*D (a 3) + b 3*D (a 1)) * h_loc_17364 + (-a 1*b 3 + a 3*b 1) * h_le_3797
  · refine ⟨-1, 1, 1, 2, Or.inr rfl, Or.inl rfl, ?_⟩
    simp [row_100, exi_101, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 1*D (a 2) + b 2*D (a 1)) * h_loc_17364 + (-a 1*b 2 + a 2*b 1) * h_le_3797
  · refine ⟨-1, 1, 2, 3, Or.inr rfl, Or.inl rfl, ?_⟩
    simp [row_100, exi_101, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 2*D (a 3) + b 3*D (a 2)) * h_loc_17364 + (-a 2*b 3 + a 3*b 2) * h_le_3797
  · exact ⟨1, 1, 0, 0, Or.inl rfl, Or.inl rfl, by simp [exi_101]⟩
  · refine ⟨-1, -1, 0, 3, Or.inr rfl, Or.inr rfl, ?_⟩
    simp [row_100, exi_101, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (b 0*D (a 3) - b 3*D (a 0)) * h_loc_17364 + (a 0*b 3 - a 3*b 0) * h_le_3797
  · refine ⟨1, -1, 0, 2, Or.inl rfl, Or.inr rfl, ?_⟩
    simp [row_100, exi_101, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (b 0*D (a 2) - b 2*D (a 0)) * h_loc_17364 + (a 0*b 2 - a 2*b 0) * h_le_3797
  · refine ⟨1, -1, 1, 3, Or.inl rfl, Or.inr rfl, ?_⟩
    simp [row_100, exi_101, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (b 1*D (a 3) - b 3*D (a 1)) * h_loc_17364 + (a 1*b 3 - a 3*b 1) * h_le_3797
  · refine ⟨-1, -1, 0, 3, Or.inr rfl, Or.inr rfl, ?_⟩
    simp [row_100, exi_101, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (b 0*D (a 3) - b 3*D (a 0)) * h_loc_17364 + (a 0*b 3 - a 3*b 0) * h_le_3797
  · exact ⟨1, 1, 0, 0, Or.inl rfl, Or.inl rfl, by simp [exi_101]⟩
  · refine ⟨-1, 1, 0, 1, Or.inr rfl, Or.inl rfl, ?_⟩
    simp [row_100, exi_101, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 0*D (a 1) + b 1*D (a 0)) * h_loc_17364 + (-a 0*b 1 + a 1*b 0) * h_le_3797
  · refine ⟨-1, 1, 1, 2, Or.inr rfl, Or.inl rfl, ?_⟩
    simp [row_100, exi_101, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 1*D (a 2) + b 2*D (a 1)) * h_loc_17364 + (-a 1*b 2 + a 2*b 1) * h_le_3797
  · refine ⟨1, 1, 0, 2, Or.inl rfl, Or.inl rfl, ?_⟩
    simp [row_100, exi_101, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 0*D (a 2) + b 2*D (a 0)) * h_loc_17364 + (-a 0*b 2 + a 2*b 0) * h_le_3797
  · refine ⟨-1, 1, 0, 1, Or.inr rfl, Or.inl rfl, ?_⟩
    simp [row_100, exi_101, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 0*D (a 1) + b 1*D (a 0)) * h_loc_17364 + (-a 0*b 1 + a 1*b 0) * h_le_3797
  · exact ⟨1, 1, 0, 0, Or.inl rfl, Or.inl rfl, by simp [exi_101]⟩

theorem transform_quadruple_involution_minor {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (k : Fin 4) :
    ∃ σ : Fin 4 → Fin 4, σ 0 = k ∧ (∀ i, σ (σ i) = i) ∧ tra_100 k a = a ∘ σ ∧
      (m768693 D δ (tra_100 k a) 0 = m768693 D δ a k ∨ m768693 D δ (tra_100 k a) 0 = -m768693 D δ a k) := by
  fin_cases k
  · exact ⟨![0, 1, 2, 3], rfl, by decide, by funext i; fin_cases i <;> rfl,
      Or.inl (by simp [tra_100])⟩
  · refine ⟨![1, 0, 3, 2], rfl, by decide, by funext i; fin_cases i <;> rfl, Or.inr ?_⟩
    simp only [m768693, row_100, tra_100, Matrix.det_fin_three, Matrix.of_apply]
    simp [Fin.succAbove]
    ring
  · refine ⟨![2, 3, 0, 1], rfl, by decide, by funext i; fin_cases i <;> rfl, Or.inl ?_⟩
    simp only [m768693, row_100, tra_100, Matrix.det_fin_three, Matrix.of_apply]
    simp [Fin.succAbove, exi_116]
    left
    ring
  · refine ⟨![3, 2, 1, 0], rfl, by decide, by funext i; fin_cases i <;> rfl, Or.inr ?_⟩
    simp only [m768693, row_100, tra_100, Matrix.det_fin_three, Matrix.of_apply]
    simp [Fin.succAbove]
    ring

theorem height_comp_right_inverse {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (σ : Fin 4 → Fin 4) (hσ : ∀ i, σ (σ i) = i) : n746359 w (a ∘ σ) = n746359 w a := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((a ∘ σ) i)) (Finset.mem_univ (σ i))
    simpa [hσ] using h

theorem mul_eighth_pow_reassoc (N x : Γ) : N ^ 8 * (x * N ^ 2) = N ^ 7 * (x * N ^ 3) := by
  simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem weighted_generic_fiber_estimate (lattice_period_condition_holds : Bou_100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (a : Fin 4 → F) (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (hs : Com_101 D a)
    (hlt : f670928 D w a < wei_130 D w δ a) : wei_130 D w δ a ^ 2 ≤ dis_105 D w δ a := by
  have hCF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hle : ∀ i, w (a i) ≤ n746359 w a := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have lie_103 : n746359 w a ≠ 0 := by
    intro h0
    have h := hle 0
    rw [h0] at h
    exact hs.ne 0 ((map_eq_zero w).mp (le_antisymm h zero_le'))
  have h_lt_359 : ∀ n : ℕ, 0 < n746359 w a ^ n := fun n => zero_lt_iff.mpr (pow_ne_zero n lie_103)
  obtain ⟨i0, -, mul_vec_mem_kernel⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (a i))
  have h_loc_1735 : w (a i0) = n746359 w a := mul_vec_mem_kernel.symm
  obtain ⟨eventually_eq_of_equal_invariants, -, hj0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (exi_136 D w δ a)
  have h_loc_21538 : w (m768693 D δ a eventually_eq_of_equal_invariants) = wei_130 D w δ a * n746359 w a ^ 3 := by
    have h : wei_130 D w δ a = exi_136 D w δ a eventually_eq_of_equal_invariants := hj0
    rw [h, exi_136, div_mul_cancel₀ _ (pow_ne_zero 3 lie_103)]
  have mat_106 : ∀ k l, w (exi_101 D a k l) ≤ f670928 D w a * n746359 w a ^ 2 := by
    intro k l
    rw [f670928, div_mul_cancel₀ _ (pow_ne_zero 2 lie_103)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D a q.1 q.2)) (Finset.mem_univ (k, l))
  obtain ⟨E, hE⟩ : ∃ E : Fin 4 → F, E = ![a 0 ^ 7, -a 1 ^ 7, -a 2 ^ 7, a 3 ^ 7] := ⟨_, rfl⟩
  have e0 : E 0 = a 0 ^ 7 := by rw [hE]; rfl
  have e1 : E 1 = -a 1 ^ 7 := by rw [hE]; rfl
  have e2 : E 2 = -a 2 ^ 7 := by rw [hE]; rfl
  have spe_100 : E 3 = a 3 ^ 7 := by rw [hE]; rfl
  have h_le_923 : ∀ i, w (E i) = w (a i) ^ 7 := by
    intro i; fin_cases i <;> simp [e0, e1, e2, spe_100]
  have h_loc_17364 : E 0 * a 0 + E 1 * a 1 + E 2 * a 2 + E 3 * a 3 = 0 := by
    rw [e0, e1, e2, spe_100]; linear_combination hs.eq
  have h_le_3797 : E 0 * D (a 0) + E 1 * D (a 1) + E 2 * D (a 2) + E 3 * D (a 3) = 0 := by
    have h := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, Nat.reduceSub, nsmul_eq_mul, smul_eq_mul,
      Nat.cast_ofNat] at h
    rw [e0, e1, e2, spe_100]
    have h_loc_9582 : (8 : F) * (a 0 ^ 7 * D (a 0) + -a 1 ^ 7 * D (a 1) + -a 2 ^ 7 * D (a 2) +
        a 3 ^ 7 * D (a 3)) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h_loc_9582 with h | h
    · norm_num at h
    · exact h
  obtain ⟨Y, hY⟩ : ∃ Y : F, Y = 4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) -
      a 2 ^ 7 * δ (a 2)) := ⟨_, rfl⟩
  have h_ne_zero_401 : ∀ i, w (a i ^ 4) ≤ n746359 w a ^ 4 := fun i => by
    rw [map_pow]; exact pow_le_pow_left' (hle i) 4
  have hQ : w ((a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2) ≤ n746359 w a ^ 8 := by
    have local_valuation_transfer_of_variable_family : (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2 = (a 0 ^ 4 - a 1 ^ 4) *
        (a 0 ^ 4 - a 2 ^ 4) + (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) * a 3 ^ 4 := by
      rw [div_eq_iff two_ne_zero]; linear_combination (-1 : F) * hs.eq
    rw [local_valuation_transfer_of_variable_family]
    have hP := w.map_sub_le (h_ne_zero_401 0) (h_ne_zero_401 1)
    have hR := w.map_sub_le (h_ne_zero_401 0) (h_ne_zero_401 2)
    have h_le_8379 := w.map_sub_le (w.map_sub_le (w.map_add_le (h_ne_zero_401 0) (h_ne_zero_401 3)) (h_ne_zero_401 1)) (h_ne_zero_401 2)
    have h_le_3210 : n746359 w a ^ 4 * n746359 w a ^ 4 = n746359 w a ^ 8 := by rw [← pow_add]
    refine w.map_add_le ?_ ?_
    · rw [map_mul, ← h_le_3210]; exact mul_le_mul' hP hR
    · rw [map_mul, ← h_le_3210]; exact mul_le_mul' h_le_8379 (h_ne_zero_401 3)
  have h_loc_16465 : w Y ≤ n746359 w a ^ 8 := by
    have h_loc_13567 := (lattice_period_condition_holds K F w δ h2 hap).1 a hs.eq
    have hsplit : Y = (Y + (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2) -
        (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2 := by ring
    rw [hsplit]
    refine w.map_sub_le ?_ hQ
    rw [hY]
    exact le_trans h_loc_13567 (mul_le_of_le_one_left' h2.le)
  obtain ⟨s, t, k, l, hs1, mem_base_of_mem_dvr_localizations, local_valuation_transfer_of_variable_family⟩ := weighted_derivation_sum_1 D a (δ ∘ a) E h_loc_17364 h_le_3797 i0 eventually_eq_of_equal_invariants
  have h_loc_20198 : E i0 * m768693 D δ a eventually_eq_of_equal_invariants = s * (E eventually_eq_of_equal_invariants * m768693 D δ a i0) + t * (Y * exi_101 D a k l) := by
    simp only [m768693]
    rw [e0, e1, e2, spe_100] at local_valuation_transfer_of_variable_family
    simp only [Function.comp_apply] at local_valuation_transfer_of_variable_family
    rw [hY]
    linear_combination 4 * local_valuation_transfer_of_variable_family
  have intermediate_field_valuation_condition_holds_3 : w s = 1 := by rcases hs1 with rfl | rfl <;> simp
  have htv : w t = 1 := by rcases mem_base_of_mem_dvr_localizations with rfl | rfl <;> simp
  have hlhs : w (E i0 * m768693 D δ a eventually_eq_of_equal_invariants) = n746359 w a ^ 7 * (wei_130 D w δ a * n746359 w a ^ 3) := by
    rw [map_mul, h_le_923, h_loc_1735, h_loc_21538]
  have h_le_6033 : w (t * (Y * exi_101 D a k l)) ≤ n746359 w a ^ 8 * (f670928 D w a * n746359 w a ^ 2) := by
    rw [map_mul, htv, one_mul, map_mul]; exact mul_le_mul' h_loc_16465 (mat_106 k l)
  have hstrict : n746359 w a ^ 8 * (f670928 D w a * n746359 w a ^ 2) <
      n746359 w a ^ 7 * (wei_130 D w δ a * n746359 w a ^ 3) := by
    rw [mul_eighth_pow_reassoc]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hlt (h_lt_359 3)) (h_lt_359 7)
  have hlo_102 : wei_130 D w δ a * n746359 w a ^ 3 ≤ w (m768693 D δ a i0) := by
    by_contra hcon
    rw [not_le] at hcon
    have h1 : w (s * (E eventually_eq_of_equal_invariants * m768693 D δ a i0)) < n746359 w a ^ 7 * (wei_130 D w δ a * n746359 w a ^ 3) := by
      rw [map_mul, intermediate_field_valuation_condition_holds_3, one_mul, map_mul, h_le_923]
      calc w (a eventually_eq_of_equal_invariants) ^ 7 * w (m768693 D δ a i0) ≤ n746359 w a ^ 7 * w (m768693 D δ a i0) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left' (hle eventually_eq_of_equal_invariants) 7) zero_le'
        _ < n746359 w a ^ 7 * (wei_130 D w δ a * n746359 w a ^ 3) := mul_lt_mul_of_pos_left hcon (h_lt_359 7)
    have h2' := w.map_add (s * (E eventually_eq_of_equal_invariants * m768693 D δ a i0)) (t * (Y * exi_101 D a k l))
    rw [← h_loc_20198, hlhs] at h2'
    exact absurd h2' (not_le.mpr (max_lt h1 (lt_of_le_of_lt h_le_6033 hstrict)))
  obtain ⟨σ, h_le_6533, h_loc_11807, exists_compatible_local_transform, hmi⟩ := transform_quadruple_involution_minor D δ a i0
  have hb : n746359 w (tra_100 i0 a) = n746359 w a := by rw [exists_compatible_local_transform]; exact height_comp_right_inverse w a σ h_loc_11807
  have analytic_polynomial_condition_of_special_linear : w (tra_100 i0 a 0) = n746359 w (tra_100 i0 a) := by
    rw [hb, exists_compatible_local_transform, Function.comp_apply, h_le_6533, h_loc_1735]
  have h_le_4086 : wei_130 D w δ a * n746359 w a ^ 3 ≤ w (m768693 D δ (tra_100 i0 a) 0) := by
    rcases hmi with h | h <;> rw [h]
    · exact hlo_102
    · rw [Valuation.map_neg]; exact hlo_102
  have hbx : ∀ i, w (tra_100 i0 a i) ≤ n746359 w a := fun i => by rw [exists_compatible_local_transform]; exact hle (σ i)
  have h_le_1306 : ∀ x y, w (exi_101 D (tra_100 i0 a) x y) ≤ f670928 D w a * n746359 w a ^ 2 := fun x y => by
    rw [exists_compatible_local_transform]; exact mat_106 (σ x) (σ y)
  have h_loc_18716 : w (tra_100 i0 a 1 * tra_100 i0 a 2 * exi_101 D (tra_100 i0 a) 1 3 * exi_101 D (tra_100 i0 a) 2 3) <
      w (m768693 D δ (tra_100 i0 a) 0 ^ 2) := by
    rw [map_pow]
    calc w (tra_100 i0 a 1 * tra_100 i0 a 2 * exi_101 D (tra_100 i0 a) 1 3 * exi_101 D (tra_100 i0 a) 2 3)
        ≤ n746359 w a * n746359 w a * (f670928 D w a * n746359 w a ^ 2) * (f670928 D w a * n746359 w a ^ 2) := by
          simp only [map_mul]
          exact mul_le_mul' (mul_le_mul' (mul_le_mul' (hbx 1) (hbx 2)) (h_le_1306 1 3)) (h_le_1306 2 3)
      _ = (f670928 D w a * n746359 w a ^ 3) ^ 2 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < (wei_130 D w δ a * n746359 w a ^ 3) ^ 2 :=
          pow_lt_pow_left₀ (mul_lt_mul_of_pos_right hlt (h_lt_359 3)) zero_le' two_ne_zero
      _ ≤ w (m768693 D δ (tra_100 i0 a) 0) ^ 2 := pow_le_pow_left' h_le_4086 2
  have h_loc_6260 : wei_130 D w δ a ^ 2 ≤ val_173 D w δ (tra_100 i0 a) := by
    rw [val_173, if_pos analytic_polynomial_condition_of_special_linear, hb, gro_100, map_div₀, w.map_add_eq_of_lt_left h_loc_18716,
      map_pow (w) (tra_100 i0 a 0),
      analytic_polynomial_condition_of_special_linear, hb, ← mul_div_assoc, le_div_iff₀ (h_lt_359 7)]
    calc wei_130 D w δ a ^ 2 * n746359 w a ^ 7 = n746359 w a * (wei_130 D w δ a * n746359 w a ^ 3) ^ 2 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ n746359 w a * w (m768693 D δ (tra_100 i0 a) 0 ^ 2) := by
          rw [map_pow]; exact mul_le_mul' le_rfl (pow_le_pow_left' h_le_4086 2)
  exact le_trans h_loc_6260 (Finset.le_sup (f := fun k => val_173 D w δ (tra_100 k a)) (Finset.mem_univ i0))

theorem directional_bound_of_correspondence_14 (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X) (ho : LatticeSpanningWitness D S.wei_121 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1) :
    X ^ 2 = f670928 D S.wei_121 a ^ 4 := by
  have h2 : S.wei_121 2 < 1 := by simpa using S.small
  have hR := ho.1
  have hE : ¬ ∃ q, e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1 := fun ⟨q, hq⟩ => hA q hq
  have hxi : valuation_parameter_1 D S.wei_121 S.δ0 a (algebraMap K F z) =
      max (f670928 D S.wei_121 a) (wei_130 D S.wei_121 S.δ0 a) ^ 4 := by
    unfold valuation_parameter_1; rw [dif_neg hR, dif_neg hE]
  have smo_100 : zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z) = dis_105 D S.wei_121 S.δ0 a := by
    unfold zpow_mul_mem_padic_int_iff; rw [dif_neg hR, dif_neg hE]
  have hX := ho.2.1
  rw [hxi] at hX
  rcases le_or_gt (wei_130 D S.wei_121 S.δ0 a) (f670928 D S.wei_121 a) with hle | hlt
  · rw [max_eq_left hle] at hX; exact hX.symm
  · exfalso
    rw [max_eq_right hlt.le] at hX
    have hn := weighted_generic_fiber_estimate lattice_period_condition_holds D S.wei_121 S.δ0 a h2 S.mul_vec_projection hs hlt
    have hN := ho.2.2
    rw [smo_100] at hN
    have hj0 : wei_130 D S.wei_121 S.δ0 a ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le' hlt)
    have h_loc_24386 : X ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero] at hX
      exact hj0 ((pow_eq_zero_iff (by norm_num : (4 : ℕ) ≠ 0)).mp hX)
    have h_loc_12698 : wei_130 D S.wei_121 S.δ0 a ^ 2 < X :=
      lt_of_le_of_lt (hn.trans hN) (mul_lt_of_lt_one_left (zero_lt_iff.mpr h_loc_24386) h2)
    have h4 := pow_lt_pow_left₀ h_loc_12698 zero_le' two_ne_zero
    rw [← hX, ← pow_mul] at h4
    exact lt_irrefl _ h4

theorem lt_of_log_lt_3 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : eta_100 γ < eta_100 γ') :
    γ < γ' := by
  rw [eq_of_power_series_of_neg_coeff_zero h, eq_of_power_series_of_neg_coeff_zero h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem leading_lt_of_order_eq {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : sum_109 γ = sum_109 γ')
    (hlt : γ < γ') : eta_100 γ < eta_100 γ' := by
  rcases lt_trichotomy (eta_100 γ) (eta_100 γ') with hl | hl | hl
  · exact hl
  · exact absurd (eq_limit_of_normalized_gap h h' hl ho) (ne_of_lt hlt)
  · exact absurd (lt_of_log_lt_3 h' h hl) (lt_asymm hlt)

theorem valuation_eighth_root_algebra_map {K F : Type} [Field K] [Field F] [Algebra K F]
    (w : Valuation F Γ) (z : K) (hz : z ^ 8 = -1) : w (algebraMap K F z) = 1 := by
  have h1 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_loc_9582 : w (algebraMap K F z) ^ 8 = 1 := by
    rw [← Valuation.map_pow, h1, Valuation.map_neg, Valuation.map_one]
  rcases lt_trichotomy (w (algebraMap K F z)) 1 with h | h | h
  · exact absurd h_loc_9582 (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
  · exact h
  · exact absurd h_loc_9582 (ne_of_gt (one_lt_pow₀ h (by norm_num)))

theorem exists_common_directional_scale {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData p K F D) (a : Fin 4 → F) (hs : ∀ i, a i ≠ 0)
    (hO : ∀ i j, S.wei_121 (a i - a j) < n746359 S.wei_121 a) (d : S.Dir) :
    ∃ N : Γ, N ≠ 0 ∧ ∀ i, S.w d (a i) = N := by
  obtain ⟨j, -, hj⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.wei_121 (a i))
  have hj' : n746359 S.wei_121 a = S.wei_121 (a j) := hj
  refine ⟨S.w d (a j), (Valuation.ne_zero_iff _).mpr (hs j), fun i => ?_⟩
  by_cases hij : a i - a j = 0
  · rw [sub_eq_zero.mp hij]
  have h0 : S.wei_121 (a i - a j) ≠ 0 := (Valuation.ne_zero_iff _).mpr hij
  have h_loc_23187 : S.wei_121 (a j) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs j)
  have h1 : S.wei_121 (a i - a j) < S.wei_121 (a j) := hj' ▸ hO i j
  have h2 : eta_100 (S.wei_121 (a i - a j)) < eta_100 (S.wei_121 (a j)) :=
    leading_lt_of_order_eq h0 h_loc_23187 (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1]) h1
  have h3 : S.w d (a i - a j) < S.w d (a j) :=
    lt_of_log_lt_3 ((Valuation.ne_zero_iff _).mpr hij)
      ((Valuation.ne_zero_iff _).mpr (hs j)) (by rw [S.size, S.size]; exact h2)
  calc S.w d (a i) = S.w d ((a i - a j) + a j) := by rw [sub_add_cancel]
    _ = S.w d (a j) := Valuation.map_add_eq_of_lt_right _ h3

theorem coordinate_ratio_eq_one_of_constant {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (N : Γ)
    (hN : N ≠ 0) (hb : ∀ k, w (b k) = N) : e721402 w b = 1 := by
  have hA : n746359 w b = N := by
    unfold n746359
    simp only [hb]
    exact Finset.sup_const Finset.univ_nonempty N
  unfold e721402
  rw [hA, hb 0, hb 1, max_self]
  exact div_self hN

theorem twist_coordinate_valuation {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F)
    (hζ : w ζ = 1) (N : Γ) (ha : ∀ k, w (a k) = N) (q : Fin 3 × Bool) (k : Fin 4) :
    w (exi_103 a ζ q k) = N := by
  obtain ⟨i, s⟩ := q
  have hf : ∀ k, w (pro_100 ζ i a k) = N := by
    intro k
    fin_cases i <;> fin_cases k <;> simp [pro_100, ha, hζ]
  cases s <;> fin_cases k <;> simp [exi_103, max_101, exi_116, hf]

theorem directional_bound_of_correspondence_28 (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X) (ho : LatticeSpanningWitness D S.wei_121 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.wei_121 a ^ 4)
    (hO : ∀ i j, S.wei_121 (a i - a j) < n746359 S.wei_121 a) :
    ∀ d q, ¬ e721402 (S.w d) (exi_103 a (algebraMap K F z) q) < 1 := by
  intro d q
  obtain ⟨N, hN, hw⟩ := exists_common_directional_scale S a hs.ne hO d
  rw [coordinate_ratio_eq_one_of_constant (S.w d) _ N hN
    (twist_coordinate_valuation (S.w d) a _ (valuation_eighth_root_algebra_map (S.w d) z hz) N hw q)]
  exact lt_irrefl 1

theorem lt_of_order_lt {γ γ' : Γ} (h' : γ' ≠ 0) (hl : eta_100 γ < eta_100 γ') : γ < γ' := by
  by_cases h : γ = 0
  · rw [h]; exact zero_lt_iff.mpr h'
  rw [eq_of_power_series_of_neg_coeff_zero h, eq_of_power_series_of_neg_coeff_zero h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem first_coordinate_lt {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : sum_109 γ = sum_109 γ')
    (hlt : γ < γ') : eta_100 γ < eta_100 γ' := by
  rcases lt_trichotomy (eta_100 γ) (eta_100 γ') with hl | hl | hl
  · exact hl
  · exact absurd (eq_limit_of_normalized_gap h h' hl ho) (ne_of_lt hlt)
  · exact absurd (lt_of_order_lt h hl) (not_lt_of_gt hlt)

theorem directional_valuation_eq_tuple_max {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (hO : ∀ i j, S.wei_121 (a i - a j) < n746359 S.wei_121 a) (d : S.Dir)
    (i : Fin 4) : S.w d (a i) = n746359 (S.w d) a := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.wei_121 (a i))
  have hk' : n746359 S.wei_121 a = S.wei_121 (a k) := hk
  have hak : a k ≠ 0 := by
    intro h0
    have := hO k k
    rw [hk', h0] at this
    simp at this
  have hj : ∀ j, S.w d (a j) = S.w d (a k) := by
    intro j
    apply Valuation.map_eq_of_sub_lt
    by_cases hz : a j - a k = 0
    · rw [hz, map_zero]; exact zero_lt_iff.mpr (by simpa using hak)
    apply lt_of_order_lt (by simpa using hak)
    rw [S.size, S.size]
    apply first_coordinate_lt (by simpa using hz) (by simpa using hak)
      (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1])
    rw [← hk']; exact hO j k
  have hs : n746359 (S.w d) a = S.w d (a k) := by
    unfold n746359
    simp only [hj]
    exact Finset.sup_const Finset.univ_nonempty _
  rw [hj i, hs]

theorem top_bound_of_small_differences {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (ζ : F) (X : Γ) (ht : Top S a ζ X)
    (hB : X ^ 2 = f670928 D S.wei_121 a ^ 4) (hO : ∀ i j, S.wei_121 (a i - a j) < n746359 S.wei_121 a)
    (hC : ∀ d q, ¬ e721402 (S.w d) (exi_103 a ζ q) < 1)
    (hR : ∀ d q, ¬ measure_regular_on D (S.w d) (S.δ d) (exi_103 a ζ q)) (d : S.Dir) :
    X ^ 2 ≤ f670928 D (S.w d) a ^ 4 := by
  have h_loc_3051 : ∀ i, S.wei_121 (a i) = n746359 S.wei_121 a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.wei_121 (a i))
    have hk' : n746359 S.wei_121 a = S.wei_121 (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  have hle : ∀ d, f670928 D (S.w d) a ≤ f670928 D S.wei_121 a := by
    intro d
    have h1 := ht.1.2.2.2 d
    unfold valuation_parameter_1 at h1
    rw [dif_neg (fun ⟨q, hq⟩ => hR d q hq), dif_neg (fun ⟨q, hq⟩ => hC d q hq), hB] at h1
    have h2 := le_trans (pow_le_pow_left' (le_max_left _ (wei_130 D (S.w d) (S.δ d) a)) 4) h1
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h2
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D a q.1 q.2))
  set g := exi_101 D a q.1 q.2 / (a q.1 * a q.2) with hg
  have com_102 : ∀ v : Valuation F Γ, (∀ i, v (a i) = n746359 v a) → v g ≤ f670928 D v a := by
    intro v wed_100
    rw [hg, map_div₀, map_mul, wed_100, wed_100, ← pow_two, f670928, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_left (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (exi_101 D a q.1 q.2))
      (Finset.mem_univ q)) _
  have hg0 : S.wei_121 g = f670928 D S.wei_121 a := by
    rw [hg, map_div₀, map_mul, h_loc_3051, h_loc_3051, ← pow_two, f670928]
    exact congrArg (· / n746359 S.wei_121 a ^ 2) hq.symm
  have hY : f670928 D S.wei_121 a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  have hgne : g ≠ 0 := by
    intro h0; apply hY; rw [← hg0, h0, map_zero]
  have h_loc_20383 : ∀ d, S.w d g ≠ 0 := fun d => by simpa using hgne
  have finite_criterion_of_specialization : ∀ d, 0 ≤ sum_109 (S.w d g) := by
    intro d
    have h1 : S.w d g ≤ f670928 D S.wei_121 a :=
      le_trans (com_102 (S.w d) (directional_valuation_eq_tuple_max S a hO d)) (hle d)
    have h2 := (valuation_le_iff_inv_mul_mem_comap (h_loc_20383 d) hY (by rw [S.size, hg0])).mp h1
    rw [← hg0, S.sum_compl_eq_zero_1] at h2
    exact h2
  have heq : S.w d g = f670928 D S.wei_121 a :=
    eq_limit_of_normalized_gap (h_loc_20383 d) hY (by rw [S.size, hg0]) (by rw [directional_orders_zero S g finite_criterion_of_specialization d, ← hg0, S.sum_compl_eq_zero_1])
  rw [hB]
  apply pow_le_pow_left'
  rw [← heq]
  exact com_102 (S.w d) (directional_valuation_eq_tuple_max S a hO d)

theorem four_max_constant {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) (t : Γ)
    (h : ∀ i, v (c i) = t) : n746359 v c = t := by
  unfold n746359
  simp only [h]
  exact Finset.sup_const Finset.univ_nonempty _

theorem pair_minor_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (a : Fin 4 → F) (z : K) (t : Γ) (hz : v (algebraMap K F z) = 1)
    (ht : ∀ i, v (a i) = t) (q : Fin 3 × Bool) :
    v (![exi_101 D a 2 3, exi_101 D a 1 3, exi_101 D a 1 2] q.1) / t ^ 2 ≤ o153732 D v (exi_103 a (algebraMap K F z) q) := by
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have hc : ∀ i, v (exi_103 a (algebraMap K F z) q i) = t := by
    obtain ⟨i, s⟩ := q
    intro k
    fin_cases i <;> cases s <;> fin_cases k <;>
      simp [exi_103, max_101, pro_100, exi_116, map_mul, hz, ht]
  unfold o153732
  rw [four_max_constant v _ t hc, div_eq_mul_inv, div_eq_mul_inv]
  apply mul_le_mul_left
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;>
    simp [exi_103, max_101, pro_100, exi_116, exi_101, hD, Derivation.leibniz]
  all_goals
    have e : a 2 * (algebraMap K F z * D (a 1)) - algebraMap K F z * a 1 * D (a 2) =
        -algebraMap K F z * (a 1 * D (a 2) - a 2 * D (a 1)) := by ring
    rw [e, map_mul, Valuation.map_neg, hz, one_mul]
    simp

theorem top_generic_fiber_estimate (h_le_3895 : Choice) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K)
    (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X)
    (hB : X ^ 2 = f670928 D S.wei_121 a ^ 4) (d : S.Dir) (q : Fin 3 × Bool)
    (hem : ¬ e721402 (S.w d) (exi_103 a (algebraMap K F z) q) < 1) (g : F)
    (hg : S.w d g = f670928 D S.wei_121 a) (hgn : S.w d g ≤ o153732 D (S.w d) (exi_103 a (algebraMap K F z) q)) :
    ¬ measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q) := by
  intro hR
  have hR' := hR
  unfold measure_regular_on at hR'
  rw [if_neg hem] at hR'
  obtain ⟨-, -, hnn, -⟩ := hR'
  have h2 : S.w d 2 < 1 := by
    by_cases h_le_6587 : S.w d (2 : F) = 0
    · rw [h_le_6587]; exact zero_lt_one
    have h0 : S.wei_121 (2 : F) < 1 := by simpa using S.small
    have h_loc_9568 : (2 : F) ≠ 0 := fun h => h_le_6587 (by rw [h, map_zero])
    apply lt_of_order_lt one_ne_zero
    rw [S.size]
    have := first_coordinate_lt (γ := S.wei_121 (2 : F)) (γ' := S.wei_121 1) (by simpa using h_loc_9568)
      (by simp) (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1]) (by simpa using h0)
    simpa using this
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_loc_10912 := (h_le_3895 K F D (S.w d) (S.δ d) a (algebraMap K F z) h2 (S.ap d) hz' hs q).2 hR
  have hb := ht.1.2.2.2 d
  rw [h_loc_10912.1, hB] at hb
  have hz2 : (o153732 D (S.w d) (exi_103 a (algebraMap K F z) q) *
      f670928 D (S.w d) (exi_103 a (algebraMap K F z) q)) ^ 2 ≤ distinguished_value_1 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q) := by
    unfold distinguished_value_1
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have h_mem_1528 : f670928 D S.wei_121 a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have hY : f670928 D S.wei_121 a ≤ o153732 D (S.w d) (exi_103 a (algebraMap K F z) q) := hg ▸ hgn
  have hpos : 0 < o153732 D (S.w d) (exi_103 a (algebraMap K F z) q) :=
    lt_of_lt_of_le (zero_lt_iff.mpr h_mem_1528) hY
  have hm : f670928 D S.wei_121 a * f670928 D S.wei_121 a <
      o153732 D (S.w d) (exi_103 a (algebraMap K F z) q) * f670928 D (S.w d) (exi_103 a (algebraMap K F z) q) :=
    lt_of_le_of_lt (mul_le_mul_left hY _)
      (mul_lt_mul_of_pos_left (lt_of_le_of_lt hY hnn) hpos)
  have par_101 := pow_lt_pow_left₀ hm zero_le two_ne_zero
  have e : (f670928 D S.wei_121 a * f670928 D S.wei_121 a) ^ 2 = f670928 D S.wei_121 a ^ 4 := by
    rw [← sq, ← pow_mul]
  rw [e] at par_101
  exact absurd (lt_of_lt_of_le par_101 (le_trans hz2 hb)) (lt_irrefl _)

theorem valuation_map_eq_one_of_pow_eight_eq_neg_one {K F : Type} [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    (z : K) (hz : z ^ 8 = -1) : v (algebraMap K F z) = 1 := by
  have h_loc_9582 : v (algebraMap K F z) ^ 8 = 1 := by
    rw [← map_pow, ← map_pow, hz, map_neg, map_one, Valuation.map_neg, map_one]
  rcases lt_trichotomy (v (algebraMap K F z)) 1 with h | h | h
  · exact absurd h_loc_9582 (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
  · exact h
  · exact absurd h_loc_9582 (ne_of_gt (one_lt_pow₀ h (by norm_num)))

theorem top_directional_estimate (h_le_3895 : Choice) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a)
    (ht : Top S a (algebraMap K F z) X) (hB : X ^ 2 = f670928 D S.wei_121 a ^ 4)
    (hO : ∀ i j, S.wei_121 (a i - a j) < n746359 S.wei_121 a)
    (hC : ∀ d q, ¬ e721402 (S.w d) (exi_103 a (algebraMap K F z) q) < 1)
    (hL : ∀ d (f : Fin 3), S.w d (![exi_101 D a 2 3 / (a 2 * a 3), exi_101 D a 1 3 / (a 1 * a 3),
      exi_101 D a 1 2 / (a 1 * a 2)] f) = f670928 D S.wei_121 a) :
    ∀ d q, ¬ measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q) := by
  intro d q
  have ht' := directional_valuation_eq_tuple_max S a hO d
  have has_independent_restrictions := pair_minor_valuation_bound D (S.w d) a z (n746359 (S.w d) a) (valuation_map_eq_one_of_pow_eight_eq_neg_one _ z hz) ht' q
  refine top_generic_fiber_estimate h_le_3895 D S a z X hz hs ht hB d q (hC d q) _ (hL d q.1) ?_
  refine le_trans (le_of_eq ?_) has_independent_restrictions
  obtain ⟨i, s⟩ := q
  fin_cases i <;> simp [map_div₀, map_mul, ht', sq]

theorem direction_bound_of_sub_constant {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (g : F) (κ : K) (Y : Γ)
    (hκ : S.wei_121 (algebraMap K F κ) = Y) (hg : S.wei_121 (g - algebraMap K F κ) < Y) (d : S.Dir) :
    S.w d g = Y := by
  have hY : Y ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hg)
  have hc0 : algebraMap K F κ ≠ 0 := fun h => hY (by rw [← hκ, h, map_zero])
  have h_loc_3023 : S.w d (algebraMap K F κ) ≠ 0 := by simpa using hc0
  have hcd : S.w d (algebraMap K F κ) = Y := by
    rw [← hκ]
    exact eq_limit_of_normalized_gap h_loc_3023 (by simpa using hc0) (S.size _ _) (by rw [S.const, S.sum_compl_eq_zero_1])
  rw [← hcd]
  apply Valuation.map_eq_of_sub_lt
  by_cases hz : g - algebraMap K F κ = 0
  · rw [hz, map_zero]; exact zero_lt_iff.mpr h_loc_3023
  apply lt_of_order_lt h_loc_3023
  rw [S.size, S.size]
  exact first_coordinate_lt (by simpa using hz) (by simpa using hc0) (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1])
    (hκ ▸ hg)

namespace PermutationProducts

theorem sup_univ_equiv {ι : Type} [Fintype ι] (e : ι ≃ ι) (f : ι → Γ) :
    (Finset.univ.sup fun i => f (e i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (e i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => f (e i)) (Finset.mem_univ (e.symm i))
    simpa using h

theorem four_max_unit_perm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a c u : Fin 4 → F) (e : Fin 4 ≃ Fin 4)
    (hu : ∀ i, D (u i) = 0) (hw : ∀ i, w (u i) = 1) (hc : ∀ i, c i = u i * a (e i)) :
    n746359 w c = n746359 w a ∧ f670928 D w c = f670928 D w a := by
  have wed_100 : ∀ i, w (c i) = w (a (e i)) := fun i => by rw [hc, map_mul, hw, one_mul]
  have hp : ∀ i j, w (exi_101 D c i j) = w (exi_101 D a (e i) (e j)) := by
    intro i j
    have h : exi_101 D c i j = u i * u j * exi_101 D a (e i) (e j) := by
      simp only [exi_101, hc, Derivation.leibniz, hu, smul_zero, add_zero, smul_eq_mul]
      ring
    rw [h, map_mul, map_mul, hw, hw, one_mul, one_mul]
  have hn : n746359 w c = n746359 w a := by
    unfold n746359
    simp only [wed_100]
    exact sup_univ_equiv e (fun i => w (a i))
  refine ⟨hn, ?_⟩
  unfold f670928
  rw [hn]
  congr 1
  simp only [hp]
  exact sup_univ_equiv (e.prodCongr e) (fun q : Fin 4 × Fin 4 => w (exi_101 D a q.1 q.2))

theorem twist_preserves_tuple_max {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : w (algebraMap K F z) = 1) (q : Fin 3 × Bool) :
    n746359 w (exi_103 a (algebraMap K F z) q) = n746359 w a ∧ f670928 D w (exi_103 a (algebraMap K F z) q) = f670928 D w a := by
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have hu1 : ∀ i, D ((1 : Fin 4 → F) i) = 0 := fun i => by simp
  have hw1 : ∀ i, w ((1 : Fin 4 → F) i) = 1 := fun i => by simp
  have h_loc_19454 : ∀ i, D (![1, algebraMap K F z, 1, algebraMap K F z] i) = 0 := by
    intro i; fin_cases i <;> simp [hD]
  have hwz : ∀ i, w (![1, algebraMap K F z, 1, algebraMap K F z] i) = 1 := by
    intro i; fin_cases i <;> simp [hz]
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact four_max_unit_perm D w a _ 1 ⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩
      hu1 hw1 (by intro k; fin_cases k <;> simp [exi_103, max_101, pro_100, exi_116])
  · exact four_max_unit_perm D w a _ 1 ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩
      hu1 hw1 (by intro k; fin_cases k <;> simp [exi_103, max_101, pro_100, exi_116])
  · exact four_max_unit_perm D w a _ 1 ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩
      hu1 hw1 (by intro k; fin_cases k <;> simp [exi_103, max_101, pro_100, exi_116])
  · exact four_max_unit_perm D w a _ 1 ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩
      hu1 hw1 (by intro k; fin_cases k <;> simp [exi_103, max_101, pro_100, exi_116])
  · exact four_max_unit_perm D w a _ _ ⟨![0, 3, 2, 1], ![0, 3, 2, 1], by decide, by decide⟩
      h_loc_19454 hwz (by intro k; fin_cases k <;> simp [exi_103, max_101, pro_100, exi_116])
  · exact four_max_unit_perm D w a _ _ ⟨![2, 1, 0, 3], ![2, 1, 0, 3], by decide, by decide⟩
      h_loc_19454 hwz (by intro k; fin_cases k <;> simp [exi_103, max_101, pro_100, exi_116])

theorem directional_bound_of_correspondence_2 (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X) (ho : LatticeSpanningWitness D S.wei_121 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.wei_121 a ^ 4)
    (hO : ∀ i j, S.wei_121 (a i - a j) < n746359 S.wei_121 a) (hC : ∀ d q, ¬ e721402 (S.w d) (exi_103 a (algebraMap K F z) q) < 1) :
    S.wei_121 ((m768693 D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (exi_101 D a 1 3 / (a 1 * a 3)) * (exi_101 D a 2 3 / (a 2 * a 3))) < f670928 D S.wei_121 a ^ 2 := by
  have eva_108 := hs.ne
  have h_loc_3051 : ∀ i, S.wei_121 (a i) = n746359 S.wei_121 a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.wei_121 (a i))
    have hk' : n746359 S.wei_121 a = S.wei_121 (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  have hnA : n746359 S.wei_121 a ≠ 0 := by rw [← h_loc_3051 0]; simpa using eva_108 0
  have h2 : S.wei_121 2 < 1 := by simpa using S.small
  have h_le_8419 : X ≤ f670928 D S.wei_121 a ^ 2 := by
    have h : X ^ 2 ≤ (f670928 D S.wei_121 a ^ 2) ^ 2 := by rw [hB, ← pow_mul]
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h
  have hY : f670928 D S.wei_121 a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have h_le_5311 : 0 < f670928 D S.wei_121 a ^ 2 := zero_lt_iff.mpr (pow_ne_zero 2 hY)
  have smo_100 : zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z) = dis_105 D S.wei_121 S.δ0 a := by
    unfold zpow_mul_mem_padic_int_iff
    rw [dif_neg ho.1, dif_neg (fun ⟨q, hq⟩ => hA q hq)]
  have h_loc_6260 : val_173 D S.wei_121 S.δ0 a ≤ dis_105 D S.wei_121 S.δ0 a := by
    unfold dis_105
    exact Finset.le_sup (f := fun k => val_173 D S.wei_121 S.δ0 (tra_100 k a)) (Finset.mem_univ 0)
  have h_loc_4149 : val_173 D S.wei_121 S.δ0 a = n746359 S.wei_121 a * S.wei_121 (gro_100 D S.δ0 a) := by
    unfold val_173; rw [if_pos (h_loc_3051 0)]
  have pol_110 : S.wei_121 (gro_100 D S.δ0 a * a 0) < f670928 D S.wei_121 a ^ 2 := by
    rw [map_mul, h_loc_3051 0, mul_comm, ← h_loc_4149]
    calc val_173 D S.wei_121 S.δ0 a ≤ zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z) := smo_100 ▸ h_loc_6260
      _ ≤ S.wei_121 2 * X := ht.2.2.1
      _ ≤ S.wei_121 2 * f670928 D S.wei_121 a ^ 2 := mul_le_mul' le_rfl h_le_8419
      _ < f670928 D S.wei_121 a ^ 2 := mul_lt_of_lt_one_left h_le_5311 h2
  have mat_106 : ∀ i j, S.wei_121 (exi_101 D a i j / (a i * a j)) ≤ f670928 D S.wei_121 a := by
    intro i j
    rw [map_div₀, map_mul, h_loc_3051, h_loc_3051, ← pow_two, f670928, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D a q.1 q.2))
      (Finset.mem_univ (i, j))) le_rfl
  have hu : ∀ i, S.wei_121 (a i / a 0 - 1) < 1 := by
    intro i
    have e : a i / a 0 - 1 = (a i - a 0) / a 0 := by field_simp [eva_108 0]
    rw [e, map_div₀, h_loc_3051 0]
    exact (div_lt_one₀ (zero_lt_iff.mpr hnA)).mpr (hO i 0)
  have hm : ∀ x y : F, S.wei_121 (x - 1) < 1 → S.wei_121 (y - 1) < 1 → S.wei_121 (x * y - 1) < 1 := by
    intro x y hx hy
    have hy1 : S.wei_121 y = 1 := by
      have := Valuation.map_eq_of_sub_lt S.wei_121 (by rwa [map_one] : S.wei_121 (y - 1) < S.wei_121 1)
      rwa [map_one] at this
    have e : x * y - 1 = (x - 1) * y + (y - 1) := by ring
    rw [e]
    apply Valuation.map_add_lt _ _ hy
    rw [map_mul, hy1, mul_one]; exact hx
  have hr1 : S.wei_121 (a 1 * a 2 * a 3 / a 0 ^ 3 - 1) < 1 := by
    have e : a 1 * a 2 * a 3 / a 0 ^ 3 = a 1 / a 0 * (a 2 / a 0) * (a 3 / a 0) := by
      field_simp [eva_108 0]
    rw [e]; exact hm _ _ (hm _ _ (hu 1) (hu 2)) (hu 3)
  have rea_104 : S.wei_121 (1 - (a 1 * a 2 * a 3 / a 0 ^ 3) ^ 2) < 1 := by
    rw [Valuation.map_sub_swap, sq]; exact hm _ _ hr1 hr1
  have polynomial_relation_iff : S.wei_121 (exi_101 D a 1 3 / (a 1 * a 3) * (exi_101 D a 2 3 / (a 2 * a 3)) *
      (1 - (a 1 * a 2 * a 3 / a 0 ^ 3) ^ 2)) < f670928 D S.wei_121 a ^ 2 := by
    rw [map_mul, map_mul]
    calc _ ≤ f670928 D S.wei_121 a * f670928 D S.wei_121 a * S.wei_121 (1 - (a 1 * a 2 * a 3 / a 0 ^ 3) ^ 2) :=
          mul_le_mul' (mul_le_mul' (mat_106 1 3) (mat_106 2 3)) le_rfl
      _ < f670928 D S.wei_121 a * f670928 D S.wei_121 a := mul_lt_of_lt_one_right (by rw [← sq]; exact h_le_5311) rea_104
      _ = f670928 D S.wei_121 a ^ 2 := (sq _).symm
  have e : (m768693 D S.δ0 a 0 / a 0 ^ 3) ^ 2 + exi_101 D a 1 3 / (a 1 * a 3) * (exi_101 D a 2 3 / (a 2 * a 3)) =
      gro_100 D S.δ0 a * a 0 + exi_101 D a 1 3 / (a 1 * a 3) * (exi_101 D a 2 3 / (a 2 * a 3)) *
        (1 - (a 1 * a 2 * a 3 / a 0 ^ 3) ^ 2) := by
    simp only [gro_100]
    field_simp [eva_108 0, eva_108 1, eva_108 2, eva_108 3]
    ring
  rw [e]
  exact Valuation.map_add_lt _ pol_110 polynomial_relation_iff

theorem mixed_determinant_expansion {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) :
    m768693 D δ b 0 = 4 * (b 1 * D (b 2) * δ (b 3) - b 1 * δ (b 2) * D (b 3) - D (b 1) * b 2 * δ (b 3)
      + D (b 1) * δ (b 2) * b 3 + δ (b 1) * b 2 * D (b 3) - δ (b 1) * D (b 2) * b 3) ∧
    m768693 D δ b 1 = 4 * (b 0 * D (b 2) * δ (b 3) - b 0 * δ (b 2) * D (b 3) - D (b 0) * b 2 * δ (b 3)
      + D (b 0) * δ (b 2) * b 3 + δ (b 0) * b 2 * D (b 3) - δ (b 0) * D (b 2) * b 3) ∧
    m768693 D δ b 2 = 4 * (b 0 * D (b 1) * δ (b 3) - b 0 * δ (b 1) * D (b 3) - D (b 0) * b 1 * δ (b 3)
      + D (b 0) * δ (b 1) * b 3 + δ (b 0) * b 1 * D (b 3) - δ (b 0) * D (b 1) * b 3) ∧
    m768693 D δ b 3 = 4 * (b 0 * D (b 1) * δ (b 2) - b 0 * δ (b 1) * D (b 2) - D (b 0) * b 1 * δ (b 2)
      + D (b 0) * δ (b 1) * b 2 + δ (b 0) * b 1 * D (b 2) - δ (b 0) * D (b 1) * b 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [m768693, row_100, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply] <;>
    simp [Fin.succAbove] <;> ring_nf

theorem twist_minor_eq_up_to_sign {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) (hq : q.1 ≠ 2)
    (k : Fin 4) : ∃ j, m768693 D δ (exi_103 a ζ q) k = m768693 D δ a j ∨ m768693 D δ (exi_103 a ζ q) k = -m768693 D δ a j := by
  obtain ⟨i, s⟩ := q
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp_all
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  obtain ⟨h0, h1, h2, h3⟩ := mixed_determinant_expansion D δ (exi_103 a ζ (i, s))
  obtain ⟨symmetric_shear_conjugation, g1, g2, lift_compatibility_of_intertwining⟩ := mixed_determinant_expansion D δ a
  rcases hi with rfl | rfl <;> cases s <;> rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [h0, h1, h2, h3] <;>
    simp only [exi_103, max_101, pro_100, exi_116, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Bool.false_eq_true, ite_false, ite_true] <;>
    first
    | (refine ⟨0, Or.inl ?_⟩; rw [symmetric_shear_conjugation] <;> ring1)
    | (refine ⟨0, Or.inr ?_⟩; rw [symmetric_shear_conjugation] <;> ring1)
    | (refine ⟨1, Or.inl ?_⟩; rw [g1] <;> ring1)
    | (refine ⟨1, Or.inr ?_⟩; rw [g1] <;> ring1)
    | (refine ⟨2, Or.inl ?_⟩; rw [g2] <;> ring1)
    | (refine ⟨2, Or.inr ?_⟩; rw [g2] <;> ring1)
    | (refine ⟨3, Or.inl ?_⟩; rw [lift_compatibility_of_intertwining] <;> ring1)
    | (refine ⟨3, Or.inr ?_⟩; rw [lift_compatibility_of_intertwining] <;> ring1)

theorem valuation_pow_difference_lt_pow {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (t : Γ)
    (hx : v x ≤ t) (hy : v y ≤ t) (hxy : v (x - y) < t) (n : ℕ) (hn : n ≠ 0) :
    v (x ^ n - y ^ n) < t ^ n := by
  rw [← geom_sum₂_mul, map_mul]
  have hs : v (∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i)) ≤ t ^ (n - 1) := by
    apply Valuation.map_sum_le
    intro i hi
    have hi' : i ≤ n - 1 := by have := Finset.mem_range.mp hi; omega
    rw [map_mul, map_pow, map_pow]
    calc v x ^ i * v y ^ (n - 1 - i) ≤ t ^ i * t ^ (n - 1 - i) :=
          mul_le_mul' (pow_le_pow_left' hx i) (pow_le_pow_left' hy _)
      _ = t ^ (n - 1) := by rw [← pow_add]; congr 1; omega
  have ht : t ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hxy)
  calc _ ≤ t ^ (n - 1) * v (x - y) := mul_le_mul' hs le_rfl
    _ < t ^ (n - 1) * t := mul_lt_mul_of_pos_left hxy (zero_lt_iff.mpr (pow_ne_zero _ ht))
    _ = t ^ n := by rw [← pow_succ]; congr 1; omega

theorem generic_fiber_derivation_relation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F)
    (hx : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hd : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2)) :
    a 0 ^ 7 * m768693 D δ a 1 - a 1 ^ 7 * m768693 D δ a 0 =
      4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) *
        exi_101 D a 2 3 ∧
    a 0 ^ 7 * m768693 D δ a 2 + a 2 ^ 7 * m768693 D δ a 0 =
      4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) *
        exi_101 D a 1 3 ∧
    a 0 ^ 7 * m768693 D δ a 3 + a 3 ^ 7 * m768693 D δ a 0 =
      4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) *
        exi_101 D a 1 2 := by
  obtain ⟨symmetric_shear_conjugation, g1, g2, lift_compatibility_of_intertwining⟩ := mixed_determinant_expansion D δ a
  refine ⟨?_, ?_, ?_⟩
  · rw [symmetric_shear_conjugation, g1, exi_101]
    linear_combination (4 * (D (a 2) * δ (a 3) - δ (a 2) * D (a 3))) * hx -
      (4 * (a 2 * δ (a 3) - δ (a 2) * a 3)) * hd
  · rw [symmetric_shear_conjugation, g2, exi_101]
    linear_combination (4 * (D (a 1) * δ (a 3) - δ (a 1) * D (a 3))) * hx -
      (4 * (a 1 * δ (a 3) - δ (a 1) * a 3)) * hd
  · rw [symmetric_shear_conjugation, lift_compatibility_of_intertwining, exi_101]
    linear_combination (4 * (D (a 1) * δ (a 2) - δ (a 1) * D (a 2))) * hx -
      (4 * (a 1 * δ (a 2) - δ (a 1) * a 2)) * hd

theorem dyadic_minor_estimate {F : Type} [Field F] (v : Valuation F Γ) (x y M M0 η P s : F)
    (N f670928 : Γ) (hs : s = 1 ∨ s = -1) (hx : v x = N) (hy : v y = N) (hxy : v (y - x) < N)
    (hN : N ≠ 0) (hep : f670928 ≠ 0) (h2 : v 2 < 1) (first_period_eq : v M0 ≤ f670928 * N ^ 3) (hη : v η < N ^ 8)
    (hP : v P ≤ f670928 * N ^ 2) (local_valuation_transfer_of_variable_family : x ^ 7 * M + s * y ^ 7 * M0 = η * P) :
    v (M - M0) < f670928 * N ^ 3 := by
  have hE : 0 < f670928 * N ^ 3 := zero_lt_iff.mpr (mul_ne_zero hep (pow_ne_zero _ hN))
  have double_block_equiv_1 : 0 < f670928 * N ^ 2 := zero_lt_iff.mpr (mul_ne_zero hep (pow_ne_zero _ hN))
  have polynomial_data_11 : 0 < N ^ 7 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have hvs : v s = 1 := by rcases hs with rfl | rfl <;> simp
  have e1 : N ^ 8 * (f670928 * N ^ 2) = N ^ 7 * (f670928 * N ^ 3) := by
    have a1 : N ^ 8 = N ^ 7 * N := pow_succ N 7
    have a2 : N ^ 3 = N ^ 2 * N := pow_succ N 2
    rw [a1, a2]; ac_rfl
  have hA : v (η * P) < N ^ 7 * (f670928 * N ^ 3) := by
    rw [map_mul, ← e1]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hP zero_le) (mul_lt_mul_of_pos_right hη double_block_equiv_1)
  have hB : v (s * (y ^ 7 - x ^ 7) * M0) < N ^ 7 * (f670928 * N ^ 3) := by
    rw [map_mul, map_mul, hvs, one_mul]
    have hd := valuation_pow_difference_lt_pow v y x N hy.le hx.le hxy 7 (by norm_num)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left first_period_eq zero_le) (mul_lt_mul_of_pos_right hd hE)
  have hC : v (M + s * M0) < f670928 * N ^ 3 := by
    have e2 : x ^ 7 * (M + s * M0) = η * P - s * (y ^ 7 - x ^ 7) * M0 := by
      rw [← local_valuation_transfer_of_variable_family]; ring
    have h3 : v (x ^ 7 * (M + s * M0)) < N ^ 7 * (f670928 * N ^ 3) := by
      rw [e2]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hA hB)
    rw [map_mul, map_pow, hx] at h3
    exact (mul_lt_mul_iff_right₀ polynomial_data_11).mp h3
  rcases hs with rfl | rfl
  · have spe_100 : M - M0 = (M + 1 * M0) - 2 * M0 := by ring
    rw [spe_100]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _)      (max_lt hC ?_)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left      first_period_eq zero_le) (mul_lt_of_lt_one_left hE h2)
  · have spe_100 : M - M0 = M + -1 * M0 := by ring
    rw [spe_100]; exact hC

theorem directional_bound_of_correspondence_5 (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X) (ho : LatticeSpanningWitness D S.wei_121 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.wei_121 a ^ 4)
    (hO : ∀ i j, S.wei_121 (a i - a j) < n746359 S.wei_121 a) (hC : ∀ d q, ¬ e721402 (S.w d) (exi_103 a (algebraMap K F z) q) < 1) :
    ∀ q : Fin 3 × Bool, q.1 ≠ 2 → ∀ k,
      S.wei_121 (m768693 D S.δ0 (exi_103 a (algebraMap K F z) q) k - m768693 D S.δ0 a 0) < f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 3 := by
  intro q hq k
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have wed_100 : ∀ i, S.wei_121 (a i) = n746359 S.wei_121 a := by
    obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.wei_121 (a i))
    have hm' : n746359 S.wei_121 a = S.wei_121 (a m) := hm
    intro i
    rw [hm']
    apply Valuation.map_eq_of_sub_lt
    rw [← hm']; exact hO i m
  have hN : n746359 S.wei_121 a ≠ 0 := by rw [← wed_100 0]; simpa using hs.ne 0
  have hep : f670928 D S.wei_121 a ≠ 0 := by
    intro h0; apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have hE : 0 < f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 3 :=
    zero_lt_iff.mpr (mul_ne_zero hep (pow_ne_zero _ hN))
  have h2 : S.wei_121 (2 : F) < 1 := by simpa using S.small
  have h2p : 0 < S.wei_121 (2 : F) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr two_ne_zero)
  have hjm : ∀ j, S.wei_121 (m768693 D S.δ0 a j) ≤ f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 3 := by
    have hxi := ho.2.1
    unfold valuation_parameter_1 at hxi
    rw [dif_neg ho.1, dif_neg (fun ⟨q, hq⟩ => hA q hq), hB] at hxi
    have hmax : max (f670928 D S.wei_121 a) (wei_130 D S.wei_121 S.δ0 a) ≤ f670928 D S.wei_121 a :=
      (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (4 : ℕ) ≠ 0)).mp hxi.le
    intro j
    have hmn : exi_136 D S.wei_121 S.δ0 a j ≤ f670928 D S.wei_121 a :=
      le_trans (Finset.le_sup (f := exi_136 D S.wei_121 S.δ0 a) (Finset.mem_univ j))
        (le_trans (le_max_right _ _) hmax)
    unfold exi_136 at hmn
    exact (div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 3 hN))).mp hmn
  obtain ⟨e, he⟩ : ∃ e : F, e = a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4 := ⟨_, rfl⟩
  have h_ne_zero_401 : ∀ i j, S.wei_121 (a i ^ 4 - a j ^ 4) < n746359 S.wei_121 a ^ 4 := fun i j =>
    valuation_pow_difference_lt_pow S.wei_121 _ _ _ (wed_100 i).le (wed_100 j).le (hO i j) 4 (by norm_num)
  have h_le_3848 : ∀ i, S.wei_121 (a i ^ 4) ≤ n746359 S.wei_121 a ^ 4 := fun i => by rw [map_pow, wed_100]
  have hc : S.wei_121 (a 1 ^ 4 + a 2 ^ 4 - a 0 ^ 4) ≤ n746359 S.wei_121 a ^ 4 :=
    Valuation.map_sub_le _ (Valuation.map_add_le _ (h_le_3848 1) (h_le_3848 2)) (h_le_3848 0)
  have local_valuation_transfer_of_variable_family : e ^ 2 = 2 * -(e * (a 1 ^ 4 + a 2 ^ 4 - a 0 ^ 4) +
      (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4)) := by
    rw [he]; linear_combination hs.eq
  have intertwine_transformed_operator : S.wei_121 e ^ 2 < S.wei_121 2 * n746359 S.wei_121 a ^ 8 := by
    have hb : S.wei_121 e ^ 2 ≤ S.wei_121 2 * max (S.wei_121 e * n746359 S.wei_121 a ^ 4)
        (S.wei_121 (a 0 ^ 4 - a 1 ^ 4) * S.wei_121 (a 0 ^ 4 - a 2 ^ 4)) := by
      rw [← map_pow, local_valuation_transfer_of_variable_family, map_mul, Valuation.map_neg]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      refine le_trans (Valuation.map_add _ _ _) (max_le_max ?_ (le_of_eq (map_mul _ _ _)))
      rw [map_mul]
      exact mul_le_mul_of_nonneg_left hc zero_le
    have height_bound_prod : S.wei_121 (a 0 ^ 4 - a 1 ^ 4) * S.wei_121 (a 0 ^ 4 - a 2 ^ 4) < n746359 S.wei_121 a ^ 8 := by
      have := mul_lt_mul'' (h_ne_zero_401 0 1) (h_ne_zero_401 0 2) zero_le zero_le
      rwa [← pow_add] at this
    have h_loc_9978 : 0 < S.wei_121 2 * n746359 S.wei_121 a ^ 8 :=
      mul_pos h2p (zero_lt_iff.mpr (pow_ne_zero _ hN))
    rcases le_total (S.wei_121 e * n746359 S.wei_121 a ^ 4)
        (S.wei_121 (a 0 ^ 4 - a 1 ^ 4) * S.wei_121 (a 0 ^ 4 - a 2 ^ 4)) with hm | hm
    · rw [max_eq_right hm] at hb
      exact lt_of_le_of_lt hb (mul_lt_mul_of_pos_left height_bound_prod h2p)
    · rw [max_eq_left hm] at hb
      by_cases he0 : S.wei_121 e = 0
      · rw [he0, zero_pow two_ne_zero]; exact h_loc_9978
      have h1 : S.wei_121 e ≤ S.wei_121 2 * n746359 S.wei_121 a ^ 4 := by
        have h3 : S.wei_121 e * S.wei_121 e ≤ S.wei_121 e * (S.wei_121 2 * n746359 S.wei_121 a ^ 4) := by
          rw [← sq, mul_left_comm]; exact hb
        by_contra hlt
        exact absurd h3
          (not_le.mpr (mul_lt_mul_of_pos_left (not_le.mp hlt) (zero_lt_iff.mpr he0)))
      have finite_prime_condition_of_max_valuation_diff : (S.wei_121 2 * n746359 S.wei_121 a ^ 4) ^ 2 = S.wei_121 2 * (S.wei_121 2 * n746359 S.wei_121 a ^ 8) := by
        rw [mul_pow, ← pow_mul, sq, mul_assoc]
      calc S.wei_121 e ^ 2 ≤ (S.wei_121 2 * n746359 S.wei_121 a ^ 4) ^ 2 := pow_le_pow_left' h1 2
        _ = S.wei_121 2 * (S.wei_121 2 * n746359 S.wei_121 a ^ 8) := finite_prime_condition_of_max_valuation_diff
        _ < S.wei_121 2 * n746359 S.wei_121 a ^ 8 := mul_lt_of_lt_one_left h_loc_9978 h2
  obtain ⟨η, hη⟩ : ∃ η : F, η = 4 * (a 0 ^ 7 * S.δ0 (a 0) + a 3 ^ 7 * S.δ0 (a 3) -
      a 1 ^ 7 * S.δ0 (a 1) - a 2 ^ 7 * S.δ0 (a 2)) := ⟨_, rfl⟩
  have hR1 := (lattice_period_condition_holds K F S.wei_121 S.δ0 h2 S.mul_vec_projection).1 a hs.eq
  rw [← hη, ← he] at hR1
  have h_lt_140 : S.wei_121 η < n746359 S.wei_121 a ^ 8 := by
    have hsplit : η = (η + e ^ 2 / 2) - e ^ 2 / 2 := by ring
    rw [hsplit]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt hR1
        (mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ hN)) h2)
    · rw [map_div₀, map_pow, div_lt_iff₀ h2p, mul_comm]; exact intertwine_transformed_operator
  have hd : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
    have h := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    have h_loc_9582 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h_loc_9582
    norm_num at h
    linear_combination h
  obtain ⟨ist_101, ite_101, ite_102⟩ := generic_fiber_derivation_relation D S.δ0 a hs.eq hd
  rw [← hη] at ist_101 ite_101 ite_102
  have mat_106 : ∀ r s, S.wei_121 (exi_101 D a r s) ≤ f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 2 := by
    intro r s
    unfold f670928
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D a q.1 q.2))
      (Finset.mem_univ (r, s))
  have h_loc_7251 : ∀ j, S.wei_121 (m768693 D S.δ0 a j - m768693 D S.δ0 a 0) < f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 3 := by
    intro j
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
    rcases hj with rfl | rfl | rfl | rfl
    · rw [sub_self, map_zero]; exact hE
    · exact dyadic_minor_estimate S.wei_121 (a 0) (a 1) _ _ _ _ (-1) _ _ (Or.inr rfl) (wed_100 0) (wed_100 1)
        (hO 1 0) hN hep h2 (hjm 0) h_lt_140 (mat_106 2 3) (by rw [← ist_101]; ring)
    · exact dyadic_minor_estimate S.wei_121 (a 0) (a 2) _ _ _ _ 1 _ _ (Or.inl rfl) (wed_100 0) (wed_100 2)
        (hO 2 0) hN hep h2 (hjm 0) h_lt_140 (mat_106 1 3) (by rw [← ite_101]; ring)
    · exact dyadic_minor_estimate S.wei_121 (a 0) (a 3) _ _ _ _ 1 _ _ (Or.inl rfl) (wed_100 0) (wed_100 3)
        (hO 3 0) hN hep h2 (hjm 0) h_lt_140 (mat_106 1 2) (by rw [← ite_102]; ring)
  have szp_100 : ∀ j, S.wei_121 (m768693 D S.δ0 a j - m768693 D S.δ0 a 0) < f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 3 ∧
      S.wei_121 (-m768693 D S.δ0 a j - m768693 D S.δ0 a 0) < f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 3 := by
    intro j
    refine ⟨h_loc_7251 j, ?_⟩
    have e1 : -m768693 D S.δ0 a j - m768693 D S.δ0 a 0 =
        -(m768693 D S.δ0 a j - m768693 D S.δ0 a 0) - 2 * m768693 D S.δ0 a 0 := by ring
    rw [e1]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
    · rw [Valuation.map_neg]; exact h_loc_7251 j
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hjm 0) zero_le)
        (mul_lt_of_lt_one_left hE h2)
  obtain ⟨j, hj | hj⟩ := twist_minor_eq_up_to_sign D S.δ0 a (algebraMap K F z) q hq k <;> rw [hj]
  exacts [(szp_100 j).1, (szp_100 j).2]

theorem mul_lt_mul_of_le_of_lt_1 {x y A B : Γ} (hx : x ≤ A) (hy : y < B) (hA : 0 < A) :
    x * y < A * B :=
  lt_of_le_of_lt (mul_le_mul' hx le_rfl) (mul_lt_mul_of_pos_left hy hA)

theorem mul_lt_mul_of_lt_of_le_2 {x y A B : Γ} (hx : x < A) (hy : y ≤ B) (hB : 0 < B) :
    x * y < A * B :=
  lt_of_le_of_lt (mul_le_mul' le_rfl hy) (mul_lt_mul_of_pos_right hx hB)

theorem lt_one_of_sq_lt_one {γ : Γ} (h : γ ^ 2 < 1) : γ < 1 := by
  by_contra hc
  exact absurd h (not_lt.mpr (one_le_pow₀ (not_lt.mp hc)))

theorem valuation_le_one_of_near_one {F : Type} [Field F] (w : Valuation F Γ) {c : F}
    (hc : w (c - 1) < 1) : w c ≤ 1 := by
  have h := w.map_add (c - 1) 1
  rw [sub_add_cancel, map_one] at h
  exact le_trans h (max_le hc.le le_rfl)

theorem mul_sub_one_lt_one {F : Type} [Field F] (w : Valuation F Γ) {c d : F}
    (hc : w (c - 1) < 1) (hd : w (d - 1) < 1) : w (c * d - 1) < 1 := by
  have e : c * d - 1 = c * (d - 1) + (c - 1) := by ring
  rw [e]
  refine w.map_add_lt ?_ hc
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_mul' (valuation_le_one_of_near_one w hc) le_rfl) (by rwa [one_mul])

theorem valuation_pow_sub_one_lt_one {F : Type} [Field F] (w : Valuation F Γ) {c : F}
    (hc : w (c - 1) < 1) (n : ℕ) : w (c ^ n - 1) < 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact mul_sub_one_lt_one w ih hc

theorem valuation_neg_sub_one_lt_one {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    {c : F} (hc : w (c - 1) < 1) : w (-c - 1) < 1 := by
  have e : -c - 1 = -(c - 1) - 2 := by ring
  rw [e]
  exact w.map_sub_lt (by rwa [Valuation.map_neg]) h2

theorem valuation_mul_sub_lt {F : Type} [Field F] (w : Valuation F Γ) {c x : F} {E : Γ}
    (hc : w (c - 1) < 1) (hx : w x ≤ E) (hE : E ≠ 0) : w (c * x - x) < E := by
  have e : c * x - x = (c - 1) * x := by ring
  rw [e, map_mul]
  by_cases h0 : w x = 0
  · rw [h0, mul_zero]; exact zero_lt_iff.mpr hE
  · exact lt_of_lt_of_le (by simpa using mul_lt_mul_of_pos_right hc (zero_lt_iff.mpr h0)) hx

theorem div_near_one_of_sub_lt {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (hy : y ≠ 0)
    (h : w (x - y) < w y) : w (x / y - 1) < 1 := by
  have e : x / y - 1 = (x - y) / y := by field_simp
  rw [e, map_div₀, div_lt_iff₀ (zero_lt_iff.mpr (by simpa using hy)), one_mul]
  exact h

theorem eighth_root_neg_one_near_one_1 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {ζ : F}
    (hz : ζ ^ 8 = -1) (h1 : w ζ = 1) : w (ζ - 1) < 1 := by
  have h3 : w (ζ ^ 4 + 1) < 1 := by
    apply lt_one_of_sq_lt_one
    have e : (ζ ^ 4 + 1) ^ 2 = 2 * ζ ^ 4 := by linear_combination hz
    rw [← map_pow, e, map_mul, map_pow, h1, one_pow, mul_one]
    exact h2
  have h4 : w (ζ ^ 2 + 1) < 1 := by
    apply lt_one_of_sq_lt_one
    have e : (ζ ^ 2 + 1) ^ 2 = (ζ ^ 4 + 1) + 2 * ζ ^ 2 := by ring
    rw [← map_pow, e]
    refine w.map_add_lt h3 ?_
    rw [map_mul, map_pow, h1, one_pow, mul_one]
    exact h2
  apply lt_one_of_sq_lt_one
  have e : (ζ - 1) ^ 2 = (ζ ^ 2 + 1) - 2 * ζ := by ring
  rw [← map_pow, e]
  refine w.map_sub_lt h4 ?_
  rw [map_mul, h1, mul_one]
  exact h2

theorem delta_neg_two_div_near_neg_one {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : WeightedFiberEstimate 2 w δ) (h2 : w 2 < 1) (h_le_6587 : (2 : F) ≠ 0) : w (δ (-2) / 2 + 1) < 1 := by
  have exists_norm_reduction : w (2 : F) ≠ 0 := by simpa using h_le_6587
  have e0 : δ 0 = 0 := by simpa using hap.mul 0 0
  have e1 : w (δ 1) ≤ w 2 := by
    have h := hap.mul 1 1
    simp only [Nat.cast_ofNat, mul_one, one_mul, map_one] at h
    have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [e, Valuation.map_neg] at h
  have h_loc_11890 : w (δ (-1)) ≤ w 2 := by
    have h := hap.add 1 (-1)
    rw [add_neg_cancel, e0] at h
    simp only [Nat.cast_ofNat, map_one, Valuation.map_neg, max_self, mul_one] at h
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    exact w.map_sub_le (by rwa [Valuation.map_neg]) e1
  have real_matrix_estimate_1 : w (δ 2 - 2) ≤ w 2 * w 2 := by simpa using hap.prime
  have h_lt_700 : w (δ (-2) - (-1) * δ 2 - 2 * δ (-1)) ≤ w 2 * w 2 := by
    have h := hap.mul (-1) 2
    simp only [Nat.cast_ofNat, Valuation.map_neg, map_one, one_mul] at h
    rwa [show (-1 : F) * 2 = -2 by ring] at h
  have hsum : w (δ (-2) + 2) ≤ w 2 * w 2 := by
    have e : δ (-2) + 2 = (δ (-2) - (-1) * δ 2 - 2 * δ (-1)) - (δ 2 - 2) + 2 * δ (-1) := by
      ring
    rw [e]
    refine w.map_add_le (w.map_sub_le h_lt_700 real_matrix_estimate_1) ?_
    rw [map_mul]
    exact mul_le_mul' le_rfl h_loc_11890
  have e : δ (-2) / 2 + 1 = (δ (-2) + 2) / 2 := by field_simp
  rw [e, map_div₀]
  exact lt_of_le_of_lt ((div_le_iff₀ (zero_lt_iff.mpr exists_norm_reduction)).mpr hsum) h2

theorem delta_eighth_root_estimate_1 (lattice_period_condition_holds : Bou_100) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : WeightedFiberEstimate 2 w δ) (h_le_6587 : (2 : F) ≠ 0) (ζ : F) (hz : ζ ^ 8 = -1) (h1 : w ζ = 1)
    (hU : w (ζ - 1) < 1) : w (4 * δ ζ - 1) < 1 := by
  have hR := (lattice_period_condition_holds K F w δ h2 hap).2 ζ hU
  rw [hz, show (-1 : F) - 1 = -2 by norm_num] at hR
  have double_le_scaled_pow : w (ζ ^ 2 - 1) ≤ 1 := (valuation_pow_sub_one_lt_one w hU 2).le
  have h_loc_15115 : max (w (2 * (ζ ^ 2 - 1))) (max (w 4) (w (-2))) ≤ w 2 := by
    refine max_le ?_ (max_le ?_ ?_)
    · rw [map_mul]; exact (mul_le_mul' le_rfl double_le_scaled_pow).trans_eq (mul_one _)
    · rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact (mul_le_mul' le_rfl h2.le).trans_eq (mul_one _)
    · rw [Valuation.map_neg]
  have hA := delta_neg_two_div_near_neg_one w δ hap h2 h_le_6587
  have h3 : w (4 * ζ ^ 7 * δ ζ + ζ ^ 4) < 1 := by
    have e : 4 * ζ ^ 7 * δ ζ + ζ ^ 4 =
        (δ (-2) / 2 + 1) - (δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) := by ring
    rw [e]
    exact w.map_sub_lt hA (lt_of_le_of_lt (le_trans hR h_loc_15115) h2)
  have e : 4 * δ ζ - 1 = -ζ * (4 * ζ ^ 7 * δ ζ + ζ ^ 4) + (ζ ^ 5 - 1) := by
    linear_combination (4 * δ ζ) * hz
  rw [e]
  refine w.map_add_lt ?_ (valuation_pow_sub_one_lt_one w hU 5)
  rw [map_mul, Valuation.map_neg, h1, one_mul]
  exact h3

theorem near_unit_perturbation {F : Type} [Field F] (w : Valuation F Γ) {E : Γ} (hE : E ≠ 0)
    (M m m0 c1 c2 IsRelativeDerivation_1 T R : F) (he : M = c1 * m + c2 * IsRelativeDerivation_1 + R) (hc1 : w (c1 - 1) < 1)
    (nor_101 : w (c2 - 1) < 1) (hm : w m ≤ E) (hmm : w (m - m0) < E) (hD : w IsRelativeDerivation_1 ≤ E)
    (h_loc_10976 : w (IsRelativeDerivation_1 - T) < E) (hR : w R < E) : w (M - (m0 + T)) < E := by
  have e : M - (m0 + T) = (c1 * m - m) + (m - m0) + (c2 * IsRelativeDerivation_1 - IsRelativeDerivation_1) + (IsRelativeDerivation_1 - T) + R := by
    rw [he]; ring
  rw [e]
  refine w.map_add_lt (w.map_add_lt (w.map_add_lt (w.map_add_lt ?_ hmm) ?_) h_loc_10976) hR
  · exact valuation_mul_sub_lt w hc1 hm hE
  · exact valuation_mul_sub_lt w nor_101 hD hE

theorem minor_half_turn {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) (k : Fin 4) :
    m768693 D δ (exi_116 b) k = m768693 D δ b (k + 2) := by
  simp only [m768693]
  congr 1
  fin_cases k <;> simp [row_100, exi_116, Matrix.det_fin_three, Fin.succAbove] <;> ring

theorem twist_minor_zero_expand {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) :
    m768693 D δ (pro_100 ζ 2 a) 0 = -ζ ^ 2 * m768693 D δ a 0 + (-4 * ζ * δ ζ) * (a 2 * exi_101 D a 1 3) +
      4 * ζ * ((δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ) * exi_101 D a 3 2 +
        (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ) * exi_101 D a 2 1) := by
  simp [m768693, row_100, pro_100, exi_101, Matrix.det_fin_three, Fin.succAbove, Derivation.leibniz, hD]
  ring

theorem twist_minor_one_expand {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) :
    m768693 D δ (pro_100 ζ 2 a) 1 = -ζ * m768693 D δ a 3 + (4 * δ ζ) * (a 1 * exi_101 D a 0 2) +
      4 * ((δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ) * exi_101 D a 0 2) := by
  simp [m768693, row_100, pro_100, exi_101, Matrix.det_fin_three, Fin.succAbove, Derivation.leibniz, hD]
  ring

theorem twist_minor_two_expand {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) :
    m768693 D δ (pro_100 ζ 2 a) 2 = -ζ ^ 2 * m768693 D δ a 2 + (4 * ζ * δ ζ) * (a 0 * exi_101 D a 1 3) +
      4 * ζ * ((δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ) * exi_101 D a 0 3 +
        (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ) * exi_101 D a 1 0) := by
  simp [m768693, row_100, pro_100, exi_101, Matrix.det_fin_three, Fin.succAbove, Derivation.leibniz, hD]
  ring

theorem twist_minor_three_expand {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) :
    m768693 D δ (pro_100 ζ 2 a) 3 = -ζ * m768693 D δ a 1 + (-4 * δ ζ) * (a 3 * exi_101 D a 0 2) +
      4 * ((δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ) * exi_101 D a 2 0) := by
  simp [m768693, row_100, pro_100, exi_101, Matrix.det_fin_three, Fin.succAbove, Derivation.leibniz, hD]
  ring

theorem directional_bound_of_correspondence_4 (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X) (ho : LatticeSpanningWitness D S.wei_121 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.wei_121 a ^ 4)
    (hO : ∀ i j, S.wei_121 (a i - a j) < n746359 S.wei_121 a) (hC : ∀ d q, ¬ e721402 (S.w d) (exi_103 a (algebraMap K F z) q) < 1)
    (hM : ∀ q : Fin 3 × Bool, q.1 ≠ 2 → ∀ k,
      S.wei_121 (m768693 D S.δ0 (exi_103 a (algebraMap K F z) q) k - m768693 D S.δ0 a 0) < f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 3) :
    ∀ s k, S.wei_121 (m768693 D S.δ0 (exi_103 a (algebraMap K F z) (2, s)) k - (m768693 D S.δ0 a 0 + a 0 ^ 3 * (exi_101 D a 1 3 / (a 1 * a 3)))) <
      f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 3 := by
  have hζ1 : S.wei_121 (algebraMap K F z) = 1 := valuation_map_eq_one_of_pow_eight_eq_neg_one _ z hz
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hDz : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have h2 : S.wei_121 (2 : F) < 1 := by simpa using S.small
  have h_le_6587 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).mpr (by norm_num)
  have h80 : (8 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 8]
    exact (map_ne_zero _).mpr (by norm_num)
  have ha0 := hs.ne 0
  have harnack_imaginary_part := hs.ne 1
  have polynomial_differentiation := hs.ne 2
  have analytic_germ_condition_holds := hs.ne 3
  have h_loc_3051 : ∀ i, S.wei_121 (a i) = n746359 S.wei_121 a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.wei_121 (a i))
    have hk' : n746359 S.wei_121 a = S.wei_121 (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  have hN : n746359 S.wei_121 a ≠ 0 := by rw [← h_loc_3051 0]; simpa using ha0
  have h_lt_359 : 0 < n746359 S.wei_121 a := zero_lt_iff.mpr hN
  have mat_106 : ∀ i j, S.wei_121 (exi_101 D a i j) ≤ f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 2 := by
    intro i j
    rw [f670928, div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hep : f670928 D S.wei_121 a ≠ 0 := by
    intro h0
    have h := mat_106 0 1
    rw [h0, zero_mul] at h
    exact hs.mat_109 0 1 (by decide) (by simpa using le_antisymm h zero_le)
  set E := f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 3 with h_loc_18443
  have hE : E ≠ 0 := mul_ne_zero hep (pow_ne_zero 3 hN)
  have h_loc_16582 : 0 < E := zero_lt_iff.mpr hE
  have hjm : wei_130 D S.wei_121 S.δ0 a ≤ f670928 D S.wei_121 a := by
    have h := ht.2.1
    unfold valuation_parameter_1 at h
    rw [dif_neg ho.1, dif_neg (fun ⟨q, hq⟩ => hA q hq), hB] at h
    have h' := le_trans (pow_le_pow_left' (le_max_right (f670928 D S.wei_121 a) (wei_130 D S.wei_121 S.δ0 a)) 4) h.le
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h'
  have hmi : ∀ k, S.wei_121 (m768693 D S.δ0 a k) ≤ E := by
    intro k
    have h1 : exi_136 D S.wei_121 S.δ0 a k ≤ f670928 D S.wei_121 a :=
      le_trans (Finset.le_sup (f := exi_136 D S.wei_121 S.δ0 a) (Finset.mem_univ k)) hjm
    rw [exi_136, div_le_iff₀ (pow_pos h_lt_359 3)] at h1
    exact h1
  have first_period_eq : ∀ k, S.wei_121 (m768693 D S.δ0 a k - m768693 D S.δ0 a 0) < E := by
    intro k
    simpa [exi_103, max_101, pro_100] using hM (0, false) (by decide) k
  have h_lt_2 : S.wei_121 (algebraMap K F z - 1) < 1 := eighth_root_neg_one_near_one_1 S.wei_121 h2 hz' hζ1
  have h_lt_1213 : S.wei_121 (4 * S.δ0 (algebraMap K F z) - 1) < 1 :=
    delta_eighth_root_estimate_1 lattice_period_condition_holds (K := K) S.wei_121 S.δ0 h2 S.mul_vec_projection h_le_6587 _ hz' hζ1 h_lt_2
  have hr : ∀ i, S.wei_121 (a i / a 0 - 1) < 1 := fun i =>
    div_near_one_of_sub_lt S.wei_121 ha0 (by rw [h_loc_3051 0]; exact hO i 0)
  have hNN : ∀ x : Γ, x ≤ f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 2 → n746359 S.wei_121 a * x ≤ E := by
    intro x hx
    calc n746359 S.wei_121 a * x ≤ n746359 S.wei_121 a * (f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 2) := mul_le_mul' le_rfl hx
      _ = E := by rw [h_loc_18443, mul_left_comm, ← pow_succ']
  have h_le_3096 : ∀ i j l, S.wei_121 (a i * exi_101 D a j l) ≤ E := by
    intro i j l
    rw [map_mul, h_loc_3051]
    exact hNN _ (mat_106 j l)
  set T := a 0 ^ 3 * (exi_101 D a 1 3 / (a 1 * a 3)) with hT
  have h_le_3913 : S.wei_121 T ≤ E := by
    rw [hT, map_mul, map_pow, map_div₀, map_mul]
    simp only [h_loc_3051]
    have h1 : S.wei_121 (exi_101 D a 1 3) / (n746359 S.wei_121 a * n746359 S.wei_121 a) ≤ f670928 D S.wei_121 a := by
      rw [div_le_iff₀ (zero_lt_iff.mpr (mul_ne_zero hN hN)), ← sq]
      exact mat_106 1 3
    rw [h_loc_18443, mul_comm (f670928 D S.wei_121 a)]
    exact mul_le_mul' le_rfl h1
  have h_lt_587 : ∀ i, S.wei_121 (a i * exi_101 D a 1 3 - T) < E := by
    intro i
    have e : a i * exi_101 D a 1 3 = (a i / a 0 * (a 1 / a 0 * (a 3 / a 0))) * T := by
      rw [hT]; field_simp
    rw [e]
    exact valuation_mul_sub_lt S.wei_121
      (mul_sub_one_lt_one S.wei_121 (hr i) (mul_sub_one_lt_one S.wei_121 (hr 1) (hr 3)))
      h_le_3913 hE
  have hSd : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) - a 2 ^ 7 * D (a 2) = 0 := by
    have h := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    have h' : (8 : F) * (a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) -
        a 2 ^ 7 * D (a 2)) = 0 := by
      norm_num at h
      linear_combination h
    rcases mul_eq_zero.mp h' with h'' | h''
    · exact absurd h'' h80
    · exact h''
  have hW : a 0 ^ 7 * a 1 * a 3 * exi_101 D a 0 2 - a 0 ^ 8 * a 2 * exi_101 D a 1 3 =
      (a 1 ^ 8 - a 0 ^ 8) * (a 2 * exi_101 D a 1 3) - (a 0 ^ 8 - a 2 ^ 8) * (a 1 * exi_101 D a 2 3) := by
    simp only [exi_101]
    linear_combination (-(a 1 * a 2 * a 3)) * hSd + (a 1 * a 2 * D (a 3)) * hs.eq
  have h_loc_9582 : ∀ i, S.wei_121 (a i ^ 8 - a 0 ^ 8) < n746359 S.wei_121 a ^ 8 := by
    intro i
    have e : a i ^ 8 = (a i / a 0) ^ 8 * a 0 ^ 8 := by field_simp
    rw [e]
    exact valuation_mul_sub_lt S.wei_121 (valuation_pow_sub_one_lt_one S.wei_121 (hr i) 8)
      (le_of_eq (by rw [map_pow, h_loc_3051])) (pow_ne_zero 8 hN)
  have h_le_6269 : S.wei_121 (a 0 ^ 7 * a 1 * a 3 * exi_101 D a 0 2 - a 0 ^ 8 * a 2 * exi_101 D a 1 3) <
      n746359 S.wei_121 a ^ 8 * E := by
    rw [hW]
    refine S.wei_121.map_sub_lt ?_ ?_
    · rw [map_mul]; exact mul_lt_mul_of_lt_of_le_2 (h_loc_9582 1) (h_le_3096 2 1 3) h_loc_16582
    · rw [map_mul, Valuation.map_sub_swap]
      exact mul_lt_mul_of_lt_of_le_2 (h_loc_9582 2) (h_le_3096 1 2 3) h_loc_16582
  have h_lt_756 : ∀ i, S.wei_121 (a i * exi_101 D a 0 2 - T) < E := by
    intro i
    have e : a i * exi_101 D a 0 2 - T =
        a i * (a 0 ^ 7 * a 1 * a 3 * exi_101 D a 0 2 - a 0 ^ 8 * a 2 * exi_101 D a 1 3) /
          (a 0 ^ 7 * a 1 * a 3) + ((a i / a 0 * (a 2 / a 0)) * T - T) := by
      rw [hT]; field_simp; ring
    rw [e]
    refine S.wei_121.map_add_lt ?_ (valuation_mul_sub_lt S.wei_121
      (mul_sub_one_lt_one S.wei_121 (hr i) (hr 2)) h_le_3913 hE)
    rw [map_div₀, map_mul, map_mul, map_mul, map_pow]
    simp only [h_loc_3051]
    rw [div_lt_iff₀ (zero_lt_iff.mpr (by simp [hN]))]
    calc n746359 S.wei_121 a * S.wei_121 (a 0 ^ 7 * a 1 * a 3 * exi_101 D a 0 2 - a 0 ^ 8 * a 2 * exi_101 D a 1 3)
        < n746359 S.wei_121 a * (n746359 S.wei_121 a ^ 8 * E) := mul_lt_mul_of_pos_left h_le_6269 h_lt_359
      _ = E * (n746359 S.wei_121 a ^ 7 * n746359 S.wei_121 a * n746359 S.wei_121 a) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have computability_principle_3 : ∀ i j l, S.wei_121 ((S.δ0 (algebraMap K F z * a i) - algebraMap K F z * S.δ0 (a i) -
      a i * S.δ0 (algebraMap K F z)) * exi_101 D a j l) ≤ S.wei_121 2 * E := by
    intro i j l
    have h := S.mul_vec_projection.mul (algebraMap K F z) (a i)
    simp only [Nat.cast_ofNat] at h
    rw [hζ1, one_mul, h_loc_3051] at h
    rw [map_mul, h_loc_18443]
    calc _ ≤ S.wei_121 2 * n746359 S.wei_121 a * (f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 2) := mul_le_mul' h (mat_106 j l)
      _ = S.wei_121 2 * (f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 3) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have h_loc_21848 : S.wei_121 (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' h2.le h2.le
  have h_le_7490 : ∀ x : F, S.wei_121 x ≤ S.wei_121 2 * E →
      S.wei_121 (4 * x) < E ∧ S.wei_121 (4 * algebraMap K F z * x) < E := by
    intro x hx
    have hx' : S.wei_121 x < E :=
      lt_of_le_of_lt hx (by simpa using mul_lt_mul_of_pos_right h2 h_loc_16582)
    constructor
    · rw [map_mul]; exact lt_of_le_of_lt ((mul_le_mul' h_loc_21848 le_rfl).trans_eq (one_mul _)) hx'
    · rw [map_mul, map_mul, hζ1, mul_one]
      exact lt_of_le_of_lt ((mul_le_mul' h_loc_21848 le_rfl).trans_eq (one_mul _)) hx'
  have hc1 : S.wei_121 (-algebraMap K F z - 1) < 1 := valuation_neg_sub_one_lt_one S.wei_121 h2 h_lt_2
  have nor_101 : S.wei_121 (-algebraMap K F z ^ 2 - 1) < 1 :=
    valuation_neg_sub_one_lt_one S.wei_121 h2 (valuation_pow_sub_one_lt_one S.wei_121 h_lt_2 2)
  have hlo_102 : ∀ k, S.wei_121 (m768693 D S.δ0 (pro_100 (algebraMap K F z) 2 a) k -
      (m768693 D S.δ0 a 0 + T)) < E := by
    intro k
    fin_cases k
    · refine near_unit_perturbation S.wei_121 hE _ _ _ _ _ _ _ _
        (twist_minor_zero_expand D S.δ0 a _ hDz) nor_101 ?_ (hmi 0) (first_period_eq 0) (h_le_3096 2 1 3)
        (h_lt_587 2) (h_le_7490 _ (S.wei_121.map_add_le (computability_principle_3 1 3 2) (computability_principle_3 3 2 1))).2
      rw [show -4 * algebraMap K F z * S.δ0 (algebraMap K F z) =
        -(algebraMap K F z * (4 * S.δ0 (algebraMap K F z))) by ring]
      exact valuation_neg_sub_one_lt_one S.wei_121 h2 (mul_sub_one_lt_one S.wei_121 h_lt_2 h_lt_1213)
    · exact near_unit_perturbation S.wei_121 hE _ _ _ _ _ _ _ _
        (twist_minor_one_expand D S.δ0 a _ hDz) hc1 h_lt_1213 (hmi 3) (first_period_eq 3) (h_le_3096 1 0 2)
        (h_lt_756 1) (h_le_7490 _ (computability_principle_3 1 0 2)).1
    · refine near_unit_perturbation S.wei_121 hE _ _ _ _ _ _ _ _
        (twist_minor_two_expand D S.δ0 a _ hDz) nor_101 ?_ (hmi 2) (first_period_eq 2) (h_le_3096 0 1 3)
        (h_lt_587 0) (h_le_7490 _ (S.wei_121.map_add_le (computability_principle_3 1 0 3) (computability_principle_3 3 1 0))).2
      rw [show 4 * algebraMap K F z * S.δ0 (algebraMap K F z) =
        algebraMap K F z * (4 * S.δ0 (algebraMap K F z)) by ring]
      exact mul_sub_one_lt_one S.wei_121 h_lt_2 h_lt_1213
    · refine near_unit_perturbation S.wei_121 hE _ _ _ _ _ _ _ _
        (twist_minor_three_expand D S.δ0 a _ hDz) hc1 ?_ (hmi 1) (first_period_eq 1) (h_le_3096 3 0 2)
        (h_lt_756 3) (h_le_7490 _ (computability_principle_3 3 2 0)).1
      rw [show -4 * S.δ0 (algebraMap K F z) = -(4 * S.δ0 (algebraMap K F z)) by ring]
      exact valuation_neg_sub_one_lt_one S.wei_121 h2 h_lt_1213
  intro s k
  cases s
  · have hc : exi_103 a (algebraMap K F z) (2, false) = pro_100 (algebraMap K F z) 2 a := by
      simp [exi_103, max_101]
    rw [hc]
    exact hlo_102 k
  · have hc : exi_103 a (algebraMap K F z) (2, true) = exi_116 (pro_100 (algebraMap K F z) 2 a) := by
      simp [exi_103, max_101]
    rw [hc, minor_half_turn]
    exact hlo_102 (k + 2)

theorem mul_lt_of_le_of_lt_one_1 {x Y e : Γ} (hx : x ≤ Y) (he : e < 1) (hY : Y ≠ 0) :
    x * e < Y := by
  by_cases h0 : x = 0
  · rw [h0, zero_mul]; exact zero_lt_iff.mpr hY
  calc x * e < x * 1 := mul_lt_mul_of_pos_left he (zero_lt_iff.mpr h0)
    _ = x := mul_one x
    _ ≤ Y := hx

theorem valuation_pow_sub_one_lt_one_1 {F : Type} [Field F] (w : Valuation F Γ) (B : F)
    (hB1 : w B = 1) (h : w (B - 1) < 1) (n : ℕ) : w (B ^ n - 1) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show B ^ (n + 1) - 1 = B * (B ^ n - 1) + (B - 1) by ring]
    apply Valuation.map_add_lt _ _ h
    rw [map_mul, hB1, one_mul]
    exact ih

theorem mul_lt_one_of_lt_of_le_2 {x y : Γ} (hx : x < 1) (hy : y ≤ 1) : x * y < 1 :=
  lt_of_le_of_lt (mul_le_mul' le_rfl hy) (by rwa [mul_one])

theorem minor_zero_det_expand {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) :
    m768693 D δ b 0 = 4 * (b 1 * (D (b 2) * δ (b 3) - δ (b 2) * D (b 3)) -
      D (b 1) * (b 2 * δ (b 3) - δ (b 2) * b 3) + δ (b 1) * (b 2 * D (b 3) - D (b 2) * b 3)) := by
  simp [m768693, row_100, Matrix.det_fin_three, Fin.succAbove]
  left
  ring


theorem weighted_eighth_power_relation (lattice_period_condition_holds : Bou_100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : WeightedFiberEstimate 2 w δ) (b : Fin 4 → F) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (eva_108 : ∀ i, b i ≠ 0) (hbe : b 0 ^ 8 ≠ b 1 ^ 8) (wed_100 : ∀ i, w (b i) = n746359 w b)
    (hB : w (b 2 / b 3 - 1) < 1) (hep : f670928 D w b ≠ 0) :
    w (valuation_center_1 D δ b + exi_101 D b 1 3 / (b 1 * b 3) * (m768693 D δ b 0 / (b 1 * b 2 * b 3)) *
      (b 2 ^ 8 / (b 1 ^ 4 * b 3 ^ 4))) < f670928 D w b ^ 2 := by
  have h1 := eva_108 1
  have h2' := eva_108 2
  have h3 := eva_108 3
  have h_loc_7101 : (2 : F) ≠ 0 := fun h =>
    two_ne_zero (α := K) ((algebraMap K F).injective (by rw [map_ofNat, map_zero]; exact h))
  have h_loc_19545 : loc_100 b = b 2 ^ 8 - b 3 ^ 8 := by unfold loc_100; linear_combination heq
  have hg : loc_100 b / b 3 ^ 8 = (b 2 / b 3) ^ 8 - 1 := by
    rw [div_pow, div_sub_one (pow_ne_zero _ h3), h_loc_19545]
  have hgne : b 2 ^ 8 - b 3 ^ 8 ≠ 0 := by
    rw [← h_loc_19545]; unfold loc_100; exact sub_ne_zero.mpr hbe
  have h_ne_zero_1089 : (b 2 / b 3) ^ 8 - 1 ≠ 0 := by
    rw [← hg, h_loc_19545]; exact div_ne_zero hgne (pow_ne_zero _ h3)
  have key : valuation_center_1 D δ b + exi_101 D b 1 3 / (b 1 * b 3) * (m768693 D δ b 0 / (b 1 * b 2 * b 3)) *
      (b 2 ^ 8 / (b 1 ^ 4 * b 3 ^ 4)) =
      (exi_101 D b 1 3 / (b 1 * b 3)) ^ 2 / (b 1 / b 3) ^ 4 *
               (δ ((b 2 / b 3) ^ 8 - 1) / 2 - 4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) -
                 ((b 2 / b 3) ^ 4 - 1)) +
        (exi_101 D b 1 3 / (b 1 * b 3)) ^ 2 / (b 1 / b 3) ^ 4 * ((b 2 / b 3) ^ 4 - 1) +
        (exi_101 D b 1 3 / (b 1 * b 3)) ^ 2 / (b 1 / b 3) ^ 4 *
          (-(4 * (b 2 / b 3) ^ 8 *
            ((δ (b 2) - b 2 / b 3 * δ (b 3) - b 3 * δ (b 2 / b 3)) / b 2))) +
        exi_101 D b 1 3 / (b 1 * b 3) * (exi_101 D b 2 3 / (b 2 * b 3)) * (b 2 / b 3) ^ 8 /
            (b 1 / b 3) ^ 4 *
          (4 * ((δ (b 1) - b 1 / b 3 * δ (b 3) - b 3 * δ (b 1 / b 3)) / b 1)) := by
    rw [minor_zero_det_expand]
    unfold valuation_center_1 symbol lam
    rw [hg, h_loc_19545]
    simp only [exi_101, map_sub, Derivation.map_one_eq_zero, Derivation.leibniz_pow,
      Derivation.leibniz_div, smul_eq_mul, nsmul_eq_mul, sub_zero,
      show (8 : ℕ) - 1 = 7 from rfl, Nat.cast_ofNat]
    generalize δ ((b 2 / b 3) ^ 8 - 1) = dg
    generalize δ (b 2 / b 3) = h_le_1636
    generalize δ (b 1 / b 3) = is_homogeneous_det_1
    field_simp
    ring
  rw [key]
  have exc_101 : n746359 w b ≠ 0 := by rw [← wed_100 0]; simpa using eva_108 0
  have hh : w (b 1 / b 3) = 1 := by rw [map_div₀, wed_100, wed_100, div_self exc_101]
  have h_loc_12674 : w (b 2 / b 3) = 1 := by rw [map_div₀, wed_100, wed_100, div_self exc_101]
  have mat_106 : ∀ i j : Fin 4, w (exi_101 D b i j / (b i * b j)) ≤ f670928 D w b := by
    intro i j
    rw [map_div₀, map_mul, wed_100, wed_100, ← pow_two, f670928, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2))
      (Finset.mem_univ (i, j))) le_rfl
  have hA := mat_106 1 3
  have hC := mat_106 2 3
  have twm_100 : w (2 : F) < 1 := h2
  have invariant_period_coefficient : w (4 : F) < 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_lt_one_of_lt_of_le_2 twm_100 (le_of_lt twm_100)
  have hmul : ∀ g h : F, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
    intro g h
    have := hap.mul g h
    simpa using this
  have he : ∀ i : Fin 4, w ((δ (b i) - b i / b 3 * δ (b 3) - b 3 * δ (b i / b 3)) / b i) ≤ w 2 := by
    intro i
    have hm := hmul (b i / b 3) (b 3)
    rw [div_mul_cancel₀ _ h3, map_div₀, wed_100 i, wed_100 3, div_self exc_101, one_mul] at hm
    rw [map_div₀, wed_100 i, div_eq_mul_inv]
    calc w (δ (b i) - b i / b 3 * δ (b 3) - b 3 * δ (b i / b 3)) * (n746359 w b)⁻¹
        ≤ w 2 * n746359 w b * (n746359 w b)⁻¹ := mul_le_mul' hm le_rfl
      _ = w 2 := mul_inv_cancel_right₀ exc_101 _
  have h_lt_1344 : f670928 D w b ^ 2 ≠ 0 := pow_ne_zero 2 hep
  have hP1 : w ((exi_101 D b 1 3 / (b 1 * b 3)) ^ 2 / (b 1 / b 3) ^ 4) ≤ f670928 D w b ^ 2 := by
    rw [map_div₀, map_pow, map_pow, hh, one_pow, div_one]
    exact pow_le_pow_left' hA 2
  have hP2 : w (exi_101 D b 1 3 / (b 1 * b 3) * (exi_101 D b 2 3 / (b 2 * b 3)) * (b 2 / b 3) ^ 8 /
      (b 1 / b 3) ^ 4) ≤ f670928 D w b ^ 2 := by
    rw [map_div₀, map_mul, map_mul, map_pow, map_pow, hh, h_loc_12674, one_pow, one_pow, div_one,
      mul_one, pow_two]
    exact mul_le_mul' hA hC
  have hR := (lattice_period_condition_holds K F w δ h2 hap).2 (b 2 / b 3) hB
  have hR1 : w (δ ((b 2 / b 3) ^ 8 - 1) / 2 - 4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) -
      ((b 2 / b 3) ^ 4 - 1)) < 1 := by
    refine lt_of_le_of_lt hR (max_lt ?_ (max_lt invariant_period_coefficient ?_))
    · rw [map_mul]
      refine mul_lt_one_of_lt_of_le_2 twm_100 (le_trans (Valuation.map_sub _ _ _) ?_)
      rw [map_pow, h_loc_12674, one_pow, map_one, max_self]
    · exact valuation_pow_sub_one_lt_one_1 w _ h_loc_12674 hB 8
  have h_loc_21546 : w (-(4 * (b 2 / b 3) ^ 8 *
      ((δ (b 2) - b 2 / b 3 * δ (b 3) - b 3 * δ (b 2 / b 3)) / b 2))) < 1 := by
    rw [Valuation.map_neg, map_mul, map_mul, map_pow, h_loc_12674, one_pow, mul_one]
    exact mul_lt_one_of_lt_of_le_2 invariant_period_coefficient (le_trans (he 2) (le_of_lt twm_100))
  have h_le_8379 : w (4 * ((δ (b 1) - b 1 / b 3 * δ (b 3) - b 3 * δ (b 1 / b 3)) / b 1)) < 1 := by
    rw [map_mul]
    exact mul_lt_one_of_lt_of_le_2 invariant_period_coefficient (le_trans (he 1) (le_of_lt twm_100))
  refine Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_) ?_
  · rw [map_mul]; exact mul_lt_of_le_of_lt_one_1 hP1 hR1 h_lt_1344
  · rw [map_mul]
    exact mul_lt_of_le_of_lt_one_1 hP1 (valuation_pow_sub_one_lt_one_1 w _ h_loc_12674 hB 4) h_lt_1344
  · rw [map_mul]; exact mul_lt_of_le_of_lt_one_1 hP1 h_loc_21546 h_lt_1344
  · rw [map_mul]; exact mul_lt_of_le_of_lt_one_1 hP2 h_le_8379 h_lt_1344

theorem wronskian_valuation_le {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (b : Fin 4 → F) (hn : n746359 v b ≠ 0)
    (i j : Fin 4) : v (exi_101 D b i j) ≤ f670928 D v b * n746359 v b ^ 2 := by
  rw [f670928, div_mul_cancel₀ _ (pow_ne_zero 2 hn)]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (exi_101 D b q.1 q.2)) (Finset.mem_univ (i, j))

theorem coefficient_det_sub_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (k : Fin 4) :
    row_100 D b (δ ∘ b) k - row_100 D b (δ' ∘ b) k =
      (δ (b (k.succAbove 0)) - δ' (b (k.succAbove 0)) - φ * D (b (k.succAbove 0))) *
          exi_101 D b (k.succAbove 1) (k.succAbove 2) -
        (δ (b (k.succAbove 1)) - δ' (b (k.succAbove 1)) - φ * D (b (k.succAbove 1))) *
          exi_101 D b (k.succAbove 0) (k.succAbove 2) +
        (δ (b (k.succAbove 2)) - δ' (b (k.succAbove 2)) - φ * D (b (k.succAbove 2))) *
          exi_101 D b (k.succAbove 0) (k.succAbove 1) := by
  simp [row_100, Matrix.det_fin_three, exi_101]
  ring

theorem quotient_product_simplify {F : Type} [Field F] (B l evr_100 def_100 x1 deformed_anticommutator mixed_anticommutator_eq_scaled_delta y2 φ bounded_relation_complexity_comp h_diff_67 : F)
    (hB : B ≠ 0) (h1 : evr_100 ≠ 0) (h3 : def_100 ≠ 0) (h2 : (2 : F) ≠ 0) :
    B * l * ((x1 * h_diff_67 - mixed_anticommutator_eq_scaled_delta * bounded_relation_complexity_comp) / (B / def_100 ^ 8 * (evr_100 / def_100))) / (2 * evr_100 ^ 4 * def_100 ^ 4) -
      B * l * ((deformed_anticommutator * h_diff_67 - y2 * bounded_relation_complexity_comp) / (B / def_100 ^ 8 * (evr_100 / def_100))) / (2 * evr_100 ^ 4 * def_100 ^ 4) =
      l * ((x1 - deformed_anticommutator - φ * bounded_relation_complexity_comp) * h_diff_67 - (mixed_anticommutator_eq_scaled_delta - y2 - φ * h_diff_67) * bounded_relation_complexity_comp) * def_100 ^ 5 / (2 * evr_100 ^ 5) := by
  field_simp
  ring

theorem derivation_ratio_eq_wronskian {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (h3 : b 3 ≠ 0) :
    D (b 1 / b 3) = exi_101 D b 3 1 / b 3 ^ 2 := by
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul, exi_101]
  field_simp

theorem derivation_ratio_eighth_relation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (h3 : b 3 ≠ 0) :
    D (loc_100 b / b 3 ^ 8) = 8 * (b 0 ^ 7 * exi_101 D b 3 0 - b 1 ^ 7 * exi_101 D b 3 1) / b 3 ^ 9 := by
  rw [Derivation.leibniz_div]
  simp [loc_100, Derivation.leibniz_pow, exi_101]
  field_simp
  ring

theorem valuation_error_product_bound {F : Type} [Field F] (v : Valuation F Γ) (h_loc_16674 scaled_pairing_coeff_square_bound bounded_relation_complexity_comp h_diff_67 : F)
    (t e matrix_bound_of_auxiliary_estimates polynomial_coordinate_error : Γ) (ht : 0 < t) (he : 0 < e) (hG : v h_loc_16674 ≤ t * polynomial_coordinate_error) (hH : v scaled_pairing_coeff_square_bound ≤ t)
    (h_le_6266 : v h_diff_67 ≤ e) (h_le_3399 : v bounded_relation_complexity_comp ≤ matrix_bound_of_auxiliary_estimates * e) (h_le_7478 : polynomial_coordinate_error < 1) (h_le_3194 : matrix_bound_of_auxiliary_estimates < 1) :
    v (h_loc_16674 * h_diff_67 - scaled_pairing_coeff_square_bound * bounded_relation_complexity_comp) < t * e := by
  have hte : 0 < t * e := mul_pos ht he
  apply lt_of_le_of_lt (Valuation.map_sub _ _ _)
  rw [map_mul, map_mul]
  apply max_lt
  · calc v h_loc_16674 * v h_diff_67 ≤ t * polynomial_coordinate_error * e := mul_le_mul' hG h_le_6266
      _ = polynomial_coordinate_error * (t * e) := by rw [mul_comm t polynomial_coordinate_error, mul_assoc]
      _ < t * e := mul_lt_of_lt_one_left hte h_le_7478
  · calc v scaled_pairing_coeff_square_bound * v bounded_relation_complexity_comp ≤ t * (matrix_bound_of_auxiliary_estimates * e) := mul_le_mul' hH h_le_3399
      _ = matrix_bound_of_auxiliary_estimates * (t * e) := by rw [mul_left_comm]
      _ < t * e := mul_lt_of_lt_one_left hte h_le_3194

theorem directional_wronskian_estimate {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) (b : Fin 4 → F) (eva_108 : ∀ i, b i ≠ 0)
    (wed_100 : ∀ i, S.wei_121 (b i) = n746359 S.wei_121 b) (hep : f670928 D S.wei_121 b ≠ 0) (hnb : o097893 S.wei_121 b < 1) :
    (∀ k, S.wei_121 (m768693 D (S.δ d) b k - m768693 D S.δ0 b k) < f670928 D S.wei_121 b * n746359 S.wei_121 b ^ 3) ∧
    S.wei_121 (valuation_center_1 D (S.δ d) b - valuation_center_1 D S.δ0 b) < f670928 D S.wei_121 b ^ 2 := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have hE : ∀ g, S.wei_121 (S.δ d g - S.δ0 g - φ * D g) ≤ S.wei_121 2 * S.wei_121 g := fun g => by
    have := hφ g
    rwa [Nat.cast_ofNat] at this
  have h2 : S.wei_121 (2 : F) < 1 := by simpa using S.small
  have hn : n746359 S.wei_121 b ≠ 0 := by rw [← wed_100 0]; simpa using eva_108 0
  have hnpos : 0 < n746359 S.wei_121 b := zero_lt_iff.mpr hn
  have h_lt_732 : 0 < f670928 D S.wei_121 b := zero_lt_iff.mpr hep
  have mat_106 := wronskian_valuation_le D S.wei_121 b hn
  constructor
  · intro k
    have e : m768693 D (S.δ d) b k - m768693 D S.δ0 b k =
        4 * (row_100 D b (S.δ d ∘ b) k - row_100 D b (S.δ0 ∘ b) k) := by
      simp only [m768693]; ring
    rw [e, coefficient_det_sub_eq D (S.δ d) S.δ0 φ b k, map_mul]
    have hM : ∀ i j l : Fin 4, S.wei_121 ((S.δ d (b i) - S.δ0 (b i) - φ * D (b i)) * exi_101 D b j l) ≤
        S.wei_121 2 * n746359 S.wei_121 b * (f670928 D S.wei_121 b * n746359 S.wei_121 b ^ 2) := by
      intro i j l
      rw [map_mul]
      exact mul_le_mul' (by rw [← wed_100 i]; exact hE _) (mat_106 j l)
    have h4 : S.wei_121 (4 : F) = S.wei_121 2 ^ 2 := by rw [← map_pow]; norm_num
    rw [h4]
    refine lt_of_le_of_lt (mul_le_mul' le_rfl
      (Valuation.map_add_le _ (Valuation.map_sub_le _ (hM _ _ _) (hM _ _ _)) (hM _ _ _))) ?_
    have e2 : S.wei_121 2 ^ 2 * (S.wei_121 2 * n746359 S.wei_121 b * (f670928 D S.wei_121 b * n746359 S.wei_121 b ^ 2)) =
        S.wei_121 2 ^ 3 * (f670928 D S.wei_121 b * n746359 S.wei_121 b ^ 3) := by
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl
    rw [e2]
    exact mul_lt_of_lt_one_left (mul_pos h_lt_732 (pow_pos hnpos 3))
      (pow_lt_one₀ zero_le h2 (by norm_num))
  · by_cases h_le_6587 : (2 : F) = 0
    · have z : valuation_center_1 D (S.δ d) b = 0 ∧ valuation_center_1 D S.δ0 b = 0 := by simp [valuation_center_1, h_le_6587]
      rw [z.1, z.2, sub_zero, map_zero]
      exact pow_pos h_lt_732 2
    by_cases analytic_polynomial_condition_of_special_linear : loc_100 b = 0
    · have z : valuation_center_1 D (S.δ d) b = 0 ∧ valuation_center_1 D S.δ0 b = 0 := by simp [valuation_center_1, analytic_polynomial_condition_of_special_linear]
      rw [z.1, z.2, sub_zero, map_zero]
      exact pow_pos h_lt_732 2
    have h1 := eva_108 1
    have h3 := eva_108 3
    have key : valuation_center_1 D (S.δ d) b - valuation_center_1 D S.δ0 b = _ :=
      quotient_product_simplify (loc_100 b) (lam D b) (b 1) (b 3) (S.δ d (loc_100 b / b 3 ^ 8))
        (S.δ0 (loc_100 b / b 3 ^ 8)) (S.δ d (b 1 / b 3)) (S.δ0 (b 1 / b 3)) φ
        (D (loc_100 b / b 3 ^ 8)) (D (b 1 / b 3)) analytic_polynomial_condition_of_special_linear h1 h3 h_le_6587
    rw [key, map_div₀, map_mul, map_mul, map_mul, map_pow, map_pow, wed_100 1, wed_100 3,
      mul_div_mul_right _ _ (pow_ne_zero 5 hn)]
    have h_lt_501 : 0 < S.wei_121 (2 : F) := zero_lt_iff.mpr (by simpa using h_le_6587)
    rw [div_lt_iff₀ h_lt_501]
    have homogeneous_pred : S.wei_121 (lam D b) ≤ f670928 D S.wei_121 b := by
      rw [lam, map_div₀, map_mul, wed_100 1, wed_100 3, div_le_iff₀ (mul_pos hnpos hnpos), ← sq]
      exact mat_106 3 1
    have hH : S.wei_121 (b 1 / b 3) = 1 := by
      rw [map_div₀, wed_100 1, wed_100 3, div_self hn]
    have hG : S.wei_121 (loc_100 b / b 3 ^ 8) = o097893 S.wei_121 b := by
      rw [map_div₀, map_pow, wed_100 3, o097893]
    have h_le_6266 : S.wei_121 (D (b 1 / b 3)) ≤ f670928 D S.wei_121 b := by
      rw [derivation_ratio_eq_wronskian D b h3, map_div₀, map_pow, wed_100 3,
        div_le_iff₀ (pow_pos hnpos 2)]
      exact mat_106 3 1
    have h_loc_9582 : S.wei_121 (8 : F) = S.wei_121 2 ^ 3 := by rw [← map_pow]; norm_num
    have h_le_3399 : S.wei_121 (D (loc_100 b / b 3 ^ 8)) ≤ S.wei_121 2 ^ 3 * f670928 D S.wei_121 b := by
      rw [derivation_ratio_eighth_relation D b h3, map_div₀, map_mul, h_loc_9582, map_pow, wed_100 3, mul_div_assoc]
      refine mul_le_mul' le_rfl ?_
      rw [div_le_iff₀ (pow_pos hnpos 9)]
      have hq : ∀ i j, S.wei_121 (b i ^ 7 * exi_101 D b 3 j) ≤ f670928 D S.wei_121 b * n746359 S.wei_121 b ^ 9 := by
        intro i j
        rw [map_mul, map_pow, wed_100 i]
        calc n746359 S.wei_121 b ^ 7 * S.wei_121 (exi_101 D b 3 j) ≤ n746359 S.wei_121 b ^ 7 * (f670928 D S.wei_121 b * n746359 S.wei_121 b ^ 2) :=
              mul_le_mul' le_rfl (mat_106 3 j)
          _ = f670928 D S.wei_121 b * n746359 S.wei_121 b ^ 9 := by
              rw [mul_left_comm, ← pow_add]
      exact Valuation.map_sub_le _ (hq 0 0) (hq 1 1)
    have hY := valuation_error_product_bound S.wei_121
      (S.δ d (loc_100 b / b 3 ^ 8) - S.δ0 (loc_100 b / b 3 ^ 8) - φ * D (loc_100 b / b 3 ^ 8))
      (S.δ d (b 1 / b 3) - S.δ0 (b 1 / b 3) - φ * D (b 1 / b 3))
      (D (loc_100 b / b 3 ^ 8)) (D (b 1 / b 3)) (S.wei_121 2) (f670928 D S.wei_121 b) (S.wei_121 2 ^ 3)
      (o097893 S.wei_121 b) h_lt_501 h_lt_732 (by rw [← hG]; exact hE _)
      (by have := hE (b 1 / b 3); rwa [hH, mul_one] at this)
      h_le_6266 h_le_3399 hnb (pow_lt_one₀ zero_le h2 (by norm_num))
    calc S.wei_121 (lam D b) * S.wei_121 _ ≤ f670928 D S.wei_121 b * S.wei_121 _ := mul_le_mul' homogeneous_pred le_rfl
      _ < f670928 D S.wei_121 b * (S.wei_121 2 * f670928 D S.wei_121 b) := mul_lt_mul_of_pos_left hY h_lt_732
      _ = f670928 D S.wei_121 b ^ 2 * S.wei_121 2 := by rw [sq]; ac_rfl

theorem div_lt_of_lt_mul_1 {x y c : Γ} (hc : c ≠ 0) (h : x < y * c) : x / c < y :=
  (div_lt_iff₀ (zero_lt_iff.mpr hc)).mpr h

theorem lt_of_mul_lt_mul_left_2 {x y c : Γ} (h : c * x < c * y) : x < y := by
  refine lt_of_not_ge fun h' => absurd h (not_lt.mpr ?_)
  exact mul_le_mul' le_rfl h'

theorem local_statistic_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (n e : Γ)
    (hn : n ≠ 0) (wed_100 : ∀ i, w (b i) = n) (hbe : w (loc_100 b) < n ^ 8)
    (hei_103 : w (exi_101 D b 0 1) < e * n ^ 2) (h23 : w (exi_101 D b 2 3) < e * n ^ 2)
    (hm : ∀ k, w (m768693 D δ b k) < e * n ^ 3) (hep : f670928 D w b = e) : measure_regular_on D w δ b := by
  have hA : n746359 w b = n := four_max_constant w b n wed_100
  have hA' : n746359 w (exi_116 b) = n :=
    four_max_constant w _ n (fun i => by fin_cases i <;> simp [exi_116, wed_100])
  have hem : e721402 w b = 1 := by
    unfold e721402; rw [wed_100, wed_100, hA, max_self, div_self hn]
  have h_loc_3235 : e721402 w (exi_116 b) = 1 := by
    unfold e721402; rw [hA']; simp [exi_116, wed_100, div_self hn]
  unfold measure_regular_on
  rw [if_neg (by rw [hem]; exact lt_irrefl _)]
  refine ⟨h_loc_3235, ?_, ?_, ?_⟩
  · unfold o097893; rw [hA]
    exact div_lt_of_lt_mul_1 (pow_ne_zero _ hn) (by rwa [one_mul])
  · unfold o153732; rw [hA, hep]
    exact div_lt_of_lt_mul_1 (pow_ne_zero _ hn) (max_lt hei_103 h23)
  · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (exi_136 D w δ b)
    rw [hep]; unfold wei_130; rw [hk]; unfold exi_136; rw [hA]
    exact div_lt_of_lt_mul_1 (pow_ne_zero _ hn) (hm k)


theorem directional_bound_of_correspondence_36 (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X) (ho : LatticeSpanningWitness D S.wei_121 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.wei_121 a ^ 4)
    (hO : ∀ i j, S.wei_121 (a i - a j) < n746359 S.wei_121 a) (hC : ∀ d q, ¬ e721402 (S.w d) (exi_103 a (algebraMap K F z) q) < 1)
    (hN : S.wei_121 ((m768693 D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (exi_101 D a 1 3 / (a 1 * a 3)) * (exi_101 D a 2 3 / (a 2 * a 3))) < f670928 D S.wei_121 a ^ 2)
    (hM : ∀ q : Fin 3 × Bool, q.1 ≠ 2 → ∀ k,
      S.wei_121 (m768693 D S.δ0 (exi_103 a (algebraMap K F z) q) k - m768693 D S.δ0 a 0) < f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 3)
    (hM2 : ∀ s k, S.wei_121 (m768693 D S.δ0 (exi_103 a (algebraMap K F z) (2, s)) k - (m768693 D S.δ0 a 0 + a 0 ^ 3 * (exi_101 D a 1 3 / (a 1 * a 3)))) <
      f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 3) :
    S.wei_121 (exi_101 D a 1 3 / (a 1 * a 3)) = f670928 D S.wei_121 a ∧ S.wei_121 (exi_101 D a 2 3 / (a 2 * a 3)) = f670928 D S.wei_121 a ∧ S.wei_121 ((exi_101 D a 1 3 / (a 1 * a 3)) - (exi_101 D a 2 3 / (a 2 * a 3))) = f670928 D S.wei_121 a := by
  have eva_108 := hs.ne
  have wed_100 : ∀ i, S.wei_121 (a i) = n746359 S.wei_121 a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.wei_121 (a i))
    have hk' : n746359 S.wei_121 a = S.wei_121 (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  set n := n746359 S.wei_121 a with h_arg_13580
  set e := f670928 D S.wei_121 a with h_arg_13085
  set ζ := algebraMap K F z with h_arg_5412
  have hn : n ≠ 0 := by rw [← wed_100 0]; exact (Valuation.ne_zero_iff _).mpr (eva_108 0)
  have hnp : ∀ k : ℕ, 0 < n ^ k := fun k => zero_lt_iff.mpr (pow_ne_zero _ hn)
  have hzu : S.wei_121 ζ = 1 := valuation_map_eq_one_of_pow_eight_eq_neg_one _ z hz
  have h_loc_8592 : D ζ = 0 := D.map_algebraMap z
  have h_loc_18056 : ζ ^ 8 = -1 := by rw [h_arg_5412, ← map_pow, hz, map_neg, map_one]
  have h2 : S.wei_121 (2 : F) < 1 := by simpa using S.small
  have h_loc_9582 : (8 : F) ≠ 0 := by
    have : algebraMap K F 8 ≠ 0 := (map_ne_zero _).mpr (by norm_num)
    rwa [map_ofNat] at this
  set l : Fin 4 → F := fun i => D (a i) / a i with h_arg_1600
  have mat_106 : ∀ i j, exi_101 D a i j = (l j - l i) * (a i * a j) := by
    intro i j; simp only [h_arg_1600, exi_101]; field_simp [eva_108 i, eva_108 j]
  have hX : ∀ i j, exi_101 D a i j / (a i * a j) = l j - l i := by
    intro i j; rw [mat_106, mul_div_cancel_right₀ _ (mul_ne_zero (eva_108 i) (eva_108 j))]
  have h_loc_3854 : ∀ i j, S.wei_121 (exi_101 D a i j) = S.wei_121 (l j - l i) * n ^ 2 := by
    intro i j; rw [mat_106, map_mul, map_mul, wed_100, wed_100, ← pow_two]
  have hle : ∀ i j, S.wei_121 (l j - l i) ≤ e := by
    intro i j
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D a q.1 q.2))
      (Finset.mem_univ (i, j))
    have h' : S.wei_121 (exi_101 D a i j) / n ^ 2 ≤ e := by
      rw [h_arg_13085, f670928]; exact (div_le_div_iff_of_pos_right (hnp 2)).mpr h
    rw [h_loc_3854, mul_div_cancel_right₀ _ (pow_ne_zero _ hn)] at h'
    exact h'
  have hu : ∀ i, S.wei_121 (a i ^ 8) = n ^ 8 := fun i => by rw [map_pow, wed_100]
  have hdiff : ∀ i j, S.wei_121 (a i ^ 8 - a j ^ 8) < n ^ 8 := by
    intro i j
    rw [← geom_sum₂_mul, map_mul]
    have hg : S.wei_121 (∑ k ∈ Finset.range 8, a i ^ k * a j ^ (8 - 1 - k)) ≤ n ^ 7 := by
      apply Valuation.map_sum_le
      intro k hk
      rw [Finset.mem_range] at hk
      rw [map_mul, map_pow, map_pow, wed_100, wed_100, ← pow_add, show k + (8 - 1 - k) = 7 by omega]
    calc _ ≤ n ^ 7 * S.wei_121 (a i - a j) := mul_le_mul' hg le_rfl
      _ < n ^ 7 * n := mul_lt_mul_of_pos_left (hO i j) (hnp 7)
      _ = n ^ 8 := by rw [← pow_succ]
  have hsum : ∀ i j, S.wei_121 (a i ^ 8 + a j ^ 8) < n ^ 8 := by
    intro i j
    rw [show a i ^ 8 + a j ^ 8 = 2 * a i ^ 8 - (a i ^ 8 - a j ^ 8) by ring]
    refine Valuation.map_sub_lt _ ?_ (hdiff i j)
    rw [map_mul, hu]
    calc S.wei_121 2 * n ^ 8 < 1 * n ^ 8 := mul_lt_mul_of_pos_right h2 (hnp 8)
      _ = n ^ 8 := one_mul _
  have hd : a 0 ^ 8 * l 0 + a 3 ^ 8 * l 3 = a 1 ^ 8 * l 1 + a 2 ^ 8 * l 2 := by
    have h := congrArg D hs.eq
    simp [Derivation.leibniz_pow] at h
    have hl' : ∀ i, a i ^ 8 * l i = a i ^ 7 * D (a i) := by
      intro i; simp only [h_arg_1600]; field_simp [eva_108 i]
    rw [hl', hl', hl', hl']
    apply mul_left_cancel₀ h_loc_9582
    linear_combination h
  have maximal_valuation_difference : a 0 ^ 8 * (l 1 - l 0) =
      a 2 ^ 8 * (l 3 - l 2) - (a 0 ^ 8 - a 1 ^ 8) * (l 3 - l 1) := by
    linear_combination (-1 : F) * hd + l 3 * hs.eq
  have has_prescribed_valuation_weights_1 : a 0 ^ 8 * (l 2 - l 0) =
      a 1 ^ 8 * (l 3 - l 1) - (a 0 ^ 8 - a 2 ^ 8) * (l 3 - l 2) := by
    linear_combination (-1 : F) * hd + l 3 * hs.eq
  have has_prime_valuation_power_bound : a 0 ^ 8 * (l 3 - l 0) =
      a 2 ^ 8 * (l 1 - l 2) + (a 1 ^ 8 + a 2 ^ 8) * (l 3 - l 1) := by
    linear_combination (-1 : F) * hd + l 3 * hs.eq
  have hcan : ∀ x : F, S.wei_121 (a 0 ^ 8 * x) < n ^ 8 * e → S.wei_121 x < e := by
    intro x h; rw [map_mul, hu] at h; exact lt_of_mul_lt_mul_left_2 h
  rw [hX, hX] at hN ⊢
  rw [show l 3 - l 1 - (l 3 - l 2) = l 2 - l 1 by ring]
  simp only [hX] at hM2
  have hmi : ∀ x : F, S.wei_121 (x / a 0 ^ 3) < e → S.wei_121 x < e * n ^ 3 := by
    intro x h
    rw [show x = x / a 0 ^ 3 * a 0 ^ 3 by field_simp [eva_108 0], map_mul, map_pow, wed_100]
    exact mul_lt_mul_of_pos_right h (hnp 3)
  have h_lt_655 : S.wei_121 (m768693 D S.δ0 a 0 / a 0 ^ 3) < e →
      ∀ q : Fin 3 × Bool, q.1 ≠ 2 → ∀ k, S.wei_121 (m768693 D S.δ0 (exi_103 a ζ q) k) < e * n ^ 3 := by
    intro h_loc_6076 q hq k
    rw [show m768693 D S.δ0 (exi_103 a ζ q) k =
      (m768693 D S.δ0 (exi_103 a ζ q) k - m768693 D S.δ0 a 0) + m768693 D S.δ0 a 0 by ring]
    exact Valuation.map_add_lt _ (hM q hq k) (hmi _ h_loc_6076)
  have h_lt_22 : S.wei_121 ((l 3 - l 1) * (l 3 - l 2)) < e ^ 2 →
      S.wei_121 (m768693 D S.δ0 a 0 / a 0 ^ 3) < e := by
    intro hAC
    have h1 : S.wei_121 ((m768693 D S.δ0 a 0 / a 0 ^ 3) ^ 2) < e ^ 2 := by
      rw [show (m768693 D S.δ0 a 0 / a 0 ^ 3) ^ 2 = ((m768693 D S.δ0 a 0 / a 0 ^ 3) ^ 2 +
        (l 3 - l 1) * (l 3 - l 2)) - (l 3 - l 1) * (l 3 - l 2) by ring]
      exact Valuation.map_sub_lt _ hN hAC
    rw [map_pow] at h1
    exact lt_of_not_ge fun h => absurd h1 (not_lt.mpr (pow_le_pow_left' h 2))
  have hc0 : exi_103 a ζ (0, false) = a := by simp [exi_103, max_101, pro_100]
  have hc1 : exi_103 a ζ (1, false) = ![a 0, a 2, a 1, a 3] := by simp [exi_103, max_101, pro_100]
  have nor_101 : exi_103 a ζ (2, false) = ![a 0, ζ * a 3, a 2, ζ * a 1] := by simp [exi_103, max_101, pro_100]
  refine ⟨le_antisymm (hle 1 3) (not_lt.mp fun hA => ?_),
    le_antisymm (hle 2 3) (not_lt.mp fun hC => ?_),
    le_antisymm (hle 1 2) (not_lt.mp fun hAC => ?_)⟩
  ·
    have h_loc_4174 : 0 < e := lt_of_le_of_lt zero_le hA
    have hm := h_lt_655 (h_lt_22 (by
      rw [map_mul, pow_two]
      calc _ ≤ S.wei_121 (l 3 - l 1) * e := mul_le_mul' le_rfl (hle 2 3)
        _ < e * e := mul_lt_mul_of_pos_right hA h_loc_4174))
    have h_lt_827 : S.wei_121 (l 2 - l 0) < e := by
      apply hcan; rw [has_prescribed_valuation_weights_1]
      refine Valuation.map_sub_lt _ ?_ ?_
      · rw [map_mul, hu]; exact mul_lt_mul_of_pos_left hA (hnp 8)
      · rw [map_mul]
        calc _ ≤ S.wei_121 (a 0 ^ 8 - a 2 ^ 8) * e := mul_le_mul' le_rfl (hle 2 3)
          _ < n ^ 8 * e := mul_lt_mul_of_pos_right (hdiff 0 2) h_loc_4174
    refine ho.1 ⟨(1, false), local_statistic_estimate D S.wei_121 S.δ0 _ n e hn ?_ ?_ ?_ ?_
      (hm (1, false) (by decide)) (twist_preserves_tuple_max D S.wei_121 a z hzu (1, false)).2⟩
    · rw [hc1]; intro i; fin_cases i <;> simp [wed_100]
    · rw [hc1]; simpa [loc_100] using hdiff 0 2
    · rw [hc1, show exi_101 D ![a 0, a 2, a 1, a 3] 0 1 = exi_101 D a 0 2 by simp [exi_101], h_loc_3854]
      exact mul_lt_mul_of_pos_right h_lt_827 (hnp 2)
    · rw [hc1, show exi_101 D ![a 0, a 2, a 1, a 3] 2 3 = exi_101 D a 1 3 by simp [exi_101], h_loc_3854]
      exact mul_lt_mul_of_pos_right hA (hnp 2)
  ·
    have h_loc_4174 : 0 < e := lt_of_le_of_lt zero_le hC
    have hm := h_lt_655 (h_lt_22 (by
      rw [map_mul, pow_two]
      calc _ ≤ e * S.wei_121 (l 3 - l 2) := mul_le_mul' (hle 1 3) le_rfl
        _ < e * e := mul_lt_mul_of_pos_left hC h_loc_4174))
    have h_lt_660 : S.wei_121 (l 1 - l 0) < e := by
      apply hcan; rw [maximal_valuation_difference]
      refine Valuation.map_sub_lt _ ?_ ?_
      · rw [map_mul, hu]; exact mul_lt_mul_of_pos_left hC (hnp 8)
      · rw [map_mul]
        calc _ ≤ S.wei_121 (a 0 ^ 8 - a 1 ^ 8) * e := mul_le_mul' le_rfl (hle 1 3)
          _ < n ^ 8 * e := mul_lt_mul_of_pos_right (hdiff 0 1) h_loc_4174
    refine ho.1 ⟨(0, false), local_statistic_estimate D S.wei_121 S.δ0 _ n e hn ?_ ?_ ?_ ?_
      (hm (0, false) (by decide)) (twist_preserves_tuple_max D S.wei_121 a z hzu (0, false)).2⟩
    · rw [hc0]; exact wed_100
    · rw [hc0]; simpa [loc_100] using hdiff 0 1
    · rw [hc0, h_loc_3854]; exact mul_lt_mul_of_pos_right h_lt_660 (hnp 2)
    · rw [hc0, h_loc_3854]; exact mul_lt_mul_of_pos_right hC (hnp 2)
  ·
    have h_loc_4174 : 0 < e := lt_of_le_of_lt zero_le hAC
    have h21 : S.wei_121 (l 1 - l 2) < e := by rw [Valuation.map_sub_swap]; exact hAC
    have h_lt_1019 : S.wei_121 (l 3 - l 0) < e := by
      apply hcan; rw [has_prime_valuation_power_bound]
      refine Valuation.map_add_lt _ ?_ ?_
      · rw [map_mul, hu]; exact mul_lt_mul_of_pos_left h21 (hnp 8)
      · rw [map_mul]
        calc _ ≤ S.wei_121 (a 1 ^ 8 + a 2 ^ 8) * e := mul_le_mul' le_rfl (hle 1 3)
          _ < n ^ 8 * e := mul_lt_mul_of_pos_right (hsum 1 2) h_loc_4174
    set N := m768693 D S.δ0 a 0 / a 0 ^ 3 with h_arg_2983
    set A := l 3 - l 1 with h_arg_13123
    set C := l 3 - l 2 with h_arg_4861
    have height_bound_prod : S.wei_121 ((N + A) * (N - A)) < e ^ 2 := by
      rw [show (N + A) * (N - A) = (N ^ 2 + A * C) - (A * (l 2 - l 1) + 2 * (A * C)) by
        rw [h_arg_13123, h_arg_4861]; ring]
      refine Valuation.map_sub_lt _ hN (Valuation.map_add_lt _ ?_ ?_)
      · rw [map_mul, pow_two]
        calc _ ≤ e * S.wei_121 (l 2 - l 1) := mul_le_mul' (hle 1 3) le_rfl
          _ < e * e := mul_lt_mul_of_pos_left hAC h_loc_4174
      · rw [map_mul, map_mul, pow_two]
        calc _ ≤ S.wei_121 2 * (e * e) := mul_le_mul' le_rfl (mul_le_mul' (hle 1 3) (hle 2 3))
          _ < 1 * (e * e) := mul_lt_mul_of_pos_right h2 (mul_pos h_loc_4174 h_loc_4174)
          _ = e * e := one_mul _
    have h_mem_1609 : S.wei_121 (N + A) < e := by
      refine lt_of_not_ge fun has_independent_restrictions => ?_
      have h_loc_10225 : S.wei_121 (N - A - (N + A)) < S.wei_121 (N + A) := by
        rw [show N - A - (N + A) = -(2 * A) by ring, Valuation.map_neg, map_mul]
        calc _ ≤ S.wei_121 2 * e := mul_le_mul' le_rfl (hle 1 3)
          _ < 1 * e := mul_lt_mul_of_pos_right h2 h_loc_4174
          _ = e := one_mul _
          _ ≤ _ := has_independent_restrictions
      rw [map_mul, Valuation.map_eq_of_sub_lt _ h_loc_10225, ← pow_two] at height_bound_prod
      exact absurd height_bound_prod (not_lt.mpr (pow_le_pow_left' has_independent_restrictions 2))
    have hm0 : S.wei_121 (m768693 D S.δ0 a 0 + a 0 ^ 3 * A) < e * n ^ 3 := by
      apply hmi
      rw [show (m768693 D S.δ0 a 0 + a 0 ^ 3 * A) / a 0 ^ 3 = N + A by
        rw [h_arg_2983]; field_simp [eva_108 0]]
      exact h_mem_1609
    refine ho.1 ⟨(2, false), local_statistic_estimate D S.wei_121 S.δ0 _ n e hn ?_ ?_ ?_ ?_
      ?_ (twist_preserves_tuple_max D S.wei_121 a z hzu (2, false)).2⟩
    · rw [nor_101]; intro i; fin_cases i <;> simp [wed_100, hzu]
    · rw [nor_101]; simpa [loc_100, mul_pow, h_loc_18056] using hsum 0 3
    · rw [nor_101, show exi_101 D ![a 0, ζ * a 3, a 2, ζ * a 1] 0 1 = ζ * exi_101 D a 0 3 by
        simp [exi_101, h_loc_8592]; ring, map_mul, hzu, one_mul, h_loc_3854]
      exact mul_lt_mul_of_pos_right h_lt_1019 (hnp 2)
    · rw [nor_101, show exi_101 D ![a 0, ζ * a 3, a 2, ζ * a 1] 2 3 = ζ * exi_101 D a 2 1 by
        simp [exi_101, h_loc_8592]; ring, map_mul, hzu, one_mul, h_loc_3854]
      exact mul_lt_mul_of_pos_right h21 (hnp 2)
    · intro k
      rw [show m768693 D S.δ0 (exi_103 a ζ (2, false)) k = (m768693 D S.δ0 (exi_103 a ζ (2, false)) k -
        (m768693 D S.δ0 a 0 + a 0 ^ 3 * A)) + (m768693 D S.δ0 a 0 + a 0 ^ 3 * A) by ring]
      exact Valuation.map_add_lt _ (hM2 false k) hm0

theorem weighted_log_wronskian_relation {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (hs : Com_101 D a) :
    a 0 ^ 8 * (exi_101 D a 0 3 / (a 0 * a 3)) =
      a 1 ^ 8 * (exi_101 D a 1 3 / (a 1 * a 3)) + a 2 ^ 8 * (exi_101 D a 2 3 / (a 2 * a 3)) := by
  have h_loc_9582 : (8 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (show (8 : K) ≠ 0 by norm_num)
    rwa [map_ofNat, map_zero] at this
  have e := congrArg D hs.eq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at e
  norm_num at e
  have e' : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
    apply mul_left_cancel₀ h_loc_9582
    linear_combination e
  have h0 := hs.ne 0
  have h1 := hs.ne 1
  have h2 := hs.ne 2
  have h3 := hs.ne 3
  unfold exi_101
  field_simp
  linear_combination D (a 3) * hs.eq - a 3 * e'

theorem directional_bound_of_correspondence_37 (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X) (ho : LatticeSpanningWitness D S.wei_121 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.wei_121 a ^ 4)
    (hO : ∀ i j, S.wei_121 (a i - a j) < n746359 S.wei_121 a) (hC : ∀ d q, ¬ e721402 (S.w d) (exi_103 a (algebraMap K F z) q) < 1)
    (hF : S.wei_121 (exi_101 D a 1 3 / (a 1 * a 3)) = f670928 D S.wei_121 a ∧ S.wei_121 (exi_101 D a 2 3 / (a 2 * a 3)) = f670928 D S.wei_121 a ∧ S.wei_121 ((exi_101 D a 1 3 / (a 1 * a 3)) - (exi_101 D a 2 3 / (a 2 * a 3))) = f670928 D S.wei_121 a) :
    ∀ d, f670928 D (S.w d) a = max (S.w d (exi_101 D a 1 3 / (a 1 * a 3))) (S.w d (exi_101 D a 2 3 / (a 2 * a 3))) := by
  intro d
  have hN : ∀ i, S.w d (a i) = n746359 (S.w d) a := directional_valuation_eq_tuple_max S a hO d
  have lie_103 : n746359 (S.w d) a ≠ 0 := by rw [← hN 0]; simpa using hs.ne 0
  have h_loc_9978 : 0 < n746359 (S.w d) a ^ 8 := zero_lt_iff.mpr (pow_ne_zero 8 lie_103)
  have hL : ∀ i, S.w d (exi_101 D a i 3 / (a i * a 3)) ≤
      max (S.w d (exi_101 D a 1 3 / (a 1 * a 3))) (S.w d (exi_101 D a 2 3 / (a 2 * a 3))) := by
    intro i
    fin_cases i
    · show S.w d (exi_101 D a 0 3 / (a 0 * a 3)) ≤ _
      have hr := congrArg (S.w d) (weighted_log_wronskian_relation D a hs)
      rw [map_mul, map_pow, hN] at hr
      apply le_of_mul_le_mul_left _ h_loc_9978
      rw [hr, ← max_mul_mul_left]
      refine le_trans (Valuation.map_add _ _ _) (max_le_max ?_ ?_) <;>
        rw [map_mul, map_pow, hN]
    · exact le_max_left _ _
    · exact le_max_right _ _
    · have : exi_101 D a 3 3 = 0 := by unfold exi_101; ring
      simp [this]
  have mat_106 : ∀ i j, S.w d (exi_101 D a i j) =
      S.w d (exi_101 D a i 3 / (a i * a 3) - exi_101 D a j 3 / (a j * a 3)) * n746359 (S.w d) a ^ 2 := by
    intro i j
    have h3 := hs.ne 3
    have hi := hs.ne i
    have hj := hs.ne j
    have : exi_101 D a i j = (exi_101 D a i 3 / (a i * a 3) - exi_101 D a j 3 / (a j * a 3)) * (a i * a j) := by
      unfold exi_101
      field_simp
      ring
    rw [this, map_mul, map_mul, hN, hN, sq]
  have h_loc_14523 : exi_101 D a 3 3 / (a 3 * a 3) = 0 := by unfold exi_101; simp
  unfold f670928
  have hsup : (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.w d (exi_101 D a q.1 q.2)) =
      max (S.w d (exi_101 D a 1 3 / (a 1 * a 3))) (S.w d (exi_101 D a 2 3 / (a 2 * a 3))) *
        n746359 (S.w d) a ^ 2 := by
    apply le_antisymm
    · apply Finset.sup_le
      intro q _
      rw [mat_106]
      exact mul_le_mul_left (le_trans (Valuation.map_sub _ _ _) (max_le (hL _) (hL _))) _
    · rw [← max_mul_mul_right]
      apply max_le
      · have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (exi_101 D a q.1 q.2))
          (Finset.mem_univ ((1, 3) : Fin 4 × Fin 4))
        rwa [mat_106, h_loc_14523, sub_zero] at this
      · have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (exi_101 D a q.1 q.2))
          (Finset.mem_univ ((2, 3) : Fin 4 × Fin 4))
        rwa [mat_106, h_loc_14523, sub_zero] at this
  rw [hsup, mul_div_cancel_right₀ _ (pow_ne_zero 2 lie_103)]

theorem separation_lt_one_of_close_pair {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F)
    (wed_100 : ∀ i, v (a i) = n746359 v a) (hei_103 : v (a 0 - a 1) < n746359 v a) : o097893 v a < 1 := by
  have hpos : 0 < n746359 v a := lt_of_le_of_lt zero_le hei_103
  have e : loc_100 a = (a 0 - a 1) * ((a 0 + a 1) * (a 0 ^ 2 + a 1 ^ 2) * (a 0 ^ 4 + a 1 ^ 4)) := by
    unfold loc_100; ring
  have h1 : v (a 0 + a 1) ≤ n746359 v a := v.map_add_le (le_of_eq (wed_100 0)) (le_of_eq (wed_100 1))
  have h2 : v (a 0 ^ 2 + a 1 ^ 2) ≤ n746359 v a ^ 2 :=
    v.map_add_le (by rw [map_pow, wed_100]) (by rw [map_pow, wed_100])
  have h4 : v (a 0 ^ 4 + a 1 ^ 4) ≤ n746359 v a ^ 4 :=
    v.map_add_le (by rw [map_pow, wed_100]) (by rw [map_pow, wed_100])
  have hr : v ((a 0 + a 1) * (a 0 ^ 2 + a 1 ^ 2) * (a 0 ^ 4 + a 1 ^ 4)) ≤ n746359 v a ^ 7 := by
    rw [map_mul, map_mul]
    calc _ ≤ n746359 v a * n746359 v a ^ 2 * n746359 v a ^ 4 := mul_le_mul' (mul_le_mul' h1 h2) h4
      _ = n746359 v a ^ 7 := by rw [← pow_succ', ← pow_add]
  have hb : v (loc_100 a) < n746359 v a ^ 8 := by
    rw [e, map_mul]
    calc _ ≤ v (a 0 - a 1) * n746359 v a ^ 7 := mul_le_mul' le_rfl hr
      _ < n746359 v a * n746359 v a ^ 7 := mul_lt_mul_of_pos_right hei_103 (pow_pos hpos 7)
      _ = n746359 v a ^ 8 := (pow_succ' _ 7).symm
  unfold o097893
  exact (div_lt_one₀ (pow_pos hpos 8)).mpr hb

theorem normalized_wronskian_le_height {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a : Fin 4 → F) (wed_100 : ∀ i, v (a i) = n746359 v a)
    (i j : Fin 4) : v (exi_101 D a i j / (a i * a j)) ≤ f670928 D v a := by
  rw [map_div₀, map_mul, wed_100, wed_100, ← pow_two, f670928, div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_left (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (exi_101 D a q.1 q.2))
    (Finset.mem_univ (i, j))) _


theorem directional_bound_of_correspondence_35 (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X) (ho : LatticeSpanningWitness D S.wei_121 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.wei_121 a ^ 4)
    (hO : ∀ i j, S.wei_121 (a i - a j) < n746359 S.wei_121 a) (hC : ∀ d q, ¬ e721402 (S.w d) (exi_103 a (algebraMap K F z) q) < 1) :
    ∀ d, (∀ q, ¬ measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q)) → S.w d ((m768693 D S.δ0 a 0 / a 0 ^ 3) * ((m768693 D S.δ0 a 0 / a 0 ^ 3) - (exi_101 D a 1 3 / (a 1 * a 3)))) ≤ f670928 D S.wei_121 a ^ 2 ∧ S.w d ((m768693 D S.δ0 a 0 / a 0 ^ 3) * ((m768693 D S.δ0 a 0 / a 0 ^ 3) - (exi_101 D a 2 3 / (a 2 * a 3)))) ≤ f670928 D S.wei_121 a ^ 2 := by
  intro d hR
  have h_loc_3051 : ∀ i, S.wei_121 (a i) = n746359 S.wei_121 a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.wei_121 (a i))
    have hk' : n746359 S.wei_121 a = S.wei_121 (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  have htop := directional_valuation_eq_tuple_max S a hO d
  have hle : f670928 D (S.w d) a ≤ f670928 D S.wei_121 a ∧ wei_130 D (S.w d) (S.δ d) a ≤ f670928 D S.wei_121 a := by
    have h1 := ht.1.2.2.2 d
    unfold valuation_parameter_1 at h1
    rw [dif_neg (fun ⟨q, hq⟩ => hR q hq), dif_neg (fun ⟨q, hq⟩ => hC d q hq), hB] at h1
    have h2 := (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h1
    exact ⟨le_trans (le_max_left _ _) h2, le_trans (le_max_right _ _) h2⟩
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D a q.1 q.2))
  have hg0 : S.wei_121 (exi_101 D a q.1 q.2 / (a q.1 * a q.2)) = f670928 D S.wei_121 a := by
    rw [map_div₀, map_mul, h_loc_3051, h_loc_3051, ← pow_two, f670928]
    exact congrArg (· / n746359 S.wei_121 a ^ 2) hq.symm
  have hY : f670928 D S.wei_121 a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  have hnA : 0 < n746359 S.wei_121 a := lt_of_le_of_lt zero_le (hO 0 0)
  have hnb := separation_lt_one_of_close_pair S.wei_121 a h_loc_3051 (hO 0 1)
  have hF := (directional_wronskian_estimate S d a hs.ne h_loc_3051 hY hnb).1 0
  have h_loc_1940 : S.wei_121 ((m768693 D (S.δ d) a 0 - m768693 D S.δ0 a 0) / a 0 ^ 3) < f670928 D S.wei_121 a := by
    rw [map_div₀, map_pow, h_loc_3051]
    exact (div_lt_iff₀ (pow_pos hnA 3)).mpr hF
  have hE : S.w d ((m768693 D (S.δ d) a 0 - m768693 D S.δ0 a 0) / a 0 ^ 3) ≤ f670928 D S.wei_121 a := by
    by_cases hz : (m768693 D (S.δ d) a 0 - m768693 D S.δ0 a 0) / a 0 ^ 3 = 0
    · rw [hz, map_zero]; exact zero_le
    apply le_of_lt
    apply lt_of_order_lt hY
    rw [S.size]
    apply first_coordinate_lt (by simpa using hz) hY
      (by rw [← hg0, S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1]) h_loc_1940
  have hm1 : S.w d (m768693 D (S.δ d) a 0 / a 0 ^ 3) ≤ f670928 D S.wei_121 a := by
    refine le_trans ?_ hle.2
    rw [map_div₀, map_pow, htop]
    exact Finset.le_sup (f := exi_136 D (S.w d) (S.δ d) a) (Finset.mem_univ 0)
  have hn : S.w d (m768693 D S.δ0 a 0 / a 0 ^ 3) ≤ f670928 D S.wei_121 a := by
    have e : m768693 D S.δ0 a 0 / a 0 ^ 3 = m768693 D (S.δ d) a 0 / a 0 ^ 3 -
        (m768693 D (S.δ d) a 0 - m768693 D S.δ0 a 0) / a 0 ^ 3 := by ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le hm1 hE)
  have hfin : ∀ y : F, S.w d y ≤ f670928 D S.wei_121 a →
      S.w d ((m768693 D S.δ0 a 0 / a 0 ^ 3) * ((m768693 D S.δ0 a 0 / a 0 ^ 3) - y)) ≤
        f670928 D S.wei_121 a ^ 2 := by
    intro y hy
    rw [map_mul, pow_two]
    exact mul_le_mul' hn (le_trans (Valuation.map_sub _ _ _) (max_le hn hy))
  exact ⟨hfin _ (le_trans (normalized_wronskian_le_height D (S.w d) a htop 1 3) hle.1),
    hfin _ (le_trans (normalized_wronskian_le_height D (S.w d) a htop 2 3) hle.1)⟩

theorem directional_value_lt_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (g h : F) (Y : Γ) (hY : S.wei_121 h = Y)
    (hgh : S.wei_121 g < Y) (d : S.Dir) : S.w d g < Y := by
  subst hY
  have hh : S.wei_121 h ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hgh)
  by_cases hg : g = 0
  · rw [hg, map_zero]; exact zero_lt_iff.mpr hh
  apply lt_of_order_lt hh
  rw [S.size]
  exact first_coordinate_lt (by simpa using hg) hh (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1]) hgh

theorem valuation_two_difference_products_le {F : Type} [Field F] (w : Valuation F Γ) (N P Q : F) (Y : Γ)
    (hPQ : w P < w Q) (h1 : w P * w Q ≤ Y) (h2 : w (Q * N) ≤ Y) (h3 : w (N ^ 2) ≤ Y) :
    w (N * (N - P)) ≤ Y ∧ w (N * (N - Q)) ≤ Y := by
  rw [map_mul] at h2
  rw [map_pow, sq] at h3
  constructor
  · rw [map_mul]
    refine le_trans (mul_le_mul_right (Valuation.map_sub w N P) _) ?_
    rw [mul_max]
    refine max_le h3 ?_
    rcases le_or_gt (w N) (w Q) with h | h
    · calc w N * w P ≤ w Q * w P := mul_le_mul_left h _
        _ = w P * w Q := mul_comm _ _
        _ ≤ Y := h1
    · exact le_trans (mul_le_mul_right (le_of_lt (lt_trans hPQ h)) _) h3
  · rw [map_mul]
    refine le_trans (mul_le_mul_right (Valuation.map_sub w N Q) _) ?_
    rw [mul_max]
    exact max_le h3 (by rw [mul_comm]; exact h2)

theorem valuation_transformed_coordinate {K F : Type} [Field K] [Field F] [Algebra K F]
    (v : Valuation F Γ) (a : Fin 4 → F) (z : K) (t : Γ) (hz : v (algebraMap K F z) = 1)
    (ht : ∀ i, v (a i) = t) (q : Fin 3 × Bool) (k : Fin 4) :
    v (exi_103 a (algebraMap K F z) q k) = t := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> fin_cases k <;> simp [exi_103, max_101, pro_100, exi_116, map_mul, hz, ht]

theorem twist_coordinate_eq_original {F : Type} [Field F] (a : Fin 4 → F) (ζ : F)
    (q : Fin 3 × Bool) (hq : q.1 ≠ 2) (k : Fin 4) : ∃ j, exi_103 a ζ q k = a j := by
  obtain ⟨i, s⟩ := q
  fin_cases i
  · cases s <;> fin_cases k <;> simp [exi_103, max_101, pro_100, exi_116]
  · cases s <;> fin_cases k <;> simp [exi_103, max_101, pro_100, exi_116]
  · exact absurd rfl hq

theorem untwisted_pair_valuation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a : Fin 4 → F) (z : K) (t : Γ)
    (hz : v (algebraMap K F z) = 1) (ht : ∀ i, v (a i) = t) (q : Fin 3 × Bool)
    (hq : q.1 ≠ 2) :
    (v (exi_101 D a 2 3 / (a 2 * a 3)) ≤ o153732 D v (exi_103 a (algebraMap K F z) q) ∧
      (exi_101 D (exi_103 a (algebraMap K F z) q) 1 3 /
               (exi_103 a (algebraMap K F z) q 1 * exi_103 a (algebraMap K F z) q 3) =
               exi_101 D a 1 3 / (a 1 * a 3) ∨
        exi_101 D (exi_103 a (algebraMap K F z) q) 1 3 /
          (exi_103 a (algebraMap K F z) q 1 * exi_103 a (algebraMap K F z) q 3) =
          -(exi_101 D a 1 3 / (a 1 * a 3)))) ∨
    (v (exi_101 D a 1 3 / (a 1 * a 3)) ≤ o153732 D v (exi_103 a (algebraMap K F z) q) ∧
      (exi_101 D (exi_103 a (algebraMap K F z) q) 1 3 /
               (exi_103 a (algebraMap K F z) q 1 * exi_103 a (algebraMap K F z) q 3) =
               exi_101 D a 2 3 / (a 2 * a 3) ∨
        exi_101 D (exi_103 a (algebraMap K F z) q) 1 3 /
          (exi_103 a (algebraMap K F z) q 1 * exi_103 a (algebraMap K F z) q 3) =
          -(exi_101 D a 2 3 / (a 2 * a 3)))) := by
  have has_independent_restrictions := pair_minor_valuation_bound D v a z t hz ht q
  have e : ∀ i j, v (exi_101 D a i j / (a i * a j)) = v (exi_101 D a i j) / t ^ 2 := by
    intro i j; rw [map_div₀, map_mul, ht, ht, sq]
  obtain ⟨i, s⟩ := q
  fin_cases i
  · left
    refine ⟨by rw [e]; simpa using has_independent_restrictions, ?_⟩
    cases s
    · left; simp [exi_103, max_101, pro_100, exi_101]
    · right; simp [exi_103, max_101, pro_100, exi_116, exi_101]; ring
  · right
    refine ⟨by rw [e]; simpa using has_independent_restrictions, ?_⟩
    cases s
    · left; simp [exi_103, max_101, pro_100, exi_101]
    · right; simp [exi_103, max_101, pro_100, exi_116, exi_101]; ring
  · exact absurd rfl hq

theorem fourth_power_ratio_identity {F : Type} [Field F] (la m m0 a0 c1 c2 curve_point_vanishing_of_fiber_hypotheses : F) (ha0 : a0 ≠ 0)
    (h1 : c1 ≠ 0) (h2 : c2 ≠ 0) (h3 : curve_point_vanishing_of_fiber_hypotheses ≠ 0) :
    la * (m / (c1 * c2 * curve_point_vanishing_of_fiber_hypotheses)) * (c2 ^ 8 / (c1 ^ 4 * curve_point_vanishing_of_fiber_hypotheses ^ 4)) =
      la * ((c2 / c1) ^ 4 * (c2 / curve_point_vanishing_of_fiber_hypotheses) ^ 4 * (a0 / c1) * (a0 / c2) * (a0 / curve_point_vanishing_of_fiber_hypotheses)) * (m0 / a0 ^ 3) +
        la * ((c2 / c1) ^ 4 * (c2 / curve_point_vanishing_of_fiber_hypotheses) ^ 4 * (a0 / c1) * (a0 / c2) * (a0 / curve_point_vanishing_of_fiber_hypotheses)) *
          ((m - m0) / a0 ^ 3) := by
  field_simp
  ring

theorem directional_bound_of_correspondence_38 (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X) (ho : LatticeSpanningWitness D S.wei_121 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.wei_121 a ^ 4)
    (hO : ∀ i j, S.wei_121 (a i - a j) < n746359 S.wei_121 a) (hC : ∀ d q, ¬ e721402 (S.w d) (exi_103 a (algebraMap K F z) q) < 1)
    (hN : S.wei_121 ((m768693 D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (exi_101 D a 1 3 / (a 1 * a 3)) * (exi_101 D a 2 3 / (a 2 * a 3))) < f670928 D S.wei_121 a ^ 2)
    (hM : ∀ q : Fin 3 × Bool, q.1 ≠ 2 → ∀ k,
      S.wei_121 (m768693 D S.δ0 (exi_103 a (algebraMap K F z) q) k - m768693 D S.δ0 a 0) < f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 3)
    (hF : S.wei_121 (exi_101 D a 1 3 / (a 1 * a 3)) = f670928 D S.wei_121 a ∧ S.wei_121 (exi_101 D a 2 3 / (a 2 * a 3)) = f670928 D S.wei_121 a ∧ S.wei_121 ((exi_101 D a 1 3 / (a 1 * a 3)) - (exi_101 D a 2 3 / (a 2 * a 3))) = f670928 D S.wei_121 a)
    (hE : ∀ d, f670928 D (S.w d) a = max (S.w d (exi_101 D a 1 3 / (a 1 * a 3))) (S.w d (exi_101 D a 2 3 / (a 2 * a 3)))) :
    ∀ d (q : Fin 3 × Bool), q.1 ≠ 2 → measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q) → S.w d ((m768693 D S.δ0 a 0 / a 0 ^ 3) * ((m768693 D S.δ0 a 0 / a 0 ^ 3) - (exi_101 D a 1 3 / (a 1 * a 3)))) ≤ f670928 D S.wei_121 a ^ 2 ∧ S.w d ((m768693 D S.δ0 a 0 / a 0 ^ 3) * ((m768693 D S.δ0 a 0 / a 0 ^ 3) - (exi_101 D a 2 3 / (a 2 * a 3)))) ≤ f670928 D S.wei_121 a ^ 2 := by
  intro d q hq hR
  have h_loc_3051 : ∀ i, S.wei_121 (a i) = n746359 S.wei_121 a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.wei_121 (a i))
    have hk' : n746359 S.wei_121 a = S.wei_121 (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  have htd := directional_valuation_eq_tuple_max S a hO d
  have hu0 := valuation_map_eq_one_of_pow_eight_eq_neg_one S.wei_121 z hz
  have hud := valuation_map_eq_one_of_pow_eight_eq_neg_one (S.w d) z hz
  have h2 : S.w d 2 < 1 := by
    by_cases h_le_6587 : S.w d (2 : F) = 0
    · rw [h_le_6587]; exact zero_lt_one
    have h0 : S.wei_121 (2 : F) < 1 := by simpa using S.small
    have h_loc_9568 : (2 : F) ≠ 0 := fun h => h_le_6587 (by rw [h, map_zero])
    apply lt_of_order_lt one_ne_zero
    rw [S.size]
    have := first_coordinate_lt (γ := S.wei_121 (2 : F)) (γ' := S.wei_121 1) (by simpa using h_loc_9568)
      (by simp) (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1]) (by simpa using h0)
    simpa using this
  have h_le_6587 : S.wei_121 (2 : F) < 1 := by simpa using S.small
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_loc_10912 := h_le_3895 K F D (S.w d) (S.δ d) a (algebraMap K F z) h2 (S.ap d) hz' hs q
  have extended_function_family := untwisted_pair_valuation D (S.w d) a z (n746359 (S.w d) a) hud htd q hq
  have h_loc_576 := twist_coordinate_eq_original a (algebraMap K F z) q hq
  have hc0 := valuation_transformed_coordinate S.wei_121 a z (n746359 S.wei_121 a) hu0 h_loc_3051 q
  have hcd := valuation_transformed_coordinate (S.w d) a z (n746359 (S.w d) a) hud htd q
  have h_loc_24579 := (twist_preserves_tuple_max D (S.w d) a z hud q).2
  have h_lt_475 := (twist_preserves_tuple_max D S.wei_121 a z hu0 q).2
  have first_period_eq := hM q hq 0
  have hxb := ht.1.2.2.2 d
  set ζ := algebraMap K F z with hζ
  set c := exi_103 a ζ q with h_loc_4405
  set t0 := n746359 S.wei_121 a with exc_101
  set t := n746359 (S.w d) a with h_loc_16547
  set e0 := f670928 D S.wei_121 a with he0
  set A := exi_101 D a 1 3 / (a 1 * a 3) with hA
  set C := exi_101 D a 2 3 / (a 2 * a 3) with h_loc_13171
  set N := m768693 D S.δ0 a 0 / a 0 ^ 3 with h_loc_22791
  have aev_102 : Com_101 D c := h_loc_10912.1
  have h_loc_23926 : n746359 S.wei_121 c = t0 := four_max_constant _ _ _ hc0
  have h_ne_zero_427 : n746359 (S.w d) c = t := four_max_constant _ _ _ hcd
  have h_ne_zero_502 : t0 ≠ 0 := by rw [← h_loc_3051 0]; simpa using hs.ne 0
  have h_ne_zero_244 : t ≠ 0 := by rw [← htd 0]; simpa using hs.ne 0
  have h_ne_zero_447 : e0 ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have hzb : distinguished_value_1 D (S.w d) (S.δ d) c ≤ (e0 ^ 2) ^ 2 := by
    rw [← pow_mul, ← hB, ← (h_loc_10912.2 hR).1]; exact hxb
  have hR' := hR
  unfold measure_regular_on at hR'
  rw [if_neg (hC d q)] at hR'
  obtain ⟨-, hnb, hnn, -⟩ := hR'
  have hem : e721402 (S.w d) c = 1 := by
    unfold e721402; rw [hcd, hcd, max_self, h_ne_zero_427]; exact div_self h_ne_zero_244
  have h_le_6073 : (o153732 D (S.w d) c * f670928 D (S.w d) c) ^ 2 ≤ distinguished_value_1 D (S.w d) (S.δ d) c := by
    unfold distinguished_value_1; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have h_le_1047 : S.w d (valuation_center_1 D (S.δ d) c) ^ 2 ≤ distinguished_value_1 D (S.w d) (S.δ d) c := by
    unfold distinguished_value_1
    rw [if_pos (by rw [hem, one_pow]; exact hnb)]
    exact le_max_right _ _
  have sq_le : ∀ x y : Γ, x ^ 2 ≤ y ^ 2 → x ≤ y := fun x y h =>
    (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h
  have h_le_2085 : o153732 D (S.w d) c * f670928 D (S.w d) c ≤ e0 ^ 2 := sq_le _ _ (le_trans h_le_6073 hzb)
  have h_loc_5387 : S.w d (valuation_center_1 D (S.δ d) c) ≤ e0 ^ 2 := sq_le _ _ (le_trans h_le_1047 hzb)
  have h_loc_20526 : f670928 D (S.w d) c = max (S.w d A) (S.w d C) := by rw [h_loc_24579]; exact hE d
  have hY : S.wei_121 (A * A) = e0 ^ 2 := by rw [map_mul, hF.1, sq]
  set la := exi_101 D c 1 3 / (c 1 * c 3) with hla
  obtain ⟨P, Q, hPQ, h_mem_1963, h_arg_4397⟩ : ∃ P Q : F, ((P = C ∧ Q = A) ∨ (P = A ∧ Q = C)) ∧
      S.w d P ≤ o153732 D (S.w d) c ∧ (la = Q ∨ la = -Q) := by
    rcases extended_function_family with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨C, A, Or.inl ⟨rfl, rfl⟩, h1, h2⟩
    · exact ⟨A, C, Or.inr ⟨rfl, rfl⟩, h1, h2⟩
  have h_ne_zero_368 : S.wei_121 Q = e0 := by
    rcases hPQ with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact hF.1
    · exact hF.2.1
  have h_ne_zero_358 : S.wei_121 la = e0 := by
    rcases h_arg_4397 with h | h <;> rw [h]
    · exact h_ne_zero_368
    · rw [Valuation.map_neg]; exact h_ne_zero_368
  have h_loc_14190 : S.w d la = S.w d Q := by
    rcases h_arg_4397 with h | h <;> rw [h]
    rw [Valuation.map_neg]
  have hmax : max (S.w d A) (S.w d C) = max (S.w d P) (S.w d Q) := by
    rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact max_comm _ _
    · rfl
  have hlt : S.w d P < S.w d Q := by
    have h := lt_of_le_of_lt h_mem_1963 hnn
    rw [h_loc_20526, hmax] at h
    rcases max_choice (S.w d P) (S.w d Q) with hm | hm
    · rw [hm] at h; exact absurd h (lt_irrefl _)
    · rw [hm] at h; exact h
  have h_le_7231 : S.w d P * S.w d Q ≤ e0 ^ 2 := by
    refine le_trans (mul_le_mul' h_mem_1963 ?_) h_le_2085
    rw [h_loc_20526, hmax]; exact le_max_right _ _
  have hN2 : S.w d (N ^ 2) ≤ e0 ^ 2 := by
    have h_loc_1758 := directional_value_lt_bound S _ (A * A) _ hY hN d
    have hAC : S.w d (A * C) = S.w d P * S.w d Q := by
      rw [map_mul]
      rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact mul_comm _ _
      · rfl
    have e : N ^ 2 = (N ^ 2 + A * C) - A * C := by ring
    rw [e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le (le_of_lt h_loc_1758) ?_)
    rw [hAC]; exact h_le_7231
  have hdiff : ∀ j k, S.wei_121 (c j - c k) < t0 := by
    intro j k
    obtain ⟨j', hj⟩ := h_loc_576 j
    obtain ⟨k', hk⟩ := h_loc_576 k
    rw [hj, hk]; exact hO j' k'
  have height_cons_one_le_sum : ∀ i, S.wei_121 (c i) = n746359 S.wei_121 c := fun i => by rw [h_loc_23926, hc0]
  have h_ne_zero_1112 : f670928 D S.wei_121 c ≠ 0 := by rw [h_lt_475]; exact h_ne_zero_447
  have h_lt_235 : S.wei_121 (c 2 / c 3 - 1) < 1 := by
    have e : c 2 / c 3 - 1 = (c 2 - c 3) / c 3 := by rw [sub_div, div_self (aev_102.ne 3)]
    rw [e, map_div₀, hc0 3, div_lt_one₀ (zero_lt_iff.mpr h_ne_zero_502)]
    exact hdiff 2 3
  have h_ne_zero_1225 : o097893 S.wei_121 c < 1 := by
    unfold o097893 loc_100
    rw [h_loc_23926, div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ h_ne_zero_502)), ← geom_sum₂_mul, map_mul]
    calc _ ≤ t0 ^ 7 * S.wei_121 (c 0 - c 1) := by
          apply mul_le_mul_left ?_ _
          apply Valuation.map_sum_le
          intro i hi
          rw [map_mul, map_pow, map_pow, hc0, hc0, ← pow_add]
          rw [Finset.mem_range] at hi
          exact le_of_eq (congrArg _ (by omega))
      _ < t0 ^ 7 * t0 := mul_lt_mul_of_pos_left (hdiff 0 1) (zero_lt_iff.mpr (pow_ne_zero _ h_ne_zero_502))
      _ = t0 ^ 8 := (pow_succ t0 7).symm
  have hDE := weighted_eighth_power_relation lattice_period_condition_holds D S.wei_121 S.δ0 h_le_6587 S.mul_vec_projection c aev_102.eq aev_102.ne aev_102.off.1 height_cons_one_le_sum h_lt_235
    h_ne_zero_1112
  have hDF := (directional_wronskian_estimate S d c aev_102.ne height_cons_one_le_sum h_ne_zero_1112 h_ne_zero_1225).2
  rw [h_lt_475] at hDE hDF
  set adjoint_relation_of_local_coordinates := la * (m768693 D S.δ0 c 0 / (c 1 * c 2 * c 3)) * (c 2 ^ 8 / (c 1 ^ 4 * c 3 ^ 4)) with adj_101
  have hg2 : S.wei_121 (valuation_center_1 D (S.δ d) c + adjoint_relation_of_local_coordinates) < e0 ^ 2 := by
    have e : valuation_center_1 D (S.δ d) c + adjoint_relation_of_local_coordinates =
        (valuation_center_1 D (S.δ d) c - valuation_center_1 D S.δ0 c) + (valuation_center_1 D S.δ0 c + adjoint_relation_of_local_coordinates) := by ring
    rw [e]; exact Valuation.map_add_lt _ hDF hDE
  have h_le_6911 : S.w d adjoint_relation_of_local_coordinates ≤ e0 ^ 2 := by
    have h_loc_1438 := directional_value_lt_bound S _ (A * A) _ hY hg2 d
    have e : adjoint_relation_of_local_coordinates = (valuation_center_1 D (S.δ d) c + adjoint_relation_of_local_coordinates) - valuation_center_1 D (S.δ d) c := by ring
    rw [e]; exact le_trans (Valuation.map_sub _ _ _) (max_le (le_of_lt h_loc_1438) h_loc_5387)
  set U := (c 2 / c 1) ^ 4 * (c 2 / c 3) ^ 4 * (a 0 / c 1) * (a 0 / c 2) * (a 0 / c 3) with hU
  set E := la * U * ((m768693 D S.δ0 c 0 - m768693 D S.δ0 a 0) / a 0 ^ 3) with h_loc_18443
  have h_loc_6472 : ∀ (v : Valuation F Γ) (s : Γ), s ≠ 0 → (∀ k, v (c k) = s) → v (a 0) = s →
      v U = 1 := by
    intro v s hs0 hcs is_unit_of_invertible_change
    simp only [hU, map_mul, map_pow, map_div₀, hcs, is_unit_of_invertible_change, div_self hs0, one_pow, mul_one]
  have key : adjoint_relation_of_local_coordinates = la * U * N + E :=
    fourth_power_ratio_identity la _ _ (a 0) (c 1) (c 2) (c 3) (hs.ne 0) (aev_102.ne 1) (aev_102.ne 2) (aev_102.ne 3)
  have h_loc_1940 : S.wei_121 E < e0 ^ 2 := by
    rw [h_loc_18443, map_mul, map_mul, h_loc_6472 S.wei_121 t0 h_ne_zero_502 hc0 (h_loc_3051 0), mul_one, h_ne_zero_358, sq]
    apply mul_lt_mul_of_pos_left _ (zero_lt_iff.mpr h_ne_zero_447)
    rw [map_div₀, map_pow, h_loc_3051 0, div_lt_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ h_ne_zero_502))]
    exact first_period_eq
  have h_loc_7919 : S.w d (Q * N) ≤ e0 ^ 2 := by
    have h_le_3797 := directional_value_lt_bound S E (A * A) _ hY h_loc_1940 d
    have h : S.w d (la * U * N) ≤ e0 ^ 2 := by
      have e : la * U * N = adjoint_relation_of_local_coordinates - E := by rw [key]; ring
      rw [e]; exact le_trans (Valuation.map_sub _ _ _) (max_le h_le_6911 (le_of_lt h_le_3797))
    rwa [map_mul, map_mul, h_loc_6472 (S.w d) t h_ne_zero_244 hcd (htd 0), mul_one, h_loc_14190, ← map_mul] at h
  have hfin := valuation_two_difference_products_le (S.w d) N P Q (e0 ^ 2) hlt h_le_7231 h_loc_7919 hN2
  rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hfin.2, hfin.1⟩
  · exact hfin

namespace ValuationIdentities

theorem log_derivative_div_error_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ)
    (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g / h) / (g / h) - (δ g / g - δ h / h)) ≤ w 2 := by
  have hm := hap.mul (g / h) h
  rw [div_mul_cancel₀ g hh, map_div₀, div_mul_cancel₀ _ ((map_ne_zero w).mpr hh)] at hm
  have h_loc_6259 : w g ≠ 0 := (map_ne_zero w).mpr hg
  have key : δ (g / h) / (g / h) - (δ g / g - δ h / h) =
      -((δ g - g / h * δ h - h * δ (g / h)) / g) := by
    field_simp
    ring
  rw [key, Valuation.map_neg, map_div₀, div_le_iff₀ (zero_lt_iff.mpr h_loc_6259)]
  simpa using hm

theorem symbol_sub_minor_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (eva_108 : ∀ i, c i ≠ 0) :
    4 * symbol D δ (c 2 / c 3) (c 1 / c 3) * (c 1 * c 2 * c 3) - m768693 D δ c 0 =
      4 * (c 1 * c 2 * c 3) *
        ((δ (c 2 / c 3) / (c 2 / c 3) - (δ (c 2) / c 2 - δ (c 3) / c 3)) *
            (exi_101 D c 3 1 / (c 1 * c 3)) -
          (δ (c 1 / c 3) / (c 1 / c 3) - (δ (c 1) / c 1 - δ (c 3) / c 3)) *
            (exi_101 D c 3 2 / (c 2 * c 3))) := by
  have h1 := eva_108 1
  have h2 := eva_108 2
  have h3 := eva_108 3
  have frame_sub_ne_zero : (Fin.succAbove (0 : Fin 4) 0) = 1 := rfl
  have h_loc_8636 : (Fin.succAbove (0 : Fin 4) 1) = 2 := rfl
  have h_loc_20796 : (Fin.succAbove (0 : Fin 4) 2) = 3 := rfl
  simp only [m768693, row_100, symbol, exi_101, Derivation.leibniz_div, smul_eq_mul, Matrix.det_fin_three,
    Matrix.of_apply, Function.comp_apply, frame_sub_ne_zero, h_loc_8636, h_loc_20796, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

theorem reversed_wronskian_le_height {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F)
    (hc : ∀ i, w (c i) = n746359 w c) (i j : Fin 4) :
    w (exi_101 D c i j / (c j * c i)) ≤ f670928 D w c := by
  have hle : w (exi_101 D c i j) ≤ Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2) :=
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2)) (Finset.mem_univ (i, j))
  rw [f670928, Valuation.map_div, Valuation.map_mul, hc, hc, ← sq, div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul' hle le_rfl

theorem symbol_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ) (c : Fin 4 → F) (eva_108 : ∀ i, c i ≠ 0)
    (hc : ∀ i, w (c i) = n746359 w c) :
    w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3) * (c 1 * c 2 * c 3) - m768693 D δ c 0) ≤
      w 8 * f670928 D w c * n746359 w c ^ 3 := by
  have hA := log_derivative_div_error_bound w δ hap (c 2) (c 3) (eva_108 2) (eva_108 3)
  have hB := log_derivative_div_error_bound w δ hap (c 1) (c 3) (eva_108 1) (eva_108 3)
  have hX1 := reversed_wronskian_le_height D w c hc 3 1
  have hX2 := reversed_wronskian_le_height D w c hc 3 2
  have hP : w (c 1 * c 2 * c 3) = n746359 w c ^ 3 := by
    rw [Valuation.map_mul, Valuation.map_mul, hc, hc, hc, pow_three, mul_assoc]
  have h_loc_9582 : w 8 = w 4 * w 2 := by
    rw [← Valuation.map_mul]; norm_num
  rw [symbol_sub_minor_eq D δ c eva_108, Valuation.map_mul, Valuation.map_mul, hP]
  have hS : w ((δ (c 2 / c 3) / (c 2 / c 3) - (δ (c 2) / c 2 - δ (c 3) / c 3)) *
            (exi_101 D c 3 1 / (c 1 * c 3)) -
          (δ (c 1 / c 3) / (c 1 / c 3) - (δ (c 1) / c 1 - δ (c 3) / c 3)) *
            (exi_101 D c 3 2 / (c 2 * c 3))) ≤ w 2 * f670928 D w c := by
    apply Valuation.map_sub_le
    · rw [Valuation.map_mul]; exact mul_le_mul' hA hX1
    · rw [Valuation.map_mul]; exact mul_le_mul' hB hX2
  calc w 4 * n746359 w c ^ 3 * _ ≤ w 4 * n746359 w c ^ 3 * (w 2 * f670928 D w c) := mul_le_mul' le_rfl hS
    _ = w 8 * f670928 D w c * n746359 w c ^ 3 := by rw [h_loc_9582]; ac_rfl

theorem symbol_eighth_pow_sub_one {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (h_loc_9582 : (8 : F) ≠ 0) (h0 : δ 0 = 0) (B h : F)
    (hB : B ≠ 0) (hh : h ≠ 0) :
    (B ^ 8 - 1) * symbol D δ (B ^ 8 - 1) h / 2 =
      4 * B ^ 8 * symbol D δ B h + (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B) * (D h / h) := by
  have hD : D (B ^ 8 - 1) = 8 * B ^ 7 * D B := by
    rw [map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero]
    simp [nsmul_eq_mul, smul_eq_mul]
    ring
  have h2 : (2 : F) ≠ 0 := by
    intro h2
    apply h_loc_9582
    rw [show (8 : F) = 2 * 4 by norm_num, h2, zero_mul]
  by_cases hg : B ^ 8 - 1 = 0
  · have h_loc_16078 : D B = 0 := by
      have h7 : (8 : F) * B ^ 7 ≠ 0 := mul_ne_zero h_loc_9582 (pow_ne_zero _ hB)
      have : 8 * B ^ 7 * D B = 0 := by rw [← hD, hg, map_zero]
      exact (mul_eq_zero.mp this).resolve_left h7
    rw [hg, h0]
    unfold symbol
    rw [h_loc_16078]
    field_simp
    ring
  · unfold symbol
    rw [hD]
    field_simp
    ring

theorem valuation_center_of_eighth_relation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (h_loc_9582 : (8 : F) ≠ 0) (h0 : δ 0 = 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (eva_108 : ∀ i, c i ≠ 0) :
    valuation_center_1 D δ c = (c 3 / c 1) ^ 4 * lam D c * (4 * (c 2 / c 3) ^ 8 * symbol D δ (c 2 / c 3) (c 1 / c 3) +
      (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * lam D c) := by
  have h1 := eva_108 1
  have h2 := eva_108 2
  have h3 := eva_108 3
  have hbe : loc_100 c = c 3 ^ 8 * ((c 2 / c 3) ^ 8 - 1) := by
    unfold loc_100
    field_simp
    linear_combination heq
  have homogeneous_pred : lam D c = D (c 1 / c 3) / (c 1 / c 3) := by
    unfold lam exi_101
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  have key := symbol_eighth_pow_sub_one D δ h_loc_9582 h0 (c 2 / c 3) (c 1 / c 3)
    (div_ne_zero h2 h3) (div_ne_zero h1 h3)
  rw [← homogeneous_pred] at key
  rw [← key]
  unfold valuation_center_1
  rw [hbe, mul_div_cancel_left₀ _ (pow_ne_zero 8 h3)]
  field_simp

theorem valuation_nat_cast_le_one_11 {F : Type} [Field F] (w : Valuation F Γ) (n : ℕ) :
    w (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact w.map_add_le ih (le_of_eq w.map_one)

theorem valuation_binomial_term_le {F : Type} [Field F] (w : Valuation F Γ) (x : F)
    (hx : 1 ≤ w x) (n k : ℕ) (hk : k ≤ 7) : w ((n : F) * x ^ k) ≤ w x ^ 7 := by
  rw [w.map_mul, w.map_pow]
  calc w (n : F) * w x ^ k ≤ 1 * w x ^ k :=
        mul_le_mul_of_nonneg_right (valuation_nat_cast_le_one_11 w n) zero_le'
    _ = w x ^ k := one_mul _
    _ ≤ w x ^ 7 := pow_le_pow_right₀ hx hk

theorem near_one_of_eighth_pow_near_one {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (B : F)
    (hB : w (B ^ 8 - 1) < 1) : w (B - 1) < 1 := by
  by_contra hx'
  have hx := not_lt.mp hx'
  set x := B - 1 with h_arg_1444
  have local_valuation_transfer_of_variable_family : x ^ 8 = (B ^ 8 - 1) - 2 * ((4 : ℕ) * x ^ 7 + (14 : ℕ) * x ^ 6 + (28 : ℕ) * x ^ 5
      + (35 : ℕ) * x ^ 4 + (28 : ℕ) * x ^ 3 + (14 : ℕ) * x ^ 2 + (4 : ℕ) * x ^ 1) := by
    rw [h_arg_1444]; push_cast; ring
  have hpos : 0 < w x := lt_of_lt_of_le zero_lt_one hx
  have h7 : 0 < w x ^ 7 := pow_pos hpos 7
  have hQ : w ((4 : ℕ) * x ^ 7 + (14 : ℕ) * x ^ 6 + (28 : ℕ) * x ^ 5 + (35 : ℕ) * x ^ 4
      + (28 : ℕ) * x ^ 3 + (14 : ℕ) * x ^ 2 + (4 : ℕ) * x ^ 1) ≤ w x ^ 7 := by
    have t := valuation_binomial_term_le w x hx
    refine w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le
      (w.map_add_le (t _ _ (by norm_num)) (t _ _ (by norm_num))) (t _ _ (by norm_num)))
      (t _ _ (by norm_num))) (t _ _ (by norm_num))) (t _ _ (by norm_num))) (t _ _ (by norm_num))
  have h_loc_20323 : w x ^ 7 ≤ w x ^ 8 := pow_le_pow_right₀ hx (by norm_num)
  have h_le_5742 : 1 ≤ w x ^ 8 := one_le_pow₀ hx
  have h_le_2327 : w (2 * ((4 : ℕ) * x ^ 7 + (14 : ℕ) * x ^ 6 + (28 : ℕ) * x ^ 5 + (35 : ℕ) * x ^ 4
      + (28 : ℕ) * x ^ 3 + (14 : ℕ) * x ^ 2 + (4 : ℕ) * x ^ 1)) < w x ^ 8 := by
    rw [w.map_mul]
    calc _ ≤ w 2 * w x ^ 7 := mul_le_mul_of_nonneg_left hQ zero_le'
      _ < w x ^ 7 := mul_lt_of_lt_one_left h7 h2
      _ ≤ w x ^ 8 := h_loc_20323
  have hlt : w (x ^ 8) < w x ^ 8 := by
    rw [local_valuation_transfer_of_variable_family]
    exact w.map_sub_lt (lt_of_lt_of_le hB h_le_5742) h_le_2327
  rw [w.map_pow] at hlt
  exact lt_irrefl _ hlt

theorem fourth_power_error_bound {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (h_le_6587 : (2 : F) ≠ 0)
    (B u : F) (T : Γ) (hB1 : w (B - 1) < 1)
    (hr : w (u - (B ^ 4 - 1)) ≤ max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1)))) :
    (w u * T ^ 2) ^ 2 ≤
      max (T ^ 4 * w (B ^ 8 - 1) ^ 2 / max (w (B ^ 8 - 1)) (w 4)) ((w 2 * T ^ 2) ^ 2) := by
  have hB : w B = 1 := by
    have := w.map_one_add_of_lt hB1
    rwa [add_sub_cancel] at this
  have ten_101 : ∀ k : ℕ, w (B ^ k - 1) ≤ 1 := fun k => by
    refine (w.map_sub _ _).trans (max_le ?_ ?_) <;> simp [hB]
  have h4 : w 4 = w 2 ^ 2 := by
    rw [show (4 : F) = 2 ^ 2 by norm_num, w.map_pow]
  set dot_product_singleton_words := w 2 with par_101
  set s := w (B ^ 2 - 1) with hs
  set t := w (B ^ 4 - 1) with ht
  set n := w (B ^ 8 - 1) with hn
  have hs1 : s ≤ 1 := ten_101 2
  have hnt : n ≤ t := by
    have e : B ^ 8 - 1 = (B ^ 4 - 1) * (B ^ 4 + 1) := by ring
    have h_loc_10309 : w (B ^ 4 + 1) ≤ 1 := by
      refine (w.map_add _ _).trans (max_le ?_ ?_) <;> simp [hB]
    rw [hn, e, w.map_mul]
    simpa using mul_le_mul_right h_loc_10309 t
  have h_le_4115 : dot_product_singleton_words ≤ 1 := h2.le
  have h_le_765 : w (2 * (B ^ 2 - 1)) ≤ dot_product_singleton_words := by
    rw [w.map_mul]; simpa using mul_le_mul_right hs1 dot_product_singleton_words
  have h_le_1907 : w 4 ≤ dot_product_singleton_words := by
    rw [h4, pow_two]; simpa using mul_le_mul_right h_le_4115 dot_product_singleton_words
  have hu : w u ≤ max (w (u - (B ^ 4 - 1))) t := by
    have := w.map_add (u - (B ^ 4 - 1)) (B ^ 4 - 1)
    rwa [sub_add_cancel] at this
  rcases le_or_gt t dot_product_singleton_words with hc | hc
  · have hum : w u ≤ dot_product_singleton_words :=
      hu.trans (max_le (hr.trans (max_le h_le_765 (max_le h_le_1907 (hnt.trans hc)))) hc)
    refine le_max_of_le_right ?_
    exact pow_le_pow_left' (mul_le_mul_left hum _) 2
  · have exc_101 : t ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le' hc)
    have height_comparison_of_auxiliary_hypotheses : t ^ 2 ≤ n := by
      have e : (B ^ 4 - 1) ^ 2 = (B ^ 8 - 1) - 2 * (B ^ 4 - 1) := by ring
      have h1 : t ^ 2 ≤ max n (dot_product_singleton_words * t) := by
        have := w.map_sub (B ^ 8 - 1) (2 * (B ^ 4 - 1))
        rwa [← e, w.map_pow, w.map_mul] at this
      rcases le_max_iff.mp h1 with h | h
      · exact h
      · exfalso
        have h' := mul_le_mul_left h t⁻¹
        rw [pow_two, mul_inv_cancel_right₀ exc_101, mul_inv_cancel_right₀ exc_101] at h'
        exact absurd h' (not_le.mpr hc)
    have form_nonneg_of_mem : n ≠ 0 := by
      intro h0; rw [h0] at height_comparison_of_auxiliary_hypotheses
      exact exc_101 (pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm height_comparison_of_auxiliary_hypotheses zero_le'))
    have hmax : max n (w 4) = n := by
      refine max_eq_left ?_
      rw [h4]; exact (pow_le_pow_left' hc.le 2).trans height_comparison_of_auxiliary_hypotheses
    have hut : w u ≤ t :=
      hu.trans (max_le (hr.trans (max_le (h_le_765.trans hc.le)
        (max_le (h_le_1907.trans hc.le) hnt))) le_rfl)
    refine le_max_of_le_left ?_
    rw [hmax, pow_two n, ← mul_assoc, mul_div_cancel_right₀ _ form_nonneg_of_mem]
    calc (w u * T ^ 2) ^ 2 ≤ (t * T ^ 2) ^ 2 := pow_le_pow_left' (mul_le_mul_left hut _) 2
      _ = T ^ 4 * t ^ 2 := by rw [mul_pow, ← pow_mul]; exact mul_comm _ _
      _ ≤ T ^ 4 * n := mul_le_mul_right height_comparison_of_auxiliary_hypotheses _

theorem nat_cast_ne_zero_of_char_zero_base {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (n : ℕ) (hn : n ≠ 0) : (n : F) ≠ 0 := by
  intro h
  have h' : algebraMap K F (n : K) = algebraMap K F 0 := by rw [map_natCast, map_zero, h]
  exact (Nat.cast_ne_zero.mpr hn) ((algebraMap K F).injective h')

theorem div_le_of_le_mul_left {x y t : Γ} (ht : t ≠ 0) (h : x ≤ t * y) : x / t ≤ y := by
  rw [div_le_iff₀ (zero_lt_iff.mpr ht), mul_comm]
  exact h

theorem valuation_eight_le_two {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) :
    w 8 ≤ w 2 := by
  have e : (8 : F) = 2 * (2 * 2) := by norm_num
  rw [e, map_mul, map_mul]
  exact mul_le_of_le_one_right' (mul_le_one' h2.le h2.le)

theorem weighted_fiber_coordinate_estimate (lattice_period_condition_holds : Bou_100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (eva_108 : ∀ i, c i ≠ 0) (hc : ∀ i, w (c i) = n746359 w c) (hb : o097893 w c < 1) :
    (w (lam D c * m768693 D δ c 0) / n746359 w c ^ 3) ^ 2 ≤ max (distinguished_value_1 D w δ c) ((w 2 * f670928 D w c ^ 2) ^ 2) := by
  have h_loc_9582 : (8 : F) ≠ 0 := by
    exact_mod_cast nat_cast_ne_zero_of_char_zero_base (K := K) (F := F) 8 (by norm_num)
  have h_le_6587 : (2 : F) ≠ 0 := by
    exact_mod_cast nat_cast_ne_zero_of_char_zero_base (K := K) (F := F) 2 (by norm_num)
  have h0 : δ 0 = 0 := by simpa using hap.add 0 0
  have lie_103 : n746359 w c ≠ 0 := by rw [← hc 0]; exact (map_ne_zero w).mpr (eva_108 0)
  have bounded_field_representation_one : ∀ i j, w (c i / c j) = 1 := fun i j => by rw [map_div₀, hc, hc, div_self lie_103]
  have hwB : w (c 2 / c 3) = 1 := bounded_field_representation_one 2 3
  have h_loc_16738 : w (c 3 / c 1) = 1 := bounded_field_representation_one 3 1
  have h_le_4175 : w (c 1 * c 2 * c 3) = n746359 w c ^ 3 := by rw [map_mul, map_mul, hc, hc, hc, pow_three']
  have hbe : loc_100 c = c 3 ^ 8 * ((c 2 / c 3) ^ 8 - 1) := by
    rw [loc_100, mul_sub, mul_one, ← mul_pow, mul_div_cancel₀ _ (eva_108 3)]
    linear_combination heq
  have hnb : o097893 w c = w ((c 2 / c 3) ^ 8 - 1) := by
    rw [o097893, hbe, map_mul, map_pow, hc 3, mul_comm, mul_div_assoc, div_self (pow_ne_zero 8 lie_103),
      mul_one]
  have hem : e721402 w c = 1 := by rw [e721402, hc, hc, max_self, div_self lie_103]
  have hL : w (lam D c) ≤ f670928 D w c := by
    rw [lam, map_div₀, map_mul, hc, hc, ← pow_two, f670928, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_left (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2))
      (Finset.mem_univ (3, 1))) _
  have coordinate_height_bound_one : w (valuation_center_1 D δ c) ^ 2 ≤ distinguished_value_1 D w δ c := by
    rw [distinguished_value_1, if_pos (by rw [hem, one_pow]; exact hb)]
    exact le_max_right _ _
  have hz2 : p531163 D w c ≤ distinguished_value_1 D w δ c := by
    rw [distinguished_value_1]
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hpos : p531163 D w c =
      f670928 D w c ^ 4 * w ((c 2 / c 3) ^ 8 - 1) ^ 2 / max (w ((c 2 / c 3) ^ 8 - 1)) (w 4) := by
    rw [p531163, hem, hnb]
    simp only [one_pow, one_mul, mul_one]
  have hB1 := near_one_of_eighth_pow_near_one w h2 (c 2 / c 3) (by rw [← hnb]; exact hb)
  have hr := (lattice_period_condition_holds K F w δ h2 hap).2 (c 2 / c 3) hB1
  have hE := fourth_power_error_bound w h2 h_le_6587 (c 2 / c 3) _ (f670928 D w c) hB1 hr
  have hC := valuation_center_of_eighth_relation D δ c h_loc_9582 h0 heq eva_108
  have h_loc_5694 := symbol_valuation_bound D w δ hap c eva_108 hc
  have hP : w (valuation_center_1 D δ c) =
      w (lam D c * (4 * (c 2 / c 3) ^ 8 * symbol D δ (c 2 / c 3) (c 1 / c 3) +
        (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * lam D c)) := by
    rw [hC, map_mul, map_mul, map_mul, map_pow, h_loc_16738, one_pow, one_mul]
  have hlo_102 : (c 2 / c 3) ^ 8 * (lam D c * m768693 D δ c 0) =
      c 1 * c 2 * c 3 * (lam D c * (4 * (c 2 / c 3) ^ 8 * symbol D δ (c 2 / c 3) (c 1 / c 3) +
        (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * lam D c) -
        (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * lam D c ^ 2) -
      (c 2 / c 3) ^ 8 * lam D c *
        (4 * symbol D δ (c 2 / c 3) (c 1 / c 3) * (c 1 * c 2 * c 3) - m768693 D δ c 0) := by
    ring
  have hx : w ((c 2 / c 3) ^ 8 * (lam D c * m768693 D δ c 0)) = w (lam D c * m768693 D δ c 0) := by
    rw [map_mul, map_pow, hwB, one_pow, one_mul]
  have h1 : w (lam D c * m768693 D δ c 0) ≤ max (n746359 w c ^ 3 * max (w (valuation_center_1 D δ c))
      (w (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * f670928 D w c ^ 2))
      (f670928 D w c * (w 8 * f670928 D w c * n746359 w c ^ 3)) := by
    rw [← hx, hlo_102]
    refine le_trans (Valuation.map_sub _ _ _) (max_le_max ?_ ?_)
    · rw [map_mul, h_le_4175, hP]
      refine mul_le_mul_right (le_trans (Valuation.map_sub _ _ _) (max_le_max le_rfl ?_)) _
      rw [map_mul, map_pow]
      exact mul_le_mul_right (pow_le_pow_left' hL 2) _
    · rw [map_mul, map_mul, map_pow, hwB, one_pow, one_mul]
      exact mul_le_mul' hL h_loc_5694
  have hY : w (lam D c * m768693 D δ c 0) ≤ n746359 w c ^ 3 * max (w (valuation_center_1 D δ c))
      (max (w (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * f670928 D w c ^ 2)
        (w 2 * f670928 D w c ^ 2)) := by
    refine le_trans h1 (max_le ?_ ?_)
    · exact mul_le_mul_right (max_le_max le_rfl (le_max_left _ _)) _
    · have e : f670928 D w c * (w 8 * f670928 D w c * n746359 w c ^ 3) = n746359 w c ^ 3 * (w 8 * f670928 D w c ^ 2) := by
        rw [pow_two]; ac_rfl
      rw [e]
      refine mul_le_mul_right (le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _))) _
      exact mul_le_mul_left (valuation_eight_le_two w h2) _
  refine le_trans (pow_le_pow_left' (div_le_of_le_mul_left (pow_ne_zero 3 lie_103) hY) 2) ?_
  rcases max_choice (w (valuation_center_1 D δ c))
      (max (w (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * f670928 D w c ^ 2)
        (w 2 * f670928 D w c ^ 2)) with h | h <;> rw [h]
  · exact le_trans coordinate_height_bound_one (le_max_left _ _)
  · rcases max_choice
        (w (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * f670928 D w c ^ 2)
        (w 2 * f670928 D w c ^ 2) with h' | h' <;> rw [h']
    · exact le_trans hE (max_le_max (by rw [← hpos]; exact hz2) le_rfl)
    · exact le_max_right _ _

theorem directional_two_mul_square_lt {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) (g : F) (Y : Γ) (hY : Y ≠ 0)
    (hg : S.wei_121 g = Y) : S.w d 2 * S.w d g ^ 2 < Y ^ 2 := by
  have hg0 : g ≠ 0 := fun h => hY (by rw [← hg, h, map_zero])
  have h_le_5311 : Y ^ 2 ≠ 0 := pow_ne_zero 2 hY
  rw [← map_pow, ← map_mul]
  by_cases h0 : S.w d (2 * g ^ 2) = 0
  · rw [h0]; exact zero_lt_iff.mpr h_le_5311
  have h_loc_9568 : (2 : F) * g ^ 2 ≠ 0 := fun h => h0 (by rw [h, map_zero])
  have eval2_smul_of_is_homogeneous : S.wei_121 (2 : F) < 1 := by simpa using S.small
  have hgp : S.wei_121 (g ^ 2) ≠ 0 := by simpa using pow_ne_zero 2 hg0
  apply lt_of_order_lt h_le_5311
  rw [S.size]
  have e : Y ^ 2 = S.wei_121 (g ^ 2) := by rw [map_pow, hg]
  rw [e]
  apply first_coordinate_lt (by simpa using h_loc_9568) hgp (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1])
  rw [map_mul]
  calc S.wei_121 2 * S.wei_121 (g ^ 2) < 1 * S.wei_121 (g ^ 2) :=
        mul_lt_mul_of_pos_right eval2_smul_of_is_homogeneous (zero_lt_iff.mpr hgp)
    _ = S.wei_121 (g ^ 2) := one_mul _


theorem directional_bound_of_correspondence_1 (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X) (ho : LatticeSpanningWitness D S.wei_121 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.wei_121 a ^ 4)
    (hO : ∀ i j, S.wei_121 (a i - a j) < n746359 S.wei_121 a) (hC : ∀ d q, ¬ e721402 (S.w d) (exi_103 a (algebraMap K F z) q) < 1)
    (hF : S.wei_121 (exi_101 D a 1 3 / (a 1 * a 3)) = f670928 D S.wei_121 a ∧ S.wei_121 (exi_101 D a 2 3 / (a 2 * a 3)) = f670928 D S.wei_121 a ∧ S.wei_121 ((exi_101 D a 1 3 / (a 1 * a 3)) - (exi_101 D a 2 3 / (a 2 * a 3))) = f670928 D S.wei_121 a)
    (hE : ∀ d, f670928 D (S.w d) a = max (S.w d (exi_101 D a 1 3 / (a 1 * a 3))) (S.w d (exi_101 D a 2 3 / (a 2 * a 3)))) :
    ∀ d s, measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (2, s)) →
      S.w d (exi_101 D a 1 3 / (a 1 * a 3) * m768693 D (S.δ d) (exi_103 a (algebraMap K F z) (2, s)) 0) ≤
        f670928 D S.wei_121 a ^ 2 * n746359 (S.w d) a ^ 3 := by
  intro d s hR
  have hζ1 : S.w d (algebraMap K F z) = 1 := valuation_map_eq_one_of_pow_eight_eq_neg_one _ z hz
  have h2 : S.w d 2 < 1 := by
    by_cases h_le_6587 : S.w d (2 : F) = 0
    · rw [h_le_6587]; exact zero_lt_one
    have h0 : S.wei_121 (2 : F) < 1 := by simpa using S.small
    have h_loc_9568 : (2 : F) ≠ 0 := fun h => h_le_6587 (by rw [h, map_zero])
    apply lt_of_order_lt one_ne_zero
    rw [S.size]
    have := first_coordinate_lt (γ := S.wei_121 (2 : F)) (γ' := S.wei_121 1) (by simpa using h_loc_9568)
      (by simp) (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1]) (by simpa using h0)
    simpa using this
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_loc_10912 := h_le_3895 K F D (S.w d) (S.δ d) a (algebraMap K F z) h2 (S.ap d) hz' hs (2, s)
  have hxi := (h_loc_10912.2 hR).1
  have htop := directional_valuation_eq_tuple_max S a hO d
  have h_le_1258 : ∀ i, S.w d (exi_103 a (algebraMap K F z) (2, s) i) = n746359 (S.w d) a := by
    intro i
    fin_cases i <;> cases s <;> simp [exi_103, max_101, pro_100, exi_116, map_mul, hζ1, htop]
  have hnc : n746359 (S.w d) (exi_103 a (algebraMap K F z) (2, s)) = n746359 (S.w d) a :=
    four_max_constant _ _ _ h_le_1258
  have hDA := twist_preserves_tuple_max D (S.w d) a z hζ1 (2, s)
  have hb : o097893 (S.w d) (exi_103 a (algebraMap K F z) (2, s)) < 1 := by
    have hR' := hR
    unfold measure_regular_on at hR'
    rw [if_neg (hC d (2, s))] at hR'
    exact hR'.2.1
  have hF' := weighted_fiber_coordinate_estimate lattice_period_condition_holds D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (2, s)) h2
    (S.ap d) h_loc_10912.1.eq h_loc_10912.1.ne (fun i => by rw [h_le_1258, hnc]) hb
  have homogeneous_pred : S.w d (lam D (exi_103 a (algebraMap K F z) (2, s)) *
      m768693 D (S.δ d) (exi_103 a (algebraMap K F z) (2, s)) 0) =
      S.w d (exi_101 D a 1 3 / (a 1 * a 3) * m768693 D (S.δ d) (exi_103 a (algebraMap K F z) (2, s)) 0) := by
    have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
    have prime_measure_eq_1 : algebraMap K F z ≠ 0 := fun h => by
      rw [h, map_zero] at hζ1; exact zero_ne_one hζ1
    have harnack_imaginary_part := hs.ne 1
    have analytic_germ_condition_holds := hs.ne 3
    cases s
    · have e : lam D (exi_103 a (algebraMap K F z) (2, false)) = exi_101 D a 1 3 / (a 1 * a 3) := by
        simp only [lam, exi_103, max_101, pro_100, exi_101]
        simp [Derivation.leibniz, hD]
        field_simp
      rw [e]
    · have e : lam D (exi_103 a (algebraMap K F z) (2, true)) = -(exi_101 D a 1 3 / (a 1 * a 3)) := by
        simp only [lam, exi_103, max_101, pro_100, exi_116, exi_101]
        simp [Derivation.leibniz, hD]
        field_simp
        ring
      rw [e, neg_mul, Valuation.map_neg]
  rw [homogeneous_pred, hnc, hDA.2, ← hxi] at hF'
  have hX := ht.1.2.2.2 d
  rw [hB] at hX
  have h_lt_475 : f670928 D S.wei_121 a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have hlt : S.w d 2 * f670928 D (S.w d) a ^ 2 < f670928 D S.wei_121 a ^ 2 := by
    rw [hE d]
    rcases max_choice (S.w d (exi_101 D a 1 3 / (a 1 * a 3))) (S.w d (exi_101 D a 2 3 / (a 2 * a 3)))
      with hm | hm
    · rw [hm]; exact directional_two_mul_square_lt S d _ _ h_lt_475 hF.1
    · rw [hm]; exact directional_two_mul_square_lt S d _ _ h_lt_475 hF.2.1
  have finite_prime_condition_of_max_valuation_diff : (f670928 D S.wei_121 a ^ 2) ^ 2 = f670928 D S.wei_121 a ^ 4 := by rw [← pow_mul]
  have hsq : (S.w d 2 * f670928 D (S.w d) a ^ 2) ^ 2 ≤ f670928 D S.wei_121 a ^ 4 := by
    rw [← finite_prime_condition_of_max_valuation_diff]; exact pow_le_pow_left' (le_of_lt hlt) 2
  have hk : (S.w d (exi_101 D a 1 3 / (a 1 * a 3) * m768693 D (S.δ d) (exi_103 a (algebraMap K F z) (2, s)) 0) /
      n746359 (S.w d) a ^ 3) ^ 2 ≤ (f670928 D S.wei_121 a ^ 2) ^ 2 := by
    rw [finite_prime_condition_of_max_valuation_diff]; exact le_trans hF' (max_le hX hsq)
  have valuation_condition_of_analytic_hypotheses := (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hk
  have form_nonneg_of_mem : n746359 (S.w d) a ^ 3 ≠ 0 :=
    pow_ne_zero 3 (by rw [← htop 0]; simpa using hs.ne 0)
  calc _ = S.w d (exi_101 D a 1 3 / (a 1 * a 3) * m768693 D (S.δ d) (exi_103 a (algebraMap K F z) (2, s)) 0) /
        n746359 (S.w d) a ^ 3 * n746359 (S.w d) a ^ 3 := (div_mul_cancel₀ _ form_nonneg_of_mem).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right valuation_condition_of_analytic_hypotheses zero_le

theorem log_coe_lex (u : Multiplicative (ℝ ×ₗ ℤ)) :
    eta_100 (u : Γ) = (ofLex (Multiplicative.toAdd u)).1 := by
  simp [eta_100]

theorem weight_mul {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    eta_100 (γ * γ') = eta_100 γ + eta_100 γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul, log_coe_lex, log_coe_lex,
    log_coe_lex, toAdd_mul, ofLex_add, Prod.fst_add]

theorem log_value_pow_4 {γ : Γ} (h : γ ≠ 0) (n : ℕ) : eta_100 (γ ^ n) = n * eta_100 γ := by
  induction n with
  | zero =>
    rw [pow_zero, ← WithZero.coe_one, log_coe_lex]
    simp
  | succ n ih =>
    rw [pow_succ, weight_mul (pow_ne_zero _ h) h, ih]
    push_cast
    ring

theorem minor_sub_expand_mod_derivation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ δ' : F → F) (b : Fin 4 → F) (φ : F) :
    m768693 D δ b 0 - m768693 D δ' b 0 = 4 * ((δ (b 1) - δ' (b 1) - φ * D (b 1)) * exi_101 D b 2 3 -
      (δ (b 2) - δ' (b 2) - φ * D (b 2)) * exi_101 D b 1 3 +
      (δ (b 3) - δ' (b 3) - φ * D (b 3)) * exi_101 D b 1 2) := by
  simp [m768693, row_100, Matrix.det_fin_three, exi_101, Fin.succAbove]
  ring

theorem directional_bound_of_correspondence_6 (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X) (ho : LatticeSpanningWitness D S.wei_121 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.wei_121 a ^ 4)
    (hO : ∀ i j, S.wei_121 (a i - a j) < n746359 S.wei_121 a) (hC : ∀ d q, ¬ e721402 (S.w d) (exi_103 a (algebraMap K F z) q) < 1)
    (hF : S.wei_121 (exi_101 D a 1 3 / (a 1 * a 3)) = f670928 D S.wei_121 a ∧ S.wei_121 (exi_101 D a 2 3 / (a 2 * a 3)) = f670928 D S.wei_121 a ∧ S.wei_121 ((exi_101 D a 1 3 / (a 1 * a 3)) - (exi_101 D a 2 3 / (a 2 * a 3))) = f670928 D S.wei_121 a)
    (hE : ∀ d, f670928 D (S.w d) a = max (S.w d (exi_101 D a 1 3 / (a 1 * a 3))) (S.w d (exi_101 D a 2 3 / (a 2 * a 3)))) :
    ∀ d s, S.w d (exi_101 D a 1 3 / (a 1 * a 3) * (m768693 D (S.δ d) (exi_103 a (algebraMap K F z) (2, s)) 0 -
      m768693 D S.δ0 (exi_103 a (algebraMap K F z) (2, s)) 0)) < f670928 D S.wei_121 a ^ 2 * n746359 (S.w d) a ^ 3 := by
  intro d s
  have hu0 : S.wei_121 (algebraMap K F z) = 1 := valuation_map_eq_one_of_pow_eight_eq_neg_one _ z hz
  obtain ⟨hnA, hep⟩ := twist_preserves_tuple_max D S.wei_121 a z hu0 (2, s)
  obtain ⟨φ, hφ⟩ := S.compat d
  have h_loc_3051 : ∀ i, S.wei_121 (a i) = n746359 S.wei_121 a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.wei_121 (a i))
    have hk' : n746359 S.wei_121 a = S.wei_121 (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  set c := exi_103 a (algebraMap K F z) (2, s) with hc
  set g := exi_101 D a 1 3 / (a 1 * a 3) with hg
  have h_le_1258 : ∀ i, S.wei_121 (c i) = n746359 S.wei_121 a := by
    intro i
    cases s <;> fin_cases i <;> simp [hc, exi_103, max_101, pro_100, exi_116, map_mul, hu0, h_loc_3051]
  have hnz : n746359 S.wei_121 a ≠ 0 := by rw [← h_loc_3051 0]; simpa using hs.ne 0
  have hg0 : g ≠ 0 :=
    div_ne_zero (hs.mat_109 1 3 (by decide)) (mul_ne_zero (hs.ne 1) (hs.ne 3))
  have h_ne_zero_1258 : f670928 D S.wei_121 a ≠ 0 := by rw [← hF.1]; simpa using hg0
  have mat_106 : ∀ j k, S.wei_121 (exi_101 D c j k) ≤ f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 2 := by
    intro j k
    have h1 : S.wei_121 (exi_101 D c j k) ≤
        Finset.univ.sup (fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D c q.1 q.2)) :=
      Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D c q.1 q.2)) (Finset.mem_univ (j, k))
    have h2 : Finset.univ.sup (fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D c q.1 q.2)) =
        f670928 D S.wei_121 c * n746359 S.wei_121 c ^ 2 := by
      rw [f670928, div_mul_cancel₀ _ (pow_ne_zero _ (by rw [hnA]; exact hnz))]
    rw [h2, hep, hnA] at h1
    exact h1
  have h2 : S.wei_121 (2 : F) < 1 := by simpa using S.small
  have he : ∀ i, S.wei_121 (S.δ d (c i) - S.δ0 (c i) - φ * D (c i)) ≤ S.wei_121 2 * n746359 S.wei_121 a := by
    intro i
    have := hφ (c i)
    rw [h_le_1258 i] at this
    simpa using this
  have h_loc_5629 : ∀ i j k, S.wei_121 ((S.δ d (c i) - S.δ0 (c i) - φ * D (c i)) * exi_101 D c j k) ≤
      S.wei_121 2 * n746359 S.wei_121 a * (f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 2) := by
    intro i j k
    rw [map_mul]
    exact mul_le_mul' (he i) (mat_106 j k)
  have hdiff : S.wei_121 (m768693 D (S.δ d) c 0 - m768693 D S.δ0 c 0) ≤
      S.wei_121 4 * (S.wei_121 2 * n746359 S.wei_121 a * (f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 2)) := by
    rw [minor_sub_expand_mod_derivation D (S.δ d) S.δ0 c φ, map_mul]
    refine mul_le_mul' le_rfl ?_
    exact Valuation.map_add_le _ (Valuation.map_sub_le _ (h_loc_5629 1 2 3) (h_loc_5629 2 1 3)) (h_loc_5629 3 1 2)
  set y := g ^ 2 * a 0 ^ 3 with hy
  have hwy : S.wei_121 y = f670928 D S.wei_121 a ^ 2 * n746359 S.wei_121 a ^ 3 := by
    rw [hy, map_mul, map_pow, map_pow, hF.1, h_loc_3051]
  have hy0 : S.wei_121 y ≠ 0 := by
    rw [hwy]; exact mul_ne_zero (pow_ne_zero _ h_ne_zero_1258) (pow_ne_zero _ hnz)
  have h_loc_9582 : S.wei_121 (8 : F) = S.wei_121 4 * S.wei_121 2 := by rw [← map_mul]; norm_num
  have h_loc_20698 : S.wei_121 (8 : F) < 1 := by
    have e : (8 : F) = 2 ^ 3 := by norm_num
    rw [e, map_pow]
    exact pow_lt_one₀ zero_le h2 (by norm_num)
  have h_loc_6654 : S.wei_121 (g * (m768693 D (S.δ d) c 0 - m768693 D S.δ0 c 0)) < S.wei_121 y := by
    rw [map_mul, hF.1]
    calc f670928 D S.wei_121 a * S.wei_121 (m768693 D (S.δ d) c 0 - m768693 D S.δ0 c 0)
        ≤ f670928 D S.wei_121 a * (S.wei_121 4 * (S.wei_121 2 * n746359 S.wei_121 a * (f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 2))) :=
          mul_le_mul' le_rfl hdiff
      _ = S.wei_121 (8 : F) * S.wei_121 y := by
          rw [h_loc_9582, hwy]
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ < S.wei_121 y := mul_lt_of_lt_one_left (zero_lt_iff.mpr hy0) h_loc_20698
  have hnd : S.w d (a 0) = n746359 (S.w d) a := directional_valuation_eq_tuple_max S a hO d 0
  have h_ne_zero_548 : n746359 (S.w d) a ≠ 0 := by rw [← hnd]; simpa using hs.ne 0
  have hlo_118 : f670928 D S.wei_121 a ^ 2 * n746359 (S.w d) a ^ 3 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ h_ne_zero_1258) (pow_ne_zero _ h_ne_zero_548)
  by_cases hx : g * (m768693 D (S.δ d) c 0 - m768693 D S.δ0 c 0) = 0
  · rw [hx, map_zero]; exact zero_lt_iff.mpr hlo_118
  apply lt_of_order_lt hlo_118
  rw [S.size]
  have hl := first_coordinate_lt (by simpa using hx) hy0 (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1]) h_loc_6654
  have hlg : eta_100 (n746359 (S.w d) a) = eta_100 (n746359 S.wei_121 a) := by rw [← hnd, ← h_loc_3051 0, S.size]
  rw [hwy, weight_mul (pow_ne_zero _ h_ne_zero_1258) (pow_ne_zero _ hnz),
    log_value_pow_4 hnz, ← hlg, ← log_value_pow_4 h_ne_zero_548,
    ← weight_mul (pow_ne_zero _ h_ne_zero_1258) (pow_ne_zero _ h_ne_zero_548)] at hl
  exact hl

theorem directional_bound_of_correspondence_20 (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X) (ho : LatticeSpanningWitness D S.wei_121 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.wei_121 a ^ 4)
    (hO : ∀ i j, S.wei_121 (a i - a j) < n746359 S.wei_121 a) (hC : ∀ d q, ¬ e721402 (S.w d) (exi_103 a (algebraMap K F z) q) < 1)
    (hF : S.wei_121 (exi_101 D a 1 3 / (a 1 * a 3)) = f670928 D S.wei_121 a ∧ S.wei_121 (exi_101 D a 2 3 / (a 2 * a 3)) = f670928 D S.wei_121 a ∧ S.wei_121 ((exi_101 D a 1 3 / (a 1 * a 3)) - (exi_101 D a 2 3 / (a 2 * a 3))) = f670928 D S.wei_121 a)
    (hE : ∀ d, f670928 D (S.w d) a = max (S.w d (exi_101 D a 1 3 / (a 1 * a 3))) (S.w d (exi_101 D a 2 3 / (a 2 * a 3))))
    (hM2 : ∀ s k, S.wei_121 (m768693 D S.δ0 (exi_103 a (algebraMap K F z) (2, s)) k - (m768693 D S.δ0 a 0 + a 0 ^ 3 * (exi_101 D a 1 3 / (a 1 * a 3)))) <
      f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 3)
    (hK : ∀ d s, measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (2, s)) →
      S.w d (exi_101 D a 1 3 / (a 1 * a 3) * m768693 D (S.δ d) (exi_103 a (algebraMap K F z) (2, s)) 0) ≤
        f670928 D S.wei_121 a ^ 2 * n746359 (S.w d) a ^ 3)
    (hK' : ∀ d s, S.w d (exi_101 D a 1 3 / (a 1 * a 3) * (m768693 D (S.δ d) (exi_103 a (algebraMap K F z) (2, s)) 0 -
      m768693 D S.δ0 (exi_103 a (algebraMap K F z) (2, s)) 0)) < f670928 D S.wei_121 a ^ 2 * n746359 (S.w d) a ^ 3) :
    ∀ d s, measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (2, s)) →
      S.w d (exi_101 D a 1 3 / (a 1 * a 3) * (m768693 D S.δ0 a 0 / a 0 ^ 3 + exi_101 D a 1 3 / (a 1 * a 3))) ≤
        f670928 D S.wei_121 a ^ 2 := by
  intro d s hR
  set A := exi_101 D a 1 3 / (a 1 * a 3) with h_arg_13123
  set c := exi_103 a (algebraMap K F z) (2, s) with h_arg_3144
  have h_mem_1528 : f670928 D S.wei_121 a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have h_loc_3051 : ∀ i, S.wei_121 (a i) = n746359 S.wei_121 a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.wei_121 (a i))
    have hk' : n746359 S.wei_121 a = S.wei_121 (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  have h_ne_zero_558 : n746359 S.wei_121 a ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le (hO 0 0))
  have ha0 : a 0 ≠ 0 := fun h => h_ne_zero_558 (by rw [← h_loc_3051 0, h, map_zero])
  have has_matrix_derivative_at_ratio : S.w d (a 0) = n746359 (S.w d) a := directional_valuation_eq_tuple_max S a hO d 0
  have h_loc_9285 : n746359 (S.w d) a ≠ 0 := by rw [← has_matrix_derivative_at_ratio]; simpa using ha0
  have h1 : S.w d (A * m768693 D S.δ0 c 0) ≤ f670928 D S.wei_121 a ^ 2 * n746359 (S.w d) a ^ 3 := by
    have e : A * m768693 D S.δ0 c 0 =
        A * m768693 D (S.δ d) c 0 - A * (m768693 D (S.δ d) c 0 - m768693 D S.δ0 c 0) := by ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le (hK d s hR) (le_of_lt (hK' d s)))
  have h2 : S.w d (A * (m768693 D S.δ0 c 0 - (m768693 D S.δ0 a 0 + a 0 ^ 3 * A))) <
      f670928 D S.wei_121 a ^ 2 * n746359 (S.w d) a ^ 3 := by
    have hw0 : S.wei_121 (A * (m768693 D S.δ0 c 0 - (m768693 D S.δ0 a 0 + a 0 ^ 3 * A))) <
        f670928 D S.wei_121 a ^ 2 * n746359 S.wei_121 a ^ 3 := by
      rw [map_mul, hF.1]
      calc f670928 D S.wei_121 a * S.wei_121 (m768693 D S.δ0 c 0 - (m768693 D S.δ0 a 0 + a 0 ^ 3 * A))
          < f670928 D S.wei_121 a * (f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 3) :=
            mul_lt_mul_of_pos_left (hM2 s 0) (zero_lt_iff.mpr h_mem_1528)
        _ = f670928 D S.wei_121 a ^ 2 * n746359 S.wei_121 a ^ 3 := by rw [← mul_assoc, ← sq]
    obtain ⟨κ, hκ⟩ := S.scale A
    have h_loc_8506 : S.wei_121 (algebraMap K F κ) = f670928 D S.wei_121 a := hκ.symm.trans hF.1
    have h_loc_7502 : algebraMap K F κ ≠ 0 := fun h => h_mem_1528 (by rw [← h_loc_8506, h, map_zero])
    have h_loc_24204 : S.w d (algebraMap K F κ) = f670928 D S.wei_121 a := by
      rw [← h_loc_8506]
      exact eq_limit_of_normalized_gap (by simpa using h_loc_7502) (by simpa using h_loc_7502) (S.size _ _)
        (by rw [S.const, S.sum_compl_eq_zero_1])
    have h_ne_zero_894 : algebraMap K F κ ^ 2 * a 0 ^ 3 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ h_loc_7502) (pow_ne_zero _ ha0)
    have h_le_3797 : S.w d (algebraMap K F κ ^ 2 * a 0 ^ 3) = f670928 D S.wei_121 a ^ 2 * n746359 (S.w d) a ^ 3 := by
      rw [map_mul, map_pow, map_pow, h_loc_24204, has_matrix_derivative_at_ratio]
    have h_loc_1940 : S.wei_121 (algebraMap K F κ ^ 2 * a 0 ^ 3) = f670928 D S.wei_121 a ^ 2 * n746359 S.wei_121 a ^ 3 := by
      rw [map_mul, map_pow, map_pow, h_loc_8506, h_loc_3051 0]
    rw [← h_le_3797]
    by_cases h_loc_8439 : A * (m768693 D S.δ0 c 0 - (m768693 D S.δ0 a 0 + a 0 ^ 3 * A)) = 0
    · rw [h_loc_8439, map_zero]; exact zero_lt_iff.mpr (by simpa using h_ne_zero_894)
    apply lt_of_order_lt (by simpa using h_ne_zero_894)
    rw [S.size, S.size]
    exact first_coordinate_lt (by simpa using h_loc_8439) (by simpa using h_ne_zero_894) (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1])
      (h_loc_1940 ▸ hw0)
  have h3 : S.w d (A * (m768693 D S.δ0 a 0 + a 0 ^ 3 * A)) ≤ f670928 D S.wei_121 a ^ 2 * n746359 (S.w d) a ^ 3 := by
    have e : A * (m768693 D S.δ0 a 0 + a 0 ^ 3 * A) =
        A * m768693 D S.δ0 c 0 - A * (m768693 D S.δ0 c 0 - (m768693 D S.δ0 a 0 + a 0 ^ 3 * A)) := by ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le h1 (le_of_lt h2))
  have e : A * (m768693 D S.δ0 a 0 / a 0 ^ 3 + A) = A * (m768693 D S.δ0 a 0 + a 0 ^ 3 * A) / a 0 ^ 3 := by
    field_simp
  rw [e, map_div₀, map_pow, has_matrix_derivative_at_ratio]
  exact (div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ h_loc_9285))).mpr h3

theorem log_mul_3 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    eta_100 (γ * γ') = eta_100 γ + eta_100 γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul]
  simp only [eta_100, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul]
  rfl

theorem leading_one : eta_100 (1 : Γ) = 0 := by
  have h := log_mul_3 (one_ne_zero : (1 : Γ) ≠ 0) one_ne_zero
  rw [mul_one] at h
  linarith

theorem directional_bound_of_correspondence_18 (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X) (ho : LatticeSpanningWitness D S.wei_121 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.wei_121 a ^ 4)
    (hO : ∀ i j, S.wei_121 (a i - a j) < n746359 S.wei_121 a) (hC : ∀ d q, ¬ e721402 (S.w d) (exi_103 a (algebraMap K F z) q) < 1)
    (hF : S.wei_121 (exi_101 D a 1 3 / (a 1 * a 3)) = f670928 D S.wei_121 a ∧ S.wei_121 (exi_101 D a 2 3 / (a 2 * a 3)) = f670928 D S.wei_121 a ∧ S.wei_121 ((exi_101 D a 1 3 / (a 1 * a 3)) - (exi_101 D a 2 3 / (a 2 * a 3))) = f670928 D S.wei_121 a)
    (hE : ∀ d, f670928 D (S.w d) a = max (S.w d (exi_101 D a 1 3 / (a 1 * a 3))) (S.w d (exi_101 D a 2 3 / (a 2 * a 3)))) :
    ∀ d s, measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (2, s)) →
      S.w d (exi_101 D a 1 3 / (a 1 * a 3) - exi_101 D a 2 3 / (a 2 * a 3)) *
          max (S.w d (exi_101 D a 1 3 / (a 1 * a 3))) (S.w d (exi_101 D a 2 3 / (a 2 * a 3))) ≤ f670928 D S.wei_121 a ^ 2 ∧
        S.w d 2 * max (S.w d (exi_101 D a 1 3 / (a 1 * a 3))) (S.w d (exi_101 D a 2 3 / (a 2 * a 3))) ^ 2 <
          f670928 D S.wei_121 a ^ 2 := by
  intro d s hR
  have hY : f670928 D S.wei_121 a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have ht' := directional_valuation_eq_tuple_max S a hO d
  have hu := valuation_map_eq_one_of_pow_eight_eq_neg_one (S.w d) z hz
  have h2 : S.w d 2 < 1 := by
    by_cases h_le_6587 : S.w d (2 : F) = 0
    · rw [h_le_6587]; exact zero_lt_one
    have h0 : S.wei_121 (2 : F) < 1 := by simpa using S.small
    have h_loc_9568 : (2 : F) ≠ 0 := fun h => h_le_6587 (by rw [h, map_zero])
    apply lt_of_order_lt one_ne_zero
    rw [S.size]
    have := first_coordinate_lt (γ := S.wei_121 (2 : F)) (γ' := S.wei_121 1) (by simpa using h_loc_9568)
      (by simp) (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1]) (by simpa using h0)
    simpa using this
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_loc_10912 := (h_le_3895 K F D (S.w d) (S.δ d) a (algebraMap K F z) h2 (S.ap d) hz' hs (2, s)).2 hR
  have hb := ht.1.2.2.2 d
  rw [h_loc_10912.1, hB] at hb
  have hz2 : (o153732 D (S.w d) (exi_103 a (algebraMap K F z) (2, s)) *
      f670928 D (S.w d) (exi_103 a (algebraMap K F z) (2, s))) ^ 2 ≤
      distinguished_value_1 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (2, s)) := by
    unfold distinguished_value_1
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hnn : o153732 D (S.w d) (exi_103 a (algebraMap K F z) (2, s)) *
      f670928 D (S.w d) (exi_103 a (algebraMap K F z) (2, s)) ≤ f670928 D S.wei_121 a ^ 2 := by
    have h4 : (o153732 D (S.w d) (exi_103 a (algebraMap K F z) (2, s)) *
        f670928 D (S.w d) (exi_103 a (algebraMap K F z) (2, s))) ^ 2 ≤ (f670928 D S.wei_121 a ^ 2) ^ 2 := by
      rw [← pow_mul]; exact le_trans hz2 hb
    exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h4
  have has_independent_restrictions := pair_minor_valuation_bound D (S.w d) a z (n746359 (S.w d) a) hu ht' (2, s)
  have eva_108 := hs.ne
  have e : exi_101 D a 1 3 / (a 1 * a 3) - exi_101 D a 2 3 / (a 2 * a 3) = exi_101 D a 1 2 / (a 1 * a 2) := by
    have h1 := eva_108 1
    have h2' := eva_108 2
    have h3 := eva_108 3
    simp only [exi_101]
    field_simp
    ring
  have hAC : S.w d (exi_101 D a 1 3 / (a 1 * a 3) - exi_101 D a 2 3 / (a 2 * a 3)) ≤
      o153732 D (S.w d) (exi_103 a (algebraMap K F z) (2, s)) := by
    rw [e, map_div₀, map_mul, ht', ht', ← sq]
    simpa using has_independent_restrictions
  have hep : f670928 D (S.w d) (exi_103 a (algebraMap K F z) (2, s)) =
      max (S.w d (exi_101 D a 1 3 / (a 1 * a 3))) (S.w d (exi_101 D a 2 3 / (a 2 * a 3))) := by
    rw [(twist_preserves_tuple_max D (S.w d) a z hu (2, s)).2, hE d]
  constructor
  · rw [← hep]
    exact le_trans (mul_le_mul_left hAC _) hnn
  · set M := max (S.w d (exi_101 D a 1 3 / (a 1 * a 3))) (S.w d (exi_101 D a 2 3 / (a 2 * a 3))) with h_arg_5284
    have h_ne_zero_861 : exi_101 D a 1 3 / (a 1 * a 3) ≠ 0 := by
      intro h0; apply hY; rw [← hF.1, h0, map_zero]
    have first_period_eq : M ≠ 0 := by
      intro h0
      have : S.w d (exi_101 D a 1 3 / (a 1 * a 3)) ≤ 0 := h0 ▸ le_max_left _ _
      exact h_ne_zero_861 ((S.w d).zero_iff.mp (le_antisymm this zero_le))
    have h_loc_3483 : eta_100 M = eta_100 (f670928 D S.wei_121 a) := by
      rcases max_choice (S.w d (exi_101 D a 1 3 / (a 1 * a 3))) (S.w d (exi_101 D a 2 3 / (a 2 * a 3)))
        with h | h
      · rw [h_arg_5284, h, S.size, hF.1]
      · rw [h_arg_5284, h, S.size, hF.2.1]
    by_cases h_le_6587 : (2 : F) = 0
    · rw [h_le_6587, map_zero, zero_mul]
      exact zero_lt_iff.mpr (pow_ne_zero 2 hY)
    have exists_norm_reduction : S.w d (2 : F) ≠ 0 := by simpa using h_le_6587
    have exc_100 : eta_100 (S.w d 2) < 0 := by
      rw [S.size, ← leading_one]
      have h0 : S.wei_121 (2 : F) < 1 := by simpa using S.small
      have := first_coordinate_lt (γ := S.wei_121 (2 : F)) (γ' := S.wei_121 1) (by simpa using h_le_6587)
        (by simp) (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1]) (by simpa using h0)
      simpa using this
    apply lt_of_order_lt (pow_ne_zero 2 hY)
    rw [sq, sq, log_mul_3 exists_norm_reduction (mul_ne_zero first_period_eq first_period_eq),
      log_mul_3 first_period_eq first_period_eq, log_mul_3 hY hY, h_loc_3483]
    linarith

theorem exists_differential_height_sq_value {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) :
    ∃ g : F, f670928 D S.wei_121 a ^ 2 = S.wei_121 g := by
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D a q.1 q.2))
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.wei_121 (a i))
  have hk' : n746359 S.wei_121 a = S.wei_121 (a k) := hk
  refine ⟨(exi_101 D a q.1 q.2 / a k ^ 2) ^ 2, ?_⟩
  have he : f670928 D S.wei_121 a = S.wei_121 (exi_101 D a q.1 q.2) / n746359 S.wei_121 a ^ 2 := by
    unfold f670928; rw [hq]
  rw [he, hk', map_pow, map_div₀, map_pow]

theorem log_wronskian_product_identity {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F)
    (hN : S.wei_121 ((m768693 D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (exi_101 D a 1 3 / (a 1 * a 3)) * (exi_101 D a 2 3 / (a 2 * a 3))) < f670928 D S.wei_121 a ^ 2) :
    ∀ d, S.w d ((m768693 D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (exi_101 D a 1 3 / (a 1 * a 3)) * (exi_101 D a 2 3 / (a 2 * a 3))) <
      f670928 D S.wei_121 a ^ 2 := by
  intro d
  obtain ⟨g, hg⟩ := exists_differential_height_sq_value S a
  have hpos : 0 < f670928 D S.wei_121 a ^ 2 := lt_of_le_of_lt zero_le hN
  have hg0 : S.wei_121 g ≠ 0 := by rw [← hg]; exact ne_of_gt hpos
  by_cases hx : (m768693 D S.δ0 a 0 / a 0 ^ 3) ^ 2 +
      (exi_101 D a 1 3 / (a 1 * a 3)) * (exi_101 D a 2 3 / (a 2 * a 3)) = 0
  · rw [hx, map_zero]; exact hpos
  rw [hg] at hN ⊢
  apply lt_of_order_lt hg0
  rw [S.size]
  exact first_coordinate_lt (by simpa using hx) hg0 (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1]) hN

theorem valuation_of_quadratic_cancellation {F : Type} [Field F] (w : Valuation F Γ) (A C N : F) (e : Γ)
    (hAN : w (A * (N + A)) ≤ e ^ 2) (hAC : w (A - C) * max (w A) (w C) ≤ e ^ 2)
    (h_arg_12365 : w (N ^ 2 + A * C) < e ^ 2) (h2 : w 2 * max (w A) (w C) ^ 2 < e ^ 2) :
    w (N * (N - A)) ≤ e ^ 2 ∧ w (N * (N - C)) ≤ e ^ 2 := by
  set v := max (w A) (w C) with h_arg_12360
  have h_loc_17431 : ∀ x y z : F, w (x - y - z) ≤ max (max (w x) (w y)) (w z) := fun x y z =>
    le_trans (w.map_sub _ _) (max_le_max (w.map_sub _ _) le_rfl)
  by_cases wed_100 : v ≤ e
  · have ha : w A ≤ e := le_trans (le_max_left _ _) wed_100
    have hc : w C ≤ e := le_trans (le_max_right _ _) wed_100
    have h_le_4559 : w (A * C) ≤ e ^ 2 := by
      rw [w.map_mul, sq]; exact mul_le_mul' ha hc
    have hN2 : w N ^ 2 ≤ e ^ 2 := by
      have h : N ^ 2 = (N ^ 2 + A * C) - A * C := by ring
      rw [← w.map_pow, h]
      exact le_trans (w.map_sub _ _) (max_le h_arg_12365.le h_le_4559)
    have hn : w N ≤ e := (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1 hN2
    constructor
    · rw [w.map_mul, sq]
      exact mul_le_mul' hn (le_trans (w.map_sub _ _) (max_le hn ha))
    · rw [w.map_mul, sq]
      exact mul_le_mul' hn (le_trans (w.map_sub _ _) (max_le hn hc))
  · have hv' : e < v := lt_of_not_ge wed_100
    have hE : e ^ 2 < v ^ 2 := pow_lt_pow_left₀ hv' zero_le two_ne_zero
    have hsub : w (A - C) < v := by
      by_contra h
      rw [not_lt] at h
      have : v * v ≤ e ^ 2 := le_trans (mul_le_mul_of_nonneg_right h zero_le) hAC
      rw [← sq] at this
      exact absurd hE (not_lt.2 this)
    have hac : w A = v ∧ w C = v := by
      rcases lt_trichotomy (w A) (w C) with h | h | h
      · have h1 : w (A - C) = w C := w.map_sub_eq_of_lt_right h
        have h2 : v = w C := max_eq_right h.le
        rw [h1, ← h2] at hsub; exact absurd hsub (lt_irrefl _)
      · exact ⟨by rw [h_arg_12360, h, max_self], by rw [h_arg_12360, h, max_self]⟩
      · have h1 : w (A - C) = w A := w.map_sub_eq_of_lt_left h
        have h2 : v = w A := max_eq_left h.le
        rw [h1, ← h2] at hsub; exact absurd hsub (lt_irrefl _)
    obtain ⟨ha, hc⟩ := hac
    have h_loc_3786 : w (A * C) = v ^ 2 := by rw [w.map_mul, ha, hc, sq]
    have hN2 : w N ^ 2 = v ^ 2 := by
      have h : N ^ 2 = (N ^ 2 + A * C) - A * C := by ring
      rw [← w.map_pow, h, w.map_sub_eq_of_lt_right (by rw [h_loc_3786]; exact lt_trans h_arg_12365 hE), h_loc_3786]
    have hN : w N = v := le_antisymm
      ((pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1 hN2.le)
      ((pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1 hN2.ge)
    have h_mem_1609 : w (N * (N + A)) ≤ e ^ 2 := by
      rw [w.map_mul, hN, ← ha, ← w.map_mul]; exact hAN
    have h2' : ∀ X : F, w X = v → w (2 * N * X) < e ^ 2 := by
      intro X hX
      rw [w.map_mul, w.map_mul, hN, hX, mul_assoc, ← sq]; exact h2
    constructor
    · have h : N * (N - A) = N * (N + A) - 2 * N * A := by ring
      rw [h]
      exact le_trans (w.map_sub _ _) (max_le h_mem_1609 (h2' A ha).le)
    · have h : N * (N - C) = N * (N + A) - N * (A - C) - 2 * N * C := by ring
      have hm : w (N * (A - C)) ≤ e ^ 2 := by
        rw [w.map_mul, hN, mul_comm]; exact hAC
      rw [h]
      exact le_trans (h_loc_17431 _ _ _) (max_le (max_le h_mem_1609 hm) (h2' C hc).le)

end ValuationIdentities

theorem directional_bound_of_correspondence_26 (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X) (ho : LatticeSpanningWitness D S.wei_121 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.wei_121 a ^ 4)
    (hO : ∀ i j, S.wei_121 (a i - a j) < n746359 S.wei_121 a) (hC : ∀ d q, ¬ e721402 (S.w d) (exi_103 a (algebraMap K F z) q) < 1)
    (hN : S.wei_121 ((m768693 D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (exi_101 D a 1 3 / (a 1 * a 3)) * (exi_101 D a 2 3 / (a 2 * a 3))) < f670928 D S.wei_121 a ^ 2)
    (hM2 : ∀ s k, S.wei_121 (m768693 D S.δ0 (exi_103 a (algebraMap K F z) (2, s)) k - (m768693 D S.δ0 a 0 + a 0 ^ 3 * (exi_101 D a 1 3 / (a 1 * a 3)))) <
      f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 3)
    (hF : S.wei_121 (exi_101 D a 1 3 / (a 1 * a 3)) = f670928 D S.wei_121 a ∧ S.wei_121 (exi_101 D a 2 3 / (a 2 * a 3)) = f670928 D S.wei_121 a ∧ S.wei_121 ((exi_101 D a 1 3 / (a 1 * a 3)) - (exi_101 D a 2 3 / (a 2 * a 3))) = f670928 D S.wei_121 a)
    (hE : ∀ d, f670928 D (S.w d) a = max (S.w d (exi_101 D a 1 3 / (a 1 * a 3))) (S.w d (exi_101 D a 2 3 / (a 2 * a 3)))) :
    ∀ d s, measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (2, s)) → S.w d ((m768693 D S.δ0 a 0 / a 0 ^ 3) * ((m768693 D S.δ0 a 0 / a 0 ^ 3) - (exi_101 D a 1 3 / (a 1 * a 3)))) ≤ f670928 D S.wei_121 a ^ 2 ∧ S.w d ((m768693 D S.δ0 a 0 / a 0 ^ 3) * ((m768693 D S.δ0 a 0 / a 0 ^ 3) - (exi_101 D a 2 3 / (a 2 * a 3)))) ≤ f670928 D S.wei_121 a ^ 2 := by
  intro d s hR
  obtain ⟨h1, h2⟩ := ValuationIdentities.directional_bound_of_correspondence_18 lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht ho hA hB
    hO hC hF hE d s hR
  exact ValuationIdentities.valuation_of_quadratic_cancellation (S.w d) _ _ _ _
    (ValuationIdentities.directional_bound_of_correspondence_20 lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht ho hA hB hO hC hF hE hM2
      (ValuationIdentities.directional_bound_of_correspondence_1 lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht ho hA hB hO hC hF hE)
      (ValuationIdentities.directional_bound_of_correspondence_6 lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht ho hA hB hO hC hF hE)
      d s hR)
    h1 (ValuationIdentities.log_wronskian_product_identity S a hN d) h2

theorem square_injective {x y : Γ} (h : x ^ 2 = y ^ 2) : x = y :=
  (pow_left_strictMonoOn₀ (M₀ := Γ) two_ne_zero).injOn (by simp) (by simp) h

theorem lt_of_first_coordinate_lt {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : eta_100 γ < eta_100 γ') :
    γ < γ' := by
  rw [eq_of_power_series_of_neg_coeff_zero h, eq_of_power_series_of_neg_coeff_zero h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem directional_lt_of_base_lt_3 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData p K F D) {g h : F} (hh : h ≠ 0)
    (hlt : S.wei_121 g < S.wei_121 h) (d : S.Dir) : S.w d g < S.w d h := by
  have hd : S.w d h ≠ 0 := (S.w d).ne_zero_iff.mpr hh
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact lt_of_le_of_ne zero_le' (Ne.symm hd)
  have h0 : S.wei_121 h ≠ 0 := S.wei_121.ne_zero_iff.mpr hh
  have symmetric_shear_conjugation : S.wei_121 g ≠ 0 := S.wei_121.ne_zero_iff.mpr hg
  have hl : eta_100 (S.wei_121 g) < eta_100 (S.wei_121 h) := by
    by_contra H
    rcases (not_lt.mp H).lt_or_eq with H | H
    · exact absurd hlt (not_lt.mpr (lt_of_first_coordinate_lt h0 symmetric_shear_conjugation H).le)
    · exact absurd hlt (by rw [eq_limit_of_normalized_gap h0 symmetric_shear_conjugation H (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1])]; exact lt_irrefl _)
  exact lt_of_first_coordinate_lt ((S.w d).ne_zero_iff.mpr hg) hd
    (by rw [S.size, S.size]; exact hl)

theorem directional_eq_base_1 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData p K F D) {g : F} (hg : g ≠ 0)
    (hle : ∀ d, S.w d g ≤ S.wei_121 g) (d : S.Dir) : S.w d g = S.wei_121 g :=
  directional_family_uniform_bound S (S.wei_121 g) (S.wei_121.ne_zero_iff.mpr hg) (S.sum_compl_eq_zero_1 g) (fun d => S.w d g)
    (fun d => (S.w d).ne_zero_iff.mpr hg) hle (fun d => S.size d g) g hg rfl
    (fun _ => le_rfl) d

theorem dyadic_double_lt_bound {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 < 1)
    {x : F} {b : Γ} (hb : 0 < b) (hx : v x ≤ b) : v (2 * x) < b := by
  rw [map_mul]
  calc v 2 * v x ≤ v 2 * b := mul_le_mul_of_nonneg_left hx zero_le'
    _ < 1 * b := mul_lt_mul_of_pos_right h2 hb
    _ = b := one_mul b

theorem valuation_add_eq_of_quadratic_error {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 < 1)
    {N X Y : F} {e : Γ} (he : 0 < e) (hX : v X = e) (hY : v Y = e) (hXY : v (X - Y) = e)
    (hN : v (N ^ 2 + X * Y) < e ^ 2) (hNe : v N = e) : v (Y + N) = e := by
  have hle : v (Y + N) ≤ e := (Valuation.map_add _ _ _).trans (by rw [hY, hNe, max_self])
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  have h_loc_9699 : v (N - Y) ≤ e := (Valuation.map_sub _ _ _).trans (by rw [hY, hNe, max_self])
  have height_bound_prod : v ((Y + N) * (N - Y)) < e ^ 2 := by
    rw [map_mul, sq]
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hlt h_loc_9699 zero_le' he
  have local_valuation_transfer_of_variable_family : Y * (Y + X) = (N ^ 2 + X * Y) - (Y + N) * (N - Y) := by ring
  have eval2_smul_of_is_homogeneous : v (Y * (Y + X)) < e ^ 2 := by
    rw [local_valuation_transfer_of_variable_family]; exact Valuation.map_sub_lt _ hN height_bound_prod
  have hYX : v (Y + X) < e := by
    by_contra H
    rw [map_mul, hY, sq] at eval2_smul_of_is_homogeneous
    exact absurd eval2_smul_of_is_homogeneous (not_lt.mpr (mul_le_mul_of_nonneg_left (not_lt.mp H) zero_le'))
  have h_loc_23853 : X - Y = (Y + X) - 2 * Y := by ring
  have : v (X - Y) < e := by
    rw [h_loc_23853]; exact Valuation.map_sub_lt _ hYX (dyadic_double_lt_bound v h2 he hY.le)
  rw [hXY] at this
  exact lt_irrefl _ this

theorem difference_products_eq_square {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 < 1)
    {N A C : F} {e : Γ} (hA : v A = e) (hC : v C = e) (hAC : v (A - C) = e)
    (hN : v (N ^ 2 + A * C) < e ^ 2) :
    v N = e ∧ v (N * (N - A)) = e ^ 2 ∧ v (N * (N - C)) = e ^ 2 ∧
      v (N * (N - A) + N * (N - C)) = e ^ 2 ∧ v (N ^ 2 * (N ^ 2 - A * C)) < e ^ 4 := by
  have he : e ≠ 0 := by
    rintro rfl
    simp at hN
  have he0 : 0 < e := lt_of_le_of_ne zero_le' (Ne.symm he)
  have intertwine_transformed_operator : 0 < e ^ 2 := pow_pos he0 2
  have h_loc_13951 : v (A * C) = e ^ 2 := by rw [map_mul, hA, hC, sq]
  have hN2 : v (N ^ 2) = e ^ 2 := by
    have local_valuation_transfer_of_variable_family : N ^ 2 = (N ^ 2 + A * C) - A * C := by ring
    rw [local_valuation_transfer_of_variable_family, Valuation.map_sub_eq_of_lt_right _ (by rw [h_loc_13951]; exact hN), h_loc_13951]
  have hNe : v N = e := square_injective (by rw [← map_pow, hN2])
  have h_le_1955 : v (C + N) = e := valuation_add_eq_of_quadratic_error v h2 he0 hA hC hAC hN hNe
  have hAN : v (A + N) = e := by
    refine valuation_add_eq_of_quadratic_error v h2 he0 hC hA ?_ (by rw [mul_comm]; exact hN) hNe
    rw [Valuation.map_sub_swap]; exact hAC
  have hs1 : v (N * (N - A)) = e ^ 2 := by
    have local_valuation_transfer_of_variable_family : N * (N - A) = (N ^ 2 + A * C) - A * (C + N) := by ring
    have wed_100 : v (A * (C + N)) = e ^ 2 := by rw [map_mul, hA, h_le_1955, sq]
    rw [local_valuation_transfer_of_variable_family, Valuation.map_sub_eq_of_lt_right _ (by rw [wed_100]; exact hN), wed_100]
  have det_eq_weight_two_minor : v (N * (N - C)) = e ^ 2 := by
    have local_valuation_transfer_of_variable_family : N * (N - C) = (N ^ 2 + A * C) - C * (A + N) := by ring
    have wed_100 : v (C * (A + N)) = e ^ 2 := by rw [map_mul, hC, hAN, sq]
    rw [local_valuation_transfer_of_variable_family, Valuation.map_sub_eq_of_lt_right _ (by rw [wed_100]; exact hN), wed_100]
  have ht : v (N * (N - A) + N * (N - C)) = e ^ 2 := by
    have local_valuation_transfer_of_variable_family : N * (N - A) + N * (N - C) = N * ((A - C) + 2 * (N - A)) := by ring
    have h_mem_1609 : v (N - A) ≤ e := (Valuation.map_sub _ _ _).trans (by rw [hA, hNe, max_self])
    rw [local_valuation_transfer_of_variable_family, map_mul, Valuation.map_add_eq_of_lt_left _
      (by rw [hAC]; exact dyadic_double_lt_bound v h2 he0 h_mem_1609), hNe, hAC, sq]
  have eval2_smul_of_is_homogeneous : v (N ^ 2 - A * C) < e ^ 2 := by
    have local_valuation_transfer_of_variable_family : N ^ 2 - A * C = (N ^ 2 + A * C) - 2 * (A * C) := by ring
    rw [local_valuation_transfer_of_variable_family]
    exact Valuation.map_sub_lt _ hN (dyadic_double_lt_bound v h2 intertwine_transformed_operator h_loc_13951.le)
  refine ⟨hNe, hs1, det_eq_weight_two_minor, ht, ?_⟩
  rw [map_mul, hN2, show e ^ 4 = e ^ 2 * e ^ 2 by rw [← pow_add]]
  exact mul_lt_mul_of_pos_left eval2_smul_of_is_homogeneous intertwine_transformed_operator

theorem directional_difference_estimate {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData p K F D) (h2 : S.wei_121 2 < 1) {N A C : F} {e : Γ}
    (hA : S.wei_121 A = e) (hC : S.wei_121 C = e) (hAC : S.wei_121 (A - C) = e)
    (hN : S.wei_121 (N ^ 2 + A * C) < e ^ 2)
    (hS : ∀ d, S.w d (N * (N - A)) ≤ e ^ 2 ∧ S.w d (N * (N - C)) ≤ e ^ 2) (d : S.Dir) :
    S.w d A = e ∧ S.w d C = e ∧ S.w d (A - C) = e := by
  obtain ⟨hNe, h1, h2', ht, eval2_smul_of_is_homogeneous⟩ := difference_products_eq_square S.wei_121 h2 hA hC hAC hN
  have he : e ≠ 0 := by
    rintro rfl
    simp at hN
  have he0 : 0 < e := lt_of_le_of_ne zero_le' (Ne.symm he)
  have lie_103 : N ≠ 0 := S.wei_121.ne_zero_iff.mp (by rw [hNe]; exact he)
  have eva_108 : ∀ {g : F}, S.wei_121 g = e ^ 2 → g ≠ 0 := fun hg =>
    S.wei_121.ne_zero_iff.mp (by rw [hg]; exact pow_ne_zero 2 he)
  have hs1 : ∀ d, S.w d (N * (N - A)) = e ^ 2 := fun d => by
    rw [← h1]; exact directional_eq_base_1 S (eva_108 h1) (fun d => by rw [h1]; exact (hS d).1) d
  have det_eq_weight_two_minor : ∀ d, S.w d (N * (N - C)) = e ^ 2 := fun d => by
    rw [← h2']; exact directional_eq_base_1 S (eva_108 h2') (fun d => by rw [h2']; exact (hS d).2) d
  have hst : ∀ d, S.w d (N * (N - A) + N * (N - C)) = e ^ 2 := fun d => by
    rw [← ht]
    refine directional_eq_base_1 S (eva_108 ht) (fun d => ?_) d
    rw [ht]
    exact (Valuation.map_add _ _ _).trans (by rw [hs1, det_eq_weight_two_minor, max_self])
  have hpr : ∀ d, S.w d (N * (N - A) * (N * (N - C))) = e ^ 4 := fun d => by
    rw [map_mul, hs1, det_eq_weight_two_minor, ← pow_add]
  have h_loc_1758 : ∀ d, S.w d N = e := fun d => by
    have hlt : S.w d (N ^ 2 * (N ^ 2 - A * C)) < S.w d (N * (N - A) * (N * (N - C))) :=
      directional_lt_of_base_lt_3 S (eva_108 h1 |> fun h => mul_ne_zero h (eva_108 h2'))
        (by rw [map_mul S.wei_121 (N * (N - A)), h1, h2', ← pow_add]; exact eval2_smul_of_is_homogeneous) d
    have local_valuation_transfer_of_variable_family : (N * (N - A) + N * (N - C)) * N ^ 2 =
        N * (N - A) * (N * (N - C)) + N ^ 2 * (N ^ 2 - A * C) := by ring
    have wed_100 := congrArg (S.w d) local_valuation_transfer_of_variable_family
    rw [Valuation.map_add_eq_of_lt_left _ hlt, hpr, map_mul, hst,
      show e ^ 4 = e ^ 2 * e ^ 2 by rw [← pow_add]] at wed_100
    exact square_injective (by rw [← map_pow]; exact mul_left_cancel₀ (pow_ne_zero 2 he) wed_100)
  have hq : ∀ d {s : F}, S.w d s ≤ e ^ 2 → S.w d (s * N⁻¹) ≤ e := fun d s hs => by
    rw [map_mul, map_inv₀, h_loc_1758]
    calc S.w d s * e⁻¹ ≤ e ^ 2 * e⁻¹ := mul_le_mul_of_nonneg_right hs zero_le'
      _ = e := by rw [sq, mul_assoc, mul_inv_cancel₀ he, mul_one]
  have h_loc_241 : ∀ d, S.w d A ≤ S.wei_121 A := fun d => by
    have local_valuation_transfer_of_variable_family : A = N - N * (N - A) * N⁻¹ := by field_simp; ring
    rw [hA, local_valuation_transfer_of_variable_family]
    exact (Valuation.map_sub _ _ _).trans (max_le (h_loc_1758 d).le (hq d (hs1 d).le))
  have h_le_5179 : ∀ d, S.w d C ≤ S.wei_121 C := fun d => by
    have local_valuation_transfer_of_variable_family : C = N - N * (N - C) * N⁻¹ := by field_simp; ring
    rw [hC, local_valuation_transfer_of_variable_family]
    exact (Valuation.map_sub _ _ _).trans (max_le (h_loc_1758 d).le (hq d (det_eq_weight_two_minor d).le))
  have h_le_3096 : ∀ d, S.w d (A - C) ≤ S.wei_121 (A - C) := fun d => by
    have local_valuation_transfer_of_variable_family : A - C = (N * (N - C) - N * (N - A)) * N⁻¹ := by field_simp; ring
    rw [hAC, local_valuation_transfer_of_variable_family]
    exact hq d ((Valuation.map_sub _ _ _).trans (by rw [hs1, det_eq_weight_two_minor, max_self]))
  have n0 : ∀ {g : F}, S.wei_121 g = e → g ≠ 0 := fun hg =>
    S.wei_121.ne_zero_iff.mp (by rw [hg]; exact he)
  exact ⟨(directional_eq_base_1 S (n0 hA) h_loc_241 d).trans hA,
    (directional_eq_base_1 S (n0 hC) h_le_5179 d).trans hC,
    (directional_eq_base_1 S (n0 hAC) h_le_3096 d).trans hAC⟩

theorem directional_bound_of_correspondence (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X) (ho : LatticeSpanningWitness D S.wei_121 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.wei_121 a ^ 4)
    (hO : ∀ i j, S.wei_121 (a i - a j) < n746359 S.wei_121 a) (hC : ∀ d q, ¬ e721402 (S.w d) (exi_103 a (algebraMap K F z) q) < 1)
    (hN : S.wei_121 ((m768693 D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (exi_101 D a 1 3 / (a 1 * a 3)) * (exi_101 D a 2 3 / (a 2 * a 3))) < f670928 D S.wei_121 a ^ 2)
    (hF : S.wei_121 (exi_101 D a 1 3 / (a 1 * a 3)) = f670928 D S.wei_121 a ∧ S.wei_121 (exi_101 D a 2 3 / (a 2 * a 3)) = f670928 D S.wei_121 a ∧ S.wei_121 ((exi_101 D a 1 3 / (a 1 * a 3)) - (exi_101 D a 2 3 / (a 2 * a 3))) = f670928 D S.wei_121 a)
    (hS : ∀ d, S.w d ((m768693 D S.δ0 a 0 / a 0 ^ 3) * ((m768693 D S.δ0 a 0 / a 0 ^ 3) - (exi_101 D a 1 3 / (a 1 * a 3)))) ≤ f670928 D S.wei_121 a ^ 2 ∧ S.w d ((m768693 D S.δ0 a 0 / a 0 ^ 3) * ((m768693 D S.δ0 a 0 / a 0 ^ 3) - (exi_101 D a 2 3 / (a 2 * a 3)))) ≤ f670928 D S.wei_121 a ^ 2) :
    ∀ d (f : Fin 3), S.w d (![exi_101 D a 2 3 / (a 2 * a 3), exi_101 D a 1 3 / (a 1 * a 3), exi_101 D a 1 2 / (a 1 * a 2)] f) = f670928 D S.wei_121 a := by
  have h2 : S.wei_121 2 < 1 := by simpa using S.small
  have hm := directional_difference_estimate S h2 hF.1 hF.2.1 hF.2.2 hN hS
  have h12 : exi_101 D a 1 2 / (a 1 * a 2) =
      exi_101 D a 1 3 / (a 1 * a 3) - exi_101 D a 2 3 / (a 2 * a 3) := by
    have := hs.ne 1
    have := hs.ne 2
    have := hs.ne 3
    simp only [exi_101]
    field_simp
    ring
  intro d f
  fin_cases f
  · exact (hm d).2.1
  · exact (hm d).1
  · show S.w d (exi_101 D a 1 2 / (a 1 * a 2)) = _
    rw [h12]
    exact (hm d).2.2

end PermutationProducts

theorem directional_bound_of_correspondence_23 (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X) (ho : LatticeSpanningWitness D S.wei_121 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.wei_121 a ^ 4)
    (hO : ∀ i j, S.wei_121 (a i - a j) < n746359 S.wei_121 a) (hC : ∀ d q, ¬ e721402 (S.w d) (exi_103 a (algebraMap K F z) q) < 1) :
    ∀ d, (∀ q, ¬ measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q)) ∧ X ^ 2 ≤ f670928 D (S.w d) a ^ 4 := by
  have hN := PermutationProducts.directional_bound_of_correspondence_2 lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht ho hA hB hO hC
  have hM := PermutationProducts.directional_bound_of_correspondence_5 lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht ho hA hB hO hC
  have hM2 := PermutationProducts.directional_bound_of_correspondence_4 lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht ho hA hB hO hC hM
  have hF := PermutationProducts.directional_bound_of_correspondence_36 lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht ho hA hB hO hC hN hM hM2
  have hE := PermutationProducts.directional_bound_of_correspondence_37 lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht ho hA hB hO hC hF
  have hS : ∀ d, S.w d ((m768693 D S.δ0 a 0 / a 0 ^ 3) * ((m768693 D S.δ0 a 0 / a 0 ^ 3) - (exi_101 D a 1 3 / (a 1 * a 3)))) ≤ f670928 D S.wei_121 a ^ 2 ∧
      S.w d ((m768693 D S.δ0 a 0 / a 0 ^ 3) * ((m768693 D S.δ0 a 0 / a 0 ^ 3) - (exi_101 D a 2 3 / (a 2 * a 3)))) ≤ f670928 D S.wei_121 a ^ 2 := by
    intro d
    by_cases h : ∃ q, measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q)
    · obtain ⟨⟨i, s⟩, hq⟩ := h
      by_cases hi : i = 2
      · subst hi
        exact PermutationProducts.directional_bound_of_correspondence_26 lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht ho hA hB hO hC hN hM2 hF hE d s hq
      · exact PermutationProducts.directional_bound_of_correspondence_38 lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht ho hA hB hO hC hN hM hF hE d (i, s) hi hq
    · exact PermutationProducts.directional_bound_of_correspondence_35 lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht ho hA hB hO hC d (fun q hq => h ⟨q, hq⟩)
  have hL := PermutationProducts.directional_bound_of_correspondence lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht ho hA hB hO hC hN hF hS
  have hR := top_directional_estimate h_le_3895 D S a z X hz hs ht hB hO hC hL
  exact fun d => ⟨hR d, top_bound_of_small_differences S a _ X ht hB hO hC hR d⟩

theorem directional_value_comparison {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData p K F D) (g : F) (hg : g ≠ 0)
    (hd : ∀ d, S.w d g ≤ S.wei_121 g) :
    ∃ κ : K, S.wei_121 (algebraMap K F κ) = S.wei_121 g ∧ S.wei_121 (g - algebraMap K F κ) < S.wei_121 g := by
  obtain ⟨c, hc⟩ := S.scale g
  have hg0 : S.wei_121 g ≠ 0 := by simpa using hg
  have hC : algebraMap K F c ≠ 0 := by
    intro h
    rw [h, map_zero] at hc
    exact hg0 hc
  have analytic_geometry : S.wei_121 (algebraMap K F c) ≠ 0 := by simpa using hC
  have h_loc_18223 : ∀ d, S.w d (algebraMap K F c) = S.wei_121 (algebraMap K F c) := fun d =>
    eq_limit_of_normalized_gap (by simpa using hC) analytic_geometry (S.size d _) (by rw [S.const d c, S.sum_compl_eq_zero_1])
  have hpos : 0 < S.wei_121 (algebraMap K F c) := zero_lt_iff.mpr analytic_geometry
  obtain ⟨c', hc'⟩ := S.regular (g / algebraMap K F c) fun d => by
    rw [map_div₀, h_loc_18223, ← hc, div_le_one₀ (by rw [hc]; exact hpos)]
    exact hd d
  have h1 : S.wei_121 (g / algebraMap K F c) = 1 := by
    rw [map_div₀, ← hc, div_self hg0]
  have h2 : S.wei_121 (algebraMap K F c') = 1 := by
    have e : algebraMap K F c' =
        g / algebraMap K F c - (g / algebraMap K F c - algebraMap K F c') := by ring
    rw [e, Valuation.map_sub_eq_of_lt_left _ (by rw [h1]; exact hc'), h1]
  refine ⟨c * c', ?_, ?_⟩
  · rw [map_mul, map_mul, h2, mul_one, hc]
  · have e : g - algebraMap K F (c * c') =
        (g / algebraMap K F c - algebraMap K F c') * algebraMap K F c := by
      rw [map_mul]; field_simp
    rw [e, map_mul, hc]
    exact mul_lt_of_lt_one_left hpos hc'

theorem maximal_fourth_difference_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (hN : n746359 S.wei_121 a ≠ 0)
    (hP : S.wei_121 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.wei_121 a ^ 4)
    (hR : S.wei_121 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4)
    (hQ : S.wei_121 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4)
    (hd : ∀ d, S.w d ((a 0 ^ 4 - a 1 ^ 4) / (a 0 ^ 4 - a 2 ^ 4)) ≤ 1) :
    ∃ c : K, S.wei_121 (algebraMap K F c) = 1 ∧ S.wei_121 (algebraMap K F c - 1) = 1 ∧
      S.wei_121 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4 ∧
      S.wei_121 ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) <
        n746359 S.wei_121 a ^ 4 := by
  have polynomial_relations : n746359 S.wei_121 a ^ 4 ≠ 0 := pow_ne_zero _ hN
  have hlo_118 : a 0 ^ 4 - a 2 ^ 4 ≠ 0 := by
    intro h; rw [h, map_zero] at hR; exact polynomial_relations hR.symm
  have hP0 : a 0 ^ 4 - a 1 ^ 4 ≠ 0 := by
    intro h; rw [h, map_zero] at hP; exact polynomial_relations hP.symm
  set g := (a 0 ^ 4 - a 1 ^ 4) / (a 0 ^ 4 - a 2 ^ 4) with h_arg_11927
  have hg1 : S.wei_121 g = 1 := by rw [h_arg_11927, map_div₀, hP, hR, div_self polynomial_relations]
  obtain ⟨κ, hκ, h_loc_9537⟩ := directional_value_comparison S g (div_ne_zero hP0 hlo_118)
    (fun d => by rw [hg1]; exact hd d)
  rw [hg1] at hκ h_loc_9537
  have h_loc_6483 : S.wei_121 (g - 1) = 1 := by
    have e : g - 1 = -(a 1 ^ 4 - a 2 ^ 4) / (a 0 ^ 4 - a 2 ^ 4) := by
      rw [h_arg_11927]; field_simp; ring
    rw [e, map_div₀, Valuation.map_neg, hQ, hR, div_self polynomial_relations]
  refine ⟨κ, hκ, ?_, hR, ?_⟩
  · have e : algebraMap K F κ - 1 = -(g - algebraMap K F κ) + (g - 1) := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [Valuation.map_neg, h_loc_6483]; exact h_loc_9537),
      h_loc_6483]
  · have e : (a 0 ^ 4 - a 1 ^ 4) - algebraMap K F κ * (a 0 ^ 4 - a 2 ^ 4) =
        (g - algebraMap K F κ) * (a 0 ^ 4 - a 2 ^ 4) := by
      rw [h_arg_11927]; field_simp
    rw [e, map_mul, hR]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr polynomial_relations) h_loc_9537

theorem maximal_coordinate_implication {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (hs : Com_101 D a)
    (h : ∀ i j, i ≠ j → S.wei_121 (a i) = n746359 S.wei_121 a → S.wei_121 (a j) = n746359 S.wei_121 a →
      S.wei_121 (exi_101 D a i j / (a i * a j)) = f670928 D S.wei_121 a ∧
      ∀ d, S.w d (exi_101 D a i j / (a i * a j)) ≤ f670928 D S.wei_121 a) :
    ∀ i j, i ≠ j → S.wei_121 (a i) = n746359 S.wei_121 a → S.wei_121 (a j) = n746359 S.wei_121 a → ∃ κ : K,
      S.wei_121 (algebraMap K F κ) = f670928 D S.wei_121 a ∧
      S.wei_121 (exi_101 D a i j / (a i * a j) - algebraMap K F κ) < f670928 D S.wei_121 a := by
  intro i j hij hi hj
  obtain ⟨h0, hd⟩ := h i j hij hi hj
  have eva_108 : exi_101 D a i j / (a i * a j) ≠ 0 :=
    div_ne_zero (hs.mat_109 i j hij) (mul_ne_zero (hs.ne i) (hs.ne j))
  obtain ⟨κ, hκ, h_loc_9537⟩ := directional_value_comparison S _ eva_108 (fun d => by rw [h0]; exact hd d)
  exact ⟨κ, hκ.trans h0, h0 ▸ h_loc_9537⟩

namespace ValuationRestriction_6

theorem height_eq_first_pair_max {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (h : ¬ e721402 w c < 1) : max (w (c 0)) (w (c 1)) = n746359 w c := by
  have hle : max (w (c 0)) (w (c 1)) ≤ n746359 w c :=
    max_le (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0))
      (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 1))
  by_cases h0 : n746359 w c = 0
  · exfalso
    apply h
    simp only [e721402, h0, div_zero]
    exact zero_lt_one
  · refine le_antisymm hle ?_
    have h1 := not_lt.mp h
    unfold e721402 at h1
    exact (one_le_div₀ (zero_lt_iff.mpr h0)).mp h1

theorem quadruple_height_eq_max {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    n746359 w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  simp only [n746359]
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} from by decide]
  simp [Finset.sup_insert, max_assoc]

theorem eighth_root_neg_one_valuation {F : Type} [Field F] (w : Valuation F Γ) (ζ : F)
    (h : ζ ^ 8 = -1) : w ζ = 1 := by
  have h_loc_9582 : w ζ ^ 8 = 1 ^ 8 := by rw [← map_pow, h, Valuation.map_neg, map_one, one_pow]
  exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp h_loc_9582

theorem directional_bound_of_correspondence_16 (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : LatticeSpanningWitness D S.wei_121 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.wei_121 a ^ 4)
    (hO : ¬ ∀ i j, S.wei_121 (a i - a j) < n746359 S.wei_121 a) :
    (∀ i j, i ≠ j → max (S.wei_121 (a i)) (S.wei_121 (a j)) = n746359 S.wei_121 a) ∧
    X = f670928 D S.wei_121 a ^ 2 ∧ wei_130 D S.wei_121 S.δ0 a ≤ f670928 D S.wei_121 a ∧
    ∀ k, val_173 D S.wei_121 S.δ0 (tra_100 k a) ≤ S.wei_121 2 * f670928 D S.wei_121 a ^ 2 := by
  set ζ := algebraMap K F z with hζ
  have hu : S.wei_121 ζ = 1 :=
    eighth_root_neg_one_valuation S.wei_121 ζ (by rw [hζ, ← map_pow, hz, map_neg, map_one])
  have hA' : ¬ ∃ q, e721402 S.wei_121 (exi_103 a ζ q) < 1 := fun ⟨q, hq⟩ => hA q hq
  have hq : ∀ q, max (S.wei_121 (exi_103 a ζ q 0)) (S.wei_121 (exi_103 a ζ q 1)) = n746359 S.wei_121 (exi_103 a ζ q) :=
    fun q => height_eq_first_pair_max S.wei_121 _ (hA q)
  have key : ∀ q, n746359 S.wei_121 a ≤ max (S.wei_121 (exi_103 a ζ q 0)) (S.wei_121 (exi_103 a ζ q 1)) := by
    intro q
    rw [hq q, quadruple_height_eq_max S.wei_121 a, quadruple_height_eq_max S.wei_121 (exi_103 a ζ q)]
    rcases q with ⟨i, s⟩
    simp only [max_le_iff]
    fin_cases i <;> cases s <;> simp [exi_103, max_101, pro_100, exi_116, hu, le_max_iff]
  have hle : ∀ i j, max (S.wei_121 (a i)) (S.wei_121 (a j)) ≤ n746359 S.wei_121 a := fun i j =>
    max_le (Finset.le_sup (f := fun i => S.wei_121 (a i)) (Finset.mem_univ i))
      (Finset.le_sup (f := fun i => S.wei_121 (a i)) (Finset.mem_univ j))
  have shifted_commutator_sandwich_eq_zero : n746359 S.wei_121 a ≤ max (S.wei_121 (a 0)) (S.wei_121 (a 1)) := by
    simpa [exi_103, max_101, pro_100, exi_116, hu] using key (0, false)
  have mul_106 : n746359 S.wei_121 a ≤ max (S.wei_121 (a 2)) (S.wei_121 (a 3)) := by
    simpa [exi_103, max_101, pro_100, exi_116, hu] using key (0, true)
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : n746359 S.wei_121 a ≤ max (S.wei_121 (a 0)) (S.wei_121 (a 2)) := by
    simpa [exi_103, max_101, pro_100, exi_116, hu] using key (1, false)
  have scaled_product_le_scaled_sq : n746359 S.wei_121 a ≤ max (S.wei_121 (a 1)) (S.wei_121 (a 3)) := by
    simpa [exi_103, max_101, pro_100, exi_116, hu] using key (1, true)
  have connected_invariant_open_comparison : n746359 S.wei_121 a ≤ max (S.wei_121 (a 0)) (S.wei_121 (a 3)) := by
    simpa [exi_103, max_101, pro_100, exi_116, hu] using key (2, false)
  have card_orthogonal_set_le : n746359 S.wei_121 a ≤ max (S.wei_121 (a 2)) (S.wei_121 (a 1)) := by
    simpa [exi_103, max_101, pro_100, exi_116, hu] using key (2, true)
  have hX : X = f670928 D S.wei_121 a ^ 2 :=
    (pow_left_inj₀ zero_le zero_le two_ne_zero).mp (by rw [hB, ← pow_mul])
  have hxi : valuation_parameter_1 D S.wei_121 S.δ0 a ζ = max (f670928 D S.wei_121 a) (wei_130 D S.wei_121 S.δ0 a) ^ 4 := by
    unfold valuation_parameter_1
    rw [dite_eq_right ho.1, dite_eq_right hA']
  have hmax : max (f670928 D S.wei_121 a) (wei_130 D S.wei_121 S.δ0 a) = f670928 D S.wei_121 a :=
    (pow_left_inj₀ zero_le zero_le (by norm_num : (4 : ℕ) ≠ 0)).mp (by rw [← hxi, ho.2.1, hB])
  have smo_100 : zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a ζ = dis_105 D S.wei_121 S.δ0 a := by
    unfold zpow_mul_mem_padic_int_iff
    rw [dite_eq_right ho.1, dite_eq_right hA']
  have hjm : wei_130 D S.wei_121 S.δ0 a ≤ f670928 D S.wei_121 a := by
    rw [← hmax]
    exact le_max_right _ _
  have hij : ∀ i j, i ≠ j → n746359 S.wei_121 a ≤ max (S.wei_121 (a i)) (S.wei_121 (a j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | exact shifted_commutator_sandwich_eq_zero | exact mul_106 | exact ad_mul_vec_eq_inclusion_mul_ad_mul_projection | exact scaled_product_le_scaled_sq | exact connected_invariant_open_comparison | exact card_orthogonal_set_le
      | exact shifted_commutator_sandwich_eq_zero.trans_eq (max_comm _ _) | exact mul_106.trans_eq (max_comm _ _)
      | exact ad_mul_vec_eq_inclusion_mul_ad_mul_projection.trans_eq (max_comm _ _) | exact scaled_product_le_scaled_sq.trans_eq (max_comm _ _)
      | exact connected_invariant_open_comparison.trans_eq (max_comm _ _) | exact card_orthogonal_set_le.trans_eq (max_comm _ _)
  refine ⟨fun i j h => le_antisymm (hle i j) (hij i j h), hX, hjm, fun k => ?_⟩
  calc val_173 D S.wei_121 S.δ0 (tra_100 k a) ≤ dis_105 D S.wei_121 S.δ0 a :=
          Finset.le_sup (f := fun k => val_173 D S.wei_121 S.δ0 (tra_100 k a)) (Finset.mem_univ k)
      _ = zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a ζ := smo_100.symm
      _ ≤ S.wei_121 2 * X := ho.2.2
      _ = S.wei_121 2 * f670928 D S.wei_121 a ^ 2 := by rw [hX]

theorem derivation_eighth_sum_relation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (n m h P R q g : F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2))
    (hP : P = b 0 ^ 4 - b 1 ^ 4) (hR : R = b 0 ^ 4 - b 2 ^ 4) (hq : q = exi_101 D b 1 3)
    (hg : g = h + P * R) (hm : b 0 ^ 7 * m = h * q - b 2 ^ 7 * n) :
    b 2 ^ 6 * (n * R + P * (b 2 * q)) ^ 2 =
      2 * (-(b 2 ^ 10 * b 0 ^ 4 * n ^ 2) + b 2 ^ 6 * n * R * P * (b 2 * q) +
        h * q * b 2 ^ 7 * n + P * R * g * q ^ 2 + q ^ 2 * P * b 0 ^ 4 * (P * b 2 ^ 4 - b 0 ^ 8)) -
      q ^ 2 * g ^ 2 + b 0 ^ 8 * b 2 ^ 6 * (n ^ 2 + b 2 * q * (b 1 * exi_101 D b 2 3)) +
      b 0 ^ 14 * (m ^ 2 + b 3 * b 0 * exi_101 D b 3 1 * exi_101 D b 0 1) := by
  have e1 : b 0 ^ 14 * m ^ 2 = (h * q - b 2 ^ 7 * n) ^ 2 := by rw [← hm]; ring
  rw [show b 0 ^ 14 * (m ^ 2 + b 3 * b 0 * exi_101 D b 3 1 * exi_101 D b 0 1) =
    b 0 ^ 14 * m ^ 2 + b 0 ^ 14 * (b 3 * b 0 * exi_101 D b 3 1 * exi_101 D b 0 1) by ring, e1]
  subst hP hR hq hg
  simp only [exi_101]
  linear_combination
    (b 0 ^ 8 * b 1 * (b 1 * D (b 3) - b 3 * D (b 1)) * D (b 3)) * heq -
    (b 0 ^ 8 * b 1 * (b 1 * D (b 3) - b 3 * D (b 1)) * b 3) * hD

theorem wronskian_error_bound {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (n m h : F) (N E : Γ)
    (hb : ∀ i, w (b i) = N) (hq : w (exi_101 D b 1 3) ≤ E * N ^ 2) (hn : w n ≤ E * N ^ 3)
    (h2 : w 2 < 1) (hE : E ≠ 0) (hN : N ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2))
    (hm : b 0 ^ 7 * m = h * exi_101 D b 1 3 - b 2 ^ 7 * n)
    (hR : w (h + (b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2) ≤ w 2 * N ^ 8)
    (h_ne_zero_861 : w (n ^ 2 + b 2 * exi_101 D b 1 3 * (b 1 * exi_101 D b 2 3)) ≤ w 2 * (E ^ 2 * N ^ 6))
    (hA2 : w (m ^ 2 + b 3 * b 0 * exi_101 D b 3 1 * exi_101 D b 0 1) ≤ w 2 * (E ^ 2 * N ^ 6)) :
    w (n * (b 0 ^ 4 - b 2 ^ 4) - (b 0 ^ 4 - b 1 ^ 4) * (b 2 * exi_101 D b 1 3)) < E * N ^ 7 := by
  obtain ⟨P, hP⟩ : ∃ P, P = b 0 ^ 4 - b 1 ^ 4 := ⟨_, rfl⟩
  obtain ⟨R, hR'⟩ : ∃ R, R = b 0 ^ 4 - b 2 ^ 4 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4 := ⟨_, rfl⟩
  obtain ⟨q, hq'⟩ : ∃ q, q = exi_101 D b 1 3 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = h + P * R := ⟨_, rfl⟩
  have local_valuation_transfer_of_variable_family := derivation_eighth_sum_relation D b n m h P R q g heq hD hP hR' hq' hg (by rw [hm, hq'])
  rw [← hP, ← hR', ← hq']
  rw [← he] at hR
  rw [← hq'] at hq h_ne_zero_861
  have h_le_4976 : w 2 ≤ 1 := h2.le
  have h4 : ∀ i, w (b i ^ 4) = N ^ 4 := fun i => by rw [map_pow, hb]
  have hPb : w P ≤ N ^ 4 := by rw [hP]; exact Valuation.map_sub_le _ (h4 0).le (h4 1).le
  have hRb : w R ≤ N ^ 4 := by rw [hR']; exact Valuation.map_sub_le _ (h4 0).le (h4 2).le
  have hPR : w (P * R) ≤ N ^ 8 := by
    rw [map_mul]
    calc w P * w R ≤ N ^ 4 * N ^ 4 := mul_le_mul' hPb hRb
      _ = N ^ 8 := by rw [← pow_add]
  have hI1 : e ^ 2 = 2 * (P * R + e * b 3 ^ 4) := by
    rw [he, hP, hR']; linear_combination (-1 : F) * heq
  have hee : w e ^ 2 = w 2 * w (P * R + e * b 3 ^ 4) := by rw [← map_pow, hI1, map_mul]
  have h_lt_1240 : w e ≤ N ^ 4 := by
    by_contra hlt
    rw [not_le] at hlt
    have hpos : 0 < w e := lt_of_le_of_lt zero_le' hlt
    have h1 : w (P * R + e * b 3 ^ 4) ≤ w e * N ^ 4 := by
      apply Valuation.map_add_le
      · calc w (P * R) ≤ N ^ 8 := hPR
          _ = N ^ 4 * N ^ 4 := by rw [← pow_add]
          _ ≤ w e * N ^ 4 := mul_le_mul' hlt.le le_rfl
      · rw [map_mul, h4]
    have h3 : w e * w e ≤ (w 2 * N ^ 4) * w e := by
      calc w e * w e = w e ^ 2 := by rw [sq]
        _ = w 2 * w (P * R + e * b 3 ^ 4) := hee
        _ ≤ w 2 * (w e * N ^ 4) := mul_le_mul' le_rfl h1
        _ = (w 2 * N ^ 4) * w e := by rw [mul_comm (w e), mul_assoc]
    have h5 : w e ≤ w 2 * N ^ 4 := le_of_mul_le_mul_right h3 hpos
    have abv_100 : w 2 * N ^ 4 < N ^ 4 :=
      mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ hN)) h2
    exact absurd (lt_of_le_of_lt h5 abv_100) (not_lt.mpr hlt.le)
  have intertwine_transformed_operator : w e ^ 2 ≤ w 2 * N ^ 8 := by
    rw [hee]
    refine mul_le_mul' le_rfl (Valuation.map_add_le _ hPR ?_)
    rw [map_mul, h4]
    calc w e * N ^ 4 ≤ N ^ 4 * N ^ 4 := mul_le_mul' h_lt_1240 le_rfl
      _ = N ^ 8 := by rw [← pow_add]
  have h_loc_5036 : g = (h + e ^ 2 / 2) - e * b 3 ^ 4 := by
    rw [hg, hI1]; ring
  have h_le_3194 : w g ≤ N ^ 8 := by
    rw [h_loc_5036]
    refine Valuation.map_sub_le _ (le_trans hR ?_) ?_
    · calc w 2 * N ^ 8 ≤ 1 * N ^ 8 := mul_le_mul' h_le_4976 le_rfl
        _ = N ^ 8 := one_mul _
    · rw [map_mul, h4]
      calc w e * N ^ 4 ≤ N ^ 4 * N ^ 4 := mul_le_mul' h_lt_1240 le_rfl
        _ = N ^ 8 := by rw [← pow_add]
  have hg2 : w g ^ 2 ≤ w 2 * N ^ 16 := by
    have hle : w g ≤ max (w (h + e ^ 2 / 2)) (w (e * b 3 ^ 4)) := by
      rw [h_loc_5036]; exact Valuation.map_sub _ _ _
    rcases le_total (w (h + e ^ 2 / 2)) (w (e * b 3 ^ 4)) with hab | hab
    · rw [max_eq_right hab, map_mul, h4] at hle
      calc w g ^ 2 ≤ (w e * N ^ 4) ^ 2 := pow_le_pow_left' hle 2
        _ = w e ^ 2 * N ^ 8 := by rw [mul_pow, ← pow_mul]
        _ ≤ (w 2 * N ^ 8) * N ^ 8 := mul_le_mul' intertwine_transformed_operator le_rfl
        _ = w 2 * N ^ 16 := by rw [mul_assoc, ← pow_add]
    · rw [max_eq_left hab] at hle
      calc w g ^ 2 ≤ (w 2 * N ^ 8) ^ 2 := pow_le_pow_left' (le_trans hle hR) 2
        _ = w 2 * (w 2 * N ^ 16) := by
          rw [mul_pow, sq, mul_assoc, ← pow_mul]
        _ ≤ 1 * (w 2 * N ^ 16) := mul_le_mul' h_le_4976 le_rfl
        _ = w 2 * N ^ 16 := one_mul _
  have h_le_4607 : w h ≤ N ^ 8 := by
    have : h = g - P * R := by rw [hg]; ring
    rw [this]; exact Valuation.map_sub_le _ h_le_3194 hPR
  have hB : ∀ y : F, w y ≤ E ^ 2 * N ^ 20 → w (2 * y) ≤ w 2 * (E ^ 2 * N ^ 20) :=
    fun y hy => by rw [map_mul]; exact mul_le_mul' le_rfl hy
  have t1 : w (b 2 ^ 10 * b 0 ^ 4 * n ^ 2) ≤ E ^ 2 * N ^ 20 := by
    simp only [map_mul, map_pow, hb]
    calc N ^ 10 * N ^ 4 * w n ^ 2 ≤ N ^ 10 * N ^ 4 * (E * N ^ 3) ^ 2 :=
          mul_le_mul' le_rfl (pow_le_pow_left' hn 2)
      _ = E ^ 2 * N ^ 20 := by simp only [pow_succ, pow_zero, one_mul, mul_pow]; ac_rfl
  have t2 : w (b 2 ^ 6 * n * R * P * (b 2 * q)) ≤ E ^ 2 * N ^ 20 := by
    simp only [map_mul, map_pow, hb]
    calc N ^ 6 * w n * w R * w P * (N * w q) ≤
          N ^ 6 * (E * N ^ 3) * N ^ 4 * N ^ 4 * (N * (E * N ^ 2)) := by
          gcongr
      _ = E ^ 2 * N ^ 20 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have matrix_submodule_bound_combined : w (h * q * b 2 ^ 7 * n) ≤ E ^ 2 * N ^ 20 := by
    simp only [map_mul, map_pow, hb]
    calc w h * w q * N ^ 7 * w n ≤ N ^ 8 * (E * N ^ 2) * N ^ 7 * (E * N ^ 3) := by
          gcongr
      _ = E ^ 2 * N ^ 20 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have integral_base_of_positive_level : w (P * R * g * q ^ 2) ≤ E ^ 2 * N ^ 20 := by
    simp only [map_mul, map_pow]
    calc w P * w R * w g * w q ^ 2 ≤ N ^ 4 * N ^ 4 * N ^ 8 * (E * N ^ 2) ^ 2 := by
          gcongr
      _ = E ^ 2 * N ^ 20 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hle_109 : w (P * b 2 ^ 4 - b 0 ^ 8) ≤ N ^ 8 := by
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [map_mul, h4]
      calc w P * N ^ 4 ≤ N ^ 4 * N ^ 4 := mul_le_mul' hPb le_rfl
        _ = N ^ 8 := by rw [← pow_add]
    · rw [map_pow, hb]
  have valuation_of_lie_reduction_1 : w (q ^ 2 * P * b 0 ^ 4 * (P * b 2 ^ 4 - b 0 ^ 8)) ≤ E ^ 2 * N ^ 20 := by
    rw [map_mul, map_mul, map_mul, map_pow, h4]
    calc w q ^ 2 * w P * N ^ 4 * w (P * b 2 ^ 4 - b 0 ^ 8) ≤
          (E * N ^ 2) ^ 2 * N ^ 4 * N ^ 4 * N ^ 8 := by
          gcongr
      _ = E ^ 2 * N ^ 20 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have rin_100 := hB _ (Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
    (Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact t1) t2) matrix_submodule_bound_combined) integral_base_of_positive_level) valuation_of_lie_reduction_1)
  have residue_parameter_endomorphism : w (q ^ 2 * g ^ 2) ≤ w 2 * (E ^ 2 * N ^ 20) := by
    simp only [map_mul, map_pow]
    calc w q ^ 2 * w g ^ 2 ≤ (E * N ^ 2) ^ 2 * (w 2 * N ^ 16) :=
          mul_le_mul' (pow_le_pow_left' hq 2) hg2
      _ = w 2 * (E ^ 2 * N ^ 20) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have h_le_1935 : w (b 0 ^ 8 * b 2 ^ 6 * (n ^ 2 + b 2 * q * (b 1 * exi_101 D b 2 3))) ≤
      w 2 * (E ^ 2 * N ^ 20) := by
    rw [map_mul, map_mul, map_pow, map_pow, hb, hb]
    calc N ^ 8 * N ^ 6 * w (n ^ 2 + b 2 * q * (b 1 * exi_101 D b 2 3)) ≤
          N ^ 8 * N ^ 6 * (w 2 * (E ^ 2 * N ^ 6)) := mul_le_mul' le_rfl h_ne_zero_861
      _ = w 2 * (E ^ 2 * N ^ 20) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have h_le_8176 : w (b 0 ^ 14 * (m ^ 2 + b 3 * b 0 * exi_101 D b 3 1 * exi_101 D b 0 1)) ≤
      w 2 * (E ^ 2 * N ^ 20) := by
    rw [map_mul, map_pow, hb]
    calc N ^ 14 * w (m ^ 2 + b 3 * b 0 * exi_101 D b 3 1 * exi_101 D b 0 1) ≤
          N ^ 14 * (w 2 * (E ^ 2 * N ^ 6)) := mul_le_mul' le_rfl hA2
      _ = w 2 * (E ^ 2 * N ^ 20) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have szp_100 : w (b 2 ^ 6 * (n * R + P * (b 2 * q)) ^ 2) ≤ w 2 * (E ^ 2 * N ^ 20) := by
    rw [local_valuation_transfer_of_variable_family]
    exact Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_sub_le _ rin_100 residue_parameter_endomorphism) h_le_1935) h_le_8176
  have hT : w (n * R + P * (b 2 * q)) ^ 2 ≤ w 2 * (E ^ 2 * N ^ 14) := by
    rw [map_mul, map_pow, map_pow, hb] at szp_100
    have abv_100 : N ^ 6 * w (n * R + P * (b 2 * q)) ^ 2 ≤ N ^ 6 * (w 2 * (E ^ 2 * N ^ 14)) := by
      calc _ ≤ w 2 * (E ^ 2 * N ^ 20) := szp_100
        _ = N ^ 6 * (w 2 * (E ^ 2 * N ^ 14)) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    exact le_of_mul_le_mul_left abv_100 (zero_lt_iff.mpr (pow_ne_zero _ hN))
  have h_loc_24386 : E * N ^ 7 ≠ 0 := mul_ne_zero hE (pow_ne_zero _ hN)
  have hT' : w (n * R + P * (b 2 * q)) < E * N ^ 7 := by
    refine lt_of_pow_lt_pow_left₀ 2 zero_le' (lt_of_le_of_lt hT ?_)
    have eva_108 : E ^ 2 * N ^ 14 ≠ 0 := by
      rw [show E ^ 2 * N ^ 14 = (E * N ^ 7) ^ 2 by rw [mul_pow, ← pow_mul]]
      exact pow_ne_zero _ h_loc_24386
    calc w 2 * (E ^ 2 * N ^ 14) < E ^ 2 * N ^ 14 :=
          mul_lt_of_lt_one_left (zero_lt_iff.mpr eva_108) h2
      _ = (E * N ^ 7) ^ 2 := by rw [mul_pow, ← pow_mul]
  have h_le_2847 : w (2 * (P * (b 2 * q))) < E * N ^ 7 := by
    simp only [map_mul]
    rw [hb]
    calc w 2 * (w P * (N * w q)) ≤ w 2 * (N ^ 4 * (N * (E * N ^ 2))) := by gcongr
      _ = w 2 * (E * N ^ 7) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < E * N ^ 7 := mul_lt_of_lt_one_left (zero_lt_iff.mpr h_loc_24386) h2
  have hsplit : n * R - P * (b 2 * q) = (n * R + P * (b 2 * q)) - 2 * (P * (b 2 * q)) := by ring
  rw [hsplit]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hT' h_le_2847)

theorem seventh_pow_derivation_sum_eq {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
  have h1 := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h1
  have h_loc_9582 : (8 : F) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h_loc_9582
  norm_num at h1
  linear_combination h1

theorem minor_zero_wronskian_expand {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) :
    row_100 D b (δ ∘ b) 0 =
      δ (b 1) * exi_101 D b 2 3 - δ (b 2) * exi_101 D b 1 3 + δ (b 3) * exi_101 D b 1 2 := by
  simp only [row_100, exi_101, Matrix.det_fin_three, Matrix.of_apply]
  simp [Fin.succAbove, Function.comp]
  ring

theorem minor_one_wronskian_expand {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) :
    row_100 D b (δ ∘ b) 2 =
      δ (b 0) * exi_101 D b 1 3 - δ (b 1) * exi_101 D b 0 3 + δ (b 3) * exi_101 D b 0 1 := by
  simp only [row_100, exi_101, Matrix.det_fin_three, Matrix.of_apply]
  simp [Fin.succAbove, Function.comp]
  ring

theorem transformed_minor_eq_opposite_minor {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) :
    m768693 D δ (exi_116 b) 0 = m768693 D δ b 2 := by
  have e : row_100 D (exi_116 b) (δ ∘ exi_116 b) 0 = row_100 D b (δ ∘ b) 2 := by
    simp only [row_100, exi_116, Matrix.det_fin_three, Matrix.of_apply]
    simp [Fin.succAbove, Function.comp]
    ring
  show 4 * row_100 D (exi_116 b) (δ ∘ exi_116 b) 0 = 4 * row_100 D b (δ ∘ b) 2
  rw [e]

theorem eighth_relation_derivation_balance {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2)) :
    b 0 ^ 7 * m768693 D δ b 2 = 4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) -
      b 2 ^ 7 * δ (b 2)) * exi_101 D b 1 3 - b 2 ^ 7 * m768693 D δ b 0 := by
  show b 0 ^ 7 * (4 * row_100 D b (δ ∘ b) 2) = _ - b 2 ^ 7 * (4 * row_100 D b (δ ∘ b) 0)
  rw [minor_zero_wronskian_expand, minor_one_wronskian_expand]
  simp only [exi_101]
  linear_combination (-4 * δ (b 1) * D (b 3) + 4 * δ (b 3) * D (b 1)) * heq +
    (4 * δ (b 1) * b 3 - 4 * δ (b 3) * b 1) * hD

theorem transform_minor_zero_eq_up_to_sign {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (k : Fin 4) :
    ∃ j, m768693 D δ (tra_100 k a) 0 = m768693 D δ a j ∨ m768693 D δ (tra_100 k a) 0 = -m768693 D δ a j := by
  fin_cases k
  · exact ⟨0, Or.inl rfl⟩
  · refine ⟨1, Or.inr ?_⟩
    have e : row_100 D (tra_100 1 a) (δ ∘ tra_100 1 a) 0 = -row_100 D a (δ ∘ a) 1 := by
      simp only [row_100, tra_100, Matrix.det_fin_three, Matrix.of_apply]
      simp [Fin.succAbove, Function.comp]
      ring
    show 4 * row_100 D (tra_100 1 a) (δ ∘ tra_100 1 a) 0 = -(4 * row_100 D a (δ ∘ a) 1)
    rw [e]; ring
  · exact ⟨2, Or.inl (transformed_minor_eq_opposite_minor D δ a)⟩
  · refine ⟨3, Or.inr ?_⟩
    have e : row_100 D (tra_100 3 a) (δ ∘ tra_100 3 a) 0 = -row_100 D a (δ ∘ a) 3 := by
      simp only [row_100, tra_100, Matrix.det_fin_three, Matrix.of_apply]
      simp [Fin.succAbove, Function.comp]
      ring
    show 4 * row_100 D (tra_100 3 a) (δ ∘ tra_100 3 a) 0 = -(4 * row_100 D a (δ ∘ a) 3)
    rw [e]; ring

theorem minor_bound_of_height_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (N E : Γ)
    (hN : N ≠ 0) (analytic_polynomial_condition_of_special_linear : w (b 0) = N) (hnA : n746359 w b = N) (h : val_173 D w δ b ≤ w 2 * E ^ 2) :
    w (m768693 D δ b 0 ^ 2 + b 1 * b 2 * exi_101 D b 1 3 * exi_101 D b 2 3) ≤ w 2 * (E ^ 2 * N ^ 6) := by
  rw [val_173, if_pos (by rw [hnA, analytic_polynomial_condition_of_special_linear]), hnA, gro_100, map_div₀, map_pow, analytic_polynomial_condition_of_special_linear] at h
  have polynomial_data_11 : N ^ 7 ≠ 0 := pow_ne_zero _ hN
  have h_loc_14860 : N ^ 7 = N * N ^ 6 := by rw [← pow_succ']
  have key : N * (w (m768693 D δ b 0 ^ 2 + b 1 * b 2 * exi_101 D b 1 3 * exi_101 D b 2 3) / N ^ 7) * N ^ 6 =
      w (m768693 D δ b 0 ^ 2 + b 1 * b 2 * exi_101 D b 1 3 * exi_101 D b 2 3) := by
    rw [mul_comm N, mul_assoc, ← h_loc_14860, div_mul_cancel₀ _ polynomial_data_11]
  rw [← key, ← mul_assoc]
  exact mul_le_mul' h le_rfl

theorem directional_quadruple_bound (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : LatticeSpanningWitness D S.wei_121 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.wei_121 a ^ 4)
    (hO : ¬ ∀ i j, S.wei_121 (a i - a j) < n746359 S.wei_121 a)
    (h_loc_7251 : ∀ i j, i ≠ j → max (S.wei_121 (a i)) (S.wei_121 (a j)) = n746359 S.wei_121 a)
    (hX : X = f670928 D S.wei_121 a ^ 2) (hjm : wei_130 D S.wei_121 S.δ0 a ≤ f670928 D S.wei_121 a)
    (h_loc_6260 : ∀ k, val_173 D S.wei_121 S.δ0 (tra_100 k a) ≤ S.wei_121 2 * f670928 D S.wei_121 a ^ 2)
    (szp_100 : ∀ i, S.wei_121 (a i) = n746359 S.wei_121 a) :
    ∀ k, S.wei_121 (m768693 D S.δ0 (tra_100 k a) 0 ^ 2 +
      (tra_100 k a 2 * exi_101 D (tra_100 k a) 1 3) * (tra_100 k a 1 * exi_101 D (tra_100 k a) 2 3)) <
        f670928 D S.wei_121 a ^ 2 * n746359 S.wei_121 a ^ 6 ∧
    S.wei_121 (m768693 D S.δ0 (tra_100 k a) 0 * (tra_100 k a 0 ^ 4 - tra_100 k a 2 ^ 4) -
      (tra_100 k a 0 ^ 4 - tra_100 k a 1 ^ 4) * (tra_100 k a 2 * exi_101 D (tra_100 k a) 1 3)) <
        f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 7 := by
  intro k
  have hCF : CharZero F := ⟨fun x y hxy => by
    have h' : algebraMap K F (x : K) = algebraMap K F (y : K) := by simpa using hxy
    exact Nat.cast_injective ((algebraMap K F).injective h')⟩
  have lie_103 : n746359 S.wei_121 a ≠ 0 := by
    rw [← szp_100 0]; exact (Valuation.ne_zero_iff _).mpr (hs.ne 0)
  have exists_compatible_local_transform : ∀ k i, ∃ j, tra_100 k a i = a j := by
    intro k i
    fin_cases k <;> fin_cases i
    all_goals
      first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
  have h_loc_21313 : ∀ k i, S.wei_121 (tra_100 k a i) = n746359 S.wei_121 a := fun k i => by
    obtain ⟨j, hj⟩ := exists_compatible_local_transform k i; rw [hj, szp_100]
  have h_loc_5223 : ∀ k, n746359 S.wei_121 (tra_100 k a) = n746359 S.wei_121 a := by
    intro k
    show Finset.univ.sup (fun i => S.wei_121 (tra_100 k a i)) = _
    rw [show (fun i => S.wei_121 (tra_100 k a i)) = fun _ => n746359 S.wei_121 a from funext (h_loc_21313 k)]
    exact Finset.sup_const Finset.univ_nonempty _
  have hsup : (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D a q.1 q.2)) =
      f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 2 := by
    rw [f670928, div_mul_cancel₀ _ (pow_ne_zero _ lie_103)]
  have mat_106 : ∀ i j, S.wei_121 (exi_101 D a i j) ≤ f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 2 := fun i j => by
    rw [← hsup]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have h_loc_1940 : f670928 D S.wei_121 a ≠ 0 := by
    intro h0
    have h1 := mat_106 0 1
    rw [h0, zero_mul, le_zero_iff, Valuation.zero_iff] at h1
    exact hs.mat_109 0 1 (by decide) h1
  have hmi : ∀ j, S.wei_121 (m768693 D S.δ0 a j) ≤ f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 3 := fun j => by
    have h1 : exi_136 D S.wei_121 S.δ0 a j ≤ f670928 D S.wei_121 a :=
      le_trans (Finset.le_sup (f := exi_136 D S.wei_121 S.δ0 a) (Finset.mem_univ j)) hjm
    have h2 : S.wei_121 (m768693 D S.δ0 a j) = exi_136 D S.wei_121 S.δ0 a j * n746359 S.wei_121 a ^ 3 := by
      rw [exi_136, div_mul_cancel₀ _ (pow_ne_zero _ lie_103)]
    rw [h2]; exact mul_le_mul' h1 le_rfl
  have h_loc_3674 : ∀ k, tra_100 k a 0 ^ 8 + tra_100 k a 3 ^ 8 = tra_100 k a 1 ^ 8 + tra_100 k a 2 ^ 8 := by
    intro k
    have e := hs.eq
    fin_cases k
    · exact e
    · show a 1 ^ 8 + a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8
      linear_combination (-1 : F) * e
    · show a 2 ^ 8 + a 1 ^ 8 = a 3 ^ 8 + a 0 ^ 8
      linear_combination (-1 : F) * e
    · show a 3 ^ 8 + a 0 ^ 8 = a 2 ^ 8 + a 1 ^ 8
      linear_combination e
  have h_loc_13543 : ∀ k, ∃ k', tra_100 k' a = exi_116 (tra_100 k a) := by
    intro k
    fin_cases k
    · exact ⟨2, by funext i; fin_cases i <;> rfl⟩
    · exact ⟨3, by funext i; fin_cases i <;> rfl⟩
    · exact ⟨0, by funext i; fin_cases i <;> rfl⟩
    · exact ⟨1, by funext i; fin_cases i <;> rfl⟩
  have h2 : S.wei_121 2 < 1 := by simpa using S.small
  obtain ⟨k', hk'⟩ := h_loc_13543 k
  have h_ne_zero_861 := minor_bound_of_height_estimate D S.wei_121 S.δ0 (tra_100 k a) _ _ lie_103 (h_loc_21313 k 0) (h_loc_5223 k) (h_loc_6260 k)
  have hA2 := minor_bound_of_height_estimate D S.wei_121 S.δ0 (exi_116 (tra_100 k a)) _ _ lie_103
    (by rw [← hk']; exact h_loc_21313 k' 0) (by rw [← hk']; exact h_loc_5223 k')
    (by rw [← hk']; exact h_loc_6260 k')
  rw [transformed_minor_eq_opposite_minor] at hA2
  have h_loc_11441 : S.wei_121 (m768693 D S.δ0 (tra_100 k a) 2 ^ 2 + tra_100 k a 3 * tra_100 k a 0 *
      exi_101 D (tra_100 k a) 3 1 * exi_101 D (tra_100 k a) 0 1) ≤
      S.wei_121 2 * (f670928 D S.wei_121 a ^ 2 * n746359 S.wei_121 a ^ 6) := hA2
  have h_loc_19417 : S.wei_121 (m768693 D S.δ0 (tra_100 k a) 0 ^ 2 +
      tra_100 k a 2 * exi_101 D (tra_100 k a) 1 3 * (tra_100 k a 1 * exi_101 D (tra_100 k a) 2 3)) ≤
      S.wei_121 2 * (f670928 D S.wei_121 a ^ 2 * n746359 S.wei_121 a ^ 6) := by
    rw [show m768693 D S.δ0 (tra_100 k a) 0 ^ 2 +
      tra_100 k a 2 * exi_101 D (tra_100 k a) 1 3 * (tra_100 k a 1 * exi_101 D (tra_100 k a) 2 3) =
      m768693 D S.δ0 (tra_100 k a) 0 ^ 2 + tra_100 k a 1 * tra_100 k a 2 * exi_101 D (tra_100 k a) 1 3 *
        exi_101 D (tra_100 k a) 2 3 by ring]
    exact h_ne_zero_861
  have hq : S.wei_121 (exi_101 D (tra_100 k a) 1 3) ≤ f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 2 := by
    obtain ⟨j, hj⟩ := exists_compatible_local_transform k 1
    obtain ⟨j', hj'⟩ := exists_compatible_local_transform k 3
    rw [show exi_101 D (tra_100 k a) 1 3 = exi_101 D a j j' by simp only [exi_101, hj, hj']]
    exact mat_106 j j'
  have hn : S.wei_121 (m768693 D S.δ0 (tra_100 k a) 0) ≤ f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 3 := by
    obtain ⟨j, hj | hj⟩ := transform_minor_zero_eq_up_to_sign D S.δ0 a k
    · rw [hj]; exact hmi j
    · rw [hj, Valuation.map_neg]; exact hmi j
  have hR := (lattice_period_condition_holds K F S.wei_121 S.δ0 h2 S.mul_vec_projection).1 (tra_100 k a) (h_loc_3674 k)
  rw [h_loc_5223 k] at hR
  have hD := seventh_pow_derivation_sum_eq D (tra_100 k a) (h_loc_3674 k)
  refine ⟨?_, ?_⟩
  · exact lt_of_le_of_lt h_loc_19417 (mul_lt_of_lt_one_left (zero_lt_iff.mpr
      (mul_ne_zero (pow_ne_zero 2 h_loc_1940) (pow_ne_zero 6 lie_103))) h2)
  · exact wronskian_error_bound D S.wei_121 (tra_100 k a) _ _ _ _ _ (h_loc_21313 k) hq hn h2 h_loc_1940 lie_103
      (h_loc_3674 k) hD (eighth_relation_derivation_balance D S.δ0 (tra_100 k a) (h_loc_3674 k) hD) hR h_loc_19417 h_loc_11441

theorem normalized_eighth_relation_identity {k : Type} [Field k] (h2 : (2 : k) = 0)
    (x1 deformed_anticommutator cubic_parameter_bound h_loc_4187 h_lt_221 h_le_7086 h_le_1145 u v : k) (hx1 : x1 ≠ 0) (hx2 : deformed_anticommutator ≠ 0)
    (heq : 1 + cubic_parameter_bound ^ 8 - x1 ^ 8 - deformed_anticommutator ^ 8 = 0)
    (height_bihomogeneous_le : h_lt_221 - (x1 ^ 7 * h_le_7086 + deformed_anticommutator ^ 7 * h_le_1145) = 0)
    (h_loc_1503 : h_le_1145 - deformed_anticommutator * h_lt_221 + cubic_parameter_bound * h_loc_4187 = 0)
    (number_field_polynomial_4 : u ^ 2 + deformed_anticommutator * h_le_7086 * (x1 * h_le_1145) = 0)
    (double_block_equiv_1 : u * (1 - deformed_anticommutator ^ 4) - (1 - x1 ^ 4) * (deformed_anticommutator * h_le_7086) = 0)
    (h_loc_3845 : v ^ 2 + cubic_parameter_bound * h_loc_4187 * -h_le_1145 = 0)
    (h_loc_16918 : v * (x1 ^ 4 - cubic_parameter_bound ^ 4) - (x1 ^ 4 - 1) * (cubic_parameter_bound * h_loc_4187) = 0) :
    u * (1 - x1 ^ 4) - (1 - deformed_anticommutator ^ 4) * (x1 * h_le_1145) = 0 := by
  by_cases hq : h_le_7086 = 0
  · subst hq
    have hu : u = 0 := by
      have h : u ^ 2 = 0 := by linear_combination number_field_polynomial_4
      exact (pow_eq_zero_iff two_ne_zero).mp h
    have hA : cubic_parameter_bound * h_loc_4187 = (deformed_anticommutator ^ 8 - 1) * h_le_1145 := by linear_combination h_loc_1503 + deformed_anticommutator * height_bihomogeneous_le
    have hB : v = h_le_1145 * (1 - deformed_anticommutator ^ 4) := by
      have h : (v - h_le_1145 * (1 - deformed_anticommutator ^ 4)) ^ 2 = 0 := by
        linear_combination h_loc_3845 + h_le_1145 * hA + h_le_1145 * (deformed_anticommutator ^ 4 - 1) * (h_le_1145 * deformed_anticommutator ^ 4 + v) * h2
      linear_combination (pow_eq_zero_iff two_ne_zero).mp h
    have hC : x1 ^ 4 - cubic_parameter_bound ^ 4 = 1 - deformed_anticommutator ^ 4 := by
      have h : (x1 ^ 4 - cubic_parameter_bound ^ 4 - (1 - deformed_anticommutator ^ 4)) ^ 2 = 0 := by
        linear_combination -heq + (x1 ^ 4 * deformed_anticommutator ^ 4 - x1 ^ 4 * cubic_parameter_bound ^ 4 - x1 ^ 4 - deformed_anticommutator ^ 4 * cubic_parameter_bound ^ 4
          - deformed_anticommutator ^ 4 + cubic_parameter_bound ^ 8 + cubic_parameter_bound ^ 4 + 1) * h2
      linear_combination (pow_eq_zero_iff two_ne_zero).mp h
    have hD : x1 ^ 4 * (h_le_1145 * (1 - deformed_anticommutator ^ 4) ^ 2) = 0 := by
      linear_combination -(h_loc_16918 - v * hC - (1 - deformed_anticommutator ^ 4) * hB + (x1 ^ 4 - 1) * hA)
        - h_le_1145 * (x1 ^ 4 - deformed_anticommutator ^ 4) * (deformed_anticommutator ^ 4 - 1) * h2
    have hE : h_le_1145 * (1 - deformed_anticommutator ^ 4) = 0 := by
      have h3 : h_le_1145 * (1 - deformed_anticommutator ^ 4) ^ 2 = 0 := (mul_eq_zero.mp hD).resolve_left (pow_ne_zero _ hx1)
      have h4 : (h_le_1145 * (1 - deformed_anticommutator ^ 4)) ^ 2 = 0 := by linear_combination h_le_1145 * h3
      exact (pow_eq_zero_iff two_ne_zero).mp h4
    linear_combination (1 - x1 ^ 4) * hu - x1 * hE
  · have h : deformed_anticommutator * h_le_7086 * (u * (1 - x1 ^ 4) - (1 - deformed_anticommutator ^ 4) * (x1 * h_le_1145)) = 0 := by
      linear_combination u * double_block_equiv_1 - (1 - deformed_anticommutator ^ 4) * number_field_polynomial_4 - h_le_7086 * u * deformed_anticommutator * (x1 ^ 4 - 1) * h2
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hx2 hq)

theorem residue_eq_zero_iff_valuation_lt_one_2 {F : Type} [Field F] (w : Valuation F Γ) (y : w.valuationSubring) :
    IsLocalRing.residue w.valuationSubring y = 0 ↔ w (y : F) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  exact (Valuation.isEquiv_valuation_valuationSubring w).lt_one_iff_lt_one.symm

theorem residue_ne_zero_of_valuation_one {F : Type} [Field F] (w : Valuation F Γ) (y : w.valuationSubring)
    (h : w (y : F) = 1) : IsLocalRing.residue w.valuationSubring y ≠ 0 := by
  rw [IsLocalRing.residue_ne_zero_iff_isUnit, ValuationSubring.valuation_eq_one_iff]
  exact (Valuation.isEquiv_valuation_valuationSubring w).eq_one_iff_eq_one.1 h

theorem exists_valuation_subring_lift_2 {F : Type} [Field F] (w : Valuation F Γ) (x : F) (h : w x ≤ 1) :
    ∃ y : w.valuationSubring, (y : F) = x :=
  ⟨⟨x, (Valuation.mem_valuationSubring_iff w x).2 h⟩, rfl⟩

theorem valuation_eq_of_small_perturbation {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    (x0 x1 deformed_anticommutator cubic_parameter_bound h_le_2707 translated_term_eq_add_sub h_loc_5370 h_le_8510 m0 m1 e : F) (hx0 : x0 ≠ 0) (he : e ≠ 0)
    (hx1 : w x1 = w x0) (hx2 : w deformed_anticommutator = w x0) (hx3 : w cubic_parameter_bound = w x0)
    (h_arg_1007 : w h_le_2707 ≤ w e) (h_arg_1908 : w translated_term_eq_add_sub ≤ w e) (h_le_6195 : w h_loc_5370 ≤ w e) (h_loc_6044 : w h_le_8510 ≤ w e)
    (heq : x0 ^ 8 + cubic_parameter_bound ^ 8 = x1 ^ 8 + deformed_anticommutator ^ 8)
    (height_bihomogeneous_le : x0 ^ 7 * translated_term_eq_add_sub = x1 ^ 7 * h_loc_5370 + deformed_anticommutator ^ 7 * h_le_8510)
    (h_loc_1503 : x0 * h_le_8510 - deformed_anticommutator * translated_term_eq_add_sub + cubic_parameter_bound * h_le_2707 = 0)
    (number_field_polynomial_4 : w (m0 ^ 2 + deformed_anticommutator * h_loc_5370 * (x1 * h_le_8510)) < (w e * w x0) ^ 2)
    (double_block_equiv_1 : w (m0 * (x0 ^ 4 - deformed_anticommutator ^ 4) - (x0 ^ 4 - x1 ^ 4) * (deformed_anticommutator * h_loc_5370)) < w e * w x0 ^ 5)
    (h_loc_3845 : w (m1 ^ 2 + cubic_parameter_bound * h_le_2707 * (x0 * -h_le_8510)) < (w e * w x0) ^ 2)
    (h_loc_16918 : w (m1 * (x1 ^ 4 - cubic_parameter_bound ^ 4) - (x1 ^ 4 - x0 ^ 4) * (cubic_parameter_bound * h_le_2707)) < w e * w x0 ^ 5) :
    w (m0 * (x0 ^ 4 - x1 ^ 4) - (x0 ^ 4 - deformed_anticommutator ^ 4) * (x1 * h_le_8510)) < w e * w x0 ^ 5 := by
  have hw0 : w x0 ≠ 0 := (Valuation.ne_zero_iff w).2 hx0
  have hwe : w e ≠ 0 := (Valuation.ne_zero_iff w).2 he
  have hex : e * x0 ≠ 0 := mul_ne_zero he hx0
  have h_loc_2435 : w (e * x0) = w e * w x0 := Valuation.map_mul w _ _
  have hmb : ∀ m q : F, w (m ^ 2 + q) < (w e * w x0) ^ 2 → w q ≤ (w e * w x0) ^ 2 →
      w m ≤ w (e * x0) := by
    intro m q h1 h_loc_21736
    have h3 : w (m ^ 2) ≤ (w e * w x0) ^ 2 := by
      rw [show m ^ 2 = (m ^ 2 + q) - q by ring]
      exact Valuation.map_sub_le w h1.le h_loc_21736
    rw [Valuation.map_pow] at h3
    rw [h_loc_2435]
    exact le_of_pow_le_pow_left₀ two_ne_zero zero_le h3
  have tangent_size_one_of_height_axioms : w (deformed_anticommutator * h_loc_5370 * (x1 * h_le_8510)) ≤ (w e * w x0) ^ 2 := by
    simp only [Valuation.map_mul, hx1, hx2]
    calc _ ≤ w x0 * w e * (w x0 * w e) :=
          mul_le_mul' (mul_le_mul' le_rfl h_le_6195) (mul_le_mul' le_rfl h_loc_6044)
      _ = (w e * w x0) ^ 2 := by rw [sq]; ac_rfl
  have rat_norm_inv_two_le_one : w (cubic_parameter_bound * h_le_2707 * (x0 * -h_le_8510)) ≤ (w e * w x0) ^ 2 := by
    simp only [Valuation.map_mul, Valuation.map_neg, hx3]
    calc _ ≤ w x0 * w e * (w x0 * w e) :=
          mul_le_mul' (mul_le_mul' le_rfl h_arg_1007) (mul_le_mul' le_rfl h_loc_6044)
      _ = (w e * w x0) ^ 2 := by rw [sq]; ac_rfl
  have hl : ∀ x c : F, c ≠ 0 → w x ≤ w c → w (x / c) ≤ 1 := fun x c hc h => by
    rw [Valuation.map_div]
    exact (div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hc))).2 h
  have hd : ∀ x c : F, c ≠ 0 → x = x / c * c := fun x c hc => (div_mul_cancel₀ x hc).symm
  obtain ⟨AnalyticPolynomials_1, h_le_6454⟩ := exists_valuation_subring_lift_2 w (x1 / x0) (hl _ _ hx0 hx1.le)
  obtain ⟨DedekindArithmetic_10, h_le_5311⟩ := exists_valuation_subring_lift_2 w (deformed_anticommutator / x0) (hl _ _ hx0 hx2.le)
  obtain ⟨AnalyticDerivatives_5, h_le_5584⟩ := exists_valuation_subring_lift_2 w (cubic_parameter_bound / x0) (hl _ _ hx0 hx3.le)
  obtain ⟨h_arg_11452, h_loc_5969⟩ := exists_valuation_subring_lift_2 w (h_le_2707 / e) (hl _ _ he h_arg_1007)
  obtain ⟨h_arg_2664, h_arg_10054⟩ := exists_valuation_subring_lift_2 w (translated_term_eq_add_sub / e) (hl _ _ he h_arg_1908)
  obtain ⟨finite_analytic_law, h_arg_8612⟩ := exists_valuation_subring_lift_2 w (h_loc_5370 / e) (hl _ _ he h_le_6195)
  obtain ⟨h_arg_1394, h_lt_734⟩ := exists_valuation_subring_lift_2 w (h_le_8510 / e) (hl _ _ he h_loc_6044)
  obtain ⟨U, hU⟩ := exists_valuation_subring_lift_2 w (m0 / (e * x0)) (hl _ _ hex (hmb m0 _ number_field_polynomial_4 tangent_size_one_of_height_axioms))
  obtain ⟨V, hV⟩ := exists_valuation_subring_lift_2 w (m1 / (e * x0)) (hl _ _ hex (hmb m1 _ h_loc_3845 rat_norm_inv_two_le_one))
  have h_loc_11176 : x1 = (AnalyticPolynomials_1 : F) * x0 := by rw [h_le_6454]; exact hd _ _ hx0
  have h_loc_14831 : deformed_anticommutator = (DedekindArithmetic_10 : F) * x0 := by rw [h_le_5311]; exact hd _ _ hx0
  have h_loc_6146 : cubic_parameter_bound = (AnalyticDerivatives_5 : F) * x0 := by rw [h_le_5584]; exact hd _ _ hx0
  have h_loc_18983 : h_le_2707 = (h_arg_11452 : F) * e := by rw [h_loc_5969]; exact hd _ _ he
  have h_loc_6154 : translated_term_eq_add_sub = (h_arg_2664 : F) * e := by rw [h_arg_10054]; exact hd _ _ he
  have h_loc_21263 : h_loc_5370 = (finite_analytic_law : F) * e := by rw [h_arg_8612]; exact hd _ _ he
  have h_loc_6639 : h_le_8510 = (h_arg_1394 : F) * e := by rw [h_lt_734]; exact hd _ _ he
  have log_104 : m0 = (U : F) * (e * x0) := by rw [hU]; exact hd _ _ hex
  have polynomial_eval_at_point : m1 = (V : F) * (e * x0) := by rw [hV]; exact hd _ _ hex
  have hu1 : ∀ (Y : w.valuationSubring) (x : F), (Y : F) = x / x0 → w x = w x0 →
      IsLocalRing.residue w.valuationSubring Y ≠ 0 := by
    intro Y x hY hx
    apply residue_ne_zero_of_valuation_one
    rw [hY, Valuation.map_div, hx, div_self hw0]
  have eval2_smul_of_is_homogeneous : ∀ (P s E : F) (c : Γ), P * s = E → w E < c → w s = c → w P < 1 := by
    intro P s E c h h' hs
    rw [← h, Valuation.map_mul, hs] at h'
    exact lt_one_of_mul_lt_left h'
  have hz : ∀ (P s E : F), P * s = E → E = 0 → s ≠ 0 → w P < 1 := by
    intro P s E h h0 hs
    have hP : P = 0 := by rw [h0] at h; exact (mul_eq_zero.mp h).resolve_right hs
    rw [hP, Valuation.map_zero]
    exact zero_lt_one
  have hr : ∀ y : w.valuationSubring, w (y : F) < 1 →
      IsLocalRing.residue w.valuationSubring y = 0 := fun y h => (residue_eq_zero_iff_valuation_lt_one_2 w y).2 h
  have h_ne_zero_407 : x0 * e ≠ 0 := mul_ne_zero hx0 he
  have r1 := hr (1 + AnalyticDerivatives_5 ^ 8 - AnalyticPolynomials_1 ^ 8 - DedekindArithmetic_10 ^ 8) (by
    push_cast
    exact hz _ (x0 ^ 8) _ (by simp only [h_loc_11176, h_loc_14831, h_loc_6146]; ring) (sub_eq_zero.2 heq)
      (pow_ne_zero _ hx0))
  have r2 := hr (h_arg_2664 - (AnalyticPolynomials_1 ^ 7 * finite_analytic_law + DedekindArithmetic_10 ^ 7 * h_arg_1394)) (by
    push_cast
    exact hz _ (x0 ^ 7 * e) _ (by simp only [h_loc_11176, h_loc_14831, h_loc_6154, h_loc_21263, h_loc_6639]; ring)
      (sub_eq_zero.2 height_bihomogeneous_le) (mul_ne_zero (pow_ne_zero _ hx0) he))
  have add_le_mul_add_div := hr (h_arg_1394 - DedekindArithmetic_10 * h_arg_2664 + AnalyticDerivatives_5 * h_arg_11452) (by
    push_cast
    exact hz _ (x0 * e) _ (by simp only [h_loc_14831, h_loc_6146, h_loc_18983, h_loc_6154, h_loc_6639]; ring) h_loc_1503 h_ne_zero_407)
  have mul_pow_add_sq_le := hr (U ^ 2 + DedekindArithmetic_10 * finite_analytic_law * (AnalyticPolynomials_1 * h_arg_1394)) (by
    push_cast
    exact eval2_smul_of_is_homogeneous _ ((e * x0) ^ 2) _ _ (by simp only [log_104, h_loc_11176, h_loc_14831, h_loc_21263, h_loc_6639]; ring) number_field_polynomial_4
      (by rw [Valuation.map_pow, h_loc_2435]))
  have polynomial_comparison := hr (U * (1 - DedekindArithmetic_10 ^ 4) - (1 - AnalyticPolynomials_1 ^ 4) * (DedekindArithmetic_10 * finite_analytic_law)) (by
    push_cast
    exact eval2_smul_of_is_homogeneous _ (e * x0 ^ 5) _ _ (by simp only [log_104, h_loc_11176, h_loc_14831, h_loc_21263]; ring) double_block_equiv_1
      (by rw [Valuation.map_mul, Valuation.map_pow]))
  have diff_integral_of_matrix_bounds := hr (V ^ 2 + AnalyticDerivatives_5 * h_arg_11452 * -h_arg_1394) (by
    push_cast
    exact eval2_smul_of_is_homogeneous _ ((e * x0) ^ 2) _ _ (by simp only [polynomial_eval_at_point, h_loc_6146, h_loc_18983, h_loc_6639]; ring) h_loc_3845
      (by rw [Valuation.map_pow, h_loc_2435]))
  have differential_comparison := hr (V * (AnalyticPolynomials_1 ^ 4 - AnalyticDerivatives_5 ^ 4) - (AnalyticPolynomials_1 ^ 4 - 1) * (AnalyticDerivatives_5 * h_arg_11452)) (by
    push_cast
    exact eval2_smul_of_is_homogeneous _ (e * x0 ^ 5) _ _ (by simp only [polynomial_eval_at_point, h_loc_11176, h_loc_6146, h_loc_18983]; ring) h_loc_16918
      (by rw [Valuation.map_mul, Valuation.map_pow]))
  have valuation_data_of_base := hr (1 + 1) (by
    rw [show (((1 + 1 : w.valuationSubring)) : F) = 2 by push_cast; ring]
    exact h2)
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_neg] at r1 r2 add_le_mul_add_div mul_pow_add_sq_le polynomial_comparison diff_integral_of_matrix_bounds differential_comparison valuation_data_of_base
  have key := normalized_eighth_relation_identity (by linear_combination valuation_data_of_base)
    (IsLocalRing.residue w.valuationSubring AnalyticPolynomials_1) (IsLocalRing.residue w.valuationSubring DedekindArithmetic_10)
    (IsLocalRing.residue w.valuationSubring AnalyticDerivatives_5) (IsLocalRing.residue w.valuationSubring h_arg_11452)
    (IsLocalRing.residue w.valuationSubring h_arg_2664) (IsLocalRing.residue w.valuationSubring finite_analytic_law)
    (IsLocalRing.residue w.valuationSubring h_arg_1394) (IsLocalRing.residue w.valuationSubring U)
    (IsLocalRing.residue w.valuationSubring V)
    (hu1 AnalyticPolynomials_1 x1 h_le_6454 hx1) (hu1 DedekindArithmetic_10 deformed_anticommutator h_le_5311 hx2) (by linear_combination r1) (by linear_combination r2)
    (by linear_combination add_le_mul_add_div) (by linear_combination mul_pow_add_sq_le) (by linear_combination polynomial_comparison)
    (by linear_combination diff_integral_of_matrix_bounds) (by linear_combination differential_comparison)
  have hT : w ((U * (1 - AnalyticPolynomials_1 ^ 4) - (1 - DedekindArithmetic_10 ^ 4) * (AnalyticPolynomials_1 * h_arg_1394) : w.valuationSubring) : F) < 1 :=
    (residue_eq_zero_iff_valuation_lt_one_2 w _).1 (by
      simp only [map_sub, map_mul, map_pow, map_one]
      linear_combination key)
  push_cast at hT
  have hfac : m0 * (x0 ^ 4 - x1 ^ 4) - (x0 ^ 4 - deformed_anticommutator ^ 4) * (x1 * h_le_8510) =
      ((U : F) * (1 - AnalyticPolynomials_1 ^ 4) - (1 - DedekindArithmetic_10 ^ 4) * (AnalyticPolynomials_1 * h_arg_1394)) * (e * x0 ^ 5) := by
    simp only [log_104, h_loc_11176, h_loc_14831, h_loc_6639]; ring
  rw [hfac, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow]
  calc _ < 1 * (w e * w x0 ^ 5) :=
        mul_lt_mul_of_pos_right hT (zero_lt_iff.2 (mul_ne_zero hwe (pow_ne_zero _ hw0)))
    _ = w e * w x0 ^ 5 := one_mul _

theorem directional_bound_of_correspondence_21 (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : LatticeSpanningWitness D S.wei_121 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.wei_121 a ^ 4)
    (hO : ¬ ∀ i j, S.wei_121 (a i - a j) < n746359 S.wei_121 a)
    (h_loc_7251 : ∀ i j, i ≠ j → max (S.wei_121 (a i)) (S.wei_121 (a j)) = n746359 S.wei_121 a)
    (hX : X = f670928 D S.wei_121 a ^ 2) (hjm : wei_130 D S.wei_121 S.δ0 a ≤ f670928 D S.wei_121 a)
    (h_loc_6260 : ∀ k, val_173 D S.wei_121 S.δ0 (tra_100 k a) ≤ S.wei_121 2 * f670928 D S.wei_121 a ^ 2)
    (szp_100 : ∀ i, S.wei_121 (a i) = n746359 S.wei_121 a) :
    ∀ k, S.wei_121 (m768693 D S.δ0 (tra_100 k a) 0 * (tra_100 k a 0 ^ 4 - tra_100 k a 1 ^ 4) -
      (tra_100 k a 0 ^ 4 - tra_100 k a 2 ^ 4) * (tra_100 k a 1 * exi_101 D (tra_100 k a) 2 3)) <
        f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 7 := by
  intro k
  have h2 : S.wei_121 2 < 1 := by simpa using S.small
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hnA : n746359 S.wei_121 a ≠ 0 := by rw [← szp_100 0]; exact (Valuation.ne_zero_iff _).2 (hs.ne 0)
  have is_unit_of_matrix_base_change : ∀ k' i, ∃ j, tra_100 k' a i = a j := by
    intro k' i
    fin_cases k' <;> fin_cases i <;> simp [tra_100, exi_116]
  have hk : ∃ k', tra_100 k' a = tra_100 1 (tra_100 k a) := by
    fin_cases k
    · exact ⟨1, by funext i; fin_cases i <;> simp [tra_100, exi_116]⟩
    · exact ⟨0, by funext i; fin_cases i <;> simp [tra_100, exi_116]⟩
    · exact ⟨3, by funext i; fin_cases i <;> simp [tra_100, exi_116]⟩
    · exact ⟨2, by funext i; fin_cases i <;> simp [tra_100, exi_116]⟩
  have h_loc_18224 : tra_100 k a 0 ^ 8 + tra_100 k a 3 ^ 8 = tra_100 k a 1 ^ 8 + tra_100 k a 2 ^ 8 := by
    have h := hs.eq
    fin_cases k <;> simp [tra_100, exi_116] <;>
      first | linear_combination h | linear_combination -h
  have h_loc_20842 : tra_100 k a 0 ^ 7 * D (tra_100 k a 0) + tra_100 k a 3 ^ 7 * D (tra_100 k a 3) =
      tra_100 k a 1 ^ 7 * D (tra_100 k a 1) + tra_100 k a 2 ^ 7 * D (tra_100 k a 2) := by
    have h := congrArg D h_loc_18224
    simp [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    have h_loc_9582 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h_loc_9582
    linear_combination h
  have h_loc_6298 : tra_100 k a 0 ^ 7 * exi_101 D (tra_100 k a) 0 3 =
      tra_100 k a 1 ^ 7 * exi_101 D (tra_100 k a) 1 3 + tra_100 k a 2 ^ 7 * exi_101 D (tra_100 k a) 2 3 := by
    simp only [exi_101]
    linear_combination D (tra_100 k a 3) * h_loc_18224 - tra_100 k a 3 * h_loc_20842
  have h_loc_552 : tra_100 k a 0 * exi_101 D (tra_100 k a) 2 3 - tra_100 k a 2 * exi_101 D (tra_100 k a) 0 3 +
      tra_100 k a 3 * exi_101 D (tra_100 k a) 0 2 = 0 := by
    simp only [exi_101]; ring
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D a q.1 q.2))
  have hq' : Finset.univ.sup (fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D a q.1 q.2)) =
      S.wei_121 (exi_101 D a q.1 q.2) := hq
  have hle : ∀ i j, S.wei_121 (exi_101 D a i j) ≤ S.wei_121 (exi_101 D a q.1 q.2) := by
    intro i j
    rw [← hq']
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hep : f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 2 = S.wei_121 (exi_101 D a q.1 q.2) := by
    rw [← hq']
    exact div_mul_cancel₀ _ (pow_ne_zero _ hnA)
  have he : exi_101 D a q.1 q.2 ≠ 0 := by
    intro h0
    have hei_103 := hle 0 1
    rw [h0, Valuation.map_zero] at hei_103
    exact hs.mat_109 0 1 (by decide) ((Valuation.zero_iff _).1 (le_antisymm hei_103 zero_le))
  have hwb : ∀ i, S.wei_121 (tra_100 k a i) = n746359 S.wei_121 a := fun i => by
    obtain ⟨j, hj⟩ := is_unit_of_matrix_base_change k i
    rw [hj, szp_100]
  have analytic_polynomial_condition_of_special_linear : tra_100 k a 0 ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hwb 0]; exact hnA)
  have mat_106 : ∀ i j, S.wei_121 (exi_101 D (tra_100 k a) i j) ≤ S.wei_121 (exi_101 D a q.1 q.2) := by
    intro i j
    obtain ⟨i', hi⟩ := is_unit_of_matrix_base_change k i
    obtain ⟨j', hj⟩ := is_unit_of_matrix_base_change k j
    have h : exi_101 D (tra_100 k a) i j = exi_101 D a i' j' := by simp only [exi_101, hi, hj]
    rw [h]
    exact hle i' j'
  have hc1 : f670928 D S.wei_121 a ^ 2 * n746359 S.wei_121 a ^ 6 =
      (S.wei_121 (exi_101 D a q.1 q.2) * S.wei_121 (tra_100 k a 0)) ^ 2 := by
    rw [← hep, hwb 0]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  have nor_101 : f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 7 =
      S.wei_121 (exi_101 D a q.1 q.2) * S.wei_121 (tra_100 k a 0) ^ 5 := by
    rw [← hep, hwb 0]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  have h_loc_9518 := directional_quadruple_bound lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht ho hA hB hO h_loc_7251 hX hjm h_loc_6260 szp_100
  obtain ⟨k', hk'⟩ := hk
  have H0 := h_loc_9518 k
  have H1 := h_loc_9518 k'
  rw [hk'] at H1
  have h_loc_4953 : S.wei_121 (m768693 D S.δ0 (tra_100 1 (tra_100 k a)) 0 ^ 2 +
      tra_100 k a 3 * exi_101 D (tra_100 k a) 0 2 * (tra_100 k a 0 * exi_101 D (tra_100 k a) 3 2)) <
        f670928 D S.wei_121 a ^ 2 * n746359 S.wei_121 a ^ 6 := H1.1
  have residue_observable_transform : S.wei_121 (m768693 D S.δ0 (tra_100 1 (tra_100 k a)) 0 * (tra_100 k a 1 ^ 4 - tra_100 k a 3 ^ 4) -
      (tra_100 k a 1 ^ 4 - tra_100 k a 0 ^ 4) * (tra_100 k a 3 * exi_101 D (tra_100 k a) 0 2)) <
        f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 7 := H1.2
  rw [show exi_101 D (tra_100 k a) 3 2 = -exi_101 D (tra_100 k a) 2 3 by simp only [exi_101]; ring] at h_loc_4953
  rw [hc1] at h_loc_4953
  rw [nor_101] at residue_observable_transform
  have h_le_6448 := H0.1
  have h_loc_8772 := H0.2
  rw [hc1] at h_le_6448
  rw [nor_101] at h_loc_8772
  have hfin := valuation_eq_of_small_perturbation S.wei_121 h2 (tra_100 k a 0) (tra_100 k a 1) (tra_100 k a 2)
    (tra_100 k a 3) (exi_101 D (tra_100 k a) 0 2) (exi_101 D (tra_100 k a) 0 3) (exi_101 D (tra_100 k a) 1 3)
    (exi_101 D (tra_100 k a) 2 3) (m768693 D S.δ0 (tra_100 k a) 0) (m768693 D S.δ0 (tra_100 1 (tra_100 k a)) 0)
    (exi_101 D a q.1 q.2) analytic_polynomial_condition_of_special_linear he (by rw [hwb, hwb]) (by rw [hwb, hwb]) (by rw [hwb, hwb])
    (mat_106 0 2) (mat_106 0 3) (mat_106 1 3) (mat_106 2 3) h_loc_18224 h_loc_6298 h_loc_552 h_le_6448 h_loc_8772 h_loc_4953 residue_observable_transform
  rw [← nor_101] at hfin
  exact hfin

theorem eighth_pow_lt_of_valuation_lt {F : Type} [Field F] (w : Valuation F Γ) {N : Γ} {x y : F}
    (hx : w x = N) (hy : w y < N) : w (y ^ 8) < w (x ^ 8) ∧ w (x ^ 8) = N ^ 8 := by
  rw [map_pow, map_pow, hx]
  exact ⟨pow_lt_pow_left₀ hy zero_le (by norm_num), rfl⟩

theorem fourth_sub_max_of_eighth_sub_max {F : Type} [Field F] (w : Valuation F Γ) {N : Γ} (hN : N ≠ 0)
    {x y : F} (hx : w x ≤ N) (hy : w y ≤ N) (h : N ^ 8 ≤ w (x ^ 8 - y ^ 8)) :
    w (x ^ 4 - y ^ 4) = N ^ 4 := by
  have h_le_4468 : w (x ^ 4) ≤ N ^ 4 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le hx 4
  have h_le_1393 : w (y ^ 4) ≤ N ^ 4 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le hy 4
  have hs : w (x ^ 4 - y ^ 4) ≤ N ^ 4 := (Valuation.map_sub _ _ _).trans (max_le h_le_4468 h_le_1393)
  have ha : w (x ^ 4 + y ^ 4) ≤ N ^ 4 := (Valuation.map_add _ _ _).trans (max_le h_le_4468 h_le_1393)
  refine le_antisymm hs (not_lt.mp fun hlt => ?_)
  have e : x ^ 8 - y ^ 8 = (x ^ 4 - y ^ 4) * (x ^ 4 + y ^ 4) := by ring
  rw [e, map_mul] at h
  have polynomial_relations : 0 < N ^ 4 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h_lt_193 : w (x ^ 4 - y ^ 4) * w (x ^ 4 + y ^ 4) < N ^ 8 :=
    calc _ ≤ w (x ^ 4 - y ^ 4) * N ^ 4 := mul_le_mul' le_rfl ha
      _ < N ^ 4 * N ^ 4 := mul_lt_mul_of_pos_right hlt polynomial_relations
      _ = N ^ 8 := by rw [← pow_add]
  exact absurd h (not_le.mpr h_lt_193)

theorem fourth_sub_max_of_eighth_add_max {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {N : Γ}
    (hN : N ≠ 0) {x y : F} (hx : w x ≤ N) (hy : w y ≤ N) (h : N ^ 8 ≤ w (x ^ 8 + y ^ 8)) :
    w (x ^ 4 - y ^ 4) = N ^ 4 := by
  have h_le_4468 : w (x ^ 4) ≤ N ^ 4 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le hx 4
  have h_le_1393 : w (y ^ 4) ≤ N ^ 4 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le hy 4
  have hs : w (x ^ 4 - y ^ 4) ≤ N ^ 4 := (Valuation.map_sub _ _ _).trans (max_le h_le_4468 h_le_1393)
  refine le_antisymm hs (not_lt.mp fun hlt => ?_)
  have e : x ^ 8 + y ^ 8 = (x ^ 4 - y ^ 4) ^ 2 + 2 * (x ^ 4 * y ^ 4) := by ring
  have h_loc_9978 : 0 < N ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h1 : w ((x ^ 4 - y ^ 4) ^ 2) < N ^ 8 := by
    rw [map_pow]
    calc _ < (N ^ 4) ^ 2 := pow_lt_pow_left₀ hlt zero_le (by norm_num)
      _ = N ^ 8 := by rw [← pow_mul]
  have h3 : w (2 * (x ^ 4 * y ^ 4)) < N ^ 8 := by
    rw [map_mul, map_mul]
    calc _ ≤ w 2 * (N ^ 4 * N ^ 4) := mul_le_mul' le_rfl (mul_le_mul' h_le_4468 h_le_1393)
      _ = w 2 * N ^ 8 := by rw [← pow_add]
      _ < N ^ 8 := mul_lt_of_lt_one_left h_loc_9978 h2
  have h_lt_193 := (Valuation.map_add w _ _).trans_lt (max_lt h1 h3)
  rw [← e] at h_lt_193
  exact absurd h (not_le.mpr h_lt_193)

theorem directional_bound_of_correspondence_7 (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : LatticeSpanningWitness D S.wei_121 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.wei_121 a ^ 4)
    (hO : ¬ ∀ i j, S.wei_121 (a i - a j) < n746359 S.wei_121 a)
    (h_loc_7251 : ∀ i j, i ≠ j → max (S.wei_121 (a i)) (S.wei_121 (a j)) = n746359 S.wei_121 a)
    (hX : X = f670928 D S.wei_121 a ^ 2) (hjm : wei_130 D S.wei_121 S.δ0 a ≤ f670928 D S.wei_121 a)
    (h_loc_6260 : ∀ k, val_173 D S.wei_121 S.δ0 (tra_100 k a) ≤ S.wei_121 2 * f670928 D S.wei_121 a ^ 2)
    (hk : ∃ k, S.wei_121 (a k) < n746359 S.wei_121 a) :
    S.wei_121 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.wei_121 a ^ 4 ∧ S.wei_121 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4 ∧
      S.wei_121 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4 := by
  have h2 : S.wei_121 2 < 1 := by exact_mod_cast S.small
  obtain ⟨k, hk⟩ := hk
  have h_loc_12449 : ∀ i, i ≠ k → S.wei_121 (a i) = n746359 S.wei_121 a := fun i hi => by
    have h := h_loc_7251 i k hi
    rcases le_total (S.wei_121 (a k)) (S.wei_121 (a i)) with hki | hik
    · rwa [max_eq_left hki] at h
    · rw [max_eq_right hik] at h; exact absurd h hk.ne
  have hle : ∀ i, S.wei_121 (a i) ≤ n746359 S.wei_121 a := fun i =>
    Finset.le_sup (f := fun i => S.wei_121 (a i)) (Finset.mem_univ i)
  have hN : n746359 S.wei_121 a ≠ 0 := by
    obtain ⟨i, hi⟩ := exists_ne k
    rw [← h_loc_12449 i hi]; simpa using hs.ne i
  have IntegralPolynomial_2 := fun i (hi : i ≠ k) => eighth_pow_lt_of_valuation_lt S.wei_121 (h_loc_12449 i hi) hk
  have sub := fun i j => fourth_sub_max_of_eighth_sub_max S.wei_121 hN (hle i) (hle j)
  have add := fun i j => fourth_sub_max_of_eighth_add_max S.wei_121 h2 hN (hle i) (hle j)
  have h_loc_17818 : a 0 ^ 8 - a 1 ^ 8 = a 2 ^ 8 - a 3 ^ 8 := by linear_combination hs.eq
  have h_loc_7068 : a 0 ^ 8 - a 2 ^ 8 = a 1 ^ 8 - a 3 ^ 8 := by linear_combination hs.eq
  have h_loc_20796 : a 1 ^ 8 + a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 := by linear_combination (-1 : F) * hs.eq
  have h_le_8537 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  rcases h_le_8537 with rfl | rfl | rfl | rfl
  · have constraint_indicator_product := IntegralPolynomial_2 1 (by decide); have joint_observable_filtration := IntegralPolynomial_2 2 (by decide); have binary_cubic_value_1 := IntegralPolynomial_2 3 (by decide)
    refine ⟨sub 0 1 ?_, sub 0 2 ?_, add 1 2 ?_⟩
    · exact ((Valuation.map_sub_eq_of_lt_right _ constraint_indicator_product.1).trans constraint_indicator_product.2).ge
    · exact ((Valuation.map_sub_eq_of_lt_right _ joint_observable_filtration.1).trans joint_observable_filtration.2).ge
    · rw [h_loc_20796]; exact ((Valuation.map_add_eq_of_lt_right _ binary_cubic_value_1.1).trans binary_cubic_value_1.2).ge
  · have fixed_subfield := IntegralPolynomial_2 0 (by decide); have joint_observable_filtration := IntegralPolynomial_2 2 (by decide); have binary_cubic_value_1 := IntegralPolynomial_2 3 (by decide)
    refine ⟨sub 0 1 ?_, sub 0 2 ?_, sub 1 2 ?_⟩
    · exact ((Valuation.map_sub_eq_of_lt_left _ fixed_subfield.1).trans fixed_subfield.2).ge
    · rw [h_loc_7068]; exact ((Valuation.map_sub_eq_of_lt_right _ binary_cubic_value_1.1).trans binary_cubic_value_1.2).ge
    · exact ((Valuation.map_sub_eq_of_lt_right _ joint_observable_filtration.1).trans joint_observable_filtration.2).ge
  · have fixed_subfield := IntegralPolynomial_2 0 (by decide); have constraint_indicator_product := IntegralPolynomial_2 1 (by decide); have binary_cubic_value_1 := IntegralPolynomial_2 3 (by decide)
    refine ⟨sub 0 1 ?_, sub 0 2 ?_, sub 1 2 ?_⟩
    · rw [h_loc_17818]; exact ((Valuation.map_sub_eq_of_lt_right _ binary_cubic_value_1.1).trans binary_cubic_value_1.2).ge
    · exact ((Valuation.map_sub_eq_of_lt_left _ fixed_subfield.1).trans fixed_subfield.2).ge
    · exact ((Valuation.map_sub_eq_of_lt_left _ constraint_indicator_product.1).trans constraint_indicator_product.2).ge
  · have fixed_subfield := IntegralPolynomial_2 0 (by decide); have constraint_indicator_product := IntegralPolynomial_2 1 (by decide); have joint_observable_filtration := IntegralPolynomial_2 2 (by decide)
    refine ⟨sub 0 1 ?_, sub 0 2 ?_, add 1 2 ?_⟩
    · rw [h_loc_17818]; exact ((Valuation.map_sub_eq_of_lt_left _ joint_observable_filtration.1).trans joint_observable_filtration.2).ge
    · rw [h_loc_7068]; exact ((Valuation.map_sub_eq_of_lt_left _ constraint_indicator_product.1).trans constraint_indicator_product.2).ge
    · rw [h_loc_20796]; exact ((Valuation.map_add_eq_of_lt_left _ fixed_subfield.1).trans fixed_subfield.2).ge

theorem dyadic_difference_of_squares_estimate {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    (x y : F) (N : Γ) (hx : w x ≤ N) (hy : w y ≤ N) (h : w (x ^ 2 - y ^ 2) < N ^ 2) :
    w (x - y) < N := by
  by_contra hc
  push_neg at hc
  have heq : w (x - y) = N :=
    le_antisymm (le_trans (Valuation.map_sub _ _ _) (max_le hx hy)) hc
  have hN : N ≠ 0 := by
    rintro rfl
    simp at h
  have lie_103 : 0 < N := zero_lt_iff.mpr hN
  have e : x ^ 2 - y ^ 2 = (x - y) ^ 2 + 2 * y * (x - y) := by ring
  have hs : w (2 * y * (x - y)) < w ((x - y) ^ 2) := by
    rw [map_mul, map_mul, map_pow, heq, sq]
    calc w 2 * w y * N ≤ w 2 * N * N :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy zero_le') zero_le'
      _ < N * N := mul_lt_mul_of_pos_right (mul_lt_of_lt_one_left lie_103 h2) lie_103
  rw [e, Valuation.map_add_eq_of_lt_left _ hs, map_pow, heq] at h
  exact lt_irrefl _ h

theorem sub_lt_of_fourth_sub_lt {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    (x y : F) (N : Γ) (hx : w x ≤ N) (hy : w y ≤ N) (h : w (x ^ 4 - y ^ 4) < N ^ 4) :
    w (x - y) < N := by
  have hx2 : w (x ^ 2) ≤ N ^ 2 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le' hx 2
  have hy2 : w (y ^ 2) ≤ N ^ 2 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le' hy 2
  have e1 : (x ^ 2) ^ 2 - (y ^ 2) ^ 2 = x ^ 4 - y ^ 4 := by ring
  have e2 : (N ^ 2) ^ 2 = N ^ 4 := by rw [← pow_mul]
  refine dyadic_difference_of_squares_estimate w h2 x y N hx hy ?_
  exact dyadic_difference_of_squares_estimate w h2 (x ^ 2) (y ^ 2) (N ^ 2) hx2 hy2 (by rw [e1, e2]; exact h)

theorem strict_bounds_of_quadratic_relations {F : Type} [Field F] (w : Valuation F Γ) (n P R A C : F)
    (M Q : Γ) (hM : 0 < M) (hn : w n ≤ M) (hA : w A ≤ M) (hP : w P < Q) (hR : w R = Q)
    (h1 : w (n ^ 2 + A * C) < M ^ 2) (h3 : w (n * P - R * C) < M * Q) :
    w C < M ∧ w n < M := by
  have h_le_6114 : w (n * P) < M * Q := by
    rw [map_mul]
    calc w n * w P ≤ M * w P := mul_le_mul_of_nonneg_right hn zero_le'
      _ < M * Q := mul_lt_mul_of_pos_left hP hM
  have h_mem_2328 : w (R * C) < M * Q := by
    have e : R * C = n * P - (n * P - R * C) := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h_le_6114 h3)
  have hC : w C < M := by
    by_contra hc
    push_neg at hc
    rw [map_mul, hR, mul_comm] at h_mem_2328
    exact absurd h_mem_2328 (not_lt.mpr (mul_le_mul_of_nonneg_right hc zero_le'))
  have hAC : w (A * C) < M ^ 2 := by
    rw [map_mul, sq]
    calc w A * w C ≤ M * w C := mul_le_mul_of_nonneg_right hA zero_le'
      _ < M * M := mul_lt_mul_of_pos_left hC hM
  have hn2 : w (n ^ 2) < M ^ 2 := by
    have e : n ^ 2 = (n ^ 2 + A * C) - A * C := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 hAC)
  rw [map_pow] at hn2
  exact ⟨hC, lt_of_pow_lt_pow_left₀ 2 hM.le hn2⟩

theorem height_eq_of_constant_valuation {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (N : Γ)
    (h : ∀ i, w (b i) = N) : n746359 w b = N := by
  unfold n746359
  apply le_antisymm (Finset.sup_le fun i _ => (h i).le)
  rw [← h 0]
  exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)

theorem heights_comp_permutation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (σ : Fin 4 → Fin 4)
    (hσ : ∀ x, σ (σ x) = x) : n746359 w (a ∘ σ) = n746359 w a ∧ f670928 D w (a ∘ σ) = f670928 D w a := by
  have hn : n746359 w (a ∘ σ) = n746359 w a := by
    unfold n746359
    apply le_antisymm
    · exact Finset.sup_le fun i _ =>
        Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ (σ i))
    · refine Finset.sup_le fun i _ => ?_
      have := Finset.le_sup (f := fun i => w ((a ∘ σ) i)) (Finset.mem_univ (σ i))
      simpa [hσ] using this
  refine ⟨hn, ?_⟩
  unfold f670928
  rw [hn]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => Finset.le_sup (f := fun q : Fin 4 × Fin 4 =>
      w (exi_101 D a q.1 q.2)) (Finset.mem_univ (σ q.1, σ q.2))
  · refine Finset.sup_le fun q _ => ?_
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D (a ∘ σ) q.1 q.2))
      (Finset.mem_univ (σ q.1, σ q.2))
    simpa [exi_101, hσ] using this

theorem transformed_minor_valuation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (k : Fin 4) :
    w (m768693 D δ (tra_100 k a) 0) = w (m768693 D δ a k) := by
  have key : m768693 D δ (tra_100 k a) 0 = m768693 D δ a k ∨ m768693 D δ (tra_100 k a) 0 = -m768693 D δ a k := by
    fin_cases k <;>
      first
      | (left; rfl)
      | (left; unfold m768693; congr 1
         simp [row_100, Matrix.det_fin_three, tra_100, exi_116, Fin.succAbove] <;> ring1)
      | (right; unfold m768693; rw [← mul_neg]; congr 1
         simp [row_100, Matrix.det_fin_three, tra_100, exi_116, Fin.succAbove] <;> ring1)
  rcases key with h | h <;> rw [h]
  rw [Valuation.map_neg]

theorem minor_valuation_swap_middle {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (k : Fin 4) :
    w (m768693 D δ (a ∘ ![0, 2, 1, 3]) k) = w (m768693 D δ a (![0, 2, 1, 3] k)) := by
  have key : m768693 D δ (a ∘ ![0, 2, 1, 3]) k = m768693 D δ a (![0, 2, 1, 3] k) ∨
      m768693 D δ (a ∘ ![0, 2, 1, 3]) k = -m768693 D δ a (![0, 2, 1, 3] k) := by
    fin_cases k <;>
      first
      | (left; simp [m768693, row_100, Matrix.det_fin_three, Fin.succAbove] <;> ring1)
      | (right; simp [m768693, row_100, Matrix.det_fin_three, Fin.succAbove] <;> ring1)
  rcases key with h | h <;> rw [h]
  rw [Valuation.map_neg]

theorem wronskian_bounds_of_height {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (E N : Γ)
    (hE : 0 < E) (hN : 0 < N) (hb : ∀ i, w (b i) = N)
    (mat_106 : ∀ i j, w (exi_101 D b i j) ≤ E * N ^ 2) (hn : w (m768693 D δ b 0) ≤ E * N ^ 3)
    (h1 : w (m768693 D δ b 0 ^ 2 + (b 2 * exi_101 D b 1 3) * (b 1 * exi_101 D b 2 3)) < E ^ 2 * N ^ 6)
    (h2 : w (m768693 D δ b 0 * (b 0 ^ 4 - b 2 ^ 4) - (b 0 ^ 4 - b 1 ^ 4) * (b 2 * exi_101 D b 1 3)) <
      E * N ^ 7)
    (h3 : w (m768693 D δ b 0 * (b 0 ^ 4 - b 1 ^ 4) - (b 0 ^ 4 - b 2 ^ 4) * (b 1 * exi_101 D b 2 3)) <
      E * N ^ 7) :
    (w (b 0 ^ 4 - b 1 ^ 4) < N ^ 4 → w (b 0 ^ 4 - b 2 ^ 4) = N ^ 4 →
      w (exi_101 D b 2 3) < E * N ^ 2 ∧ w (m768693 D δ b 0) < E * N ^ 3) ∧
    (w (b 0 ^ 4 - b 2 ^ 4) < N ^ 4 → w (b 0 ^ 4 - b 1 ^ 4) = N ^ 4 →
      w (exi_101 D b 1 3) < E * N ^ 2 ∧ w (m768693 D δ b 0) < E * N ^ 3) := by
  have hM : 0 < E * N ^ 3 := mul_pos hE (pow_pos hN 3)
  have h_loc_18848 : E ^ 2 * N ^ 6 = (E * N ^ 3) ^ 2 := by rw [mul_pow, ← pow_mul]
  have h_loc_18353 : E * N ^ 7 = E * N ^ 3 * N ^ 4 := by rw [mul_assoc, ← pow_add]
  have spe_100 : E * N ^ 3 = N * (E * N ^ 2) := by rw [mul_left_comm, ← pow_succ']
  have hx : ∀ i j k, w (b i * exi_101 D b j k) ≤ E * N ^ 3 := by
    intro i j k
    rw [map_mul, hb i, spe_100]
    exact mul_le_mul_of_nonneg_left (mat_106 j k) zero_le'
  have h_loc_18716 : ∀ i (x : F), w (b i * x) < E * N ^ 3 → w x < E * N ^ 2 := by
    intro i x hx'
    rw [map_mul, hb i, spe_100] at hx'
    by_contra hc
    push_neg at hc
    exact absurd hx' (not_lt.mpr (mul_le_mul_of_nonneg_left hc zero_le'))
  rw [h_loc_18848] at h1
  rw [h_loc_18353] at h2 h3
  refine ⟨fun hP hR => ?_, fun hR hP => ?_⟩
  · obtain ⟨hC, hn'⟩ := strict_bounds_of_quadratic_relations w _ _ _ _ _ _ _ hM hn (hx 2 1 3) hP hR h1 h3
    exact ⟨h_loc_18716 1 _ hC, hn'⟩
  · have h_loc_21736 : w (m768693 D δ b 0 ^ 2 + (b 1 * exi_101 D b 2 3) * (b 2 * exi_101 D b 1 3)) <
        (E * N ^ 3) ^ 2 := by
      rw [mul_comm (b 1 * _)]
      exact h1
    obtain ⟨hC, hn'⟩ := strict_bounds_of_quadratic_relations w _ _ _ _ _ _ _ hM hn (hx 1 2 3) hR hP h_loc_21736 h2
    exact ⟨h_loc_18716 2 _ hC, hn'⟩

theorem equal_value_wronskian_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (E N : Γ)
    (hE : 0 < E) (hN : 0 < N) (hb : ∀ i, w (b i) = N) (hep : E ≤ f670928 D w b)
    (hbe : w (b 0 ^ 8 - b 1 ^ 8) < N ^ 8) (hei_103 : w (exi_101 D b 0 1) < E * N ^ 2)
    (h23 : w (exi_101 D b 2 3) < E * N ^ 2) (hmi : ∀ k, w (m768693 D δ b k) < E * N ^ 3) :
    measure_regular_on D w δ b := by
  have hnA : n746359 w b = N := height_eq_of_constant_valuation w b N hb
  have hem : e721402 w b = 1 := by
    rw [e721402, hnA, hb 0, hb 1, max_self, div_self hN.ne']
  unfold measure_regular_on
  rw [if_neg (by rw [hem]; exact lt_irrefl 1)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hx : ∀ i, w (exi_116 b i) = N := by
      intro i
      fin_cases i <;> simp [exi_116, hb]
    rw [e721402, height_eq_of_constant_valuation w _ N hx, hx 0, hx 1, max_self, div_self hN.ne']
  · rw [o097893, loc_100, hnA, div_lt_iff₀ (pow_pos hN 8), one_mul]
    exact hbe
  · refine lt_of_lt_of_le ?_ hep
    rw [o153732, hnA, div_lt_iff₀ (pow_pos hN 2)]
    exact max_lt hei_103 h23
  · refine lt_of_lt_of_le ?_ hep
    unfold wei_130
    rw [Finset.sup_lt_iff (by simpa using hE)]
    intro k _
    rw [exi_136, hnA, div_lt_iff₀ (pow_pos hN 3)]
    exact hmi k

theorem directional_transformation_bound (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : LatticeSpanningWitness D S.wei_121 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.wei_121 a ^ 4)
    (hO : ¬ ∀ i j, S.wei_121 (a i - a j) < n746359 S.wei_121 a)
    (h_loc_7251 : ∀ i j, i ≠ j → max (S.wei_121 (a i)) (S.wei_121 (a j)) = n746359 S.wei_121 a)
    (hX : X = f670928 D S.wei_121 a ^ 2) (hjm : wei_130 D S.wei_121 S.δ0 a ≤ f670928 D S.wei_121 a)
    (h_loc_6260 : ∀ k, val_173 D S.wei_121 S.δ0 (tra_100 k a) ≤ S.wei_121 2 * f670928 D S.wei_121 a ^ 2)
    (szp_100 : ∀ i, S.wei_121 (a i) = n746359 S.wei_121 a)
    (h_loc_22034 : ∀ k, S.wei_121 (m768693 D S.δ0 (tra_100 k a) 0 ^ 2 +
        (tra_100 k a 2 * exi_101 D (tra_100 k a) 1 3) * (tra_100 k a 1 * exi_101 D (tra_100 k a) 2 3)) <
          f670928 D S.wei_121 a ^ 2 * n746359 S.wei_121 a ^ 6 ∧
      S.wei_121 (m768693 D S.δ0 (tra_100 k a) 0 * (tra_100 k a 0 ^ 4 - tra_100 k a 2 ^ 4) -
        (tra_100 k a 0 ^ 4 - tra_100 k a 1 ^ 4) * (tra_100 k a 2 * exi_101 D (tra_100 k a) 1 3)) <
          f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 7)
    (hlo_128 : ∀ k, S.wei_121 (m768693 D S.δ0 (tra_100 k a) 0 * (tra_100 k a 0 ^ 4 - tra_100 k a 1 ^ 4) -
        (tra_100 k a 0 ^ 4 - tra_100 k a 2 ^ 4) * (tra_100 k a 1 * exi_101 D (tra_100 k a) 2 3)) <
          f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 7) :
    S.wei_121 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.wei_121 a ^ 4 ∧ S.wei_121 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4 := by
  obtain ⟨N, h_loc_1758⟩ : ∃ N, n746359 S.wei_121 a = N := ⟨_, rfl⟩
  obtain ⟨E, h_le_3797⟩ : ∃ E, f670928 D S.wei_121 a = E := ⟨_, rfl⟩
  rw [h_loc_1758] at szp_100 hO h_loc_22034 hlo_128 ⊢
  rw [h_le_3797] at hjm h_loc_22034 hlo_128
  have h2 : S.wei_121 2 < 1 := by simpa using S.small
  have lie_103 : N ≠ 0 := by
    rw [← szp_100 0]
    simpa using hs.ne 0
  have hN : 0 < N := zero_lt_iff.mpr lie_103
  have mat_106 : ∀ i j, S.wei_121 (exi_101 D a i j) ≤ E * N ^ 2 := by
    intro i j
    rw [← h_le_3797, f670928, h_loc_1758, div_mul_cancel₀ _ (pow_ne_zero _ lie_103)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have h_loc_16582 : 0 < E := by
    have hei_103 : S.wei_121 (exi_101 D a 0 1) ≠ 0 := by simpa using hs.mat_109 0 1 (by decide)
    refine zero_lt_iff.mpr fun hE => hei_103 (le_antisymm ?_ zero_le')
    simpa [hE] using mat_106 0 1
  have hmi : ∀ k, S.wei_121 (m768693 D S.δ0 a k) ≤ E * N ^ 3 := by
    intro k
    have := le_trans (Finset.le_sup (f := exi_136 D S.wei_121 S.δ0 a) (Finset.mem_univ k)) hjm
    rwa [exi_136, h_loc_1758, div_le_iff₀ (pow_pos hN 3)] at this
  have matrix_differential_eq : ∀ i, S.wei_121 (a i ^ 4) = N ^ 4 := fun i => by rw [map_pow, szp_100]
  have hle : ∀ i j, S.wei_121 (a i ^ 4 - a j ^ 4) ≤ N ^ 4 := fun i j =>
    le_trans (Valuation.map_sub _ _ _) (max_le (matrix_differential_eq i).le (matrix_differential_eq j).le)
  have h_loc_9582 : ∀ i j, S.wei_121 (a i ^ 4 - a j ^ 4) < N ^ 4 → S.wei_121 (a i ^ 8 - a j ^ 8) < N ^ 8 := by
    intro i j h
    have e : a i ^ 8 - a j ^ 8 = (a i ^ 4 - a j ^ 4) * (a i ^ 4 + a j ^ 4) := by ring
    have hs' : S.wei_121 (a i ^ 4 + a j ^ 4) ≤ N ^ 4 :=
      le_trans (Valuation.map_add _ _ _) (max_le (matrix_differential_eq i).le (matrix_differential_eq j).le)
    rw [e, map_mul, show N ^ 8 = N ^ 4 * N ^ 4 by rw [← pow_add]]
    calc _ ≤ S.wei_121 (a i ^ 4 - a j ^ 4) * N ^ 4 := mul_le_mul_of_nonneg_left hs' zero_le'
      _ < N ^ 4 * N ^ 4 := mul_lt_mul_of_pos_right h (pow_pos hN 4)
  have h4 : ∀ i j, S.wei_121 (a i ^ 8 - a j ^ 8) < N ^ 8 → S.wei_121 (a i ^ 4 - a j ^ 4) < N ^ 4 := by
    intro i j h
    refine dyadic_difference_of_squares_estimate S.wei_121 h2 _ _ (N ^ 4) (matrix_differential_eq i).le (matrix_differential_eq j).le ?_
    have e1 : ∀ x : F, (x ^ 4) ^ 2 = x ^ 8 := fun x => by ring
    rw [e1, e1, ← pow_mul]
    exact h
  have h1 : ∀ i j, S.wei_121 (a i ^ 4 - a j ^ 4) < N ^ 4 → S.wei_121 (a i - a j) < N := fun i j h =>
    sub_lt_of_fourth_sub_lt S.wei_121 h2 _ _ N (szp_100 i).le (szp_100 j).le h
  have h_loc_9098 : ¬ (S.wei_121 (a 0 ^ 4 - a 1 ^ 4) < N ^ 4 ∧ S.wei_121 (a 0 ^ 4 - a 2 ^ 4) < N ^ 4) := by
    rintro ⟨hP, hR⟩
    apply hO
    have h_le_6153 : S.wei_121 (a 3 ^ 4 - a 0 ^ 4) < N ^ 4 := by
      apply h4
      have e : a 3 ^ 8 - a 0 ^ 8 = -(a 0 ^ 8 - a 1 ^ 8) - (a 0 ^ 8 - a 2 ^ 8) := by
        linear_combination hs.eq
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ (h_loc_9582 0 2 hR))
      rw [Valuation.map_neg]
      exact h_loc_9582 0 1 hP
    have hd : ∀ i, S.wei_121 (a i - a 0) < N := by
      intro i
      fin_cases i
      · simpa using hN
      · rw [Valuation.map_sub_swap]
        exact h1 0 1 hP
      · rw [Valuation.map_sub_swap]
        exact h1 0 2 hR
      · exact h1 3 0 h_le_6153
    intro i j
    have e : a i - a j = (a i - a 0) - (a j - a 0) := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hd i) (hd j))
  have h_le_562 : ∀ k, ∃ σ : Fin 4 → Fin 4, tra_100 k a = a ∘ σ := by
    intro k
    fin_cases k
    · exact ⟨id, rfl⟩
    · exact ⟨![1, 0, 3, 2], by funext i; fin_cases i <;> rfl⟩
    · exact ⟨![2, 3, 0, 1], by funext i; fin_cases i <;> rfl⟩
    · exact ⟨![3, 2, 1, 0], by funext i; fin_cases i <;> rfl⟩
  have hI := fun k => wronskian_bounds_of_height D S.wei_121 S.δ0 (tra_100 k a) E N h_loc_16582 hN
    (by obtain ⟨σ, hσ⟩ := h_le_562 k; rw [hσ]; exact fun i => szp_100 (σ i))
    (by obtain ⟨σ, hσ⟩ := h_le_562 k; rw [hσ]; exact fun i j => mat_106 (σ i) (σ j))
    (by rw [transformed_minor_valuation]; exact hmi k) (h_loc_22034 k).1 (h_loc_22034 k).2 (hlo_128 k)
  have hPf : S.wei_121 (a 0 ^ 4 - a 1 ^ 4) = N ^ 4 := by
    by_contra eva_108
    have hP := lt_of_le_of_ne (hle 0 1) eva_108
    have hR : S.wei_121 (a 0 ^ 4 - a 2 ^ 4) = N ^ 4 := by
      by_contra hne'
      exact h_loc_9098 ⟨hP, lt_of_le_of_ne (hle 0 2) hne'⟩
    have h23 : S.wei_121 (a 2 ^ 4 - a 3 ^ 4) < N ^ 4 := by
      apply h4
      have e : a 2 ^ 8 - a 3 ^ 8 = a 0 ^ 8 - a 1 ^ 8 := by linear_combination -hs.eq
      rw [e]
      exact h_loc_9582 0 1 hP
    have h13 : S.wei_121 (a 1 ^ 4 - a 3 ^ 4) = N ^ 4 := by
      have e : a 1 ^ 4 - a 3 ^ 4 =
          (a 0 ^ 4 - a 2 ^ 4) + (-(a 0 ^ 4 - a 1 ^ 4) + (a 2 ^ 4 - a 3 ^ 4)) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left _ ?_, hR]
      rw [hR]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _)
        (max_lt (by rw [Valuation.map_neg]; exact hP) h23)
    obtain ⟨q0, m0⟩ := (hI 0).1 hP hR
    obtain ⟨-, m1⟩ := (hI 1).1
      (by show S.wei_121 (a 1 ^ 4 - a 0 ^ 4) < N ^ 4; rw [Valuation.map_sub_swap]; exact hP)
      (by show S.wei_121 (a 1 ^ 4 - a 3 ^ 4) = N ^ 4; exact h13)
    obtain ⟨definable_formula_exists_arrays, dot_product_singleton_words⟩ := (hI 2).1
      (by show S.wei_121 (a 2 ^ 4 - a 3 ^ 4) < N ^ 4; exact h23)
      (by show S.wei_121 (a 2 ^ 4 - a 0 ^ 4) = N ^ 4; rw [Valuation.map_sub_swap]; exact hR)
    obtain ⟨-, ad_cube_apply_eq_ad_apply⟩ := (hI 3).1
      (by show S.wei_121 (a 3 ^ 4 - a 2 ^ 4) < N ^ 4; rw [Valuation.map_sub_swap]; exact h23)
      (by show S.wei_121 (a 3 ^ 4 - a 1 ^ 4) = N ^ 4; rw [Valuation.map_sub_swap]; exact h13)
    rw [transformed_minor_valuation] at m0 m1 dot_product_singleton_words ad_cube_apply_eq_ad_apply
    have h_le_8510 : S.wei_121 (exi_101 D a 2 3) < E * N ^ 2 := q0
    have prime_value_eq_inv : S.wei_121 (exi_101 D a 0 1) < E * N ^ 2 := definable_formula_exists_arrays
    apply ho.1
    refine ⟨(0, false), ?_⟩
    have hch : exi_103 a (algebraMap K F z) (0, false) = a := rfl
    rw [hch]
    refine equal_value_wronskian_estimate D S.wei_121 S.δ0 a E N h_loc_16582 hN szp_100 h_le_3797.ge (h_loc_9582 0 1 hP) prime_value_eq_inv h_le_8510 ?_
    intro k
    fin_cases k
    exacts [m0, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply]
  have h_loc_22674 : S.wei_121 (a 0 ^ 4 - a 2 ^ 4) = N ^ 4 := by
    by_contra eva_108
    have hR := lt_of_le_of_ne (hle 0 2) eva_108
    have h31 : S.wei_121 (a 3 ^ 4 - a 1 ^ 4) < N ^ 4 := by
      apply h4
      have e : a 3 ^ 8 - a 1 ^ 8 = -(a 0 ^ 8 - a 2 ^ 8) := by linear_combination hs.eq
      rw [e, Valuation.map_neg]
      exact h_loc_9582 0 2 hR
    have h23 : S.wei_121 (a 2 ^ 4 - a 3 ^ 4) = N ^ 4 := by
      have e : a 2 ^ 4 - a 3 ^ 4 =
          (a 0 ^ 4 - a 1 ^ 4) + (-(a 0 ^ 4 - a 2 ^ 4) - (a 3 ^ 4 - a 1 ^ 4)) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left _ ?_, hPf]
      rw [hPf]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _)
        (max_lt (by rw [Valuation.map_neg]; exact hR) h31)
    obtain ⟨q0, m0⟩ := (hI 0).2 hR hPf
    obtain ⟨bracket_quadratic_form_le, m1⟩ := (hI 1).2
      (by show S.wei_121 (a 1 ^ 4 - a 3 ^ 4) < N ^ 4; rw [Valuation.map_sub_swap]; exact h31)
      (by show S.wei_121 (a 1 ^ 4 - a 0 ^ 4) = N ^ 4; rw [Valuation.map_sub_swap]; exact hPf)
    obtain ⟨-, dot_product_singleton_words⟩ := (hI 2).2
      (by show S.wei_121 (a 2 ^ 4 - a 0 ^ 4) < N ^ 4; rw [Valuation.map_sub_swap]; exact hR)
      (by show S.wei_121 (a 2 ^ 4 - a 3 ^ 4) = N ^ 4; exact h23)
    obtain ⟨-, ad_cube_apply_eq_ad_apply⟩ := (hI 3).2
      (by show S.wei_121 (a 3 ^ 4 - a 1 ^ 4) < N ^ 4; exact h31)
      (by show S.wei_121 (a 3 ^ 4 - a 2 ^ 4) = N ^ 4; rw [Valuation.map_sub_swap]; exact h23)
    rw [transformed_minor_valuation] at m0 m1 dot_product_singleton_words ad_cube_apply_eq_ad_apply
    have hm : ∀ k, S.wei_121 (m768693 D S.δ0 a k) < E * N ^ 3 := by
      intro k
      fin_cases k
      exacts [m0, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply]
    have h_loc_5370 : S.wei_121 (exi_101 D a 1 3) < E * N ^ 2 := q0
    have h_le_2707 : S.wei_121 (exi_101 D a 0 2) < E * N ^ 2 := bracket_quadratic_form_le
    apply ho.1
    refine ⟨(1, false), ?_⟩
    have hch : exi_103 a (algebraMap K F z) (1, false) = a ∘ ![0, 2, 1, 3] := by
      funext i
      fin_cases i <;> rfl
    rw [hch]
    have hσ : ∀ x : Fin 4, (![0, 2, 1, 3] : Fin 4 → Fin 4) (![0, 2, 1, 3] x) = x := by decide
    obtain ⟨-, hep⟩ := heights_comp_permutation D S.wei_121 a _ hσ
    refine equal_value_wronskian_estimate D S.wei_121 S.δ0 _ E N h_loc_16582 hN (fun i => szp_100 _) (hep.trans h_le_3797).ge
      (by show S.wei_121 (a 0 ^ 8 - a 2 ^ 8) < N ^ 8; exact h_loc_9582 0 2 hR) h_le_2707 h_loc_5370 ?_
    intro k
    rw [minor_valuation_swap_middle]
    exact hm _
  exact ⟨hPf, h_loc_22674⟩

theorem mul_lt_mul_of_le_left {x y X Y : Γ} (hx : x ≤ X) (hy : y < Y) (hX : X ≠ 0) :
    x * y < X * Y :=
  lt_of_le_of_lt (mul_le_mul' hx le_rfl) (mul_lt_mul_of_pos_left hy (zero_lt_iff.2 hX))

theorem tuple_height_of_equal_values {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) (N : Γ)
    (h : ∀ i, w (c i) = N) : n746359 w c = N := by
  unfold n746359
  simp only [h]
  exact Finset.sup_const Finset.univ_nonempty N

theorem normalized_ratio_of_equal_values {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) (N : Γ)
    (h : ∀ i, w (c i) = N) (hN : N ≠ 0) : e721402 w c = 1 := by
  unfold e721402
  rw [tuple_height_of_equal_values w c N h, h 0, h 1, max_self, div_self hN]

theorem minor_le_derivative_bound_mul_norm_sq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (hN : n746359 w a ≠ 0) (i j : Fin 4) :
    w (exi_101 D a i j) ≤ f670928 D w a * n746359 w a ^ 2 := by
  unfold f670928
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D a q.1 q.2)) (Finset.mem_univ (i, j))

theorem differential_height_le_of_wronskians {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (Y : Γ) (hN : n746359 w a ≠ 0)
    (h : ∀ i j, w (exi_101 D a i j) ≤ Y * n746359 w a ^ 2) : f670928 D w a ≤ Y := by
  unfold f670928
  rw [div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 hN))]
  exact Finset.sup_le fun q _ => h q.1 q.2

theorem wronskian_twist_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a c : Fin 4 → F) (hN : n746359 w a ≠ 0)
    (hc : ∀ i, ∃ j, c i = a j) (i j : Fin 4) :
    w (exi_101 D c i j) ≤ f670928 D w a * n746359 w a ^ 2 := by
  obtain ⟨i', hi⟩ := hc i
  obtain ⟨j', hj⟩ := hc j
  have e : exi_101 D c i j = exi_101 D a i' j' := by simp only [exi_101, hi, hj]
  rw [e]
  exact minor_le_derivative_bound_mul_norm_sq D w a hN i' j'

theorem transformed_entry_mem_range {F : Type} [Field F] (a : Fin 4 → F) (k i : Fin 4) :
    ∃ j, tra_100 k a i = a j := by
  fin_cases k <;> fin_cases i <;> simp [tra_100, exi_116]

theorem wronskian_smul_comp {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a c : Fin 4 → F) (σ : Fin 4 → Fin 4) (hc : ∀ i, D (c i) = 0)
    (i j : Fin 4) :
    exi_101 D (fun k => c k * a (σ k)) i j = c i * c j * exi_101 D a (σ i) (σ j) := by
  simp only [exi_101, Derivation.leibniz, hc, smul_eq_mul, mul_zero, add_zero]
  ring

theorem valuation_mul_le_cubic {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N E : Γ)
    (hx : w x = N) (hy : w y ≤ E * N ^ 2) : w (x * y) ≤ E * N ^ 3 := by
  rw [map_mul, hx]
  calc N * w y ≤ N * (E * N ^ 2) := mul_le_mul' le_rfl hy
    _ = E * N ^ 3 := by rw [mul_left_comm, ← pow_succ']

theorem valuation_mul_lt_cubic {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N E : Γ)
    (hE : E ≠ 0) (hN : N ≠ 0) (hx : w x ≤ E * N ^ 2) (hy : w y < N) :
    w (x * y) < E * N ^ 3 := by
  rw [map_mul, show E * N ^ 3 = E * N ^ 2 * N by rw [mul_assoc, ← pow_succ]]
  exact mul_lt_mul_of_le_left hx hy (mul_ne_zero hE (pow_ne_zero 2 hN))

theorem valuation_mul_lt_of_lt_one {F : Type} [Field F] (w : Valuation F Γ) (x u : F) (N : Γ)
    (hN : N ≠ 0) (hx : w x = N) (hu : w u < 1) : w (x * u) < N := by
  rw [map_mul, hx]
  calc N * w u < N * 1 := mul_lt_mul_of_pos_left hu (zero_lt_iff.2 hN)
    _ = N := mul_one N

theorem valuation_neg_sub_lt_of_sub_lt {F : Type} [Field F] (w : Valuation F Γ) (n A : F) (T : Γ)
    (h2 : w 2 < 1) (hT : T ≠ 0) (h : w (n - A) < T) (hA : w A ≤ T) : w (-n - A) < T := by
  have e : -n - A = -(n - A) - 2 * A := by ring
  rw [e]
  refine Valuation.map_sub_lt _ (by rw [Valuation.map_neg]; exact h) ?_
  have h' := mul_lt_mul_of_le_left hA h2 hT
  rw [mul_one] at h'
  rwa [map_mul, mul_comm]

theorem close_cross_products_estimate {F : Type} [Field F] (w : Valuation F Γ) (T M : Γ) (hT : T ≠ 0)
    (hM : M ≠ 0) (n A C P R : F) (hP : w P = M) (h_inj_100 : w (R - P) < M) (h_loc_23078 : w A ≤ T)
    (h2 : w (n * R - P * A) < T * M) (h3 : w (n * P - R * C) < T * M) :
    w (n - A) < T ∧ w (n - C) < T := by
  have first_period_eq : (0 : Γ) < M := zero_lt_iff.2 hM
  have hR : w R = M := by
    have e : R = P + (R - P) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hP]; exact h_inj_100), hP]
  have hn : w n ≤ T := by
    have h1 : w (n * R) ≤ T * M := by
      have e : n * R = (n * R - P * A) + P * A := by ring
      rw [e]
      refine Valuation.map_add_le _ h2.le ?_
      rw [map_mul, hP, mul_comm M]
      exact mul_le_mul' h_loc_23078 le_rfl
    rw [map_mul, hR] at h1
    exact (mul_le_mul_iff_of_pos_right first_period_eq).1 h1
  have eval2_smul_of_is_homogeneous : w (n * (R - P)) < T * M := by
    rw [map_mul]; exact mul_lt_mul_of_le_left hn h_inj_100 hT
  constructor
  · have e : P * (n - A) = (n * R - P * A) - n * (R - P) := by ring
    have h : w (P * (n - A)) < T * M := by rw [e]; exact Valuation.map_sub_lt _ h2 eval2_smul_of_is_homogeneous
    rw [map_mul, hP, mul_comm T M] at h
    exact (mul_lt_mul_iff_of_pos_left first_period_eq).1 h
  · have e : R * (n - C) = (n * P - R * C) + n * (R - P) := by ring
    have h : w (R * (n - C)) < T * M := by rw [e]; exact Valuation.map_add_lt _ h3 eval2_smul_of_is_homogeneous
    rw [map_mul, hR, mul_comm T M] at h
    exact (mul_lt_mul_iff_of_pos_left first_period_eq).1 h
theorem delta_root_congruent_mod_maximal {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (ζ : F)
    (h2 : w 2 < 1) (h_le_6587 : (2 : F) ≠ 0) (hA : WeightedFiberEstimate 2 w δ) (hz : ζ ^ 8 = -1) :
    w (4 * δ ζ - ζ) < 1 := by
  have exists_norm_reduction : (0 : Γ) < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h_le_6587)
  have hmul : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
    intro g h; simpa only [Nat.cast_ofNat] using hA.mul g h
  have log_height_add_le_of_finrank_le : ∀ g h, w (δ (g + h) - δ g - δ h) ≤ w 2 * max (w g) (w h) := by
    intro g h; simpa only [Nat.cast_ofNat] using hA.add g h
  have hpr : w (δ 2 - 2) ≤ w 2 * w 2 := by simpa only [Nat.cast_ofNat] using hA.prime
  have hζ : w ζ = 1 := by
    have h_loc_9582 : w ζ ^ 8 = 1 ^ 8 := by rw [← map_pow, hz, Valuation.map_neg, map_one, one_pow]
    exact pow_left_injective (by norm_num) h_loc_9582
  have hι : w (ζ ^ 4) = 1 := by rw [map_pow, hζ, one_pow]
  have h_le_1573 : (1 + ζ ^ 4) * (1 + ζ ^ 4) = 2 * ζ ^ 4 := by linear_combination hz
  have hs : w (1 + ζ ^ 4) * w (1 + ζ ^ 4) = w 2 := by
    rw [← map_mul, h_le_1573, map_mul, hι, mul_one]
  have hs1 : w (1 + ζ ^ 4) ≤ 1 := Valuation.map_add_le _ (le_of_eq (map_one w)) (le_of_eq hι)
  have hs0 : w (1 + ζ ^ 4) < 1 := by
    by_contra h
    have h' : 1 ≤ w (1 + ζ ^ 4) := le_of_not_gt h
    have h'' := mul_le_mul' h' h'
    rw [one_mul, hs] at h''
    exact absurd h2 (not_lt.2 h'')
  have exists_normalized_moment_derivative : w (δ 1) ≤ w 2 := by
    have h := hmul 1 1
    rwa [show δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 by rw [mul_one]; ring, Valuation.map_neg,
      map_one, mul_one, mul_one] at h
  have e1 := hmul (1 + ζ ^ 4) (1 + ζ ^ 4)
  rw [h_le_1573, hs] at e1
  have e2 := log_height_add_le_of_finrank_le 1 (ζ ^ 4)
  rw [map_one, hι, max_self, mul_one] at e2
  have spe_100 := hmul 2 (ζ ^ 4)
  rw [hι, mul_one] at spe_100
  have key : 2 * ζ ^ 4 * (δ (ζ ^ 4) - 1) =
      (δ (2 * ζ ^ 4) - 2 * δ (ζ ^ 4) - ζ ^ 4 * δ 2) -
      (δ (2 * ζ ^ 4) - (1 + ζ ^ 4) * δ (1 + ζ ^ 4) - (1 + ζ ^ 4) * δ (1 + ζ ^ 4)) -
      2 * (1 + ζ ^ 4) * (δ (1 + ζ ^ 4) - δ 1 - δ (ζ ^ 4)) - 2 * (1 + ζ ^ 4) * δ 1 +
      ζ ^ 4 * (δ 2 - 2) := by ring
  have hb : w (2 * ζ ^ 4 * (δ (ζ ^ 4) - 1)) ≤ w 2 * w 2 := by
    rw [key]
    have t2 : w (2 * (1 + ζ ^ 4) * (δ (1 + ζ ^ 4) - δ 1 - δ (ζ ^ 4))) ≤ w 2 * w 2 := by
      rw [map_mul, map_mul]
      calc w 2 * w (1 + ζ ^ 4) * w (δ (1 + ζ ^ 4) - δ 1 - δ (ζ ^ 4)) ≤ w 2 * 1 * w 2 :=
            mul_le_mul' (mul_le_mul' le_rfl hs1) e2
        _ = w 2 * w 2 := by rw [mul_one]
    have matrix_submodule_bound_combined : w (2 * (1 + ζ ^ 4) * δ 1) ≤ w 2 * w 2 := by
      rw [map_mul, map_mul]
      calc w 2 * w (1 + ζ ^ 4) * w (δ 1) ≤ w 2 * 1 * w 2 :=
            mul_le_mul' (mul_le_mul' le_rfl hs1) exists_normalized_moment_derivative
        _ = w 2 * w 2 := by rw [mul_one]
    have integral_base_of_positive_level : w (ζ ^ 4 * (δ 2 - 2)) ≤ w 2 * w 2 := by rw [map_mul, hι, one_mul]; exact hpr
    exact Valuation.map_add_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _
      (Valuation.map_sub_le _ spe_100 e1) t2) matrix_submodule_bound_combined) integral_base_of_positive_level
  have hdi : w (δ (ζ ^ 4) - 1) ≤ w 2 := by
    rw [map_mul, map_mul, hι, mul_one] at hb
    exact (mul_le_mul_iff_of_pos_left exists_norm_reduction).1 hb
  have f1 := hmul ζ ζ
  simp only [hζ, mul_one] at f1
  have f2 := hmul (ζ * ζ) (ζ * ζ)
  rw [show ζ * ζ * (ζ * ζ) = ζ ^ 4 by ring] at f2
  simp only [map_mul, hζ, mul_one] at f2
  have h_le_5710 : w (1 - ζ ^ 4) < 1 := by
    rw [show 1 - ζ ^ 4 = 2 - (1 + ζ ^ 4) by ring]
    exact Valuation.map_sub_lt _ h2 hs0
  have grading_compatibility_of_conjugation : ζ ^ 3 * (4 * δ ζ - ζ) = (δ (ζ ^ 4) - 1) -
      (δ (ζ ^ 4) - ζ * ζ * δ (ζ * ζ) - ζ * ζ * δ (ζ * ζ)) -
      2 * (ζ * ζ) * (δ (ζ * ζ) - ζ * δ ζ - ζ * δ ζ) + (1 - ζ ^ 4) := by ring
  have hb2 : w (ζ ^ 3 * (4 * δ ζ - ζ)) < 1 := by
    rw [grading_compatibility_of_conjugation]
    have t1 : w (δ (ζ ^ 4) - 1) < 1 := lt_of_le_of_lt hdi h2
    have t2 : w (δ (ζ ^ 4) - ζ * ζ * δ (ζ * ζ) - ζ * ζ * δ (ζ * ζ)) < 1 :=
      lt_of_le_of_lt f2 h2
    have matrix_submodule_bound_combined : w (2 * (ζ * ζ) * (δ (ζ * ζ) - ζ * δ ζ - ζ * δ ζ)) < 1 := by
      simp only [map_mul, hζ, mul_one]
      exact mul_lt_one_of_nonneg_of_lt_one_left zero_le' h2 (le_of_lt (lt_of_le_of_lt f1 h2))
    exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (Valuation.map_sub_lt _ t1 t2) matrix_submodule_bound_combined) h_le_5710
  rwa [map_mul, map_pow, hζ, one_pow, one_mul] at hb2

theorem scaled_leibniz_error_lt {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (ζ x : F)
    (h2 : w 2 < 1) (hA : WeightedFiberEstimate 2 w δ) (hζ : w ζ = 1) (hx : w x ≠ 0) :
    w (4 * (δ (ζ * x) - ζ * δ x - x * δ ζ)) < w x := by
  have hm : w (δ (ζ * x) - ζ * δ x - x * δ ζ) ≤ w 2 * (w ζ * w x) := by
    simpa only [Nat.cast_ofNat] using hA.mul ζ x
  rw [hζ, one_mul] at hm
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    have h := mul_le_mul' h2.le h2.le
    rwa [one_mul] at h
  rw [map_mul]
  calc w 4 * w (δ (ζ * x) - ζ * δ x - x * δ ζ) ≤ 1 * (w 2 * w x) := mul_le_mul' h4 hm
    _ = w 2 * w x := one_mul _
    _ < 1 * w x := mul_lt_mul_of_pos_right h2 (zero_lt_iff.2 hx)
    _ = w x := one_mul _

theorem twist_zero_minor_transform {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : ∀ x, D (ζ * x) = ζ * D x) :
    m768693 D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 0 =
      ζ ^ 2 * (-(m768693 D δ (tra_100 0 a) 0) - tra_100 0 a 2 * exi_101 D (tra_100 0 a) 1 3) -
      ζ * (exi_101 D a 1 3 * (a 2 * (4 * δ ζ - ζ)) +
        exi_101 D a 1 2 * (4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) +
        exi_101 D a 2 3 * (4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ))) := by
  simp [m768693, row_100, Matrix.det_fin_three, Fin.succAbove, tra_100, exi_116, exi_101, hD]
  ring

theorem twist_one_minor_transform {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : ∀ x, D (ζ * x) = ζ * D x) :
    m768693 D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 1 =
      ζ * (m768693 D δ (tra_100 3 a) 0 - tra_100 3 a 2 * exi_101 D (tra_100 3 a) 1 3) +
      exi_101 D a 0 2 * (a 1 * (4 * δ ζ - ζ) + 4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ)) := by
  simp [m768693, row_100, Matrix.det_fin_three, Fin.succAbove, tra_100, exi_116, exi_101, hD]
  ring

theorem twist_two_minor_transform {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : ∀ x, D (ζ * x) = ζ * D x) :
    m768693 D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 2 =
      ζ ^ 2 * (-(m768693 D δ (tra_100 2 a) 0) - tra_100 2 a 2 * exi_101 D (tra_100 2 a) 1 3) +
      ζ * (exi_101 D a 1 3 * (a 0 * (4 * δ ζ - ζ)) +
        exi_101 D a 1 0 * (4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) +
        exi_101 D a 0 3 * (4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ))) := by
  simp [m768693, row_100, Matrix.det_fin_three, Fin.succAbove, tra_100, exi_116, exi_101, hD]
  ring

theorem twist_three_minor_transform {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : ∀ x, D (ζ * x) = ζ * D x) :
    m768693 D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 3 =
      ζ * (m768693 D δ (tra_100 1 a) 0 - tra_100 1 a 2 * exi_101 D (tra_100 1 a) 1 3) -
      exi_101 D a 0 2 * (a 3 * (4 * δ ζ - ζ) + 4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) := by
  simp [m768693, row_100, Matrix.det_fin_three, Fin.succAbove, tra_100, exi_116, exi_101, hD]
  ring

theorem directional_bound_of_correspondence_11 (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : LatticeSpanningWitness D S.wei_121 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.wei_121 a ^ 4)
    (hO : ¬ ∀ i j, S.wei_121 (a i - a j) < n746359 S.wei_121 a)
    (h_loc_7251 : ∀ i j, i ≠ j → max (S.wei_121 (a i)) (S.wei_121 (a j)) = n746359 S.wei_121 a)
    (hX : X = f670928 D S.wei_121 a ^ 2) (hjm : wei_130 D S.wei_121 S.δ0 a ≤ f670928 D S.wei_121 a)
    (h_loc_6260 : ∀ k, val_173 D S.wei_121 S.δ0 (tra_100 k a) ≤ S.wei_121 2 * f670928 D S.wei_121 a ^ 2)
    (szp_100 : ∀ i, S.wei_121 (a i) = n746359 S.wei_121 a)
    (h_loc_22034 : ∀ k, S.wei_121 (m768693 D S.δ0 (tra_100 k a) 0 ^ 2 +
        (tra_100 k a 2 * exi_101 D (tra_100 k a) 1 3) * (tra_100 k a 1 * exi_101 D (tra_100 k a) 2 3)) <
          f670928 D S.wei_121 a ^ 2 * n746359 S.wei_121 a ^ 6 ∧
      S.wei_121 (m768693 D S.δ0 (tra_100 k a) 0 * (tra_100 k a 0 ^ 4 - tra_100 k a 2 ^ 4) -
        (tra_100 k a 0 ^ 4 - tra_100 k a 1 ^ 4) * (tra_100 k a 2 * exi_101 D (tra_100 k a) 1 3)) <
          f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 7)
    (hlo_128 : ∀ k, S.wei_121 (m768693 D S.δ0 (tra_100 k a) 0 * (tra_100 k a 0 ^ 4 - tra_100 k a 1 ^ 4) -
        (tra_100 k a 0 ^ 4 - tra_100 k a 2 ^ 4) * (tra_100 k a 1 * exi_101 D (tra_100 k a) 2 3)) <
          f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 7) :
    S.wei_121 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4 := by
  set w := S.wei_121 with hw
  set δ := S.δ0 with hδ
  set ζ : F := algebraMap K F z with h_arg_9354
  set N := n746359 w a with h_loc_22791
  set E := f670928 D w a with h_loc_18443
  have h2 : w 2 < 1 := by simpa only [Nat.cast_ofNat] using S.small
  have h_le_6587 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have h_ne_zero_861 : WeightedFiberEstimate 2 w δ := S.mul_vec_projection
  have h_loc_18056 : ζ ^ 8 = -1 := by rw [h_arg_9354, ← map_pow, hz, map_neg, map_one]
  have hζ : w ζ = 1 := by
    have h_loc_9582 : w ζ ^ 8 = 1 ^ 8 := by rw [← map_pow, h_loc_18056, Valuation.map_neg, map_one, one_pow]
    exact pow_left_injective (by norm_num) h_loc_9582
  have h_loc_8592 : ∀ x, D (ζ * x) = ζ * D x := by
    intro x
    rw [Derivation.leibniz, h_arg_9354, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  have hN : N ≠ 0 := by rw [← szp_100 0]; exact (Valuation.ne_zero_iff w).2 (hs.ne 0)
  have mat_106 : ∀ i j, w (exi_101 D a i j) ≤ E * N ^ 2 := minor_le_derivative_bound_mul_norm_sq D w a hN
  have hE : E ≠ 0 := by
    intro h0
    have h := mat_106 0 1
    rw [h0, zero_mul] at h
    exact hs.mat_109 0 1 (by decide) ((Valuation.zero_iff w).1 (le_antisymm h zero_le'))
  have hT : E * N ^ 3 ≠ 0 := mul_ne_zero hE (pow_ne_zero 3 hN)
  have size_le_theta_pow : E * N ^ 3 = N * (E * N ^ 2) := by rw [mul_left_comm, ← pow_succ']
  have h_loc_21848 : w (a 1 ^ 4 - a 2 ^ 4) ≤ N ^ 4 :=
    Valuation.map_sub_le _ (le_of_eq (by rw [map_pow, szp_100 1]))
      (le_of_eq (by rw [map_pow, szp_100 2]))
  by_contra eva_108
  have hlt : w (a 1 ^ 4 - a 2 ^ 4) < N ^ 4 := lt_of_le_of_ne h_loc_21848 eva_108
  obtain ⟨hei_103, h_ne_143⟩ := directional_transformation_bound lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht ho hA hB hO h_loc_7251 hX
    hjm h_loc_6260 szp_100 h_loc_22034 hlo_128
  have h_loc_9978 : (0 : Γ) < N ^ 8 := zero_lt_iff.2 (pow_ne_zero _ hN)
  have hsq : w ((a 1 ^ 4 - a 2 ^ 4) ^ 2) < N ^ 8 := by
    rw [map_pow, show N ^ 8 = (N ^ 4) ^ 2 by rw [← pow_mul]]
    exact pow_lt_pow_left₀ hlt zero_le' two_ne_zero
  have hlo_166 : ∀ x y : F, w x = N → w y = N → w (2 * (x ^ 4 * y ^ 4)) < N ^ 8 := by
    intro x y hx hy
    rw [map_mul, map_mul, map_pow, map_pow, hx, hy, ← pow_add]
    calc w 2 * N ^ (4 + 4) < 1 * N ^ (4 + 4) := mul_lt_mul_of_pos_right h2 h_loc_9978
      _ = N ^ 8 := one_mul _
  have h_lt_1226 : w (a 1 ^ 8 + a 2 ^ 8) < N ^ 8 := by
    rw [show a 1 ^ 8 + a 2 ^ 8 = (a 1 ^ 4 - a 2 ^ 4) ^ 2 + 2 * (a 1 ^ 4 * a 2 ^ 4) by ring]
    exact Valuation.map_add_lt _ hsq (hlo_166 _ _ (szp_100 1) (szp_100 2))
  have h_loc_5483 : w (a 0 ^ 4 - a 3 ^ 4) < N ^ 4 := by
    have e : (a 0 ^ 4 - a 3 ^ 4) ^ 2 =
        (a 1 ^ 4 - a 2 ^ 4) ^ 2 + 2 * (a 1 ^ 4 * a 2 ^ 4) - 2 * (a 0 ^ 4 * a 3 ^ 4) := by
      linear_combination hs.eq
    have h : w ((a 0 ^ 4 - a 3 ^ 4) ^ 2) < N ^ 8 := by
      rw [e]
      exact Valuation.map_sub_lt _ (Valuation.map_add_lt _ hsq (hlo_166 _ _ (szp_100 1) (szp_100 2)))
        (hlo_166 _ _ (szp_100 0) (szp_100 3))
    rw [map_pow, show N ^ 8 = (N ^ 4) ^ 2 by rw [← pow_mul]] at h
    exact lt_of_pow_lt_pow_left₀ 2 zero_le' h
  have h23 : w (a 2 ^ 4 - a 3 ^ 4) = N ^ 4 := by
    have hl : w (a 0 ^ 4 - a 3 ^ 4) < w (a 0 ^ 4 - a 2 ^ 4) := by rw [h_ne_143]; exact h_loc_5483
    rw [show a 2 ^ 4 - a 3 ^ 4 = (a 0 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 2 ^ 4) by ring,
      w.map_sub_eq_of_lt_right hl, h_ne_143]
  have h_loc_6280 : ∀ transfer_of_algebraic_independent_images : Fin 4, w (tra_100 transfer_of_algebraic_independent_images a 0 ^ 4 - tra_100 transfer_of_algebraic_independent_images a 1 ^ 4) = N ^ 4 := by
    intro transfer_of_algebraic_independent_images
    fin_cases transfer_of_algebraic_independent_images <;> simp [tra_100, exi_116] <;>
      first | exact hei_103 | exact h23 | (rw [Valuation.map_sub_swap]; exact hei_103) |
        (rw [Valuation.map_sub_swap]; exact h23)
  have h_loc_17040 : ∀ transfer_of_algebraic_independent_images : Fin 4, w ((tra_100 transfer_of_algebraic_independent_images a 0 ^ 4 - tra_100 transfer_of_algebraic_independent_images a 2 ^ 4) -
      (tra_100 transfer_of_algebraic_independent_images a 0 ^ 4 - tra_100 transfer_of_algebraic_independent_images a 1 ^ 4)) < N ^ 4 := by
    intro transfer_of_algebraic_independent_images
    rw [show ∀ x y t : F, (x - t) - (x - y) = y - t from fun x y t => by ring]
    fin_cases transfer_of_algebraic_independent_images <;> simp [tra_100, exi_116] <;>
      first | exact hlt | exact h_loc_5483 | (rw [Valuation.map_sub_swap]; exact hlt) |
        (rw [Valuation.map_sub_swap]; exact h_loc_5483)
  have h_loc_21313 : ∀ transfer_of_algebraic_independent_images i, w (tra_100 transfer_of_algebraic_independent_images a i) = N := by
    intro transfer_of_algebraic_independent_images i
    obtain ⟨j, hj⟩ := transformed_entry_mem_range a transfer_of_algebraic_independent_images i
    rw [hj]; exact szp_100 j
  have h_le_416 : ∀ transfer_of_algebraic_independent_images i j, w (exi_101 D (tra_100 transfer_of_algebraic_independent_images a) i j) ≤ E * N ^ 2 := fun transfer_of_algebraic_independent_images =>
    wronskian_twist_bound D w a (tra_100 transfer_of_algebraic_independent_images a) hN (transformed_entry_mem_range a transfer_of_algebraic_independent_images)
  have h_loc_2316 : ∀ transfer_of_algebraic_independent_images, w (tra_100 transfer_of_algebraic_independent_images a 2 * exi_101 D (tra_100 transfer_of_algebraic_independent_images a) 1 3) ≤ E * N ^ 3 := fun transfer_of_algebraic_independent_images =>
    valuation_mul_le_cubic w _ _ N E (h_loc_21313 transfer_of_algebraic_independent_images 2) (h_le_416 transfer_of_algebraic_independent_images 1 3)
  have hrel : ∀ transfer_of_algebraic_independent_images, w (m768693 D δ (tra_100 transfer_of_algebraic_independent_images a) 0 - tra_100 transfer_of_algebraic_independent_images a 2 * exi_101 D (tra_100 transfer_of_algebraic_independent_images a) 1 3) <
      E * N ^ 3 ∧ w (m768693 D δ (tra_100 transfer_of_algebraic_independent_images a) 0 - tra_100 transfer_of_algebraic_independent_images a 1 * exi_101 D (tra_100 transfer_of_algebraic_independent_images a) 2 3) <
      E * N ^ 3 := by
    intro transfer_of_algebraic_independent_images
    have h_loc_14860 : E * N ^ 7 = E * N ^ 3 * N ^ 4 := by rw [mul_assoc, ← pow_add]
    have h2' := (h_loc_22034 transfer_of_algebraic_independent_images).2
    have h_loc_24669 := hlo_128 transfer_of_algebraic_independent_images
    rw [h_loc_14860] at h2' h_loc_24669
    exact close_cross_products_estimate w (E * N ^ 3) (N ^ 4) hT (pow_ne_zero _ hN) _ _ _ _ _ (h_loc_6280 transfer_of_algebraic_independent_images)
      (h_loc_17040 transfer_of_algebraic_independent_images) (h_loc_2316 transfer_of_algebraic_independent_images) h2' h_loc_24669
  have h_lt_622 : w (exi_101 D a 1 2) < E * N ^ 2 := by
    obtain ⟨h_loc_19417, h_ne_zero_802⟩ := hrel 0
    have e : a 3 * exi_101 D a 1 2 =
        (m768693 D δ (tra_100 0 a) 0 - tra_100 0 a 1 * exi_101 D (tra_100 0 a) 2 3) -
        (m768693 D δ (tra_100 0 a) 0 - tra_100 0 a 2 * exi_101 D (tra_100 0 a) 1 3) := by
      simp only [tra_100, exi_101, Matrix.cons_val_zero]; ring
    have h : w (a 3 * exi_101 D a 1 2) < E * N ^ 3 := by
      rw [e]; exact Valuation.map_sub_lt _ h_ne_zero_802 h_loc_19417
    rw [map_mul, szp_100 3, size_le_theta_pow] at h
    exact (mul_lt_mul_iff_of_pos_left (zero_lt_iff.2 hN)).1 h
  have h_lt_12 : w (exi_101 D a 0 3) < E * N ^ 2 := by
    obtain ⟨hA1, integral_finset⟩ := hrel 1
    have e : a 2 * exi_101 D a 0 3 =
        (m768693 D δ (tra_100 1 a) 0 - tra_100 1 a 1 * exi_101 D (tra_100 1 a) 2 3) -
        (m768693 D δ (tra_100 1 a) 0 - tra_100 1 a 2 * exi_101 D (tra_100 1 a) 1 3) := by
      simp [tra_100, exi_101]; ring
    have h : w (a 2 * exi_101 D a 0 3) < E * N ^ 3 := by
      rw [e]; exact Valuation.map_sub_lt _ integral_finset hA1
    rw [map_mul, szp_100 2, size_le_theta_pow] at h
    exact (mul_lt_mul_iff_of_pos_left (zero_lt_iff.2 hN)).1 h
  have hu : w (4 * δ ζ - ζ) < 1 := delta_root_congruent_mod_maximal w δ ζ h2 h_le_6587 h_ne_zero_861 h_loc_18056
  have hr1 : w (4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ)) < N := by
    rw [← szp_100 1]
    exact scaled_leibniz_error_lt w δ ζ (a 1) h2 h_ne_zero_861 hζ (by rw [szp_100 1]; exact hN)
  have h_lt_28 : w (4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) < N := by
    rw [← szp_100 3]
    exact scaled_leibniz_error_lt w δ ζ (a 3) h2 h_ne_zero_861 hζ (by rw [szp_100 3]; exact hN)
  have hau : ∀ i, w (a i * (4 * δ ζ - ζ)) < N := fun i =>
    valuation_mul_lt_of_lt_one w _ _ N hN (szp_100 i) hu
  have cont_diff_at_smul_fderiv_apply : ∀ x y : F, w x ≤ E * N ^ 2 → w y < N → w (x * y) < E * N ^ 3 :=
    fun x y => valuation_mul_lt_cubic w x y N E hE hN
  have hz2 : ∀ x : F, w (ζ ^ 2 * x) = w x := fun x => by rw [map_mul, map_pow, hζ, one_pow, one_mul]
  have coordinate_height_bound_one : ∀ x : F, w (ζ * x) = w x := fun x => by rw [map_mul, hζ, one_mul]
  have hm0 : w (m768693 D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 0) < E * N ^ 3 := by
    rw [twist_zero_minor_transform D δ a ζ h_loc_8592]
    refine Valuation.map_sub_lt _ ?_ ?_
    · rw [hz2]; exact valuation_neg_sub_lt_of_sub_lt w _ _ _ h2 hT (hrel 0).1 (h_loc_2316 0)
    · rw [coordinate_height_bound_one]
      exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (cont_diff_at_smul_fderiv_apply _ _ (mat_106 1 3) (hau 2))
        (cont_diff_at_smul_fderiv_apply _ _ (mat_106 1 2) h_lt_28)) (cont_diff_at_smul_fderiv_apply _ _ (mat_106 2 3) hr1)
  have hm1 : w (m768693 D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 1) < E * N ^ 3 := by
    rw [twist_one_minor_transform D δ a ζ h_loc_8592]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [coordinate_height_bound_one]; exact (hrel 3).1
    · exact cont_diff_at_smul_fderiv_apply _ _ (mat_106 0 2) (Valuation.map_add_lt _ (hau 1) hr1)
  have par_101 : w (m768693 D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 2) < E * N ^ 3 := by
    rw [twist_two_minor_transform D δ a ζ h_loc_8592]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [hz2]; exact valuation_neg_sub_lt_of_sub_lt w _ _ _ h2 hT (hrel 2).1 (h_loc_2316 2)
    · rw [coordinate_height_bound_one]
      exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (cont_diff_at_smul_fderiv_apply _ _ (mat_106 1 3) (hau 0))
        (cont_diff_at_smul_fderiv_apply _ _ (mat_106 1 0) h_lt_28)) (cont_diff_at_smul_fderiv_apply _ _ (mat_106 0 3) hr1)
  have thr_100 : w (m768693 D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 3) < E * N ^ 3 := by
    rw [twist_three_minor_transform D δ a ζ h_loc_8592]
    refine Valuation.map_sub_lt _ ?_ ?_
    · rw [coordinate_height_bound_one]; exact (hrel 1).1
    · exact cont_diff_at_smul_fderiv_apply _ _ (mat_106 0 2) (Valuation.map_add_lt _ (hau 3) h_lt_28)
  apply ho.1
  refine ⟨(2, false), ?_⟩
  have hch : exi_103 a ζ (2, false) = ![a 0, ζ * a 3, a 2, ζ * a 1] := rfl
  rw [hch]
  set b : Fin 4 → F := ![a 0, ζ * a 3, a 2, ζ * a 1] with h_arg_12842
  have h_le_3292 : ∀ i, w (b i) = N := by
    intro i
    fin_cases i <;> simp [h_arg_12842, coordinate_height_bound_one, szp_100]
  have h_loc_5200 : n746359 w b = N := tuple_height_of_equal_values w b N h_le_3292
  have hem : e721402 w b = 1 := normalized_ratio_of_equal_values w b N h_le_3292 hN
  have h_loc_13543 : ∀ i, w (exi_116 b i) = N := by
    intro i
    fin_cases i <;> simp [exi_116, h_le_3292]
  have h_ne_zero_817 : ∀ i, D ((![1, ζ, 1, ζ] : Fin 4 → F) i) = 0 := by
    intro i
    fin_cases i <;> simp [h_arg_9354]
  have hc1 : ∀ i, w ((![1, ζ, 1, ζ] : Fin 4 → F) i) = 1 := by
    intro i
    fin_cases i <;> simp [hζ]
  have h_loc_11807 : ∀ i, (![0, 3, 2, 1] : Fin 4 → Fin 4) ((![0, 3, 2, 1] : Fin 4 → Fin 4) i) = i := by
    intro i
    fin_cases i <;> rfl
  have hbf : b =
      fun k => (![1, ζ, 1, ζ] : Fin 4 → F) k * a ((![0, 3, 2, 1] : Fin 4 → Fin 4) k) := by
    rw [h_arg_12842]
    funext k
    fin_cases k <;> simp
  have hwb : ∀ i j, w (exi_101 D b i j) =
      w (exi_101 D a ((![0, 3, 2, 1] : Fin 4 → Fin 4) i) ((![0, 3, 2, 1] : Fin 4 → Fin 4) j)) := by
    intro i j
    rw [hbf, wronskian_smul_comp D a _ _ h_ne_zero_817, map_mul, map_mul, hc1, hc1, one_mul, one_mul]
  have h_le_1628 : ∀ i j, w (exi_101 D b i j) ≤ f670928 D w b * N ^ 2 := by
    intro i j
    rw [← h_loc_5200]
    exact minor_le_derivative_bound_mul_norm_sq D w b (by rw [h_loc_5200]; exact hN) i j
  have h_loc_3752 : E ≤ f670928 D w b := by
    refine differential_height_le_of_wronskians D w a (f670928 D w b) hN fun i j => ?_
    have h := h_le_1628 ((![0, 3, 2, 1] : Fin 4 → Fin 4) i) ((![0, 3, 2, 1] : Fin 4 → Fin 4) j)
    rwa [hwb, h_loc_11807, h_loc_11807] at h
  have hnn : o153732 D w b < f670928 D w b := by
    unfold o153732
    rw [h_loc_5200, div_lt_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 hN)), hwb, hwb]
    have h21 : w (exi_101 D a 2 1) = w (exi_101 D a 1 2) := by
      rw [show exi_101 D a 2 1 = -exi_101 D a 1 2 by unfold exi_101; ring, Valuation.map_neg]
    refine max_lt ?_ ?_
    · exact lt_of_lt_of_le (show w (exi_101 D a 0 3) < E * N ^ 2 from h_lt_12) (mul_le_mul' h_loc_3752 le_rfl)
    · refine lt_of_lt_of_le ?_ (mul_le_mul' h_loc_3752 le_rfl)
      show w (exi_101 D a 2 1) < E * N ^ 2
      rw [h21]; exact h_lt_622
  have h_lt_1301 : wei_130 D w δ b < f670928 D w b := by
    refine lt_of_lt_of_le ?_ h_loc_3752
    unfold wei_130
    rw [Finset.sup_lt_iff (lt_of_le_of_lt bot_le (zero_lt_iff.2 hE))]
    intro k _
    unfold exi_136
    rw [h_loc_5200, div_lt_iff₀ (zero_lt_iff.2 (pow_ne_zero 3 hN))]
    fin_cases k
    · exact hm0
    · exact hm1
    · exact par_101
    · exact thr_100
  unfold measure_regular_on
  rw [if_neg (by rw [hem]; exact lt_irrefl 1)]
  refine ⟨normalized_ratio_of_equal_values w (exi_116 b) N h_loc_13543 hN, ?_, hnn, h_lt_1301⟩
  unfold o097893
  rw [h_loc_5200, div_lt_one₀ h_loc_9978]
  have hbe : loc_100 b = a 1 ^ 8 + a 2 ^ 8 := by
    show a 0 ^ 8 - (ζ * a 3) ^ 8 = a 1 ^ 8 + a 2 ^ 8
    rw [mul_pow, h_loc_18056]
    linear_combination hs.eq
  rw [hbe]
  exact h_lt_1226

theorem mul_lt_mul_of_lt_right {a b c d : Γ} (h1 : a ≤ b) (h2 : c < d) (hb : b ≠ 0) :
    a * c < b * d :=
  lt_of_le_of_lt (mul_le_mul' h1 (le_refl c)) (mul_lt_mul_of_pos_left h2 (zero_lt_iff.mpr hb))

theorem lt_of_mul_lt_mul_left_nonzero {a c d : Γ} (h : a * c < a * d) (ha : a ≠ 0) : c < d :=
  lt_of_mul_lt_mul_of_le₀ h (zero_lt_iff.mpr ha) le_rfl

theorem valuation_two_mul_lt_1 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    {y : F} {M : Γ} (hy : w y ≤ M) (hM : M ≠ 0) : w (2 * y) < M := by
  rw [map_mul]
  calc w 2 * w y < 1 * M := by
        rw [mul_comm (w 2), mul_comm 1]; exact mul_lt_mul_of_lt_right hy h2 hM
    _ = M := one_mul M

theorem valuation_square_perturbation {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    {X Q y : F} {M : Γ} (hM : M ≠ 0) (hQ : w Q = M ^ 4) (hy : w y ≤ M ^ 8)
    (hX : X - Q ^ 2 = 2 * y) : w X = M ^ 8 := by
  have h_le_3344 : w (Q ^ 2) = M ^ 8 := by rw [map_pow, hQ, ← pow_mul]
  rw [← h_le_3344]
  apply Valuation.map_eq_of_sub_lt
  rw [hX, h_le_3344]
  exact valuation_two_mul_lt_1 w h2 hy (pow_ne_zero _ hM)

theorem valuation_approximation_transfer {F : Type} [Field F] (w : Valuation F Γ) {x y U V e : F}
    {M E : Γ} (hU : w U = M) (hV : w V = M) (hM : M ≠ 0)
    (hs : w (x * U - y * V) < E * M) (hx : w (x - e * V) < E) : w (y - e * U) < E := by
  have local_valuation_transfer_of_variable_family : V * (y - e * U) = U * (x - e * V) - (x * U - y * V) := by ring
  have h1 : w (U * (x - e * V)) < M * E := by
    rw [map_mul, hU]; exact mul_lt_mul_of_pos_left hx (zero_lt_iff.mpr hM)
  have h2 : w (V * (y - e * U)) < M * E := by
    rw [local_valuation_transfer_of_variable_family]; exact Valuation.map_sub_lt _ h1 (by rw [mul_comm M E]; exact hs)
  rw [map_mul, hV] at h2
  exact lt_of_mul_lt_mul_left_nonzero (by simpa using h2) hM

theorem neg_sub_mul_lt {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    {x e U : F} {E : Γ} (hE : E ≠ 0) (he : w e * w U ≤ E) (hx : w (x - e * U) < E) :
    w (-x - e * U) < E := by
  have local_valuation_transfer_of_variable_family : -x - e * U = -(x - e * U) - 2 * (e * U) := by ring
  rw [local_valuation_transfer_of_variable_family]
  refine Valuation.map_sub_lt _ (by rw [Valuation.map_neg]; exact hx) ?_
  exact valuation_two_mul_lt_1 w h2 (by rw [map_mul]; exact he) hE

theorem local_linear_approximation_estimate {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    {x y e small_range_measure_transfer general_position_polynomial_transform h_loc_6929 : F} {E : Γ} (hE : E ≠ 0) (he : w e * w general_position_polynomial_transform ≤ E)
    (hx : w (x - e * (small_range_measure_transfer + general_position_polynomial_transform)) < E) (hy : w (y - e * (general_position_polynomial_transform + h_loc_6929)) < E) :
    w (x + y - e * (small_range_measure_transfer + h_loc_6929)) < E := by
  have local_valuation_transfer_of_variable_family : x + y - e * (small_range_measure_transfer + h_loc_6929) =
      (x - e * (small_range_measure_transfer + general_position_polynomial_transform)) + (y - e * (general_position_polynomial_transform + h_loc_6929)) + 2 * (e * general_position_polynomial_transform) := by ring
  rw [local_valuation_transfer_of_variable_family]
  exact Valuation.map_add_lt _ (Valuation.map_add_lt _ hx hy)
    (valuation_two_mul_lt_1 w h2 (by rw [map_mul]; exact he) hE)

theorem quadruple_valuation_comparison {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    (x0 x1 deformed_anticommutator cubic_parameter_bound h_loc_5370 h_le_8510 n : F) {N E : Γ} (hN : N ≠ 0) (hE : E ≠ 0)
    (hx0 : w x0 = N) (hx1 : w x1 = N) (hx2 : w deformed_anticommutator = N) (hx3 : w cubic_parameter_bound = N)
    (heq : x0 ^ 8 + cubic_parameter_bound ^ 8 = x1 ^ 8 + deformed_anticommutator ^ 8)
    (h_le_6195 : w h_loc_5370 ≤ E * N ^ 2) (h_loc_6044 : w h_le_8510 ≤ E * N ^ 2)
    (h1 : w (n * (x0 ^ 4 - deformed_anticommutator ^ 4) - (x0 ^ 4 - x1 ^ 4) * (deformed_anticommutator * h_loc_5370)) < E * N ^ 7)
    (h3 : w (n * (x0 ^ 4 - x1 ^ 4) - (x0 ^ 4 - deformed_anticommutator ^ 4) * (x1 * h_le_8510)) < E * N ^ 7) :
    w (h_loc_5370 / (x1 * cubic_parameter_bound) * (deformed_anticommutator ^ 8 + cubic_parameter_bound ^ 8) - h_le_8510 / (deformed_anticommutator * cubic_parameter_bound) * (x1 ^ 8 + cubic_parameter_bound ^ 8)) <
      E * N ^ 8 := by
  have eva_108 : ∀ {x : F}, w x = N → x ≠ 0 := fun hx h0 => hN (by rw [← hx, h0, map_zero])
  have h4 : ∀ {x : F}, w x = N → w (x ^ 4) = N ^ 4 := fun hx => by rw [map_pow, hx]
  have h_loc_9582 : ∀ {x : F}, w x = N → w (x ^ 8) = N ^ 8 := fun hx => by rw [map_pow, hx]
  have hm : ∀ {x y : F}, w x = N → w y = N → w (x ^ 4 * y ^ 4) = N ^ 8 := fun hx hy => by
    rw [map_mul, h4 hx, h4 hy, ← pow_add]
  have hP : w (x0 ^ 4 - x1 ^ 4) ≤ N ^ 4 := Valuation.map_sub_le _ (h4 hx0).le (h4 hx1).le
  have hR : w (x0 ^ 4 - deformed_anticommutator ^ 4) ≤ N ^ 4 := Valuation.map_sub_le _ (h4 hx0).le (h4 hx2).le
  have h_le_6454 : w (x0 ^ 4 * x1 ^ 4 + cubic_parameter_bound ^ 8 - x1 ^ 8) ≤ N ^ 8 :=
    Valuation.map_sub_le _ (Valuation.map_add_le _ (hm hx0 hx1).le (h_loc_9582 hx3).le) (h_loc_9582 hx1).le
  have h_le_5311 : w (x0 ^ 4 * deformed_anticommutator ^ 4 + cubic_parameter_bound ^ 8 - deformed_anticommutator ^ 8) ≤ N ^ 8 :=
    Valuation.map_sub_le _ (Valuation.map_add_le _ (hm hx0 hx2).le (h_loc_9582 hx3).le) (h_loc_9582 hx2).le
  have hA : w (deformed_anticommutator * h_loc_5370) ≤ E * N ^ 3 := by
    rw [map_mul, hx2]
    calc N * w h_loc_5370 ≤ N * (E * N ^ 2) := mul_le_mul' (le_refl N) h_le_6195
      _ = E * N ^ 3 := by rw [mul_left_comm, ← pow_succ']
  have hC : w (x1 * h_le_8510) ≤ E * N ^ 3 := by
    rw [map_mul, hx1]
    calc N * w h_le_8510 ≤ N * (E * N ^ 2) := mul_le_mul' (le_refl N) h_loc_6044
      _ = E * N ^ 3 := by rw [mul_left_comm, ← pow_succ']
  have int_109 : w (deformed_anticommutator * h_loc_5370 * (x0 ^ 4 * x1 ^ 4 + cubic_parameter_bound ^ 8 - x1 ^ 8) -
      x1 * h_le_8510 * (x0 ^ 4 * deformed_anticommutator ^ 4 + cubic_parameter_bound ^ 8 - deformed_anticommutator ^ 8)) ≤ E * N ^ 11 := by
    have h_loc_8636 : E * N ^ 3 * N ^ 8 = E * N ^ 11 := by rw [mul_assoc, ← pow_add]
    apply Valuation.map_sub_le
    · rw [map_mul, ← h_loc_8636]; exact mul_le_mul' hA h_le_6454
    · rw [map_mul, ← h_loc_8636]; exact mul_le_mul' hC h_le_5311
  have h_loc_8636 : N ^ 4 * (E * N ^ 7) = E * N ^ 11 := by rw [mul_left_comm, ← pow_add]
  have h_loc_13491 : E * N ^ 11 ≠ 0 := mul_ne_zero hE (pow_ne_zero _ hN)
  have hX : w (deformed_anticommutator * h_loc_5370 * (deformed_anticommutator ^ 8 + cubic_parameter_bound ^ 8) - x1 * h_le_8510 * (x1 ^ 8 + cubic_parameter_bound ^ 8)) < E * N ^ 11 := by
    have local_valuation_transfer_of_variable_family : deformed_anticommutator * h_loc_5370 * (deformed_anticommutator ^ 8 + cubic_parameter_bound ^ 8) - x1 * h_le_8510 * (x1 ^ 8 + cubic_parameter_bound ^ 8) =
        -(x0 ^ 4 - x1 ^ 4) * (n * (x0 ^ 4 - deformed_anticommutator ^ 4) - (x0 ^ 4 - x1 ^ 4) * (deformed_anticommutator * h_loc_5370)) +
        (x0 ^ 4 - deformed_anticommutator ^ 4) * (n * (x0 ^ 4 - x1 ^ 4) - (x0 ^ 4 - deformed_anticommutator ^ 4) * (x1 * h_le_8510)) +
        2 * (deformed_anticommutator * h_loc_5370 * (x0 ^ 4 * x1 ^ 4 + cubic_parameter_bound ^ 8 - x1 ^ 8) -
          x1 * h_le_8510 * (x0 ^ 4 * deformed_anticommutator ^ 4 + cubic_parameter_bound ^ 8 - deformed_anticommutator ^ 8)) := by
      linear_combination (x1 * h_le_8510 - deformed_anticommutator * h_loc_5370) * heq
    rw [local_valuation_transfer_of_variable_family]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) (valuation_two_mul_lt_1 w h2 int_109 h_loc_13491)
    · rw [map_mul, Valuation.map_neg, ← h_loc_8636]
      exact mul_lt_mul_of_lt_right hP h1 (pow_ne_zero _ hN)
    · rw [map_mul, ← h_loc_8636]
      exact mul_lt_mul_of_lt_right hR h3 (pow_ne_zero _ hN)
  have height_ratio_le : (h_loc_5370 / (x1 * cubic_parameter_bound) * (deformed_anticommutator ^ 8 + cubic_parameter_bound ^ 8) - h_le_8510 / (deformed_anticommutator * cubic_parameter_bound) * (x1 ^ 8 + cubic_parameter_bound ^ 8)) *
      (x1 * deformed_anticommutator * cubic_parameter_bound) = deformed_anticommutator * h_loc_5370 * (deformed_anticommutator ^ 8 + cubic_parameter_bound ^ 8) - x1 * h_le_8510 * (x1 ^ 8 + cubic_parameter_bound ^ 8) := by
    field_simp [eva_108 hx1, eva_108 hx2, eva_108 hx3]
  have h_le_4175 : w (x1 * deformed_anticommutator * cubic_parameter_bound) = N ^ 3 := by
    rw [map_mul, map_mul, hx1, hx2, hx3, pow_three, mul_assoc]
  rw [← height_ratio_le, map_mul, h_le_4175] at hX
  apply lt_of_mul_lt_mul_left_nonzero (a := N ^ 3) _ (pow_ne_zero _ hN)
  have spe_100 : N ^ 3 * (E * N ^ 8) = E * N ^ 11 := by rw [mul_left_comm, ← pow_add]
  rw [spe_100, mul_comm (N ^ 3)]
  exact hX

theorem directional_bound_of_correspondence_30 (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : LatticeSpanningWitness D S.wei_121 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.wei_121 a ^ 4)
    (hO : ¬ ∀ i j, S.wei_121 (a i - a j) < n746359 S.wei_121 a)
    (h_loc_7251 : ∀ i j, i ≠ j → max (S.wei_121 (a i)) (S.wei_121 (a j)) = n746359 S.wei_121 a)
    (hX : X = f670928 D S.wei_121 a ^ 2) (hjm : wei_130 D S.wei_121 S.δ0 a ≤ f670928 D S.wei_121 a)
    (h_loc_6260 : ∀ k, val_173 D S.wei_121 S.δ0 (tra_100 k a) ≤ S.wei_121 2 * f670928 D S.wei_121 a ^ 2)
    (szp_100 : ∀ i, S.wei_121 (a i) = n746359 S.wei_121 a)
    (h_loc_22034 : ∀ k, S.wei_121 (m768693 D S.δ0 (tra_100 k a) 0 ^ 2 +
        (tra_100 k a 2 * exi_101 D (tra_100 k a) 1 3) * (tra_100 k a 1 * exi_101 D (tra_100 k a) 2 3)) <
          f670928 D S.wei_121 a ^ 2 * n746359 S.wei_121 a ^ 6 ∧
      S.wei_121 (m768693 D S.δ0 (tra_100 k a) 0 * (tra_100 k a 0 ^ 4 - tra_100 k a 2 ^ 4) -
        (tra_100 k a 0 ^ 4 - tra_100 k a 1 ^ 4) * (tra_100 k a 2 * exi_101 D (tra_100 k a) 1 3)) <
          f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 7)
    (hlo_128 : ∀ k, S.wei_121 (m768693 D S.δ0 (tra_100 k a) 0 * (tra_100 k a 0 ^ 4 - tra_100 k a 1 ^ 4) -
        (tra_100 k a 0 ^ 4 - tra_100 k a 2 ^ 4) * (tra_100 k a 1 * exi_101 D (tra_100 k a) 2 3)) <
          f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 7)
    (h1 : S.wei_121 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.wei_121 a ^ 4 ∧ S.wei_121 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4 ∧
      S.wei_121 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4) :
    ∃ e : F, S.wei_121 e * n746359 S.wei_121 a ^ 8 = f670928 D S.wei_121 a ∧ ∀ i j, i ≠ j → S.wei_121 (a i) = n746359 S.wei_121 a →
      S.wei_121 (a j) = n746359 S.wei_121 a → S.wei_121 (a i ^ 8 + a j ^ 8) = n746359 S.wei_121 a ^ 8 ∧
        S.wei_121 (exi_101 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.wei_121 a := by
  have h2 : S.wei_121 2 < 1 := by simpa using S.small
  set N := n746359 S.wei_121 a with h_loc_1758
  set E := f670928 D S.wei_121 a with h_le_3797
  have hN : N ≠ 0 := by rw [← szp_100 0]; exact (Valuation.ne_zero_iff _).mpr (hs.ne 0)
  have hsup : E * N ^ 2 = Finset.univ.sup fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D a q.1 q.2) := by
    have hle_121 : E = (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D a q.1 q.2)) / N ^ 2 := rfl
    rw [hle_121]; exact div_mul_cancel₀ _ (pow_ne_zero _ hN)
  have mat_106 : ∀ i j, S.wei_121 (exi_101 D a i j) ≤ E * N ^ 2 := fun i j => by
    rw [hsup]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hE : E ≠ 0 := by
    intro h0
    have hei_103 := mat_106 0 1
    rw [h0, zero_mul] at hei_103
    exact hs.mat_109 0 1 (by decide) ((Valuation.zero_iff _).mp (le_antisymm hei_103 zero_le'))
  have h4 : ∀ i, S.wei_121 (a i ^ 4) = N ^ 4 := fun i => by rw [map_pow, szp_100]
  have h_loc_9582 : ∀ i, S.wei_121 (a i ^ 8) = N ^ 8 := fun i => by rw [map_pow, szp_100]
  have hm : ∀ i j, S.wei_121 (a i ^ 4 * a j ^ 4) = N ^ 8 := fun i j => by
    rw [map_mul, h4, h4, ← pow_add]
  have h_loc_3347 : S.wei_121 (a 0 ^ 8 + a 1 ^ 8) = N ^ 8 :=
    valuation_square_perturbation S.wei_121 h2 hN h1.1 (hm 0 1).le (by ring)
  have h_le_2624 : S.wei_121 (a 2 ^ 8 + a 3 ^ 8) = N ^ 8 :=
    valuation_square_perturbation S.wei_121 h2 hN h1.1
      (Valuation.map_sub_le _ (Valuation.map_add_le _ (hm 0 1).le (h_loc_9582 3).le) (h_loc_9582 1).le)
      (by linear_combination (-1 : F) * hs.eq)
  have h_loc_22493 : S.wei_121 (a 0 ^ 8 + a 2 ^ 8) = N ^ 8 :=
    valuation_square_perturbation S.wei_121 h2 hN h1.2.1 (hm 0 2).le (by ring)
  have h_loc_15914 : S.wei_121 (a 1 ^ 8 + a 3 ^ 8) = N ^ 8 :=
    valuation_square_perturbation S.wei_121 h2 hN h1.2.1
      (Valuation.map_sub_le _ (Valuation.map_add_le _ (hm 0 2).le (h_loc_9582 3).le) (h_loc_9582 2).le)
      (by linear_combination (-1 : F) * hs.eq)
  have h_loc_23698 : S.wei_121 (a 1 ^ 8 + a 2 ^ 8) = N ^ 8 :=
    valuation_square_perturbation S.wei_121 h2 hN h1.2.2 (hm 1 2).le (by ring)
  have h_loc_1595 : S.wei_121 (a 0 ^ 8 + a 3 ^ 8) = N ^ 8 :=
    valuation_square_perturbation S.wei_121 h2 hN h1.2.2 (hm 1 2).le (by linear_combination hs.eq)
  have hu : ∀ i j, i ≠ j → S.wei_121 (a i ^ 8 + a j ^ 8) = N ^ 8 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | assumption
        | (rw [add_comm]; assumption)
  obtain ⟨L, hL⟩ : ∃ L : Fin 4 → Fin 4 → F, ∀ i j, L i j = exi_101 D a i j / (a i * a j) :=
    ⟨_, fun _ _ => rfl⟩
  have h_lt_372 : ∀ i j, L j i = -L i j := fun i j => by
    rw [hL, hL]; simp only [exi_101]; field_simp [hs.ne i, hs.ne j]; ring
  have h_loc_14208 : ∀ i j k, L i j + L j k = L i k := fun i j k => by
    rw [hL, hL, hL]; simp only [exi_101]; field_simp [hs.ne i, hs.ne j, hs.ne k]; ring
  have h_ne_zero_826 : a 1 ^ 8 + a 3 ^ 8 ≠ 0 :=
    (Valuation.ne_zero_iff _).mp (by rw [h_loc_15914]; exact pow_ne_zero _ hN)
  obtain ⟨e, he⟩ : ∃ e : F, e = L 1 3 / (a 1 ^ 8 + a 3 ^ 8) := ⟨_, rfl⟩
  have hme_113 : e * (a 1 ^ 8 + a 3 ^ 8) = L 1 3 := by rw [he]; exact div_mul_cancel₀ _ h_ne_zero_826
  have h_loc_9697 : S.wei_121 (L 1 3) ≤ E := by
    have hp : L 1 3 * (a 1 * a 3) = exi_101 D a 1 3 := by
      rw [hL]; exact div_mul_cancel₀ _ (mul_ne_zero (hs.ne 1) (hs.ne 3))
    have hw : S.wei_121 (L 1 3) * N ^ 2 ≤ E * N ^ 2 := by
      have hq : S.wei_121 (L 1 3) * N ^ 2 = S.wei_121 (exi_101 D a 1 3) := by
        rw [← hp, map_mul, map_mul, szp_100, szp_100, sq]
      rw [hq]; exact mat_106 1 3
    by_contra hlt
    rw [not_le] at hlt
    exact absurd hw (not_le.mpr (mul_lt_mul_of_pos_right hlt (zero_lt_iff.mpr (pow_ne_zero _ hN))))
  have hle : S.wei_121 e * N ^ 8 ≤ E := by rw [← h_loc_15914, ← map_mul, hme_113]; exact h_loc_9697
  have h_le_6636 : ∀ i, S.wei_121 e * S.wei_121 (a i ^ 8) ≤ E := fun i => by rw [h_loc_9582]; exact hle
  have h_le_2324 : ∀ i j, i ≠ j → S.wei_121 e * S.wei_121 (a i ^ 8 + a j ^ 8) ≤ E := fun i j hij => by
    rw [hu i j hij]; exact hle
  have h_loc_9978 : N ^ 8 ≠ 0 := pow_ne_zero _ hN
  have h_lt_155 : S.wei_121 (L 1 3 - e * (a 1 ^ 8 + a 3 ^ 8)) < E := by
    rw [hme_113, sub_self, map_zero]; exact zero_lt_iff.mpr hE
  have c0 := quadruple_valuation_comparison S.wei_121 h2 (a 0) (a 1) (a 2) (a 3) (exi_101 D a 1 3) (exi_101 D a 2 3)
    (m768693 D S.δ0 a 0) hN hE (szp_100 0) (szp_100 1) (szp_100 2) (szp_100 3) hs.eq (mat_106 1 3) (mat_106 2 3)
    (h_loc_22034 0).2 (hlo_128 0)
  rw [← hL, ← hL] at c0
  have h_lt_796 : S.wei_121 (L 2 3 - e * (a 2 ^ 8 + a 3 ^ 8)) < E :=
    valuation_approximation_transfer S.wei_121 h_le_2624 h_loc_15914 h_loc_9978 c0 h_lt_155
  have h_lt_95 : S.wei_121 (L 3 2 - e * (a 3 ^ 8 + a 2 ^ 8)) < E := by
    have := neg_sub_mul_lt S.wei_121 h2 hE (h_le_2324 2 3 (by decide)) h_lt_796
    rwa [← h_lt_372, add_comm] at this
  have c1 := quadruple_valuation_comparison S.wei_121 h2 (a 1) (a 0) (a 3) (a 2) (exi_101 D a 0 2) (exi_101 D a 3 2)
    (m768693 D S.δ0 (tra_100 1 a) 0) hN hE (szp_100 1) (szp_100 0) (szp_100 3) (szp_100 2)
    (by linear_combination (-1 : F) * hs.eq) (mat_106 0 2) (mat_106 3 2) (h_loc_22034 1).2 (hlo_128 1)
  rw [← hL, ← hL, Valuation.map_sub_swap] at c1
  have h_lt_761 : S.wei_121 (L 0 2 - e * (a 0 ^ 8 + a 2 ^ 8)) < E :=
    valuation_approximation_transfer S.wei_121 h_loc_22493 (by rw [add_comm]; exact h_le_2624) h_loc_9978 c1 h_lt_95
  have h_lt_108 : S.wei_121 (L 1 2 - e * (a 1 ^ 8 + a 2 ^ 8)) < E := by
    rw [← h_loc_14208 1 3 2]; exact local_linear_approximation_estimate S.wei_121 h2 hE (h_le_6636 3) h_lt_155 h_lt_95
  have h_lt_313 : S.wei_121 (L 2 1 - e * (a 2 ^ 8 + a 1 ^ 8)) < E := by
    have := neg_sub_mul_lt S.wei_121 h2 hE (h_le_2324 1 2 (by decide)) h_lt_108
    rwa [← h_lt_372, add_comm] at this
  have h_lt_1296 : S.wei_121 (L 0 3 - e * (a 0 ^ 8 + a 3 ^ 8)) < E := by
    rw [← h_loc_14208 0 2 3]; exact local_linear_approximation_estimate S.wei_121 h2 hE (h_le_6636 2) h_lt_761 h_lt_796
  have h_lt_695 : S.wei_121 (L 0 1 - e * (a 0 ^ 8 + a 1 ^ 8)) < E := by
    rw [← h_loc_14208 0 2 1]; exact local_linear_approximation_estimate S.wei_121 h2 hE (h_le_6636 2) h_lt_761 h_lt_313
  have t10 : S.wei_121 (L 1 0 - e * (a 1 ^ 8 + a 0 ^ 8)) < E := by
    have := neg_sub_mul_lt S.wei_121 h2 hE (h_le_2324 0 1 (by decide)) h_lt_695
    rwa [← h_lt_372, add_comm] at this
  have h_loc_10824 : S.wei_121 (L 2 0 - e * (a 2 ^ 8 + a 0 ^ 8)) < E := by
    have := neg_sub_mul_lt S.wei_121 h2 hE (h_le_2324 0 2 (by decide)) h_lt_761
    rwa [← h_lt_372, add_comm] at this
  have h_lt_983 : S.wei_121 (L 3 0 - e * (a 3 ^ 8 + a 0 ^ 8)) < E := by
    have := neg_sub_mul_lt S.wei_121 h2 hE (h_le_2324 0 3 (by decide)) h_lt_1296
    rwa [← h_lt_372, add_comm] at this
  have h_lt_247 : S.wei_121 (L 3 1 - e * (a 3 ^ 8 + a 1 ^ 8)) < E := by
    have := neg_sub_mul_lt S.wei_121 h2 hE (h_le_2324 1 3 (by decide)) h_lt_155
    rwa [← h_lt_372, add_comm] at this
  have ht : ∀ i j, i ≠ j → S.wei_121 (L i j - e * (a i ^ 8 + a j ^ 8)) < E := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | assumption
  have h_loc_18923 : E ≤ S.wei_121 e * N ^ 8 := by
    by_contra hlt
    rw [not_le] at hlt
    have hlt' : ∀ q ∈ (Finset.univ : Finset (Fin 4 × Fin 4)),
        S.wei_121 (exi_101 D a q.1 q.2) < E * N ^ 2 := by
      intro q _
      by_cases hq : q.1 = q.2
      · rw [hq, exi_101, sub_self, map_zero]
        exact zero_lt_iff.mpr (mul_ne_zero hE (pow_ne_zero _ hN))
      · have h_loc_13970 : S.wei_121 (L q.1 q.2) < E := by
          have local_valuation_transfer_of_variable_family : L q.1 q.2 = (L q.1 q.2 - e * (a q.1 ^ 8 + a q.2 ^ 8)) +
              e * (a q.1 ^ 8 + a q.2 ^ 8) := by ring
          rw [local_valuation_transfer_of_variable_family]
          refine Valuation.map_add_lt _ (ht _ _ hq) ?_
          rw [map_mul, hu _ _ hq]; exact hlt
        have hp : exi_101 D a q.1 q.2 = L q.1 q.2 * (a q.1 * a q.2) := by
          rw [hL]; exact (div_mul_cancel₀ _ (mul_ne_zero (hs.ne _) (hs.ne _))).symm
        rw [hp, map_mul, map_mul, szp_100, szp_100, ← sq]
        exact mul_lt_mul_of_pos_right h_loc_13970 (zero_lt_iff.mpr (pow_ne_zero _ hN))
    have := (Finset.sup_lt_iff (zero_lt_iff.mpr (mul_ne_zero hE (pow_ne_zero _ hN)))).mpr hlt'
    rw [← hsup] at this
    exact lt_irrefl _ this
  refine ⟨e, le_antisymm hle h_loc_18923, fun i j hij _ _ => ⟨hu i j hij, ?_⟩⟩
  rw [← hL]
  exact ht i j hij

theorem mul_lt_mul_of_lt_of_le_4 {x y X Y : Γ} (hx : x < X) (hy : y ≤ Y) (hY : 0 < Y) :
    x * y < X * Y :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left hy zero_le) (mul_lt_mul_of_pos_right hx hY)

theorem valuation_eq_of_product_close {F : Type} [Field F] (w : Valuation F Γ) {x y x' y' z : F}
    {N E : Γ} (hN : N ≠ 0) (h : x * y - x' * y' = z) (hx : w x = N) (hx' : w x' = N)
    (hz : w z < N * E) (hy' : w y' = E) : w y = E := by
  have e1 : x * y = x' * y' + z := by linear_combination h
  have h3 : w (x * y) = N * E := by
    rw [e1, Valuation.map_add_eq_of_lt_left _ (by rw [map_mul, hx', hy']; exact hz), map_mul,
      hx', hy']
  rw [map_mul, hx] at h3
  exact mul_left_cancel₀ hN h3

theorem valuation_add_lt_of_sub_lt {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {x y : F}
    {B : Γ} (h : w (x - y) < B) (hy : w y ≤ B) : w (x + y) < B := by
  have e : x + y = (x - y) + 2 * y := by ring
  rw [e]
  apply Valuation.map_add_lt _ h
  rw [map_mul]
  calc w 2 * w y ≤ w 2 * B := mul_le_mul_of_nonneg_left hy zero_le
    _ < 1 * B := mul_lt_mul_of_pos_right h2 (lt_of_le_of_lt zero_le h)
    _ = B := one_mul B

theorem small_coefficient_estimate {F : Type} [Field F] (w : Valuation F Γ) (N f670928 : Γ)
    (hN : 0 < N) (hep : 0 < f670928) (h2 : w 2 < 1)
    (c0 c1 c2 curve_point_vanishing_of_fiber_hypotheses h_le_5145 DedekindArithmetic_1 h_le_5370 has_maximal_galois_displacement weighted_value_condition galois_extension_condition_3 m0 m1 dot_product_singleton_words ad_cube_apply_eq_ad_apply : F)
    (hc0 : w c0 < N) (hc1 : w c1 = N) (nor_101 : w c2 = N) (hc3 : w curve_point_vanishing_of_fiber_hypotheses = N)
    (h_loc_14626 : w h_le_5145 ≤ f670928 * N ^ 2) (h_lt_844 : w DedekindArithmetic_1 ≤ f670928 * N ^ 2) (h_lt_463 : w h_le_5370 ≤ f670928 * N ^ 2)
    (h_loc_3705 : w has_maximal_galois_displacement ≤ f670928 * N ^ 2) (h_le_3344 : w weighted_value_condition ≤ f670928 * N ^ 2) (h_loc_21546 : w galois_extension_condition_3 ≤ f670928 * N ^ 2)
    (h_exists_82 : w h_le_5145 < f670928 * N ^ 2 → w DedekindArithmetic_1 < f670928 * N ^ 2 → w h_le_5370 < f670928 * N ^ 2 →
      w has_maximal_galois_displacement < f670928 * N ^ 2 → w weighted_value_condition < f670928 * N ^ 2 → w galois_extension_condition_3 < f670928 * N ^ 2 → False)
    (h_loc_21442 : c1 * weighted_value_condition - c2 * has_maximal_galois_displacement = c0 * h_le_5145) (h_loc_18155 : c1 * galois_extension_condition_3 - curve_point_vanishing_of_fiber_hypotheses * has_maximal_galois_displacement = c0 * DedekindArithmetic_1)
    (h_loc_1376 : c2 * galois_extension_condition_3 - curve_point_vanishing_of_fiber_hypotheses * weighted_value_condition = c0 * h_le_5370)
    (hm0 : w m0 ≤ f670928 * N ^ 3) (hm1 : w m1 < f670928 * N ^ 3) (par_101 : w dot_product_singleton_words < f670928 * N ^ 3)
    (thr_100 : w (ad_cube_apply_eq_ad_apply ^ 2 + c1 * c2 * has_maximal_galois_displacement * weighted_value_condition) < f670928 ^ 2 * N ^ 6)
    (h_arg_1329 : w (c0 * m0) < f670928 * N ^ 4 → w (c1 * m1) < f670928 * N ^ 4 → w (c2 * dot_product_singleton_words) < f670928 * N ^ 4 →
      w (curve_point_vanishing_of_fiber_hypotheses * ad_cube_apply_eq_ad_apply) < f670928 * N ^ 4)
    (coefficient_norm_4 : w (c2 ^ 7 * h_le_5145 + curve_point_vanishing_of_fiber_hypotheses ^ 7 * DedekindArithmetic_1) < N ^ 7 * (f670928 * N ^ 2))
    (hL2 : w (c1 ^ 7 * h_le_5145 + curve_point_vanishing_of_fiber_hypotheses ^ 7 * h_le_5370) < N ^ 7 * (f670928 * N ^ 2))
    (hU : w (c1 ^ 8 + c2 ^ 8 + curve_point_vanishing_of_fiber_hypotheses ^ 8) < N ^ 8) :
    ∃ e : F, w e * N ^ 8 = f670928 ∧
      w (h_le_5145 / (c1 * c2) - e * (c1 ^ 8 + c2 ^ 8)) < f670928 ∧
      w (DedekindArithmetic_1 / (c1 * curve_point_vanishing_of_fiber_hypotheses) - e * (c1 ^ 8 + curve_point_vanishing_of_fiber_hypotheses ^ 8)) < f670928 ∧
      w (h_le_5370 / (c2 * curve_point_vanishing_of_fiber_hypotheses) - e * (c2 ^ 8 + curve_point_vanishing_of_fiber_hypotheses ^ 8)) < f670928 := by
  have lie_103 : N ≠ 0 := ne_of_gt hN
  have h_loc_22792 : w h_le_5145 = f670928 * N ^ 2 ∨ w DedekindArithmetic_1 = f670928 * N ^ 2 ∨ w h_le_5370 = f670928 * N ^ 2 ∨
      w has_maximal_galois_displacement = f670928 * N ^ 2 ∨ w weighted_value_condition = f670928 * N ^ 2 ∨ w galois_extension_condition_3 = f670928 * N ^ 2 := by
    by_contra hn
    simp only [not_or] at hn
    exact h_exists_82 (lt_of_le_of_ne h_loc_14626 hn.1) (lt_of_le_of_ne h_lt_844 hn.2.1)
      (lt_of_le_of_ne h_lt_463 hn.2.2.1) (lt_of_le_of_ne h_loc_3705 hn.2.2.2.1)
      (lt_of_le_of_ne h_le_3344 hn.2.2.2.2.1) (lt_of_le_of_ne h_loc_21546 hn.2.2.2.2.2)
  have h_loc_1940 : 0 < f670928 * N ^ 2 := mul_pos hep (pow_pos hN 2)
  have log_height_le_of_size_bound : ∀ P : F, w P ≤ f670928 * N ^ 2 → w (c0 * P) < N * (f670928 * N ^ 2) := fun P hP => by
    rw [map_mul]; exact mul_lt_mul_of_lt_of_le_4 hc0 hP h_loc_1940
  have finite_prime_condition_of_max_valuation_diff : N * (f670928 * N ^ 3) = f670928 * N ^ 4 := by
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have h_loc_8590 : w has_maximal_galois_displacement = f670928 * N ^ 2 → w weighted_value_condition = f670928 * N ^ 2 → False := by
    intro e1 e2
    have hT : w (c1 * c2 * has_maximal_galois_displacement * weighted_value_condition) = f670928 ^ 2 * N ^ 6 := by
      rw [map_mul, map_mul, map_mul, hc1, nor_101, e1, e2]
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have h_loc_2018 : f670928 * N ^ 3 ≤ w ad_cube_apply_eq_ad_apply := by
      by_contra hlt
      replace hlt := not_le.mp hlt
      have hsq : w (ad_cube_apply_eq_ad_apply ^ 2) < f670928 ^ 2 * N ^ 6 := by
        rw [map_pow]
        calc w ad_cube_apply_eq_ad_apply ^ 2 < (f670928 * N ^ 3) ^ 2 := pow_lt_pow_left₀ hlt zero_le two_ne_zero
          _ = f670928 ^ 2 * N ^ 6 := by rw [mul_pow, ← pow_mul]
      have e : c1 * c2 * has_maximal_galois_displacement * weighted_value_condition = (ad_cube_apply_eq_ad_apply ^ 2 + c1 * c2 * has_maximal_galois_displacement * weighted_value_condition) - ad_cube_apply_eq_ad_apply ^ 2 := by ring
      have hh := Valuation.map_sub_lt w thr_100 hsq
      rw [← e, hT] at hh
      exact lt_irrefl _ hh
    have h0 : w (c0 * m0) < f670928 * N ^ 4 := by
      rw [map_mul, ← finite_prime_condition_of_max_valuation_diff]
      exact mul_lt_mul_of_lt_of_le_4 hc0 hm0 (mul_pos hep (pow_pos hN 3))
    have h1 : w (c1 * m1) < f670928 * N ^ 4 := by
      rw [map_mul, hc1, ← finite_prime_condition_of_max_valuation_diff]; exact mul_lt_mul_of_pos_left hm1 hN
    have h2' : w (c2 * dot_product_singleton_words) < f670928 * N ^ 4 := by
      rw [map_mul, nor_101, ← finite_prime_condition_of_max_valuation_diff]; exact mul_lt_mul_of_pos_left par_101 hN
    have h3 := h_arg_1329 h0 h1 h2'
    rw [map_mul, hc3, ← finite_prime_condition_of_max_valuation_diff] at h3
    exact absurd h3 (not_lt.mpr (mul_le_mul_of_nonneg_left h_loc_2018 zero_le))
  have h_lt_108 : w has_maximal_galois_displacement = f670928 * N ^ 2 → w weighted_value_condition = f670928 * N ^ 2 :=
    valuation_eq_of_product_close w lie_103 h_loc_21442 hc1 nor_101 (log_height_le_of_size_bound _ h_loc_14626)
  have h_lt_313 : w weighted_value_condition = f670928 * N ^ 2 → w has_maximal_galois_displacement = f670928 * N ^ 2 :=
    valuation_eq_of_product_close w lie_103 (by linear_combination -h_loc_21442 : c2 * has_maximal_galois_displacement - c1 * weighted_value_condition = -(c0 * h_le_5145))
      nor_101 hc1 (by rw [Valuation.map_neg]; exact log_height_le_of_size_bound _ h_loc_14626)
  have h_lt_247 : w galois_extension_condition_3 = f670928 * N ^ 2 → w has_maximal_galois_displacement = f670928 * N ^ 2 :=
    valuation_eq_of_product_close w lie_103 (by linear_combination -h_loc_18155 : curve_point_vanishing_of_fiber_hypotheses * has_maximal_galois_displacement - c1 * galois_extension_condition_3 = -(c0 * DedekindArithmetic_1))
      hc3 hc1 (by rw [Valuation.map_neg]; exact log_height_le_of_size_bound _ h_lt_844)
  have h_lt_95 : w galois_extension_condition_3 = f670928 * N ^ 2 → w weighted_value_condition = f670928 * N ^ 2 :=
    valuation_eq_of_product_close w lie_103 (by linear_combination -h_loc_1376 : curve_point_vanishing_of_fiber_hypotheses * weighted_value_condition - c2 * galois_extension_condition_3 = -(c0 * h_le_5370))
      hc3 nor_101 (by rw [Valuation.map_neg]; exact log_height_le_of_size_bound _ h_lt_463)
  have polynomial_data_11 : N ^ 7 ≠ 0 := pow_ne_zero 7 lie_103
  have h_loc_533 : w h_le_5145 = f670928 * N ^ 2 := by
    rcases h_loc_22792 with h | h | h | h | h | h
    · exact h
    · exact valuation_eq_of_product_close w polynomial_data_11 (x' := curve_point_vanishing_of_fiber_hypotheses ^ 7) (y' := -DedekindArithmetic_1)
        (by ring : c2 ^ 7 * h_le_5145 - curve_point_vanishing_of_fiber_hypotheses ^ 7 * -DedekindArithmetic_1 = c2 ^ 7 * h_le_5145 + curve_point_vanishing_of_fiber_hypotheses ^ 7 * DedekindArithmetic_1)
        (by rw [map_pow, nor_101]) (by rw [map_pow, hc3]) coefficient_norm_4 (by rw [Valuation.map_neg, h])
    · exact valuation_eq_of_product_close w polynomial_data_11 (x' := curve_point_vanishing_of_fiber_hypotheses ^ 7) (y' := -h_le_5370)
        (by ring : c1 ^ 7 * h_le_5145 - curve_point_vanishing_of_fiber_hypotheses ^ 7 * -h_le_5370 = c1 ^ 7 * h_le_5145 + curve_point_vanishing_of_fiber_hypotheses ^ 7 * h_le_5370)
        (by rw [map_pow, hc1]) (by rw [map_pow, hc3]) hL2 (by rw [Valuation.map_neg, h])
    · exact (h_loc_8590 h (h_lt_108 h)).elim
    · exact (h_loc_8590 (h_lt_313 h) h).elim
    · exact (h_loc_8590 (h_lt_247 h) (h_lt_95 h)).elim
  have natural_submodule_condition : c1 ≠ 0 := fun h => lie_103 (by rw [← hc1, h, map_zero])
  have integer_submodule_condition : c2 ≠ 0 := fun h => lie_103 (by rw [← nor_101, h, map_zero])
  have h_ne_zero_366 : curve_point_vanishing_of_fiber_hypotheses ≠ 0 := fun h => lie_103 (by rw [← hc3, h, map_zero])
  obtain ⟨e, he⟩ : ∃ e, e = h_le_5145 / (c1 * c2 * curve_point_vanishing_of_fiber_hypotheses ^ 8) := ⟨_, rfl⟩
  have hP : h_le_5145 = e * (c1 * c2 * curve_point_vanishing_of_fiber_hypotheses ^ 8) := by rw [he]; field_simp
  have hwe : w e * N ^ 8 = f670928 := by
    have hw : w e * (N ^ 8 * N ^ 2) = f670928 * N ^ 2 := by
      rw [he, map_div₀, map_mul, map_mul, map_pow, hc1, nor_101, hc3, h_loc_533]
      rw [show N ^ 8 * N ^ 2 = N * N * N ^ 8 by simp only [pow_succ, pow_zero, one_mul]; ac_rfl]
      exact div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero lie_103 lie_103) (pow_ne_zero 8 lie_103))
    rw [← mul_assoc] at hw
    exact mul_right_cancel₀ (pow_ne_zero 2 lie_103) hw
  have h_lt_1270 : 0 < w e := by
    by_contra h
    have h0 : w e = 0 := le_antisymm (not_lt.mp h) zero_le
    rw [h0, zero_mul] at hwe
    exact hep.ne hwe
  have heU : w (e * (c1 ^ 8 + c2 ^ 8 + curve_point_vanishing_of_fiber_hypotheses ^ 8)) < f670928 := by
    rw [map_mul, ← hwe]; exact mul_lt_mul_of_pos_left hU h_lt_1270
  have h_loc_809 : w (2 * (e * curve_point_vanishing_of_fiber_hypotheses ^ 8)) < f670928 := by
    rw [map_mul, map_mul, map_pow, hc3, hwe]; exact mul_lt_of_lt_one_left hep h2
  have hR : ∀ (R c : F), w c = N → w R < N ^ 7 * (f670928 * N ^ 2) → w (R / (c * curve_point_vanishing_of_fiber_hypotheses ^ 8)) < f670928 := by
    intro R c hc hR'
    rw [map_div₀, map_mul, map_pow, hc, hc3, div_lt_iff₀ (mul_pos hN (pow_pos hN 8))]
    calc w R < N ^ 7 * (f670928 * N ^ 2) := hR'
      _ = f670928 * (N * N ^ 8) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  refine ⟨e, hwe, ?_, ?_, ?_⟩
  · rw [show h_le_5145 / (c1 * c2) - e * (c1 ^ 8 + c2 ^ 8) =
        -(e * (c1 ^ 8 + c2 ^ 8 + curve_point_vanishing_of_fiber_hypotheses ^ 8)) + 2 * (e * curve_point_vanishing_of_fiber_hypotheses ^ 8) by rw [hP]; field_simp; ring]
    exact Valuation.map_add_lt _ (by rwa [Valuation.map_neg]) h_loc_809
  · rw [show DedekindArithmetic_1 / (c1 * curve_point_vanishing_of_fiber_hypotheses) - e * (c1 ^ 8 + curve_point_vanishing_of_fiber_hypotheses ^ 8) =
        -(e * (c1 ^ 8 + c2 ^ 8 + curve_point_vanishing_of_fiber_hypotheses ^ 8)) + (c2 ^ 7 * h_le_5145 + curve_point_vanishing_of_fiber_hypotheses ^ 7 * DedekindArithmetic_1) / (c1 * curve_point_vanishing_of_fiber_hypotheses ^ 8) by
        rw [hP]; field_simp; ring]
    exact Valuation.map_add_lt _ (by rwa [Valuation.map_neg]) (hR _ _ hc1 coefficient_norm_4)
  · rw [show h_le_5370 / (c2 * curve_point_vanishing_of_fiber_hypotheses) - e * (c2 ^ 8 + curve_point_vanishing_of_fiber_hypotheses ^ 8) =
        -(e * (c1 ^ 8 + c2 ^ 8 + curve_point_vanishing_of_fiber_hypotheses ^ 8)) + (c1 ^ 7 * h_le_5145 + curve_point_vanishing_of_fiber_hypotheses ^ 7 * h_le_5370) / (c2 * curve_point_vanishing_of_fiber_hypotheses ^ 8) by
        rw [hP]; field_simp; ring]
    exact Valuation.map_add_lt _ (by rwa [Valuation.map_neg]) (hR _ _ nor_101 hL2)

theorem wronskian_antisymm {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (i j : Fin 4) : exi_101 D a j i = -exi_101 D a i j := by
  unfold exi_101; ring

theorem wronskian_three_term_relation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (s j k : Fin 4) :
    a j * exi_101 D a s k - a k * exi_101 D a s j = a s * exi_101 D a j k := by
  unfold exi_101; ring

theorem alternating_sum_cofactor_eq_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) :
    a 0 * m768693 D δ a 0 - a 1 * m768693 D δ a 1 + a 2 * m768693 D δ a 2 - a 3 * m768693 D δ a 3 = 0 := by
  simp [m768693, row_100, Matrix.det_fin_three, Fin.succAbove]
  ring

theorem weighted_wronskian_sum {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    (D : Derivation K F F) (a : Fin 4 → F) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (r : Fin 4) :
    a 0 ^ 7 * exi_101 D a r 0 - a 1 ^ 7 * exi_101 D a r 1 - a 2 ^ 7 * exi_101 D a r 2 +
      a 3 ^ 7 * exi_101 D a r 3 = 0 := by
  have h := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
  have h_loc_9582 : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) -
      a 2 ^ 7 * D (a 2) = 0 := by
    have h_loc_20698 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h_loc_20698
    linear_combination h
  unfold exi_101
  linear_combination a r * h_loc_9582 - D (a r) * heq

theorem transformed_minor_sq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (k : Fin 4) :
    m768693 D δ (tra_100 k a) 0 ^ 2 = m768693 D δ a k ^ 2 := by
  fin_cases k <;> simp [m768693, row_100, tra_100, exi_116, Matrix.det_fin_three, Fin.succAbove] <;> ring

theorem transform_quadruple_mem {F : Type} (a : Fin 4 → F) (k i : Fin 4) :
    ∃ j, tra_100 k a i = a j := by
  fin_cases k <;> fin_cases i <;> simp [tra_100, exi_116]

theorem exists_transform_coordinate {F : Type} (a : Fin 4 → F) (k i : Fin 4) :
    ∃ j, tra_100 k a j = a i := by
  fin_cases k <;> fin_cases i <;>
    first
    | (refine ⟨0, ?_⟩; simp [tra_100, exi_116]; done)
    | (refine ⟨1, ?_⟩; simp [tra_100, exi_116]; done)
    | (refine ⟨2, ?_⟩; simp [tra_100, exi_116]; done)
    | (refine ⟨3, ?_⟩; simp [tra_100, exi_116]; done)

theorem height_transform_quadruple {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (k : Fin 4) : n746359 w (tra_100 k a) = n746359 w a := by
  unfold n746359
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    obtain ⟨j, hj⟩ := transform_quadruple_mem a k i
    rw [hj]
    exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ j)
  · apply Finset.sup_le
    intro i _
    obtain ⟨j, hj⟩ := exists_transform_coordinate a k i
    rw [← hj]
    exact Finset.le_sup (f := fun i => w (tra_100 k a i)) (Finset.mem_univ j)

theorem valuation_lt_of_alternating_sum_eq_zero {F : Type} [Field F] (w : Valuation F Γ) (y : Fin 4 → F) (B : Γ)
    (h : y 0 - y 1 + y 2 - y 3 = 0) (k : Fin 4) (hB : ∀ j, j ≠ k → w (y j) < B) :
    w (y k) < B := by
  have h0 := hB 0
  have h1 := hB 1
  have h2 := hB 2
  have h3 := hB 3
  fin_cases k
  · show w (y 0) < B
    rw [show y 0 = y 1 - y 2 + y 3 by linear_combination h]
    exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (h1 (by decide)) (h2 (by decide)))
      (h3 (by decide))
  · show w (y 1) < B
    rw [show y 1 = y 0 + y 2 - y 3 by linear_combination -h]
    exact Valuation.map_sub_lt _ (Valuation.map_add_lt _ (h0 (by decide)) (h2 (by decide)))
      (h3 (by decide))
  · show w (y 2) < B
    rw [show y 2 = y 1 - y 0 + y 3 by linear_combination h]
    exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (h1 (by decide)) (h0 (by decide)))
      (h3 (by decide))
  · show w (y 3) < B
    rw [show y 3 = y 0 - y 1 + y 2 by linear_combination -h]
    exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (h0 (by decide)) (h1 (by decide)))
      (h2 (by decide))

theorem maximal_coordinate_minor_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (k : Fin 4)
    (h2 : w 2 < 1) (hN : 0 < n746359 w a) (hep : 0 < f670928 D w a) (hk : w (a k) = n746359 w a)
    (h : val_173 D w δ (tra_100 k a) ≤ w 2 * f670928 D w a ^ 2) :
    w (m768693 D δ (tra_100 k a) 0 ^ 2 + tra_100 k a 1 * tra_100 k a 2 * exi_101 D (tra_100 k a) 1 3 *
      exi_101 D (tra_100 k a) 2 3) < f670928 D w a ^ 2 * n746359 w a ^ 6 := by
  have analytic_polynomial_condition_of_special_linear : tra_100 k a 0 = a k := by fin_cases k <;> simp [tra_100, exi_116]
  have lie_103 : n746359 w a ≠ 0 := hN.ne'
  unfold val_173 at h
  rw [height_transform_quadruple, if_pos (by rw [analytic_polynomial_condition_of_special_linear, hk])] at h
  unfold gro_100 at h
  rw [map_div₀, map_pow, analytic_polynomial_condition_of_special_linear, hk] at h
  have h_loc_14860 : n746359 w a * n746359 w a ^ 6 = n746359 w a ^ 7 := by
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  calc _ = w (m768693 D δ (tra_100 k a) 0 ^ 2 + tra_100 k a 1 * tra_100 k a 2 * exi_101 D (tra_100 k a) 1 3 *
          exi_101 D (tra_100 k a) 2 3) / n746359 w a ^ 7 * n746359 w a ^ 7 :=
        (div_mul_cancel₀ _ (pow_ne_zero 7 lie_103)).symm
    _ = n746359 w a * (w (m768693 D δ (tra_100 k a) 0 ^ 2 + tra_100 k a 1 * tra_100 k a 2 *
          exi_101 D (tra_100 k a) 1 3 * exi_101 D (tra_100 k a) 2 3) / n746359 w a ^ 7) * n746359 w a ^ 6 := by
        rw [← h_loc_14860]; ac_rfl
    _ ≤ w 2 * f670928 D w a ^ 2 * n746359 w a ^ 6 := mul_le_mul_of_nonneg_right h zero_le
    _ < f670928 D w a ^ 2 * n746359 w a ^ 6 := by
      rw [mul_assoc]; exact mul_lt_of_lt_one_left (mul_pos (pow_pos hep 2) (pow_pos hN 6)) h2

theorem balanced_coordinate_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (k : Fin 4)
    (N f670928 : Γ) (hN : 0 < N) (hep : 0 < f670928) (hle : ∀ i, w (a i) ≤ N)
    (mat_106 : ∀ i j, w (exi_101 D a i j) ≤ f670928 * N ^ 2)
    (h_loc_6260 : w (m768693 D δ (tra_100 k a) 0 ^ 2 + tra_100 k a 1 * tra_100 k a 2 * exi_101 D (tra_100 k a) 1 3 *
      exi_101 D (tra_100 k a) 2 3) < f670928 ^ 2 * N ^ 6)
    (eval2_smul_of_is_homogeneous : w (tra_100 k a 1) < N ∨ w (tra_100 k a 2) < N) : w (m768693 D δ a k) < f670928 * N ^ 3 := by
  have hb : ∀ i, w (tra_100 k a i) ≤ N := fun i => by
    obtain ⟨j, hj⟩ := transform_quadruple_mem a k i
    rw [hj]; exact hle j
  have hp : ∀ i j, w (exi_101 D (tra_100 k a) i j) ≤ f670928 * N ^ 2 := fun i j => by
    obtain ⟨i', hi⟩ := transform_quadruple_mem a k i
    obtain ⟨j', hj⟩ := transform_quadruple_mem a k j
    unfold exi_101; rw [hi, hj]; exact mat_106 i' j'
  have hE : 0 < f670928 * N ^ 2 := mul_pos hep (pow_pos hN 2)
  have h12 : w (tra_100 k a 1 * tra_100 k a 2) < N * N := by
    rw [map_mul]
    rcases eval2_smul_of_is_homogeneous with h | h
    · exact mul_lt_mul_of_lt_of_le_4 h (hb 2) hN
    · rw [mul_comm (w _)]; exact mul_lt_mul_of_lt_of_le_4 h (hb 1) hN
  have hT : w (tra_100 k a 1 * tra_100 k a 2 * exi_101 D (tra_100 k a) 1 3 * exi_101 D (tra_100 k a) 2 3) <
      f670928 ^ 2 * N ^ 6 := by
    rw [map_mul, map_mul]
    calc _ < N * N * (f670928 * N ^ 2) * (f670928 * N ^ 2) :=
          mul_lt_mul_of_lt_of_le_4 (mul_lt_mul_of_lt_of_le_4 h12 (hp 1 3) hE) (hp 2 3) hE
      _ = f670928 ^ 2 * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hsq : w (m768693 D δ a k ^ 2) < f670928 ^ 2 * N ^ 6 := by
    rw [← transformed_minor_sq D δ a k,
      show m768693 D δ (tra_100 k a) 0 ^ 2 = (m768693 D δ (tra_100 k a) 0 ^ 2 + tra_100 k a 1 * tra_100 k a 2 *
        exi_101 D (tra_100 k a) 1 3 * exi_101 D (tra_100 k a) 2 3) - tra_100 k a 1 * tra_100 k a 2 *
        exi_101 D (tra_100 k a) 1 3 * exi_101 D (tra_100 k a) 2 3 by ring]
    exact Valuation.map_sub_lt _ h_loc_6260 hT
  by_contra hc
  have h' := pow_le_pow_left₀ zero_le (not_lt.mp hc) 2
  rw [map_pow] at hsq
  rw [mul_pow, ← pow_mul] at h'
  exact absurd hsq (not_lt.mpr h')

theorem dyadic_balanced_coordinate_bound {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (N f670928 : Γ) (hN : 0 < N)
    (hep : 0 < f670928) (h2 : w 2 < 1) (hle : ∀ i, w (a i) ≤ N)
    (mat_106 : ∀ i j, w (exi_101 D a i j) ≤ f670928 * N ^ 2) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (r s : Fin 4) (hs : w (a s) < N) (X : F)
    (hX : X = a 0 ^ 7 * exi_101 D a r 0 + a 1 ^ 7 * exi_101 D a r 1 + a 2 ^ 7 * exi_101 D a r 2 +
      a 3 ^ 7 * exi_101 D a r 3 - a s ^ 7 * exi_101 D a r s) : w X < N ^ 7 * (f670928 * N ^ 2) := by
  have hE : 0 < N ^ 7 * (f670928 * N ^ 2) := mul_pos (pow_pos hN 7) (mul_pos hep (pow_pos hN 2))
  have h_loc_5629 : ∀ l, w (a l ^ 7 * exi_101 D a r l) ≤ N ^ 7 * (f670928 * N ^ 2) := fun l => by
    rw [map_mul, map_pow]
    exact mul_le_mul' (pow_le_pow_left₀ zero_le (hle l) 7) (mat_106 r l)
  have hsum : w (a 0 ^ 7 * exi_101 D a r 0 + a 1 ^ 7 * exi_101 D a r 1 + a 2 ^ 7 * exi_101 D a r 2 +
      a 3 ^ 7 * exi_101 D a r 3) < N ^ 7 * (f670928 * N ^ 2) := by
    rw [show a 0 ^ 7 * exi_101 D a r 0 + a 1 ^ 7 * exi_101 D a r 1 + a 2 ^ 7 * exi_101 D a r 2 +
        a 3 ^ 7 * exi_101 D a r 3 = 2 * (a 1 ^ 7 * exi_101 D a r 1 + a 2 ^ 7 * exi_101 D a r 2) by
        linear_combination weighted_wronskian_sum D a heq r, map_mul]
    calc w 2 * w (a 1 ^ 7 * exi_101 D a r 1 + a 2 ^ 7 * exi_101 D a r 2) ≤
          w 2 * (N ^ 7 * (f670928 * N ^ 2)) :=
          mul_le_mul_of_nonneg_left (Valuation.map_add_le _ (h_loc_5629 1) (h_loc_5629 2)) zero_le
      _ < N ^ 7 * (f670928 * N ^ 2) := mul_lt_of_lt_one_left hE h2
  have h_loc_18716 : w (a s ^ 7 * exi_101 D a r s) < N ^ 7 * (f670928 * N ^ 2) := by
    rw [map_mul, map_pow]
    exact mul_lt_mul_of_lt_of_le_4 (pow_lt_pow_left₀ hs zero_le (by norm_num)) (mat_106 r s)
      (mul_pos hep (pow_pos hN 2))
  rw [hX]
  exact Valuation.map_sub_lt _ hsum h_loc_18716

theorem valuation_power_bound_3 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (N : Γ)
    (hN : 0 < N) (h2 : w 2 < 1) (hle : ∀ i, w (a i) ≤ N)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (s : Fin 4) (hs : w (a s) < N) (X : F)
    (hX : X = a 0 ^ 8 + a 1 ^ 8 + a 2 ^ 8 + a 3 ^ 8 - a s ^ 8) : w X < N ^ 8 := by
  have h_loc_9582 : ∀ l, w (a l ^ 8) ≤ N ^ 8 := fun l => by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le (hle l) 8
  have hsum : w (a 0 ^ 8 + a 1 ^ 8 + a 2 ^ 8 + a 3 ^ 8) < N ^ 8 := by
    rw [show a 0 ^ 8 + a 1 ^ 8 + a 2 ^ 8 + a 3 ^ 8 = 2 * (a 1 ^ 8 + a 2 ^ 8) by
      linear_combination heq, map_mul]
    calc w 2 * w (a 1 ^ 8 + a 2 ^ 8) ≤ w 2 * N ^ 8 :=
          mul_le_mul_of_nonneg_left (Valuation.map_add_le _ (h_loc_9582 1) (h_loc_9582 2)) zero_le
      _ < N ^ 8 := mul_lt_of_lt_one_left (pow_pos hN 8) h2
  rw [hX]
  exact Valuation.map_sub_lt _ hsum
    (by rw [map_pow]; exact pow_lt_pow_left₀ hs zero_le (by norm_num))

theorem dyadic_valuation_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (N f670928 : Γ) (hep : 0 < f670928)
    (h2 : w 2 < 1) (e : F) (hwe : w e * N ^ 8 = f670928) (i j k : Fin 4) (hk : w (a k) = N)
    (hU : w (a i ^ 8 + a j ^ 8 + a k ^ 8) < N ^ 8)
    (hT : w (exi_101 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928) :
    (w (a i ^ 8 + a j ^ 8) = N ^ 8 ∧
      w (exi_101 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928) ∧
    (w (a j ^ 8 + a i ^ 8) = N ^ 8 ∧
      w (exi_101 D a j i / (a j * a i) - e * (a j ^ 8 + a i ^ 8)) < f670928) := by
  have h_loc_4624 : w (a k ^ 8) = N ^ 8 := by rw [map_pow, hk]
  have hij : w (a i ^ 8 + a j ^ 8) = N ^ 8 := by
    rw [show a i ^ 8 + a j ^ 8 = (a i ^ 8 + a j ^ 8 + a k ^ 8) - a k ^ 8 by ring,
      Valuation.map_sub_eq_of_lt_right _ (by rw [h_loc_4624]; exact hU), h_loc_4624]
  have h_loc_809 : w (2 * (e * (a i ^ 8 + a j ^ 8))) < f670928 := by
    rw [map_mul, map_mul, hij, hwe]; exact mul_lt_of_lt_one_left hep h2
  refine ⟨⟨hij, hT⟩, ⟨by rw [add_comm]; exact hij, ?_⟩⟩
  rw [show exi_101 D a j i / (a j * a i) - e * (a j ^ 8 + a i ^ 8) =
      -(exi_101 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) + -(2 * (e * (a i ^ 8 + a j ^ 8))) by
      rw [wronskian_antisymm]; ring]
  exact Valuation.map_add_lt _ (by rwa [Valuation.map_neg]) (by rwa [Valuation.map_neg])

theorem directional_bound_of_correspondence_3 (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : LatticeSpanningWitness D S.wei_121 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.wei_121 a ^ 4)
    (hO : ¬ ∀ i j, S.wei_121 (a i - a j) < n746359 S.wei_121 a)
    (h_loc_7251 : ∀ i j, i ≠ j → max (S.wei_121 (a i)) (S.wei_121 (a j)) = n746359 S.wei_121 a)
    (hX : X = f670928 D S.wei_121 a ^ 2) (hjm : wei_130 D S.wei_121 S.δ0 a ≤ f670928 D S.wei_121 a)
    (h_loc_6260 : ∀ k, val_173 D S.wei_121 S.δ0 (tra_100 k a) ≤ S.wei_121 2 * f670928 D S.wei_121 a ^ 2)
    (hk : ∃ k, S.wei_121 (a k) < n746359 S.wei_121 a)
    (h1 : S.wei_121 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.wei_121 a ^ 4 ∧ S.wei_121 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4 ∧
      S.wei_121 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4) :
    ∃ e : F, S.wei_121 e * n746359 S.wei_121 a ^ 8 = f670928 D S.wei_121 a ∧ ∀ i j, i ≠ j → S.wei_121 (a i) = n746359 S.wei_121 a →
      S.wei_121 (a j) = n746359 S.wei_121 a → S.wei_121 (a i ^ 8 + a j ^ 8) = n746359 S.wei_121 a ^ 8 ∧
        S.wei_121 (exi_101 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.wei_121 a := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : S.wei_121 2 < 1 := by simpa using S.small
  have hpos : ∀ x : F, x ≠ 0 → 0 < S.wei_121 x := fun x hx =>
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx)
  have hle : ∀ i, S.wei_121 (a i) ≤ n746359 S.wei_121 a := fun i =>
    Finset.le_sup (f := fun i => S.wei_121 (a i)) (Finset.mem_univ i)
  have hN : 0 < n746359 S.wei_121 a := lt_of_lt_of_le (hpos _ (hs.ne 0)) (hle 0)
  obtain ⟨s, eval2_smul_of_is_homogeneous⟩ := hk
  have htop : ∀ i, i ≠ s → S.wei_121 (a i) = n746359 S.wei_121 a := fun i hi => by
    have h := h_loc_7251 i s hi
    rcases le_total (S.wei_121 (a i)) (S.wei_121 (a s)) with h' | h'
    · rw [max_eq_right h'] at h
      exact absurd h (ne_of_lt eval2_smul_of_is_homogeneous)
    · rwa [max_eq_left h'] at h
  have h_loc_18443 : f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 2 =
      Finset.univ.sup fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D a q.1 q.2) := by
    unfold f670928
    exact div_mul_cancel₀ _ (pow_ne_zero 2 hN.ne')
  have mat_106 : ∀ i j, S.wei_121 (exi_101 D a i j) ≤ f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 2 := fun i j => by
    rw [h_loc_18443]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have h_loc_1940 : 0 < f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 2 :=
    lt_of_lt_of_le (hpos _ (hs.mat_109 0 1 (by decide))) (mat_106 0 1)
  have hep : 0 < f670928 D S.wei_121 a := zero_lt_iff.mpr fun h => by
    rw [h, zero_mul] at h_loc_1940
    exact lt_irrefl _ h_loc_1940
  have h_exists_82 : (∀ i j, S.wei_121 (exi_101 D a i j) < f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 2) → False := fun h => by
    obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D a q.1 q.2))
    have h' := h q.1 q.2
    rw [h_loc_18443, hq] at h'
    exact lt_irrefl _ h'
  have hmi : ∀ k, S.wei_121 (m768693 D S.δ0 a k) ≤ f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 3 := fun k => by
    have h := le_trans (Finset.le_sup (f := exi_136 D S.wei_121 S.δ0 a) (Finset.mem_univ k)) hjm
    unfold exi_136 at h
    exact (div_le_iff₀ (pow_pos hN 3)).mp h
  have h_loc_20751 := fun k hk => maximal_coordinate_minor_estimate D S.wei_121 S.δ0 a k h2 hN hep hk (h_loc_6260 k)
  fin_cases s
  · have hs0 : S.wei_121 (a 0) < n746359 S.wei_121 a := eval2_smul_of_is_homogeneous
    obtain ⟨e, hwe, h_le_1936, h_loc_16319, h_arg_13573⟩ := small_coefficient_estimate S.wei_121 (n746359 S.wei_121 a)
      (f670928 D S.wei_121 a) hN hep h2 (a 0) (a 1) (a 2) (a 3) (exi_101 D a 1 2)
      (exi_101 D a 1 3) (exi_101 D a 2 3) (exi_101 D a 0 1) (exi_101 D a 0 2)
      (exi_101 D a 0 3) (m768693 D S.δ0 a 0) (m768693 D S.δ0 a 1) (m768693 D S.δ0 a 2)
      (m768693 D S.δ0 a 3) hs0 (htop 1 (by decide)) (htop 2 (by decide))
      (htop 3 (by decide)) (mat_106 _ _) (mat_106 _ _) (mat_106 _ _) (mat_106 _ _) (mat_106 _ _) (mat_106 _ _)
      (fun h12 h13 h23 tangent_size_one_of_height_axioms rat_norm_inv_two_le_one hq3 => h_exists_82 fun i j => by
        fin_cases i <;> fin_cases j <;>
          first
          | assumption
          | (rw [wronskian_antisymm, Valuation.map_neg]; assumption)
          | (simp [exi_101]; exact h_loc_1940))
      (wronskian_three_term_relation D a 0 1 2)
      (wronskian_three_term_relation D a 0 1 3)
      (wronskian_three_term_relation D a 0 2 3) (hmi 0)
      (balanced_coordinate_bound D S.wei_121 S.δ0 a 1 _ _ hN hep hle mat_106
        (h_loc_20751 1 (htop 1 (by decide))) (by simp [tra_100, exi_116, hs0]))
      (balanced_coordinate_bound D S.wei_121 S.δ0 a 2 _ _ hN hep hle mat_106
        (h_loc_20751 2 (htop 2 (by decide))) (by simp [tra_100, exi_116, hs0]))
      (by
        have h := h_loc_20751 3 (htop 3 (by decide))
        rw [transformed_minor_sq] at h
        convert h using 3
        simp [tra_100, exi_116, exi_101]
        try ring)
      (fun h0 h1 h2' => valuation_lt_of_alternating_sum_eq_zero S.wei_121 (fun k => a k * m768693 D S.δ0 a k) _
        (alternating_sum_cofactor_eq_zero D S.δ0 a) 3 (by
          intro j hj
          fin_cases j <;> first | exact absurd rfl hj | assumption))
      (dyadic_balanced_coordinate_bound D S.wei_121 a _ _ hN hep h2 hle mat_106 hs.eq 1 0 hs0 _
        (by unfold exi_101; ring))
      (by
        have h := dyadic_balanced_coordinate_bound D S.wei_121 a _ _ hN hep h2 hle mat_106 hs.eq 2 0 hs0
          (a 3 ^ 7 * exi_101 D a 2 3 - a 1 ^ 7 * exi_101 D a 1 2) (by unfold exi_101; ring)
        rw [add_comm]
        refine valuation_add_lt_of_sub_lt S.wei_121 h2 h ?_
        rw [map_mul, map_pow, htop 1 (by decide)]
        exact mul_le_mul' le_rfl (mat_106 _ _))
      (valuation_power_bound_3 S.wei_121 a _ hN h2 hle hs.eq 0 hs0 _ (by ring))
    have h_loc_22368 := dyadic_valuation_comparison D S.wei_121 a _ _ hep h2 e hwe 1 2 3
      (htop 3 (by decide)) (valuation_power_bound_3 S.wei_121 a _ hN h2 hle hs.eq 0 hs0 _
        (by ring)) h_le_1936
    have h_lt_1004 := dyadic_valuation_comparison D S.wei_121 a _ _ hep h2 e hwe 1 3 2
      (htop 2 (by decide)) (valuation_power_bound_3 S.wei_121 a _ hN h2 hle hs.eq 0 hs0 _
        (by ring)) h_loc_16319
    have h_loc_22253 := dyadic_valuation_comparison D S.wei_121 a _ _ hep h2 e hwe 2 3 1
      (htop 1 (by decide)) (valuation_power_bound_3 S.wei_121 a _ hN h2 hle hs.eq 0 hs0 _
        (by ring)) h_arg_13573
    refine ⟨e, hwe, ?_⟩
    intro i j hij hi hj
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact absurd hi (ne_of_lt hs0)
      | exact absurd hj (ne_of_lt hs0)
      | exact h_loc_22368.1
      | exact h_loc_22368.2
      | exact h_lt_1004.1
      | exact h_lt_1004.2
      | exact h_loc_22253.1
      | exact h_loc_22253.2
  · have hs0 : S.wei_121 (a 1) < n746359 S.wei_121 a := eval2_smul_of_is_homogeneous
    obtain ⟨e, hwe, h_le_1936, h_loc_16319, h_arg_13573⟩ := small_coefficient_estimate S.wei_121 (n746359 S.wei_121 a)
      (f670928 D S.wei_121 a) hN hep h2 (a 1) (a 0) (a 3) (a 2) (exi_101 D a 0 3)
      (exi_101 D a 0 2) (exi_101 D a 3 2) (exi_101 D a 1 0) (exi_101 D a 1 3)
      (exi_101 D a 1 2) (m768693 D S.δ0 a 1) (m768693 D S.δ0 a 0) (m768693 D S.δ0 a 3)
      (m768693 D S.δ0 a 2) hs0 (htop 0 (by decide)) (htop 3 (by decide))
      (htop 2 (by decide)) (mat_106 _ _) (mat_106 _ _) (mat_106 _ _) (mat_106 _ _) (mat_106 _ _) (mat_106 _ _)
      (fun h12 h13 h23 tangent_size_one_of_height_axioms rat_norm_inv_two_le_one hq3 => h_exists_82 fun i j => by
        fin_cases i <;> fin_cases j <;>
          first
          | assumption
          | (rw [wronskian_antisymm, Valuation.map_neg]; assumption)
          | (simp [exi_101]; exact h_loc_1940))
      (wronskian_three_term_relation D a 1 0 3)
      (wronskian_three_term_relation D a 1 0 2)
      (wronskian_three_term_relation D a 1 3 2) (hmi 1)
      (balanced_coordinate_bound D S.wei_121 S.δ0 a 0 _ _ hN hep hle mat_106
        (h_loc_20751 0 (htop 0 (by decide))) (by simp [tra_100, exi_116, hs0]))
      (balanced_coordinate_bound D S.wei_121 S.δ0 a 3 _ _ hN hep hle mat_106
        (h_loc_20751 3 (htop 3 (by decide))) (by simp [tra_100, exi_116, hs0]))
      (by
        have h := h_loc_20751 2 (htop 2 (by decide))
        rw [transformed_minor_sq] at h
        convert h using 3
        simp [tra_100, exi_116, exi_101]
        try ring)
      (fun h0 h1 h2' => valuation_lt_of_alternating_sum_eq_zero S.wei_121 (fun k => a k * m768693 D S.δ0 a k) _
        (alternating_sum_cofactor_eq_zero D S.δ0 a) 2 (by
          intro j hj
          fin_cases j <;> first | exact absurd rfl hj | assumption))
      (dyadic_balanced_coordinate_bound D S.wei_121 a _ _ hN hep h2 hle mat_106 hs.eq 0 1 hs0 _
        (by unfold exi_101; ring))
      (by
        have h := dyadic_balanced_coordinate_bound D S.wei_121 a _ _ hN hep h2 hle mat_106 hs.eq 3 1 hs0
          (a 2 ^ 7 * exi_101 D a 3 2 - a 0 ^ 7 * exi_101 D a 0 3) (by unfold exi_101; ring)
        rw [add_comm]
        refine valuation_add_lt_of_sub_lt S.wei_121 h2 h ?_
        rw [map_mul, map_pow, htop 0 (by decide)]
        exact mul_le_mul' le_rfl (mat_106 _ _))
      (valuation_power_bound_3 S.wei_121 a _ hN h2 hle hs.eq 1 hs0 _ (by ring))
    have h_loc_22368 := dyadic_valuation_comparison D S.wei_121 a _ _ hep h2 e hwe 0 3 2
      (htop 2 (by decide)) (valuation_power_bound_3 S.wei_121 a _ hN h2 hle hs.eq 1 hs0 _
        (by ring)) h_le_1936
    have h_lt_1004 := dyadic_valuation_comparison D S.wei_121 a _ _ hep h2 e hwe 0 2 3
      (htop 3 (by decide)) (valuation_power_bound_3 S.wei_121 a _ hN h2 hle hs.eq 1 hs0 _
        (by ring)) h_loc_16319
    have h_loc_22253 := dyadic_valuation_comparison D S.wei_121 a _ _ hep h2 e hwe 3 2 0
      (htop 0 (by decide)) (valuation_power_bound_3 S.wei_121 a _ hN h2 hle hs.eq 1 hs0 _
        (by ring)) h_arg_13573
    refine ⟨e, hwe, ?_⟩
    intro i j hij hi hj
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact absurd hi (ne_of_lt hs0)
      | exact absurd hj (ne_of_lt hs0)
      | exact h_loc_22368.1
      | exact h_loc_22368.2
      | exact h_lt_1004.1
      | exact h_lt_1004.2
      | exact h_loc_22253.1
      | exact h_loc_22253.2
  · have hs0 : S.wei_121 (a 2) < n746359 S.wei_121 a := eval2_smul_of_is_homogeneous
    obtain ⟨e, hwe, h_le_1936, h_loc_16319, h_arg_13573⟩ := small_coefficient_estimate S.wei_121 (n746359 S.wei_121 a)
      (f670928 D S.wei_121 a) hN hep h2 (a 2) (a 0) (a 3) (a 1) (exi_101 D a 0 3)
      (exi_101 D a 0 1) (exi_101 D a 3 1) (exi_101 D a 2 0) (exi_101 D a 2 3)
      (exi_101 D a 2 1) (m768693 D S.δ0 a 2) (m768693 D S.δ0 a 0) (m768693 D S.δ0 a 3)
      (m768693 D S.δ0 a 1) hs0 (htop 0 (by decide)) (htop 3 (by decide))
      (htop 1 (by decide)) (mat_106 _ _) (mat_106 _ _) (mat_106 _ _) (mat_106 _ _) (mat_106 _ _) (mat_106 _ _)
      (fun h12 h13 h23 tangent_size_one_of_height_axioms rat_norm_inv_two_le_one hq3 => h_exists_82 fun i j => by
        fin_cases i <;> fin_cases j <;>
          first
          | assumption
          | (rw [wronskian_antisymm, Valuation.map_neg]; assumption)
          | (simp [exi_101]; exact h_loc_1940))
      (wronskian_three_term_relation D a 2 0 3)
      (wronskian_three_term_relation D a 2 0 1)
      (wronskian_three_term_relation D a 2 3 1) (hmi 2)
      (balanced_coordinate_bound D S.wei_121 S.δ0 a 0 _ _ hN hep hle mat_106
        (h_loc_20751 0 (htop 0 (by decide))) (by simp [tra_100, exi_116, hs0]))
      (balanced_coordinate_bound D S.wei_121 S.δ0 a 3 _ _ hN hep hle mat_106
        (h_loc_20751 3 (htop 3 (by decide))) (by simp [tra_100, exi_116, hs0]))
      (by
        have h := h_loc_20751 1 (htop 1 (by decide))
        rw [transformed_minor_sq] at h
        convert h using 3
        simp [tra_100, exi_116, exi_101]
        try ring)
      (fun h0 h1 h2' => valuation_lt_of_alternating_sum_eq_zero S.wei_121 (fun k => a k * m768693 D S.δ0 a k) _
        (alternating_sum_cofactor_eq_zero D S.δ0 a) 1 (by
          intro j hj
          fin_cases j <;> first | exact absurd rfl hj | assumption))
      (dyadic_balanced_coordinate_bound D S.wei_121 a _ _ hN hep h2 hle mat_106 hs.eq 0 2 hs0 _
        (by unfold exi_101; ring))
      (by
        have h := dyadic_balanced_coordinate_bound D S.wei_121 a _ _ hN hep h2 hle mat_106 hs.eq 3 2 hs0
          (a 1 ^ 7 * exi_101 D a 3 1 - a 0 ^ 7 * exi_101 D a 0 3) (by unfold exi_101; ring)
        rw [add_comm]
        refine valuation_add_lt_of_sub_lt S.wei_121 h2 h ?_
        rw [map_mul, map_pow, htop 0 (by decide)]
        exact mul_le_mul' le_rfl (mat_106 _ _))
      (valuation_power_bound_3 S.wei_121 a _ hN h2 hle hs.eq 2 hs0 _ (by ring))
    have h_loc_22368 := dyadic_valuation_comparison D S.wei_121 a _ _ hep h2 e hwe 0 3 1
      (htop 1 (by decide)) (valuation_power_bound_3 S.wei_121 a _ hN h2 hle hs.eq 2 hs0 _
        (by ring)) h_le_1936
    have h_lt_1004 := dyadic_valuation_comparison D S.wei_121 a _ _ hep h2 e hwe 0 1 3
      (htop 3 (by decide)) (valuation_power_bound_3 S.wei_121 a _ hN h2 hle hs.eq 2 hs0 _
        (by ring)) h_loc_16319
    have h_loc_22253 := dyadic_valuation_comparison D S.wei_121 a _ _ hep h2 e hwe 3 1 0
      (htop 0 (by decide)) (valuation_power_bound_3 S.wei_121 a _ hN h2 hle hs.eq 2 hs0 _
        (by ring)) h_arg_13573
    refine ⟨e, hwe, ?_⟩
    intro i j hij hi hj
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact absurd hi (ne_of_lt hs0)
      | exact absurd hj (ne_of_lt hs0)
      | exact h_loc_22368.1
      | exact h_loc_22368.2
      | exact h_lt_1004.1
      | exact h_lt_1004.2
      | exact h_loc_22253.1
      | exact h_loc_22253.2
  · have hs0 : S.wei_121 (a 3) < n746359 S.wei_121 a := eval2_smul_of_is_homogeneous
    obtain ⟨e, hwe, h_le_1936, h_loc_16319, h_arg_13573⟩ := small_coefficient_estimate S.wei_121 (n746359 S.wei_121 a)
      (f670928 D S.wei_121 a) hN hep h2 (a 3) (a 1) (a 2) (a 0) (exi_101 D a 1 2)
      (exi_101 D a 1 0) (exi_101 D a 2 0) (exi_101 D a 3 1) (exi_101 D a 3 2)
      (exi_101 D a 3 0) (m768693 D S.δ0 a 3) (m768693 D S.δ0 a 1) (m768693 D S.δ0 a 2)
      (m768693 D S.δ0 a 0) hs0 (htop 1 (by decide)) (htop 2 (by decide))
      (htop 0 (by decide)) (mat_106 _ _) (mat_106 _ _) (mat_106 _ _) (mat_106 _ _) (mat_106 _ _) (mat_106 _ _)
      (fun h12 h13 h23 tangent_size_one_of_height_axioms rat_norm_inv_two_le_one hq3 => h_exists_82 fun i j => by
        fin_cases i <;> fin_cases j <;>
          first
          | assumption
          | (rw [wronskian_antisymm, Valuation.map_neg]; assumption)
          | (simp [exi_101]; exact h_loc_1940))
      (wronskian_three_term_relation D a 3 1 2)
      (wronskian_three_term_relation D a 3 1 0)
      (wronskian_three_term_relation D a 3 2 0) (hmi 3)
      (balanced_coordinate_bound D S.wei_121 S.δ0 a 1 _ _ hN hep hle mat_106
        (h_loc_20751 1 (htop 1 (by decide))) (by simp [tra_100, exi_116, hs0]))
      (balanced_coordinate_bound D S.wei_121 S.δ0 a 2 _ _ hN hep hle mat_106
        (h_loc_20751 2 (htop 2 (by decide))) (by simp [tra_100, exi_116, hs0]))
      (by
        have h := h_loc_20751 0 (htop 0 (by decide))
        rw [transformed_minor_sq] at h
        convert h using 3
        simp [tra_100, exi_116, exi_101]
        try ring)
      (fun h0 h1 h2' => valuation_lt_of_alternating_sum_eq_zero S.wei_121 (fun k => a k * m768693 D S.δ0 a k) _
        (alternating_sum_cofactor_eq_zero D S.δ0 a) 0 (by
          intro j hj
          fin_cases j <;> first | exact absurd rfl hj | assumption))
      (dyadic_balanced_coordinate_bound D S.wei_121 a _ _ hN hep h2 hle mat_106 hs.eq 1 3 hs0 _
        (by unfold exi_101; ring))
      (by
        have h := dyadic_balanced_coordinate_bound D S.wei_121 a _ _ hN hep h2 hle mat_106 hs.eq 2 3 hs0
          (a 0 ^ 7 * exi_101 D a 2 0 - a 1 ^ 7 * exi_101 D a 1 2) (by unfold exi_101; ring)
        rw [add_comm]
        refine valuation_add_lt_of_sub_lt S.wei_121 h2 h ?_
        rw [map_mul, map_pow, htop 1 (by decide)]
        exact mul_le_mul' le_rfl (mat_106 _ _))
      (valuation_power_bound_3 S.wei_121 a _ hN h2 hle hs.eq 3 hs0 _ (by ring))
    have h_loc_22368 := dyadic_valuation_comparison D S.wei_121 a _ _ hep h2 e hwe 1 2 0
      (htop 0 (by decide)) (valuation_power_bound_3 S.wei_121 a _ hN h2 hle hs.eq 3 hs0 _
        (by ring)) h_le_1936
    have h_lt_1004 := dyadic_valuation_comparison D S.wei_121 a _ _ hep h2 e hwe 1 0 2
      (htop 2 (by decide)) (valuation_power_bound_3 S.wei_121 a _ hN h2 hle hs.eq 3 hs0 _
        (by ring)) h_loc_16319
    have h_loc_22253 := dyadic_valuation_comparison D S.wei_121 a _ _ hep h2 e hwe 2 0 1
      (htop 1 (by decide)) (valuation_power_bound_3 S.wei_121 a _ hN h2 hle hs.eq 3 hs0 _
        (by ring)) h_arg_13573
    refine ⟨e, hwe, ?_⟩
    intro i j hij hi hj
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact absurd hi (ne_of_lt hs0)
      | exact absurd hj (ne_of_lt hs0)
      | exact h_loc_22368.1
      | exact h_loc_22368.2
      | exact h_lt_1004.1
      | exact h_lt_1004.2
      | exact h_loc_22253.1
      | exact h_loc_22253.2

theorem lt_of_log_lt_nonzero_1 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : eta_100 γ < eta_100 γ') :
    γ < γ' := by
  rw [eq_of_power_series_of_neg_coeff_zero h, eq_of_power_series_of_neg_coeff_zero h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem directional_weight_comparison {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData p K F D) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0)
    (hgh : S.wei_121 g < S.wei_121 h) : eta_100 (S.wei_121 g) < eta_100 (S.wei_121 h) := by
  have hg0 : S.wei_121 g ≠ 0 := by simpa using hg
  have log_height_linear_family : S.wei_121 h ≠ 0 := by simpa using hh
  rcases lt_trichotomy (eta_100 (S.wei_121 g)) (eta_100 (S.wei_121 h)) with hl | hl | hl
  · exact hl
  · exact absurd (eq_limit_of_normalized_gap hg0 log_height_linear_family hl (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1])) (ne_of_lt hgh)
  · exact absurd (lt_of_log_lt_nonzero_1 log_height_linear_family hg0 hl) (not_lt_of_gt hgh)

theorem directional_valuation_eq_of_sub_lt {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData p K F D) {g g' : F} (h : S.wei_121 (g' - g) < S.wei_121 g)
    (d : S.Dir) : S.w d g' = S.w d g := by
  by_cases h0 : g' - g = 0
  · rw [sub_eq_zero.mp h0]
  have hg : g ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact not_lt_zero h
  have hl := directional_weight_comparison S h0 hg h
  have hlt : S.w d (g' - g) < S.w d g :=
    lt_of_log_lt_nonzero_1 (by simpa using h0) (by simpa using hg)
      (by rw [S.size, S.size]; exact hl)
  have e : g' = g + (g' - g) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left _ hlt]

theorem directional_valuation_lt_1 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData p K F D) {g h : F} (hgh : S.wei_121 g < S.wei_121 h) (d : S.Dir) :
    S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    rw [map_zero] at hgh
    exact not_lt_zero hgh
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact zero_lt_iff.mpr (by simpa using hh)
  exact lt_of_log_lt_nonzero_1 (by simpa using hg) (by simpa using hh)
    (by rw [S.size, S.size]; exact directional_weight_comparison S hg hh hgh)

theorem directional_two_lt_one {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  have hs : S.wei_121 2 < S.wei_121 1 := by
    have := S.small
    rw [map_one]
    exact_mod_cast this
  have := directional_valuation_lt_1 S hs d
  rwa [map_one] at this


theorem directional_valuation_of_equal_values {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (e : F)
    (he : S.wei_121 e * n746359 S.wei_121 a ^ 8 = f670928 D S.wei_121 a ∧ ∀ i j, i ≠ j → S.wei_121 (a i) = n746359 S.wei_121 a →
      S.wei_121 (a j) = n746359 S.wei_121 a → S.wei_121 (a i ^ 8 + a j ^ 8) = n746359 S.wei_121 a ^ 8 ∧
        S.wei_121 (exi_101 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.wei_121 a)
    (i j : Fin 4) (hij : i ≠ j) (hi : S.wei_121 (a i) = n746359 S.wei_121 a) (hj : S.wei_121 (a j) = n746359 S.wei_121 a)
    (d : S.Dir) : S.w d (e * (a i ^ 8 + a j ^ 8)) = S.w d (exi_101 D a i j / (a i * a j)) := by
  obtain ⟨hu, hl⟩ := he.2 i j hij hi hj
  refine (directional_valuation_eq_of_sub_lt S ?_ d).symm
  rw [map_mul, hu, he.1]
  exact hl

theorem top_fiber_estimate (h_le_3895 : Choice) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a)
    (ht : Top S a (algebraMap K F z) X) (d : S.Dir) (q : Fin 3 × Bool)
    (hq : measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q)) :
    distinguished_value_1 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q) ≤ X ^ 2 ∧
      valuation_threshold D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q) ≤ S.w d 2 * X := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h := (h_le_3895 K F D (S.w d) (S.δ d) a _ (directional_two_lt_one S d) (S.ap d) hz' hs q).2 hq
  rw [← h.1, ← h.2.1]
  exact ⟨ht.1.2.2.2 d, ht.2.2.2 d⟩

theorem value_log_mul {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    sum_109 (γ * γ') = sum_109 γ + sum_109 γ' ∧ eta_100 (γ * γ') = eta_100 γ + eta_100 γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul]
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul,
    ofLex_add, Prod.fst_add, Prod.snd_add]
  exact ⟨by ring, trivial⟩

theorem le_of_nonneg_complement {γ X : Γ} (h : γ ≠ 0) (hX : X ≠ 0) (hl : eta_100 γ = eta_100 X)
    (finite_criterion_of_specialization : sum_109 X = 0) (h0 : 0 ≤ sum_109 γ) : γ ≤ X :=
  (valuation_le_iff_inv_mul_mem_comap h hX hl).mpr (by omega)

theorem valuation_eq_one_of_pow_eight_eq_neg_one {F : Type} [Field F] (w : Valuation F Γ) {ζ : F}
    (hz : ζ ^ 8 = -1) : w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← map_pow, hz, Valuation.map_neg, map_one]
  exact (pow_eq_one_iff.mp h).resolve_right (by norm_num)

theorem sup_invariant_under_permutation {ι : Type} [Fintype ι] (f g : ι → Γ) (τ : ι ≃ ι)
    (h : ∀ i, f i = g (τ i)) : Finset.univ.sup f = Finset.univ.sup g := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => (h i).symm ▸ Finset.le_sup (f := g) (Finset.mem_univ _)
  · refine Finset.sup_le fun j _ => ?_
    rw [← τ.apply_symm_apply j, ← h]
    exact Finset.le_sup (f := f) (Finset.mem_univ _)

theorem coordinate_algebra_map_representation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a b : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (c : Fin 4 → K) (hc : ∀ i, w (algebraMap K F (c i)) = 1)
    (hb : ∀ i, b i = algebraMap K F (c i) * a (σ i)) :
    n746359 w b = n746359 w a ∧ f670928 D w b = f670928 D w a := by
  have wed_100 : ∀ i, w (b i) = w (a (σ i)) := fun i => by rw [hb, map_mul, hc, one_mul]
  have hp : ∀ i j, w (exi_101 D b i j) = w (exi_101 D a (σ i) (σ j)) := by
    intro i j
    have e : exi_101 D b i j =
        algebraMap K F (c i) * algebraMap K F (c j) * exi_101 D a (σ i) (σ j) := by
      simp only [exi_101, hb, Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul]
      ring
    rw [e, map_mul, map_mul, hc, hc, one_mul, one_mul]
  have hN : n746359 w b = n746359 w a := sup_invariant_under_permutation _ _ σ wed_100
  refine ⟨hN, ?_⟩
  unfold f670928
  rw [hN, sup_invariant_under_permutation (fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2))
    (fun q : Fin 4 × Fin 4 => w (exi_101 D a q.1 q.2)) (σ.prodCongr σ) fun q => hp q.1 q.2]

theorem twist_algebra_map_decomposition {K F : Type} [Field K] [Field F] [Algebra K F] (a : Fin 4 → F)
    (z : K) (q : Fin 3 × Bool) :
    ∃ (σ : Equiv.Perm (Fin 4)) (c : Fin 4 → K), (∀ i, c i = 1 ∨ c i = z) ∧
      ∀ i, exi_103 a (algebraMap K F z) q i = algebraMap K F (c i) * a (σ i) := by
  obtain ⟨k, s⟩ := q
  fin_cases k <;> cases s
  · exact ⟨1, fun _ => 1, fun _ => Or.inl rfl, fun i => by fin_cases i <;> simp [exi_103, max_101, pro_100]⟩
  · exact ⟨⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩, fun _ => 1, fun _ => Or.inl rfl,
      fun i => by fin_cases i <;> simp [exi_103, max_101, pro_100, exi_116]⟩
  · exact ⟨Equiv.swap 1 2, fun _ => 1, fun _ => Or.inl rfl,
      fun i => by fin_cases i <;> simp [exi_103, max_101, pro_100, Equiv.swap_apply_of_ne_of_ne]⟩
  · exact ⟨⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩, fun _ => 1, fun _ => Or.inl rfl,
      fun i => by fin_cases i <;> simp [exi_103, max_101, pro_100, exi_116]⟩
  · exact ⟨⟨![0, 3, 2, 1], ![0, 3, 2, 1], by decide, by decide⟩, ![1, z, 1, z],
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [exi_103, max_101, pro_100]⟩
  · exact ⟨⟨![2, 1, 0, 3], ![2, 1, 0, 3], by decide, by decide⟩, ![1, z, 1, z],
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [exi_103, max_101, pro_100, exi_116]⟩

theorem coordinate_weight_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (q : Fin 3 × Bool) :
    n746359 w (exi_103 a (algebraMap K F z) q) = n746359 w a ∧ f670928 D w (exi_103 a (algebraMap K F z) q) = f670928 D w a := by
  obtain ⟨σ, c, hc, hb⟩ := twist_algebra_map_decomposition a z q
  have hu : w (algebraMap K F z) = 1 :=
    valuation_eq_one_of_pow_eight_eq_neg_one w (by rw [← map_pow, hz, map_neg, map_one])
  refine coordinate_algebra_map_representation D w a _ σ c (fun i => ?_) hb
  rcases hc i with h | h <;> rw [h]
  · rw [map_one, map_one]
  · exact hu

theorem fourth_power_product_le {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData p K F D) (a : Fin 4 → F) (i j : Fin 4) :
    S.wei_121 (a i ^ 4 * a j ^ 4) ≤ n746359 S.wei_121 a ^ 8 := by
  have hi : S.wei_121 (a i) ≤ n746359 S.wei_121 a :=
    Finset.le_sup (f := fun k => S.wei_121 (a k)) (Finset.mem_univ i)
  have hj : S.wei_121 (a j) ≤ n746359 S.wei_121 a :=
    Finset.le_sup (f := fun k => S.wei_121 (a k)) (Finset.mem_univ j)
  rw [map_mul, map_pow, map_pow, show 8 = 4 + 4 from rfl, pow_add]
  exact mul_le_mul' (pow_le_pow_left' hi 4) (pow_le_pow_left' hj 4)

theorem weight_bound_of_power_gap {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (x y c : F) (hN : n746359 S.wei_121 a ≠ 0)
    (hy : S.wei_121 y = n746359 S.wei_121 a ^ 8) (hc : S.wei_121 c ≤ n746359 S.wei_121 a ^ 8) (hxy : x - y = 2 * c)
    (d : S.Dir) : S.w d x = S.w d y := by
  refine directional_valuation_eq_of_sub_lt S ?_ d
  have h2 : S.wei_121 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hpos : 0 < n746359 S.wei_121 a ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  rw [hxy, hy, map_mul]
  calc S.wei_121 2 * S.wei_121 c ≤ S.wei_121 2 * n746359 S.wei_121 a ^ 8 := mul_le_mul' le_rfl hc
    _ < n746359 S.wei_121 a ^ 8 := mul_lt_of_lt_one_left hpos h2

theorem fourth_power_gap_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hN : n746359 S.wei_121 a ≠ 0) (hP : S.wei_121 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.wei_121 a ^ 4) (i j : Fin 4)
    (hij : i = 0 ∧ j = 1 ∨ i = 2 ∧ j = 3) (d : S.Dir) :
    S.w d (a i ^ 8 + a j ^ 8) = S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := by
  have hy : S.wei_121 ((a 0 ^ 4 - a 1 ^ 4) ^ 2) = n746359 S.wei_121 a ^ 8 := by rw [map_pow, hP, ← pow_mul]
  rw [← map_pow]
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact weight_bound_of_power_gap S a _ _ _ hN hy (fourth_power_product_le S a 0 1) (by ring) d
  · exact weight_bound_of_power_gap S a _ _ (a 2 ^ 4 * a 2 ^ 4 - a 0 ^ 4 * a 0 ^ 4 + a 0 ^ 4 * a 1 ^ 4)
      hN hy (Valuation.map_add_le _ (Valuation.map_sub_le _ (fourth_power_product_le S a 2 2)
        (fourth_power_product_le S a 0 0)) (fourth_power_product_le S a 0 1))
      (by linear_combination heq) d

theorem valuation_fourth_power_sub {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hN : n746359 S.wei_121 a ≠ 0) (hR : S.wei_121 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4) (i j : Fin 4)
    (hij : i = 0 ∧ j = 2 ∨ i = 1 ∧ j = 3) (d : S.Dir) :
    S.w d (a i ^ 8 + a j ^ 8) = S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
  have hy : S.wei_121 ((a 0 ^ 4 - a 2 ^ 4) ^ 2) = n746359 S.wei_121 a ^ 8 := by rw [map_pow, hR, ← pow_mul]
  rw [← map_pow]
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact weight_bound_of_power_gap S a _ _ _ hN hy (fourth_power_product_le S a 0 2) (by ring) d
  · exact weight_bound_of_power_gap S a _ _ (a 1 ^ 4 * a 1 ^ 4 - a 0 ^ 4 * a 0 ^ 4 + a 0 ^ 4 * a 2 ^ 4)
      hN hy (Valuation.map_add_le _ (Valuation.map_sub_le _ (fourth_power_product_le S a 1 1)
        (fourth_power_product_le S a 0 0)) (fourth_power_product_le S a 0 2))
      (by linear_combination heq) d

theorem fourth_power_difference_condition {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hN : n746359 S.wei_121 a ≠ 0) (hQ : S.wei_121 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4) (i j : Fin 4)
    (hij : i = 1 ∧ j = 2 ∨ i = 0 ∧ j = 3) (d : S.Dir) :
    S.w d (a i ^ 8 + a j ^ 8) = S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 := by
  have hy : S.wei_121 ((a 1 ^ 4 - a 2 ^ 4) ^ 2) = n746359 S.wei_121 a ^ 8 := by rw [map_pow, hQ, ← pow_mul]
  rw [← map_pow]
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact weight_bound_of_power_gap S a _ _ _ hN hy (fourth_power_product_le S a 1 2) (by ring) d
  · exact weight_bound_of_power_gap S a _ _ (a 1 ^ 4 * a 2 ^ 4) hN hy (fourth_power_product_le S a 1 2)
      (by linear_combination heq) d

theorem quadratic_valuation_comparison {F : Type} [Field F] (w : Valuation F Γ)
    (e P R Q L1 L2 period_coordinate_list dedekind_valuation_condition_1 matrix_inv_and_det_derivative_formulas complex_submonoid : F) (h1 : w (e * dedekind_valuation_condition_1) = w L1) (h2 : w (e * matrix_inv_and_det_derivative_formulas) = w L2)
    (h3 : w (e * complex_submonoid) = w period_coordinate_list) (dedekind_valuation : w dedekind_valuation_condition_1 = w P ^ 2) (double_le_scaled_pow : w matrix_inv_and_det_derivative_formulas = w R ^ 2)
    (h_loc_369 : w complex_submonoid = w Q ^ 2) :
    w (e ^ 2 * P ^ 2 * R * Q) ^ 2 = w L1 ^ 2 * w L2 * w period_coordinate_list ∧
      w (e ^ 2 * P * R ^ 2 * Q) ^ 2 = w L1 * w L2 ^ 2 * w period_coordinate_list := by
  rw [← h1, ← h2, ← h3]
  simp only [map_mul, dedekind_valuation, double_le_scaled_pow, h_loc_369, pow_succ, pow_zero, one_mul]
  constructor <;> ac_rfl

theorem fourth_difference_base_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hN : n746359 S.wei_121 a ≠ 0) (X : Γ)
    (h1 : S.wei_121 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.wei_121 a ^ 4 ∧ S.wei_121 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4 ∧
      S.wei_121 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4)
    (e : F) (he : S.wei_121 e * n746359 S.wei_121 a ^ 8 = f670928 D S.wei_121 a ∧ ∀ i j, i ≠ j → S.wei_121 (a i) = n746359 S.wei_121 a →
      S.wei_121 (a j) = n746359 S.wei_121 a → S.wei_121 (a i ^ 8 + a j ^ 8) = n746359 S.wei_121 a ^ 8 ∧
        S.wei_121 (exi_101 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.wei_121 a)
    (d : S.Dir) (i j k l m n : Fin 4) (hij : i = 0 ∧ j = 1 ∨ i = 2 ∧ j = 3)
    (exists_compatible_local_transform : k = 0 ∧ l = 2 ∨ k = 1 ∧ l = 3) (hmn : m = 1 ∧ n = 2 ∨ m = 0 ∧ n = 3)
    (hi : S.wei_121 (a i) = n746359 S.wei_121 a) (hj : S.wei_121 (a j) = n746359 S.wei_121 a)
    (hk : S.wei_121 (a k) = n746359 S.wei_121 a) (hl : S.wei_121 (a l) = n746359 S.wei_121 a)
    (hm : S.wei_121 (a m) = n746359 S.wei_121 a) (hn : S.wei_121 (a n) = n746359 S.wei_121 a)
    (hG : S.w d (exi_101 D a i j / (a i * a j)) ^ 2 * S.w d (exi_101 D a k l / (a k * a l)) *
      S.w d (exi_101 D a m n / (a m * a n)) ≤ X ^ 2)
    (hG' : S.w d (exi_101 D a i j / (a i * a j)) * S.w d (exi_101 D a k l / (a k * a l)) ^ 2 *
      S.w d (exi_101 D a m n / (a m * a n)) ≤ X ^ 2) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have h_ne_78 : i ≠ j := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have h_ne_18 : k ≠ l := by rcases exists_compatible_local_transform with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have h_ne_228 : m ≠ n := by rcases hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  obtain ⟨s1, s2⟩ := quadratic_valuation_comparison (S.w d) e _ _ _ _ _ _ _ _ _
    (directional_valuation_of_equal_values S a e he i j h_ne_78 hi hj d)
    (directional_valuation_of_equal_values S a e he k l h_ne_18 hk hl d)
    (directional_valuation_of_equal_values S a e he m n h_ne_228 hm hn d)
    (fourth_power_gap_estimate S a heq hN h1.1 i j hij d)
    (valuation_fourth_power_sub S a heq hN h1.2.1 k l exists_compatible_local_transform d)
    (fourth_power_difference_condition S a heq hN h1.2.2 m n hmn d)
  exact ⟨(pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp (s1 ▸ hG),
    (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp (s2 ▸ hG')⟩

theorem maximal_pair_condition {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (h_loc_7251 : ∀ i j, i ≠ j → max (w (a i)) (w (a j)) = n746359 w a) :
    (∃ i j : Fin 4, (i = 0 ∧ j = 1 ∨ i = 2 ∧ j = 3) ∧ w (a i) = n746359 w a ∧ w (a j) = n746359 w a) ∧
    (∃ i j : Fin 4, (i = 0 ∧ j = 2 ∨ i = 1 ∧ j = 3) ∧ w (a i) = n746359 w a ∧ w (a j) = n746359 w a) ∧
    (∃ i j : Fin 4, (i = 1 ∧ j = 2 ∨ i = 0 ∧ j = 3) ∧ w (a i) = n746359 w a ∧ w (a j) = n746359 w a) := by
  have t : ∀ i j : Fin 4, i ≠ j → w (a i) = n746359 w a ∨ w (a j) = n746359 w a := fun i j h => by
    rcases max_choice (w (a i)) (w (a j)) with e | e <;> rw [h_loc_7251 i j h] at e
    · exact Or.inl e.symm
    · exact Or.inr e.symm
  have h_lt_695 := t 0 1 (by decide)
  have h_lt_761 := t 0 2 (by decide)
  have h_lt_1296 := t 0 3 (by decide)
  have h_lt_108 := t 1 2 (by decide)
  have h_lt_155 := t 1 3 (by decide)
  have h_lt_796 := t 2 3 (by decide)
  refine ⟨?_, ?_, ?_⟩
  · by_cases h0 : w (a 0) = n746359 w a
    · by_cases h1 : w (a 1) = n746359 w a
      · exact ⟨0, 1, Or.inl ⟨rfl, rfl⟩, h0, h1⟩
      · exact ⟨2, 3, Or.inr ⟨rfl, rfl⟩, h_lt_108.resolve_left h1, h_lt_155.resolve_left h1⟩
    · exact ⟨2, 3, Or.inr ⟨rfl, rfl⟩, h_lt_761.resolve_left h0, h_lt_1296.resolve_left h0⟩
  · by_cases h0 : w (a 0) = n746359 w a
    · by_cases h2 : w (a 2) = n746359 w a
      · exact ⟨0, 2, Or.inl ⟨rfl, rfl⟩, h0, h2⟩
      · exact ⟨1, 3, Or.inr ⟨rfl, rfl⟩, h_lt_108.resolve_right h2, h_lt_796.resolve_left h2⟩
    · exact ⟨1, 3, Or.inr ⟨rfl, rfl⟩, h_lt_695.resolve_left h0, h_lt_1296.resolve_left h0⟩
  · by_cases h1 : w (a 1) = n746359 w a
    · by_cases h2 : w (a 2) = n746359 w a
      · exact ⟨1, 2, Or.inl ⟨rfl, rfl⟩, h1, h2⟩
      · exact ⟨0, 3, Or.inr ⟨rfl, rfl⟩, h_lt_761.resolve_right h2, h_lt_796.resolve_left h2⟩
    · exact ⟨0, 3, Or.inr ⟨rfl, rfl⟩, h_lt_695.resolve_right h1, h_lt_155.resolve_left h1⟩

namespace ValuationInequalities

theorem normalized_fourth_ratio_bound {N m S p q ε X : Γ} (hN : N ≠ 0) (hm : m ≠ 0) (hp : p ≠ 0)
    (h_loc_6042 : p ≤ N ^ 4) (hε : ε * N ^ 8 * m * N ≤ S) (hq : q < p ^ 2 / N ^ 8)
    (int_109 : (S / N ^ 2) ^ 4 * (p ^ 2 / N ^ 8) ^ 2 / ((m / N) ^ 4 * max (p ^ 2 / N ^ 8) q) ≤ X ^ 2) :
    ε ^ 2 * p ^ 2 * N ^ 4 * N ^ 4 ≤ X ∧ ε ^ 2 * p * (N ^ 4) ^ 2 * N ^ 4 ≤ X := by
  rw [max_eq_left hq.le] at int_109
  have h2 : (ε ^ 2 * p * (N ^ 4) ^ 2 * N ^ 4) ^ 2 ≤ X ^ 2 := by
    calc (ε ^ 2 * p * (N ^ 4) ^ 2 * N ^ 4) ^ 2
        = ((ε * N ^ 8 * m * N) / N ^ 2) ^ 4 * (p ^ 2 / N ^ 8) ^ 2 /
          ((m / N) ^ 4 * (p ^ 2 / N ^ 8)) := by field_simp
      _ ≤ (S / N ^ 2) ^ 4 * (p ^ 2 / N ^ 8) ^ 2 / ((m / N) ^ 4 * (p ^ 2 / N ^ 8)) := by
        gcongr
        all_goals exact zero_le
      _ ≤ X ^ 2 := int_109
  have h3 := (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h2
  refine ⟨le_trans ?_ h3, h3⟩
  have h4 : p ^ 2 * N ^ 4 ≤ p * (N ^ 4) ^ 2 := by
    rw [sq, sq, mul_assoc]
    exact mul_le_mul' le_rfl (mul_le_mul' h_loc_6042 le_rfl)
  calc ε ^ 2 * p ^ 2 * N ^ 4 * N ^ 4 = ε ^ 2 * (p ^ 2 * N ^ 4) * N ^ 4 := by
        rw [mul_assoc (ε ^ 2)]
    _ ≤ ε ^ 2 * (p * (N ^ 4) ^ 2) * N ^ 4 := by gcongr
    _ = ε ^ 2 * p * (N ^ 4) ^ 2 * N ^ 4 := by simp only [mul_assoc]

theorem exists_coordinate_attaining_height {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) :
    ∃ k, n746359 w a = w (a k) := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (a i)
  exact ⟨k, hk⟩

theorem height_ne_zero_of_first_ne_zero {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (ha : a 0 ≠ 0) : n746359 w a ≠ 0 := by
  intro h0
  have h := Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ (0 : Fin 4))
  have h' : w (a 0) = 0 := le_antisymm (le_of_le_of_eq h h0) zero_le
  exact ha ((Valuation.zero_iff w).mp h')

theorem valuation_eq_of_eighth_power_relation {F : Type} [Field F] (w : Valuation F Γ) (x y u v : F) (N : Γ)
    (hex : w x = N ∨ w y = N ∨ w u = N ∨ w v = N) (hu : w u ≤ N) (wed_100 : w v ≤ N)
    (hx : w x < N) (hy : w y < N) (heq : u ^ 8 - v ^ 8 = x ^ 8 - y ^ 8) :
    w u = N ∧ w v = N := by
  have hs : w (u ^ 8 - v ^ 8) < N ^ 8 := by
    rw [heq]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
    · rw [map_pow]; exact pow_lt_pow_left₀ hx zero_le (by norm_num)
    · rw [map_pow]; exact pow_lt_pow_left₀ hy zero_le (by norm_num)
  have hN : w u = N ∨ w v = N := by
    rcases hex with h | h | h | h
    · exact absurd h (ne_of_lt hx)
    · exact absurd h (ne_of_lt hy)
    · exact Or.inl h
    · exact Or.inr h
  rcases hN with h | h
  · refine ⟨h, ?_⟩
    by_contra eva_108
    have hlt : w (v ^ 8) < w (u ^ 8) := by
      rw [map_pow, map_pow, h]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne wed_100 eva_108) zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ hlt, map_pow, h] at hs
    exact lt_irrefl _ hs
  · refine ⟨?_, h⟩
    by_contra eva_108
    have hlt : w (u ^ 8) < w (v ^ 8) := by
      rw [map_pow, map_pow, h]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hu eva_108) zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ hlt, map_pow, h] at hs
    exact lt_irrefl _ hs

theorem exists_directional_maximizer_in_pair {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (i j : Fin 4) (is_compatible_lie_extension : Γ)
    (hmax : max (S.wei_121 (a i)) (S.wei_121 (a j)) = is_compatible_lie_extension) (d : S.Dir) :
    ∃ c, (c = i ∨ c = j) ∧ S.wei_121 (a c) = is_compatible_lie_extension ∧
      S.w d (a c) = max (S.w d (a i)) (S.w d (a j)) := by
  rcases lt_trichotomy (S.wei_121 (a i)) (S.wei_121 (a j)) with h | h | h
  · have hd := directional_valuation_lt_1 S h d
    exact ⟨j, Or.inr rfl, by rw [← hmax, max_eq_right h.le], (max_eq_right hd.le).symm⟩
  · have hi : S.wei_121 (a i) = is_compatible_lie_extension := by rw [← hmax, h, max_self]
    rcases le_total (S.w d (a i)) (S.w         d (a j)) with hd | hd
    · exact ⟨j, Or.inr rfl, by rw [←           h]; exact hi, (max_eq_right hd).symm⟩
    · exact ⟨i, Or.inl rfl, hi, (max_eq_left   hd).symm⟩
  · have hd := directional_valuation_lt_1 S h d
    exact ⟨i, Or.inl rfl, by rw [← hmax, max_eq_left h.le], (max_eq_left hd.le).symm⟩

theorem coordinate_attains_base_height {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (t : Fin 4) (d : S.Dir)
    (ht : S.w d (a t) = n746359 (S.w d) a) : S.wei_121 (a t) = n746359 S.wei_121 a := by
  obtain ⟨k, hk⟩ := exists_coordinate_attaining_height S.wei_121 a
  refine le_antisymm (Finset.le_sup (f := fun i => S.wei_121 (a i)) (Finset.mem_univ t)) ?_
  rw [hk]
  by_contra h
  have hd := directional_valuation_lt_1 S (not_le.mp h) d
  rw [ht] at hd
  exact absurd (Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ k)) (not_le.mpr hd)

theorem directional_fourth_difference {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (hN : n746359 S.wei_121 a ≠ 0)
    (hP : S.wei_121 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.wei_121 a ^ 4) (d : S.Dir) :
    S.w d (a 0 ^ 8 - a 1 ^ 8) = S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := by
  have hy : S.wei_121 ((a 0 ^ 4 - a 1 ^ 4) ^ 2) = n746359 S.wei_121 a ^ 8 := by rw [map_pow, hP, ← pow_mul]
  have h1 : S.wei_121 (a 1) ≤ n746359 S.wei_121 a :=
    Finset.le_sup (f := fun k => S.wei_121 (a k)) (Finset.mem_univ 1)
  have hc : S.wei_121 (a 1 ^ 4 * (a 0 ^ 4 - a 1 ^ 4)) ≤ n746359 S.wei_121 a ^ 8 := by
    rw [map_mul, map_pow, hP, show 8 = 4 + 4 from rfl, pow_add]
    exact mul_le_mul' (pow_le_pow_left' h1 4) le_rfl
  rw [← map_pow]
  exact weight_bound_of_power_gap S a _ _ _ hN hy hc (by ring) d

theorem directional_fourth_power_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (hN : n746359 S.wei_121 a ≠ 0)
    (hP : S.wei_121 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.wei_121 a ^ 4) (c : Fin 4) (d : S.Dir) :
    S.w d 4 * S.w d (a c) ^ 8 < S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := by
  have h2 : S.wei_121 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hc : S.wei_121 (a c) ≤ n746359 S.wei_121 a :=
    Finset.le_sup (f := fun k => S.wei_121 (a k)) (Finset.mem_univ c)
  have hpos : 0 < n746359 S.wei_121 a ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h0 : S.wei_121 (4 * a c ^ 8) < S.wei_121 ((a 0 ^ 4 - a 1 ^ 4) ^ 2) := by
    rw [map_pow, hP, ← pow_mul, map_mul, map_pow, show (4 : F) = 2 * 2 by norm_num, map_mul]
    calc S.wei_121 2 * S.wei_121 2 * S.wei_121 (a c) ^ 8 ≤ S.wei_121 2 * n746359 S.wei_121 a ^ 8 :=
          mul_le_mul' ((mul_le_mul' le_rfl h2.le).trans_eq (mul_one _)) (pow_le_pow_left' hc 8)
      _ < n746359 S.wei_121 a ^ 8 := mul_lt_of_lt_one_left hpos h2
  have hd := directional_valuation_lt_1 S h0 d
  rwa [map_mul, map_pow, map_pow] at hd

theorem wronskian_estimate_of_equal_heights {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a b : Fin 4 → F) (e : F) (X : Γ) (i j : Fin 4)
    (hN : n746359 w a ≠ 0) (h_le_3292 : n746359 w b = n746359 w a) (h_arg_7981 : f670928 D w b = f670928 D w a)
    (hbe : w (loc_100 b) = w (a 0 ^ 4 - a 1 ^ 4) ^ 2) (hm0 : max (w (b 0)) (w (b 1)) ≠ 0)
    (hc : max (w (b 0)) (w (b 1)) * n746359 w a = w (a i) * w (a j))
    (hai : a i ≠ 0) (haj : a j ≠ 0)
    (hL : w (exi_101 D a i j / (a i * a j)) = w e * n746359 w a ^ 8)
    (hR : w (a 0 ^ 4 - a 2 ^ 4) = n746359 w a ^ 4) (hR' : w (a 1 ^ 4 - a 2 ^ 4) = n746359 w a ^ 4)
    (hP : a 0 ^ 4 - a 1 ^ 4 ≠ 0)
    (hq : w 4 * max (w (b 0)) (w (b 1)) ^ 8 < w (a 0 ^ 4 - a 1 ^ 4) ^ 2)
    (int_109 : p531163 D w b ≤ X ^ 2) :
    w (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      w (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hp : w (a 0 ^ 4 - a 1 ^ 4) ≠ 0 := by simpa using hP
  have h_loc_6042 : w (a 0 ^ 4 - a 1 ^ 4) ≤ n746359 w a ^ 4 := by
    have h0 : w (a 0) ≤ n746359 w a := Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ 0)
    have h1 : w (a 1) ≤ n746359 w a := Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ 1)
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · rw [map_pow]; exact pow_le_pow_left' h0 4
    · rw [map_pow]; exact pow_le_pow_left' h1 4
  have hij : w (exi_101 D a i j) = w e * n746359 w a ^ 8 * (w (a i) * w (a j)) := by
    rw [map_div₀, map_mul, div_eq_iff (mul_ne_zero (by simpa using hai) (by simpa using haj))]
      at hL
    exact hL
  have hε : w e * n746359 w a ^ 8 * max (w (b 0)) (w (b 1)) * n746359 w a ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D a q.1 q.2) := by
    rw [mul_assoc _ (max _ _), hc, ← hij]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hq' : w 4 * (max (w (b 0)) (w (b 1)) / n746359 w a) ^ 8 <
      w (a 0 ^ 4 - a 1 ^ 4) ^ 2 / n746359 w a ^ 8 := by
    rw [div_pow, ← mul_div_assoc]
    exact div_lt_div_of_pos_right hq (zero_lt_iff.mpr (pow_ne_zero _ hN))
  unfold p531163 o097893 e721402 at int_109
  rw [h_arg_7981, h_le_3292, hbe] at int_109
  have h := normalized_fourth_ratio_bound hN hm0 hp h_loc_6042 hε hq' int_109
  simp only [map_mul, map_pow, hR, hR']
  exact h

theorem directional_bound_of_correspondence_24 (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : LatticeSpanningWitness D S.wei_121 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.wei_121 a ^ 4)
    (hO : ¬ ∀ i j, S.wei_121 (a i - a j) < n746359 S.wei_121 a)
    (h_loc_7251 : ∀ i j, i ≠ j → max (S.wei_121 (a i)) (S.wei_121 (a j)) = n746359 S.wei_121 a)
    (hX : X = f670928 D S.wei_121 a ^ 2) (hjm : wei_130 D S.wei_121 S.δ0 a ≤ f670928 D S.wei_121 a)
    (h_loc_6260 : ∀ k, val_173 D S.wei_121 S.δ0 (tra_100 k a) ≤ S.wei_121 2 * f670928 D S.wei_121 a ^ 2)
    (h1 : S.wei_121 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.wei_121 a ^ 4 ∧ S.wei_121 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4 ∧
      S.wei_121 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4)
    (e : F) (he : S.wei_121 e * n746359 S.wei_121 a ^ 8 = f670928 D S.wei_121 a ∧ ∀ i j, i ≠ j → S.wei_121 (a i) = n746359 S.wei_121 a →
      S.wei_121 (a j) = n746359 S.wei_121 a → S.wei_121 (a i ^ 8 + a j ^ 8) = n746359 S.wei_121 a ^ 8 ∧
        S.wei_121 (exi_101 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.wei_121 a)
    (d : S.Dir)
    (s : Bool)
    (hr : measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (0, s)))
    (hc : e721402 (S.w d) (exi_103 a (algebraMap K F z) (0, s)) < 1)
    (int_109 : distinguished_value_1 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (0, s)) ≤ X ^ 2)
    (h_loc_20193 : valuation_threshold D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (0, s)) ≤ S.w d 2 * X) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  obtain ⟨h_le_3292, h_arg_7981⟩ := coordinate_weight_identity D (S.w d) a z hz (0, s)
  have hN := height_ne_zero_of_first_ne_zero (S.w d) a (hs.ne 0)
  have lie_103 := height_ne_zero_of_first_ne_zero S.wei_121 a (hs.ne 0)
  have hP0 : a 0 ^ 4 - a 1 ^ 4 ≠ 0 := by
    intro h
    have h' := h1.1
    rw [h, map_zero] at h'
    exact pow_ne_zero 4 lie_103 h'.symm
  have hpos : p531163 D (S.w d) (exi_103 a (algebraMap K F z) (0, s)) ≤ X ^ 2 :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) int_109
  have hem : max (S.w d (exi_103 a (algebraMap K F z) (0, s) 0))
      (S.w d (exi_103 a (algebraMap K F z) (0, s) 1)) < n746359 (S.w d) a := by
    unfold e721402 at hc
    rw [h_le_3292, div_lt_one₀ (zero_lt_iff.mpr hN)] at hc
    exact hc
  have h_loc_7519 := directional_fourth_difference S a lie_103 h1.1 d
  have hle : ∀ i, S.w d (a i) ≤ n746359 (S.w d) a := fun i =>
    Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ i)
  have hw0 : ∀ i, S.w d (a i) ≠ 0 := fun i => by simpa using hs.ne i
  obtain ⟨k, hk⟩ := exists_coordinate_attaining_height (S.w d) a
  have h_le_8537 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  cases s
  · have hb : exi_103 a (algebraMap K F z) (0, false) = a := by simp [exi_103, max_101, pro_100]
    rw [hb] at hem hpos h_le_3292 h_arg_7981
    have hx : S.w d (a 0) < n746359 (S.w d) a := (le_max_left _ _).trans_lt hem
    have hy : S.w d (a 1) < n746359 (S.w d) a := (le_max_right _ _).trans_lt hem
    have hex : S.w d (a 0) = n746359 (S.w d) a ∨ S.w d (a 1) = n746359 (S.w d) a ∨
        S.w d (a 2) = n746359 (S.w d) a ∨ S.w d (a 3) = n746359 (S.w d) a := by
      rcases h_le_8537 with rfl | rfl | rfl | rfl
      · exact Or.inl hk.symm
      · exact Or.inr (Or.inl hk.symm)
      · exact Or.inr (Or.inr (Or.inl hk.symm))
      · exact Or.inr (Or.inr (Or.inr hk.symm))
    obtain ⟨h2, -⟩ := valuation_eq_of_eighth_power_relation (S.w d) (a 0)                      (a 1) (a 2) (a 3) _ hex (hle 2)
      (hle 3) hx hy (by linear_combination (-1 : F) * hs.eq)
    have h_lt_1297 := coordinate_attains_base_height S a 2 d h2
    obtain ⟨c, h_ne_zero_624, hc0, hcd⟩ := exists_directional_maximizer_in_pair                     S a 0 1 _ (h_loc_7251 0 1 (by decide)) d
    have hR : S.w d (a 0 ^ 4 - a 2 ^ 4) = n746359 (S.w d) a ^ 4 := by
      rw [Valuation.map_sub_eq_of_lt_right _ (by
        rw [map_pow, map_pow, h2]; exact pow_lt_pow_left₀ hx     zero_le (by norm_num)), map_pow, h2]
    have hR' : S.w d (a 1 ^ 4 - a 2 ^ 4) = n746359 (S.w d) a ^ 4 := by
      rw [Valuation.map_sub_eq_of_lt_right _ (by
        rw [map_pow, map_pow, h2]; exact pow_lt_pow_left₀ hy     zero_le (by norm_num)), map_pow, h2]
    have nor_101 : c ≠ 2 := by rcases h_ne_zero_624 with rfl | rfl <;> decide
    have hL : S.w d (exi_101 D a c 2 / (a c * a 2)) = S.w d e * n746359 (S.w d) a ^ 8 := by
      rw [← directional_valuation_of_equal_values S a e he c 2 nor_101 hc0 h_lt_1297 d,          map_mul]
      rcases h_ne_zero_624 with rfl | rfl
      · rw [valuation_fourth_power_sub S a hs.eq lie_103 h1.2.1 0 2 (Or.inl         ⟨rfl, rfl⟩) d, hR, ← pow_mul]
      · rw [fourth_power_difference_condition S a hs.eq lie_103 h1.2.2 1 2 (Or.inl         ⟨rfl, rfl⟩) d, hR', ← pow_mul]
    refine wronskian_estimate_of_equal_heights D (S.w d) a a e X c 2 hN                      h_le_3292 h_arg_7981 h_loc_7519
      (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hw0 0)) (le_max_left _ _)))
      (by rw [← hcd, h2]) (hs.ne c) (hs.ne 2) hL hR hR' hP0
      (by rw [← hcd]; exact directional_fourth_power_bound S a lie_103                  h1.1 c d) hpos
  · have hb : exi_103 a (algebraMap K F z) (0, true) = exi_116 a := by simp [exi_103, max_101, pro_100]
    have analytic_polynomial_condition_of_special_linear : exi_116 a 0 = a 2 := rfl
    have hb1 : exi_116 a 1 = a 3 := rfl
    rw [hb] at hem hpos h_le_3292 h_arg_7981
    rw [analytic_polynomial_condition_of_special_linear, hb1] at hem
    have hx : S.w d (a 2) < n746359 (S.w d) a := (le_max_left _ _).trans_lt hem
    have hy : S.w d (a 3) < n746359 (S.w d) a := (le_max_right _ _).trans_lt hem
    have hex : S.w d (a 2) = n746359 (S.w d) a ∨ S.w d (a 3) = n746359 (S.w d) a ∨
        S.w d (a 0) = n746359 (S.w d) a ∨ S.w d (a 1) = n746359 (S.w d) a := by
      rcases h_le_8537 with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inl hk.symm))
      · exact Or.inr (Or.inr (Or.inr hk.symm))
      · exact Or.inl hk.symm
      · exact Or.inr (Or.inl hk.symm)
    obtain ⟨h0, h_loc_21736⟩ := valuation_eq_of_eighth_power_relation (S.w d) (a 2) (a                    3) (a 0) (a 1) _ hex (hle 0)
      (hle 1) hx hy (by linear_combination hs.eq)
    have h_loc_12695 := coordinate_attains_base_height S a 0 d h0
    obtain ⟨c, h_ne_zero_624, hc0, hcd⟩ := exists_directional_maximizer_in_pair S a 2                      3 _ (h_loc_7251 2 3 (by decide)) d
    have hR : S.w d (a 0 ^ 4 - a 2 ^ 4) = n746359 (S.w d) a ^ 4 := by
      rw [Valuation.map_sub_eq_of_lt_left _ (by
        rw [map_pow, map_pow, h0]; exact pow_lt_pow_left₀ hx zero_le    (by norm_num)), map_pow, h0]
    have hR' : S.w d (a 1 ^ 4 - a 2 ^ 4) = n746359 (S.w d) a ^ 4 := by
      rw [Valuation.map_sub_eq_of_lt_left _ (by
        rw [map_pow, map_pow, h_loc_21736]; exact pow_lt_pow_left₀ hx zero_le (by norm_num)), map_pow,
        h_loc_21736]
    have nor_101 : (0 : Fin 4) ≠ c := by rcases h_ne_zero_624 with rfl | rfl <;> decide
    have hL : S.w d (exi_101 D a 0 c / (a 0 * a c)) = S.w d e * n746359 (S.w d) a ^ 8 := by
      rw [← directional_valuation_of_equal_values S a e he 0 c nor_101 h_loc_12695 hc0 d, map_mul]
      rcases h_ne_zero_624 with rfl | rfl
      · rw [valuation_fourth_power_sub S a hs.eq lie_103 h1.2.1 0 2 (Or.inl                ⟨rfl, rfl⟩) d, hR, ← pow_mul]
      · rw [fourth_power_difference_condition S a hs.eq lie_103 h1.2.2 0 3 (Or.inr                ⟨rfl, rfl⟩) d, hR', ← pow_mul]
    have hbe : loc_100 (exi_116 a) = a 0 ^ 8 - a 1 ^ 8 := by
      unfold loc_100
      rw [analytic_polynomial_condition_of_special_linear, hb1]
      linear_combination (-1 : F) * hs.eq
    refine wronskian_estimate_of_equal_heights D (S.w d) a (exi_116 a) e X 0                        c hN h_le_3292 h_arg_7981
      (by rw [hbe]; exact h_loc_7519)
      (by rw [analytic_polynomial_condition_of_special_linear]; exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hw0 2)) (le_max_left _ _)))
      (by rw [analytic_polynomial_condition_of_special_linear, hb1, ← hcd, h0, mul_comm]) (hs.ne 0) (hs.ne c)   hL hR hR' hP0
      (by rw [analytic_polynomial_condition_of_special_linear, hb1, ← hcd]; exact directional_fourth_power_bound S a                   lie_103 h1.1 c d) hpos

theorem scale_power_comparison (ε N m r p q f670928 h_arg_13471 invariant_period_coefficient X : Γ) (hN : N ≠ 0) (hm : m ≠ 0)
    (hr : r ≠ 0) (hep : ε * N ^ 8 * m * N ≤ f670928 * N ^ 2) (hnb : h_arg_13471 * N ^ 8 = r ^ 2)
    (h4 : invariant_period_coefficient * m ^ 8 ≤ r ^ 2)
    (int_109 : f670928 ^ 4 * h_arg_13471 ^ 2 / ((m / N) ^ 4 * max h_arg_13471 (invariant_period_coefficient * (m / N) ^ 8)) ≤ X ^ 2)
    (hp : p ≤ N ^ 4) (hq : q ≤ N ^ 4) (h_loc_20398 : r ≤ N ^ 4) :
    ε ^ 2 * p ^ 2 * r * q ≤ X ∧ ε ^ 2 * p * r ^ 2 * q ≤ X := by
  have h_loc_9978 : (0 : Γ) < N ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h_ne_zero_1225 : h_arg_13471 ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hnb
    exact hr ((pow_eq_zero_iff two_ne_zero).mp hnb.symm)
  have h_le_8669 : max h_arg_13471 (invariant_period_coefficient * (m / N) ^ 8) = h_arg_13471 := by
    refine max_eq_left ?_
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ h_loc_9978, hnb]
    exact h4
  rw [h_le_8669] at int_109
  have ht : m / N ≠ 0 := div_ne_zero hm hN
  have h_le_3187 : ε * N ^ 8 * (m / N) ≤ f670928 := by
    have hN2 : (0 : Γ) < N ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hN)
    rw [← mul_le_mul_iff_left₀ hN2]
    calc ε * N ^ 8 * (m / N) * N ^ 2 = ε * N ^ 8 * (m / N * N) * N := by
          rw [pow_two]; ac_rfl
      _ = ε * N ^ 8 * m * N := by rw [div_mul_cancel₀ _ hN]
      _ ≤ f670928 * N ^ 2 := hep
  generalize m / N = t at int_109 h_le_3187 ht
  have hden : (0 : Γ) < t ^ 4 * h_arg_13471 := zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ ht) h_ne_zero_1225)
  have hG : (ε ^ 2 * N ^ 4 * (r * N ^ 4) * N ^ 4) ^ 2 ≤ X ^ 2 := by
    refine le_trans ?_ int_109
    rw [le_div_iff₀ hden]
    calc (ε ^ 2 * N ^ 4 * (r * N ^ 4) * N ^ 4) ^ 2 * (t ^ 4 * h_arg_13471)
        = ε ^ 4 * N ^ 24 * t ^ 4 * h_arg_13471 * r ^ 2 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = (ε * N ^ 8 * t) ^ 4 * h_arg_13471 ^ 2 := by
          rw [← hnb]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ f670928 ^ 4 * h_arg_13471 ^ 2 := mul_le_mul' (pow_le_pow_left₀ zero_le h_le_3187 4) le_rfl
  have hG' := (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hG
  constructor
  · refine le_trans ?_ hG'
    calc ε ^ 2 * p ^ 2 * r * q ≤ ε ^ 2 * (N ^ 4) ^ 2 * r * N ^ 4 :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hp 2)) le_rfl) hq
      _ = ε ^ 2 * N ^ 4 * (r * N ^ 4) * N ^ 4 := by rw [pow_two (N ^ 4)]; ac_rfl
  · refine le_trans ?_ hG'
    exact mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hp)
      (by rw [pow_two]; exact mul_le_mul' le_rfl h_loc_20398)) hq

theorem directional_four_index_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F)
    (h_loc_7251 : ∀ i j, i ≠ j → max (S.wei_121 (a i)) (S.wei_121 (a j)) = n746359 S.wei_121 a) (d : S.Dir)
    (k l u v : Fin 4) (hku : k ≠ u) (hkv : k ≠ v) (hlu : l ≠ u) (hlv : l ≠ v) (exists_compatible_local_transform : k ≠ l)
    (huv : u ≠ v) (szp_100 : ∀ t, t = k ∨ t = l ∨ t = u ∨ t = v)
    (heq : a k ^ 8 - a l ^ 8 = a u ^ 8 - a v ^ 8)
    (hc : max (S.w d (a k)) (S.w d (a l)) < n746359 (S.w d) a) :
    ∃ i j, i ≠ j ∧ S.wei_121 (a i) = n746359 S.wei_121 a ∧ S.wei_121 (a j) = n746359 S.wei_121 a ∧
      S.w d (a j) = n746359 (S.w d) a ∧ S.w d (a i) < n746359 (S.w d) a ∧
      max (S.w d (a k)) (S.w d (a l)) = S.w d (a i) := by
  have hle : ∀ t, S.w d (a t) ≤ n746359 (S.w d) a := fun t =>
    Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ t)
  have h_le_5681 : ∀ t, S.wei_121 (a t) ≤ n746359 S.wei_121 a := fun t =>
    Finset.le_sup (f := fun k => S.wei_121 (a k)) (Finset.mem_univ t)
  have hk : S.w d (a k) < n746359 (S.w d) a := lt_of_le_of_lt (le_max_left _ _) hc
  have hl : S.w d (a l) < n746359 (S.w d) a := lt_of_le_of_lt (le_max_right _ _) hc
  have h_loc_9582 : ∀ t, S.w d (a t) < n746359 (S.w d) a → S.w d (a t ^ 8) < n746359 (S.w d) a ^ 8 :=
    fun t h => by rw [map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
  have hK : S.w d (a u ^ 8 - a v ^ 8) < n746359 (S.w d) a ^ 8 :=
    heq ▸ lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (h_loc_9582 k hk) (h_loc_9582 l hl))
  have hK' : S.w d (a v ^ 8 - a u ^ 8) < n746359 (S.w d) a ^ 8 := by
    rw [Valuation.map_sub_swap]; exact hK
  have key : ∀ x y, S.w d (a x ^ 8 - a y ^ 8) < n746359 (S.w d) a ^ 8 →
      S.w d (a x) = n746359 (S.w d) a → S.w d (a y) = n746359 (S.w d) a := fun x y hxy hx => by
    by_contra hy
    have hy' := h_loc_9582 y (lt_of_le_of_ne (hle y) hy)
    have e := Valuation.map_sub_eq_of_lt_left (S.w d)
      (show S.w d (a y ^ 8) < S.w d (a x ^ 8) by rw [map_pow (S.w d) (a x), hx]; exact hy')
    rw [e, map_pow, hx] at hxy
    exact lt_irrefl _ hxy
  obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.w d (a i))
  have ht' : n746359 (S.w d) a = S.w d (a t) := ht
  have htop : S.w d (a u) = n746359 (S.w d) a ∧ S.w d (a v) = n746359 (S.w d) a := by
    rcases szp_100 t with rfl | rfl | rfl | rfl
    · exact absurd ht'.symm (ne_of_lt hk)
    · exact absurd ht'.symm (ne_of_lt hl)
    · exact ⟨ht'.symm, key _ v hK ht'.symm⟩
    · exact ⟨key _ u hK' ht'.symm, ht'.symm⟩
  have top : ∀ x y, x ≠ y → S.w d (a y) ≤ S.w d (a x) → S.wei_121 (a x) = n746359 S.wei_121 a :=
    fun x y hxy h => by
    by_contra hx
    have hlt : S.wei_121 (a x) < n746359 S.wei_121 a := lt_of_le_of_ne (h_le_5681 x) hx
    have hy : S.wei_121 (a y) = n746359 S.wei_121 a := by
      rcases max_choice (S.wei_121 (a x)) (S.wei_121 (a y)) with e | e <;> rw [h_loc_7251 x y hxy] at e
      · exact absurd e.symm (ne_of_lt hlt)
      · exact e.symm
    exact absurd h (not_le.mpr (directional_valuation_lt_1 S
      (show S.wei_121 (a x) < S.wei_121 (a y) by rw [hy]; exact hlt) d))
  obtain ⟨j, h_loc_21321, hj0⟩ : ∃ j, (j = u ∨ j = v) ∧ S.wei_121 (a j) = n746359 S.wei_121 a := by
    rcases max_choice (S.wei_121 (a u)) (S.wei_121 (a v)) with e | e <;> rw [h_loc_7251 u v huv] at e
    · exact ⟨u, Or.inl rfl, e.symm⟩
    · exact ⟨v, Or.inr rfl, e.symm⟩
  have h_loc_2026 : S.w d (a j) = n746359 (S.w d) a := by
    rcases h_loc_21321 with rfl | rfl
    exacts [htop.1, htop.2]
  rcases le_total (S.w d (a k)) (S.w d (a l)) with h | h
  · refine ⟨l, j, ?_, top l k (Ne.symm exists_compatible_local_transform) h, hj0, h_loc_2026, hl, max_eq_right h⟩
    rcases h_loc_21321 with rfl | rfl
    exacts [hlu, hlv]
  · refine ⟨k, j, ?_, top k l exists_compatible_local_transform h, hj0, h_loc_2026, hk, max_eq_left h⟩
    rcases h_loc_21321 with rfl | rfl
    exacts [hku, hkv]

theorem directional_quartic_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (hN : n746359 S.wei_121 a ≠ 0)
    (hR : S.wei_121 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4) (d : S.Dir) :
    S.w d (a 0 ^ 8 - a 2 ^ 8) = S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
  have hy : S.wei_121 ((a 0 ^ 4 - a 2 ^ 4) ^ 2) = n746359 S.wei_121 a ^ 8 := by rw [map_pow, hR, ← pow_mul]
  rw [← map_pow]
  exact weight_bound_of_power_gap S a _ _ (a 0 ^ 4 * a 2 ^ 4 - a 2 ^ 4 * a 2 ^ 4) hN hy
    (Valuation.map_sub_le _ (fourth_power_product_le S a 0 2) (fourth_power_product_le S a 2 2))
    (by ring) d

theorem differential_height_and_pair_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (eva_108 : ∀ i, a i ≠ 0) (e : F)
    (he : S.wei_121 e * n746359 S.wei_121 a ^ 8 = f670928 D S.wei_121 a ∧ ∀ i j, i ≠ j → S.wei_121 (a i) = n746359 S.wei_121 a →
      S.wei_121 (a j) = n746359 S.wei_121 a → S.wei_121 (a i ^ 8 + a j ^ 8) = n746359 S.wei_121 a ^ 8 ∧
        S.wei_121 (exi_101 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.wei_121 a)
    (i j : Fin 4) (hij : i ≠ j) (mul_vec_mem_kernel : S.wei_121 (a i) = n746359 S.wei_121 a) (hj0 : S.wei_121 (a j) = n746359 S.wei_121 a)
    (d : S.Dir) (h_loc_2026 : S.w d (a j) = n746359 (S.w d) a) (local_valuation_transfer_of_variable_family : S.w d (a i) < n746359 (S.w d) a) :
    S.w d e * n746359 (S.w d) a ^ 8 * S.w d (a i) * n746359 (S.w d) a ≤
      f670928 D (S.w d) a * n746359 (S.w d) a ^ 2 := by
  have hl := directional_valuation_of_equal_values S a e he i j hij mul_vec_mem_kernel hj0 d
  have hs : S.w d (a i ^ 8 + a j ^ 8) = n746359 (S.w d) a ^ 8 := by
    rw [Valuation.map_add_eq_of_lt_right, map_pow, h_loc_2026]
    rw [map_pow, map_pow, h_loc_2026]
    exact pow_lt_pow_left₀ local_valuation_transfer_of_variable_family zero_le (by norm_num)
  have hN : n746359 (S.w d) a ≠ 0 := by rw [← h_loc_2026]; simpa using eva_108 j
  have mat_106 : S.w d (exi_101 D a i j) =
      S.w d e * n746359 (S.w d) a ^ 8 * S.w d (a i) * n746359 (S.w d) a := by
    have hm : a i * a j ≠ 0 := mul_ne_zero (eva_108 i) (eva_108 j)
    rw [map_mul, hs] at hl
    rw [← div_mul_cancel₀ (exi_101 D a i j) hm, map_mul, ← hl, map_mul, h_loc_2026]
    simp only [mul_assoc]
  rw [← mat_106]
  unfold f670928
  rw [div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (exi_101 D a q.1 q.2))
    (Finset.mem_univ (i, j))


theorem directional_bound_of_correspondence_15 (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : LatticeSpanningWitness D S.wei_121 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.wei_121 a ^ 4)
    (hO : ¬ ∀ i j, S.wei_121 (a i - a j) < n746359 S.wei_121 a)
    (h_loc_7251 : ∀ i j, i ≠ j → max (S.wei_121 (a i)) (S.wei_121 (a j)) = n746359 S.wei_121 a)
    (hX : X = f670928 D S.wei_121 a ^ 2) (hjm : wei_130 D S.wei_121 S.δ0 a ≤ f670928 D S.wei_121 a)
    (h_loc_6260 : ∀ k, val_173 D S.wei_121 S.δ0 (tra_100 k a) ≤ S.wei_121 2 * f670928 D S.wei_121 a ^ 2)
    (h1 : S.wei_121 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.wei_121 a ^ 4 ∧ S.wei_121 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4 ∧
      S.wei_121 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4)
    (e : F) (he : S.wei_121 e * n746359 S.wei_121 a ^ 8 = f670928 D S.wei_121 a ∧ ∀ i j, i ≠ j → S.wei_121 (a i) = n746359 S.wei_121 a →
      S.wei_121 (a j) = n746359 S.wei_121 a → S.wei_121 (a i ^ 8 + a j ^ 8) = n746359 S.wei_121 a ^ 8 ∧
        S.wei_121 (exi_101 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.wei_121 a)
    (d : S.Dir)
    (s : Bool)
    (hr : measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (1, s)))
    (hc : e721402 (S.w d) (exi_103 a (algebraMap K F z) (1, s)) < 1)
    (int_109 : distinguished_value_1 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (1, s)) ≤ X ^ 2)
    (h_loc_20193 : valuation_threshold D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (1, s)) ≤ S.w d 2 * X) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have eva_108 := hs.ne
  obtain ⟨h_le_2509, h_loc_3752⟩ := coordinate_weight_identity D (S.w d) a z hz (1, s)
  have lie_103 : n746359 S.wei_121 a ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (eva_108 0)))
      (Finset.le_sup (f := fun k => S.wei_121 (a k)) (Finset.mem_univ 0))).ne'
  have hle : ∀ t, S.w d (a t) ≤ n746359 (S.w d) a := fun t =>
    Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ t)
  have h_loc_1758 : n746359 (S.w d) a ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (eva_108 0))) (hle 0)).ne'
  have hlo_118 : a 0 ^ 4 - a 2 ^ 4 ≠ 0 := by
    intro h
    have h' := h1.2.1
    rw [h, map_zero] at h'
    exact lie_103 ((pow_eq_zero_iff (by norm_num)).mp h'.symm)
  have hc' : max (S.w d (exi_103 a (algebraMap K F z) (1, s) 0))
      (S.w d (exi_103 a (algebraMap K F z) (1, s) 1)) < n746359 (S.w d) a := by
    have h' := hc
    unfold e721402 at h'
    rwa [h_le_2509, div_lt_one₀ (zero_lt_iff.mpr h_loc_1758)] at h'
  obtain ⟨i, j, hij, mul_vec_mem_kernel, hj0, h_loc_2026, local_valuation_transfer_of_variable_family, h_le_8669, hbe⟩ : ∃ i j, i ≠ j ∧
      S.wei_121 (a i) = n746359 S.wei_121 a ∧ S.wei_121 (a j) = n746359 S.wei_121 a ∧
      S.w d (a j) = n746359 (S.w d) a ∧ S.w d (a i) < n746359 (S.w d) a ∧
      max (S.w d (exi_103 a (algebraMap K F z) (1, s) 0))
        (S.w d (exi_103 a (algebraMap K F z) (1, s) 1)) = S.w d (a i) ∧
      S.w d (loc_100 (exi_103 a (algebraMap K F z) (1, s))) = S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    cases s
    · have e0 : exi_103 a (algebraMap K F z) (1, false) 0 = a 0 := by simp [exi_103, max_101, pro_100]
      have e1 : exi_103 a (algebraMap K F z) (1, false) 1 = a 2 := by simp [exi_103, max_101, pro_100]
      have antilinear_part_eq : loc_100 (exi_103 a (algebraMap K F z) (1, false)) = a 0 ^ 8 - a 2 ^ 8 := by
        simp [loc_100, exi_103, max_101, pro_100]
      rw [e0, e1] at hc' ⊢
      rw [antilinear_part_eq, directional_quartic_estimate S a lie_103 h1.2.1 d]
      obtain ⟨i, j, h⟩ := directional_four_index_comparison S a h_loc_7251 d 0                      2 1 3 (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)    (by decide)
        (by linear_combination hs.eq) hc'
      exact ⟨i, j, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, rfl⟩
    · have e0 : exi_103 a (algebraMap K F z) (1, true) 0 = a 1 := by simp [exi_103, max_101, pro_100, exi_116]
      have e1 : exi_103 a (algebraMap K F z) (1, true) 1 = a 3 := by simp [exi_103, max_101, pro_100, exi_116]
      have antilinear_part_eq : loc_100 (exi_103 a (algebraMap K F z) (1, true)) = a 0 ^ 8 - a 2 ^ 8 := by
        simp only [loc_100, exi_103, max_101, pro_100, exi_116, if_true]
        simp
        linear_combination (-1 : F) * hs.eq
      rw [e0, e1] at hc' ⊢
      rw [antilinear_part_eq, directional_quartic_estimate S a lie_103 h1.2.1 d]
      obtain ⟨i, j, h⟩ := directional_four_index_comparison S a h_loc_7251 d                       1 3 0 2 (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)   (by decide)
        (by linear_combination (-1 : F) * hs.eq) hc'
      exact ⟨i, j, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, rfl⟩
  have h_mem_666 : p531163 D (S.w d) (exi_103 a (algebraMap K F z) (1, s)) ≤ X ^ 2 :=
    le_trans (by unfold distinguished_value_1; exact le_max_of_le_left (le_max_right _ _)) int_109
  unfold p531163 e721402 at h_mem_666
  rw [h_loc_3752, h_le_2509, h_le_8669] at h_mem_666
  have hnb : o097893 (S.w d) (exi_103 a (algebraMap K F z) (1, s)) * n746359 (S.w d) a ^ 8 =
      S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    unfold o097893
    rw [h_le_2509, div_mul_cancel₀ _ (pow_ne_zero _ h_loc_1758), hbe]
  have h4 : S.w d 4 * S.w d (a i) ^ 8 ≤ S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    have h2 : S.wei_121 (2 : F) < 1 := by
      have := S.small
      exact_mod_cast this
    have h_loc_2751 : S.wei_121 (4 : F) < 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' h2.le) h2
    have hlt : S.wei_121 (4 * a i ^ 8) < S.wei_121 ((a 0 ^ 4 - a 2 ^ 4) ^ 2) := by
      rw [map_mul, map_pow, map_pow, mul_vec_mem_kernel, h1.2.1, ← pow_mul]
      exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ lie_103)) h_loc_2751
    have h' := directional_valuation_lt_1 S hlt d
    rw [map_mul, map_pow, map_pow] at h'
    exact h'.le
  have h_le_3210 : ∀ x y : Fin 4, S.w d (a x ^ 4 - a y ^ 4) ≤ n746359 (S.w d) a ^ 4 := fun x y =>
    Valuation.map_sub_le _ (by rw [map_pow]; exact pow_le_pow_left₀ zero_le (hle x) 4)
      (by rw [map_pow]; exact pow_le_pow_left₀ zero_le (hle y) 4)
  have hm0 : S.w d (a i) ≠ 0 := (Valuation.ne_zero_iff _).mpr (eva_108 i)
  have hr0 : S.w d (a 0 ^ 4 - a 2 ^ 4) ≠ 0 := (Valuation.ne_zero_iff _).mpr hlo_118
  have h_loc_9143 := scale_power_comparison (S.w d e) (n746359 (S.w d) a) (S.w d (a i))
    (S.w d (a 0 ^ 4 - a 2 ^ 4)) (S.w d (a 0 ^ 4 - a 1 ^ 4)) (S.w d (a 1 ^ 4 - a 2 ^ 4))
    (f670928 D (S.w d) a) (o097893 (S.w d) (exi_103 a (algebraMap K F z) (1, s))) (S.w d 4) X h_loc_1758 hm0 hr0
    (differential_height_and_pair_bounds S a eva_108 e he i j hij mul_vec_mem_kernel hj0 d h_loc_2026 local_valuation_transfer_of_variable_family) hnb h4 h_mem_666
    (h_le_3210 0 1) (h_le_3210 1 2) (h_le_3210 0 2)
  simp only [map_mul, map_pow]
  exact h_loc_9143

theorem both_maximal_of_eighth_sum_eq {F : Type} [Field F] (w : Valuation F Γ) (x y u v : F)
    (N : Γ) (h : x ^ 8 + y ^ 8 = u ^ 8 + v ^ 8) (hx : w x < N) (hy : w y < N) (hu : w u ≤ N)
    (wed_100 : w v ≤ N) (hN : w u = N ∨ w v = N) : w u = N ∧ w v = N := by
  have hs : w (u ^ 8 + v ^ 8) < N ^ 8 := by
    rw [← h]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · rw [map_pow]; exact pow_lt_pow_left₀ hx zero_le (by norm_num)
    · rw [map_pow]; exact pow_lt_pow_left₀ hy zero_le (by norm_num)
  rcases hN with hu' | hv'
  · refine ⟨hu', ?_⟩
    by_contra eva_108
    have hlt : w (v ^ 8) < w (u ^ 8) := by
      rw [map_pow, map_pow, hu']
      exact pow_lt_pow_left₀ (lt_of_le_of_ne wed_100 eva_108) zero_le (by norm_num)
    rw [Valuation.map_add_eq_of_lt_left _ hlt, map_pow, hu'] at hs
    exact lt_irrefl _ hs
  · refine ⟨?_, hv'⟩
    by_contra eva_108
    have hlt : w (u ^ 8) < w (v ^ 8) := by
      rw [map_pow, map_pow, hv']
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hu eva_108) zero_le (by norm_num)
    rw [Valuation.map_add_eq_of_lt_right _ hlt, map_pow, hv'] at hs
    exact lt_irrefl _ hs

theorem valuation_fourth_pow_sub {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hx : w x < N) (hy : w y = N) : w (x ^ 4 - y ^ 4) = N ^ 4 ∧ w (y ^ 4 - x ^ 4) = N ^ 4 := by
  have h : w (x ^ 4) < w (y ^ 4) := by
    rw [map_pow, map_pow, hy]
    exact pow_lt_pow_left₀ hx zero_le (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [Valuation.map_sub_eq_of_lt_right _ h, map_pow, hy]
  · rw [Valuation.map_sub_eq_of_lt_left _ h, map_pow, hy]

theorem exists_maximal_pair_coordinate {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData p K F D) (a : Fin 4 → F) (i j : Fin 4) (N : Γ)
    (hij : max (S.wei_121 (a i)) (S.wei_121 (a j)) = N) (d : S.Dir) :
    ∃ c, (c = i ∨ c = j) ∧ S.wei_121 (a c) = N ∧ S.w d (a c) = max (S.w d (a i)) (S.w d (a j)) := by
  have hi : S.wei_121 (a i) ≤ N := by rw [← hij]; exact le_max_left _ _
  have hj : S.wei_121 (a j) ≤ N := by rw [← hij]; exact le_max_right _ _
  have exists_linear_derivation_matrix : S.wei_121 (a i) = N ∨ S.wei_121 (a j) = N := by
    rcases max_choice (S.wei_121 (a i)) (S.wei_121 (a j)) with e | e <;> rw [hij] at e
    · exact Or.inl e.symm
    · exact Or.inr e.symm
  rcases le_total (S.w d (a j)) (S.w d (a i)) with h | h
  · by_cases hx : S.wei_121 (a i) = N
    · exact ⟨i, Or.inl rfl, hx, (max_eq_left h).symm⟩
    · have hy := exists_linear_derivation_matrix.resolve_left hx
      have hlt : S.wei_121 (a i) < S.wei_121 (a j) := by rw [hy]; exact lt_of_le_of_ne hi hx
      exact absurd h (not_le.mpr (directional_valuation_lt_1 S hlt d))
  · by_cases hy : S.wei_121 (a j) = N
    · exact ⟨j, Or.inr rfl, hy, (max_eq_right h).symm⟩
    · have hx := exists_linear_derivation_matrix.resolve_right hy
      have hlt : S.wei_121 (a j) < S.wei_121 (a i) := by rw [hx]; exact lt_of_le_of_ne hj hy
      exact absurd h (not_le.mpr (directional_valuation_lt_1 S hlt d))

theorem pairwise_coordinate_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (eva_108 : ∀ i, a i ≠ 0) (X : Γ)
    (h_loc_7251 : ∀ i j, i ≠ j → max (S.wei_121 (a i)) (S.wei_121 (a j)) = n746359 S.wei_121 a)
    (hQ : S.wei_121 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4)
    (e : F) (he : S.wei_121 e * n746359 S.wei_121 a ^ 8 = f670928 D S.wei_121 a ∧ ∀ i j, i ≠ j → S.wei_121 (a i) = n746359 S.wei_121 a →
      S.wei_121 (a j) = n746359 S.wei_121 a → S.wei_121 (a i ^ 8 + a j ^ 8) = n746359 S.wei_121 a ^ 8 ∧
        S.wei_121 (exi_101 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.wei_121 a)
    (d : S.Dir) (c1 c2 t1 t2 : Fin 4)
    (hidx : c1 = 0 ∧ c2 = 3 ∧ t1 = 1 ∧ t2 = 2 ∨ c1 = 2 ∧ c2 = 1 ∧ t1 = 0 ∧ t2 = 3)
    (hc : max (S.w d (a c1)) (S.w d (a c2)) < n746359 (S.w d) a)
    (hpos : f670928 D (S.w d) a ^ 4 * (S.w d (a 1 ^ 8 + a 2 ^ 8) / n746359 (S.w d) a ^ 8) ^ 2 /
      ((max (S.w d (a c1)) (S.w d (a c2)) / n746359 (S.w d) a) ^ 4 *
        max (S.w d (a 1 ^ 8 + a 2 ^ 8) / n746359 (S.w d) a ^ 8)
          (S.w d 4 * (max (S.w d (a c1)) (S.w d (a c2)) / n746359 (S.w d) a) ^ 8)) ≤ X ^ 2) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have lie_103 : n746359 S.wei_121 a ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using eva_108 0))
      (Finset.le_sup (f := fun k => S.wei_121 (a k)) (Finset.mem_univ 0))).ne'
  have h_loc_1758 : n746359 (S.w d) a ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using eva_108 0))
      (Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ 0))).ne'
  have h_le_333 : ∀ i, S.w d (a i) ≤ n746359 (S.w d) a := fun i =>
    Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ i)
  have hc1 : S.w d (a c1) < n746359 (S.w d) a := lt_of_le_of_lt (le_max_left _ _) hc
  have nor_101 : S.w d (a c2) < n746359 (S.w d) a := lt_of_le_of_lt (le_max_right _ _) hc
  obtain ⟨i0, -, mul_vec_mem_kernel⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun k => S.w d (a k))
  have h_loc_1735 : n746359 (S.w d) a = S.w d (a i0) := mul_vec_mem_kernel
  have szp_100 : ∀ i, i = c1 ∨ i = c2 ∨ i = t1 ∨ i = t2 := by
    rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> intro i <;> fin_cases i <;>
      decide
  have hN' : S.w d (a t1) = n746359 (S.w d) a ∨ S.w d (a t2) = n746359 (S.w d) a := by
    rcases szp_100 i0 with h | h | h | h <;> subst h
    · exact absurd h_loc_1735.symm (ne_of_lt hc1)
    · exact absurd h_loc_1735.symm (ne_of_lt nor_101)
    · exact Or.inl h_loc_1735.symm
    · exact Or.inr h_loc_1735.symm
  have heq' : a c1 ^ 8 + a c2 ^ 8 = a t1 ^ 8 + a t2 ^ 8 := by
    rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact heq
    · linear_combination -heq
  obtain ⟨mem_base_of_mem_dvr_localizations, height_pair_one⟩ := both_maximal_of_eighth_sum_eq (S.w d) _ _ _ _ _ heq' hc1 nor_101 (h_le_333 t1)
    (h_le_333 t2) hN'
  have hPR : S.w d (a 0 ^ 4 - a 1 ^ 4) = n746359 (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) = n746359 (S.w d) a ^ 4 := by
    rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨(valuation_fourth_pow_sub _ _ _ _ hc1 mem_base_of_mem_dvr_localizations).1,
        (valuation_fourth_pow_sub _ _ _ _ hc1 height_pair_one).1⟩
    · exact ⟨(valuation_fourth_pow_sub _ _ _ _ nor_101 mem_base_of_mem_dvr_localizations).2,
        (valuation_fourth_pow_sub _ _ _ _ hc1 mem_base_of_mem_dvr_localizations).2⟩
  have h_le_3098 : c1 ≠ c2 := by rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide
  have h_loc_19000 : t1 ≠ t2 := by rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide
  obtain ⟨c, commute_adjoin_of_commute_pow, hc0, hcd⟩ := exists_maximal_pair_coordinate S a c1 c2 _ (h_loc_7251 c1 c2 h_le_3098) d
  obtain ⟨t, htm, exc_101, -⟩ := exists_maximal_pair_coordinate S a t1 t2 _ (h_loc_7251 t1 t2 h_loc_19000) d
  have hct : c ≠ t := by
    rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      rcases commute_adjoin_of_commute_pow with rfl | rfl <;> rcases htm with rfl | rfl <;> decide
  have htd : S.w d (a t) = n746359 (S.w d) a := by rcases htm with rfl | rfl <;> assumption
  set M := max (S.w d (a c1)) (S.w d (a c2)) with h_arg_5284
  set Non_101 := n746359 (S.w d) a with h_arg_12857
  have hM : M ≠ 0 := by rw [← hcd]; simpa using eva_108 c
  have h_lt_336 : S.w d (a c) < Non_101 := by rw [hcd]; exact hc
  have h_loc_9582 : S.w d (a c ^ 8) < S.w d (a t ^ 8) := by
    rw [map_pow, map_pow, htd]; exact pow_lt_pow_left₀ h_lt_336 zero_le (by norm_num)
  have hsum : S.w d (a c ^ 8 + a t ^ 8) = Non_101 ^ 8 := by
    rw [Valuation.map_add_eq_of_lt_right _ h_loc_9582, map_pow, htd]
  have hl := directional_valuation_of_equal_values S a e he c t hct hc0 exc_101 d
  rw [map_mul, hsum, map_div₀, map_mul, hcd, htd] at hl
  have mat_106 : S.w d (exi_101 D a c t) = S.w d e * Non_101 ^ 8 * (M * Non_101) := by
    rw [hl, div_mul_cancel₀ _ (mul_ne_zero hM h_loc_1758)]
  have hep : S.w d e * Non_101 ^ 7 * M ≤ f670928 D (S.w d) a := by
    have h' : S.w d e * Non_101 ^ 7 * M = S.w d (exi_101 D a c t) / Non_101 ^ 2 := by
      rw [mat_106]; field_simp
    rw [h']
    unfold f670928
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul'
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (exi_101 D a q.1 q.2))
        (Finset.mem_univ (c, t))) le_rfl
  have hnb := fourth_power_difference_condition S a heq lie_103 hQ 1 2 (Or.inl ⟨rfl, rfl⟩) d
  have h_ne_zero_983 : a 1 ^ 4 - a 2 ^ 4 ≠ 0 := by
    intro h0; rw [h0, map_zero] at hQ; exact pow_ne_zero 4 lie_103 hQ.symm
  have h_loc_7783 : S.w d (a 1 ^ 4 - a 2 ^ 4) ≠ 0 := by simpa using h_ne_zero_983
  have h4 : S.wei_121 (4 : F) < 1 := by
    have h2 : S.wei_121 (2 : F) < 1 := by have := S.small; exact_mod_cast this
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h2.le) h2
  have center_eq_comap_1 : S.wei_121 (4 * a c ^ 8) < S.wei_121 ((a 1 ^ 4 - a 2 ^ 4) ^ 2) := by
    rw [map_mul, map_pow, map_pow, hc0, hQ, ← pow_mul]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ lie_103)) h4
  have hdir := directional_valuation_lt_1 S center_eq_comap_1 d
  rw [map_mul, map_pow, map_pow, hcd] at hdir
  have hmax : max (S.w d (a 1 ^ 8 + a 2 ^ 8) / Non_101 ^ 8) (S.w d 4 * (M / Non_101) ^ 8) =
      S.w d (a 1 ^ 8 + a 2 ^ 8) / Non_101 ^ 8 := by
    refine max_eq_left ?_
    rw [hnb, div_pow, ← mul_div_assoc, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' hdir.le le_rfl
  rw [hmax, hnb] at hpos
  have local_valuation_transfer_of_variable_family : (S.w d e * Non_101 ^ 7 * M) ^ 4 * (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 / Non_101 ^ 8) ^ 2 /
      ((M / Non_101) ^ 4 * (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 / Non_101 ^ 8)) =
      (S.w d e ^ 2 * (Non_101 ^ 4) ^ 2 * Non_101 ^ 4 * S.w d (a 1 ^ 4 - a 2 ^ 4)) ^ 2 := by
    field_simp
  have hle : (S.w d e ^ 2 * (Non_101 ^ 4) ^ 2 * Non_101 ^ 4 * S.w d (a 1 ^ 4 - a 2 ^ 4)) ^ 2 ≤ X ^ 2 := by
    rw [← local_valuation_transfer_of_variable_family]
    refine le_trans ?_ hpos
    rw [div_eq_mul_inv, div_eq_mul_inv (f670928 D (S.w d) a ^ 4 * _)]
    exact mul_le_mul' (mul_le_mul' (pow_le_pow_left' hep 4) le_rfl) le_rfl
  have hG := (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hle
  have e1 : S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) =
      S.w d e ^ 2 * (Non_101 ^ 4) ^ 2 * Non_101 ^ 4 * S.w d (a 1 ^ 4 - a 2 ^ 4) := by
    simp only [map_mul, map_pow, hPR.1, hPR.2]
  have e2 : S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) =
      S.w d e ^ 2 * (Non_101 ^ 4) ^ 2 * Non_101 ^ 4 * S.w d (a 1 ^ 4 - a 2 ^ 4) := by
    simp only [map_mul, map_pow, hPR.1, hPR.2]; ac_rfl
  exact ⟨e1 ▸ hG, e2 ▸ hG⟩

theorem directional_bound_of_correspondence_39 (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : LatticeSpanningWitness D S.wei_121 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.wei_121 a ^ 4)
    (hO : ¬ ∀ i j, S.wei_121 (a i - a j) < n746359 S.wei_121 a)
    (h_loc_7251 : ∀ i j, i ≠ j → max (S.wei_121 (a i)) (S.wei_121 (a j)) = n746359 S.wei_121 a)
    (hX : X = f670928 D S.wei_121 a ^ 2) (hjm : wei_130 D S.wei_121 S.δ0 a ≤ f670928 D S.wei_121 a)
    (h_loc_6260 : ∀ k, val_173 D S.wei_121 S.δ0 (tra_100 k a) ≤ S.wei_121 2 * f670928 D S.wei_121 a ^ 2)
    (h1 : S.wei_121 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.wei_121 a ^ 4 ∧ S.wei_121 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4 ∧
      S.wei_121 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4)
    (e : F) (he : S.wei_121 e * n746359 S.wei_121 a ^ 8 = f670928 D S.wei_121 a ∧ ∀ i j, i ≠ j → S.wei_121 (a i) = n746359 S.wei_121 a →
      S.wei_121 (a j) = n746359 S.wei_121 a → S.wei_121 (a i ^ 8 + a j ^ 8) = n746359 S.wei_121 a ^ 8 ∧
        S.wei_121 (exi_101 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.wei_121 a)
    (d : S.Dir)
    (s : Bool)
    (hr : measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (2, s)))
    (hc : e721402 (S.w d) (exi_103 a (algebraMap K F z) (2, s)) < 1)
    (int_109 : distinguished_value_1 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (2, s)) ≤ X ^ 2)
    (h_loc_20193 : valuation_threshold D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (2, s)) ≤ S.w d 2 * X) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hu : S.w d (algebraMap K F z) = 1 := valuation_eq_one_of_pow_eight_eq_neg_one _ hz'
  obtain ⟨hnA, hep⟩ := coordinate_weight_identity D (S.w d) a z hz (2, s)
  have hpos : p531163 D (S.w d) (exi_103 a (algebraMap K F z) (2, s)) ≤ X ^ 2 :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) int_109
  unfold p531163 at hpos
  rw [hep] at hpos
  have h_loc_1758 : n746359 (S.w d) a ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hs.ne 0))
      (Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ 0))).ne'
  cases s
  · have analytic_polynomial_condition_of_special_linear : exi_103 a (algebraMap K F z) (2, false) 0 = a 0 := by simp [exi_103, max_101, pro_100]
    have hb1 : exi_103 a (algebraMap K F z) (2, false) 1 = algebraMap     K F z * a 3 := by
      simp [exi_103, max_101, pro_100]
    have hbe : a 0 ^ 8 - (algebraMap K F z * a 3) ^ 8 = a 1 ^ 8 +         a 2 ^ 8 := by
      rw [mul_pow, hz']; linear_combination hs.eq
    have hem : e721402 (S.w d) (exi_103 a (algebraMap K F z) (2, false)) =
        max (S.w d (a 0)) (S.w d (a 3)) / n746359 (S.w d) a := by
      unfold e721402; rw [analytic_polynomial_condition_of_special_linear, hb1, map_mul, hu, one_mul, hnA]
    have hnb : o097893 (S.w d) (exi_103 a (algebraMap K F z) (2, false)) =
        S.w d (a 1 ^ 8 + a 2 ^ 8) / n746359 (S.w d) a ^ 8 := by
      unfold o097893 loc_100; rw [analytic_polynomial_condition_of_special_linear, hb1, hbe, hnA]
    rw [hem, hnb] at hpos
    rw [hem] at hc
    exact pairwise_coordinate_bound S a hs.eq hs.ne X h_loc_7251 h1.2.2                        e he d 0 3 1 2
      (Or.inl ⟨rfl, rfl, rfl, rfl⟩) ((div_lt_one₀ (zero_lt_iff.mpr        h_loc_1758)).mp hc) hpos
  · have analytic_polynomial_condition_of_special_linear : exi_103 a (algebraMap K F z) (2, true) 0 = a 2 := by simp [exi_103, max_101, pro_100, exi_116]
    have hb1 : exi_103 a (algebraMap K F z) (2, true) 1 = algebraMap     K F z * a 1 := by
      simp [exi_103, max_101, pro_100, exi_116]
    have hbe : a 2 ^ 8 - (algebraMap K F z * a 1) ^ 8 = a 1 ^ 8          + a 2 ^ 8 := by
      rw [mul_pow, hz']; ring
    have hem : e721402 (S.w d) (exi_103 a (algebraMap K F z) (2, true)) =
        max (S.w d (a 2)) (S.w d (a 1)) / n746359 (S.w d) a := by
      unfold e721402; rw [analytic_polynomial_condition_of_special_linear, hb1, map_mul, hu, one_mul, hnA]
    have hnb : o097893 (S.w d) (exi_103 a (algebraMap K F z) (2, true)) =
        S.w d (a 1 ^ 8 + a 2 ^ 8) / n746359 (S.w d) a ^ 8 := by
      unfold o097893 loc_100; rw [analytic_polynomial_condition_of_special_linear, hb1, hbe, hnA]
    rw [hem, hnb] at hpos
    rw [hem] at hc
    exact pairwise_coordinate_bound S a hs.eq hs.ne X h_loc_7251 h1.2.2                       e he d 2 1 0 3
      (Or.inr ⟨rfl, rfl, rfl, rfl⟩) ((div_lt_one₀ (zero_lt_iff.mpr       h_loc_1758)).mp hc) hpos

theorem values_eq_of_eighth_difference_small {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hm : max (w x) (w y) = N) (h : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  have hx : w x ≤ N := hm ▸ le_max_left _ _
  have hy : w y ≤ N := hm ▸ le_max_right _ _
  rcases max_choice (w x) (w y) with e | e <;> rw [hm] at e
  · refine ⟨e.symm, le_antisymm hy (not_lt.mp fun hlt => ?_)⟩
    have h_loc_9582 : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow, ← e]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ h_loc_9582, map_pow, ← e] at h
    exact lt_irrefl _ h
  · refine ⟨le_antisymm hx (not_lt.mp fun hlt => ?_), e.symm⟩
    have h_loc_9582 : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow, ← e]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ h_loc_9582, map_pow, ← e] at h
    exact lt_irrefl _ h

theorem first_block_max_eq_sup {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hN : n746359 w c ≠ 0) (h : ¬ e721402 w c < 1) : max (w (c 0)) (w (c 1)) = n746359 w c := by
  have h0 : w (c 0) ≤ n746359 w c := Finset.le_sup (f := fun k => w (c k)) (Finset.mem_univ 0)
  have h1 : w (c 1) ≤ n746359 w c := Finset.le_sup (f := fun k => w (c k)) (Finset.mem_univ 1)
  refine le_antisymm (max_le h0 h1) (not_lt.mp fun hlt => h ?_)
  unfold e721402
  exact (div_lt_one₀ (zero_lt_iff.mpr hN)).mpr hlt

theorem log_pow_1 {γ : Γ} (h : γ ≠ 0) (n : ℕ) : eta_100 (γ ^ n) = n * eta_100 γ := by
  induction n with
  | zero => simp [eta_100]; rfl
  | succ n ih =>
    rw [pow_succ, (value_log_mul (pow_ne_zero n h) h).2, ih]
    push_cast; ring

theorem quartic_coordinate_relation {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (a b : Fin 4 → F) (δ : F → F) (X : Γ)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (eva_108 : ∀ i, a i ≠ 0)
    (hP0 : a 0 ^ 4 - a 1 ^ 4 ≠ 0) (h2 : (2 : F) ≠ 0)
    (h_loc_7251 : ∀ i j, i ≠ j → max (S.wei_121 (a i)) (S.wei_121 (a j)) = n746359 S.wei_121 a)
    (h1 : S.wei_121 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.wei_121 a ^ 4 ∧ S.wei_121 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4 ∧
      S.wei_121 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4)
    (e : F) (he : S.wei_121 e * n746359 S.wei_121 a ^ 8 = f670928 D S.wei_121 a ∧ ∀ i j, i ≠ j → S.wei_121 (a i) = n746359 S.wei_121 a →
      S.wei_121 (a j) = n746359 S.wei_121 a → S.wei_121 (a i ^ 8 + a j ^ 8) = n746359 S.wei_121 a ^ 8 ∧
        S.wei_121 (exi_101 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.wei_121 a)
    (d : S.Dir)
    (h_loc_7801 : max (S.w d (a 0)) (S.w d (a 1)) = n746359 (S.w d) a)
    (h_lt_585 : max (S.w d (a 2)) (S.w d (a 3)) = n746359 (S.w d) a)
    (hbe : S.w d (a 0 ^ 8 - a 1 ^ 8) < n746359 (S.w d) a ^ 8)
    (int_109 : distinguished_value_1 D (S.w d) δ b ≤ X ^ 2) (h_loc_6245 : e721402 (S.w d) b = 1)
    (h_loc_20736 : o097893 (S.w d) b = S.w d (a 0 ^ 8 - a 1 ^ 8) / n746359 (S.w d) a ^ 8)
    (h_loc_25134 : o153732 D (S.w d) b =
      max (S.w d (exi_101 D a 0 1)) (S.w d (exi_101 D a 2 3)) / n746359 (S.w d) a ^ 2)
    (h_loc_3246 : f670928 D (S.w d) b = f670928 D (S.w d) a)
    (hoff : ¬ (S.w d (a 0 ^ 4 - a 1 ^ 4) < n746359 (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have lie_103 : n746359 S.wei_121 a ≠ 0 := by
    have : S.wei_121 (a 0) ≤ n746359 S.wei_121 a :=
      Finset.le_sup (f := fun k => S.wei_121 (a k)) (Finset.mem_univ 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using eva_108 0)) this)
  have h_loc_18397 : S.w d (a 2 ^ 8 - a 3 ^ 8) < n746359 (S.w d) a ^ 8 := by
    rw [show a 2 ^ 8 - a 3 ^ 8 = a 0 ^ 8 - a 1 ^ 8 by linear_combination -heq]
    exact hbe
  obtain ⟨h_le_5032, h_loc_14471⟩ := values_eq_of_eighth_difference_small (S.w d) _ _ _ h_loc_7801 hbe
  obtain ⟨h_le_6198, h_loc_5492⟩ := values_eq_of_eighth_difference_small (S.w d) _ _ _ h_lt_585 h_loc_18397
  have szp_100 : ∀ i, S.w d (a i) = n746359 (S.w d) a := fun i => by fin_cases i <;> assumption
  have hN : n746359 (S.w d) a ≠ 0 := by rw [← h_le_5032]; simpa using eva_108 0
  have h_lt_359 : 0 < n746359 (S.w d) a := zero_lt_iff.mpr hN
  have h_loc_5526 : eta_100 (1 : Γ) = 0 := by simp [eta_100]; rfl
  obtain ⟨⟨i0, eventually_eq_of_equal_invariants, -, mul_vec_mem_kernel, -⟩, -, -⟩ := maximal_pair_condition S.wei_121 a h_loc_7251
  have h_loc_2676 : eta_100 (n746359 (S.w d) a) = eta_100 (n746359 S.wei_121 a) := by rw [← szp_100 i0, ← mul_vec_mem_kernel, S.size]
  have hp0 : S.w d (a 0 ^ 4 - a 1 ^ 4) ≠ 0 := by simpa using hP0
  have h_loc_11144 : eta_100 (S.w d (a 0 ^ 4 - a 1 ^ 4)) = 4 * eta_100 (n746359 (S.w d) a) := by
    rw [S.size, h1.1, log_pow_1 lie_103, h_loc_2676]; norm_num
  have h_le_6587 : S.w d 2 ≠ 0 := by simpa using h2
  have h_lt_98 : eta_100 (S.w d 2) < 0 := by
    have hs : S.wei_121 2 < S.wei_121 1 := by
      have := S.small
      rw [map_one]
      exact_mod_cast this
    have := directional_weight_comparison S h2 one_ne_zero hs
    rw [S.size]
    rwa [map_one, h_loc_5526] at this
  have h_loc_13632 : S.w d (2 * a 1 ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4) := by
    have hne2 : S.w d (2 * a 1 ^ 4) ≠ 0 := by
      rw [map_mul, map_pow]; exact mul_ne_zero h_le_6587 (pow_ne_zero 4 (by simpa using eva_108 1))
    apply lt_of_log_lt_nonzero_1 hne2 hp0
    rw [map_mul, map_pow, szp_100 1, (value_log_mul h_le_6587 (pow_ne_zero 4 hN)).2,
      log_pow_1 hN, h_loc_11144]
    push_cast
    linarith
  have h_loc_3933 : S.w d (a 0 ^ 8 - a 1 ^ 8) = S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := by
    rw [show a 0 ^ 8 - a 1 ^ 8 = (a 0 ^ 4 - a 1 ^ 4) * ((a 0 ^ 4 - a 1 ^ 4) + 2 * a 1 ^ 4) by ring,
      map_mul, Valuation.map_add_eq_of_lt_left _ h_loc_13632, sq]
  have h_loc_6042 : S.w d (a 0 ^ 4 - a 1 ^ 4) < n746359 (S.w d) a ^ 4 := by
    have : S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 < (n746359 (S.w d) a ^ 4) ^ 2 := by
      rw [← h_loc_3933, ← pow_mul]; exact hbe
    exact lt_of_pow_lt_pow_left₀ 2 zero_le this
  have hL : ∀ i j, S.w d (exi_101 D a i j / (a i * a j)) = S.w d (exi_101 D a i j) / n746359 (S.w d) a ^ 2 :=
    fun i j => by rw [map_div₀, map_mul, szp_100, szp_100, sq]
  have hN2 : 0 < n746359 (S.w d) a ^ 2 := zero_lt_iff.mpr (pow_ne_zero 2 hN)
  have h_le_6616 : ∀ i j, S.w d (exi_101 D a i j / (a i * a j)) ≤ f670928 D (S.w d) a := fun i j => by
    rw [hL]
    exact (div_le_div_iff_of_pos_right hN2).mpr
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (exi_101 D a q.1 q.2))
        (Finset.mem_univ (i, j)))
  obtain ⟨⟨i, j, hij, hi, hj⟩, ⟨k, l, exists_compatible_local_transform, hk, hl⟩, ⟨m, n, hmn, hm, hn⟩⟩ :=
    maximal_pair_condition S.wei_121 a h_loc_7251
  have h_ne_78 : i ≠ j := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have h_ne_18 : k ≠ l := by rcases exists_compatible_local_transform with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have h_ne_228 : m ≠ n := by rcases hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have residue_polynomial_1 := directional_valuation_of_equal_values S a e he i j h_ne_78 hi hj d
  have lR := directional_valuation_of_equal_values S a e he k l h_ne_18 hk hl d
  have h_loc_2072 := directional_valuation_of_equal_values S a e he m n h_ne_228 hm hn d
  rw [map_mul, fourth_power_gap_estimate S a heq lie_103 h1.1 i j hij d] at residue_polynomial_1
  rw [map_mul, valuation_fourth_power_sub S a heq lie_103 h1.2.1 k l exists_compatible_local_transform d] at lR
  rw [map_mul, fourth_power_difference_condition S a heq lie_103 h1.2.2 m n hmn d] at h_loc_2072
  have h_loc_20398 : S.w d (a 0 ^ 4 - a 2 ^ 4) ≤ n746359 (S.w d) a ^ 4 :=
    Valuation.map_sub_le _ (by rw [map_pow, szp_100]) (by rw [map_pow, szp_100])
  have hq4 : S.w d (a 1 ^ 4 - a 2 ^ 4) ≤ n746359 (S.w d) a ^ 4 :=
    Valuation.map_sub_le _ (by rw [map_pow, szp_100]) (by rw [map_pow, szp_100])
  have differential_control_of_integrality : (n746359 (S.w d) a ^ 4) ^ 2 = n746359 (S.w d) a ^ 8 := by rw [← pow_mul]
  have h_loc_13491 : S.w d e * n746359 (S.w d) a ^ 8 ≤ f670928 D (S.w d) a := by
    by_cases hr : S.w d (a 0 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4
    · have hq : S.w d (a 1 ^ 4 - a 2 ^ 4) = n746359 (S.w d) a ^ 4 :=
        le_antisymm hq4 (not_lt.mp fun hq => hoff ⟨h_loc_6042, hr, hq⟩)
      rw [hq, differential_control_of_integrality] at h_loc_2072
      rw [h_loc_2072]; exact h_le_6616 m n
    · have hr' : S.w d (a 0 ^ 4 - a 2 ^ 4) = n746359 (S.w d) a ^ 4 := le_antisymm h_loc_20398 (not_lt.mp hr)
      rw [hr', differential_control_of_integrality] at lR
      rw [lR]; exact h_le_6616 k l
  unfold distinguished_value_1 at int_109
  have hA := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) int_109
  have hB := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) int_109
  rw [h_loc_25134, h_loc_3246] at hA
  unfold p531163 at hB
  rw [h_loc_3246, h_loc_6245, h_loc_20736, h_loc_3933] at hB
  simp only [one_pow, one_mul, mul_one] at hB
  have h_loc_9978 : n746359 (S.w d) a ^ 8 ≠ 0 := pow_ne_zero 8 hN
  have h_le_8425 : S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / n746359 (S.w d) a ^ 8 ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 hp0) h_loc_9978
  have h_loc_15569 : S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / n746359 (S.w d) a ^ 8 * n746359 (S.w d) a ^ 8 =
      S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := div_mul_cancel₀ _ h_loc_9978
  have h4 : S.w d 4 < S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / n746359 (S.w d) a ^ 8 := by
    have finite_prime_condition_of_max_valuation_diff : (4 : F) = 2 * 2 := by norm_num
    rw [finite_prime_condition_of_max_valuation_diff, map_mul]
    apply lt_of_log_lt_nonzero_1 (mul_ne_zero h_le_6587 h_le_6587) h_le_8425
    have hx := (value_log_mul h_le_8425 h_loc_9978).2
    rw [h_loc_15569, log_pow_1 hp0, log_pow_1 hN, h_loc_11144] at hx
    rw [(value_log_mul h_le_6587 h_le_6587).2]
    push_cast at hx
    linarith
  rw [max_eq_left (le_of_lt h4), sq (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / n746359 (S.w d) a ^ 8),
    ← mul_assoc, mul_div_cancel_right₀ _ h_le_8425] at hB
  have coefficient_norm_4 : S.w d (exi_101 D a i j / (a i * a j)) ≤
      max (S.w d (exi_101 D a 0 1)) (S.w d (exi_101 D a 2 3)) / n746359 (S.w d) a ^ 2 := by
    rw [hL]
    refine (div_le_div_iff_of_pos_right hN2).mpr ?_
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact le_max_left _ _
    · exact le_max_right _ _
  have h_mem_1849 : S.w d (exi_101 D a i j / (a i * a j)) ≤
      S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / n746359 (S.w d) a ^ 8 * f670928 D (S.w d) a := by
    rw [← residue_polynomial_1]
    calc S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2
        = S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / n746359 (S.w d) a ^ 8 * (S.w d e * n746359 (S.w d) a ^ 8) := by
          rw [mul_left_comm, h_loc_15569]
      _ ≤ _ := mul_le_mul' le_rfl h_loc_13491
  refine fourth_difference_base_bound S a heq lie_103 X h1 e he d i j k l m n hij exists_compatible_local_transform hmn hi hj hk hl hm hn
    ?_ ?_
  · calc S.w d (exi_101 D a i j / (a i * a j)) ^ 2 * S.w d (exi_101 D a k l / (a k * a l)) *
          S.w d (exi_101 D a m n / (a m * a n))
        ≤ (max (S.w d (exi_101 D a 0 1)) (S.w d (exi_101 D a 2 3)) / n746359 (S.w d) a ^ 2) ^ 2 *
          f670928 D (S.w d) a * f670928 D (S.w d) a :=
          mul_le_mul' (mul_le_mul' (pow_le_pow_left' coefficient_norm_4 2) (h_le_6616 k l)) (h_le_6616 m n)
      _ = _ := by rw [mul_pow, sq (f670928 D (S.w d) a), mul_assoc]
      _ ≤ X ^ 2 := hA
  · calc S.w d (exi_101 D a i j / (a i * a j)) * S.w d (exi_101 D a k l / (a k * a l)) ^ 2 *
          S.w d (exi_101 D a m n / (a m * a n))
        ≤ S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / n746359 (S.w d) a ^ 8 * f670928 D (S.w d) a *
          f670928 D (S.w d) a ^ 2 * f670928 D (S.w d) a :=
          mul_le_mul' (mul_le_mul' h_mem_1849 (pow_le_pow_left' (h_le_6616 k l) 2)) (h_le_6616 m n)
      _ = f670928 D (S.w d) a ^ 4 * (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / n746359 (S.w d) a ^ 8) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ X ^ 2 := hB


theorem directional_bound_of_correspondence_19 (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : LatticeSpanningWitness D S.wei_121 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.wei_121 a ^ 4)
    (hO : ¬ ∀ i j, S.wei_121 (a i - a j) < n746359 S.wei_121 a)
    (h_loc_7251 : ∀ i j, i ≠ j → max (S.wei_121 (a i)) (S.wei_121 (a j)) = n746359 S.wei_121 a)
    (hX : X = f670928 D S.wei_121 a ^ 2) (hjm : wei_130 D S.wei_121 S.δ0 a ≤ f670928 D S.wei_121 a)
    (h_loc_6260 : ∀ k, val_173 D S.wei_121 S.δ0 (tra_100 k a) ≤ S.wei_121 2 * f670928 D S.wei_121 a ^ 2)
    (h1 : S.wei_121 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.wei_121 a ^ 4 ∧ S.wei_121 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4 ∧
      S.wei_121 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4)
    (e : F) (he : S.wei_121 e * n746359 S.wei_121 a ^ 8 = f670928 D S.wei_121 a ∧ ∀ i j, i ≠ j → S.wei_121 (a i) = n746359 S.wei_121 a →
      S.wei_121 (a j) = n746359 S.wei_121 a → S.wei_121 (a i ^ 8 + a j ^ 8) = n746359 S.wei_121 a ^ 8 ∧
        S.wei_121 (exi_101 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.wei_121 a)
    (d : S.Dir)
    (s : Bool)
    (hr : measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (0, s)))
    (hc : ¬ e721402 (S.w d) (exi_103 a (algebraMap K F z) (0, s)) < 1)
    (int_109 : distinguished_value_1 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (0, s)) ≤ X ^ 2)
    (h_loc_20193 : valuation_threshold D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (0, s)) ≤ S.w d 2 * X)
    (hoff : ¬ (S.w d (a 0 ^ 4 - a 1 ^ 4) < n746359 (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hb : exi_103 a (algebraMap K F z) (0, s) = max_101 s a := by simp [exi_103, pro_100]
  rw [hb] at hr hc int_109
  have h2 : (2 : F) ≠ 0 := by
    have h := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at h
  have hP0 : a 0 ^ 4 - a 1 ^ 4 ≠ 0 := fun h =>
    hs.off.1 (by linear_combination (a 0 ^ 4 + a 1 ^ 4) * h)
  have h_loc_24857 : n746359 (S.w d) a ≠ 0 := by
    have : S.w d (a 0) ≤ n746359 (S.w d) a :=
      Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hs.ne 0)) this)
  have h_loc_13543 : exi_103 a (algebraMap K F z) (0, true) = exi_116 a := by simp [exi_103, pro_100, max_101]
  obtain ⟨h_loc_12971, h_loc_20526⟩ := coordinate_weight_identity D (S.w d) a z hz (0, true)
  rw [h_loc_13543] at h_loc_12971 h_loc_20526
  have idempotent_1 : exi_116 (exi_116 a) = a := by funext i; fin_cases i <;> rfl
  have hd : a 2 ^ 8 - a 3 ^ 8 = a 0 ^ 8 - a 1 ^ 8 := by linear_combination -hs.eq
  unfold measure_regular_on at hr
  rw [if_neg hc] at hr
  obtain ⟨h_loc_7203, hnb, -, -⟩ := hr
  have h_loc_9978 : 0 < n746359 (S.w d) a ^ 8 := zero_lt_iff.mpr (pow_ne_zero 8 h_loc_24857)
  cases s
  · simp only [max_101, Bool.false_eq_true, if_false] at h_loc_7203 hnb hc int_109
    have h_loc_7801 := first_block_max_eq_sup (S.w d) a h_loc_24857 hc
    have h_lt_585 := first_block_max_eq_sup (S.w d) (exi_116 a) (h_loc_12971 ▸ h_loc_24857)
      (by rw [h_loc_7203]; exact lt_irrefl 1)
    rw [h_loc_12971] at h_lt_585
    refine quartic_coordinate_relation S a a (S.δ d) X hs.eq hs.ne hP0 h2 h_loc_7251 h1 e he d h_loc_7801
      h_lt_585 ?_ int_109 ?_ rfl rfl rfl hoff
    · unfold o097893 loc_100 at hnb
      exact (div_lt_one₀ h_loc_9978).mp hnb
    · unfold e721402
      rw [h_loc_7801, div_self h_loc_24857]
  · simp only [max_101, if_true] at h_loc_7203 hnb hc int_109
    rw [idempotent_1] at h_loc_7203
    have h_loc_7801 := first_block_max_eq_sup (S.w d) a h_loc_24857 (by rw [h_loc_7203]; exact lt_irrefl 1)
    have h_lt_585 := first_block_max_eq_sup (S.w d) (exi_116 a) (h_loc_12971 ▸ h_loc_24857) hc
    rw [h_loc_12971] at h_lt_585
    refine quartic_coordinate_relation S a (exi_116 a) (S.δ d) X hs.eq hs.ne hP0 h2 h_loc_7251 h1 e he d
      h_loc_7801 h_lt_585 ?_ int_109 ?_ ?_ ?_ h_loc_20526 hoff
    · unfold o097893 loc_100 at hnb
      rw [h_loc_12971] at hnb
      rw [← hd]
      exact (div_lt_one₀ h_loc_9978).mp hnb
    · unfold e721402
      rw [h_loc_12971]
      exact (congrArg (· / n746359 (S.w d) a) h_lt_585).trans (div_self h_loc_24857)
    · unfold o097893 loc_100
      rw [h_loc_12971, ← hd]
      rfl
    · unfold o153732
      rw [h_loc_12971, max_comm]
      rfl

theorem values_eq_of_small_eighth_difference {F : Type} [Field F] (w : Valuation F Γ) (N : Γ) (x y : F)
    (hx : w x ≤ N) (hy : w y ≤ N) (hm : N ≤ max (w x) (w y)) (h_loc_9582 : w (x ^ 8 - y ^ 8) < N ^ 8) :
    w x = N ∧ w y = N := by
  have key : ∀ u v : F, w u ≤ N → w v = N → w (u ^ 8 - v ^ 8) < N ^ 8 → w u = N := by
    intro u v hu wed_100 h
    by_contra eva_108
    have hlt : w (u ^ 8) < w (v ^ 8) := by
      rw [map_pow, map_pow, wed_100]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hu eva_108) zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ hlt, map_pow, wed_100] at h
    exact lt_irrefl _ h
  rcases le_max_iff.mp hm with h | h
  · have ex : w x = N := le_antisymm hx h
    exact ⟨ex, key y x hy ex (by rw [Valuation.map_sub_swap]; exact h_loc_9582)⟩
  · have specialize_coefficients : w y = N := le_antisymm hy h
    exact ⟨key x y hx specialize_coefficients h_loc_9582, specialize_coefficients⟩

theorem regular_fiber_ratio_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hb : b 0 ≠ 0)
    (heq : b 0 ^ 8 - b 1 ^ 8 = b 2 ^ 8 - b 3 ^ 8) (hr : measure_regular_on D w δ b) (hc : ¬ e721402 w b < 1) :
    (∀ i, w (b i) = n746359 w b) ∧ w (b 0 ^ 8 - b 1 ^ 8) < n746359 w b ^ 8 := by
  have hle : ∀ i, w (b i) ≤ n746359 w b := fun i =>
    Finset.le_sup (f := fun k => w (b k)) (Finset.mem_univ i)
  have hN : n746359 w b ≠ 0 := by
    intro h
    have := hle 0
    rw [h, le_zero_iff] at this
    exact hb (by simpa using this)
  have hpos : 0 < n746359 w b := zero_lt_iff.mpr hN
  have hac : n746359 w (exi_116 b) = n746359 w b :=
    sup_invariant_under_permutation _ _ ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩
      fun i => by fin_cases i <;> rfl
  unfold measure_regular_on at hr
  simp only [hc, ↓reduceIte] at hr
  obtain ⟨h2, h3, -, -⟩ := hr
  unfold e721402 at hc h2
  unfold o097893 loc_100 at h3
  rw [div_lt_one₀ hpos, not_lt] at hc
  rw [hac, div_eq_one_iff_eq hN] at h2
  rw [div_lt_one₀ (pow_pos hpos 8)] at h3
  obtain ⟨e0, e1⟩ := values_eq_of_small_eighth_difference w _ _ _ (hle 0) (hle 1) hc h3
  obtain ⟨e2, spe_100⟩ := values_eq_of_small_eighth_difference w _ _ _ (hle 2) (hle 3) h2.ge
    (by rw [← heq]; exact h3)
  refine ⟨fun i => ?_, h3⟩
  fin_cases i
  exacts [e0, e1, e2, spe_100]

theorem separation_above_four_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (X : Γ)
    (ht : ∀ i, w (b i) = n746359 w b) (hN : n746359 w b ≠ 0) (h4 : w 4 < o097893 w b)
    (int_109 : distinguished_value_1 D w δ b ≤ X ^ 2) :
    f670928 D w b ^ 4 * o097893 w b ≤ X ^ 2 ∧ o153732 D w b * f670928 D w b ≤ X := by
  have hem : e721402 w b = 1 := by
    unfold e721402
    rw [ht 0, ht 1, max_self, div_self hN]
  have hnb : o097893 w b ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h4)
  have hp : p531163 D w b = f670928 D w b ^ 4 * o097893 w b := by
    unfold p531163
    rw [hem, one_pow, one_pow, one_mul, mul_one, max_eq_left h4.le, pow_two, ← mul_assoc,
      mul_div_assoc, div_self hnb, mul_one]
  have hz := int_109
  unfold distinguished_value_1 at hz
  refine ⟨?_, ?_⟩
  · rw [← hp]
    exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hz
  · have := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hz
    exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp this

theorem all_coordinates_maximal {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (d : S.Dir)
    (htop : ∀ i, S.w d (a i) = n746359 (S.w d) a) (eva_108 : ∀ i, a i ≠ 0) :
    ∀ i, S.wei_121 (a i) = n746359 S.wei_121 a := by
  obtain ⟨m, -, hm⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun k => S.wei_121 (a k))
  intro i
  unfold n746359
  rw [hm]
  exact eq_limit_of_normalized_gap (by simpa using eva_108 i) (by simpa using eva_108 m)
    (by rw [← S.size d, ← S.size d, htop, htop]) (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1])

theorem directional_quartic_bound_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (hN : n746359 S.wei_121 a ≠ 0)
    (hR : S.wei_121 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4) (d : S.Dir) :
    S.w d (a 0 ^ 8 - a 2 ^ 8) = S.w d ((a 0 ^ 4 - a 2 ^ 4) ^ 2) := by
  refine weight_bound_of_power_gap S a _ _ ((a 0 ^ 4 - a 2 ^ 4) * a 2 ^ 4) hN
    (by rw [map_pow, hR, ← pow_mul]) ?_ (by ring) d
  have h2 : S.wei_121 (a 2) ≤ n746359 S.wei_121 a := Finset.le_sup (f := fun k => S.wei_121 (a k)) (Finset.mem_univ 2)
  rw [map_mul, hR, map_pow, show 8 = 4 + 4 from rfl, pow_add]
  exact mul_le_mul_right (pow_le_pow_left' h2 4) _

theorem paired_fourth_difference_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (hs : Com_101 D a) (X : Γ)
    (h1 : S.wei_121 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.wei_121 a ^ 4 ∧ S.wei_121 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4 ∧
      S.wei_121 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4)
    (e : F) (he : S.wei_121 e * n746359 S.wei_121 a ^ 8 = f670928 D S.wei_121 a ∧ ∀ i j, i ≠ j → S.wei_121 (a i) = n746359 S.wei_121 a →
      S.wei_121 (a j) = n746359 S.wei_121 a → S.wei_121 (a i ^ 8 + a j ^ 8) = n746359 S.wei_121 a ^ 8 ∧
        S.wei_121 (exi_101 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.wei_121 a)
    (d : S.Dir) (htop : ∀ i, S.w d (a i) = n746359 (S.w d) a) (h_mem_2130 : ∀ i, S.wei_121 (a i) = n746359 S.wei_121 a)
    (eval2_smul_of_is_homogeneous : S.w d (a 0 ^ 8 - a 2 ^ 8) < n746359 (S.w d) a ^ 8)
    (hB : f670928 D (S.w d) a ^ 4 * (S.w d (a 0 ^ 8 - a 2 ^ 8) / n746359 (S.w d) a ^ 8) ≤ X ^ 2)
    (hC : S.w d (exi_101 D a 0 2) / n746359 (S.w d) a ^ 2 * f670928 D (S.w d) a ≤ X)
    (hoff : ¬ (S.w d (a 0 ^ 4 - a 1 ^ 4) < n746359 (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4 ∧
        S.w d (a 1 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have lie_103 : n746359 S.wei_121 a ≠ 0 := by rw [← h_mem_2130 0]; simpa using hs.ne 0
  have hN : n746359 (S.w d) a ≠ 0 := by rw [← htop 0]; simpa using hs.ne 0
  have hM : n746359 (S.w d) a ^ 4 ≠ 0 := pow_ne_zero _ hN
  have h_lt_1269 : 0 < n746359 (S.w d) a ^ 4 := zero_lt_iff.mpr hM
  have h_loc_9582 : n746359 (S.w d) a ^ 8 = n746359 (S.w d) a ^ 4 * n746359 (S.w d) a ^ 4 := by rw [← pow_add]
  have h_loc_4634 : S.w d (a 0 ^ 8 - a 2 ^ 8) = S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    rw [← map_pow]; exact directional_quartic_bound_1 S a lie_103 h1.2.1 d
  have hr : S.w d (a 0 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4 := by
    have := eval2_smul_of_is_homogeneous
    rw [h_loc_4634, h_loc_9582, ← pow_two] at this
    exact (pow_lt_pow_iff_left₀ zero_le zero_le two_ne_zero).mp this
  have h_le_453 : ∀ i j, S.w d (a i ^ 4 - a j ^ 4) ≤ n746359 (S.w d) a ^ 4 := fun i j => by
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_) <;> rw [map_pow, htop]
  have hPQ : S.w d (a 0 ^ 4 - a 1 ^ 4) = n746359 (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) = n746359 (S.w d) a ^ 4 := by
    have component_mul_projection_apply : a 0 ^ 4 - a 1 ^ 4 = (a 0 ^ 4 - a 2 ^ 4) - (a 1 ^ 4 - a 2 ^ 4) := by ring
    have complex_auxiliary_function_1 : a 1 ^ 4 - a 2 ^ 4 = (a 0 ^ 4 - a 2 ^ 4) - (a 0 ^ 4 - a 1 ^ 4) := by ring
    by_cases hp : S.w d (a 0 ^ 4 - a 1 ^ 4) < n746359 (S.w d) a ^ 4
    · have hq : ¬ S.w d (a 1 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4 := fun hq => hoff ⟨hp, hr, hq⟩
      have eq' : S.w d (a 1 ^ 4 - a 2 ^ 4) = n746359 (S.w d) a ^ 4 :=
        le_antisymm (h_le_453 1 2) (not_lt.mp hq)
      refine ⟨?_, eq'⟩
      rw [component_mul_projection_apply, Valuation.map_sub_eq_of_lt_right _ (by rw [eq']; exact hr), eq']
    · have eq' : S.w d (a 0 ^ 4 - a 1 ^ 4) = n746359 (S.w d) a ^ 4 :=
        le_antisymm (h_le_453 0 1) (not_lt.mp hp)
      refine ⟨eq', ?_⟩
      rw [complex_auxiliary_function_1, Valuation.map_sub_eq_of_lt_right _ (by rw [eq']; exact hr), eq']
  have hq : ∀ i j, S.w d (exi_101 D a i j / (a i * a j)) = S.w d (exi_101 D a i j) / n746359 (S.w d) a ^ 2 :=
    fun i j => by rw [map_div₀, map_mul, htop, htop, pow_two]
  have hep : ∀ i j, S.w d (exi_101 D a i j) / n746359 (S.w d) a ^ 2 ≤ f670928 D (S.w d) a := fun i j => by
    unfold f670928
    exact div_le_div_of_nonneg_right (Finset.le_sup
      (f := fun q : Fin 4 × Fin 4 => S.w d (exi_101 D a q.1 q.2)) (Finset.mem_univ (i, j))) zero_le
  have hA : S.w d e * (n746359 (S.w d) a ^ 4 * n746359 (S.w d) a ^ 4) ≤ f670928 D (S.w d) a := by
    have l := directional_valuation_of_equal_values S a e he 0 1 (by decide) (h_mem_2130 0) (h_mem_2130 1) d
    have u := fourth_power_gap_estimate S a hs.eq lie_103 h1.1 0 1 (Or.inl ⟨rfl, rfl⟩) d
    rw [map_mul, u, hPQ.1, hq, pow_two] at l
    rw [l]; exact hep 0 1
  have h_loc_12429 : S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 * f670928 D (S.w d) a ≤ X := by
    have l := directional_valuation_of_equal_values S a e he 0 2 (by decide) (h_mem_2130 0) (h_mem_2130 2) d
    have u := valuation_fourth_power_sub S a hs.eq lie_103 h1.2.1 0 2 (Or.inl ⟨rfl, rfl⟩) d
    rw [map_mul, u, hq] at l
    rw [l]; exact hC
  have h_loc_20404 : f670928 D (S.w d) a ^ 4 * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 ≤
      X ^ 2 * (n746359 (S.w d) a ^ 4 * n746359 (S.w d) a ^ 4) := by
    rw [h_loc_4634, h_loc_9582] at hB
    have := mul_le_mul_left hB (n746359 (S.w d) a ^ 4 * n746359 (S.w d) a ^ 4)
    rwa [mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hM hM)] at this
  simp only [map_mul, map_pow, hPQ.1, hPQ.2]
  generalize S.w d e = E at hA h_loc_12429 h_loc_20404 ⊢
  generalize S.w d (a 0 ^ 4 - a 2 ^ 4) = r at h_loc_12429 h_loc_20404 ⊢
  generalize f670928 D (S.w d) a = p at hA h_loc_12429 h_loc_20404
  generalize n746359 (S.w d) a ^ 4 = M at hA h_loc_20404 h_lt_1269 hM ⊢
  constructor
  · have key : (E ^ 2 * M ^ 2 * r * M) ^ 2 * (M * M) = (E * (M * M)) ^ 4 * r ^ 2 := by
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have h2 : (E ^ 2 * M ^ 2 * r * M) ^ 2 * (M * M) ≤ X ^ 2 * (M * M) := by
      rw [key]
      exact le_trans (mul_le_mul_left (pow_le_pow_left' hA 4) _) h_loc_20404
    have h3 := (le_div_iff₀ (mul_pos h_lt_1269 h_lt_1269)).mpr h2
    rw [mul_div_cancel_right₀ _ (mul_ne_zero hM hM)] at h3
    exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h3
  · calc E ^ 2 * M * r ^ 2 * M = (E * (M * M)) * (E * r ^ 2) := by
          simp only [pow_two]; ac_rfl
      _ ≤ p * (E * r ^ 2) := mul_le_mul_left hA _
      _ = E * r ^ 2 * p := mul_comm _ _
      _ ≤ X := h_loc_12429

theorem directional_bound_of_correspondence_8 (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : LatticeSpanningWitness D S.wei_121 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.wei_121 a ^ 4)
    (hO : ¬ ∀ i j, S.wei_121 (a i - a j) < n746359 S.wei_121 a)
    (h_loc_7251 : ∀ i j, i ≠ j → max (S.wei_121 (a i)) (S.wei_121 (a j)) = n746359 S.wei_121 a)
    (hX : X = f670928 D S.wei_121 a ^ 2) (hjm : wei_130 D S.wei_121 S.δ0 a ≤ f670928 D S.wei_121 a)
    (h_loc_6260 : ∀ k, val_173 D S.wei_121 S.δ0 (tra_100 k a) ≤ S.wei_121 2 * f670928 D S.wei_121 a ^ 2)
    (h1 : S.wei_121 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.wei_121 a ^ 4 ∧ S.wei_121 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4 ∧
      S.wei_121 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4)
    (e : F) (he : S.wei_121 e * n746359 S.wei_121 a ^ 8 = f670928 D S.wei_121 a ∧ ∀ i j, i ≠ j → S.wei_121 (a i) = n746359 S.wei_121 a →
      S.wei_121 (a j) = n746359 S.wei_121 a → S.wei_121 (a i ^ 8 + a j ^ 8) = n746359 S.wei_121 a ^ 8 ∧
        S.wei_121 (exi_101 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.wei_121 a)
    (d : S.Dir)
    (s : Bool)
    (hr : measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (1, s)))
    (hc : ¬ e721402 (S.w d) (exi_103 a (algebraMap K F z) (1, s)) < 1)
    (int_109 : distinguished_value_1 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (1, s)) ≤ X ^ 2)
    (h_loc_20193 : valuation_threshold D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (1, s)) ≤ S.w d 2 * X)
    (hoff : ¬ (S.w d (a 0 ^ 4 - a 1 ^ 4) < n746359 (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  obtain ⟨hN, hE⟩ := coordinate_weight_identity D (S.w d) a z hz (1, s)
  generalize hb : exi_103 a (algebraMap K F z) (1, s) = b at hr hc int_109 h_loc_20193 hN hE
  have hbv : (b 0 = a 0 ∧ b 1 = a 2 ∧ b 2 = a 1 ∧ b 3 = a 3) ∨
      (b 0 = a 1 ∧ b 1 = a 3 ∧ b 2 = a 0 ∧ b 3 = a 2) := by
    rw [← hb]; cases s <;> simp [exi_103, max_101, pro_100, exi_116]
  have hlo_102 : b 0 ^ 8 - b 1 ^ 8 = a 0 ^ 8 - a 2 ^ 8 := by
    rcases hbv with ⟨h0, h_loc_21736, -, -⟩ | ⟨h0, h_loc_21736, -, -⟩ <;> rw [h0, h_loc_21736]
    linear_combination (-1 : F) * hs.eq
  have heq : b 0 ^ 8 - b 1 ^ 8 = b 2 ^ 8 - b 3 ^ 8 := by
    rcases hbv with ⟨h0, h_loc_21736, h2, h3⟩ | ⟨h0, h_loc_21736, h2, h3⟩ <;> rw [h0, h_loc_21736, h2, h3]
    · linear_combination hs.eq
    · linear_combination (-1 : F) * hs.eq
  have analytic_polynomial_condition_of_special_linear : b 0 ≠ 0 := by
    rcases hbv with ⟨h0, -⟩ | ⟨h0, -⟩ <;> rw [h0] <;> exact hs.ne _
  obtain ⟨szp_100, eval2_smul_of_is_homogeneous⟩ := regular_fiber_ratio_estimate D (S.w d) (S.δ d) b analytic_polynomial_condition_of_special_linear heq hr hc
  have htop : ∀ i, S.w d (a i) = n746359 (S.w d) a := by
    have e0 := szp_100 0
    have e1 := szp_100 1
    have e2 := szp_100 2
    have spe_100 := szp_100 3
    rw [hN] at e0 e1 e2 spe_100
    rcases hbv with ⟨h0, h_loc_21736, h2, h3⟩ | ⟨h0, h_loc_21736, h2, h3⟩ <;> rw [h0] at e0 <;> rw [h_loc_21736] at e1 <;>
      rw [h2] at e2 <;> rw [h3] at spe_100 <;> intro i <;> fin_cases i
    exacts [e0, e2, e1, spe_100, e2, e0, spe_100, e1]
  have h_mem_2130 := all_coordinates_maximal S a d htop hs.ne
  have lie_103 : n746359 S.wei_121 a ≠ 0 := by rw [← h_mem_2130 0]; simpa using hs.ne 0
  have h_loc_1758 : n746359 (S.w d) a ≠ 0 := by rw [← htop 0]; simpa using hs.ne 0
  have h4 : S.w d 4 < o097893 (S.w d) b := by
    unfold o097893 loc_100
    rw [hlo_102, hN, lt_div_iff₀ (pow_pos (zero_lt_iff.mpr h_loc_1758) 8)]
    have h2 : S.wei_121 2 < 1 := by
      have := S.small
      exact_mod_cast this
    have hlo_139 : S.wei_121 4 < 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      calc S.wei_121 2 * S.wei_121 2 ≤ S.wei_121 2 * 1 := mul_le_mul_right h2.le _
        _ = S.wei_121 2 := mul_one _
        _ < 1 := h2
    have c : S.wei_121 (4 * a 0 ^ 8) < S.wei_121 ((a 0 ^ 4 - a 2 ^ 4) ^ 2) := by
      rw [map_mul, map_pow, map_pow, h1.2.1, h_mem_2130 0, ← pow_mul]
      exact mul_lt_of_lt_one_left (pow_pos (zero_lt_iff.mpr lie_103) 8) hlo_139
    have := directional_valuation_lt_1 S c d
    rw [map_mul, map_pow, htop 0, ← directional_quartic_bound_1 S a lie_103 h1.2.1 d] at this
    exact this
  obtain ⟨map_zeta_ratio, hZ2⟩ := separation_above_four_estimate D (S.w d) (S.δ d) b X szp_100
    (by rw [hN]; exact h_loc_1758) h4 int_109
  rw [hN] at eval2_smul_of_is_homogeneous
  rw [hlo_102] at eval2_smul_of_is_homogeneous
  refine paired_fourth_difference_bounds S a hs X h1 e he d htop h_mem_2130 eval2_smul_of_is_homogeneous ?_ ?_ hoff
  · unfold o097893 loc_100 at map_zeta_ratio
    rwa [hE, hlo_102, hN] at map_zeta_ratio
  · unfold o153732 at hZ2
    rw [hE, hN] at hZ2
    refine le_trans (mul_le_mul_left (div_le_div_of_nonneg_right ?_ zero_le) _) hZ2
    rcases hbv with ⟨h0, h_loc_21736, h2, h3⟩ | ⟨h0, h_loc_21736, h2, h3⟩
    · have ep' : exi_101 D b 0 1 = exi_101 D a 0 2 := by simp only [exi_101, h0, h_loc_21736]
      rw [ep']; exact le_max_left _ _
    · have ep' : exi_101 D b 2 3 = exi_101 D a 0 2 := by simp only [exi_101, h2, h3]
      rw [ep']; exact le_max_right _ _

theorem values_eq_of_eighth_sum_small {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hm : max (w x) (w y) = N) (hs : w (x ^ 8 + y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  rcases lt_trichotomy (w x) (w y) with h | h | h
  · exfalso
    have hy : w y = N := by rw [← hm, max_eq_right h.le]
    have h_loc_9582 : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [add_comm, Valuation.map_add_eq_of_lt_left _ h_loc_9582, map_pow, hy] at hs
    exact lt_irrefl _ hs
  · have hx : w x = N := by rw [← hm, h, max_self]
    refine ⟨hx, ?_⟩
    rw [← h]
    exact hx
  · exfalso
    have hx : w x = N := by rw [← hm, max_eq_left h.le]
    have h_loc_9582 : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_add_eq_of_lt_left _ h_loc_9582, map_pow, hx] at hs
    exact lt_irrefl _ hs

theorem first_pair_max_eq_scale {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (N : Γ) (hN : n746359 w b = N) (lie_103 : N ≠ 0) (h : ¬ e721402 w b < 1) :
    max (w (b 0)) (w (b 1)) = N := by
  have h0 : w (b 0) ≤ n746359 w b := Finset.le_sup (f := fun k => w (b k)) (Finset.mem_univ 0)
  have h1 : w (b 1) ≤ n746359 w b := Finset.le_sup (f := fun k => w (b k)) (Finset.mem_univ 1)
  rw [hN] at h0 h1
  refine le_antisymm (max_le h0 h1) (not_lt.mp fun hlt => h ?_)
  rw [e721402, hN]
  exact (div_lt_one₀ (zero_lt_iff.mpr lie_103)).mpr hlt

theorem tuple_height_ne_zero_of_first_ne_zero {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (ha : a 0 ≠ 0) : n746359 w a ≠ 0 := by
  intro h0
  have h : w (a 0) ≤ n746359 w a := Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ 0)
  rw [h0] at h
  exact ha ((Valuation.zero_iff _).mp (le_antisymm h zero_le))

theorem simultaneous_quartic_product_bounds (A M r f670928 X p q : Γ) (hM : M ≠ 0) (hp : p ≤ M) (hq : q ≤ M)
    (h1 : A * M ^ 2 ≤ f670928) (h2 : f670928 ^ 4 * (r ^ 2 / M ^ 2) ≤ X ^ 2) :
    A ^ 2 * p ^ 2 * q * r ≤ X ∧ A ^ 2 * p * q ^ 2 * r ≤ X := by
  have e : (A * M ^ 2) ^ 4 * (r ^ 2 / M ^ 2) = (A ^ 2 * M ^ 2 * M * r) ^ 2 := by
    rw [← mul_div_assoc, div_eq_iff (pow_ne_zero 2 hM)]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  have k : A ^ 2 * M ^ 2 * M * r ≤ X := by
    refine (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp ?_
    rw [← e]
    exact le_trans (mul_le_mul_left (pow_le_pow_left' h1 4) _) h2
  refine ⟨le_trans ?_ k, le_trans ?_ k⟩
  · exact mul_le_mul_left (mul_le_mul' (mul_le_mul_right (pow_le_pow_left' hp 2) _) hq) r
  · calc A ^ 2 * p * q ^ 2 * r ≤ A ^ 2 * M * M ^ 2 * r :=
        mul_le_mul_left (mul_le_mul' (mul_le_mul_right hp _) (pow_le_pow_left' hq 2)) r
      _ = A ^ 2 * M ^ 2 * M * r := by rw [mul_right_comm (A ^ 2) M]

theorem directional_bound_of_correspondence_10 (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : LatticeSpanningWitness D S.wei_121 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.wei_121 a ^ 4)
    (hO : ¬ ∀ i j, S.wei_121 (a i - a j) < n746359 S.wei_121 a)
    (h_loc_7251 : ∀ i j, i ≠ j → max (S.wei_121 (a i)) (S.wei_121 (a j)) = n746359 S.wei_121 a)
    (hX : X = f670928 D S.wei_121 a ^ 2) (hjm : wei_130 D S.wei_121 S.δ0 a ≤ f670928 D S.wei_121 a)
    (h_loc_6260 : ∀ k, val_173 D S.wei_121 S.δ0 (tra_100 k a) ≤ S.wei_121 2 * f670928 D S.wei_121 a ^ 2)
    (h1 : S.wei_121 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.wei_121 a ^ 4 ∧ S.wei_121 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4 ∧
      S.wei_121 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4)
    (e : F) (he : S.wei_121 e * n746359 S.wei_121 a ^ 8 = f670928 D S.wei_121 a ∧ ∀ i j, i ≠ j → S.wei_121 (a i) = n746359 S.wei_121 a →
      S.wei_121 (a j) = n746359 S.wei_121 a → S.wei_121 (a i ^ 8 + a j ^ 8) = n746359 S.wei_121 a ^ 8 ∧
        S.wei_121 (exi_101 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.wei_121 a)
    (d : S.Dir)
    (s : Bool)
    (hr : measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (2, s)))
    (hc : ¬ e721402 (S.w d) (exi_103 a (algebraMap K F z) (2, s)) < 1)
    (int_109 : distinguished_value_1 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (2, s)) ≤ X ^ 2)
    (h_loc_20193 : valuation_threshold D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (2, s)) ≤ S.w d 2 * X)
    (hoff : ¬ (S.w d (a 0 ^ 4 - a 1 ^ 4) < n746359 (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hu : S.w d (algebraMap K F z) = 1 := valuation_eq_one_of_pow_eight_eq_neg_one (S.w d) hz'
  have heq := hs.eq
  have lie_103 : n746359 S.wei_121 a ≠ 0 := tuple_height_ne_zero_of_first_ne_zero S.wei_121 a (hs.ne 0)
  obtain ⟨h_le_2560, hlo_107⟩ := coordinate_weight_identity D (S.w d) a z hz (2, s)
  have h_le_3333 : n746359 (S.w d) (exi_116 (exi_103 a (algebraMap K F z) (2, s))) = n746359 (S.w d) a := by
    cases s
    · exact (coordinate_weight_identity D (S.w d) a z hz (2, true)).1
    · have e : exi_116 (exi_103 a (algebraMap K F z) (2, true)) = exi_103 a (algebraMap K F z) (2, false) := by
        funext i
        fin_cases i <;> simp [exi_103, max_101, pro_100, exi_116]
      rw [e]
      exact (coordinate_weight_identity D (S.w d) a z hz (2, false)).1
  obtain ⟨N, h_loc_22791⟩ : ∃ N, n746359 (S.w d) a = N := ⟨_, rfl⟩
  rw [h_loc_22791] at h_le_2560 h_le_3333 hoff
  have h_loc_1758 : N ≠ 0 := h_loc_22791 ▸ tuple_height_ne_zero_of_first_ne_zero (S.w d) a (hs.ne 0)
  have hr' : e721402 (S.w d) (exi_116 (exi_103 a (algebraMap K F z) (2, s))) = 1 ∧
      o097893 (S.w d) (exi_103 a (algebraMap K F z) (2, s)) < 1 := by
    have h := hr
    unfold measure_regular_on at h
    rw [if_neg hc] at h
    exact ⟨h.1, h.2.1⟩
  have hm1 := first_pair_max_eq_scale (S.w d) _ N h_le_2560 h_loc_1758 hc
  have hem : e721402 (S.w d) (exi_103 a (algebraMap K F z) (2, s)) = 1 := by
    rw [e721402, h_le_2560, hm1, div_self h_loc_1758]
  have par_101 : max (S.w d (exi_116 (exi_103 a (algebraMap K F z) (2, s)) 0))
      (S.w d (exi_116 (exi_103 a (algebraMap K F z) (2, s)) 1)) = N := by
    have h := hr'.1
    rw [e721402, h_le_3333, div_eq_one_iff_eq h_loc_1758] at h
    exact h
  have h_loc_84 : max (S.w d (a 0)) (S.w d (a 3)) = N ∧ max (S.w d (a 1)) (S.w d (a 2)) = N ∧
      loc_100 (exi_103 a (algebraMap K F z) (2, s)) = a 1 ^ 8 + a 2 ^ 8 := by
    cases s
    · have e0 : exi_103 a (algebraMap K F z) (2, false) 0 = a 0 := by simp [exi_103, max_101, pro_100]
      have e1 : exi_103 a (algebraMap K F z) (2, false) 1 = algebraMap K F z * a 3 := by
        simp [exi_103, max_101, pro_100]
      have e2 : exi_116 (exi_103 a (algebraMap K F z) (2, false)) 0 = a 2 := by
        simp [exi_103, max_101, pro_100, exi_116]
      have spe_100 : exi_116 (exi_103 a (algebraMap K F z) (2, false)) 1 = algebraMap K F z * a 1 := by
        simp [exi_103, max_101, pro_100, exi_116]
      rw [e0, e1, map_mul, hu, one_mul] at hm1
      rw [e2, spe_100, map_mul, hu, one_mul] at par_101
      refine ⟨hm1, by rw [max_comm]; exact par_101, ?_⟩
      rw [loc_100, e0, e1]
      linear_combination heq - a 3 ^ 8 * hz'
    · have e0 : exi_103 a (algebraMap K F z) (2, true) 0 = a 2 := by simp [exi_103, max_101, pro_100, exi_116]
      have e1 : exi_103 a (algebraMap K F z) (2, true) 1 = algebraMap K F z * a 1 := by
        simp [exi_103, max_101, pro_100, exi_116]
      have e2 : exi_116 (exi_103 a (algebraMap K F z) (2, true)) 0 = a 0 := by
        simp [exi_103, max_101, pro_100, exi_116]
      have spe_100 : exi_116 (exi_103 a (algebraMap K F z) (2, true)) 1 = algebraMap K F z * a 3 := by
        simp [exi_103, max_101, pro_100, exi_116]
      rw [e0, e1, map_mul, hu, one_mul] at hm1
      rw [e2, spe_100, map_mul, hu, one_mul] at par_101
      refine ⟨par_101, by rw [max_comm]; exact hm1, ?_⟩
      rw [loc_100, e0, e1]
      linear_combination (-a 1 ^ 8) * hz'
  obtain ⟨hA, hB, hbe⟩ := h_loc_84
  have h_loc_7783 : S.w d (a 1 ^ 8 + a 2 ^ 8) = S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 :=
    fourth_power_difference_condition S a heq lie_103 h1.2.2 1 2 (Or.inl ⟨rfl, rfl⟩) d
  have h_loc_12982 : o097893 (S.w d) (exi_103 a (algebraMap K F z) (2, s)) =
      S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 / N ^ 8 := by
    rw [o097893, h_le_2560, hbe, h_loc_7783]
  have hnb : S.w d (a 1 ^ 8 + a 2 ^ 8) < N ^ 8 := by
    have h := hr'.2
    rw [h_loc_12982, div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ h_loc_1758)), ← h_loc_7783] at h
    exact h
  obtain ⟨h_prime_12, h_loc_17252⟩ := values_eq_of_eighth_sum_small (S.w d) (a 1) (a 2) N hB hnb
  obtain ⟨h0d, h_loc_16653⟩ :=
    values_eq_of_eighth_sum_small (S.w d) (a 0) (a 3) N hA (by rw [heq]; exact hnb)
  have szp_100 : ∀ i, S.w d (a i) = N := by
    intro i
    fin_cases i
    exacts [h0d, h_prime_12, h_loc_17252, h_loc_16653]
  have h4 : ∀ i, S.w d (a i ^ 4) = N ^ 4 := fun i => by rw [map_pow, szp_100 i]
  have hRs : S.w d (a 1 ^ 4 - a 2 ^ 4) < N ^ 4 := by
    have h := hnb
    rw [h_loc_7783, show N ^ 8 = (N ^ 4) ^ 2 by rw [← pow_mul]] at h
    exact (pow_lt_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h
  have hle_118 : S.w d (a 0 ^ 4 - a 1 ^ 4) ≤ N ^ 4 :=
    (Valuation.map_sub _ _ _).trans (max_le (h4 0).le (h4 1).le)
  have h_loc_14013 : S.w d (a 0 ^ 4 - a 2 ^ 4) ≤ N ^ 4 :=
    (Valuation.map_sub _ _ _).trans (max_le (h4 0).le (h4 2).le)
  have h_loc_13041 : S.w d (a 0 ^ 4 - a 1 ^ 4) = N ^ 4 := by
    by_contra eva_108
    have hPl : S.w d (a 0 ^ 4 - a 1 ^ 4) < N ^ 4 := lt_of_le_of_ne hle_118 eva_108
    have h_loc_13445 : S.w d (a 0 ^ 4 - a 2 ^ 4) = N ^ 4 :=
      le_antisymm h_loc_14013 (not_lt.mp fun h_loc_10868 => hoff ⟨hPl, h_loc_10868, hRs⟩)
    have e : a 0 ^ 4 - a 1 ^ 4 = (a 0 ^ 4 - a 2 ^ 4) + -(a 1 ^ 4 - a 2 ^ 4) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg, h_loc_13445]; exact hRs), h_loc_13445]
      at eva_108
    exact eva_108 rfl
  obtain ⟨⟨i, j, hij, mul_vec_mem_kernel, hj0⟩, -, -⟩ := maximal_pair_condition S.wei_121 a h_loc_7251
  have h_ne_78 : i ≠ j := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hE : S.w d e * (N ^ 4) ^ 2 ≤ f670928 D (S.w d) a := by
    have h := directional_valuation_of_equal_values S a e he i j h_ne_78 mul_vec_mem_kernel hj0 d
    rw [map_mul, fourth_power_gap_estimate S a heq lie_103 h1.1 i j hij d, h_loc_13041, map_div₀, map_mul,
      szp_100 i, szp_100 j] at h
    rw [h, f670928, h_loc_22791, ← pow_two]
    exact div_le_div_of_nonneg_right
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (exi_101 D a q.1 q.2))
        (Finset.mem_univ (i, j))) zero_le
  have h_lt_1297 : S.wei_121 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have h_lt_978 : S.wei_121 4 < 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]
    calc S.wei_121 2 * S.wei_121 2 ≤ S.wei_121 2 * 1 := mul_le_mul_right h_lt_1297.le _
      _ < 1 := by rw [mul_one]; exact h_lt_1297
  have h_loc_6654 : S.wei_121 (4 * a 0 ^ 8) < S.wei_121 ((a 1 ^ 4 - a 2 ^ 4) ^ 2) := by
    have ha : S.wei_121 (a 0) ≤ n746359 S.wei_121 a := Finset.le_sup (f := fun k => S.wei_121 (a k)) (Finset.mem_univ 0)
    rw [map_mul, map_pow, map_pow, h1.2.2, ← pow_mul]
    calc S.wei_121 4 * S.wei_121 (a 0) ^ 8 ≤ S.wei_121 4 * n746359 S.wei_121 a ^ (4 * 2) :=
          mul_le_mul_right (pow_le_pow_left' ha _) _
      _ < n746359 S.wei_121 a ^ (4 * 2) := mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ lie_103)) h_lt_978
  have hlt := directional_valuation_lt_1 S h_loc_6654 d
  rw [map_mul, map_pow, map_pow, h0d] at hlt
  have hr0 : S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 ≠ 0 := (lt_of_le_of_lt zero_le hlt).ne'
  have h_loc_21848 : S.w d 4 ≤ S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 / N ^ 8 :=
    (le_div_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ h_loc_1758))).mpr hlt.le
  have h_ne_zero_1225 : S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 / N ^ 8 ≠ 0 := div_ne_zero hr0 (pow_ne_zero _ h_loc_1758)
  have hZ2 : p531163 D (S.w d) (exi_103 a (algebraMap K F z) (2, s)) ≤ X ^ 2 := by
    have h := int_109
    unfold distinguished_value_1 at h
    exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h
  rw [p531163, hem, hlo_107, h_loc_12982, one_pow, one_pow, mul_one, one_mul, max_eq_left h_loc_21848,
    pow_two (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 / N ^ 8), ← mul_assoc,
    mul_div_cancel_right₀ _ h_ne_zero_1225, show N ^ 8 = (N ^ 4) ^ 2 by rw [← pow_mul]] at hZ2
  have hF := simultaneous_quartic_product_bounds (S.w d e) (N ^ 4) (S.w d (a 1 ^ 4 - a 2 ^ 4))
    (f670928 D (S.w d) a) X _ _ (pow_ne_zero _ h_loc_1758) hle_118 h_loc_14013 hE hZ2
  simp only [map_mul, map_pow]
  exact hF

theorem valuation_coordinates_eq_height {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hP : w (a 0 ^ 4 - a 1 ^ 4) < n746359 w a ^ 4) (hR : w (a 0 ^ 4 - a 2 ^ 4) < n746359 w a ^ 4) :
    ∀ i, w (a i) = n746359 w a := by
  have hle : ∀ i, w (a i) ≤ n746359 w a := fun i =>
    Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ i)
  have weighted_product_pos_and_bound : ∀ (n : ℕ) (x : F), n ≠ 0 → w (x ^ n) = n746359 w a ^ n → w x = n746359 w a := by
    intro n x hn h
    rw [map_pow] at h
    exact le_antisymm (le_of_pow_le_pow_left₀ hn zero_le h.le)
      (le_of_pow_le_pow_left₀ hn zero_le h.ge)
  have tr : ∀ x y : F, w (y ^ 4 - x ^ 4) < n746359 w a ^ 4 → w x = n746359 w a → w y = n746359 w a := by
    intro x y h hx
    apply weighted_product_pos_and_bound 4 y (by norm_num)
    have h_le_4468 : w (x ^ 4) = n746359 w a ^ 4 := by rw [map_pow, hx]
    rw [Valuation.map_eq_of_sub_lt w (by rw [h_le_4468]; exact h), h_le_4468]
  have ope_100 : ∀ x y : F, w (x - y) = w (y - x) := fun x y => by
    rw [← Valuation.map_neg, neg_sub]
  have hP' : w (a 1 ^ 4 - a 0 ^ 4) < n746359 w a ^ 4 := by rw [ope_100]; exact hP
  have hR' : w (a 2 ^ 4 - a 0 ^ 4) < n746359 w a ^ 4 := by rw [ope_100]; exact hR
  have h0 : w (a 0) = n746359 w a := by
    by_contra h0
    have h1 : w (a 1) ≠ n746359 w a := fun h => h0 (tr _ _ hP h)
    have h2 : w (a 2) ≠ n746359 w a := fun h => h0 (tr _ _ hR h)
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun k => w (a k))
    have hk' : n746359 w a = w (a k) := hk
    have lt : ∀ i, w (a i) ≠ n746359 w a → w (a i ^ 8) < n746359 w a ^ 8 := fun i hi => by
      rw [map_pow]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne (hle i) hi) zero_le (by norm_num)
    fin_cases k
    · exact h0 hk'.symm
    · exact h1 hk'.symm
    · exact h2 hk'.symm
    · have spe_100 : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8 := by rw [← heq]; ring
      have h3 : w (a 3 ^ 8) = n746359 w a ^ 8 := by rw [map_pow]; exact congrArg (· ^ 8) hk'.symm
      have : w (a 3 ^ 8) < n746359 w a ^ 8 := by
        rw [spe_100]
        exact lt_of_le_of_lt (Valuation.map_sub _ _ _)
          (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt 1 h1) (lt 2 h2)))
            (lt 0 h0))
      exact absurd h3 (ne_of_lt this)
  have h1 : w (a 1) = n746359 w a := tr _ _ hP' h0
  have h2 : w (a 2) = n746359 w a := tr _ _ hR' h0
  have hN : n746359 w a ≠ 0 := by
    intro h
    rw [h] at hP
    simp at hP
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · show w (a 3) = n746359 w a
    apply weighted_product_pos_and_bound 8 _ (by norm_num)
    have h_loc_20446 : w (a 2 ^ 8) = n746359 w a ^ 8 := by rw [map_pow, h2]
    have hS : w (a 0 ^ 4 + a 1 ^ 4) ≤ n746359 w a ^ 4 := by
      refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_) <;> rw [map_pow]
      · exact pow_le_pow_left' (hle 0) 4
      · exact pow_le_pow_left' (hle 1) 4
    have spe_100 : a 3 ^ 8 - a 2 ^ 8 = -((a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 + a 1 ^ 4)) := by
      linear_combination heq
    have hlt : w (a 3 ^ 8 - a 2 ^ 8) < w (a 2 ^ 8) := by
      rw [spe_100, Valuation.map_neg, map_mul, h_loc_20446, show 8 = 4 + 4 from rfl, pow_add]
      calc w (a 0 ^ 4 - a 1 ^ 4) * w (a 0 ^ 4 + a 1 ^ 4)
          ≤ w (a 0 ^ 4 - a 1 ^ 4) * n746359 w a ^ 4 := mul_le_mul' le_rfl hS
        _ < n746359 w a ^ 4 * n746359 w a ^ 4 :=
          mul_lt_mul_of_pos_right hP (zero_lt_iff.mpr (pow_ne_zero _ hN))
    rw [Valuation.map_eq_of_sub_lt w hlt, h_loc_20446]

theorem base_coordinates_eq_height {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (eva_108 : ∀ i, a i ≠ 0) (d : S.Dir)
    (h : ∀ i, S.w d (a i) = n746359 (S.w d) a) : ∀ i, S.wei_121 (a i) = n746359 S.wei_121 a := by
  have e : ∀ i, S.wei_121 (a i) = S.wei_121 (a 0) := fun i =>
    eq_limit_of_normalized_gap (by simpa using eva_108 i) (by simpa using eva_108 0)
      (by rw [← S.size d, ← S.size d, h, h]) (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1])
  intro i
  rw [e i]
  unfold n746359
  exact le_antisymm (Finset.le_sup (f := fun k => S.wei_121 (a k)) (Finset.mem_univ 0))
    (Finset.sup_le fun k _ => (e k).le)

theorem maximal_coordinate_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (e Y : F) (d : S.Dir) (i j : Fin 4)
    (eva_108 : ∀ i, a i ≠ 0) (htop : ∀ i, S.w d (a i) = n746359 (S.w d) a)
    (hl : S.w d (e * (a i ^ 8 + a j ^ 8)) = S.w d (exi_101 D a i j / (a i * a j)))
    (hu : S.w d (a i ^ 8 + a j ^ 8) = S.w d Y ^ 2) :
    S.w d (exi_101 D a i j) = S.w d e * S.w d Y ^ 2 * n746359 (S.w d) a ^ 2 := by
  have e1 : exi_101 D a i j = exi_101 D a i j / (a i * a j) * (a i * a j) := by
    rw [div_mul_cancel₀ _ (mul_ne_zero (eva_108 i) (eva_108 j))]
  rw [e1, map_mul, ← hl]
  simp only [map_mul, htop, hu, sq, mul_assoc]

theorem base_fourth_difference_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (X : Γ) (hs : Com_101 D a) (lie_103 : n746359 S.wei_121 a ≠ 0)
    (h1 : S.wei_121 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.wei_121 a ^ 4 ∧ S.wei_121 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4 ∧
      S.wei_121 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4)
    (e : F) (he : S.wei_121 e * n746359 S.wei_121 a ^ 8 = f670928 D S.wei_121 a ∧ ∀ i j, i ≠ j → S.wei_121 (a i) = n746359 S.wei_121 a →
      S.wei_121 (a j) = n746359 S.wei_121 a → S.wei_121 (a i ^ 8 + a j ^ 8) = n746359 S.wei_121 a ^ 8 ∧
        S.wei_121 (exi_101 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.wei_121 a)
    (d : S.Dir) (s : Bool) (szp_100 : ∀ i, S.wei_121 (a i) = n746359 S.wei_121 a)
    (htop : ∀ i, S.w d (a i) = n746359 (S.w d) a)
    (hnx : o153732 D (S.w d) (exi_103 a (algebraMap K F z) (0, s)) *
      f670928 D (S.w d) (exi_103 a (algebraMap K F z) (0, s)) ≤ X) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have eva_108 := hs.ne
  have heq := hs.eq
  have hN : n746359 (S.w d) a ≠ 0 := by rw [← htop 0]; simpa using eva_108 0
  have hM : 0 < n746359 (S.w d) a ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h_loc_14288 := coordinate_weight_identity D (S.w d) a z hz (0, s)
  rw [h_loc_14288.2] at hnx
  have h_loc_6653 := maximal_coordinate_estimate S a e _ d 0 1 eva_108 htop
    (directional_valuation_of_equal_values S a e he 0 1 (by decide) (szp_100 0) (szp_100 1) d)
    (fourth_power_gap_estimate S a heq lie_103 h1.1 0 1 (Or.inl ⟨rfl, rfl⟩) d)
  have h_loc_24731 := maximal_coordinate_estimate S a e _ d 0 2 eva_108 htop
    (directional_valuation_of_equal_values S a e he 0 2 (by decide) (szp_100 0) (szp_100 2) d)
    (valuation_fourth_power_sub S a heq lie_103 h1.2.1 0 2 (Or.inl ⟨rfl, rfl⟩) d)
  have valuation_twelve_mul_prime := maximal_coordinate_estimate S a e _ d 1 2 eva_108 htop
    (directional_valuation_of_equal_values S a e he 1 2 (by decide) (szp_100 1) (szp_100 2) d)
    (fourth_power_difference_condition S a heq lie_103 h1.2.2 1 2 (Or.inl ⟨rfl, rfl⟩) d)
  have hep : ∀ q : Fin 4 × Fin 4,
      S.w d (exi_101 D a q.1 q.2) ≤ f670928 D (S.w d) a * n746359 (S.w d) a ^ 2 := by
    intro q
    unfold f670928
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hN)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (exi_101 D a q.1 q.2)) (Finset.mem_univ q)
  have hnn : S.w d (exi_101 D a 0 1) ≤
      o153732 D (S.w d) (exi_103 a (algebraMap K F z) (0, s)) * n746359 (S.w d) a ^ 2 := by
    unfold o153732
    rw [h_loc_14288.1, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
    cases s <;> simp [exi_103, max_101, pro_100, exi_116, exi_101]
  have hA := le_of_mul_le_mul_right (h_loc_6653 ▸ hnn) hM
  have hB := le_of_mul_le_mul_right (h_loc_24731 ▸ hep (0, 2)) hM
  have hC := le_of_mul_le_mul_right (valuation_twelve_mul_prime ▸ hep (1, 2)) hM
  apply le_of_pow_le_pow_left₀ two_ne_zero zero_le
  calc S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ^ 2
      = (S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2) ^ 2 *
          ((S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2) *
            (S.w d e * S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2)) := by
        simp only [map_mul, pow_succ, pow_zero, one_mul]
        ac_rfl
    _ ≤ o153732 D (S.w d) (exi_103 a (algebraMap K F z) (0, s)) ^ 2 * (f670928 D (S.w d) a * f670928 D (S.w d) a) :=
        mul_le_mul' (pow_le_pow_left' hA 2) (mul_le_mul' hB hC)
    _ = (o153732 D (S.w d) (exi_103 a (algebraMap K F z) (0, s)) * f670928 D (S.w d) a) ^ 2 := by
        simp only [pow_succ, pow_zero, one_mul]
        ac_rfl
    _ ≤ X ^ 2 := pow_le_pow_left' hnx 2


theorem valuation_center_of_statistic_ne_zero {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h1 : b 1 ≠ 0) (h3 : b 3 ≠ 0)
    (hbe : loc_100 b ≠ 0) :
    valuation_center_1 D δ b = b 3 ^ 5 * lam D b / b 1 ^ 5 *
      ((((b 2 / b 3) ^ 4 - 1) + (δ ((b 2 / b 3) ^ 8 - 1) / 2 - 4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) -
        ((b 2 / b 3) ^ 4 - 1))) * D (b 1 / b 3) +
        (b 2 / b 3) ^ 7 *
          (4 * (δ (b 2 / b 3) * D (b 1 / b 3) - δ (b 1 / b 3) * D (b 2 / b 3)))) := by
  have h2 : (2 : F) ≠ 0 := by
    have : (algebraMap K F 2) ≠ 0 := (map_ne_zero _).mpr two_ne_zero
    rwa [map_ofNat] at this
  have hg : loc_100 b / b 3 ^ 8 = (b 2 / b 3) ^ 8 - 1 := by
    unfold loc_100
    field_simp
    linear_combination heq
  have h_loc_18397 : loc_100 b = ((b 2 / b 3) ^ 8 - 1) * b 3 ^ 8 := by
    rw [← hg, div_mul_cancel₀ _ (pow_ne_zero _ h3)]
  have hD : D ((b 2 / b 3) ^ 8 - 1) = 8 * (b 2 / b 3) ^ 7 * D (b 2 / b 3) := by
    rw [map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul]
    push_cast
    ring
  have hB : (b 2 / b 3) ^ 8 - 1 ≠ 0 := by
    rw [← hg]
    exact div_ne_zero hbe (pow_ne_zero _ h3)
  have hh : b 1 / b 3 ≠ 0 := div_ne_zero h1 h3
  unfold valuation_center_1 symbol
  rw [hg, hD, h_loc_18397]
  generalize δ ((b 2 / b 3) ^ 8 - 1) = u1
  generalize δ (b 1 / b 3) = mem_subfield_of_algebraic_sequence
  generalize δ (b 2 / b 3) = triple_sub_one_mul_eq_zero
  generalize D (b 1 / b 3) = u4
  generalize D (b 2 / b 3) = h_loc_20248
  generalize b 2 / b 3 = B at hB ⊢
  field_simp
  ring

theorem minor_ratio_derivation_expand {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) (h3 : b 3 ≠ 0) :
    m768693 D δ b 0 = b 3 ^ 3 * (4 * (δ (b 2 / b 3) * D (b 1 / b 3) - δ (b 1 / b 3) * D (b 2 / b 3))) +
      4 * b 3 ^ 2 * (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3))) -
        D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3)))) := by
  have hq : ∀ x, D (x / b 3) = (b 3 * D x - x * D (b 3)) / b 3 ^ 2 := fun x => by
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp
  unfold m768693 row_100
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Function.comp_apply, hq]
  have spe_100 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
  simp only [Fin.succAbove_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, spe_100,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  generalize δ (b 1 / b 3) = mem_subfield_of_algebraic_sequence
  generalize δ (b 2 / b 3) = triple_sub_one_mul_eq_zero
  field_simp
  ring

theorem ratio_minor_valuation_estimate {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (w : Valuation F Γ) (b : Fin 4 → F) (N : Γ)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h1 : b 1 ≠ 0) (h3 : b 3 ≠ 0)
    (hbe : loc_100 b ≠ 0) (hN : ∀ i, w (b i) = N) (r : F)
    (hr : r = (((b 2 / b 3) ^ 4 - 1) + (δ ((b 2 / b 3) ^ 8 - 1) / 2 -
        4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) - ((b 2 / b 3) ^ 4 - 1))) * D (b 1 / b 3) -
        (b 2 / b 3) ^ 7 * (4 * b 3 ^ 2 *
          (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3))) -
            D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3))))) / b 3 ^ 3)
    (h_mem_588 : w r < w ((b 2 / b 3) ^ 7 * m768693 D δ b 0 / b 3 ^ 3)) :
    w (valuation_center_1 D δ b) * N ^ 3 = w (lam D b) * w (m768693 D δ b 0) := by
  have lie_103 : N ≠ 0 := by rw [← hN 3]; simpa using h3
  have hB : w (b 2 / b 3) = 1 := by rw [map_div₀, hN, hN, div_self lie_103]
  have h31 : w (b 3 / b 1) = 1 := by rw [map_div₀, hN, hN, div_self lie_103]
  have key : (((b 2 / b 3) ^ 4 - 1) + (δ ((b 2 / b 3) ^ 8 - 1) / 2 -
      4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) - ((b 2 / b 3) ^ 4 - 1))) * D (b 1 / b 3) +
      (b 2 / b 3) ^ 7 * (4 * (δ (b 2 / b 3) * D (b 1 / b 3) - δ (b 1 / b 3) * D (b 2 / b 3))) =
      (b 2 / b 3) ^ 7 * m768693 D δ b 0 / b 3 ^ 3 + r := by
    rw [hr, minor_ratio_derivation_expand D δ b h3]
    field_simp
    ring
  have eA : b 3 ^ 5 * lam D b / b 1 ^ 5 = (b 3 / b 1) ^ 5 * lam D b := by
    field_simp
  have leibniz_defect_le_1 : (b 2 / b 3) ^ 7 * m768693 D δ b 0 / b 3 ^ 3 * b 3 ^ 3 = (b 2 / b 3) ^ 7 * m768693 D δ b 0 := by
    field_simp
  rw [valuation_center_of_statistic_ne_zero D δ b heq h1 h3 hbe, key, eA, map_mul, map_mul, map_pow, h31,
    one_pow, one_mul, Valuation.map_add_eq_of_lt_left _ h_mem_588, mul_assoc, ← hN 3, ← map_pow,
    ← map_mul, leibniz_defect_le_1, map_mul, map_pow, hB, one_pow, one_mul]

theorem minor_skew_symmetry {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (i j : Fin 4) : exi_101 D a i j = - exi_101 D a j i := by
  unfold exi_101
  ring

theorem fourth_difference_eq_height_pow {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (hs : Com_101 D a)
    (lie_103 : n746359 S.wei_121 a ≠ 0)
    (h1 : S.wei_121 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.wei_121 a ^ 4 ∧ S.wei_121 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4 ∧
      S.wei_121 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4)
    (e : F) (he : S.wei_121 e * n746359 S.wei_121 a ^ 8 = f670928 D S.wei_121 a ∧ ∀ i j, i ≠ j → S.wei_121 (a i) = n746359 S.wei_121 a →
      S.wei_121 (a j) = n746359 S.wei_121 a → S.wei_121 (a i ^ 8 + a j ^ 8) = n746359 S.wei_121 a ^ 8 ∧
        S.wei_121 (exi_101 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.wei_121 a)
    (d : S.Dir) (szp_100 : ∀ i, S.wei_121 (a i) = n746359 S.wei_121 a)
    (htop : ∀ i, S.w d (a i) = n746359 (S.w d) a) (q : Fin 4 × Fin 4) :
    S.w d (exi_101 D a q.1 q.2) ≤ S.w d e * max (max (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2)
      (S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2)) (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2) * n746359 (S.w d) a ^ 2 := by
  have eva_108 := hs.ne
  have heq := hs.eq
  have h_loc_6653 := maximal_coordinate_estimate S a e _ d 0 1 eva_108 htop
    (directional_valuation_of_equal_values S a e he 0 1 (by decide) (szp_100 0) (szp_100 1) d)
    (fourth_power_gap_estimate S a heq lie_103 h1.1 0 1 (Or.inl ⟨rfl, rfl⟩) d)
  have h_loc_2445 := maximal_coordinate_estimate S a e _ d 2 3 eva_108 htop
    (directional_valuation_of_equal_values S a e he 2 3 (by decide) (szp_100 2) (szp_100 3) d)
    (fourth_power_gap_estimate S a heq lie_103 h1.1 2 3 (Or.inr ⟨rfl, rfl⟩) d)
  have h_loc_24731 := maximal_coordinate_estimate S a e _ d 0 2 eva_108 htop
    (directional_valuation_of_equal_values S a e he 0 2 (by decide) (szp_100 0) (szp_100 2) d)
    (valuation_fourth_power_sub S a heq lie_103 h1.2.1 0 2 (Or.inl ⟨rfl, rfl⟩) d)
  have h_loc_21293 := maximal_coordinate_estimate S a e _ d 1 3 eva_108 htop
    (directional_valuation_of_equal_values S a e he 1 3 (by decide) (szp_100 1) (szp_100 3) d)
    (valuation_fourth_power_sub S a heq lie_103 h1.2.1 1 3 (Or.inr ⟨rfl, rfl⟩) d)
  have valuation_twelve_mul_prime := maximal_coordinate_estimate S a e _ d 1 2 eva_108 htop
    (directional_valuation_of_equal_values S a e he 1 2 (by decide) (szp_100 1) (szp_100 2) d)
    (fourth_power_difference_condition S a heq lie_103 h1.2.2 1 2 (Or.inl ⟨rfl, rfl⟩) d)
  have h_loc_8534 := maximal_coordinate_estimate S a e _ d 0 3 eva_108 htop
    (directional_valuation_of_equal_values S a e he 0 3 (by decide) (szp_100 0) (szp_100 3) d)
    (fourth_power_difference_condition S a heq lie_103 h1.2.2 0 3 (Or.inr ⟨rfl, rfl⟩) d)
  have ope_100 : ∀ i j, S.w d (exi_101 D a i j) = S.w d (exi_101 D a j i) := fun i j => by
    rw [minor_skew_symmetry D a i j, Valuation.map_neg]
  have transform_root_certificate : S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 * n746359 (S.w d) a ^ 2 ≤ S.w d e *
      max (max (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2) (S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2))
        (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2) * n746359 (S.w d) a ^ 2 :=
    mul_le_mul' (mul_le_mul' le_rfl (le_trans (le_max_left _ _) (le_max_left _ _))) le_rfl
  have h_loc_15100 : S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 * n746359 (S.w d) a ^ 2 ≤ S.w d e *
      max (max (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2) (S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2))
        (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2) * n746359 (S.w d) a ^ 2 :=
    mul_le_mul' (mul_le_mul' le_rfl (le_trans (le_max_right _ _) (le_max_left _ _))) le_rfl
  have bQ : S.w d e * S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 * n746359 (S.w d) a ^ 2 ≤ S.w d e *
      max (max (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2) (S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2))
        (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2) * n746359 (S.w d) a ^ 2 :=
    mul_le_mul' (mul_le_mul' le_rfl (le_max_right _ _)) le_rfl
  obtain ⟨i, j⟩ := q
  fin_cases i <;> fin_cases j
  all_goals first
    | (show S.w d (exi_101 D a 0 0) ≤ _; simp [exi_101])
    | (show S.w d (exi_101 D a 0 1) ≤ _; rw [h_loc_6653]; exact transform_root_certificate)
    | (show S.w d (exi_101 D a 0 2) ≤ _; rw [h_loc_24731]; exact h_loc_15100)
    | (show S.w d (exi_101 D a 0 3) ≤ _; rw [h_loc_8534]; exact bQ)
    | (show S.w d (exi_101 D a 1 0) ≤ _; rw [ope_100, h_loc_6653]; exact transform_root_certificate)
    | (show S.w d (exi_101 D a 1 1) ≤ _; simp [exi_101])
    | (show S.w d (exi_101 D a 1 2) ≤ _; rw [valuation_twelve_mul_prime]; exact bQ)
    | (show S.w d (exi_101 D a 1 3) ≤ _; rw [h_loc_21293]; exact h_loc_15100)
    | (show S.w d (exi_101 D a 2 0) ≤ _; rw [ope_100, h_loc_24731]; exact h_loc_15100)
    | (show S.w d (exi_101 D a 2 1) ≤ _; rw [ope_100, valuation_twelve_mul_prime]; exact bQ)
    | (show S.w d (exi_101 D a 2 2) ≤ _; simp [exi_101])
    | (show S.w d (exi_101 D a 2 3) ≤ _; rw [h_loc_2445]; exact transform_root_certificate)
    | (show S.w d (exi_101 D a 3 0) ≤ _; rw [ope_100, h_loc_8534]; exact bQ)
    | (show S.w d (exi_101 D a 3 1) ≤ _; rw [ope_100, h_loc_21293]; exact h_loc_15100)
    | (show S.w d (exi_101 D a 3 2) ≤ _; rw [ope_100, h_loc_2445]; exact transform_root_certificate)
    | (show S.w d (exi_101 D a 3 3) ≤ _; simp [exi_101])

theorem fourth_difference_coordinate_bound {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (hs : Com_101 D a) (lie_103 : n746359 S.wei_121 a ≠ 0)
    (h1 : S.wei_121 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.wei_121 a ^ 4 ∧ S.wei_121 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4 ∧
      S.wei_121 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4)
    (e : F) (he : S.wei_121 e * n746359 S.wei_121 a ^ 8 = f670928 D S.wei_121 a ∧ ∀ i j, i ≠ j → S.wei_121 (a i) = n746359 S.wei_121 a →
      S.wei_121 (a j) = n746359 S.wei_121 a → S.wei_121 (a i ^ 8 + a j ^ 8) = n746359 S.wei_121 a ^ 8 ∧
        S.wei_121 (exi_101 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.wei_121 a)
    (d : S.Dir) (s : Bool) (szp_100 : ∀ i, S.wei_121 (a i) = n746359 S.wei_121 a)
    (htop : ∀ i, S.w d (a i) = n746359 (S.w d) a) (b : Fin 4 → F)
    (hb : b = exi_103 a (algebraMap K F z) (0, s))
    (hnn : o153732 D (S.w d) b < f670928 D (S.w d) b)
    (hmi : S.w d (m768693 D (S.δ d) b 0) =
      S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4) * n746359 (S.w d) a ^ 3)
    (h_mem_588 : S.w d ((((b 2 / b 3) ^ 4 - 1) + (S.δ d ((b 2 / b 3) ^ 8 - 1) / 2 -
        4 * (b 2 / b 3) ^ 7 * S.δ d (b 2 / b 3) - ((b 2 / b 3) ^ 4 - 1))) * D (b 1 / b 3) -
        (b 2 / b 3) ^ 7 * (4 * b 3 ^ 2 *
          (D (b 1 / b 3) * (S.δ d (b 2) -
            (b 2 / b 3 * S.δ d (b 3) + b 3 * S.δ d (b 2 / b 3))) -
            D (b 2 / b 3) * (S.δ d (b 1) -
              (b 1 / b 3 * S.δ d (b 3) + b 3 * S.δ d (b 1 / b 3))))) / b 3 ^ 3) <
      S.w d ((b 2 / b 3) ^ 7 * m768693 D (S.δ d) b 0 / b 3 ^ 3)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤
      S.w d (valuation_center_1 D (S.δ d) b) := by
  have eva_108 := hs.ne
  have heq := hs.eq
  have hN : n746359 (S.w d) a ≠ 0 := by rw [← htop 0]; simpa using eva_108 0
  have hM : 0 < n746359 (S.w d) a ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h_loc_14288 := coordinate_weight_identity D (S.w d) a z hz (0, s)
  rw [← hb] at h_loc_14288
  have h_loc_18224 : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 := by
    rw [hb]
    cases s
    · simpa [exi_103, max_101, pro_100] using heq
    · simp only [exi_103, max_101, pro_100, exi_116, if_true]
      simp
      linear_combination (-1 : F) * heq
  have h_le_3292 : ∀ i, S.w d (b i) = n746359 (S.w d) a := by
    intro i
    rw [hb]
    cases s <;> fin_cases i <;> simp [exi_103, max_101, pro_100, exi_116, htop]
  have analytic_polynomial_condition_of_special_linear : ∀ i, b i ≠ 0 := by
    intro i
    rw [hb]
    cases s <;> fin_cases i <;> simp [exi_103, max_101, pro_100, exi_116, eva_108]
  have hbe : loc_100 b ≠ 0 := by
    rw [hb]
    unfold loc_100
    cases s
    · simpa [exi_103, max_101, pro_100, sub_eq_zero] using hs.off.1
    · simp only [exi_103, max_101, pro_100, exi_116, if_true]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      intro h
      apply hs.off.1
      linear_combination h + heq
  have hA := ratio_minor_valuation_estimate D (S.δ d) (S.w d) b (n746359 (S.w d) a) h_loc_18224 (analytic_polynomial_condition_of_special_linear 1) (analytic_polynomial_condition_of_special_linear 3)
    hbe h_le_3292 _ rfl h_mem_588
  have h_loc_6653 := maximal_coordinate_estimate S a e _ d 0 1 eva_108 htop
    (directional_valuation_of_equal_values S a e he 0 1 (by decide) (szp_100 0) (szp_100 1) d)
    (fourth_power_gap_estimate S a heq lie_103 h1.1 0 1 (Or.inl ⟨rfl, rfl⟩) d)
  have h_loc_21293 := maximal_coordinate_estimate S a e _ d 1 3 eva_108 htop
    (directional_valuation_of_equal_values S a e he 1 3 (by decide) (szp_100 1) (szp_100 3) d)
    (valuation_fourth_power_sub S a heq lie_103 h1.2.1 1 3 (Or.inr ⟨rfl, rfl⟩) d)
  have homogeneous_pred : S.w d (lam D b) = S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    have e1 : S.w d (lam D b) * (S.w d (b 1) * S.w d (b 3)) = S.w d (exi_101 D a 1 3) := by
      rw [← map_mul, ← map_mul]
      unfold lam
      rw [div_mul_cancel₀ _ (mul_ne_zero (analytic_polynomial_condition_of_special_linear 1) (analytic_polynomial_condition_of_special_linear 3)), hb]
      cases s
      · simp only [exi_103, max_101, pro_100]
        simp only [Bool.false_eq_true, if_false, Matrix.cons_val_zero]
        rw [minor_skew_symmetry, Valuation.map_neg]
      · simp only [exi_103, max_101, pro_100, exi_116, if_true]
        simp [exi_101]
    rw [h_le_3292, h_le_3292, ← sq, h_loc_21293] at e1
    exact mul_right_cancel₀ (pow_ne_zero _ hN) e1
  have h_loc_9086 : S.w d (valuation_center_1 D (S.δ d) b) =
      S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 *
        (S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4)) := by
    rw [homogeneous_pred, hmi] at hA
    apply mul_right_cancel₀ (pow_ne_zero 3 hN)
    rw [hA]
    simp only [mul_assoc]
  have hQR : S.w d (a 1 ^ 4 - a 2 ^ 4) ≤ S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    by_contra hlt
    rw [not_le] at hlt
    have hPQ : S.w d (a 0 ^ 4 - a 1 ^ 4) = S.w d (a 1 ^ 4 - a 2 ^ 4) := by
      have e2 : a 0 ^ 4 - a 1 ^ 4 = -((a 1 ^ 4 - a 2 ^ 4) - (a 0 ^ 4 - a 2 ^ 4)) := by ring
      rw [e2, Valuation.map_neg, Valuation.map_sub_eq_of_lt_left _ hlt]
    have hmax : max (max (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2) (S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2))
        (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2) = S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := by
      rw [hPQ, max_eq_left (pow_le_pow_left' hlt.le 2), max_self]
    have hep : f670928 D (S.w d) a * n746359 (S.w d) a ^ 2 ≤
        S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 * n746359 (S.w d) a ^ 2 := by
      unfold f670928
      rw [div_mul_cancel₀ _ (pow_ne_zero _ hN)]
      refine Finset.sup_le fun q _ => ?_
      have := fourth_difference_eq_height_pow S a hs lie_103 h1 e he d szp_100 htop q
      rwa [hmax] at this
    have h_le_3137 : S.w d (exi_101 D a 0 1) ≤ o153732 D (S.w d) b * n746359 (S.w d) a ^ 2 := by
      unfold o153732
      rw [h_loc_14288.1, div_mul_cancel₀ _ (pow_ne_zero _ hN), hb]
      cases s <;> simp [exi_103, max_101, pro_100, exi_116, exi_101]
    rw [h_loc_6653] at h_le_3137
    rw [h_loc_14288.2] at hnn
    have := lt_of_le_of_lt (le_of_mul_le_mul_right (le_trans hep h_le_3137) hM) hnn
    exact lt_irrefl _ this
  rw [h_loc_9086]
  simp only [map_mul, map_pow]
  calc S.w d e ^ 2 * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 *
        S.w d (a 1 ^ 4 - a 2 ^ 4)
      ≤ S.w d e ^ 2 * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 *
        S.w d (a 0 ^ 4 - a 2 ^ 4) := mul_le_mul' le_rfl hQR
    _ = S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 *
        (S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4)) := by
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl

theorem quotient_leibniz_error_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hA : WeightedFiberEstimate 2 w δ) (x y : F) (hy : y ≠ 0) :
    w (δ x - (x / y * δ y + y * δ (x / y))) ≤ w 2 * (w (x / y) * w y) := by
  have h := hA.mul (x / y) y
  rw [div_mul_cancel₀ _ hy] at h
  have e : δ x - (x / y * δ y + y * δ (x / y)) = δ x - x / y * δ y - y * δ (x / y) := by ring
  rw [e]
  simpa using h

theorem directional_equal_scale_estimate (lattice_period_condition_holds : Bou_100) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (d : S.Dir)
    (b : Fin 4 → F) (T : F) (N : Γ) (h_le_3292 : ∀ i, S.w d (b i) = N) (analytic_polynomial_condition_of_special_linear : ∀ i, b i ≠ 0)
    (h_loc_3471 : S.w d ((b 2 / b 3) ^ 7 * m768693 D (S.δ d) b 0 / b 3 ^ 3) = S.w d T)
    (h_loc_17854 : S.w d (2 * D (b 1 / b 3)) < S.w d T) (h_loc_16078 : S.w d (2 * D (b 2 / b 3)) < S.w d T)
    (hQ : S.w d (((b 2 / b 3) ^ 4 - 1) * D (b 1 / b 3)) < S.w d T)
    (finsupp_identity : S.w d ((b 2 / b 3) ^ 4 - 1) < 1) :
    S.w d ((((b 2 / b 3) ^ 4 - 1) + (S.δ d ((b 2 / b 3) ^ 8 - 1) / 2 -
        4 * (b 2 / b 3) ^ 7 * S.δ d (b 2 / b 3) - ((b 2 / b 3) ^ 4 - 1))) * D (b 1 / b 3) -
        (b 2 / b 3) ^ 7 * (4 * b 3 ^ 2 *
          (D (b 1 / b 3) * (S.δ d (b 2) -
            (b 2 / b 3 * S.δ d (b 3) + b 3 * S.δ d (b 2 / b 3))) -
            D (b 2 / b 3) * (S.δ d (b 1) -
              (b 1 / b 3 * S.δ d (b 3) + b 3 * S.δ d (b 1 / b 3))))) / b 3 ^ 3) <
      S.w d ((b 2 / b 3) ^ 7 * m768693 D (S.δ d) b 0 / b 3 ^ 3) := by
  rw [h_loc_3471]
  set w := S.w d with hw
  set δ := S.δ d with hδ
  have lie_103 : N ≠ 0 := by rw [← h_le_3292 0]; simpa using analytic_polynomial_condition_of_special_linear 0
  have h_lt_359 : 0 < N := zero_lt_iff.mpr lie_103
  have hB : w (b 2 / b 3) = 1 := by rw [map_div₀, h_le_3292, h_le_3292, div_self lie_103]
  have hh : w (b 1 / b 3) = 1 := by rw [map_div₀, h_le_3292, h_le_3292, div_self lie_103]
  have h2 : w 2 < 1 := directional_two_lt_one S d
  have h_le_4976 : w 2 ≤ 1 := h2.le
  have h4 : w 4 ≤ w 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_of_le_one_left' h_le_4976
  have hB1 : w (b 2 / b 3 - 1) < 1 := by
    have e : (b 2 / b 3 - 1) ^ 4 = ((b 2 / b 3) ^ 4 - 1) +
        2 * (-2 * (b 2 / b 3) ^ 3 + 3 * (b 2 / b 3) ^ 2 - 2 * (b 2 / b 3) + 1) := by ring
    have hc : w (-2 * (b 2 / b 3) ^ 3 + 3 * (b 2 / b 3) ^ 2 - 2 * (b 2 / b 3) + 1) ≤ 1 := by
      have hi : ∀ n : ℕ, w (2 * (b 2 / b 3) ^ n) ≤ 1 := fun n => by
        rw [map_mul, map_pow, hB, one_pow, mul_one]
        exact h_le_4976
      have hj : ∀ n : ℕ, w ((b 2 / b 3) ^ n) ≤ 1 := fun n => by
        rw [map_pow, hB, one_pow]
      have e' : -2 * (b 2 / b 3) ^ 3 + 3 * (b 2 / b 3) ^ 2 - 2 * (b 2 / b 3) + 1 =
          -(2 * (b 2 / b 3) ^ 3) + (2 * (b 2 / b 3) ^ 2 + (b 2 / b 3) ^ 2) -
            2 * (b 2 / b 3) ^ 1 + (b 2 / b 3) ^ 0 := by ring
      rw [e']
      exact Valuation.map_add_le w (Valuation.map_sub_le w (Valuation.map_add_le w
        (by rw [Valuation.map_neg]; exact hi 3) (Valuation.map_add_le w (hi 2) (hj 2))) (hi 1))
        (hj 0)
    have h_loc_2751 : w ((b 2 / b 3 - 1) ^ 4) < 1 := by
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt finsupp_identity ?_)
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hc) h2
    rw [map_pow] at h_loc_2751
    exact (pow_lt_one_iff_of_nonneg zero_le (by norm_num)).mp h_loc_2751
  have h_loc_9696 := (lattice_period_condition_holds K F w δ h2 (S.ap d)).2 (b 2 / b 3) hB1
  have number_field_polynomial_4 := quotient_leibniz_error_bound w δ (S.ap d) (b 1) (b 3) (analytic_polynomial_condition_of_special_linear 3)
  have double_block_equiv_1 := quotient_leibniz_error_bound w δ (S.ap d) (b 2) (b 3) (analytic_polynomial_condition_of_special_linear 3)
  rw [hh, h_le_3292 3, one_mul] at number_field_polynomial_4
  rw [hB, h_le_3292 3, one_mul] at double_block_equiv_1
  have h_lt_569 : w 2 * w (D (b 1 / b 3)) < w T := by rw [← map_mul]; exact h_loc_17854
  have h_loc_14862 : w 2 * w (D (b 2 / b 3)) < w T := by rw [← map_mul]; exact h_loc_16078
  have hε : w ((δ ((b 2 / b 3) ^ 8 - 1) / 2 - 4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) -
      ((b 2 / b 3) ^ 4 - 1)) * D (b 1 / b 3)) < w T := by
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_mul' h_loc_9696 le_rfl) ?_
    rcases le_total (w (2 * ((b 2 / b 3) ^ 2 - 1))) (max (w 4) (w ((b 2 / b 3) ^ 8 - 1))) with
      hm | hm
    · rw [max_eq_right hm]
      rcases le_total (w 4) (w ((b 2 / b 3) ^ 8 - 1)) with hm' | hm'
      · rw [max_eq_right hm']
        have e : (b 2 / b 3) ^ 8 - 1 = ((b 2 / b 3) ^ 4 - 1) * ((b 2 / b 3) ^ 4 + 1) := by ring
        have hp : w ((b 2 / b 3) ^ 4 + 1) ≤ 1 := by
          refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
          · rw [map_pow, hB, one_pow]
          · rw [map_one]
        rw [e, map_mul]
        refine lt_of_le_of_lt ?_ hQ
        rw [map_mul, mul_assoc, mul_comm (w ((b 2 / b 3) ^ 4 + 1)), ← mul_assoc]
        exact mul_le_of_le_one_right' hp
      · rw [max_eq_left hm']
        exact lt_of_le_of_lt (mul_le_mul' h4 le_rfl) h_lt_569
    · rw [max_eq_left hm, map_mul]
      have hp : w ((b 2 / b 3) ^ 2 - 1) ≤ 1 := by
        refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
        · rw [map_pow, hB, one_pow]
        · rw [map_one]
      refine lt_of_le_of_lt ?_ h_lt_569
      exact mul_le_mul' (mul_le_of_le_one_right' hp) le_rfl
  have hL : w ((b 2 / b 3) ^ 7 * (4 * b 3 ^ 2 *
      (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3))) -
        D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3))))) / b 3 ^ 3) <
      w T := by
    have e : (b 2 / b 3) ^ 7 * (4 * b 3 ^ 2 *
        (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3))) -
          D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3))))) / b 3 ^ 3 =
        (b 2 / b 3) ^ 7 * 4 *
        (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3))) -
          D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3)))) / b 3 := by
      field_simp
    rw [e, map_div₀, map_mul, map_mul, map_pow, hB, one_pow, one_mul, h_le_3292 3]
    rw [div_lt_iff₀ h_lt_359]
    refine lt_of_le_of_lt (mul_le_mul' le_rfl (Valuation.map_sub _ _ _)) ?_
    have shifted_commutator_sandwich_eq_zero : w (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3)))) ≤
        w 2 * w (D (b 1 / b 3)) * N := by
      rw [map_mul, mul_comm (w 2), mul_assoc]
      exact mul_le_mul' le_rfl double_block_equiv_1
    have mul_106 : w (D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3)))) ≤
        w 2 * w (D (b 2 / b 3)) * N := by
      rw [map_mul, mul_comm (w 2), mul_assoc]
      exact mul_le_mul' le_rfl number_field_polynomial_4
    have h_loc_21848 : w 4 ≤ 1 := le_trans h4 h_le_4976
    rcases le_total (w (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3)))))
      (w (D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3))))) with hm | hm
    · rw [max_eq_right hm]
      calc w 4 * w (D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3))))
          ≤ w (D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3)))) :=
            mul_le_of_le_one_left' h_loc_21848
        _ ≤ w 2 * w (D (b 2 / b 3)) * N := mul_106
        _ < w T * N := mul_lt_mul_of_pos_right h_loc_14862 h_lt_359
    · rw [max_eq_left hm]
      calc w 4 * w (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3))))
          ≤ w (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3)))) :=
            mul_le_of_le_one_left' h_loc_21848
        _ ≤ w 2 * w (D (b 1 / b 3)) * N := shifted_commutator_sandwich_eq_zero
        _ < w T * N := mul_lt_mul_of_pos_right h_lt_569 h_lt_359
  have h_loc_9439 : w ((((b 2 / b 3) ^ 4 - 1) + (δ ((b 2 / b 3) ^ 8 - 1) / 2 -
      4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) - ((b 2 / b 3) ^ 4 - 1))) * D (b 1 / b 3)) < w T := by
    rw [add_mul]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hQ hε)
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h_loc_9439 hL)

theorem base_quartic_difference_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (lie_103 : n746359 S.wei_121 a ≠ 0)
    (hP : S.wei_121 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.wei_121 a ^ 4) (szp_100 : ∀ i, S.wei_121 (a i) = n746359 S.wei_121 a)
    (d : S.Dir) :
    S.w d (a 2 ^ 4 - a 3 ^ 4) ≤ S.w d (a 0 ^ 4 - a 1 ^ 4) := by
  have h_lt_1297 : S.wei_121 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have log_height_le_of_size_bound : ∀ i, S.w d (2 * a i ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4) := fun i => by
    refine directional_valuation_lt_1 S ?_ d
    rw [map_mul, map_pow, szp_100, hP]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ lie_103)) h_lt_1297
  have hs1 : S.w d (a 0 ^ 4 + a 1 ^ 4) = S.w d (a 0 ^ 4 - a 1 ^ 4) := by
    rw [show a 0 ^ 4 + a 1 ^ 4 = (a 0 ^ 4 - a 1 ^ 4) + 2 * a 1 ^ 4 by ring,
      Valuation.map_add_eq_of_lt_left _ (log_height_le_of_size_bound 1)]
  by_contra hlt
  rw [not_le] at hlt
  have h_le_7763 : S.w d (a 2 ^ 4 + a 3 ^ 4) = S.w d (a 2 ^ 4 - a 3 ^ 4) := by
    rw [show a 2 ^ 4 + a 3 ^ 4 = (a 2 ^ 4 - a 3 ^ 4) + 2 * a 3 ^ 4 by ring,
      Valuation.map_add_eq_of_lt_left _ (lt_trans (log_height_le_of_size_bound 3) hlt)]
  have prod : S.w d (a 2 ^ 4 - a 3 ^ 4) * S.w d (a 2 ^ 4 + a 3 ^ 4) =
      S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 + a 1 ^ 4) := by
    rw [← map_mul, ← map_mul]
    congr 1
    linear_combination (-1 : F) * heq
  rw [hs1, h_le_7763, ← sq, ← sq] at prod
  exact absurd prod (ne_of_gt (pow_lt_pow_left₀ hlt zero_le (by norm_num)))

theorem generic_height_nonzero_estimate (lattice_period_condition_holds : Bou_100) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (hs : Com_101 D a) (lie_103 : n746359 S.wei_121 a ≠ 0) (adj_101 : f670928 D S.wei_121 a ≠ 0)
    (h1 : S.wei_121 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.wei_121 a ^ 4 ∧ S.wei_121 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4 ∧
      S.wei_121 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4)
    (e : F) (he : S.wei_121 e * n746359 S.wei_121 a ^ 8 = f670928 D S.wei_121 a ∧ ∀ i j, i ≠ j → S.wei_121 (a i) = n746359 S.wei_121 a →
      S.wei_121 (a j) = n746359 S.wei_121 a → S.wei_121 (a i ^ 8 + a j ^ 8) = n746359 S.wei_121 a ^ 8 ∧
        S.wei_121 (exi_101 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.wei_121 a)
    (d : S.Dir) (s : Bool) (szp_100 : ∀ i, S.wei_121 (a i) = n746359 S.wei_121 a)
    (htop : ∀ i, S.w d (a i) = n746359 (S.w d) a)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < n746359 (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4) (b : Fin 4 → F)
    (hb : b = exi_103 a (algebraMap K F z) (0, s))
    (hnn : o153732 D (S.w d) b < f670928 D (S.w d) b)
    (hmi : S.w d (m768693 D (S.δ d) b 0) =
      S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4) * n746359 (S.w d) a ^ 3)
    (hQb : S.w d (b 2 ^ 4 - b 3 ^ 4) ≤ S.w d (a 0 ^ 4 - a 1 ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤
      S.w d (valuation_center_1 D (S.δ d) b) := by
  have eva_108 := hs.ne
  have heq := hs.eq
  have hN : n746359 (S.w d) a ≠ 0 := by rw [← htop 0]; simpa using eva_108 0
  have polynomial_relations : 0 < n746359 (S.w d) a ^ 4 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h_le_3292 : ∀ i, S.w d (b i) = n746359 (S.w d) a := by
    intro i
    rw [hb]
    cases s <;> fin_cases i <;> simp [exi_103, max_101, pro_100, exi_116, htop]
  have h_loc_10946 : ∀ i, S.wei_121 (b i) = n746359 S.wei_121 a := by
    intro i
    rw [hb]
    cases s <;> fin_cases i <;> simp [exi_103, max_101, pro_100, exi_116, szp_100]
  have analytic_polynomial_condition_of_special_linear : ∀ i, b i ≠ 0 := by
    intro i
    rw [hb]
    cases s <;> fin_cases i <;> simp [exi_103, max_101, pro_100, exi_116, eva_108]
  have h_lt_1297 : S.wei_121 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have h_ne_zero_1265 := coordinate_weight_identity D S.wei_121 a z hz (0, s)
  rw [← hb] at h_ne_zero_1265
  have he0 : e ≠ 0 := by
    rintro rfl
    apply adj_101
    rw [← he.1, map_zero, zero_mul]
  have hP0 : a 0 ^ 4 - a 1 ^ 4 ≠ 0 := fun h => pow_ne_zero 4 lie_103 (by rw [← h1.1, h, map_zero])
  have hlo_118 : a 0 ^ 4 - a 2 ^ 4 ≠ 0 := fun h => pow_ne_zero 4 lie_103 (by rw [← h1.2.1, h, map_zero])
  have hT : S.wei_121 (e * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4)) = f670928 D S.wei_121 a := by
    rw [map_mul, map_mul, h1.1, h1.2.1, ← he.1, mul_assoc, ← pow_add]
  have h_ne_zero_248 : ∀ i, D (b i / b 3) = exi_101 D b 3 i / b 3 ^ 2 := fun i => by
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    unfold exi_101
    field_simp
  have h_loc_1476 : ∀ i, S.w d (2 * D (b i / b 3)) <
      S.w d (e * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4)) := fun i => by
    refine directional_valuation_lt_1 S ?_ d
    rw [hT, map_mul, h_ne_zero_248, map_div₀, map_pow, h_loc_10946]
    have hle : S.wei_121 (exi_101 D b 3 i) / n746359 S.wei_121 a ^ 2 ≤ f670928 D S.wei_121 a := by
      rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ lie_103)), ← h_ne_zero_1265.2, ← h_ne_zero_1265.1]
      unfold f670928
      rw [div_mul_cancel₀ _ (pow_ne_zero _ (by rw [h_ne_zero_1265.1]; exact lie_103))]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D b q.1 q.2))
        (Finset.mem_univ (3, i))
    calc S.wei_121 2 * (S.wei_121 (exi_101 D b 3 i) / n746359 S.wei_121 a ^ 2) ≤ S.wei_121 2 * f670928 D S.wei_121 a :=
          mul_le_mul' le_rfl hle
      _ < f670928 D S.wei_121 a := mul_lt_of_lt_one_left (zero_lt_iff.mpr adj_101) h_lt_1297
  have h_loc_17854 : S.w d (D (b 1 / b 3)) = S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    have h_loc_21293 := maximal_coordinate_estimate S a e _ d 1 3 eva_108 htop
      (directional_valuation_of_equal_values S a e he 1 3 (by decide) (szp_100 1) (szp_100 3) d)
      (valuation_fourth_power_sub S a hs.eq lie_103 h1.2.1 1 3 (Or.inr ⟨rfl, rfl⟩) d)
    have e1 : S.w d (exi_101 D b 3 1) = S.w d (exi_101 D a 1 3) := by
      rw [hb]
      cases s
      · simp only [exi_103, max_101, pro_100]
        simp only [Bool.false_eq_true, if_false, Matrix.cons_val_zero]
        rw [minor_skew_symmetry, Valuation.map_neg]
      · simp only [exi_103, max_101, pro_100, exi_116, if_true]
        simp [exi_101]
    rw [h_ne_zero_248, map_div₀, map_pow, h_le_3292, e1, h_loc_21293, mul_div_assoc, div_self (pow_ne_zero _ hN),
      mul_one]
  have h_loc_3163 : S.w d ((b 2 / b 3) ^ 4 - 1) * n746359 (S.w d) a ^ 4 = S.w d (b 2 ^ 4 - b 3 ^ 4) := by
    rw [← h_le_3292 3, ← map_pow, ← map_mul]
    congr 1
    have h3 := analytic_polynomial_condition_of_special_linear 3
    field_simp
  have hpos : 0 < S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    simp only [← map_mul]
    exact zero_lt_iff.mpr (by simpa using mul_ne_zero (mul_ne_zero he0 hP0) hlo_118)
  have hQ : S.w d (((b 2 / b 3) ^ 4 - 1) * D (b 1 / b 3)) <
      S.w d (e * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4)) := by
    rw [map_mul, h_loc_17854, ← mul_lt_mul_iff_of_pos_right polynomial_relations]
    calc S.w d ((b 2 / b 3) ^ 4 - 1) * (S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2) *
          n746359 (S.w d) a ^ 4
        = S.w d (b 2 ^ 4 - b 3 ^ 4) * (S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2) := by
          rw [← h_loc_3163]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ S.w d (a 0 ^ 4 - a 1 ^ 4) * (S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2) :=
          mul_le_mul' hQb le_rfl
      _ = (S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4)) *
            S.w d (a 0 ^ 4 - a 2 ^ 4) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < (S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4)) *
            n746359 (S.w d) a ^ 4 := mul_lt_mul_of_pos_left hon.2 hpos
      _ = S.w d (e * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4)) * n746359 (S.w d) a ^ 4 := by
          simp only [map_mul]
  have finsupp_identity : S.w d ((b 2 / b 3) ^ 4 - 1) < 1 := by
    rw [← mul_lt_mul_iff_of_pos_right polynomial_relations, h_loc_3163, one_mul]
    exact lt_of_le_of_lt hQb hon.1
  have h_loc_3471 : S.w d ((b 2 / b 3) ^ 7 * m768693 D (S.δ d) b 0 / b 3 ^ 3) =
      S.w d (e * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4)) := by
    have hB : S.w d (b 2 / b 3) = 1 := by rw [map_div₀, h_le_3292, h_le_3292, div_self hN]
    rw [map_div₀, map_mul, map_pow, hB, one_pow, one_mul, hmi, map_pow, h_le_3292 3, mul_div_assoc,
      div_self (pow_ne_zero _ hN), mul_one]
    simp only [map_mul]
  exact fourth_difference_coordinate_bound D S a z hz hs lie_103 h1 e he d s szp_100 htop b hb hnn hmi
    (directional_equal_scale_estimate lattice_period_condition_holds D S d b _ _ h_le_3292 analytic_polynomial_condition_of_special_linear h_loc_3471 (h_loc_1476 1) (h_loc_1476 2) hQ finsupp_identity)

theorem minor_change_of_delta {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ δ' : F → F) (φ : F) (c : Fin 4 → F) :
    m768693 D δ' c 0 - m768693 D δ c 0 = 4 * ((δ' (c 1) - δ (c 1) - φ * D (c 1)) * exi_101 D c 2 3 -
      (δ' (c 2) - δ (c 2) - φ * D (c 2)) * exi_101 D c 1 3 +
      (δ' (c 3) - δ (c 3) - φ * D (c 3)) * exi_101 D c 1 2) := by
  have spe_100 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
  unfold m768693 row_100 exi_101
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Function.comp_apply]
  simp only [Fin.succAbove_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, spe_100,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  ring

theorem directional_tuple_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (c : Fin 4 → F) (e g : F) (is_compatible_lie_extension h_loc_23542 : Γ)
    (lie_103 : is_compatible_lie_extension ≠ 0) (h_lt_475 : h_loc_23542 ≠ 0) (hle_103 : ∀ i, S.wei_121 (c i) = is_compatible_lie_extension) (hc0 : ∀ i, c i ≠ 0)
    (hP : S.wei_121 (c 0 ^ 4 - c 1 ^ 4) = is_compatible_lie_extension ^ 4) (hR : S.wei_121 (c 0 ^ 4 - c 2 ^ 4) = is_compatible_lie_extension ^ 4)
    (mat_106 : ∀ i j, S.wei_121 (exi_101 D c i j) ≤ h_loc_23542 * is_compatible_lie_extension ^ 2)
    (he0 : S.wei_121 e * is_compatible_lie_extension ^ 8 = h_loc_23542)
    (h_arg_2787 : S.wei_121 (exi_101 D c 1 3 / (c 1 * c 3) - e * (c 1 ^ 8 + c 3 ^ 8)) < h_loc_23542)
    (h_loc_9518 : S.wei_121 (m768693 D S.δ0 c 0 * (c 0 ^ 4 - c 2 ^ 4) - (c 0 ^ 4 - c 1 ^ 4) * (c 2 * exi_101 D c 1 3)) <
      h_loc_23542 * is_compatible_lie_extension ^ 7)
    (hg : c 1 ^ 8 + c 3 ^ 8 - (c 0 ^ 4 - c 2 ^ 4) ^ 2 = 2 * g) (h_loc_11898 : S.wei_121 g ≤ is_compatible_lie_extension ^ 8)
    (d : S.Dir) :
    S.w d (m768693 D (S.δ d) c 0 * (c 0 ^ 4 - c 2 ^ 4)) =
      S.w d (e * (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) ^ 2 * (c 1 * c 2 * c 3)) := by
  have h_lt_1297 : S.wei_121 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hpos : 0 < h_loc_23542 * is_compatible_lie_extension ^ 7 := zero_lt_iff.mpr (mul_ne_zero h_lt_475 (pow_ne_zero _ lie_103))
  have h_lt_16 : 0 < is_compatible_lie_extension := zero_lt_iff.mpr lie_103
  obtain ⟨φ, hφ⟩ := S.compat d
  have hη : ∀ i, S.wei_121 (S.δ d (c i) - S.δ0 (c i) - φ * D (c i)) ≤ S.wei_121 2 * is_compatible_lie_extension := fun i => by
    rw [← hle_103 i]; exact hφ (c i)
  have mem_base_of_mem_dvr_localizations : S.wei_121 ((m768693 D (S.δ d) c 0 - m768693 D S.δ0 c 0) * (c 0 ^ 4 - c 2 ^ 4)) < h_loc_23542 * is_compatible_lie_extension ^ 7 := by
    rw [minor_change_of_delta, map_mul, map_mul, hR]
    have h_loc_5629 : ∀ i j k, S.wei_121 ((S.δ d (c i) - S.δ0 (c i) - φ * D (c i)) * exi_101 D c j k) ≤
        S.wei_121 2 * is_compatible_lie_extension * (h_loc_23542 * is_compatible_lie_extension ^ 2) := fun i j k => by
      rw [map_mul]; exact mul_le_mul' (hη i) (mat_106 j k)
    have hsum := Valuation.map_add_le S.wei_121 (Valuation.map_sub_le S.wei_121 (h_loc_5629 1 2 3) (h_loc_5629 2 1 3))
      (h_loc_5629 3 1 2)
    have h4 : S.wei_121 4 ≤ 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact mul_le_one' h_lt_1297.le h_lt_1297.le
    calc S.wei_121 4 * S.wei_121 ((S.δ d (c 1) - S.δ0 (c 1) - φ * D (c 1)) * exi_101 D c 2 3 -
          (S.δ d (c 2) - S.δ0 (c 2) - φ * D (c 2)) * exi_101 D c 1 3 +
          (S.δ d (c 3) - S.δ0 (c 3) - φ * D (c 3)) * exi_101 D c 1 2) * is_compatible_lie_extension ^ 4
        ≤ 1 * (S.wei_121 2 * is_compatible_lie_extension * (h_loc_23542 * is_compatible_lie_extension ^ 2)) * is_compatible_lie_extension ^ 4 := mul_le_mul' (mul_le_mul' h4 hsum) le_rfl
      _ = S.wei_121 2 * (h_loc_23542 * is_compatible_lie_extension ^ 7) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < h_loc_23542 * is_compatible_lie_extension ^ 7 := mul_lt_of_lt_one_left hpos h_lt_1297
  have height_affine_pair_le : S.wei_121 ((c 0 ^ 4 - c 1 ^ 4) * c 2 * (c 1 * c 3) *
      (exi_101 D c 1 3 / (c 1 * c 3) - e * (c 1 ^ 8 + c 3 ^ 8))) < h_loc_23542 * is_compatible_lie_extension ^ 7 := by
    rw [map_mul, map_mul, map_mul, map_mul, hP, hle_103, hle_103, hle_103]
    calc is_compatible_lie_extension ^ 4 * is_compatible_lie_extension * (is_compatible_lie_extension * is_compatible_lie_extension) * S.wei_121 (exi_101 D c 1 3 / (c 1 * c 3) - e * (c 1 ^ 8 + c 3 ^ 8))
        < is_compatible_lie_extension ^ 4 * is_compatible_lie_extension * (is_compatible_lie_extension * is_compatible_lie_extension) * h_loc_23542 :=
          mul_lt_mul_of_pos_left h_arg_2787 (by
            exact zero_lt_iff.mpr (by simp [lie_103]))
      _ = h_loc_23542 * is_compatible_lie_extension ^ 7 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have analytic_estimate_of_local_bounds : S.wei_121 ((c 0 ^ 4 - c 1 ^ 4) * (c 1 * c 2 * c 3) * e * (2 * g)) < h_loc_23542 * is_compatible_lie_extension ^ 7 := by
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, hP, hle_103, hle_103, hle_103]
    calc is_compatible_lie_extension ^ 4 * (is_compatible_lie_extension * is_compatible_lie_extension * is_compatible_lie_extension) * S.wei_121 e * (S.wei_121 2 * S.wei_121 g)
        ≤ is_compatible_lie_extension ^ 4 * (is_compatible_lie_extension * is_compatible_lie_extension * is_compatible_lie_extension) * S.wei_121 e * (S.wei_121 2 * is_compatible_lie_extension ^ 8) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl h_loc_11898)
      _ = S.wei_121 2 * ((S.wei_121 e * is_compatible_lie_extension ^ 8) * is_compatible_lie_extension ^ 7) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < h_loc_23542 * is_compatible_lie_extension ^ 7 := by rw [he0]; exact mul_lt_of_lt_one_left hpos h_lt_1297
  have hsplit : m768693 D (S.δ d) c 0 * (c 0 ^ 4 - c 2 ^ 4) -
      e * (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) ^ 2 * (c 1 * c 2 * c 3) =
      (m768693 D (S.δ d) c 0 - m768693 D S.δ0 c 0) * (c 0 ^ 4 - c 2 ^ 4) +
      (m768693 D S.δ0 c 0 * (c 0 ^ 4 - c 2 ^ 4) - (c 0 ^ 4 - c 1 ^ 4) * (c 2 * exi_101 D c 1 3)) +
      (c 0 ^ 4 - c 1 ^ 4) * c 2 * (c 1 * c 3) *
        (exi_101 D c 1 3 / (c 1 * c 3) - e * (c 1 ^ 8 + c 3 ^ 8)) +
      (c 0 ^ 4 - c 1 ^ 4) * (c 1 * c 2 * c 3) * e * (2 * g) := by
    rw [← hg]
    have h1 := hc0 1
    have h3 := hc0 3
    field_simp
    ring
  have hT : S.wei_121 (e * (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) ^ 2 * (c 1 * c 2 * c 3)) =
      h_loc_23542 * is_compatible_lie_extension ^ 7 := by
    rw [map_mul, map_mul, map_mul, map_pow, hP, hR, map_mul, map_mul, hle_103, hle_103, hle_103, ← he0]
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  refine directional_valuation_eq_of_sub_lt S ?_ d
  rw [hsplit, hT]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _)
    (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt mem_base_of_mem_dvr_localizations h_loc_9518)) height_affine_pair_le)) analytic_estimate_of_local_bounds)

theorem fourth_difference_first_pair_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (lie_103 : n746359 S.wei_121 a ≠ 0)
    (hP : S.wei_121 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.wei_121 a ^ 4) (szp_100 : ∀ i, S.wei_121 (a i) = n746359 S.wei_121 a)
    (d : S.Dir) :
    S.w d (a 2 ^ 4 - a 3 ^ 4) = S.w d (a 0 ^ 4 - a 1 ^ 4) := by
  refine le_antisymm (base_quartic_difference_bound S a heq lie_103 hP szp_100 d) ?_
  have h_lt_1297 : S.wei_121 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have log_height_le_of_size_bound : ∀ i, S.w d (2 * a i ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4) := fun i => by
    refine directional_valuation_lt_1 S ?_ d
    rw [map_mul, map_pow, szp_100, hP]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ lie_103)) h_lt_1297
  have hs1 : S.w d (a 0 ^ 4 + a 1 ^ 4) = S.w d (a 0 ^ 4 - a 1 ^ 4) := by
    rw [show a 0 ^ 4 + a 1 ^ 4 = (a 0 ^ 4 - a 1 ^ 4) + 2 * a 1 ^ 4 by ring,
      Valuation.map_add_eq_of_lt_left _ (log_height_le_of_size_bound 1)]
  by_contra hlt
  rw [not_le] at hlt
  have h_le_7763 : S.w d (a 2 ^ 4 + a 3 ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4) := by
    rw [show a 2 ^ 4 + a 3 ^ 4 = (a 2 ^ 4 - a 3 ^ 4) + 2 * a 3 ^ 4 by ring]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hlt (log_height_le_of_size_bound 3))
  have prod : S.w d (a 2 ^ 4 - a 3 ^ 4) * S.w d (a 2 ^ 4 + a 3 ^ 4) =
      S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 + a 1 ^ 4) := by
    rw [← map_mul, ← map_mul]
    congr 1
    linear_combination (-1 : F) * heq
  rw [hs1] at prod
  exact absurd prod (ne_of_lt (Decidable.mul_lt_mul'' hlt h_le_7763 zero_le zero_le))

theorem fourth_difference_first_pair_max {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (lie_103 : n746359 S.wei_121 a ≠ 0)
    (hP : S.wei_121 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.wei_121 a ^ 4) (szp_100 : ∀ i, S.wei_121 (a i) = n746359 S.wei_121 a) :
    S.wei_121 (a 2 ^ 4 - a 3 ^ 4) = n746359 S.wei_121 a ^ 4 := by
  have h_lt_1297 : S.wei_121 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hle : ∀ x y : Fin 4, ∀ t : F, t = 1 ∨ t = -1 →
      S.wei_121 (a x ^ 4 + t * a y ^ 4) ≤ n746359 S.wei_121 a ^ 4 :=
    fun x y t ht => by
      refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
      · rw [map_pow, szp_100]
      · rcases ht with rfl | rfl <;> simp [szp_100]
  have hs1 : S.wei_121 (a 0 ^ 4 + a 1 ^ 4) = n746359 S.wei_121 a ^ 4 := by
    rw [show a 0 ^ 4 + a 1 ^ 4 = (a 0 ^ 4 - a 1 ^ 4) + 2 * a 1 ^ 4 by ring,
      Valuation.map_add_eq_of_lt_left _ (by
        rw [map_mul, map_pow, szp_100, hP]
        exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ lie_103)) h_lt_1297), hP]
  have hQ := hle 2 3 (-1) (Or.inr rfl)
  have hS := hle 2 3 1 (Or.inl rfl)
  simp only [neg_one_mul, ← sub_eq_add_neg, one_mul] at hQ hS
  refine le_antisymm hQ ?_
  by_contra hlt
  rw [not_le] at hlt
  have prod : S.wei_121 (a 2 ^ 4 - a 3 ^ 4) * S.wei_121 (a 2 ^ 4 + a 3 ^ 4) =
      S.wei_121 (a 0 ^ 4 - a 1 ^ 4) * S.wei_121 (a 0 ^ 4 + a 1 ^ 4) := by
    rw [← map_mul, ← map_mul]
    congr 1
    linear_combination (-1 : F) * heq
  rw [hP, hs1] at prod
  have : S.wei_121 (a 2 ^ 4 - a 3 ^ 4) * S.wei_121 (a 2 ^ 4 + a 3 ^ 4) < n746359 S.wei_121 a ^ 4 * n746359 S.wei_121 a ^ 4 :=
    lt_of_le_of_lt (mul_le_mul' le_rfl hS)
      (mul_lt_mul_of_pos_right hlt (zero_lt_iff.mpr (pow_ne_zero _ lie_103)))
  exact absurd prod (ne_of_lt this)

theorem directional_bound_of_correspondence_34 (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : LatticeSpanningWitness D S.wei_121 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.wei_121 a ^ 4)
    (hO : ¬ ∀ i j, S.wei_121 (a i - a j) < n746359 S.wei_121 a)
    (h_loc_7251 : ∀ i j, i ≠ j → max (S.wei_121 (a i)) (S.wei_121 (a j)) = n746359 S.wei_121 a)
    (hX : X = f670928 D S.wei_121 a ^ 2) (hjm : wei_130 D S.wei_121 S.δ0 a ≤ f670928 D S.wei_121 a)
    (h_loc_6260 : ∀ k, val_173 D S.wei_121 S.δ0 (tra_100 k a) ≤ S.wei_121 2 * f670928 D S.wei_121 a ^ 2)
    (h1 : S.wei_121 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.wei_121 a ^ 4 ∧ S.wei_121 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4 ∧
      S.wei_121 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4)
    (e : F) (he : S.wei_121 e * n746359 S.wei_121 a ^ 8 = f670928 D S.wei_121 a ∧ ∀ i j, i ≠ j → S.wei_121 (a i) = n746359 S.wei_121 a →
      S.wei_121 (a j) = n746359 S.wei_121 a → S.wei_121 (a i ^ 8 + a j ^ 8) = n746359 S.wei_121 a ^ 8 ∧
        S.wei_121 (exi_101 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.wei_121 a)
    (d : S.Dir)
    (s : Bool)
    (hr : measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (0, s)))
    (hc : ¬ e721402 (S.w d) (exi_103 a (algebraMap K F z) (0, s)) < 1)
    (int_109 : distinguished_value_1 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (0, s)) ≤ X ^ 2)
    (h_loc_20193 : valuation_threshold D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (0, s)) ≤ S.w d 2 * X)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < n746359 (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have eva_108 := hs.ne
  have htop := valuation_coordinates_eq_height (S.w d) a hs.eq hon.1 hon.2.1
  have szp_100 := base_coordinates_eq_height S a eva_108 d htop
  have lie_103 : n746359 S.wei_121 a ≠ 0 := by rw [← szp_100 0]; simpa using eva_108 0
  have hem : 1 ≤ e721402 (S.w d) (exi_103 a (algebraMap K F z) (0, s)) := not_lt.mp hc
  have hR := hr
  unfold measure_regular_on at hR
  rw [if_neg hc] at hR
  have hnb : o097893 (S.w d) (exi_103 a (algebraMap K F z) (0, s)) <
      e721402 (S.w d) (exi_103 a (algebraMap K F z) (0, s)) ^ 8 :=
    lt_of_lt_of_le hR.2.1 (one_le_pow₀ hem)
  have hZ' := int_109
  unfold distinguished_value_1 at hZ'
  rw [if_pos hnb] at hZ'
  have hnx : o153732 D (S.w d) (exi_103 a (algebraMap K F z) (0, s)) *
      f670928 D (S.w d) (exi_103 a (algebraMap K F z) (0, s)) ≤ X :=
    le_of_pow_le_pow_left₀ two_ne_zero zero_le
      (le_trans (by rw [mul_pow]; exact le_trans (le_max_left _ _) (le_max_left _ _)) hZ')
  have h_loc_9086 : S.w d (valuation_center_1 D (S.δ d) (exi_103 a (algebraMap K F z) (0, s))) ≤ X :=
    le_of_pow_le_pow_left₀ two_ne_zero zero_le (le_trans (le_max_right _ _) hZ')
  refine ⟨base_fourth_difference_estimate S a z hz X hs lie_103 h1 e he d s szp_100 htop hnx, ?_⟩
  have adj_101 : f670928 D S.wei_121 a ≠ 0 := fun h => ht.1.1 (by rw [hX, h]; exact zero_pow two_ne_zero)
  refine le_trans (generic_height_nonzero_estimate lattice_period_condition_holds D S a z hz hs lie_103 adj_101 h1 e he d s szp_100 htop
    ⟨hon.1, hon.2.1⟩ _ rfl hR.2.2.1 ?_ ?_) h_loc_9086
  · have h_loc_9518 := ValuationRestriction_6.directional_quadruple_bound lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht ho hA hB hO
      h_loc_7251 hX hjm h_loc_6260 szp_100
    have hN : n746359 (S.w d) a ≠ 0 := by rw [← htop 0]; simpa using eva_108 0
    have h_ne_zero_1265 := coordinate_weight_identity D S.wei_121 a z hz (0, s)
    have mat_106 : ∀ i j, S.wei_121 (exi_101 D (exi_103 a (algebraMap K F z) (0, s)) i j) ≤
        f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 2 := fun i j => by
      rw [← h_ne_zero_1265.2, ← h_ne_zero_1265.1]
      unfold f670928
      rw [div_mul_cancel₀ _ (pow_ne_zero _ (by rw [h_ne_zero_1265.1]; exact lie_103))]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 =>
        S.wei_121 (exi_101 D (exi_103 a (algebraMap K F z) (0, s)) q.1 q.2)) (Finset.mem_univ (i, j))
    have h_lt_475 : f670928 D S.wei_121 a ≠ 0 := fun h => ht.1.1 (by rw [hX, h]; exact zero_pow two_ne_zero)
    have h_loc_11898 : S.wei_121 (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) ≤ n746359 S.wei_121 a ^ 8 := by
      refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_sub _ _ _)
        (max_le ?_ ?_)) ?_)
      · rw [map_pow, szp_100]
      · rw [map_pow, szp_100]
      · rw [map_mul, map_pow, map_pow, szp_100, szp_100, ← pow_add]
    have h_loc_13445 : S.w d (a 0 ^ 4 - a 2 ^ 4) ≠ 0 := by
      intro h0
      have h_loc_23187 : a 0 ^ 4 - a 2 ^ 4 = 0 := by simpa using h0
      apply pow_ne_zero 4 lie_103
      rw [← h1.2.1, h_loc_23187, map_zero]
    cases s
    · have hk : tra_100 0 a = exi_103 a (algebraMap K F z) (0, false) := by
        funext i; fin_cases i <;> simp [tra_100, exi_103, max_101, pro_100]
      have hm := directional_tuple_estimate S (exi_103 a (algebraMap K F z) (0, false)) e
        (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) (n746359 S.wei_121 a) (f670928 D S.wei_121 a) lie_103 h_lt_475
        (fun i => by fin_cases i <;> simp [exi_103, max_101, pro_100, szp_100])
        (fun i => by fin_cases i <;> simp [exi_103, max_101, pro_100, eva_108])
        (by simpa [exi_103, max_101, pro_100] using h1.1) (by simpa [exi_103, max_101, pro_100] using h1.2.1) mat_106 he.1
        (by simpa [exi_103, max_101, pro_100] using (he.2 1 3 (by decide) (szp_100 1) (szp_100 3)).2)
        (by rw [← hk]; exact ((h_loc_9518 0).2))
        (by simp only [exi_103, max_101, pro_100]; simp; linear_combination hs.eq) h_loc_11898 d
      have e0 : exi_103 a (algebraMap K F z) (0, false) 0 = a 0 := by simp [exi_103, max_101, pro_100]
      have e1 : exi_103 a (algebraMap K F z) (0, false) 1 = a 1 := by simp [exi_103, max_101, pro_100]
      have e2 : exi_103 a (algebraMap K F z) (0, false) 2 = a 2 := by simp [exi_103, max_101, pro_100]
      have spe_100 : exi_103 a (algebraMap K F z) (0, false) 3 = a 3 := by simp [exi_103, max_101, pro_100]
      rw [e0, e1, e2, spe_100] at hm
      rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_mul, map_mul, htop, htop, htop] at hm
      apply mul_right_cancel₀ h_loc_13445
      rw [hm]
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · have hk : tra_100 2 a = exi_103 a (algebraMap K F z) (0, true) := by
        funext i; fin_cases i <;> simp [tra_100, exi_103, max_101, pro_100, exi_116]
      have hm := directional_tuple_estimate S (exi_103 a (algebraMap K F z) (0, true)) e
        (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) (n746359 S.wei_121 a) (f670928 D S.wei_121 a) lie_103 h_lt_475
        (fun i => by fin_cases i <;> simp [exi_103, max_101, pro_100, exi_116, szp_100])
        (fun i => by fin_cases i <;> simp [exi_103, max_101, pro_100, exi_116, eva_108])
        (by simpa [exi_103, max_101, pro_100, exi_116] using
          fourth_difference_first_pair_max S a hs.eq lie_103 h1.1 szp_100)
        (by
          have : S.wei_121 (a 2 ^ 4 - a 0 ^ 4) = n746359 S.wei_121 a ^ 4 := by
            rw [← Valuation.map_neg, neg_sub]; exact h1.2.1
          simpa [exi_103, max_101, pro_100, exi_116] using this) mat_106 he.1
        (by simpa [exi_103, max_101, pro_100, exi_116, exi_101] using (he.2 3 1 (by decide) (szp_100 3) (szp_100 1)).2)
        (by rw [← hk]; exact ((h_loc_9518 2).2))
        (by simp [exi_103, max_101, pro_100, exi_116]; linear_combination hs.eq) h_loc_11898 d
      have h_loc_13041 := fourth_difference_first_pair_bound S a hs.eq lie_103 h1.1 szp_100 d
      have h_loc_21051 : S.w d (a 2 ^ 4 - a 0 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
        rw [← Valuation.map_neg, neg_sub]
      have e0 : exi_103 a (algebraMap K F z) (0, true) 0 = a 2 := by simp [exi_103, max_101, pro_100, exi_116]
      have e1 : exi_103 a (algebraMap K F z) (0, true) 1 = a 3 := by simp [exi_103, max_101, pro_100, exi_116]
      have e2 : exi_103 a (algebraMap K F z) (0, true) 2 = a 0 := by simp [exi_103, max_101, pro_100, exi_116]
      have spe_100 : exi_103 a (algebraMap K F z) (0, true) 3 = a 1 := by simp [exi_103, max_101, pro_100, exi_116]
      rw [e0, e1, e2, spe_100] at hm
      rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_mul, map_mul, htop, htop, htop, h_loc_13041,
        h_loc_21051] at hm
      apply mul_right_cancel₀ h_loc_13445
      rw [hm]
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · cases s
    · exact base_quartic_difference_bound S a hs.eq lie_103 h1.1 szp_100 d
    · simp [exi_103, max_101, pro_100, exi_116]

theorem fourth_power_difference_bounds {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hon : w (a 0 ^ 4 - a 1 ^ 4) < n746359 w a ^ 4 ∧ w (a 0 ^ 4 - a 2 ^ 4) < n746359 w a ^ 4 ∧
      w (a 1 ^ 4 - a 2 ^ 4) < n746359 w a ^ 4) :
    ∀ i, w (a i) = n746359 w a := by
  have hle : ∀ i, w (a i) ≤ n746359 w a := fun i =>
    Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ i)
  have h4 : ∀ i, w (a i) ^ 4 = n746359 w a ^ 4 → w (a i) = n746359 w a := fun i h =>
    le_antisymm (hle i) ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : 4 ≠ 0)).mp h.ge)
  have hp : ∀ i j, w (a i ^ 4 - a j ^ 4) < n746359 w a ^ 4 → w (a i) = n746359 w a →
      w (a j) = n746359 w a := by
    intro i j hd hi
    apply h4
    have h_le_4506 : w (a i ^ 4) = n746359 w a ^ 4 := by rw [map_pow, hi]
    have e : a j ^ 4 = a i ^ 4 - (a i ^ 4 - a j ^ 4) := by ring
    rw [← map_pow, e, Valuation.map_sub_eq_of_lt_left _ (by rw [h_le_4506]; exact hd), h_le_4506]
  have hlo_119 : ∀ i j, w (a i ^ 4 - a j ^ 4) < n746359 w a ^ 4 → w (a j ^ 4 - a i ^ 4) < n746359 w a ^ 4 :=
    fun i j h => by rwa [Valuation.map_sub_swap]
  have h_lt_193 : ∀ i, w (a i) < n746359 w a → w (a i ^ 8) < n746359 w a ^ 8 := fun i h => by
    rw [map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
  obtain ⟨hei_103, h_ne_143, h12⟩ := hon
  have h0 : w (a 0) = n746359 w a := by
    by_contra h0
    have analytic_at_of_local_condition := lt_of_le_of_ne (hle 0) h0
    have l1 := lt_of_le_of_ne (hle 1) fun h => h0 (hp 1 0 (hlo_119 0 1 hei_103) h)
    have exists_square_decomposition_of_quartic := lt_of_le_of_ne (hle 2) fun h => h0 (hp 2 0 (hlo_119 0 2 h_ne_143) h)
    have exi_119 : w (a 3) < n746359 w a := by
      refine lt_of_le_of_ne (hle 3) fun h3 => ?_
      have e : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8 := by linear_combination heq
      have hlt : w (a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8) < n746359 w a ^ 8 :=
        lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _)
          (max_lt (h_lt_193 1 l1) (h_lt_193 2 exists_square_decomposition_of_quartic))) (h_lt_193 0 analytic_at_of_local_condition))
      rw [← e, map_pow, h3] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun k => w (a k))
    have ht' : n746359 w a = w (a t) := ht
    have szp_100 : ∀ t, w (a t) < n746359 w a := by intro t; fin_cases t <;> assumption
    have hlt := szp_100 t
    rw [← ht'] at hlt
    exact lt_irrefl _ hlt
  have h1 := hp 0 1 hei_103 h0
  have h2 := hp 0 2 h_ne_143 h0
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · have hpos : 0 < n746359 w a ^ 4 := lt_of_le_of_lt zero_le hei_103
    have hP : w ((a 1 ^ 4 - a 0 ^ 4) * (a 1 ^ 4 + a 0 ^ 4)) < n746359 w a ^ 8 := by
      have hy : w (a 1 ^ 4 + a 0 ^ 4) ≤ n746359 w a ^ 4 :=
        le_trans (Valuation.map_add _ _ _)
          (max_le (by rw [map_pow]; exact pow_le_pow_left' (hle 1) 4)
          (by rw [map_pow]; exact pow_le_pow_left' (hle 0) 4))
      rw [map_mul, show 8 = 4 + 4 from rfl, pow_add]
      calc w (a 1 ^ 4 - a 0 ^ 4) * w (a 1 ^ 4 + a 0 ^ 4)
          ≤ w (a 1 ^ 4 - a 0 ^ 4) * n746359 w a ^ 4 := mul_le_mul' le_rfl hy
        _ < n746359 w a ^ 4 * n746359 w a ^ 4 := mul_lt_mul_of_pos_right (hlo_119 0 1 hei_103) hpos
    have h_loc_20446 : w (a 2 ^ 8) = n746359 w a ^ 8 := by rw [map_pow, h2]
    have e : a 3 ^ 8 = a 2 ^ 8 + (a 1 ^ 4 - a 0 ^ 4) * (a 1 ^ 4 + a 0 ^ 4) := by
      linear_combination heq
    have h_le_8507 : w (a 3) ^ 8 = n746359 w a ^ 8 := by
      rw [← map_pow, e, Valuation.map_add_eq_of_lt_left _ (by rw [h_loc_20446]; exact hP), h_loc_20446]
    exact le_antisymm (hle 3)
      ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : 8 ≠ 0)).mp h_le_8507.ge)

theorem differential_height_middle_twist {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (s : Bool) :
    o153732 D w (exi_103 a (algebraMap K F z) (1, s)) =
      max (w (exi_101 D a 0 2)) (w (exi_101 D a 1 3)) / n746359 w a ^ 2 := by
  have hA := (coordinate_weight_identity D w a z hz (1, s)).1
  unfold o153732
  rw [hA]
  cases s
  · rfl
  · exact congrArg (· / n746359 w a ^ 2) (max_comm _ _)

theorem base_height_attained_at_index {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (d : S.Dir)
    (htop : ∀ i, S.w d (a i) = n746359 (S.w d) a) : ∀ i, S.wei_121 (a i) = n746359 S.wei_121 a := by
  obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => S.wei_121 (a k))
  intro i
  have hle : S.wei_121 (a i) ≤ n746359 S.wei_121 a := Finset.le_sup (f := fun k => S.wei_121 (a k)) (Finset.mem_univ i)
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  have ht' : n746359 S.wei_121 a = S.wei_121 (a t) := ht
  rw [ht'] at hlt
  have h := directional_valuation_lt_1 S hlt d
  rw [htop i, htop t] at h
  exact lt_irrefl _ h

theorem regular_middle_twist_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (d : S.Dir)
    (s : Bool) (hr : measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (1, s)))
    (hc : ¬ e721402 (S.w d) (exi_103 a (algebraMap K F z) (1, s)) < 1)
    (int_109 : distinguished_value_1 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (1, s)) ≤ X ^ 2) :
    S.w d (valuation_center_1 D (S.δ d) (exi_103 a (algebraMap K F z) (1, s))) ≤ X := by
  unfold measure_regular_on at hr
  rw [if_neg hc] at hr
  have hnb : o097893 (S.w d) (exi_103 a (algebraMap K F z) (1, s)) <
      e721402 (S.w d) (exi_103 a (algebraMap K F z) (1, s)) ^ 8 :=
    lt_of_lt_of_le hr.2.1 (one_le_pow_of_one_le' (not_lt.mp hc) 8)
  have h2 : S.w d (valuation_center_1 D (S.δ d) (exi_103 a (algebraMap K F z) (1, s))) ^ 2 ≤ X ^ 2 := by
    refine le_trans ?_ int_109
    unfold distinguished_value_1
    rw [if_pos hnb]
    exact le_max_right _ _
  exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h2

theorem nonzero_height_directional_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hN : n746359 S.wei_121 a ≠ 0)
    (h_loc_7251 : ∀ i j, i ≠ j → max (S.wei_121 (a i)) (S.wei_121 (a j)) = n746359 S.wei_121 a)
    (h1 : S.wei_121 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.wei_121 a ^ 4 ∧ S.wei_121 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4 ∧
      S.wei_121 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4)
    (e : F) (he : S.wei_121 e * n746359 S.wei_121 a ^ 8 = f670928 D S.wei_121 a ∧ ∀ i j, i ≠ j → S.wei_121 (a i) = n746359 S.wei_121 a →
      S.wei_121 (a j) = n746359 S.wei_121 a → S.wei_121 (a i ^ 8 + a j ^ 8) = n746359 S.wei_121 a ^ 8 ∧
        S.wei_121 (exi_101 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.wei_121 a)
    (d : S.Dir) (s : Bool)
    (int_109 : distinguished_value_1 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (1, s)) ≤ X ^ 2)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < n746359 (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4 ∧ S.w d (a 1 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4)
    (tendsto_relative_weight_interpolation : S.w d (a 0 ^ 4 - a 2 ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4) →
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  obtain ⟨⟨i, j, hij, hi, hj⟩, ⟨k, l, exists_compatible_local_transform, hk, hl⟩, ⟨m, n, hmn, hm, hn⟩⟩ :=
    maximal_pair_condition S.wei_121 a h_loc_7251
  have h_ne_78 : i ≠ j := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have h_ne_18 : k ≠ l := by rcases exists_compatible_local_transform with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have h_ne_228 : m ≠ n := by rcases hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have htop := fourth_power_difference_bounds (S.w d) a heq hon
  have hL : ∀ u v, S.w d (exi_101 D a u v / (a u * a v)) = S.w d (exi_101 D a u v) * (n746359 (S.w d) a ^ 2)⁻¹ :=
    fun u v => by rw [map_div₀, map_mul, htop u, htop v, sq, div_eq_mul_inv]
  have h_loc_16413 : ∀ u v, S.w d (exi_101 D a u v / (a u * a v)) ≤ f670928 D (S.w d) a := fun u v => by
    rw [hL, f670928, div_eq_mul_inv]
    exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (exi_101 D a q.1 q.2))
      (Finset.mem_univ (u, v))) le_rfl
  set not_countable_image_ball := o153732 D (S.w d) (exi_103 a (algebraMap K F z) (1, s)) with hnc
  have analytic_bound_of_normalizer_reduction : S.w d (exi_101 D a k l / (a k * a l)) ≤ not_countable_image_ball := by
    rw [hL, hnc, differential_height_middle_twist D (S.w d) a z hz s, div_eq_mul_inv]
    refine mul_le_mul' ?_ le_rfl
    rcases exists_compatible_local_transform with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hZ' : (not_countable_image_ball * f670928 D (S.w d) a) ^ 2 ≤ X ^ 2 := by
    refine le_trans ?_ int_109
    rw [← (coordinate_weight_identity D (S.w d) a z hz (1, s)).2]
    unfold distinguished_value_1
    exact le_max_of_le_left (le_max_left _ _)
  obtain ⟨s1, s2⟩ := quadratic_valuation_comparison (S.w d) e _ _ _ _ _ _ _ _ _
    (directional_valuation_of_equal_values S a e he i j h_ne_78 hi hj d)
    (directional_valuation_of_equal_values S a e he k l h_ne_18 hk hl d)
    (directional_valuation_of_equal_values S a e he m n h_ne_228 hm hn d)
    (fourth_power_gap_estimate S a heq hN h1.1 i j hij d)
    (valuation_fourth_power_sub S a heq hN h1.2.1 k l exists_compatible_local_transform d)
    (fourth_power_difference_condition S a heq hN h1.2.2 m n hmn d)
  have sq_le : ∀ γ : Γ, γ ^ 2 ≤ X ^ 2 → γ ≤ X := fun γ h =>
    (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h
  refine ⟨?_, ?_⟩
  · by_cases hc : S.w d (a 0 ^ 4 - a 2 ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4)
    · exact tendsto_relative_weight_interpolation hc
    · replace hc := not_lt.mp hc
      have hA : S.w d (exi_101 D a i j / (a i * a j)) ≤ S.w d (exi_101 D a k l / (a k * a l)) := by
        rw [← directional_valuation_of_equal_values S a e he i j h_ne_78 hi hj d,
          ← directional_valuation_of_equal_values S a e he k l h_ne_18 hk hl d, map_mul, map_mul,
          fourth_power_gap_estimate S a heq hN h1.1 i j hij d,
          valuation_fourth_power_sub S a heq hN h1.2.1 k l exists_compatible_local_transform d]
        exact mul_le_mul' le_rfl (pow_le_pow_left' hc 2)
      apply sq_le
      rw [s1]
      calc S.w d (exi_101 D a i j / (a i * a j)) ^ 2 * S.w d (exi_101 D a k l / (a k * a l)) *
            S.w d (exi_101 D a m n / (a m * a n))
          ≤ f670928 D (S.w d) a * not_countable_image_ball * not_countable_image_ball * f670928 D (S.w d) a := by
            rw [sq]
            exact mul_le_mul' (mul_le_mul' (mul_le_mul' (h_loc_16413 i j) (hA.trans analytic_bound_of_normalizer_reduction)) analytic_bound_of_normalizer_reduction) (h_loc_16413 m n)
        _ = (not_countable_image_ball * f670928 D (S.w d) a) ^ 2 := by rw [sq]; ac_rfl
        _ ≤ X ^ 2 := hZ'
  · apply sq_le
    rw [s2]
    calc S.w d (exi_101 D a i j / (a i * a j)) * S.w d (exi_101 D a k l / (a k * a l)) ^ 2 *
          S.w d (exi_101 D a m n / (a m * a n))
        ≤ f670928 D (S.w d) a * (not_countable_image_ball * not_countable_image_ball) * f670928 D (S.w d) a := by
          rw [sq]
          exact mul_le_mul' (mul_le_mul' (h_loc_16413 i j) (mul_le_mul' analytic_bound_of_normalizer_reduction analytic_bound_of_normalizer_reduction)) (h_loc_16413 m n)
      _ = (not_countable_image_ball * f670928 D (S.w d) a) ^ 2 := by rw [sq]; ac_rfl
      _ ≤ X ^ 2 := hZ'


theorem delta_eighth_pow_error_le {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hA : WeightedFiberEstimate 2 w δ) (h2 : w 2 ≤ 1) (h : F) :
    w (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ w 2 * w h ^ 8 := by
  have m1 := hA.mul h h
  have dot_product_singleton_words := hA.mul (h ^ 2) (h ^ 2)
  have ad_cube_apply_eq_ad_apply := hA.mul (h ^ 4) (h ^ 4)
  have a1 : h ^ 4 * h ^ 4 = h ^ 8 := by ring
  have a2 : h ^ 2 * h ^ 2 = h ^ 4 := by ring
  have a3 : h * h = h ^ 2 := by ring
  rw [a1] at ad_cube_apply_eq_ad_apply
  rw [a2] at dot_product_singleton_words
  rw [a3] at m1
  simp only [Nat.cast_ofNat] at m1 dot_product_singleton_words ad_cube_apply_eq_ad_apply
  have e : δ (h ^ 8) - 8 * h ^ 7 * δ h = (δ (h ^ 8) - h ^ 4 * δ (h ^ 4) - h ^ 4 * δ (h ^ 4)) +
      2 * h ^ 4 * (δ (h ^ 4) - h ^ 2 * δ (h ^ 2) - h ^ 2 * δ (h ^ 2)) +
      2 * 2 * h ^ 6 * (δ (h ^ 2) - h * δ h - h * δ h) := by ring
  have h4 : w (2 * 2 : F) ≤ 1 := by rw [map_mul]; exact mul_le_one' h2 h2
  rw [e]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_
  · refine ad_cube_apply_eq_ad_apply.trans (le_of_eq ?_)
    simp only [map_pow, ← pow_add]
  · rw [map_mul, map_mul, map_pow]
    calc w 2 * w h ^ 4 * w (δ (h ^ 4) - h ^ 2 * δ (h ^ 2) - h ^ 2 * δ (h ^ 2))
        ≤ 1 * w h ^ 4 * (w 2 * (w (h ^ 2) * w (h ^ 2))) := mul_le_mul' (mul_le_mul' h2 le_rfl) dot_product_singleton_words
      _ = w 2 * w h ^ 8 := by
          simp only [map_pow, one_mul, ← pow_add]
          rw [mul_comm]; simp only [mul_assoc, ← pow_add]
  · rw [map_mul, map_mul, map_pow]
    calc w (2 * 2 : F) * w h ^ 6 * w (δ (h ^ 2) - h * δ h - h * δ h)
        ≤ 1 * w h ^ 6 * (w 2 * (w h * w h)) := mul_le_mul' (mul_le_mul' h4 le_rfl) m1
      _ = w 2 * w h ^ 8 := by
          rw [one_mul, ← sq, mul_comm, mul_assoc, ← pow_add]

theorem symbol_error_decomposition {F : Type} [Field F]
    (h_loc_5413 h_arg_12292 int_104 evaluation_hom_condition h_loc_6339 h_arg_11945 h_arg_5183 h_le_8336 h_arg_2020 h B E e1 e2 ρ : F) (hh : h ≠ 0) (hB : B ≠ 0) (hE : E ≠ 0)
    (h2 : (2 : F) ≠ 0) (r1 : h_arg_5183 = h ^ 8 * h_loc_6339 + E * h_arg_11945 + e1) (r2 : h_arg_11945 = 8 * h ^ 7 * h_arg_12292 + e2)
    (add_le_mul_add_div : h_loc_6339 = 2 * (4 * B ^ 7 * h_loc_5413 + (B ^ 4 - 1) + ρ)) (mul_pow_add_sq_le : h_le_8336 = 8 * B ^ 7 * int_104)
    (polynomial_comparison : h_arg_2020 = h ^ 8 * h_le_8336 + E * (8 * h ^ 7 * evaluation_hom_condition)) :
    h ^ 4 * E * (evaluation_hom_condition / h) * ((h_arg_5183 * evaluation_hom_condition - h_arg_12292 * h_arg_2020) / (h ^ 8 * E * h)) / 2 =
      h ^ 4 * (evaluation_hom_condition / h) * (B ^ 8 * (4 * ((h_loc_5413 * evaluation_hom_condition - h_arg_12292 * int_104) / (B * h))) +
        ((B ^ 4 - 1) * (evaluation_hom_condition / h) + ρ * (evaluation_hom_condition / h) + (E * e2 + e1) * (evaluation_hom_condition / h) / (2 * h ^ 8))) := by
  subst r1 r2 add_le_mul_add_div mul_pow_add_sq_le polynomial_comparison
  field_simp
  ring

theorem delta_eighth_sub_one_div_two {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : WeightedFiberEstimate 2 w δ) (h2 : w 2 < 1)
    (h_loc_7101 : (2 : F) ≠ 0)
    (hrel : ∀ B : F, w (B - 1) < 1 → w (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) ≤
      max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))))
    (b : Fin 4 → F) (hb1 : b 1 ≠ 0) (h_mem_2364 : b 3 ≠ 0) (hw : w (b 1) = w (b 3))
    (c : F) (h_le_1215 : c ^ 8 = 1) (hB : w (c * (b 0 / b 1) - 1) < 1)
    (hE : (c * (b 0 / b 1)) ^ 8 - 1 ≠ 0)
    (shifted_commutator_sandwich_eq_zero : w (((c * (b 0 / b 1)) ^ 4 - 1) * lam D b) <
      w (4 * symbol D δ (c * (b 0 / b 1)) (b 1 / b 3)))
    (mul_106 : w (2 * lam D b) < w (4 * symbol D δ (c * (b 0 / b 1)) (b 1 / b 3)))
    (ad_mul_vec_eq_inclusion_mul_ad_mul_projection : w (((c * (b 0 / b 1)) ^ 8 - 1) * lam D b) <
      w (4 * symbol D δ (c * (b 0 / b 1)) (b 1 / b 3))) :
    w (valuation_center_1 D δ b) = w (lam D b) * w (4 * symbol D δ (c * (b 0 / b 1)) (b 1 / b 3)) := by
  have hL : lam D b = D (b 1 / b 3) / (b 1 / b 3) := by
    unfold lam exi_101
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  have hbe : loc_100 b / b 3 ^ 8 = (b 1 / b 3) ^ 8 * ((c * (b 0 / b 1)) ^ 8 - 1) := by
    unfold loc_100
    rw [mul_pow, h_le_1215, one_mul]
    field_simp
  have h_loc_16179 : loc_100 b / (2 * b 1 ^ 4 * b 3 ^ 4) =
      (b 1 / b 3) ^ 4 * ((c * (b 0 / b 1)) ^ 8 - 1) / 2 := by
    unfold loc_100
    rw [mul_pow, h_le_1215, one_mul]
    field_simp
  have h_loc_7383 : w (b 1 / b 3) = 1 := by
    rw [map_div₀, hw, div_self (by simpa using h_mem_2364)]
  have log_height_linear_family : b 1 / b 3 ≠ 0 := div_ne_zero hb1 h_mem_2364
  have smo_100 : valuation_center_1 D δ b = loc_100 b / (2 * b 1 ^ 4 * b 3 ^ 4) * lam D b *
      symbol D δ (loc_100 b / b 3 ^ 8) (b 1 / b 3) := by
    unfold valuation_center_1; ring
  rw [smo_100, h_loc_16179, hbe, hL]
  rw [hL] at shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  generalize c * (b 0 / b 1) = B at *
  generalize b 1 / b 3 = h at *
  have hwB : w B = 1 := by
    have e : B = 1 + (B - 1) := by ring
    rw [e]; exact Valuation.map_one_add_of_lt _ hB
  have hB0 : B ≠ 0 := by intro h0; rw [h0, map_zero] at hwB; exact zero_ne_one hwB
  set E := B ^ 8 - 1 with h_loc_18443
  set L := D h / h with h_loc_21268
  set J := 4 * symbol D δ B h with h_loc_2352
  have hρ := hrel B hB
  have he1 := hA.mul (h ^ 8) E
  have intertwine_transformed_operator := delta_eighth_pow_error_le w δ hA h2.le h
  simp only [Nat.cast_ofNat] at he1
  have local_valuation_transfer_of_variable_family := symbol_error_decomposition (δ B) (δ h) (D B) (D h) (δ E) (δ (h ^ 8)) (δ (h ^ 8 * E))
    (D E) (D (h ^ 8 * E)) h B E (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))
    (δ (h ^ 8) - 8 * h ^ 7 * δ h) (δ E / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) log_height_linear_family hB0 hE h_loc_7101
    (by ring) (by ring) (by field_simp; ring)
    (by rw [h_loc_18443, map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero, sub_zero]
        simp only [nsmul_eq_mul, smul_eq_mul]; push_cast; ring)
    (by rw [Derivation.leibniz, Derivation.leibniz_pow]
        simp only [nsmul_eq_mul, smul_eq_mul]; push_cast; ring)
  have h_loc_3471 : h ^ 4 * E / 2 * L * symbol D δ (h ^ 8 * E) h =
      h ^ 4 * L * (B ^ 8 * J + (((B ^ 4 - 1) * L + (δ E / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) * L) +
        (E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) * L /
          (2 * h ^ 8))) := by
    rw [h_loc_21268, h_loc_2352]; unfold symbol
    rw [← local_valuation_transfer_of_variable_family]; ring
  rw [h_loc_3471]
  have exists_norm_reduction : w 2 ≠ 0 := by simpa using h_loc_7101
  have h_loc_16021 : w J ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le mul_106)
  have h_loc_21539 : w (B ^ 8 * J) = w J := by rw [map_mul, map_pow, hwB, one_pow, one_mul]
  have t2 : w ((δ E / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) * L) < w J := by
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_mul' hρ le_rfl) ?_
    have submodule_independence : w (B ^ 2 - 1) ≤ 1 :=
      Valuation.map_sub_le _ (by rw [map_pow, hwB, one_pow]) (by rw [map_one])
    have a1 : w (2 * (B ^ 2 - 1)) * w L < w J := by
      refine lt_of_le_of_lt ?_ mul_106
      rw [map_mul, map_mul]
      exact mul_le_mul' (by simpa using mul_le_mul' (le_refl (w 2)) submodule_independence) le_rfl
    have a2 : w 4 * w L < w J := by
      refine lt_of_le_of_lt ?_ mul_106
      rw [map_mul, show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact mul_le_mul' (by simpa using mul_le_mul' (le_refl (w 2)) h2.le) le_rfl
    have a3 : w (B ^ 8 - 1) * w L < w J := by rw [← map_mul]; exact ad_mul_vec_eq_inclusion_mul_ad_mul_projection
    rcases max_choice (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))) with hm | hm <;> rw [hm]
    · exact a1
    · rcases max_choice (w 4) (w (B ^ 8 - 1)) with hm' | hm' <;> rw [hm']
      · exact a2
      · exact a3
  have matrix_submodule_bound_combined : w ((E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) *
      L / (2 * h ^ 8)) < w J := by
    have e : (E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) *
        L / (2 * h ^ 8) = ((E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) +
          (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) / 2) * L * (h ^ 8)⁻¹ := by
      field_simp
    rw [e, map_mul, map_mul, map_inv₀, map_pow, h_loc_7383, one_pow, inv_one, mul_one]
    refine lt_of_le_of_lt (mul_le_mul' ?_ le_rfl) (show w E * w L < w J by rw [← map_mul]; exact ad_mul_vec_eq_inclusion_mul_ad_mul_projection)
    have H : w (E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8)))
        ≤ w 2 * w E := by
      refine Valuation.map_add_le _ ?_ ?_
      · rw [map_mul]
        calc w E * w (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ w E * (w 2 * w h ^ 8) := mul_le_mul' le_rfl intertwine_transformed_operator
          _ = w 2 * w E := by rw [h_loc_7383, one_pow, mul_one, mul_comm]
      · refine he1.trans (le_of_eq ?_)
        rw [map_pow, h_loc_7383, one_pow, one_mul]
    have e2 : (E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) =
        2 * ((E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) +
          (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) / 2) := by
      field_simp
    rw [e2, map_mul] at H
    have := mul_le_mul' (le_refl (w 2)⁻¹) H
    rwa [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ exists_norm_reduction, one_mul, one_mul] at this
  have h_mem_588 : w (((B ^ 4 - 1) * L + (δ E / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) * L) +
      (E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) * L /
        (2 * h ^ 8)) < w (B ^ 8 * J) := by
    rw [h_loc_21539]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _)
      (max_lt shifted_commutator_sandwich_eq_zero t2)) matrix_submodule_bound_combined)
  rw [map_mul, map_mul, Valuation.map_add_eq_of_lt_left _ h_mem_588, h_loc_21539, map_pow, h_loc_7383, one_pow,
    one_mul]

theorem valuation_four_mul_delta_le_two {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hA : WeightedFiberEstimate 2 w δ) (h2 : w 2 ≤ 1) (c : F) (hlo_110 : c ^ 4 = 1) : w (4 * δ c) ≤ w 2 := by
  have hwc : w c = 1 := by
    have h : w c ^ 4 = 1 := by rw [← map_pow, hlo_110, map_one]
    exact (pow_eq_one_iff.mp h).resolve_right (by norm_num)
  have m1 := hA.mul c c
  have dot_product_singleton_words := hA.mul (c ^ 2) (c ^ 2)
  have m0 := hA.mul 1 1
  simp only [Nat.cast_ofNat, map_one, mul_one, one_mul] at m1 dot_product_singleton_words m0
  rw [show c * c = c ^ 2 by ring] at m1
  rw [show c ^ 2 * c ^ 2 = c ^ 4 by ring, hlo_110] at dot_product_singleton_words
  have e : 4 * δ c = c⁻¹ ^ 3 * (-(δ 1 - δ 1 - δ 1) - (δ 1 - c ^ 2 * δ (c ^ 2) - c ^ 2 * δ (c ^ 2)) -
      2 * c ^ 2 * (δ (c ^ 2) - c * δ c - c * δ c)) := by
    have hc0 : c ≠ 0 := by rintro rfl; norm_num at hlo_110
    field_simp
    ring
  rw [e, map_mul, map_pow, map_inv₀, hwc, inv_one, one_pow, one_mul]
  refine Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_
  · rw [Valuation.map_neg]; exact m0
  · refine dot_product_singleton_words.trans (le_of_eq ?_)
    rw [map_pow, hwc, one_pow, mul_one, mul_one]
  · rw [map_mul, map_mul, map_pow, hwc, one_pow, mul_one]
    calc w 2 * w (δ (c ^ 2) - c * δ c - c * δ c) ≤ w 2 * (w 2 * (w c * w c)) :=
          mul_le_mul' le_rfl m1
      _ ≤ 1 * w 2 := by rw [hwc, mul_one, mul_one]; exact mul_le_mul' h2 le_rfl
      _ = w 2 := one_mul _

theorem scaled_quotient_det_identity {F : Type} [Field F]
    (x y t c h_loc_12760 h_loc_14408 h_le_8344 h_loc_14517 h_loc_18182 h_arg_12292 h_arg_6245 h_arg_1386 h_arg_9584 φ transform_bivariate derivation_y_eq IsHypersurfacePresentation Q : F) (hx : x ≠ 0) (hy : y ≠ 0)
    (ht : t ≠ 0) (hc : c ≠ 0) :
    4 * ((h_arg_1386 * ((t * derivation_y_eq - y * IsHypersurfacePresentation) / t ^ 2) - h_arg_9584 * (c * ((y * transform_bivariate - x * derivation_y_eq) / y ^ 2))) /
      (c * (x / y) * (y / t))) - Q =
      (4 * (x * (IsHypersurfacePresentation * h_loc_14408 - h_le_8344 * derivation_y_eq) - transform_bivariate * (t * h_loc_14408 - h_le_8344 * y) + h_loc_12760 * (t * derivation_y_eq - IsHypersurfacePresentation * y)) -
        Q * (x * y * t)) / (x * y * t) +
      4 * ((h_arg_1386 - h_arg_6245 - φ * (c * ((y * transform_bivariate - x * derivation_y_eq) / y ^ 2))) / (c * (x / y))) *
        (((t * derivation_y_eq - y * IsHypersurfacePresentation) / t ^ 2) / (y / t)) -
      4 * ((h_arg_9584 - h_arg_12292 - φ * ((t * derivation_y_eq - y * IsHypersurfacePresentation) / t ^ 2)) / (y / t)) *
        (((y * transform_bivariate - x * derivation_y_eq) / y ^ 2) / (x / y)) +
      4 * ((h_arg_6245 - c * h_loc_18182 - x / y * h_loc_14517) / (c * (x / y))) * (((t * derivation_y_eq - y * IsHypersurfacePresentation) / t ^ 2) / (y / t)) +
      4 * h_loc_14517 / c * (((t * derivation_y_eq - y * IsHypersurfacePresentation) / t ^ 2) / (y / t)) -
      4 * ((h_loc_12760 - x / y * h_loc_14408 - y * h_loc_18182) / x) * (((t * derivation_y_eq - y * IsHypersurfacePresentation) / t ^ 2) / (y / t)) +
      4 * ((h_loc_14408 - y / t * h_le_8344 - t * h_arg_12292) / y) * (((y * transform_bivariate - x * derivation_y_eq) / y ^ 2) / (x / y)) := by
  field_simp
  ring

theorem scaled_error_le {F : Type} [Field F] (w : Valuation F Γ) (ε den d : F) (Λ : Γ)
    (h2 : w 2 ≤ 1) (hden : den ≠ 0) (hε : w ε ≤ w 2 * w den) (hd : w d ≤ Λ) :
    w (4 * (ε / den) * d) ≤ w 2 * Λ := by
  have hw0 : w den ≠ 0 := by simpa using hden
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2 h2
  have hq : w (ε / den) ≤ w 2 := by
    rw [map_div₀, div_eq_mul_inv]
    have := mul_le_mul' hε (le_refl (w den)⁻¹)
    rwa [mul_assoc, mul_inv_cancel₀ hw0, mul_one] at this
  rw [map_mul, map_mul]
  calc w 4 * w (ε / den) * w d ≤ 1 * w 2 * Λ := mul_le_mul' (mul_le_mul' h4 hq) hd
    _ = w 2 * Λ := by rw [one_mul]

theorem delta_change_error_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ δ' : F → F) (hA : WeightedFiberEstimate 2 w δ)
    (φ : F) (hφ : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (h2 : w 2 < 1)
    (x y t c Q : F) (hx : x ≠ 0) (hy : y ≠ 0) (ht : t ≠ 0) (hlo_110 : c ^ 4 = 1) (h_loc_1476 : D c = 0)
    (Λ : Γ) (hΛ : Λ ≠ 0) (l1 : w (D x / x - D y / y) ≤ Λ) (exists_square_decomposition_of_quartic : w (D y / y - D t / t) ≤ Λ)
    (hn : w (4 * (x * (D t * δ y - δ t * D y) - D x * (t * δ y - δ t * y) +
      δ x * (t * D y - D t * y)) - Q * (x * y * t)) < Λ * w (x * y * t)) :
    w (4 * symbol D δ' (c * (x / y)) (y / t) - Q) < Λ := by
  have hc : c ≠ 0 := by rintro rfl; norm_num at hlo_110
  have hwc : w c = 1 := by
    have h : w c ^ 4 = 1 := by rw [← map_pow, hlo_110, map_one]
    exact (pow_eq_one_iff.mp h).resolve_right (by norm_num)
  have hDA : D (x / y) = (y * D x - x * D y) / y ^ 2 := by
    rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
  have h_loc_17854 : D (y / t) = (t * D y - y * D t) / t ^ 2 := by
    rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
  have h_loc_4392 : D (c * (x / y)) = c * ((y * D x - x * D y) / y ^ 2) := by
    rw [Derivation.leibniz, h_loc_1476, hDA]; simp only [smul_eq_mul, mul_zero, add_zero]
  have is_homogeneous_det_1 : ((t * D y - y * D t) / t ^ 2) / (y / t) = D y / y - D t / t := by field_simp
  have dA : ((y * D x - x * D y) / y ^ 2) / (x / y) = D x / x - D y / y := by field_simp
  have h2' := h2.le
  have h_le_6101 : w 2 * Λ < Λ := mul_lt_of_lt_one_left (zero_lt_iff.mpr hΛ) h2
  have hφ1 := hφ (c * (x / y))
  rw [h_loc_4392] at hφ1
  have hφ2 := hφ (y / t)
  rw [h_loc_17854] at hφ2
  have ad_cube_apply_eq_ad_apply := hA.mul c (x / y)
  have number_field_polynomial_data_2 := hA.mul (x / y) y
  rw [div_mul_cancel₀ x hy] at number_field_polynomial_data_2
  have core_condition_22 := hA.mul (y / t) t
  rw [div_mul_cancel₀ y ht] at core_condition_22
  simp only [Nat.cast_ofNat] at ad_cube_apply_eq_ad_apply number_field_polynomial_data_2 core_condition_22
  unfold symbol
  rw [h_loc_17854, h_loc_4392, scaled_quotient_det_identity x y t c (δ x) (δ y) (δ t) (δ c) (δ (x / y)) (δ (y / t))
    (δ (c * (x / y))) (δ' (c * (x / y))) (δ' (y / t)) φ (D x) (D y) (D t) Q hx hy ht hc, is_homogeneous_det_1, dA]
  have h_ne_zero_295 : x * y * t ≠ 0 := mul_ne_zero (mul_ne_zero hx hy) ht
  have t0 : w ((4 * (x * (D t * δ y - δ t * D y) - D x * (t * δ y - δ t * y) +
      δ x * (t * D y - D t * y)) - Q * (x * y * t)) / (x * y * t)) < Λ := by
    have hw0 : w (x * y * t) ≠ 0 := by simpa using h_ne_zero_295
    rw [map_div₀, div_eq_mul_inv]
    calc _ < Λ * w (x * y * t) * (w (x * y * t))⁻¹ :=
          mul_lt_mul_of_pos_right hn (zero_lt_iff.mpr (inv_ne_zero hw0))
      _ = Λ := by rw [mul_assoc, mul_inv_cancel₀ hw0, mul_one]
  have t1 := scaled_error_le w _ _ _ Λ h2' (mul_ne_zero hc (div_ne_zero hx hy)) hφ1 exists_square_decomposition_of_quartic
  have t2 := scaled_error_le w _ _ _ Λ h2' (div_ne_zero hy ht) hφ2 l1
  have matrix_submodule_bound_combined := scaled_error_le w _ _ _ Λ h2' (mul_ne_zero hc (div_ne_zero hx hy))
    (ad_cube_apply_eq_ad_apply.trans (le_of_eq (by rw [map_mul]))) exists_square_decomposition_of_quartic
  have valuation_of_lie_reduction_1 := scaled_error_le w _ _ (D y / y - D t / t) Λ h2' hx
    (number_field_polynomial_data_2.trans (le_of_eq (by rw [← map_mul, div_mul_cancel₀ x hy]))) exists_square_decomposition_of_quartic
  have polynomial_criterion_of_valuation_reduction := scaled_error_le w _ _ (D x / x - D y / y) Λ h2' hy
    (core_condition_22.trans (le_of_eq (by rw [← map_mul, div_mul_cancel₀ y ht]))) l1
  have integral_base_of_positive_level : w (4 * δ c / c * (D y / y - D t / t)) ≤ w 2 * Λ := by
    rw [map_mul, map_div₀, hwc, div_one]
    exact mul_le_mul' (valuation_four_mul_delta_le_two w δ hA h2' c hlo_110) exists_square_decomposition_of_quartic
  have L := fun {u v : F} (hu : w u < Λ) (wed_100 : w v < Λ) =>
    (⟨lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hu wed_100),
      lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hu wed_100)⟩ : w (u + v) < Λ ∧ w (u - v) < Λ)
  exact (L (L (L (L (L (L t0 (t1.trans_lt h_le_6101)).1 (t2.trans_lt h_le_6101)).2 (matrix_submodule_bound_combined.trans_lt h_le_6101)).1
    (integral_base_of_positive_level.trans_lt h_le_6101)).1 (valuation_of_lie_reduction_1.trans_lt h_le_6101)).2 (polynomial_criterion_of_valuation_reduction.trans_lt h_le_6101)).1

theorem exists_fourth_root_mul_near_one {K F : Type} [Field K] [Field F] [Algebra K F]
    (w : Valuation F Γ) (z : K) (hz : z ^ 8 = -1) (A : F) (hA : w (A ^ 4 - 1) < 1) :
    ∃ κ : K, κ ^ 4 = 1 ∧ w (algebraMap K F κ * A - 1) < 1 := by
  set ι := z ^ 4 with hι
  have h_le_1573 : ι ^ 2 = -1 := by rw [hι, ← pow_mul]; exact hz
  have hι' : (algebraMap K F ι) ^ 2 = -1 := by rw [← map_pow, h_le_1573, map_neg, map_one]
  by_contra hno
  push_neg at hno
  have h1 := hno 1 (by norm_num)
  have h2 := hno (-1) (by norm_num)
  have h3 := hno ι (by rw [show 4 = 2 * 2 from rfl, pow_mul, h_le_1573]; norm_num)
  have h4 := hno (-ι) (by rw [show 4 = 2 * 2 from rfl, pow_mul, neg_sq, h_le_1573]; norm_num)
  have e : (algebraMap K F 1 * A - 1) * (algebraMap K F (-1) * A - 1) *
      ((algebraMap K F ι * A - 1) * (algebraMap K F (-ι) * A - 1)) = -(A ^ 4 - 1) := by
    simp only [map_one, map_neg]
    linear_combination (A ^ 2 - 1) * A ^ 2 * hι'
  have := one_le_mul (one_le_mul h1 h2) (one_le_mul h3 h4)
  have hA' : w (-(A ^ 4 - 1)) < 1 := by rwa [Valuation.map_neg]
  rw [← e, map_mul, map_mul, map_mul] at hA'
  exact absurd hA' (not_lt.mpr this)

theorem bounded_correspondence_tuple_estimate (lattice_period_condition_holds : Bou_100) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D)
    (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (b : Fin 4 → F) (analytic_polynomial_condition_of_special_linear : b 0 ≠ 0) (hb1 : b 1 ≠ 0)
    (h_mem_2364 : b 3 ≠ 0) (Q : F) (hQ : S.wei_121 Q = f670928 D S.wei_121 a) (hep : f670928 D S.wei_121 a ≠ 0)
    (hn : S.wei_121 (4 * (b 0 * (D (b 3) * S.δ0 (b 1) - S.δ0 (b 3) * D (b 1)) -
      D (b 0) * (b 3 * S.δ0 (b 1) - S.δ0 (b 3) * b 1) + S.δ0 (b 0) * (b 3 * D (b 1) -
        D (b 3) * b 1)) - Q * (b 0 * b 1 * b 3)) < f670928 D S.wei_121 a * S.wei_121 (b 0 * b 1 * b 3))
    (l1 : S.wei_121 (D (b 0) / b 0 - D (b 1) / b 1) ≤ f670928 D S.wei_121 a)
    (exists_square_decomposition_of_quartic : S.wei_121 (D (b 1) / b 1 - D (b 3) / b 3) ≤ f670928 D S.wei_121 a)
    (h_lt_325 : S.wei_121 (lam D b) ≤ f670928 D S.wei_121 a) (d : S.Dir) (hw : S.w d (b 1) = S.w d (b 3))
    (matrix_differential_eq : S.w d ((b 0 / b 1) ^ 4 - 1) < 1) (hE : (b 0 / b 1) ^ 8 - 1 ≠ 0)
    (val_151 : S.w d ((b 0 / b 1) ^ 4 - 1) * S.w d (lam D b) < S.w d Q) :
    S.w d (valuation_center_1 D (S.δ d) b) = S.w d (lam D b) * S.w d Q := by
  have h_loc_7101 : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat, map_zero] at this
  have hs0 : S.wei_121 2 < 1 := by have := S.small; exact_mod_cast this
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  obtain ⟨κ, h_le_1043, hB⟩ := exists_fourth_root_mul_near_one (S.w d) z hz (b 0 / b 1) matrix_differential_eq
  set c := algebraMap K F κ with h_arg_12545
  have hlo_110 : c ^ 4 = 1 := by rw [h_arg_12545, ← map_pow, h_le_1043, map_one]
  have h_le_1215 : c ^ 8 = 1 := by rw [show 8 = 4 * 2 from rfl, pow_mul, hlo_110, one_pow]
  have h_loc_1476 : D c = 0 := Derivation.map_algebraMap D κ
  have mul_vec_projection := S.mul_vec_projection
  have h_loc_16021 := delta_change_error_estimate D S.wei_121 S.δ0 (S.δ d) mul_vec_projection φ hφ hs0 (b 0) (b 1) (b 3) c Q
    analytic_polynomial_condition_of_special_linear hb1 h_mem_2364 hlo_110 h_loc_1476 (f670928 D S.wei_121 a) hep l1 exists_square_decomposition_of_quartic hn
  set J := 4 * symbol D (S.δ d) (c * (b 0 / b 1)) (b 1 / b 3) with h_loc_2352
  have h_mem_999 : S.wei_121 J = f670928 D S.wei_121 a := by
    rw [← hQ]; exact Valuation.map_eq_of_sub_lt _ (by rw [hQ]; exact h_loc_16021)
  have h_loc_12285 : S.w d J = S.w d Q := directional_valuation_eq_of_sub_lt S (by rw [hQ]; exact h_loc_16021) d
  have hwB : S.w d (c * (b 0 / b 1)) = 1 := by
    have e : c * (b 0 / b 1) = 1 + (c * (b 0 / b 1) - 1) := by ring
    rw [e]; exact Valuation.map_one_add_of_lt _ hB
  have finsupp_identity : (c * (b 0 / b 1)) ^ 4 - 1 = (b 0 / b 1) ^ 4 - 1 := by rw [mul_pow, hlo_110, one_mul]
  have shifted_commutator_sandwich_eq_zero : S.w d (((c * (b 0 / b 1)) ^ 4 - 1) * lam D b) < S.w d J := by
    rw [finsupp_identity, map_mul, h_loc_12285]; exact val_151
  have mul_106 : S.w d (2 * lam D b) < S.w d J := by
    refine directional_valuation_lt_1 S ?_ d
    rw [h_mem_999, map_mul]
    calc S.wei_121 2 * S.wei_121 (lam D b) ≤ S.wei_121 2 * f670928 D S.wei_121 a := mul_le_mul' le_rfl h_lt_325
      _ < f670928 D S.wei_121 a := mul_lt_of_lt_one_left (zero_lt_iff.mpr hep) hs0
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : S.w d (((c * (b 0 / b 1)) ^ 8 - 1) * lam D b) < S.w d J := by
    refine lt_of_le_of_lt ?_ shifted_commutator_sandwich_eq_zero
    have e : (c * (b 0 / b 1)) ^ 8 - 1 =
        ((c * (b 0 / b 1)) ^ 4 - 1) * ((c * (b 0 / b 1)) ^ 4 + 1) := by
      ring
    have h_loc_10309 : S.w d ((c * (b 0 / b 1)) ^ 4 + 1) ≤ 1 :=
      Valuation.map_add_le _ (by rw [map_pow, hwB, one_pow]) (by rw [map_one])
    rw [e, map_mul, map_mul, map_mul]
    calc S.w d ((c * (b 0 / b 1)) ^ 4 - 1) * S.w d ((c * (b 0 / b 1)) ^ 4 + 1) * S.w d (lam D b)
        ≤ S.w d ((c * (b 0 / b 1)) ^ 4 - 1) * 1 * S.w d (lam D b) :=
          mul_le_mul' (mul_le_mul' le_rfl h_loc_10309) le_rfl
      _ = _ := by rw [mul_one]
  have hle_121 : (c * (b 0 / b 1)) ^ 8 - 1 ≠ 0 := by rw [mul_pow, h_le_1215, one_mul]; exact hE
  have hrel := (lattice_period_condition_holds K F (S.w d) (S.δ d) (directional_two_lt_one S d) (S.ap d)).2
  rw [delta_eighth_sub_one_div_two D (S.w d) (S.δ d) (S.ap d) (directional_two_lt_one S d) h_loc_7101 hrel b
    hb1 h_mem_2364 hw c h_le_1215 hB hle_121 shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection, h_loc_12285]

theorem det_zero_three_two_expand {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) :
    m768693 D δ (tra_100 1 a) 0 = 4 * (a 0 * (D (a 3) * δ (a 2) - δ (a 3) * D (a 2)) -
      D (a 0) * (a 3 * δ (a 2) - δ (a 3) * a 2) + δ (a 0) * (a 3 * D (a 2) - D (a 3) * a 2)) := by
  unfold m768693 row_100 tra_100
  congr 1
  simp [Matrix.det_fin_three, Fin.succAbove] <;> ring

theorem det_one_two_three_expand {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) :
    m768693 D δ (tra_100 0 a) 0 = 4 * (a 1 * (D (a 2) * δ (a 3) - δ (a 2) * D (a 3)) -
      D (a 1) * (a 2 * δ (a 3) - δ (a 2) * a 3) + δ (a 1) * (a 2 * D (a 3) - D (a 2) * a 3)) := by
  unfold m768693 row_100 tra_100
  congr 1
  simp [Matrix.det_fin_three, Fin.succAbove] <;> ring

theorem scaled_square_lt_of_lt_fourth_power (r p e N : Γ) (hr : r ≠ 0) (he : e ≠ 0) (hp : p ≠ 0)
    (hN : N ≠ 0) (h : p < N ^ 4) : r / N ^ 4 * (e * p ^ 2) < p * e * r := by
  have polynomial_relations : N ^ 4 ≠ 0 := pow_ne_zero _ hN
  have e1 : r / N ^ 4 * (e * p ^ 2) = p * e * r * (p * (N ^ 4)⁻¹) := by
    rw [div_eq_mul_inv, sq]; ac_rfl
  have hlt : p * (N ^ 4)⁻¹ < 1 := by
    calc p * (N ^ 4)⁻¹ < N ^ 4 * (N ^ 4)⁻¹ :=
          mul_lt_mul_of_pos_right h (zero_lt_iff.mpr (inv_ne_zero polynomial_relations))
      _ = 1 := mul_inv_cancel₀ polynomial_relations
  rw [e1]
  exact mul_lt_of_lt_one_right (zero_lt_iff.mpr (mul_ne_zero (mul_ne_zero hp he) hr)) hlt

theorem equal_value_scaled_error_bound {F : Type} [Field F] (w : Valuation F Γ) (N f670928 : Γ)
    (n R P e m u s x y t : F) (hN : N ≠ 0) (h2 : w 2 < 1) (hR : w R = N ^ 4) (hP : w P = N ^ 4)
    (he : w e * N ^ 8 = f670928) (hep : f670928 ≠ 0) (hx : w x = N) (hy : w y = N) (ht : w t = N)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (h_loc_9518 : w (n * R - P * (t * m)) < f670928 * N ^ 7) (hm : w (m / (x * y) - e * u) < f670928)
    (hu : u - R ^ 2 = 2 * s) (hs : w s ≤ N ^ 8) :
    w (n - P * e * R * (x * y * t)) < f670928 * w (x * y * t) := by
  have hlo_118 : R ≠ 0 := by intro h0; rw [h0, map_zero] at hR; exact pow_ne_zero 4 hN hR.symm
  have h_ne_zero_295 : w (x * y * t) = N ^ 3 := by
    rw [map_mul, map_mul, hx, hy, ht]; simp only [pow_succ, pow_zero, one_mul]
  have key : n - P * e * R * (x * y * t) = ((n * R - P * (t * m)) +
      P * t * (x * y) * (m / (x * y) - e * u) + P * (x * y * t) * e * (2 * s)) / R := by
    rw [← hu]; field_simp; ring
  have h_lt_1052 : 0 < f670928 * N ^ 7 := zero_lt_iff.mpr (mul_ne_zero hep (pow_ne_zero _ hN))
  have blm_100 : w (P * t * (x * y) * (m / (x * y) - e * u)) < f670928 * N ^ 7 := by
    rw [map_mul, map_mul, map_mul, map_mul, hP, ht, hx, hy]
    calc N ^ 4 * N * (N * N) * w (m / (x * y) - e * u) = N ^ 7 * w (m / (x * y) - e * u) := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ < N ^ 7 * f670928 := mul_lt_mul_of_pos_left hm (zero_lt_iff.mpr (pow_ne_zero _ hN))
      _ = f670928 * N ^ 7 := mul_comm _ _
  have def_100 : w (P * (x * y * t) * e * (2 * s)) < f670928 * N ^ 7 := by
    rw [map_mul, map_mul, map_mul, hP, h_ne_zero_295, map_mul]
    calc N ^ 4 * N ^ 3 * w e * (w 2 * w s) ≤ N ^ 4 * N ^ 3 * w e * (w 2 * N ^ 8) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl hs)
      _ = w 2 * (f670928 * N ^ 7) := by
          rw [← he]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < f670928 * N ^ 7 := mul_lt_of_lt_one_left h_lt_1052 h2
  have hsum : w ((n * R - P * (t * m)) + P * t * (x * y) * (m / (x * y) - e * u) +
      P * (x * y * t) * e * (2 * s)) < f670928 * N ^ 7 :=
    lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _)
      (max_lt h_loc_9518 blm_100)) def_100)
  rw [key, map_div₀, hR, h_ne_zero_295, div_eq_mul_inv]
  have polynomial_relations : N ^ 4 ≠ 0 := pow_ne_zero _ hN
  calc _ < f670928 * N ^ 7 * (N ^ 4)⁻¹ :=
        mul_lt_mul_of_pos_right hsum (zero_lt_iff.mpr (inv_ne_zero polynomial_relations))
    _ = f670928 * N ^ 3 := by
      rw [show N ^ 7 = N ^ 3 * N ^ 4 by rw [← pow_add], ← mul_assoc, mul_assoc _ (N ^ 4),
        mul_inv_cancel₀ polynomial_relations, mul_one]

theorem fourth_difference_product_estimate {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (N : Γ)
    (hN : N ≠ 0) (h2 : w 2 < 1) (hle : ∀ i, w (a i) ≤ N)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hR : w (a 0 ^ 4 - a 2 ^ 4) = N ^ 4) :
    w ((a 1 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 2 ^ 4)) < N ^ 4 := by
  set x := (a 1 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 2 ^ 4) with h_arg_1444
  have h4 : ∀ i j, w (a i ^ 4 * a j ^ 4) ≤ N ^ 8 := fun i j => by
    rw [map_mul, map_pow, map_pow, show 8 = 4 + 4 from rfl, pow_add]
    exact mul_le_mul' (pow_le_pow_left' (hle i) 4) (pow_le_pow_left' (hle j) 4)
  have h_le_8727 : w x ≤ N ^ 4 := by
    have h_loc_2751 : ∀ i, w (a i ^ 4) ≤ N ^ 4 := fun i => by
      rw [map_pow]; exact pow_le_pow_left' (hle i) 4
    exact Valuation.map_sub_le _ (Valuation.map_sub_le _ (h_loc_2751 1) (h_loc_2751 3))
      (Valuation.map_sub_le _ (h_loc_2751 0) (h_loc_2751 2))
  refine lt_of_le_of_ne h_le_8727 fun hx => ?_
  have e : x ^ 2 + 2 * ((a 0 ^ 4 - a 2 ^ 4) * x) =
      2 * (a 0 ^ 4 * a 2 ^ 4 - a 1 ^ 4 * a 3 ^ 4 - (a 0 ^ 4 * a 0 ^ 4 - a 1 ^ 4 * a 1 ^ 4)) := by
    rw [h_arg_1444]; linear_combination heq
  have h_loc_9978 : (0 : Γ) < N ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h_loc_18716 : w (2 * ((a 0 ^ 4 - a 2 ^ 4) * x)) < N ^ 8 := by
    rw [map_mul, map_mul, hR, hx, ← pow_add]; exact mul_lt_of_lt_one_left h_loc_9978 h2
  have h_loc_15676 : w (x ^ 2) = N ^ 8 := by rw [map_pow, hx, ← pow_mul]
  have hlhs : w (x ^ 2 + 2 * ((a 0 ^ 4 - a 2 ^ 4) * x)) = N ^ 8 := by
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [h_loc_15676]; exact h_loc_18716), h_loc_15676]
  have hrhs : w (2 * (a 0 ^ 4 * a 2 ^ 4 - a 1 ^ 4 * a 3 ^ 4 -
      (a 0 ^ 4 * a 0 ^ 4 - a 1 ^ 4 * a 1 ^ 4))) < N ^ 8 := by
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_mul' le_rfl (Valuation.map_sub_le _
      (Valuation.map_sub_le _ (h4 0 2) (h4 1 3)) (Valuation.map_sub_le _ (h4 0 0) (h4 1 1)))) ?_
    exact mul_lt_of_lt_one_left h_loc_9978 h2
  rw [e] at hlhs
  exact absurd hlhs (ne_of_lt hrhs)

theorem generic_base_coordinate_estimate (lattice_period_condition_holds : Bou_100) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a)
    (h1 : S.wei_121 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.wei_121 a ^ 4 ∧ S.wei_121 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4 ∧
      S.wei_121 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4)
    (e : F) (he : S.wei_121 e * n746359 S.wei_121 a ^ 8 = f670928 D S.wei_121 a ∧ ∀ i j, i ≠ j → S.wei_121 (a i) = n746359 S.wei_121 a →
      S.wei_121 (a j) = n746359 S.wei_121 a → S.wei_121 (a i ^ 8 + a j ^ 8) = n746359 S.wei_121 a ^ 8 ∧
        S.wei_121 (exi_101 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.wei_121 a)
    (h_loc_9518 : ∀ k, S.wei_121 (m768693 D S.δ0 (tra_100 k a) 0 ^ 2 +
      (tra_100 k a 2 * exi_101 D (tra_100 k a) 1 3) * (tra_100 k a 1 * exi_101 D (tra_100 k a) 2 3)) <
        f670928 D S.wei_121 a ^ 2 * n746359 S.wei_121 a ^ 6 ∧
    S.wei_121 (m768693 D S.δ0 (tra_100 k a) 0 * (tra_100 k a 0 ^ 4 - tra_100 k a 2 ^ 4) -
      (tra_100 k a 0 ^ 4 - tra_100 k a 1 ^ 4) * (tra_100 k a 2 * exi_101 D (tra_100 k a) 1 3)) <
        f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 7)
    (d : S.Dir) (s : Bool)
    (hr : measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (1, s)))
    (hc : ¬ e721402 (S.w d) (exi_103 a (algebraMap K F z) (1, s)) < 1)
    (int_109 : distinguished_value_1 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (1, s)) ≤ X ^ 2)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < n746359 (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4 ∧ S.w d (a 1 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4)
    (hPR : S.w d (a 0 ^ 4 - a 2 ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hN : n746359 S.wei_121 a ≠ 0 := by
    intro h0
    have h := Finset.le_sup (f := fun k => S.wei_121 (a k)) (Finset.mem_univ 0)
    change S.wei_121 (a 0) ≤ n746359 S.wei_121 a at h
    rw [h0] at h
    exact hs.ne 0 ((Valuation.zero_iff _).mp (le_antisymm h zero_le))
  have htd := fourth_power_difference_bounds (S.w d) a hs.eq hon
  have szp_100 := base_height_attained_at_index S a d htd
  have h_loc_1758 : n746359 (S.w d) a ≠ 0 := by rw [← htd 0]; simpa using hs.ne 0
  have h_loc_7844 : S.wei_121 2 < 1 := by have := S.small; exact_mod_cast this
  have hle : ∀ i, S.wei_121 (a i) ≤ n746359 S.wei_121 a := fun i => le_of_eq (szp_100 i)
  have exists_rational_coeff_bound : ∀ i j, S.wei_121 (exi_101 D a i j) ≤ f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 2 := fun i j => by
    unfold f670928
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hN)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hep : f670928 D S.wei_121 a ≠ 0 := by
    intro h0
    have := exists_rational_coeff_bound 0 1
    rw [h0, zero_mul] at this
    exact hs.mat_109 0 1 (by decide) ((Valuation.zero_iff _).mp (le_antisymm this zero_le))
  have he0 : e ≠ 0 := by
    intro h0; rw [h0, map_zero, zero_mul] at he; exact hep he.1.symm
  have hN2 : S.wei_121 (a 0) * S.wei_121 (a 0) = n746359 S.wei_121 a ^ 2 := by rw [szp_100 0, sq]
  have pdiv : ∀ i j k l, S.wei_121 (exi_101 D a i j / (a k * a l)) ≤ f670928 D S.wei_121 a := fun i j k l => by
    rw [map_div₀, map_mul, szp_100 k, szp_100 l, ← sq, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hN))]
    exact exists_rational_coeff_bound i j
  have dl : ∀ i j, S.wei_121 (D (a i) / a i - D (a j) / a j) ≤ f670928 D S.wei_121 a := fun i j => by
    have e1 : D (a i) / a i - D (a j) / a j = exi_101 D a j i / (a j * a i) := by
      unfold exi_101; field_simp [hs.ne i, hs.ne j]
    rw [e1]; exact pdiv j i j i
  have h_loc_23383 := fourth_difference_product_estimate S.wei_121 a (n746359 S.wei_121 a) hN h_loc_7844 hle hs.eq h1.2.1
  have h_loc_24487 : S.w d (a 1 ^ 4 - a 3 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) :=
    directional_valuation_eq_of_sub_lt S (by rw [h1.2.1]; exact h_loc_23383) d
  have h_loc_11552 : S.wei_121 (a 1 ^ 4 - a 3 ^ 4) = n746359 S.wei_121 a ^ 4 := by
    rw [← h1.2.1]; exact Valuation.map_eq_of_sub_lt _ (by rw [h1.2.1]; exact h_loc_23383)
  have h_loc_19998 : S.w d (a 1 ^ 4 - a 2 ^ 4) = S.w d (a 0 ^ 4 - a 1 ^ 4) := by
    have e' : a 1 ^ 4 - a 2 ^ 4 = (a 0 ^ 4 - a 2 ^ 4) - (a 0 ^ 4 - a 1 ^ 4) := by ring
    rw [e', Valuation.map_sub_eq_of_lt_right _ hPR]
  have homogeneous_pred : S.w d (exi_101 D a 2 3 / (a 2 * a 3)) =
      S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := by
    rw [← directional_valuation_of_equal_values S a e he 2 3 (by decide) (szp_100 2) (szp_100 3) d, map_mul,
      fourth_power_gap_estimate S a hs.eq hN h1.1 2 3 (Or.inr ⟨rfl, rfl⟩) d]
  have hP0 : S.w d (a 0 ^ 4 - a 1 ^ 4) ≠ 0 := by
    have : a 0 ^ 4 - a 1 ^ 4 ≠ 0 := by
      intro h; apply hs.off.1; linear_combination (a 0 ^ 4 + a 1 ^ 4) * h
    simpa using this
  have hlo_118 : S.w d (a 0 ^ 4 - a 2 ^ 4) ≠ 0 := by
    have : a 0 ^ 4 - a 2 ^ 4 ≠ 0 := by
      intro h; apply hs.off.2.1; linear_combination (a 0 ^ 4 + a 2 ^ 4) * h
    simpa using this
  have hed : S.w d e ≠ 0 := by simpa using he0
  have h_loc_14851 : S.wei_121 (a 1 ^ 4 - a 0 ^ 4) = n746359 S.wei_121 a ^ 4 := by rw [Valuation.map_sub_swap, h1.1]
  have h_loc_8246 : ∀ u v : F, S.wei_121 u = n746359 S.wei_121 a ^ 4 → S.wei_121 v = n746359 S.wei_121 a ^ 4 →
      S.wei_121 (u * e * v) = f670928 D S.wei_121 a := fun u v hu wed_100 => by
    rw [map_mul, map_mul, hu, wed_100, ← he.1, mul_comm (n746359 S.wei_121 a ^ 4), mul_assoc, ← pow_add]
  have hE := regular_middle_twist_estimate S a z X d s hr hc int_109
  have hgoal : S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) =
      S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 *
        (S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4)) := by
    simp only [map_mul, map_pow, h_loc_19998, sq]; ac_rfl
  rw [hgoal]
  cases s with
  | false =>
    have hch : exi_103 a (algebraMap K F z) (1, false) = ![a 0, a 2, a 1, a 3] := by
      ext i; fin_cases i <;> rfl
    rw [hch] at hE
    have decode_assignment : S.wei_121 (m768693 D S.δ0 (tra_100 1 a) 0 * (a 1 ^ 4 - a 3 ^ 4) -
        (a 1 ^ 4 - a 0 ^ 4) * (a 3 * exi_101 D a 0 2)) < f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 7 := (h_loc_9518 1).2
    rw [det_zero_three_two_expand] at decode_assignment
    have hn := equal_value_scaled_error_bound S.wei_121 (n746359 S.wei_121 a) (f670928 D S.wei_121 a) _ (a 1 ^ 4 - a 3 ^ 4)
      (a 1 ^ 4 - a 0 ^ 4) e (exi_101 D a 0 2) (a 0 ^ 8 + a 2 ^ 8)
      (a 2 ^ 4 * a 2 ^ 4 - a 3 ^ 4 * a 3 ^ 4 + a 1 ^ 4 * a 3 ^ 4) (a 0) (a 2) (a 3) hN h_loc_7844 h_loc_11552
      h_loc_14851 he.1 hep (szp_100 0) (szp_100 2) (szp_100 3) (hs.ne 0) (hs.ne 2) decode_assignment
      (he.2 0 2 (by decide) (szp_100 0) (szp_100 2)).2 (by linear_combination hs.eq)
      (Valuation.map_add_le _ (Valuation.map_sub_le _ (fourth_power_product_le S a 2 2)
        (fourth_power_product_le S a 3 3)) (fourth_power_product_le S a 1 3))
    have h_loc_13077 : lam D ![a 0, a 2, a 1, a 3] = -(exi_101 D a 2 3 / (a 2 * a 3)) := by
      unfold lam exi_101; simp; ring
    have matrix_differential_eq : S.w d ((a 0 / a 2) ^ 4 - 1) = S.w d (a 0 ^ 4 - a 2 ^ 4) / n746359 (S.w d) a ^ 4 := by
      have e1 : (a 0 / a 2) ^ 4 - 1 = (a 0 ^ 4 - a 2 ^ 4) / a 2 ^ 4 := by
        field_simp [hs.ne 2]
      rw [e1, map_div₀, map_pow, htd 2]
    have h_loc_6968 := bounded_correspondence_tuple_estimate lattice_period_condition_holds D S a z hz ![a 0, a 2, a 1, a 3] (hs.ne 0) (hs.ne 2)
      (hs.ne 3) ((a 1 ^ 4 - a 0 ^ 4) * e * (a 1 ^ 4 - a 3 ^ 4)) (h_loc_8246 _ _ h_loc_14851 h_loc_11552) hep hn
      (dl 0 2) (dl 2 3) (by rw [h_loc_13077, Valuation.map_neg]; exact pdiv 2 3 2 3) d
      (show S.w d (a 2) = S.w d (a 3) by rw [htd 2, htd 3])
      (show S.w d ((a 0 / a 2) ^ 4 - 1) < 1 by
        rw [matrix_differential_eq, div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ h_loc_1758))]; exact hon.2.1)
      (show (a 0 / a 2) ^ 8 - 1 ≠ 0 by
        have e1 : (a 0 / a 2) ^ 8 - 1 = (a 0 ^ 8 - a 2 ^ 8) / a 2 ^ 8 := by field_simp [hs.ne 2]
        rw [e1]; exact div_ne_zero (sub_ne_zero.mpr hs.off.2.1) (pow_ne_zero _ (hs.ne 2)))
      (show S.w d ((a 0 / a 2) ^ 4 - 1) * S.w d (lam D ![a 0, a 2, a 1, a 3]) <
          S.w d ((a 1 ^ 4 - a 0 ^ 4) * e * (a 1 ^ 4 - a 3 ^ 4)) by
        rw [matrix_differential_eq, h_loc_13077, Valuation.map_neg, homogeneous_pred, map_mul, map_mul,
          Valuation.map_sub_swap _ (a 1 ^ 4) (a 0 ^ 4), h_loc_24487]
        exact scaled_square_lt_of_lt_fourth_power _ _ _ _ hlo_118 hed hP0 h_loc_1758 hon.1)
    rw [h_loc_6968, h_loc_13077, Valuation.map_neg, homogeneous_pred, map_mul, map_mul,
      Valuation.map_sub_swap _ (a 1 ^ 4) (a 0 ^ 4), h_loc_24487] at hE
    exact hE
  | true =>
    have hch : exi_103 a (algebraMap K F z) (1, true) = ![a 1, a 3, a 0, a 2] := by
      ext i; fin_cases i <;> rfl
    rw [hch] at hE
    have inverse_matrix_relations : S.wei_121 (m768693 D S.δ0 (tra_100 0 a) 0 * (a 0 ^ 4 - a 2 ^ 4) -
        (a 0 ^ 4 - a 1 ^ 4) * (a 2 * exi_101 D a 1 3)) < f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 7 := (h_loc_9518 0).2
    rw [det_one_two_three_expand] at inverse_matrix_relations
    have hn := equal_value_scaled_error_bound S.wei_121 (n746359 S.wei_121 a) (f670928 D S.wei_121 a) _ (a 0 ^ 4 - a 2 ^ 4)
      (a 0 ^ 4 - a 1 ^ 4) e (exi_101 D a 1 3) (a 1 ^ 8 + a 3 ^ 8)
      (a 1 ^ 4 * a 1 ^ 4 - a 0 ^ 4 * a 0 ^ 4 + a 0 ^ 4 * a 2 ^ 4) (a 1) (a 3) (a 2) hN h_loc_7844 h1.2.1
      h1.1 he.1 hep (szp_100 1) (szp_100 3) (szp_100 2) (hs.ne 1) (hs.ne 3) inverse_matrix_relations
      (he.2 1 3 (by decide) (szp_100 1) (szp_100 3)).2 (by linear_combination hs.eq)
      (Valuation.map_add_le _ (Valuation.map_sub_le _ (fourth_power_product_le S a 1 1)
        (fourth_power_product_le S a 0 0)) (fourth_power_product_le S a 0 2))
    have h_loc_13077 : lam D ![a 1, a 3, a 0, a 2] = exi_101 D a 2 3 / (a 2 * a 3) := by
      unfold lam exi_101; simp; ring
    have matrix_differential_eq : S.w d ((a 1 / a 3) ^ 4 - 1) = S.w d (a 0 ^ 4 - a 2 ^ 4) / n746359 (S.w d) a ^ 4 := by
      have e1 : (a 1 / a 3) ^ 4 - 1 = (a 1 ^ 4 - a 3 ^ 4) / a 3 ^ 4 := by
        field_simp [hs.ne 3]
      rw [e1, map_div₀, map_pow, htd 3, h_loc_24487]
    have h_loc_6968 := bounded_correspondence_tuple_estimate lattice_period_condition_holds D S a z hz ![a 1, a 3, a 0, a 2] (hs.ne 1) (hs.ne 3)
      (hs.ne 2) ((a 0 ^ 4 - a 1 ^ 4) * e * (a 0 ^ 4 - a 2 ^ 4)) (h_loc_8246 _ _ h1.1 h1.2.1) hep hn
      (dl 1 3) (dl 3 2) (by rw [h_loc_13077]; exact pdiv 2 3 2 3) d
      (show S.w d (a 3) = S.w d (a 2) by rw [htd 3, htd 2])
      (show S.w d ((a 1 / a 3) ^ 4 - 1) < 1 by
        rw [matrix_differential_eq, div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ h_loc_1758))]; exact hon.2.1)
      (show (a 1 / a 3) ^ 8 - 1 ≠ 0 by
        have e1 : (a 1 / a 3) ^ 8 - 1 = (a 0 ^ 8 - a 2 ^ 8) / a 3 ^ 8 := by
          rw [div_pow, div_sub_one (pow_ne_zero _ (hs.ne 3))]
          congr 1; linear_combination (-1 : F) * hs.eq
        rw [e1]; exact div_ne_zero (sub_ne_zero.mpr hs.off.2.1) (pow_ne_zero _ (hs.ne 3)))
      (show S.w d ((a 1 / a 3) ^ 4 - 1) * S.w d (lam D ![a 1, a 3, a 0, a 2]) <
          S.w d ((a 0 ^ 4 - a 1 ^ 4) * e * (a 0 ^ 4 - a 2 ^ 4)) by
        rw [matrix_differential_eq, h_loc_13077, homogeneous_pred, map_mul, map_mul]
        exact scaled_square_lt_of_lt_fourth_power _ _ _ _ hlo_118 hed hP0 h_loc_1758 hon.1)
    rw [h_loc_6968, h_loc_13077, homogeneous_pred, map_mul, map_mul] at hE
    exact hE


theorem directional_bound_of_correspondence_32 (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : LatticeSpanningWitness D S.wei_121 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.wei_121 a ^ 4)
    (hO : ¬ ∀ i j, S.wei_121 (a i - a j) < n746359 S.wei_121 a)
    (h_loc_7251 : ∀ i j, i ≠ j → max (S.wei_121 (a i)) (S.wei_121 (a j)) = n746359 S.wei_121 a)
    (hX : X = f670928 D S.wei_121 a ^ 2) (hjm : wei_130 D S.wei_121 S.δ0 a ≤ f670928 D S.wei_121 a)
    (h_loc_6260 : ∀ k, val_173 D S.wei_121 S.δ0 (tra_100 k a) ≤ S.wei_121 2 * f670928 D S.wei_121 a ^ 2)
    (h1 : S.wei_121 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.wei_121 a ^ 4 ∧ S.wei_121 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4 ∧
      S.wei_121 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4)
    (e : F) (he : S.wei_121 e * n746359 S.wei_121 a ^ 8 = f670928 D S.wei_121 a ∧ ∀ i j, i ≠ j → S.wei_121 (a i) = n746359 S.wei_121 a →
      S.wei_121 (a j) = n746359 S.wei_121 a → S.wei_121 (a i ^ 8 + a j ^ 8) = n746359 S.wei_121 a ^ 8 ∧
        S.wei_121 (exi_101 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.wei_121 a)
    (d : S.Dir)
    (s : Bool)
    (hr : measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (1, s)))
    (hc : ¬ e721402 (S.w d) (exi_103 a (algebraMap K F z) (1, s)) < 1)
    (int_109 : distinguished_value_1 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (1, s)) ≤ X ^ 2)
    (h_loc_20193 : valuation_threshold D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (1, s)) ≤ S.w d 2 * X)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < n746359 (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hN : n746359 S.wei_121 a ≠ 0 := by
    intro h0
    have h := Finset.le_sup (f := fun k => S.wei_121 (a k)) (Finset.mem_univ 0)
    change S.wei_121 (a 0) ≤ n746359 S.wei_121 a at h
    rw [h0] at h
    exact hs.ne 0 ((Valuation.zero_iff _).mp (le_antisymm h zero_le))
  exact nonzero_height_directional_estimate S a z X hz hs.eq hN h_loc_7251 h1 e he d s int_109 hon
    (fun hPR => generic_base_coordinate_estimate lattice_period_condition_holds D S a z X hz hs h1 e he
      (directional_quadruple_bound lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht ho hA hB hO h_loc_7251 hX hjm h_loc_6260
        (base_height_attained_at_index S a d (fourth_power_difference_bounds (S.w d) a hs.eq hon)))
      d s hr hc int_109 hon hPR)

theorem pairwise_fourth_differences_small {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hon : w (a 0 ^ 4 - a 1 ^ 4) < n746359 w a ^ 4 ∧ w (a 0 ^ 4 - a 2 ^ 4) < n746359 w a ^ 4 ∧
      w (a 1 ^ 4 - a 2 ^ 4) < n746359 w a ^ 4) :
    ∀ i, w (a i) = n746359 w a := by
  have hle : ∀ i, w (a i) ≤ n746359 w a := fun i =>
    Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ i)
  have hlt : ∀ i (n : ℕ), n ≠ 0 → w (a i) ≠ n746359 w a → w (a i ^ n) < n746359 w a ^ n :=
    fun i n hn h => by
      rw [map_pow]
      refine not_le.mp fun hc => h (le_antisymm (hle i) ?_)
      exact (pow_le_pow_iff_left₀ zero_le zero_le hn).mp hc
  have hd : ∀ i j, w (a i) = n746359 w a → w (a j) ≠ n746359 w a →
      w (a i ^ 4 - a j ^ 4) = n746359 w a ^ 4 := fun i j hi hj => by
    have hji : w (a j ^ 4) < w (a i ^ 4) := by
      rw [map_pow w (a i), hi]; exact hlt j 4 (by norm_num) hj
    rw [Valuation.map_sub_eq_of_lt_left _ hji, map_pow, hi]
  have hd' : ∀ i j, w (a i) = n746359 w a → w (a j) ≠ n746359 w a →
      w (a j ^ 4 - a i ^ 4) = n746359 w a ^ 4 := fun i j hi hj => by
    rw [Valuation.map_sub_swap]; exact hd i j hi hj
  obtain ⟨hei_103, h_ne_143, h12⟩ := hon
  have c0 : w (a 0) = n746359 w a → w (a 1) = n746359 w a ∧ w (a 2) = n746359 w a := fun h0 =>
    ⟨by_contra fun hc => by rw [hd 0 1 h0 hc] at hei_103; exact lt_irrefl _ hei_103,
      by_contra fun hc => by rw [hd 0 2 h0 hc] at h_ne_143; exact lt_irrefl _ h_ne_143⟩
  have c1 : w (a 1) = n746359 w a → w (a 0) = n746359 w a := fun h1 =>
    by_contra fun hc => by rw [hd' 1 0 h1 hc] at hei_103; exact lt_irrefl _ hei_103
  have c2 : w (a 2) = n746359 w a → w (a 0) = n746359 w a := fun h2 =>
    by_contra fun hc => by rw [hd' 2 0 h2 hc] at h_ne_143; exact lt_irrefl _ h_ne_143
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => w (a k))
  have hk' : w (a k) = n746359 w a := hk.symm
  have hN : n746359 w a ≠ 0 := by
    intro h0
    have h4 := hei_103
    rw [h0, zero_pow (by norm_num)] at h4
    exact not_lt_zero h4
  by_cases h0 : w (a 0) = n746359 w a
  · obtain ⟨h1, h2⟩ := c0 h0
    have h3 : w (a 3) = n746359 w a := by
      by_contra hc
      have e : a 3 ^ 8 = a 2 ^ 8 - (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 + a 1 ^ 4) := by
        linear_combination heq
      have hS : w (a 0 ^ 4 + a 1 ^ 4) ≤ n746359 w a ^ 4 :=
        Valuation.map_add_le _ (by rw [map_pow, h0]) (by rw [map_pow, h1])
      have hpos : 0 < n746359 w a ^ 4 := zero_lt_iff.mpr (pow_ne_zero _ hN)
      have h_loc_18716 : w ((a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 + a 1 ^ 4)) < w (a 2 ^ 8) := by
        rw [map_mul, map_pow, h2, show n746359 w a ^ 8 = n746359 w a ^ 4 * n746359 w a ^ 4 by rw [← pow_add]]
        calc w (a 0 ^ 4 - a 1 ^ 4) * w (a 0 ^ 4 + a 1 ^ 4)
            ≤ w (a 0 ^ 4 - a 1 ^ 4) * n746359 w a ^ 4 := mul_le_mul' le_rfl hS
          _ < n746359 w a ^ 4 * n746359 w a ^ 4 := mul_lt_mul_of_pos_right hei_103 hpos
      have h_loc_9582 := hlt 3 8 (by norm_num) hc
      rw [e, Valuation.map_sub_eq_of_lt_left _ h_loc_18716, map_pow, h2] at h_loc_9582
      exact lt_irrefl _ h_loc_9582
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · exfalso
    have n1 : w (a 1) ≠ n746359 w a := fun h => h0 (c1 h)
    have power_growth_estimate_of_le_pow : w (a 2) ≠ n746359 w a := fun h => h0 (c2 h)
    have h3 : w (a 3) = n746359 w a := by
      fin_cases k
      · exact absurd hk' h0
      · exact absurd hk' n1
      · exact absurd hk' power_growth_estimate_of_le_pow
      · exact hk'
    have h_lt_1131 : w (a 0 ^ 8) < w (a 3 ^ 8) := by
      rw [map_pow w (a 3), h3]; exact hlt 0 8 (by norm_num) h0
    have hl : w (a 0 ^ 8 + a 3 ^ 8) = n746359 w a ^ 8 := by
      rw [Valuation.map_add_eq_of_lt_right _ h_lt_1131, map_pow, h3]
    have hr : w (a 1 ^ 8 + a 2 ^ 8) < n746359 w a ^ 8 :=
      Valuation.map_add_lt _ (hlt 1 8 (by norm_num) n1) (hlt 2 8 (by norm_num) power_growth_estimate_of_le_pow)
    rw [← heq, hl] at hr
    exact lt_irrefl _ hr

theorem paired_mixed_product_bounds (u p r q N E X : Γ) (hq : min p r ≤ q) (hN : u * q ^ 2 ≤ N)
    (hP : u * p ^ 2 ≤ E) (hR : u * r ^ 2 ≤ E) (h : N * E ≤ X) :
    u ^ 2 * p ^ 2 * r * q ≤ X ∧ u ^ 2 * p * r ^ 2 * q ≤ X := by
  rcases le_total p r with hpr | hpr
  · rw [min_eq_left hpr] at hq
    have hX : u * q ^ 2 * (u * r ^ 2) ≤ X := le_trans (mul_le_mul' hN hR) h
    constructor
    · refine le_trans ?_ hX
      calc u ^ 2 * p ^ 2 * r * q = u * u * (p * p * r * q) := by simp only [pow_two]; ac_rfl
        _ ≤ u * u * (q * r * r * q) := by gcongr
        _ = u * q ^ 2 * (u * r ^ 2) := by simp only [pow_two]; ac_rfl
    · refine le_trans ?_ hX
      calc u ^ 2 * p * r ^ 2 * q = u * u * (p * r * r * q) := by simp only [pow_two]; ac_rfl
        _ ≤ u * u * (q * r * r * q) := by gcongr
        _ = u * q ^ 2 * (u * r ^ 2) := by simp only [pow_two]; ac_rfl
  · rw [min_eq_right hpr] at hq
    have hX : u * q ^ 2 * (u * p ^ 2) ≤ X := le_trans (mul_le_mul' hN hP) h
    constructor
    · refine le_trans ?_ hX
      calc u ^ 2 * p ^ 2 * r * q = u * u * (p * p * r * q) := by simp only [pow_two]; ac_rfl
        _ ≤ u * u * (p * p * q * q) := by gcongr
        _ = u * q ^ 2 * (u * p ^ 2) := by simp only [pow_two]; ac_rfl
    · refine le_trans ?_ hX
      calc u ^ 2 * p * r ^ 2 * q = u * u * (p * r * r * q) := by simp only [pow_two]; ac_rfl
        _ ≤ u * u * (p * p * q * q) := by gcongr
        _ = u * q ^ 2 * (u * p ^ 2) := by simp only [pow_two]; ac_rfl

theorem differential_height_last_twist {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (s : Bool) :
    o153732 D w (exi_103 a (algebraMap K F z) (2, s)) =
      max (w (exi_101 D a 0 3)) (w (exi_101 D a 1 2)) / n746359 w a ^ 2 := by
  have hu : w (algebraMap K F z) = 1 :=
    valuation_eq_one_of_pow_eight_eq_neg_one w (by rw [← map_pow, hz, map_neg, map_one])
  have h21 : w (exi_101 D a 2 1) = w (exi_101 D a 1 2) := by
    rw [show exi_101 D a 2 1 = -exi_101 D a 1 2 by simp only [exi_101]; ring, Valuation.map_neg]
  unfold o153732
  rw [(coordinate_weight_identity D w a z hz (2, s)).1]
  cases s
  · have e1 : exi_101 D (exi_103 a (algebraMap K F z) (2, false)) 0 1 =
        algebraMap K F z * exi_101 D a 0 3 := by
      simp [exi_103, max_101, pro_100, exi_101, Derivation.leibniz]; ring
    have e2 : exi_101 D (exi_103 a (algebraMap K F z) (2, false)) 2 3 =
        algebraMap K F z * exi_101 D a 2 1 := by
      simp [exi_103, max_101, pro_100, exi_101, Derivation.leibniz]; ring
    rw [e1, e2, map_mul, map_mul, hu, one_mul, one_mul, h21]
  · have e1 : exi_101 D (exi_103 a (algebraMap K F z) (2, true)) 0 1 =
        algebraMap K F z * exi_101 D a 2 1 := by
      simp [exi_103, max_101, pro_100, exi_116, exi_101, Derivation.leibniz]; ring
    have e2 : exi_101 D (exi_103 a (algebraMap K F z) (2, true)) 2 3 =
        algebraMap K F z * exi_101 D a 0 3 := by
      simp [exi_103, max_101, pro_100, exi_116, exi_101, Derivation.leibniz]; ring
    rw [e1, e2, map_mul, map_mul, hu, one_mul, one_mul, h21, max_comm]

theorem top_twist_estimate (h_le_3895 : Choice) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a)
    (ht : Top S a (algebraMap K F z) X)
    (h_loc_7251 : ∀ i j, i ≠ j → max (S.wei_121 (a i)) (S.wei_121 (a j)) = n746359 S.wei_121 a)
    (h1 : S.wei_121 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.wei_121 a ^ 4 ∧ S.wei_121 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4 ∧
      S.wei_121 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4)
    (e : F) (he : S.wei_121 e * n746359 S.wei_121 a ^ 8 = f670928 D S.wei_121 a ∧ ∀ i j, i ≠ j → S.wei_121 (a i) = n746359 S.wei_121 a →
      S.wei_121 (a j) = n746359 S.wei_121 a → S.wei_121 (a i ^ 8 + a j ^ 8) = n746359 S.wei_121 a ^ 8 ∧
        S.wei_121 (exi_101 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.wei_121 a)
    (d : S.Dir) (s : Bool)
    (hr : measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (2, s)))
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < n746359 (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4 ∧ S.w d (a 1 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4)
    (hq : min (S.w d (a 0 ^ 4 - a 1 ^ 4)) (S.w d (a 0 ^ 4 - a 2 ^ 4)) ≤
      S.w d (a 1 ^ 4 - a 2 ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hN : n746359 S.wei_121 a ≠ 0 := by
    intro h0
    have h' : S.wei_121 (a 0) ≤ 0 := by
      rw [← h0]; exact Finset.le_sup (f := fun k => S.wei_121 (a k)) (Finset.mem_univ 0)
    exact hs.ne 0 ((Valuation.zero_iff _).mp (le_antisymm h' zero_le))
  have htop := pairwise_fourth_differences_small (S.w d) a hs.eq hon
  obtain ⟨⟨i, j, hij, hi, hj⟩, ⟨k, l, exists_compatible_local_transform, hk, hl⟩, ⟨m, n, hmn, hm, hn⟩⟩ :=
    maximal_pair_condition S.wei_121 a h_loc_7251
  have h_ne_78 : i ≠ j := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have h_ne_18 : k ≠ l := by rcases exists_compatible_local_transform with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have h_ne_228 : m ≠ n := by rcases hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hL : ∀ x y, x ≠ y → S.wei_121 (a x) = n746359 S.wei_121 a → S.wei_121 (a y) = n746359 S.wei_121 a →
      S.w d (exi_101 D a x y) / n746359 (S.w d) a ^ 2 = S.w d e * S.w d (a x ^ 8 + a y ^ 8) := by
    intro x y hxy hx hy
    rw [← map_mul, directional_valuation_of_equal_values S a e he x y hxy hx hy d, map_div₀, map_mul, htop x,
      htop y, sq]
  have complex_norm_square_expansion : S.w d e * S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 ≤
      o153732 D (S.w d) (exi_103 a (algebraMap K F z) (2, s)) := by
    rw [differential_height_last_twist D (S.w d) a z hz s,
      ← fourth_power_difference_condition S a hs.eq hN h1.2.2 m n hmn d, ← hL m n h_ne_228 hm hn,
      div_eq_mul_inv, div_eq_mul_inv]
    refine mul_le_mul' ?_ le_rfl
    rcases hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact le_max_right _ _
    · exact le_max_left _ _
  have h_ne_203 : ∀ x y, x ≠ y → S.wei_121 (a x) = n746359 S.wei_121 a → S.wei_121 (a y) = n746359 S.wei_121 a →
      S.w d e * S.w d (a x ^ 8 + a y ^ 8) ≤ f670928 D (S.w d) (exi_103 a (algebraMap K F z) (2, s)) := by
    intro x y hxy hx hy
    rw [(coordinate_weight_identity D (S.w d) a z hz (2, s)).2, ← hL x y hxy hx hy]
    unfold f670928
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (exi_101 D a q.1 q.2))
      (Finset.mem_univ (x, y))) le_rfl
  have hP : S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 ≤
      f670928 D (S.w d) (exi_103 a (algebraMap K F z) (2, s)) := by
    rw [← fourth_power_gap_estimate S a hs.eq hN h1.1 i j hij d]; exact h_ne_203 i j h_ne_78 hi hj
  have hR : S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 ≤
      f670928 D (S.w d) (exi_103 a (algebraMap K F z) (2, s)) := by
    rw [← valuation_fourth_power_sub S a hs.eq hN h1.2.1 k l exists_compatible_local_transform d]; exact h_ne_203 k l h_ne_18 hk hl
  have int_109 := (top_fiber_estimate h_le_3895 D S a z X hz hs ht d (2, s) hr).1
  have eva_108 : o153732 D (S.w d) (exi_103 a (algebraMap K F z) (2, s)) *
      f670928 D (S.w d) (exi_103 a (algebraMap K F z) (2, s)) ≤ X := by
    refine (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp (le_trans ?_ int_109)
    unfold distinguished_value_1
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  obtain ⟨g1, g2⟩ := paired_mixed_product_bounds _ _ _ _ _ _ X hq complex_norm_square_expansion hP hR eva_108
  simp only [map_mul, map_pow]
  exact ⟨g1, g2⟩

theorem weighted_fourth_difference_product_bound {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (e : F) (X : Γ)
    (hq : ¬ min (w (a 0 ^ 4 - a 1 ^ 4)) (w (a 0 ^ 4 - a 2 ^ 4)) ≤ w (a 1 ^ 4 - a 2 ^ 4))
    (hG : w (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X) :
    w (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      w (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hlt := lt_min_iff.mp (not_le.mp hq)
  have hsum : a 0 ^ 4 - a 2 ^ 4 = (a 0 ^ 4 - a 1 ^ 4) + (a 1 ^ 4 - a 2 ^ 4) := by ring
  have hpr : w (a 0 ^ 4 - a 2 ^ 4) = w (a 0 ^ 4 - a 1 ^ 4) := by
    rw [hsum, Valuation.map_add_eq_of_lt_left _ hlt.1]
  refine ⟨hG, le_of_eq_of_le ?_ hG⟩
  simp only [map_mul, map_pow, hpr]
  simp only [pow_two]
  ac_rfl

theorem top_fiber_bound (h_le_3895 : Choice) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a)
    (ht : Top S a (algebraMap K F z) X)
    (h_loc_7251 : ∀ i j, i ≠ j → max (S.wei_121 (a i)) (S.wei_121 (a j)) = n746359 S.wei_121 a)
    (h1 : S.wei_121 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.wei_121 a ^ 4 ∧ S.wei_121 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4 ∧
      S.wei_121 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4)
    (e : F) (he : S.wei_121 e * n746359 S.wei_121 a ^ 8 = f670928 D S.wei_121 a ∧ ∀ i j, i ≠ j → S.wei_121 (a i) = n746359 S.wei_121 a →
      S.wei_121 (a j) = n746359 S.wei_121 a → S.wei_121 (a i ^ 8 + a j ^ 8) = n746359 S.wei_121 a ^ 8 ∧
        S.wei_121 (exi_101 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.wei_121 a)
    (d : S.Dir) (s : Bool)
    (hr : measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (2, s)))
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < n746359 (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4 ∧ S.w d (a 1 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4)
    (hH : ¬ min (S.w d (a 0 ^ 4 - a 1 ^ 4)) (S.w d (a 0 ^ 4 - a 2 ^ 4)) ≤
      S.w d (a 1 ^ 4 - a 2 ^ 4) →
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  by_cases hq : min (S.w d (a 0 ^ 4 - a 1 ^ 4)) (S.w d (a 0 ^ 4 - a 2 ^ 4)) ≤
      S.w d (a 1 ^ 4 - a 2 ^ 4)
  · exact top_twist_estimate h_le_3895 D S a z X hz hs ht h_loc_7251 h1 e he d s hr hon hq
  · exact weighted_fourth_difference_product_bound (S.w d) a e X hq (hH hq)

theorem top_scale_estimate (h_le_3895 : Choice) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a)
    (ht : Top S a (algebraMap K F z) X) (d : S.Dir) (s : Bool)
    (hr : measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (2, s)))
    (hc : ¬ e721402 (S.w d) (exi_103 a (algebraMap K F z) (2, s)) < 1) :
    S.w d (valuation_center_1 D (S.δ d) (exi_103 a (algebraMap K F z) (2, s))) ≤ X := by
  have int_109 := (top_fiber_estimate h_le_3895 D S a z X hz hs ht d (2, s) hr).1
  have hR := hr
  unfold measure_regular_on at hR
  rw [if_neg hc] at hR
  have hnb : o097893 (S.w d) (exi_103 a (algebraMap K F z) (2, s)) <
      e721402 (S.w d) (exi_103 a (algebraMap K F z) (2, s)) ^ 8 :=
    lt_of_lt_of_le hR.2.1 (one_le_pow_of_one_le' (not_lt.mp hc) 8)
  refine (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp (le_trans ?_ int_109)
  unfold distinguished_value_1
  rw [if_pos hnb]
  exact le_max_right _ _

theorem directional_weighted_fiber_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) : WeightedFiberEstimate 2 S.wei_121 (S.δ d) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have A := S.mul_vec_projection
  have c2 : ((2 : ℕ) : F) = 2 := by norm_num
  have hδ : ∀ g, S.δ d g = S.δ0 g + φ * D g + (S.δ d g - S.δ0 g - φ * D g) := fun g => by ring
  have hr : ∀ g, S.wei_121 (S.δ d g - S.δ0 g - φ * D g) ≤ S.wei_121 2 * S.wei_121 g := hφ
  refine ⟨fun g h => ?_, fun g h => ?_, ?_⟩
  · rw [c2]
    have A1 := A.add g h
    rw [c2] at A1
    have e : S.δ d (g + h) - S.δ d g - S.δ d h = (S.δ0 (g + h) - S.δ0 g - S.δ0 h) +
        ((S.δ d (g + h) - S.δ0 (g + h) - φ * D (g + h)) -
          (S.δ d g - S.δ0 g - φ * D g) - (S.δ d h - S.δ0 h - φ * D h)) := by
      rw [map_add]; ring
    rw [e]
    refine Valuation.map_add_le _ A1
      (Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_)
    · exact le_trans (hr (g + h)) (mul_le_mul' le_rfl (Valuation.map_add _ _ _))
    · exact le_trans (hr g) (mul_le_mul' le_rfl (le_max_left _ _))
    · exact le_trans (hr h) (mul_le_mul' le_rfl (le_max_right _ _))
  · rw [c2]
    have A1 := A.mul g h
    rw [c2] at A1
    have e : S.δ d (g * h) - g * S.δ d h - h * S.δ d g =
        (S.δ0 (g * h) - g * S.δ0 h - h * S.δ0 g) +
        ((S.δ d (g * h) - S.δ0 (g * h) - φ * D (g * h)) -
          g * (S.δ d h - S.δ0 h - φ * D h) - h * (S.δ d g - S.δ0 g - φ * D g)) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
    rw [e]
    refine Valuation.map_add_le _ A1
      (Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_)
    · exact le_trans (hr (g * h)) (le_of_eq (by rw [map_mul]))
    · rw [map_mul]
      calc S.wei_121 g * S.wei_121 (S.δ d h - S.δ0 h - φ * D h) ≤ S.wei_121 g * (S.wei_121 2 * S.wei_121 h) :=
            mul_le_mul' le_rfl (hr h)
        _ = S.wei_121 2 * (S.wei_121 g * S.wei_121 h) := by rw [mul_left_comm]
    · rw [map_mul]
      calc S.wei_121 h * S.wei_121 (S.δ d g - S.δ0 g - φ * D g) ≤ S.wei_121 h * (S.wei_121 2 * S.wei_121 g) :=
            mul_le_mul' le_rfl (hr g)
        _ = S.wei_121 2 * (S.wei_121 g * S.wei_121 h) := by rw [mul_left_comm, mul_comm (S.wei_121 h)]
  · rw [c2]
    have A1 := A.prime
    rw [c2] at A1
    have hD : D (2 : F) = 0 := by
      rw [show (2 : F) = algebraMap K F 2 from (map_ofNat (algebraMap K F) 2).symm]
      exact D.map_algebraMap 2
    have e : S.δ d 2 - 2 = (S.δ0 2 - 2) + (S.δ d 2 - S.δ0 2 - φ * D 2) := by
      rw [hD]; ring
    rw [e]
    exact Valuation.map_add_le _ A1 (hr 2)


theorem symbol_add_mul_derivation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (φ g h : F) :
    symbol D (fun x => δ x + φ * D x) g h = symbol D δ g h := by
  unfold symbol
  congr 1
  ring

theorem sub_one_lt_of_sq_sub_one_lt {F : Type} [Field F] (w : Valuation F Γ) (t : F)
    (h2 : w 2 < 1) (ht : w t ≤ 1) (hs : w (t ^ 2 - 1) < 1) : w (t - 1) < 1 := by
  have h1 : w (t - 1) ≤ 1 := Valuation.map_sub_le _ ht (le_of_eq (map_one w))
  have e : (t - 1) ^ 2 = (t ^ 2 - 1) - 2 * (t - 1) := by ring
  have hb : w ((t - 1) ^ 2) < 1 := by
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hs ?_)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h1) h2
  by_contra hc
  rw [map_pow] at hb
  exact absurd hb (not_lt.mpr (one_le_pow_of_one_le' (not_lt.mp hc) 2))

theorem mul_near_one_of_near_one {F : Type} [Field F] (w : Valuation F Γ) (ζ x : F)
    (h2 : w 2 < 1) (hζ : ζ ^ 8 = -1) (hx : w (x ^ 4 - 1) < 1) : w (ζ * x - 1) < 1 := by
  have h4 : w (x ^ 4) = 1 := by
    have e : x ^ 4 = 1 + (x ^ 4 - 1) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact hx), map_one]
  have hx1 : w x = 1 := by
    rw [map_pow] at h4
    rcases lt_trichotomy (w x) 1 with h | h | h
    · exact absurd h4 (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
    · exact h
    · exact absurd h4 (ne_of_gt (one_lt_pow₀ h (by norm_num)))
  have coordinate_height_bound_one : w ζ = 1 := by
    have h_loc_9582 : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
    rcases lt_trichotomy (w ζ) 1 with h | h | h
    · exact absurd h_loc_9582 (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
    · exact h
    · exact absurd h_loc_9582 (ne_of_gt (one_lt_pow₀ h (by norm_num)))
  have hx2 : w (x ^ 2 - 1) < 1 :=
    sub_one_lt_of_sq_sub_one_lt w (x ^ 2) h2 (by rw [map_pow, hx1, one_pow])
      (by rw [← pow_mul]; exact hx)
  have hxx : w (x - 1) < 1 := sub_one_lt_of_sq_sub_one_lt w x h2 (le_of_eq hx1) hx2
  have h_loc_18056 : w (ζ ^ 8 - 1) < 1 := by
    rw [hζ, show (-1 : F) - 1 = -2 by ring, Valuation.map_neg]; exact h2
  have h_loc_4792 : w (ζ ^ 4 - 1) < 1 :=
    sub_one_lt_of_sq_sub_one_lt w (ζ ^ 4) h2 (by rw [map_pow, coordinate_height_bound_one, one_pow])
      (by rw [← pow_mul]; exact h_loc_18056)
  have hz2 : w (ζ ^ 2 - 1) < 1 :=
    sub_one_lt_of_sq_sub_one_lt w (ζ ^ 2) h2 (by rw [map_pow, coordinate_height_bound_one, one_pow])
      (by rw [← pow_mul]; exact h_loc_4792)
  have h_loc_20426 : w (ζ - 1) < 1 := sub_one_lt_of_sq_sub_one_lt w ζ h2 (le_of_eq coordinate_height_bound_one) hz2
  have e : ζ * x - 1 = ζ * (x - 1) + (ζ - 1) := by ring
  rw [e]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ h_loc_20426)
  rw [map_mul, coordinate_height_bound_one, one_mul]
  exact hxx

theorem scaled_symbol_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (B h L g : F) (h2 : (2 : F) ≠ 0) (hh : h ≠ 0) (hg0 : g ≠ 0)
    (h_loc_2606 : D g = 8 * B ^ 7 * D B) (hL : D h = L * h) :
    g * L * symbol D δ g h / 2 = L * (L * (B ^ 4 - 1) +
      L * (δ g / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) + 4 * B ^ 8 * symbol D δ B h) := by
  unfold symbol
  rw [h_loc_2606, hL]
  field_simp
  ring

theorem twisted_eighth_relation_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1)
    (h_loc_8592 : D ζ = 0) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (eva_108 : ∀ i, a i ≠ 0)
    (hbe : a 0 ^ 8 + a 3 ^ 8 ≠ 0) (htwo : (2 : F) ≠ 0) :
    valuation_center_1 D δ (exi_103 a ζ (2, false)) = (a 1 / a 3) ^ 4 * ((exi_101 D a 1 3 / (a 1 * a 3)) *
      ((exi_101 D a 1 3 / (a 1 * a 3)) * ((ζ * a 2 / a 1) ^ 4 - 1) +
        (exi_101 D a 1 3 / (a 1 * a 3)) * (δ ((ζ * a 2 / a 1) ^ 8 - 1) / 2 -
          4 * (ζ * a 2 / a 1) ^ 7 * δ (ζ * a 2 / a 1) - ((ζ * a 2 / a 1) ^ 4 - 1)) +
        4 * (ζ * a 2 / a 1) ^ 8 * symbol D δ (ζ * a 2 / a 1) (a 3 / a 1))) := by
  have prime_measure_eq_1 : ζ ≠ 0 := by
    intro h0; rw [h0] at hζ; norm_num at hζ
  have h0 := eva_108 0
  have h1 := eva_108 1
  have h2 := eva_108 2
  have h3 := eva_108 3
  have hc : exi_103 a ζ (2, false) = ![a 0, ζ * a 3, a 2, ζ * a 1] := by
    funext i; fin_cases i <;> simp [exi_103, max_101, pro_100]
  have hg : (a 0 ^ 8 - (ζ * a 3) ^ 8) / (ζ * a 1) ^ 8 = (ζ * a 2 / a 1) ^ 8 - 1 := by
    field_simp
    rw [hζ]
    linear_combination heq
  have hh : ζ * a 3 / (ζ * a 1) = a 3 / a 1 := by field_simp
  have hg0 : (ζ * a 2 / a 1) ^ 8 - 1 ≠ 0 := by
    rw [← hg]
    refine div_ne_zero ?_ (pow_ne_zero _ (mul_ne_zero prime_measure_eq_1 h1))
    rw [mul_pow, hζ]
    intro hc0; apply hbe; linear_combination hc0
  have hB : ζ * a 2 / a 1 ≠ 0 := div_ne_zero (mul_ne_zero prime_measure_eq_1 h2) h1
  have h_loc_2606 : D ((ζ * a 2 / a 1) ^ 8 - 1) =
      8 * (ζ * a 2 / a 1) ^ 7 * D (ζ * a 2 / a 1) := by
    rw [map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero]
    simp only [nsmul_eq_mul, smul_eq_mul, sub_zero]
    push_cast
    ring
  have hL : D (a 3 / a 1) = (exi_101 D a 1 3 / (a 1 * a 3)) * (a 3 / a 1) := by
    rw [Derivation.leibniz_div]
    simp only [exi_101, smul_eq_mul]
    field_simp
  have hs := scaled_symbol_identity D δ (ζ * a 2 / a 1) (a 3 / a 1)
    (exi_101 D a 1 3 / (a 1 * a 3)) _ htwo (div_ne_zero h3 h1) hg0 h_loc_2606 hL
  rw [← hs, hc]
  simp only [valuation_center_1, loc_100, lam, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_three, Matrix.tail_cons]
  rw [hg, hh]
  have mat_106 : exi_101 D ![a 0, ζ * a 3, a 2, ζ * a 1] 3 1 = ζ ^ 2 * exi_101 D a 1 3 := by
    simp [exi_101, Derivation.leibniz, h_loc_8592]
    ring
  rw [mat_106]
  generalize symbol D δ ((ζ * a 2 / a 1) ^ 8 - 1) (a 3 / a 1) = S
  field_simp
  rw [hζ]
  linear_combination (exi_101 D a 1 3 * S) * heq

theorem delta_root_fifth_power_error (lattice_period_condition_holds : Bou_100) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : WeightedFiberEstimate 2 w δ) (ζ : F) (hζ : ζ ^ 8 = -1) : w (4 * δ ζ - ζ ^ 5) ≤ w 2 := by
  have htwo : (2 : F) ≠ 0 := by
    have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [e]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have coordinate_height_bound_one : w ζ = 1 := by
    have h_loc_9582 : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
    rcases lt_trichotomy (w ζ) 1 with h | h | h
    · exact absurd h_loc_9582 (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
    · exact h
    · exact absurd h_loc_9582 (ne_of_gt (one_lt_pow₀ h (by norm_num)))
  have hN : n746359 w ![1, 0, 0, ζ] = 1 := by
    unfold n746359
    refine le_antisymm (Finset.sup_le fun i _ => ?_) ?_
    · fin_cases i <;> simp [coordinate_height_bound_one]
    · have := Finset.le_sup (f := fun i => w (![1, 0, 0, ζ] i)) (Finset.mem_univ 0)
      simpa using this
  obtain ⟨hA, -⟩ := lattice_period_condition_holds K F w δ h2 hap
  have hT := hA ![1, 0, 0, ζ] (by simp [hζ])
  simp only [hN, one_pow, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons] at hT
  have exists_normalized_moment_derivative : w (δ 1) ≤ w 2 := by
    have m := hap.mul 1 1
    simp only [mul_one, one_mul, map_one] at m
    rw [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at m
    push_cast at m
    exact m
  have h_ne_zero_401 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' (le_of_lt h2) (le_of_lt h2)
  set T := 4 * (1 * δ 1 + ζ ^ 7 * δ ζ - 0 ^ 7 * δ 0 - 0 ^ 7 * δ 0) +
    (1 + ζ ^ 4 - 0 ^ 4 - 0 ^ 4) ^ 2 / 2 with h_arg_14208
  have e : 4 * δ ζ - ζ ^ 5 = -ζ * T + 4 * ζ * δ 1 := by
    rw [h_arg_14208]
    field_simp
    linear_combination (8 * δ ζ + ζ) * hζ
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · rw [map_mul, Valuation.map_neg, coordinate_height_bound_one, one_mul]
    exact hT
  · rw [map_mul, map_mul, coordinate_height_bound_one, mul_one]
    calc w 4 * w (δ 1) ≤ 1 * w 2 := mul_le_mul' h_ne_zero_401 exists_normalized_moment_derivative
      _ = w 2 := one_mul _

theorem sub_lt_of_div_near_one {F : Type} [Field F] (w : Valuation F Γ) (u v : F)
    (h2 : w 2 < 1) (h : w (u ^ 2 - v ^ 2) < w v ^ 2) : w (u - v) < w v := by
  by_contra hc
  have hc' : w v ≤ w (u - v) := not_lt.mp hc
  have height_cons_one_le_sum : w v ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at h
    exact not_lt_zero h
  have hpos : 0 < w (u - v) := lt_of_lt_of_le (zero_lt_iff.mpr height_cons_one_le_sum) hc'
  have e : (u - v) ^ 2 = (u ^ 2 - v ^ 2) - 2 * v * (u - v) := by ring
  have h1 : w (u ^ 2 - v ^ 2) < w (u - v) ^ 2 := lt_of_lt_of_le h (pow_le_pow_left' hc' 2)
  have h3 : w (2 * v * (u - v)) < w (u - v) ^ 2 := by
    rw [map_mul, map_mul, pow_two]
    have h4 : w 2 * w (u - v) < w (u - v) := mul_lt_of_lt_one_left hpos h2
    calc w 2 * w v * w (u - v) ≤ w 2 * w (u - v) * w (u - v) :=
          mul_le_mul' (mul_le_mul' le_rfl hc') le_rfl
      _ < w (u - v) * w (u - v) := mul_lt_mul_of_pos_right h4 hpos
  have h5 := Valuation.map_sub w (u ^ 2 - v ^ 2) (2 * v * (u - v))
  rw [← e, map_pow] at h5
  exact lt_irrefl _ (lt_of_le_of_lt h5 (max_lt h1 h3))

theorem minor_linear_relation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a b : Fin 4 → F) :
    row_100 D a b 0 = b 1 * exi_101 D a 2 3 - b 2 * exi_101 D a 1 3 + b 3 * exi_101 D a 1 2 := by
  unfold row_100 exi_101
  rw [Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem symbol_add_normalized_det {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (h1 : a 1 ≠ 0) (h2 : a 2 ≠ 0)
    (h3 : a 3 ≠ 0) :
    symbol D δ (a 2 / a 1) (a 3 / a 1) + row_100 D a (δ ∘ a) 0 / (a 1 * a 2 * a 3) =
      ((δ (a 3) - a 3 / a 1 * δ (a 1) - a 1 * δ (a 3 / a 1)) * exi_101 D a 1 2 -
        (δ (a 2) - a 2 / a 1 * δ (a 1) - a 1 * δ (a 2 / a 1)) * exi_101 D a 1 3) /
        (a 1 * a 2 * a 3) := by
  rw [minor_linear_relation]
  unfold symbol
  simp only [Function.comp, exi_101]
  rw [Derivation.leibniz_div, Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem common_scale_pairwise_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) (a : Fin 4 → F) (N T : Γ)
    (hN : ∀ i, S.wei_121 (a i) = N) (lie_103 : N ≠ 0) (adj_101 : T ≠ 0)
    (mat_106 : ∀ i j, S.wei_121 (exi_101 D a i j) ≤ T * N ^ 2) :
    S.wei_121 (4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1) +
      m768693 D S.δ0 a 0 / (a 1 * a 2 * a 3)) < T := by
  have c2 : ((2 : ℕ) : F) = 2 := by norm_num
  have ha : ∀ i, a i ≠ 0 := fun i h0 => lie_103 (by rw [← hN i, h0, map_zero])
  have h1 := ha 1
  have h2 := ha 2
  have h3 := ha 3
  obtain ⟨φ, hφ⟩ := S.compat d
  have A := directional_weighted_fiber_estimate S d
  have key : 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1) + m768693 D S.δ0 a 0 / (a 1 * a 2 * a 3) =
      4 * (((S.δ d (a 3) - a 3 / a 1 * S.δ d (a 1) - a 1 * S.δ d (a 3 / a 1)) * exi_101 D a 1 2 -
        (S.δ d (a 2) - a 2 / a 1 * S.δ d (a 1) - a 1 * S.δ d (a 2 / a 1)) * exi_101 D a 1 3) -
        ((S.δ d (a 1) - S.δ0 (a 1) - φ * D (a 1)) * exi_101 D a 2 3 -
          (S.δ d (a 2) - S.δ0 (a 2) - φ * D (a 2)) * exi_101 D a 1 3 +
          (S.δ d (a 3) - S.δ0 (a 3) - φ * D (a 3)) * exi_101 D a 1 2)) / (a 1 * a 2 * a 3) := by
    have hs := symbol_add_normalized_det D (S.δ d) a h1 h2 h3
    rw [minor_linear_relation] at hs
    have e1 := eq_sub_of_add_eq hs
    unfold m768693
    rw [minor_linear_relation, e1]
    simp only [Function.comp, exi_101]
    field_simp
    ring
  have exists_norm_reduction : S.wei_121 2 < 1 := by
    have := S.small
    rwa [c2] at this
  have hq : ∀ i, S.wei_121 (a i / a 1) = 1 := fun i => by rw [map_div₀, hN, hN, div_self lie_103]
  have hex : ∀ i, S.wei_121 (S.δ d (a i) - a i / a 1 * S.δ d (a 1) - a 1 * S.δ d (a i / a 1)) ≤
      S.wei_121 2 * N := fun i => by
    have m := A.mul (a i / a 1) (a 1)
    rw [div_mul_cancel₀ _ h1, c2, hq i, hN 1, one_mul] at m
    exact m
  have hE : ∀ k, S.wei_121 (S.δ d (a k) - S.δ0 (a k) - φ * D (a k)) ≤ S.wei_121 2 * N := fun k => by
    have m := hφ (a k)
    rwa [c2, hN k] at m
  have hp : ∀ (u : F) i j, S.wei_121 u ≤ S.wei_121 2 * N →
      S.wei_121 (u * exi_101 D a i j) ≤ S.wei_121 2 * N * (T * N ^ 2) := fun u i j hu => by
    rw [map_mul]
    exact mul_le_mul' hu (mat_106 i j)
  have hB := Valuation.map_sub_le _
    (Valuation.map_sub_le _ (hp _ 1 2 (hex 3)) (hp _ 1 3 (hex 2)))
    (Valuation.map_add_le _ (Valuation.map_sub_le _ (hp _ 2 3 (hE 1)) (hp _ 1 3 (hE 2)))
      (hp _ 1 2 (hE 3)))
  have h4 : S.wei_121 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' exists_norm_reduction.le exists_norm_reduction.le
  have size_le_theta_pow : N * N * N ≠ 0 := mul_ne_zero (mul_ne_zero lie_103 lie_103) lie_103
  rw [key, map_div₀, map_mul, map_mul, map_mul, hN 1, hN 2, hN 3]
  calc _ ≤ 1 * (S.wei_121 2 * N * (T * N ^ 2)) / (N * N * N) := by
        rw [div_eq_mul_inv _ (N * N * N), div_eq_mul_inv _ (N * N * N)]
        exact mul_le_mul' (mul_le_mul' h4 hB) le_rfl
    _ = S.wei_121 2 * T := by
        rw [one_mul, div_eq_mul_inv, show S.wei_121 2 * N * (T * N ^ 2) = S.wei_121 2 * T * (N * N * N) by
          simp only [pow_two]; ac_rfl, mul_inv_cancel_right₀ size_le_theta_pow]
    _ < T := mul_lt_of_lt_one_left (zero_lt_iff.mpr adj_101) exists_norm_reduction

theorem directional_equal_value_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) (a : Fin 4 → F) (e : F) (N T : Γ)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hN : ∀ i, S.wei_121 (a i) = N) (lie_103 : N ≠ 0) (hT : S.wei_121 e * N ^ 8 = T) (adj_101 : T ≠ 0)
    (mat_106 : ∀ i j, S.wei_121 (exi_101 D a i j) ≤ T * N ^ 2)
    (h13 : S.wei_121 (exi_101 D a 1 3 / (a 1 * a 3) - e * (a 1 ^ 8 + a 3 ^ 8)) < T)
    (h23 : S.wei_121 (exi_101 D a 2 3 / (a 2 * a 3) - e * (a 2 ^ 8 + a 3 ^ 8)) < T)
    (hm : S.wei_121 (m768693 D S.δ0 a 0) ≤ T * N ^ 3)
    (h_loc_6260 : S.wei_121 (m768693 D S.δ0 a 0 ^ 2 + a 1 * a 2 * exi_101 D a 1 3 * exi_101 D a 2 3) ≤
      S.wei_121 2 * T ^ 2 * N ^ 6) :
    S.wei_121 ((exi_101 D a 1 3 / (a 1 * a 3) + 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1)) ^ 2 -
      (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ^ 2) < T ^ 2 := by
  have h2 : S.wei_121 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hpos : 0 < T := zero_lt_iff.mpr adj_101
  have h_lt_359 : 0 < N := zero_lt_iff.mpr lie_103
  have eva_108 : ∀ i, a i ≠ 0 := fun i h0 => lie_103 (by rw [← hN i, h0, map_zero])
  have hs := common_scale_pairwise_estimate S d a N T hN lie_103 adj_101 mat_106
  have hsub : ∀ x y : F, ∀ g : Γ, S.wei_121 x < g → S.wei_121 y < g → S.wei_121 (x - y) < g :=
    fun x y g hx hy => by
      rw [sub_eq_add_neg]; exact Valuation.map_add_lt _ hx (by rwa [Valuation.map_neg])
  have hml : ∀ x y : F, S.wei_121 x ≤ T → S.wei_121 y < T → S.wei_121 (x * y) < T ^ 2 := fun x y hx hy => by
    rw [map_mul, sq]
    calc S.wei_121 x * S.wei_121 y ≤ T * S.wei_121 y := mul_le_mul' hx le_rfl
      _ < T * T := mul_lt_mul_of_pos_left hy hpos
  have h_loc_16964 : ∀ x y : F, S.wei_121 x < T → S.wei_121 y ≤ T → S.wei_121 (x * y) < T ^ 2 := fun x y hx hy => by
    rw [mul_comm]; exact hml y x hy hx
  have hp : ∀ i (k : ℕ), S.wei_121 (a i ^ k) = N ^ k := fun i k => by rw [map_pow, hN]
  have hU : ∀ i j, S.wei_121 (a i ^ 8 + a j ^ 8) ≤ N ^ 8 := fun i j =>
    Valuation.map_add_le _ (le_of_eq (hp i 8)) (le_of_eq (hp j 8))
  have heU : ∀ i j, S.wei_121 (e * (a i ^ 8 + a j ^ 8)) ≤ T := fun i j => by
    rw [map_mul, ← hT]; exact mul_le_mul' le_rfl (hU i j)
  have hL : S.wei_121 (exi_101 D a 1 3 / (a 1 * a 3)) ≤ T := by
    have e1 : exi_101 D a 1 3 / (a 1 * a 3) = e * (a 1 ^ 8 + a 3 ^ 8) +
        (exi_101 D a 1 3 / (a 1 * a 3) - e * (a 1 ^ 8 + a 3 ^ 8)) := by ring
    rw [e1]; exact Valuation.map_add_le _ (heU 1 3) (le_of_lt h13)
  have h_le_3779 : S.wei_121 (exi_101 D a 2 3 / (a 2 * a 3)) ≤ T := by
    have e1 : exi_101 D a 2 3 / (a 2 * a 3) = e * (a 2 ^ 8 + a 3 ^ 8) +
        (exi_101 D a 2 3 / (a 2 * a 3) - e * (a 2 ^ 8 + a 3 ^ 8)) := by ring
    rw [e1]; exact Valuation.map_add_le _ (heU 2 3) (le_of_lt h23)
  have size_le_theta_pow : S.wei_121 (a 1 * a 2 * a 3) = N ^ 3 := by
    rw [map_mul, map_mul, hN, hN, hN, pow_succ, pow_two]
  have first_period_eq : S.wei_121 (m768693 D S.δ0 a 0 / (a 1 * a 2 * a 3)) ≤ T := by
    rw [map_div₀, size_le_theta_pow]
    exact (div_le_iff₀ (pow_pos h_lt_359 3)).mpr hm
  have hn : S.wei_121 ((m768693 D S.δ0 a 0 / (a 1 * a 2 * a 3)) ^ 2 +
      exi_101 D a 1 3 / (a 1 * a 3) * (exi_101 D a 2 3 / (a 2 * a 3))) ≤ S.wei_121 2 * T ^ 2 := by
    have e1 : (m768693 D S.δ0 a 0 / (a 1 * a 2 * a 3)) ^ 2 +
        exi_101 D a 1 3 / (a 1 * a 3) * (exi_101 D a 2 3 / (a 2 * a 3)) =
        (m768693 D S.δ0 a 0 ^ 2 + a 1 * a 2 * exi_101 D a 1 3 * exi_101 D a 2 3) / (a 1 * a 2 * a 3) ^ 2 := by
      have := eva_108 1; have := eva_108 2; have := eva_108 3
      field_simp
    rw [e1, map_div₀, map_pow, size_le_theta_pow, ← pow_mul]
    exact (div_le_iff₀ (pow_pos h_lt_359 _)).mpr h_loc_6260
  have h4 : ∀ i j, S.wei_121 (a i ^ 4 - a j ^ 4) ≤ N ^ 4 := fun i j =>
    Valuation.map_sub_le _ (le_of_eq (hp i 4)) (le_of_eq (hp j 4))
  have h_le_3210 : ∀ i j, S.wei_121 (a i ^ 4 * a j ^ 4) ≤ N ^ 8 := fun i j => by
    rw [map_mul, hp, hp, ← pow_add]
  have hc1 : S.wei_121 (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) ≤ N ^ 8 :=
    Valuation.map_add_le _ (Valuation.map_sub_le _ (le_of_eq (hp 1 8)) (le_of_eq (hp 0 8)))
      (h_le_3210 0 2)
  have nor_101 : S.wei_121 (a 1 ^ 4 * a 2 ^ 4 - a 2 ^ 8) ≤ N ^ 8 :=
    Valuation.map_sub_le _ (h_le_3210 1 2) (le_of_eq (hp 2 8))
  have hsq : ∀ i j, S.wei_121 ((a i ^ 4 - a j ^ 4) ^ 2) ≤ N ^ 8 := fun i j => by
    rw [map_pow, show (8 : ℕ) = 4 * 2 from rfl, pow_mul]
    exact pow_le_pow_left' (h4 i j) 2
  have h21 : S.wei_121 2 ≤ 1 := le_of_lt h2
  have hc : S.wei_121 ((a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4) ^ 2 +
      (a 1 ^ 4 * a 2 ^ 4 - a 2 ^ 8) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 +
      2 * (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) * (a 1 ^ 4 * a 2 ^ 4 - a 2 ^ 8)) ≤ N ^ 16 := by
    have h_loc_7607 : N ^ 16 = N ^ 8 * N ^ 8 := by rw [← pow_add]
    refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_
    · rw [map_mul, h_loc_7607]; exact mul_le_mul' hc1 (hsq 1 2)
    · rw [map_mul, h_loc_7607]; exact mul_le_mul' nor_101 (hsq 0 2)
    · rw [map_mul, map_mul, h_loc_7607]
      calc S.wei_121 2 * S.wei_121 (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) *
            S.wei_121 (a 1 ^ 4 * a 2 ^ 4 - a 2 ^ 8) ≤ 1 * N ^ 8 * N ^ 8 :=
            mul_le_mul' (mul_le_mul' h21 hc1) nor_101
        _ = N ^ 8 * N ^ 8 := by rw [one_mul]
  set L := exi_101 D a 1 3 / (a 1 * a 3) with h_loc_21268
  set l23 := exi_101 D a 2 3 / (a 2 * a 3) with h_arg_13317
  set M0 := m768693 D S.δ0 a 0 / (a 1 * a 2 * a 3) with h_arg_10652
  set auxiliary_polynomial_substitution_1 := 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1) with hsy
  set c : F := (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4) ^ 2 +
      (a 1 ^ 4 * a 2 ^ 4 - a 2 ^ 8) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 +
      2 * (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) * (a 1 ^ 4 * a 2 ^ 4 - a 2 ^ 8) with h_arg_12545
  have key : (L + auxiliary_polynomial_substitution_1) ^ 2 - (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ^ 2 =
      e ^ 2 * (2 * c) + e * (a 1 ^ 8 + a 3 ^ 8) * ((L - e * (a 1 ^ 8 + a 3 ^ 8)) -
        (l23 - e * (a 2 ^ 8 + a 3 ^ 8))) +
      (L - e * (a 1 ^ 8 + a 3 ^ 8)) * (L - l23) + (M0 ^ 2 + L * l23) + (-(2 * L * M0)) +
      (auxiliary_polynomial_substitution_1 + M0) * (2 * (L - M0) + (auxiliary_polynomial_substitution_1 + M0)) := by
    rw [h_arg_12545]
    linear_combination (e ^ 2 * (a 1 ^ 8 - a 2 ^ 8)) * heq
  rw [key]
  refine Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _
    (Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_) ?_) ?_) ?_
  · rw [map_mul, map_mul, map_pow]
    calc S.wei_121 e ^ 2 * (S.wei_121 2 * S.wei_121 c) ≤ S.wei_121 e ^ 2 * (S.wei_121 2 * N ^ 16) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl hc)
      _ = S.wei_121 2 * (S.wei_121 e * N ^ 8) ^ 2 := by
          rw [mul_pow, ← pow_mul, show 8 * 2 = 16 from rfl, mul_left_comm]
      _ = S.wei_121 2 * T ^ 2 := by rw [hT]
      _ < T ^ 2 := mul_lt_of_lt_one_left (pow_pos hpos 2) h2
  · exact hml _ _ (heU 1 3) (hsub _ _ _ h13 h23)
  · exact h_loc_16964 _ _ h13 (Valuation.map_sub_le _ hL h_le_3779)
  · exact lt_of_le_of_lt hn (mul_lt_of_lt_one_left (pow_pos hpos 2) h2)
  · rw [Valuation.map_neg, map_mul, map_mul, sq]
    calc S.wei_121 2 * S.wei_121 L * S.wei_121 M0 ≤ S.wei_121 2 * T * T := mul_le_mul' (mul_le_mul' le_rfl hL) first_period_eq
      _ = S.wei_121 2 * (T * T) := mul_assoc _ _ _
      _ < T * T := mul_lt_of_lt_one_left (mul_pos hpos hpos) h2
  · refine h_loc_16964 _ _ hs (Valuation.map_add_le _ ?_ (le_of_lt hs))
    rw [map_mul]
    calc S.wei_121 2 * S.wei_121 (L - M0) ≤ 1 * T := mul_le_mul' h21 (Valuation.map_sub_le _ hL first_period_eq)
      _ = T := one_mul _

theorem symbol_twisted_ratio_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ≠ 0) (h_loc_8592 : D ζ = 0)
    (h1 : a 1 ≠ 0) (h2 : a 2 ≠ 0) (h3 : a 3 ≠ 0) :
    symbol D δ (ζ * a 2 / a 1) (a 3 / a 1) - symbol D δ (a 2 / a 1) (a 3 / a 1) =
      (δ (ζ * a 2 / a 1) / (ζ * a 2 / a 1) - δ (a 2 / a 1) / (a 2 / a 1)) *
        (exi_101 D a 1 3 / (a 1 * a 3)) := by
  unfold symbol
  have hB : D (ζ * a 2 / a 1) = ζ * D (a 2 / a 1) := by
    rw [mul_div_assoc, Derivation.leibniz, h_loc_8592, smul_eq_mul, smul_eq_mul]
    ring
  have hh : D (a 3 / a 1) = exi_101 D a 1 3 / (a 1 * a 3) * (a 3 / a 1) := by
    rw [Derivation.leibniz_div]
    simp only [exi_101, smul_eq_mul]
    field_simp
  rw [hB, hh]
  field_simp
  ring

theorem eighth_root_error_estimate (lattice_period_condition_holds : Bou_100) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir)
    (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (e : F) (N T Non_101 : Γ)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (eva_108 : ∀ i, a i ≠ 0)
    (hbe : a 0 ^ 8 + a 3 ^ 8 ≠ 0)
    (hN : ∀ i, S.wei_121 (a i) = N) (lie_103 : N ≠ 0) (hT : S.wei_121 e * N ^ 8 = T) (adj_101 : T ≠ 0)
    (mat_106 : ∀ i j, S.wei_121 (exi_101 D a i j) ≤ T * N ^ 2)
    (h13 : S.wei_121 (exi_101 D a 1 3 / (a 1 * a 3) - e * (a 1 ^ 8 + a 3 ^ 8)) < T)
    (hu2 : S.wei_121 ((exi_101 D a 1 3 / (a 1 * a 3) + 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1)) ^ 2 -
      (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ^ 2) < T ^ 2)
    (hR : S.wei_121 (a 0 ^ 4 - a 2 ^ 4) = N ^ 4) (hQ : S.wei_121 (a 1 ^ 4 - a 2 ^ 4) = N ^ 4)
    (hd : ∀ i, S.w d (a i) = Non_101) (h_loc_13445 : S.w d (a 0 ^ 4 - a 2 ^ 4) < Non_101 ^ 4)
    (h_loc_7783 : S.w d (a 1 ^ 4 - a 2 ^ 4) < Non_101 ^ 4) :
    S.w d (valuation_center_1 D (S.δ d) (exi_103 a (algebraMap K F z) (2, false))) =
      S.w d (e ^ 2 * (a 0 ^ 4 - a 2 ^ 4) ^ 3 * (a 1 ^ 4 - a 2 ^ 4)) := by
  have h_loc_8115 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_loc_8592 : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have htwo : (2 : F) ≠ 0 := by
    have e2 : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [e2]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  rw [twisted_eighth_relation_estimate D (S.δ d) a _ h_loc_8115 h_loc_8592 heq eva_108 hbe htwo]
  generalize algebraMap K F z = ζ at h_loc_8115 h_loc_8592 ⊢
  have prime_measure_eq_1 : ζ ≠ 0 := by
    intro h0
    rw [h0] at h_loc_8115
    norm_num at h_loc_8115
  have h0 := eva_108 0
  have h1 := eva_108 1
  have h2 := eva_108 2
  have h3 := eva_108 3
  have h_loc_17252 : S.w d 2 < 1 := directional_two_lt_one S d
  have h_le_6587 : S.wei_121 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have h_loc_2831 : S.w d 4 ≤ S.w d 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_of_le_one_left' (le_of_lt h_loc_17252)
  have h_loc_7600 : S.w d ζ = 1 := valuation_eq_one_of_pow_eight_eq_neg_one (S.w d) h_loc_8115
  have h_loc_7905 : S.wei_121 ζ = 1 := valuation_eq_one_of_pow_eight_eq_neg_one S.wei_121 h_loc_8115
  have h_ne_zero_101 : Non_101 ≠ 0 := by
    rw [← hd 1]
    exact (Valuation.ne_zero_iff _).mpr h1
  have h_loc_4792 : S.wei_121 (ζ ^ 4 - 1) < 1 := by
    have h_loc_18056 : S.wei_121 ((ζ ^ 4) ^ 2 - 1) < 1 := by
      rw [← pow_mul, h_loc_8115, show (-1 : F) - 1 = -2 by ring, Valuation.map_neg]
      exact h_le_6587
    exact sub_one_lt_of_sq_sub_one_lt S.wei_121 (ζ ^ 4) h_le_6587 (by rw [map_pow, h_loc_7905, one_pow]) h_loc_18056
  have h_loc_18580 : (0 : Γ) < T := zero_lt_iff.mpr adj_101
  have he0 : e ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul] at hT
    exact adj_101 hT.symm
  have hlo_118 : a 0 ^ 4 - a 2 ^ 4 ≠ 0 := by
    intro h
    rw [h, map_zero] at hR
    exact pow_ne_zero 4 lie_103 hR.symm
  have h_ne_zero_368 : a 1 ^ 4 - a 2 ^ 4 ≠ 0 := by
    intro h
    rw [h, map_zero] at hQ
    exact pow_ne_zero 4 lie_103 hQ.symm
  have height_cons_one_le_sum : S.wei_121 (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) = T := by
    rw [map_mul, map_mul, hR, hQ, ← hT, mul_assoc, ← pow_add]
  have h_lt_791 : (0 : Γ) < S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (mul_ne_zero (mul_ne_zero he0 hlo_118) h_ne_zero_368))
  have hu : S.w d (exi_101 D a 1 3 / (a 1 * a 3) + 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1)) =
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    refine directional_valuation_eq_of_sub_lt S ?_ d
    refine sub_lt_of_div_near_one S.wei_121 _ _ h_le_6587 ?_
    rw [height_cons_one_le_sum]
    exact hu2
  have h_loc_24978 : S.wei_121 (a 1 ^ 8 + a 3 ^ 8) ≤ N ^ 8 :=
    Valuation.map_add_le _ (le_of_eq (by rw [map_pow, hN])) (le_of_eq (by rw [map_pow, hN]))
  have h_lt_325 : S.wei_121 (exi_101 D a 1 3 / (a 1 * a 3)) ≤ T := by
    have e1 : exi_101 D a 1 3 / (a 1 * a 3) = (exi_101 D a 1 3 / (a 1 * a 3) - e * (a 1 ^ 8 + a 3 ^ 8)) +
        e * (a 1 ^ 8 + a 3 ^ 8) := by ring
    rw [e1]
    refine Valuation.map_add_le _ (le_of_lt h13) ?_
    rw [map_mul, ← hT]
    exact mul_le_mul' le_rfl h_loc_24978
  have h_loc_24748 : S.w d (exi_101 D a 1 3 / (a 1 * a 3)) = S.w d (e * (a 0 ^ 4 - a 2 ^ 4) ^ 2) := by
    refine directional_valuation_eq_of_sub_lt S ?_ d
    have h_le_389 : S.wei_121 (e * (a 0 ^ 4 - a 2 ^ 4) ^ 2) = T := by
      rw [map_mul, map_pow, hR, ← pow_mul, ← hT]
    rw [h_le_389]
    have e1 : exi_101 D a 1 3 / (a 1 * a 3) - e * (a 0 ^ 4 - a 2 ^ 4) ^ 2 =
        (exi_101 D a 1 3 / (a 1 * a 3) - e * (a 1 ^ 8 + a 3 ^ 8)) +
          e * (2 * (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4)) := by
      linear_combination e * heq
    rw [e1]
    refine Valuation.map_add_lt _ h13 ?_
    have hc : S.wei_121 (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) ≤ N ^ 8 :=
      Valuation.map_add_le _ (Valuation.map_sub_le _ (le_of_eq (by rw [map_pow, hN]))
        (le_of_eq (by rw [map_pow, hN])))
        (le_of_eq (by rw [map_mul, map_pow, map_pow, hN, hN, ← pow_add]))
    rw [map_mul, map_mul]
    calc S.wei_121 e * (S.wei_121 2 * S.wei_121 (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4))
        = S.wei_121 2 * (S.wei_121 e * S.wei_121 (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4)) := mul_left_comm _ _ _
      _ ≤ S.wei_121 2 * (S.wei_121 e * N ^ 8) := mul_le_mul' le_rfl (mul_le_mul' le_rfl hc)
      _ < T := by rw [hT]; exact mul_lt_of_lt_one_left h_loc_18580 h_le_6587
  have hlo_146 : S.w d (2 * (exi_101 D a 1 3 / (a 1 * a 3))) <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    refine directional_valuation_lt_1 S ?_ d
    rw [height_cons_one_le_sum, map_mul]
    calc S.wei_121 2 * S.wei_121 (exi_101 D a 1 3 / (a 1 * a 3)) ≤ S.wei_121 2 * T := mul_le_mul' le_rfl h_lt_325
      _ < T := mul_lt_of_lt_one_left h_loc_18580 h_le_6587
  have h_mem_2302 : S.w d ((ζ ^ 4 - 1) * (exi_101 D a 1 3 / (a 1 * a 3))) <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    refine directional_valuation_lt_1 S ?_ d
    rw [height_cons_one_le_sum, map_mul]
    calc S.wei_121 (ζ ^ 4 - 1) * S.wei_121 (exi_101 D a 1 3 / (a 1 * a 3)) ≤ S.wei_121 (ζ ^ 4 - 1) * T :=
          mul_le_mul' le_rfl h_lt_325
      _ < T := mul_lt_of_lt_one_left h_loc_18580 h_loc_4792
  have eval2_smul_of_is_homogeneous : ∀ g : F, S.w d g < Non_101 ^ 4 → S.w d (g / a 1 ^ 4) < 1 := fun g hg => by
    rw [map_div₀, map_pow, hd 1]
    exact (div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero 4 h_ne_zero_101))).mpr hg
  have hRs := eval2_smul_of_is_homogeneous _ h_loc_13445
  have hQs := eval2_smul_of_is_homogeneous _ h_loc_7783
  have h_loc_12674 : S.w d (ζ * a 2 / a 1) = 1 := by
    rw [map_div₀, map_mul, h_loc_7600, hd, hd, one_mul, div_self h_ne_zero_101]
  have h_loc_6697 : ∀ t : F, S.w d t < 1 → S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4) * t) <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := fun t ht => by
    rw [map_mul]
    exact mul_lt_of_lt_one_right h_lt_791 ht
  have hq4 : S.w d ((ζ * a 2 / a 1) ^ 4 - 1) =
      S.w d (-(ζ ^ 4) * ((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4)) := by
    refine directional_valuation_eq_of_sub_lt S ?_ d
    have e1 : (ζ * a 2 / a 1) ^ 4 - 1 - -(ζ ^ 4) * ((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4) = ζ ^ 4 - 1 := by
      field_simp
      ring
    rw [e1, map_mul, Valuation.map_neg, map_pow, h_loc_7905, one_pow, one_mul, map_div₀, hQ, map_pow,
      hN, div_self (pow_ne_zero 4 lie_103)]
    exact h_loc_4792
  have pol_110 : S.w d ((exi_101 D a 1 3 / (a 1 * a 3)) * ((ζ * a 2 / a 1) ^ 4 - 1)) <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    rw [map_mul, h_loc_24748, hq4, ← map_mul]
    have e1 : e * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (-(ζ ^ 4) * ((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4)) =
        e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4) *
          (-(ζ ^ 4) * ((a 0 ^ 4 - a 2 ^ 4) / a 1 ^ 4)) := by
      ring
    rw [e1]
    refine h_loc_6697 _ ?_
    rw [map_mul, Valuation.map_neg, map_pow, h_loc_7600, one_pow, one_mul]
    exact hRs
  have h_le_4468 : S.w d ((a 2 / a 1) ^ 4 - 1) < 1 := by
    have e1 : (a 2 / a 1) ^ 4 - 1 = -((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4) := by
      field_simp
      ring
    rw [e1, Valuation.map_neg]
    exact hQs
  have h_le_952 : S.w d (ζ * a 2 / a 1 - 1) < 1 := by
    rw [mul_div_assoc]
    exact mul_near_one_of_near_one (S.w d) ζ (a 2 / a 1) h_loc_17252 h_loc_8115 h_le_4468
  have hE := (lattice_period_condition_holds K F (S.w d) (S.δ d) h_loc_17252 (S.ap d)).2 (ζ * a 2 / a 1) h_le_952
  have h_le_6437 : S.w d ((ζ * a 2 / a 1) ^ 8 - 1) = S.w d (((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4) ^ 2) := by
    refine directional_valuation_eq_of_sub_lt S ?_ d
    have e1 : (ζ * a 2 / a 1) ^ 8 - 1 - ((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4) ^ 2 =
        2 * (-(a 1 ^ 8 + a 2 ^ 8 - a 1 ^ 4 * a 2 ^ 4) / a 1 ^ 8) := by
      rw [div_pow, mul_pow, h_loc_8115]
      field_simp
      ring
    have hg : S.wei_121 (((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4) ^ 2) = 1 := by
      rw [map_pow, map_div₀, hQ, map_pow, hN, div_self (pow_ne_zero 4 lie_103), one_pow]
    rw [e1, hg, map_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_right' ?_) h_le_6587
    rw [map_div₀, Valuation.map_neg, map_pow, hN]
    refine (div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero 8 lie_103))).mpr ?_
    exact Valuation.map_sub_le _ (Valuation.map_add_le _ (le_of_eq (by rw [map_pow, hN]))
      (le_of_eq (by rw [map_pow, hN])))
      (le_of_eq (by rw [map_mul, map_pow, map_pow, hN, hN, ← pow_add]))
  have hM1 : S.w d (2 * ((ζ * a 2 / a 1) ^ 2 - 1)) ≤ S.w d 2 := by
    rw [map_mul]
    refine mul_le_of_le_one_right' (Valuation.map_sub_le _ ?_ (le_of_eq (map_one _)))
    rw [map_pow, h_loc_12674, one_pow]
  have hL2 : S.w d (exi_101 D a 1 3 / (a 1 * a 3)) * S.w d 2 <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    rw [mul_comm, ← map_mul]
    exact hlo_146
  have hM3 : S.w d (exi_101 D a 1 3 / (a 1 * a 3)) * S.w d ((ζ * a 2 / a 1) ^ 8 - 1) <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    rw [h_loc_24748, h_le_6437, ← map_mul]
    have e1 : e * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * ((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4) ^ 2 =
        e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4) *
          ((a 0 ^ 4 - a 2 ^ 4) / a 1 ^ 4 * ((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4)) := by
      ring
    rw [e1]
    refine h_loc_6697 _ ?_
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (le_of_lt hQs)) hRs
  have polynomial_relation_iff : S.w d ((exi_101 D a 1 3 / (a 1 * a 3)) *
      (S.δ d ((ζ * a 2 / a 1) ^ 8 - 1) / 2 - 4 * (ζ * a 2 / a 1) ^ 7 * S.δ d (ζ * a 2 / a 1) -
        ((ζ * a 2 / a 1) ^ 4 - 1))) < S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_mul' le_rfl hE) ?_
    rcases max_cases (S.w d (2 * ((ζ * a 2 / a 1) ^ 2 - 1)))
        (max (S.w d 4) (S.w d ((ζ * a 2 / a 1) ^ 8 - 1))) with ⟨hm, -⟩ | ⟨hm, -⟩ <;> rw [hm]
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl hM1) hL2
    · rcases max_cases (S.w d 4) (S.w d ((ζ * a 2 / a 1) ^ 8 - 1)) with ⟨hm', -⟩ | ⟨hm', -⟩ <;>
        rw [hm']
      · exact lt_of_le_of_lt (mul_le_mul' le_rfl h_loc_2831) hL2
      · exact hM3
  have hc : S.w d (4 * (S.δ d (ζ * a 2 / a 1) / (ζ * a 2 / a 1) - S.δ d (a 2 / a 1) / (a 2 / a 1)) -
      ζ ^ 4) ≤ S.w d 2 := by
    rw [mul_div_assoc ζ (a 2)]
    have A := (S.ap d).mul ζ (a 2 / a 1)
    have c2 : ((2 : ℕ) : F) = 2 := by norm_num
    rw [c2] at A
    have K1 := delta_root_fifth_power_error lattice_period_condition_holds (K := K) (S.w d) (S.δ d) h_loc_17252 (S.ap d) ζ h_loc_8115
    have hx0 : a 2 / a 1 ≠ 0 := div_ne_zero h2 h1
    have hxd : S.w d (a 2 / a 1) = 1 := by rw [map_div₀, hd, hd, div_self h_ne_zero_101]
    have e1 : 4 * (S.δ d (ζ * (a 2 / a 1)) / (ζ * (a 2 / a 1)) - S.δ d (a 2 / a 1) / (a 2 / a 1)) -
        ζ ^ 4 = (4 * (S.δ d (ζ * (a 2 / a 1)) - ζ * S.δ d (a 2 / a 1) - a 2 / a 1 * S.δ d ζ) +
          a 2 / a 1 * (4 * S.δ d ζ - ζ ^ 5)) / (ζ * (a 2 / a 1)) := by
      field_simp
      ring
    rw [e1, map_div₀, map_mul, h_loc_7600, hxd, one_mul, div_one]
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul]
      calc S.w d 4 * S.w d (S.δ d (ζ * (a 2 / a 1)) - ζ * S.δ d (a 2 / a 1) - a 2 / a 1 * S.δ d ζ)
          ≤ 1 * (S.w d 2 * (S.w d ζ * S.w d (a 2 / a 1))) :=
            mul_le_mul' (le_trans h_loc_2831 (le_of_lt h_loc_17252)) A
        _ = S.w d 2 := by rw [h_loc_7600, hxd, one_mul, one_mul, mul_one]
    · rw [map_mul, hxd, one_mul]
      exact K1
  have combined_bound_eq : S.w d ((ζ * a 2 / a 1) ^ 8 *
      (4 * (S.δ d (ζ * a 2 / a 1) / (ζ * a 2 / a 1) - S.δ d (a 2 / a 1) / (a 2 / a 1)) - ζ ^ 4) *
        (exi_101 D a 1 3 / (a 1 * a 3))) < S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    rw [map_mul, map_mul, map_pow, h_loc_12674, one_pow, one_mul, mul_comm]
    exact lt_of_le_of_lt (mul_le_mul' le_rfl hc) hL2
  have integral_base_eq : S.w d ((ζ * a 2 / a 1) ^ 8 * (ζ ^ 4 - 1) * (exi_101 D a 1 3 / (a 1 * a 3))) <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    rw [mul_assoc, map_mul, map_pow, h_loc_12674, one_pow, one_mul]
    exact h_mem_2302
  have hdiff := symbol_twisted_ratio_identity D (S.δ d) a ζ prime_measure_eq_1 h_loc_8592 h1 h2 h3
  have h_loc_19016 : (exi_101 D a 1 3 / (a 1 * a 3)) * ((ζ * a 2 / a 1) ^ 4 - 1) +
      (exi_101 D a 1 3 / (a 1 * a 3)) * (S.δ d ((ζ * a 2 / a 1) ^ 8 - 1) / 2 -
        4 * (ζ * a 2 / a 1) ^ 7 * S.δ d (ζ * a 2 / a 1) - ((ζ * a 2 / a 1) ^ 4 - 1)) +
      4 * (ζ * a 2 / a 1) ^ 8 * symbol D (S.δ d) (ζ * a 2 / a 1) (a 3 / a 1) =
      (ζ * a 2 / a 1) ^ 8 *
        (exi_101 D a 1 3 / (a 1 * a 3) + 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1)) +
      ((exi_101 D a 1 3 / (a 1 * a 3)) * ((ζ * a 2 / a 1) ^ 4 - 1) +
        (exi_101 D a 1 3 / (a 1 * a 3)) * (S.δ d ((ζ * a 2 / a 1) ^ 8 - 1) / 2 -
          4 * (ζ * a 2 / a 1) ^ 7 * S.δ d (ζ * a 2 / a 1) - ((ζ * a 2 / a 1) ^ 4 - 1)) +
        (ζ * a 2 / a 1) ^ 8 *
          (4 * (S.δ d (ζ * a 2 / a 1) / (ζ * a 2 / a 1) - S.δ d (a 2 / a 1) / (a 2 / a 1)) -
            ζ ^ 4) * (exi_101 D a 1 3 / (a 1 * a 3)) +
        (ζ * a 2 / a 1) ^ 8 * (ζ ^ 4 - 1) * (exi_101 D a 1 3 / (a 1 * a 3))) := by
    linear_combination (4 * (ζ * a 2 / a 1) ^ 8) * hdiff
  have h_mem_588 : S.w d ((exi_101 D a 1 3 / (a 1 * a 3)) * ((ζ * a 2 / a 1) ^ 4 - 1) +
        (exi_101 D a 1 3 / (a 1 * a 3)) * (S.δ d ((ζ * a 2 / a 1) ^ 8 - 1) / 2 -
          4 * (ζ * a 2 / a 1) ^ 7 * S.δ d (ζ * a 2 / a 1) - ((ζ * a 2 / a 1) ^ 4 - 1)) +
        (ζ * a 2 / a 1) ^ 8 *
          (4 * (S.δ d (ζ * a 2 / a 1) / (ζ * a 2 / a 1) - S.δ d (a 2 / a 1) / (a 2 / a 1)) -
            ζ ^ 4) * (exi_101 D a 1 3 / (a 1 * a 3)) +
        (ζ * a 2 / a 1) ^ 8 * (ζ ^ 4 - 1) * (exi_101 D a 1 3 / (a 1 * a 3))) <
      S.w d ((ζ * a 2 / a 1) ^ 8 *
        (exi_101 D a 1 3 / (a 1 * a 3) + 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1))) := by
    rw [map_mul, map_pow, h_loc_12674, one_pow, one_mul, hu]
    exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _ pol_110 polynomial_relation_iff) combined_bound_eq) integral_base_eq
  have h_loc_21539 : S.w d ((ζ * a 2 / a 1) ^ 8) = 1 := by rw [map_pow, h_loc_12674, one_pow]
  have ha : S.w d ((a 1 / a 3) ^ 4) = 1 := by
    rw [map_pow, map_div₀, hd, hd, div_self h_ne_zero_101, one_pow]
  rw [h_loc_19016, map_mul, map_mul, Valuation.map_add_eq_of_lt_left _ h_mem_588, map_mul, hu, h_loc_24748, h_loc_21539, ha,
    one_mul, one_mul, ← map_mul]
  congr 1
  ring

theorem height_of_uniform_values {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (N : Γ)
    (hb : ∀ i, w (b i) = N) : n746359 w b = N := by
  unfold n746359
  refine le_antisymm (Finset.sup_le fun i _ => le_of_eq (hb i)) ?_
  rw [← hb 0]
  exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)

theorem eq_of_square_eq_square {x y : Γ} (h : x ^ 2 = y ^ 2) : x = y :=
  le_antisymm ((pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h.le)
    ((pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h.ge)

theorem base_valuation_eq_height {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (eva_108 : ∀ i, a i ≠ 0) (d : S.Dir)
    (hd : ∀ i, S.w d (a i) = n746359 (S.w d) a) : ∀ i, S.wei_121 (a i) = n746359 S.wei_121 a := by
  have has_matrix_derivative_at_ratio : S.w d (a 0) ≠ 0 := by simpa using eva_108 0
  have bounded_field_representation_one : ∀ i, S.wei_121 (a i / a 0) = 1 := fun i => by
    have exists_normalized_moment_derivative : S.w d (a i / a 0) = 1 := by
      rw [map_div₀, hd i, ← hd 0]
      exact div_self has_matrix_derivative_at_ratio
    have h0 : S.wei_121 (a i / a 0) ≠ 0 := by simpa using div_ne_zero (eva_108 i) (eva_108 0)
    refine eq_limit_of_normalized_gap h0 one_ne_zero ?_ ?_
    · rw [← S.size d, exists_normalized_moment_derivative]
    · rw [S.sum_compl_eq_zero_1, ← map_one S.wei_121, S.sum_compl_eq_zero_1]
  have hi : ∀ i, S.wei_121 (a i) = S.wei_121 (a 0) := fun i => by
    have h := bounded_field_representation_one i
    rw [map_div₀, div_eq_one_iff_eq (by simpa using eva_108 0)] at h
    exact h
  intro i
  rw [height_of_uniform_values S.wei_121 a (S.wei_121 (a 0)) hi, hi i]

theorem minor_square_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (N c : Γ)
    (hb : ∀ i, w (b i) = N) (lie_103 : N ≠ 0) (h : val_173 D w δ b ≤ c) :
    w (m768693 D δ b 0 ^ 2 + b 1 * b 2 * exi_101 D b 1 3 * exi_101 D b 2 3) ≤ c * N ^ 6 := by
  have hnA := height_of_uniform_values w b N hb
  unfold val_173 at h
  rw [if_pos (by rw [hb 0, hnA]), hnA] at h
  unfold gro_100 at h
  rw [map_div₀, map_pow, hb 0] at h
  have e : N * (w (m768693 D δ b 0 ^ 2 + b 1 * b 2 * exi_101 D b 1 3 * exi_101 D b 2 3) / N ^ 7) * N ^ 6 =
      w (m768693 D δ b 0 ^ 2 + b 1 * b 2 * exi_101 D b 1 3 * exi_101 D b 2 3) := by
    rw [mul_comm N, mul_assoc, ← pow_succ']
    exact div_mul_cancel₀ _ (pow_ne_zero _ lie_103)
  rw [← e]
  exact mul_le_mul' h le_rfl

theorem minor_half_turn_zero_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) :
    m768693 D δ (exi_116 a) 0 = m768693 D δ a 2 := by
  unfold m768693 row_100
  congr 1
  simp [Matrix.det_fin_three, exi_116, Fin.succAbove]
  try ring

theorem generic_directional_bound (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a)
    (ht : Top S a (algebraMap K F z) X)
    (h1 : S.wei_121 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.wei_121 a ^ 4 ∧ S.wei_121 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4 ∧
      S.wei_121 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4)
    (e : F) (he : S.wei_121 e * n746359 S.wei_121 a ^ 8 = f670928 D S.wei_121 a ∧ ∀ i j, i ≠ j → S.wei_121 (a i) = n746359 S.wei_121 a →
      S.wei_121 (a j) = n746359 S.wei_121 a → S.wei_121 (a i ^ 8 + a j ^ 8) = n746359 S.wei_121 a ^ 8 ∧
        S.wei_121 (exi_101 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.wei_121 a)
    (hjm : wei_130 D S.wei_121 S.δ0 a ≤ f670928 D S.wei_121 a)
    (h_loc_6260 : ∀ k, val_173 D S.wei_121 S.δ0 (tra_100 k a) ≤ S.wei_121 2 * f670928 D S.wei_121 a ^ 2)
    (d : S.Dir) (s : Bool)
    (hr : measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (2, s)))
    (hc : ¬ e721402 (S.w d) (exi_103 a (algebraMap K F z) (2, s)) < 1)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < n746359 (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4 ∧ S.w d (a 1 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4)
    (hq : ¬ min (S.w d (a 0 ^ 4 - a 1 ^ 4)) (S.w d (a 0 ^ 4 - a 2 ^ 4)) ≤
      S.w d (a 1 ^ 4 - a 2 ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hd := pairwise_fourth_differences_small (S.w d) a hs.eq hon
  have hw0 := base_valuation_eq_height S a hs.ne d hd
  have lie_103 : n746359 S.wei_121 a ≠ 0 := by rw [← hw0 0]; simpa using hs.ne 0
  have hN2 : n746359 S.wei_121 a ^ 2 ≠ 0 := pow_ne_zero _ lie_103
  have hsup : ∀ i j, S.wei_121 (exi_101 D a i j) ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D a q.1 q.2) := fun i j =>
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D a q.1 q.2)) (Finset.mem_univ (i, j))
  have h_le_5949 : f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 2 =
      Finset.univ.sup fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D a q.1 q.2) := by
    unfold f670928
    exact div_mul_cancel₀ _ hN2
  have mat_106 : ∀ i j, S.wei_121 (exi_101 D a i j) ≤ f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 2 := fun i j => by
    rw [h_le_5949]; exact hsup i j
  have adj_101 : f670928 D S.wei_121 a ≠ 0 := by
    intro h0
    have h := mat_106 0 1
    rw [h0, zero_mul] at h
    exact hs.mat_109 0 1 (by decide) ((Valuation.zero_iff _).mp (le_antisymm h zero_le))
  have h_le_3526 : ∀ k, S.wei_121 (m768693 D S.δ0 a k) ≤ f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 3 := fun k => by
    have h := le_trans (Finset.le_sup (f := exi_136 D S.wei_121 S.δ0 a) (Finset.mem_univ k)) hjm
    unfold exi_136 at h
    have e : S.wei_121 (m768693 D S.δ0 a k) / n746359 S.wei_121 a ^ 3 * n746359 S.wei_121 a ^ 3 = S.wei_121 (m768693 D S.δ0 a k) :=
      div_mul_cancel₀ _ (pow_ne_zero _ lie_103)
    rw [← e]
    exact mul_le_mul' h le_rfl
  have h_le_8425 := minor_square_bound D S.wei_121 S.δ0 a _ _ hw0 lie_103 (h_loc_6260 0)
  have hu2 := directional_equal_value_estimate S d a e _ _ hs.eq hw0 lie_103 he.1 adj_101 mat_106
    (he.2 1 3 (by decide) (hw0 1) (hw0 3)).2 (he.2 2 3 (by decide) (hw0 2) (hw0 3)).2
    (h_le_3526 0) h_le_8425
  have cF := eighth_root_error_estimate lattice_period_condition_holds S d a z hz e _ _ _ hs.eq hs.ne hs.off.2.2 hw0 lie_103
    he.1 adj_101 mat_106 (he.2 1 3 (by decide) (hw0 1) (hw0 3)).2 hu2 h1.2.1 h1.2.2 hd hon.2.1 hon.2.2
  have analytic_polynomial_condition_of_special_linear : exi_116 a 0 = a 2 := rfl
  have hb1 : exi_116 a 1 = a 3 := rfl
  have hb2 : exi_116 a 2 = a 0 := rfl
  have h_mem_2364 : exi_116 a 3 = a 1 := rfl
  have hσ : ∀ i, ∃ k, exi_116 a i = a k := by
    intro i
    fin_cases i
    exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
  have h_loc_18224 : exi_116 a 0 ^ 8 + exi_116 a 3 ^ 8 = exi_116 a 1 ^ 8 + exi_116 a 2 ^ 8 := by
    rw [analytic_polynomial_condition_of_special_linear, hb1, hb2, h_mem_2364]; linear_combination (-1 : F) * hs.eq
  have hneb : ∀ i, exi_116 a i ≠ 0 := fun i => by
    obtain ⟨k, hk⟩ := hσ i; rw [hk]; exact hs.ne k
  have h_ne_zero_834 : exi_116 a 0 ^ 8 + exi_116 a 3 ^ 8 ≠ 0 := by
    rw [analytic_polynomial_condition_of_special_linear, h_mem_2364]
    intro h
    exact hs.off.2.2 (by linear_combination hs.eq + h)
  have h_le_2509 : ∀ i, S.wei_121 (exi_116 a i) = n746359 S.wei_121 a := fun i => by
    obtain ⟨k, hk⟩ := hσ i; rw [hk]; exact hw0 k
  have hdb : ∀ i, S.w d (exi_116 a i) = n746359 (S.w d) a := fun i => by
    obtain ⟨k, hk⟩ := hσ i; rw [hk]; exact hd k
  have h_le_1628 : ∀ i j, S.wei_121 (exi_101 D (exi_116 a) i j) ≤ f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 2 := fun i j => by
    obtain ⟨k, hk⟩ := hσ i
    obtain ⟨l, hl⟩ := hσ j
    unfold exi_101
    rw [hk, hl]
    exact mat_106 k l
  have hmb : S.wei_121 (m768693 D S.δ0 (exi_116 a) 0) ≤ f670928 D S.wei_121 a * n746359 S.wei_121 a ^ 3 := by
    rw [minor_half_turn_zero_eq]; exact h_le_3526 2
  have h_loc_19978 := minor_square_bound D S.wei_121 S.δ0 (exi_116 a) _ _ h_le_2509 lie_103 (h_loc_6260 2)
  have h_loc_13046 := directional_equal_value_estimate S d (exi_116 a) e _ _ h_loc_18224 h_le_2509 lie_103 he.1 adj_101 h_le_1628
    (he.2 3 1 (by decide) (hw0 3) (hw0 1)).2 (he.2 0 1 (by decide) (hw0 0) (hw0 1)).2 hmb h_loc_19978
  have hdiff : (a 3 ^ 4 - a 0 ^ 4) ^ 2 - (a 1 ^ 4 - a 2 ^ 4) ^ 2 =
      2 * (a 1 ^ 4 * a 2 ^ 4 - a 3 ^ 4 * a 0 ^ 4) := by linear_combination hs.eq
  have h_le_3344 : S.wei_121 ((a 1 ^ 4 - a 2 ^ 4) ^ 2) = n746359 S.wei_121 a ^ 8 := by
    rw [map_pow, h1.2.2, ← pow_mul]
  have eval2_smul_of_is_homogeneous : S.wei_121 ((a 3 ^ 4 - a 0 ^ 4) ^ 2 - (a 1 ^ 4 - a 2 ^ 4) ^ 2) <
      S.wei_121 ((a 1 ^ 4 - a 2 ^ 4) ^ 2) := by
    have h2 : S.wei_121 2 < 1 := by have := S.small; exact_mod_cast this
    have hpos : 0 < n746359 S.wei_121 a ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ lie_103)
    rw [hdiff, h_le_3344, map_mul]
    calc S.wei_121 2 * S.wei_121 (a 1 ^ 4 * a 2 ^ 4 - a 3 ^ 4 * a 0 ^ 4) ≤ S.wei_121 2 * n746359 S.wei_121 a ^ 8 :=
          mul_le_mul' le_rfl (Valuation.map_sub_le _ (fourth_power_product_le S a 1 2)
            (fourth_power_product_le S a 3 0))
      _ < n746359 S.wei_121 a ^ 8 := mul_lt_of_lt_one_left hpos h2
  have hQb : S.wei_121 (exi_116 a 1 ^ 4 - exi_116 a 2 ^ 4) = n746359 S.wei_121 a ^ 4 := by
    rw [hb1, hb2]
    refine eq_of_square_eq_square ?_
    rw [← map_pow, Valuation.map_eq_of_sub_lt _ eval2_smul_of_is_homogeneous, h_le_3344, ← pow_mul]
  have h_loc_7783 : S.w d (a 3 ^ 4 - a 0 ^ 4) = S.w d (a 1 ^ 4 - a 2 ^ 4) := by
    refine eq_of_square_eq_square ?_
    rw [← map_pow, ← map_pow]
    exact directional_valuation_eq_of_sub_lt S eval2_smul_of_is_homogeneous d
  have hRb : S.wei_121 (exi_116 a 0 ^ 4 - exi_116 a 2 ^ 4) = n746359 S.wei_121 a ^ 4 := by
    rw [analytic_polynomial_condition_of_special_linear, hb2, Valuation.map_sub_swap]; exact h1.2.1
  have h_le_8211 : S.w d (exi_116 a 0 ^ 4 - exi_116 a 2 ^ 4) < n746359 (S.w d) a ^ 4 := by
    rw [analytic_polynomial_condition_of_special_linear, hb2, Valuation.map_sub_swap]; exact hon.2.1
  have h_lt_5 : S.w d (exi_116 a 1 ^ 4 - exi_116 a 2 ^ 4) < n746359 (S.w d) a ^ 4 := by
    rw [hb1, hb2, h_loc_7783]; exact hon.2.2
  have eq_zero_of_forall_lie_eq_zero := eighth_root_error_estimate lattice_period_condition_holds S d (exi_116 a) z hz e _ _ _ h_loc_18224 hneb h_ne_zero_834 h_le_2509 lie_103
    he.1 adj_101 h_le_1628 (he.2 3 1 (by decide) (hw0 3) (hw0 1)).2 h_loc_13046 hRb hQb hdb h_le_8211 h_lt_5
  have hch : exi_103 a (algebraMap K F z) (2, true) = exi_103 (exi_116 a) (algebraMap K F z) (2, false) := by
    funext i; fin_cases i <;> simp [exi_103, max_101, pro_100, exi_116]
  have hV : S.w d (valuation_center_1 D (S.δ d) (exi_103 a (algebraMap K F z) (2, s))) =
      S.w d (e ^ 2 * (a 0 ^ 4 - a 2 ^ 4) ^ 3 * (a 1 ^ 4 - a 2 ^ 4)) := by
    cases s
    · exact cF
    · rw [hch, eq_zero_of_forall_lie_eq_zero, analytic_polynomial_condition_of_special_linear, hb1, hb2]
      simp only [map_mul, map_pow]
      rw [Valuation.map_sub_swap (S.w d) (a 2 ^ 4), h_loc_7783]
  have hE := top_scale_estimate h_le_3895 D S a z X hz hs ht d s hr hc
  have hlt := lt_min_iff.mp (not_le.mp hq)
  have hsum : a 0 ^ 4 - a 2 ^ 4 = (a 0 ^ 4 - a 1 ^ 4) + (a 1 ^ 4 - a 2 ^ 4) := by ring
  have hpr : S.w d (a 0 ^ 4 - a 2 ^ 4) = S.w d (a 0 ^ 4 - a 1 ^ 4) := by
    rw [hsum, Valuation.map_add_eq_of_lt_left _ hlt.1]
  calc S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4))
      = S.w d (e ^ 2 * (a 0 ^ 4 - a 2 ^ 4) ^ 3 * (a 1 ^ 4 - a 2 ^ 4)) := by
        simp only [map_mul, map_pow, hpr]
        simp only [pow_succ, pow_zero, one_mul]
        ac_rfl
    _ = S.w d (valuation_center_1 D (S.δ d) (exi_103 a (algebraMap K F z) (2, s))) := hV.symm
    _ ≤ X := hE

theorem directional_bound_of_correspondence_12 (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : LatticeSpanningWitness D S.wei_121 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.wei_121 a ^ 4)
    (hO : ¬ ∀ i j, S.wei_121 (a i - a j) < n746359 S.wei_121 a)
    (h_loc_7251 : ∀ i j, i ≠ j → max (S.wei_121 (a i)) (S.wei_121 (a j)) = n746359 S.wei_121 a)
    (hX : X = f670928 D S.wei_121 a ^ 2) (hjm : wei_130 D S.wei_121 S.δ0 a ≤ f670928 D S.wei_121 a)
    (h_loc_6260 : ∀ k, val_173 D S.wei_121 S.δ0 (tra_100 k a) ≤ S.wei_121 2 * f670928 D S.wei_121 a ^ 2)
    (h1 : S.wei_121 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.wei_121 a ^ 4 ∧ S.wei_121 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4 ∧
      S.wei_121 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4)
    (e : F) (he : S.wei_121 e * n746359 S.wei_121 a ^ 8 = f670928 D S.wei_121 a ∧ ∀ i j, i ≠ j → S.wei_121 (a i) = n746359 S.wei_121 a →
      S.wei_121 (a j) = n746359 S.wei_121 a → S.wei_121 (a i ^ 8 + a j ^ 8) = n746359 S.wei_121 a ^ 8 ∧
        S.wei_121 (exi_101 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.wei_121 a)
    (d : S.Dir)
    (s : Bool)
    (hr : measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (2, s)))
    (hc : ¬ e721402 (S.w d) (exi_103 a (algebraMap K F z) (2, s)) < 1)
    (int_109 : distinguished_value_1 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (2, s)) ≤ X ^ 2)
    (h_loc_20193 : valuation_threshold D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (2, s)) ≤ S.w d 2 * X)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < n746359 (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  exact top_fiber_bound h_le_3895 D S a z X hz hs ht h_loc_7251 h1 e he d s hr hon
    (fun hq => generic_directional_bound lattice_period_condition_holds h_le_3895 D S a z X hz hs ht h1 e he hjm h_loc_6260 d s hr hc
      hon hq)

end ValuationInequalities

theorem directional_bound_of_correspondence_13 (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : LatticeSpanningWitness D S.wei_121 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.wei_121 a ^ 4)
    (hO : ¬ ∀ i j, S.wei_121 (a i - a j) < n746359 S.wei_121 a)
    (h_loc_7251 : ∀ i j, i ≠ j → max (S.wei_121 (a i)) (S.wei_121 (a j)) = n746359 S.wei_121 a)
    (hX : X = f670928 D S.wei_121 a ^ 2) (hjm : wei_130 D S.wei_121 S.δ0 a ≤ f670928 D S.wei_121 a)
    (h_loc_6260 : ∀ k, val_173 D S.wei_121 S.δ0 (tra_100 k a) ≤ S.wei_121 2 * f670928 D S.wei_121 a ^ 2)
    (h1 : S.wei_121 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.wei_121 a ^ 4 ∧ S.wei_121 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4 ∧
      S.wei_121 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4)
    (e : F) (he : S.wei_121 e * n746359 S.wei_121 a ^ 8 = f670928 D S.wei_121 a ∧ ∀ i j, i ≠ j → S.wei_121 (a i) = n746359 S.wei_121 a →
      S.wei_121 (a j) = n746359 S.wei_121 a → S.wei_121 (a i ^ 8 + a j ^ 8) = n746359 S.wei_121 a ^ 8 ∧
        S.wei_121 (exi_101 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.wei_121 a)
    (d : S.Dir) (hd : ∃ q, measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  obtain ⟨⟨f, s⟩, hq⟩ := hd
  obtain ⟨int_109, h_loc_20193⟩ := top_fiber_estimate h_le_3895 D S a z X hz hs ht d (f, s) hq
  by_cases hc : e721402 (S.w d) (exi_103 a (algebraMap K F z) (f, s)) < 1
  · fin_cases f
    · exact ValuationInequalities.directional_bound_of_correspondence_24 lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht ho hA hB hO h_loc_7251 hX hjm h_loc_6260 h1 e he d s hq hc int_109 h_loc_20193
    · exact ValuationInequalities.directional_bound_of_correspondence_15 lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht ho hA hB hO h_loc_7251 hX hjm h_loc_6260 h1 e he d s hq hc int_109 h_loc_20193
    · exact ValuationInequalities.directional_bound_of_correspondence_39 lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht ho hA hB hO h_loc_7251 hX hjm h_loc_6260 h1 e he d s hq hc int_109 h_loc_20193
  · by_cases hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < n746359 (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4 ∧
        S.w d (a 1 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4
    · fin_cases f
      · exact ValuationInequalities.directional_bound_of_correspondence_34 lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht ho hA hB hO h_loc_7251 hX hjm h_loc_6260 h1 e he d s hq hc int_109 h_loc_20193 hon
      · exact ValuationInequalities.directional_bound_of_correspondence_32 lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht ho hA hB hO h_loc_7251 hX hjm h_loc_6260 h1 e he d s hq hc int_109 h_loc_20193 hon
      · exact ValuationInequalities.directional_bound_of_correspondence_12 lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht ho hA hB hO h_loc_7251 hX hjm h_loc_6260 h1 e he d s hq hc int_109 h_loc_20193 hon
    · fin_cases f
      · exact ValuationInequalities.directional_bound_of_correspondence_19 lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht ho hA hB hO h_loc_7251 hX hjm h_loc_6260 h1 e he d s hq hc int_109 h_loc_20193 hon
      · exact ValuationInequalities.directional_bound_of_correspondence_8 lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht ho hA hB hO h_loc_7251 hX hjm h_loc_6260 h1 e he d s hq hc int_109 h_loc_20193 hon
      · exact ValuationInequalities.directional_bound_of_correspondence_10 lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht ho hA hB hO h_loc_7251 hX hjm h_loc_6260 h1 e he d s hq hc int_109 h_loc_20193 hon

theorem lt_of_log_coordinate_lt {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : eta_100 γ < eta_100 γ') :
    γ < γ' := by
  have e : γ < γ' ↔ toLex (eta_100 γ, -sum_109 γ) < toLex (eta_100 γ', -sum_109 γ') := by
    conv_lhs => rw [eq_of_power_series_of_neg_coeff_zero h, eq_of_power_series_of_neg_coeff_zero h']
    rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
  rw [e, Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem directional_valuation_lt_of_base_lt_2 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData p K F D) {g h : F} (hgh : S.wei_121 g < S.wei_121 h) (d : S.Dir) :
    S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    rw [map_zero] at hgh
    exact absurd hgh (not_lt.mpr zero_le)
  have h_loc_7383 : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact zero_lt_iff.mpr h_loc_7383
  have h_ne_zero_459 : S.wei_121 g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have h_le_819 : S.wei_121 h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  have hl : eta_100 (S.wei_121 g) < eta_100 (S.wei_121 h) := by
    by_contra hc
    replace hc := not_lt.mp hc
    rcases lt_or_eq_of_le hc with hc | hc
    · exact absurd hgh (not_lt.mpr (le_of_lt (lt_of_log_coordinate_lt h_le_819 h_ne_zero_459 hc)))
    · have := eq_limit_of_normalized_gap h_ne_zero_459 h_le_819 hc.symm (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1])
      rw [this] at hgh
      exact lt_irrefl _ hgh
  apply lt_of_log_coordinate_lt ((Valuation.ne_zero_iff _).mpr hg) h_loc_7383
  rw [S.size, S.size]
  exact hl

theorem base_values_equal {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData p K F D) {g h : F} (d : S.Dir) (hg : S.wei_121 g ≤ S.wei_121 h)
    (hd : S.w d h ≤ S.w d g) : S.wei_121 g = S.wei_121 h :=
  le_antisymm hg (not_lt.mp fun hlt => absurd (directional_valuation_lt_of_base_lt_2 S hlt d) (not_lt.mpr hd))

theorem mapped_root_valuation_eq_one {K F : Type} [Field K] [Field F] [Algebra K F] (V : Valuation F Γ)
    (z : K) (hz : z ^ 8 = -1) : V (algebraMap K F z) = 1 := by
  have h_loc_9582 : V (algebraMap K F z) ^ 8 = 1 := by
    rw [← map_pow, ← map_pow (algebraMap K F), hz, map_neg, map_one, Valuation.map_neg,
      Valuation.map_one]
  apply le_antisymm
  · exact le_of_pow_le_pow_left₀ (n := 8) (by norm_num) zero_le (by rw [h_loc_9582, one_pow])
  · exact le_of_pow_le_pow_left₀ (n := 8) (by norm_num) zero_le (by rw [h_loc_9582, one_pow])

theorem unit_scaled_permutation_invariance {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (V : Valuation F Γ) (a c u : Fin 4 → F) (σ τ : Fin 4 → Fin 4)
    (hστ : ∀ i, σ (τ i) = i) (hc : ∀ i, c i = u i * a (σ i)) (hu : ∀ i, V (u i) = 1)
    (hD : ∀ i, D (u i) = 0) :
    (∀ i, V (c i) = V (a (σ i))) ∧ n746359 V c = n746359 V a ∧ f670928 D V c = f670928 D V a := by
  have h1 : ∀ i, V (c i) = V (a (σ i)) := fun i => by rw [hc, map_mul, hu, one_mul]
  have h2 : ∀ i j, V (exi_101 D c i j) = V (exi_101 D a (σ i) (σ j)) := fun i j => by
    have e : exi_101 D c i j = u i * u j * exi_101 D a (σ i) (σ j) := by
      simp only [exi_101, hc, Derivation.leibniz, hD, smul_eq_mul, mul_zero, add_zero]
      ring
    rw [e, map_mul, map_mul, hu, hu, one_mul, one_mul]
  have hn : n746359 V c = n746359 V a := by
    unfold n746359
    apply le_antisymm
    · exact Finset.sup_le fun i _ => (h1 i).le.trans
        (Finset.le_sup (f := fun i => V (a i)) (Finset.mem_univ (σ i)))
    · refine Finset.sup_le fun i _ => ?_
      have := h1 (τ i)
      rw [hστ] at this
      exact this.symm.le.trans (Finset.le_sup (f := fun i => V (c i)) (Finset.mem_univ (τ i)))
  refine ⟨h1, hn, ?_⟩
  unfold f670928
  rw [hn]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => (h2 q.1 q.2).le.trans
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => V (exi_101 D a q.1 q.2))
        (Finset.mem_univ (σ q.1, σ q.2)))
  · refine Finset.sup_le fun q _ => ?_
    have := h2 (τ q.1) (τ q.2)
    rw [hστ, hστ] at this
    exact this.symm.le.trans
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => V (exi_101 D c q.1 q.2))
        (Finset.mem_univ (τ q.1, τ q.2)))

theorem twist_eq_unit_mul_permutation {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    ∃ σ τ : Fin 4 → Fin 4, ∃ u : Fin 4 → F, (∀ i, σ (τ i) = i) ∧
      (∀ i, exi_103 a ζ q i = u i * a (σ i)) ∧ (∀ i, u i = 1 ∨ u i = ζ) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · refine ⟨id, id, fun _ => 1, fun i => rfl, fun i => ?_, fun i => Or.inl rfl⟩
    simp [exi_103, max_101, pro_100]
  · refine ⟨![2, 3, 0, 1], ![2, 3, 0, 1], fun _ => 1, ?_, ?_, fun i => Or.inl rfl⟩ <;>
      intro i <;> fin_cases i <;> simp [exi_103, max_101, pro_100, exi_116]
  · refine ⟨![0, 2, 1, 3], ![0, 2, 1, 3], fun _ => 1, ?_, ?_, fun i => Or.inl rfl⟩ <;>
      intro i <;> fin_cases i <;> simp [exi_103, max_101, pro_100]
  · refine ⟨![1, 3, 0, 2], ![2, 0, 3, 1], fun _ => 1, ?_, ?_, fun i => Or.inl rfl⟩ <;>
      intro i <;> fin_cases i <;> simp [exi_103, max_101, pro_100, exi_116]
  · refine ⟨![0, 3, 2, 1], ![0, 3, 2, 1], ![1, ζ, 1, ζ], ?_, ?_, ?_⟩ <;>
      intro i <;> fin_cases i <;> simp [exi_103, max_101, pro_100]
  · refine ⟨![2, 1, 0, 3], ![2, 1, 0, 3], ![1, ζ, 1, ζ], ?_, ?_, ?_⟩ <;>
      intro i <;> fin_cases i <;> simp [exi_103, max_101, pro_100, exi_116]

theorem scaled_quadratic_bound (E Q N t f670928 P : Γ) (hN : 0 < N) (ht : 0 < t)
    (hP : P = E * N ^ 8 * (N * (t * N))) (hPl : P ≤ f670928 * N ^ 2) (hQ : Q ≤ (t * N) ^ 4 * N ^ 12) :
    E ^ 2 * Q ≤ (t * f670928) ^ 2 := by
  have hpos : 0 < (t * N ^ 10) ^ 2 := pow_pos (mul_pos ht (pow_pos hN 10)) 2
  rw [← mul_le_mul_iff_left₀ hpos]
  calc E ^ 2 * Q * (t * N ^ 10) ^ 2 = P ^ 2 * Q := by
        rw [hP]
        simp only [pow_succ, pow_zero, one_mul]
        ac_rfl
    _ ≤ (f670928 * N ^ 2) ^ 2 * ((t * N) ^ 4 * N ^ 12) :=
        mul_le_mul' (pow_le_pow_left₀ zero_le hPl 2) hQ
    _ = (t * f670928) ^ 2 * (t * N ^ 10) ^ 2 := by
        simp only [pow_succ, pow_zero, one_mul]
        ac_rfl

theorem mixed_products_le_scale_pow (p r s m N : Γ) (hp : p ≤ N ^ 4) (hr : r ≤ N ^ 4) (hs : s ≤ N ^ 4)
    (h : p ≤ m ^ 4 ∨ r ≤ m ^ 4 ∨ s ≤ m ^ 4) :
    p ^ 2 * r * s ≤ m ^ 4 * N ^ 12 ∧ p * r ^ 2 * s ≤ m ^ 4 * N ^ 12 := by
  rcases h with h | h | h
  · constructor
    · calc p ^ 2 * r * s ≤ m ^ 4 * N ^ 4 * N ^ 4 * N ^ 4 :=
            mul_le_mul' (mul_le_mul' (by rw [pow_two]; exact mul_le_mul' h hp) hr) hs
        _ = m ^ 4 * N ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · calc p * r ^ 2 * s ≤ m ^ 4 * (N ^ 4 * N ^ 4) * N ^ 4 :=
            mul_le_mul' (mul_le_mul' h (by rw [pow_two]; exact mul_le_mul' hr hr)) hs
        _ = m ^ 4 * N ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · constructor
    · calc p ^ 2 * r * s ≤ N ^ 4 * N ^ 4 * m ^ 4 * N ^ 4 :=
            mul_le_mul' (mul_le_mul' (by rw [pow_two]; exact mul_le_mul' hp hp) h) hs
        _ = m ^ 4 * N ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · calc p * r ^ 2 * s ≤ N ^ 4 * (m ^ 4 * N ^ 4) * N ^ 4 :=
            mul_le_mul' (mul_le_mul' hp (by rw [pow_two]; exact mul_le_mul' h hr)) hs
        _ = m ^ 4 * N ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · constructor
    · calc p ^ 2 * r * s ≤ N ^ 4 * N ^ 4 * N ^ 4 * m ^ 4 :=
            mul_le_mul' (mul_le_mul' (by rw [pow_two]; exact mul_le_mul' hp hp) hr) h
        _ = m ^ 4 * N ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · calc p * r ^ 2 * s ≤ N ^ 4 * (N ^ 4 * N ^ 4) * m ^ 4 :=
            mul_le_mul' (mul_le_mul' hp (by rw [pow_two]; exact mul_le_mul' hr hr)) h
        _ = m ^ 4 * N ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem valuation_fourth_power_sub_le {F : Type} [Field F] (V : Valuation F Γ) (x y : F) (m : Γ)
    (hx : V x ≤ m) (hy : V y ≤ m) : V (x ^ 4 - y ^ 4) ≤ m ^ 4 :=
  Valuation.map_sub_le _ (by rw [map_pow]; exact pow_le_pow_left₀ zero_le hx 4)
    (by rw [map_pow]; exact pow_le_pow_left₀ zero_le hy 4)

theorem eighth_pow_difference_bound {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData p K F D) (d : S.Dir) (x y s t : F) (m : Γ)
    (he : x ^ 8 - y ^ 8 = s ^ 8 - t ^ 8) (hs : S.w d s ≤ m) (ht : S.w d t ≤ m)
    (h2 : S.wei_121 (2 * y ^ 4) < S.wei_121 (x ^ 4 - y ^ 4)) : S.w d (x ^ 4 - y ^ 4) ≤ m ^ 4 := by
  have hf : x ^ 8 - y ^ 8 = (x ^ 4 - y ^ 4) * (x ^ 4 - y ^ 4 + 2 * y ^ 4) := by ring
  have log_height_add_le_of_finrank_le : S.w d (x ^ 4 - y ^ 4 + 2 * y ^ 4) = S.w d (x ^ 4 - y ^ 4) :=
    Valuation.map_add_eq_of_lt_left _ (directional_valuation_lt_of_base_lt_2 S h2 d)
  have hb : S.w d (s ^ 8 - t ^ 8) ≤ m ^ 8 :=
    Valuation.map_sub_le _ (by rw [map_pow]; exact pow_le_pow_left₀ zero_le hs 8)
      (by rw [map_pow]; exact pow_le_pow_left₀ zero_le ht 8)
  rw [← he, hf, map_mul, log_height_add_le_of_finrank_le, ← pow_two] at hb
  exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) zero_le (by rw [← pow_mul]; exact hb)

theorem directional_eighth_sum_estimate {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData p K F D) (d : S.Dir) (x y s t : F) (m : Γ)
    (he : x ^ 8 + y ^ 8 = s ^ 8 + t ^ 8) (hs : S.w d s ≤ m) (ht : S.w d t ≤ m)
    (h2 : S.wei_121 (2 * x ^ 4 * y ^ 4) < S.wei_121 ((x ^ 4 - y ^ 4) ^ 2)) :
    S.w d (x ^ 4 - y ^ 4) ≤ m ^ 4 := by
  have hf : s ^ 8 + t ^ 8 = (x ^ 4 - y ^ 4) ^ 2 + 2 * x ^ 4 * y ^ 4 := by rw [← he]; ring
  have log_height_add_le_of_finrank_le : S.w d ((x ^ 4 - y ^ 4) ^ 2 + 2 * x ^ 4 * y ^ 4) = S.w d ((x ^ 4 - y ^ 4) ^ 2) :=
    Valuation.map_add_eq_of_lt_left _ (directional_valuation_lt_of_base_lt_2 S h2 d)
  have hb : S.w d (s ^ 8 + t ^ 8) ≤ m ^ 8 :=
    Valuation.map_add_le _ (by rw [map_pow]; exact pow_le_pow_left₀ zero_le hs 8)
      (by rw [map_pow]; exact pow_le_pow_left₀ zero_le ht 8)
  rw [hf, log_height_add_le_of_finrank_le, map_pow] at hb
  exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) zero_le (by rw [← pow_mul]; exact hb)

theorem maximal_fourth_differences {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (hs : Com_101 D a)
    (h1 : S.wei_121 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.wei_121 a ^ 4 ∧ S.wei_121 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4 ∧
      S.wei_121 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4) (d : S.Dir) (i j : Fin 4) (hij : i ≠ j) (m : Γ)
    (hi : S.w d (a i) ≤ m) (hj : S.w d (a j) ≤ m) :
    S.w d ((a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤
        m ^ 4 * n746359 (S.w d) a ^ 12 ∧
      S.w d ((a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤
        m ^ 4 * n746359 (S.w d) a ^ 12 := by
  have hle : ∀ k, S.w d (a k) ≤ n746359 (S.w d) a := fun k =>
    Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ k)
  have h_le_5681 : ∀ k, S.wei_121 (a k) ≤ n746359 S.wei_121 a := fun k =>
    Finset.le_sup (f := fun k => S.wei_121 (a k)) (Finset.mem_univ k)
  have lie_103 : 0 < n746359 S.wei_121 a :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hs.ne 0))) (h_le_5681 0)
  have h2 : S.wei_121 (2 : F) < 1 := by simpa using S.small
  have det_eq_weight_two_minor : ∀ y x : F, S.wei_121 y ≤ n746359 S.wei_121 a → S.wei_121 x = n746359 S.wei_121 a ^ 4 →
      S.wei_121 (2 * y ^ 4) < S.wei_121 x := by
    intro y x hy hx
    rw [hx, map_mul, map_pow]
    exact lt_of_le_of_lt (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hy 4))
      (mul_lt_of_lt_one_left (pow_pos lie_103 4) h2)
  have h_le_7763 : ∀ x y : F, S.wei_121 x ≤ n746359 S.wei_121 a → S.wei_121 y ≤ n746359 S.wei_121 a →
      S.wei_121 (x ^ 4 - y ^ 4) = n746359 S.wei_121 a ^ 4 →
      S.wei_121 (2 * x ^ 4 * y ^ 4) < S.wei_121 ((x ^ 4 - y ^ 4) ^ 2) := by
    intro x y hx hy hΔ
    rw [map_pow, hΔ, map_mul, map_mul, map_pow, map_pow, mul_assoc, pow_two]
    exact lt_of_le_of_lt (mul_le_mul' le_rfl (mul_le_mul' (pow_le_pow_left₀ zero_le hx 4)
      (pow_le_pow_left₀ zero_le hy 4)))
      (mul_lt_of_lt_one_left (mul_pos (pow_pos lie_103 4) (pow_pos lie_103 4)) h2)
  have h_loc_17818 : a 0 ^ 8 - a 1 ^ 8 = a 2 ^ 8 - a 3 ^ 8 := by linear_combination hs.eq
  have h_loc_7068 : a 0 ^ 8 - a 2 ^ 8 = a 1 ^ 8 - a 3 ^ 8 := by linear_combination hs.eq
  have h_loc_20796 : a 1 ^ 8 + a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 := hs.eq.symm
  have key : S.w d (a 0 ^ 4 - a 1 ^ 4) ≤ m ^ 4 ∨ S.w d (a 0 ^ 4 - a 2 ^ 4) ≤ m ^ 4 ∨
      S.w d (a 1 ^ 4 - a 2 ^ 4) ≤ m ^ 4 := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact Or.inl (valuation_fourth_power_sub_le _ _ _ m hi hj)
    · exact Or.inr (Or.inl (valuation_fourth_power_sub_le _ _ _ m hi hj))
    · exact Or.inr (Or.inr (directional_eighth_sum_estimate S d _ _ _ _ m h_loc_20796 hi hj
        (h_le_7763 _ _ (h_le_5681 1) (h_le_5681 2) h1.2.2)))
    · exact Or.inl (valuation_fourth_power_sub_le _ _ _ m hj hi)
    · exact absurd rfl hij
    · exact Or.inr (Or.inr (valuation_fourth_power_sub_le _ _ _ m hi hj))
    · exact Or.inr (Or.inl (eighth_pow_difference_bound S d _ _ _ _ m h_loc_7068 hi hj
        (det_eq_weight_two_minor _ _ (h_le_5681 2) h1.2.1)))
    · exact Or.inr (Or.inl (valuation_fourth_power_sub_le _ _ _ m hj hi))
    · exact Or.inr (Or.inr (valuation_fourth_power_sub_le _ _ _ m hj hi))
    · exact absurd rfl hij
    · exact Or.inl (eighth_pow_difference_bound S d _ _ _ _ m h_loc_17818 hi hj (det_eq_weight_two_minor _ _ (h_le_5681 1) h1.1))
    · exact Or.inr (Or.inr (directional_eighth_sum_estimate S d _ _ _ _ m h_loc_20796 hj hi
        (h_le_7763 _ _ (h_le_5681 1) (h_le_5681 2) h1.2.2)))
    · exact Or.inr (Or.inl (eighth_pow_difference_bound S d _ _ _ _ m h_loc_7068 hj hi
        (det_eq_weight_two_minor _ _ (h_le_5681 2) h1.2.1)))
    · exact Or.inl (eighth_pow_difference_bound S d _ _ _ _ m h_loc_17818 hj hi (det_eq_weight_two_minor _ _ (h_le_5681 1) h1.1))
    · exact absurd rfl hij
  have := mixed_products_le_scale_pow _ _ _ m _ (valuation_fourth_power_sub_le _ _ _ _ (hle 0) (hle 1))
    (valuation_fourth_power_sub_le _ _ _ _ (hle 0) (hle 2)) (valuation_fourth_power_sub_le _ _ _ _ (hle 1) (hle 2))
    key
  simp only [map_mul, map_pow]
  exact this

theorem pair_max_eq_height {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a c : Fin 4 → F) (X : Γ) (hs : Com_101 D a)
    (h_loc_7251 : ∀ i j, i ≠ j → max (S.wei_121 (a i)) (S.wei_121 (a j)) = n746359 S.wei_121 a)
    (e : F) (he : S.wei_121 e * n746359 S.wei_121 a ^ 8 = f670928 D S.wei_121 a ∧ ∀ i j, i ≠ j → S.wei_121 (a i) = n746359 S.wei_121 a →
      S.wei_121 (a j) = n746359 S.wei_121 a → S.wei_121 (a i ^ 8 + a j ^ 8) = n746359 S.wei_121 a ^ 8 ∧
        S.wei_121 (exi_101 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.wei_121 a)
    (d : S.Dir) (i j : Fin 4) (hij : i ≠ j)
    (hc0 : S.w d (c 0) = S.w d (a i)) (hc1 : S.w d (c 1) = S.w d (a j))
    (hnA : n746359 (S.w d) c = n746359 (S.w d) a) (hep : f670928 D (S.w d) c = f670928 D (S.w d) a)
    (hem : e721402 (S.w d) c < 1) (hR : ¬ measure_regular_on D (S.w d) (S.δ d) c)
    (hxi : max (exists_factorial_unit_bound D (S.w d) c * f670928 D (S.w d) a) (exi_136 D (S.w d) (S.δ d) c 2 ^ 2) ^ 2 ≤ X ^ 2)
    (hdiag : ∀ m, S.w d (a i) ≤ m → S.w d (a j) ≤ m →
      S.w d ((a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤
          m ^ 4 * n746359 (S.w d) a ^ 12 ∧
        S.w d ((a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤
          m ^ 4 * n746359 (S.w d) a ^ 12) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hle : ∀ k, S.w d (a k) ≤ n746359 (S.w d) a := fun k =>
    Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ k)
  have h_le_5681 : ∀ k, S.wei_121 (a k) ≤ n746359 S.wei_121 a := fun k =>
    Finset.le_sup (f := fun k => S.wei_121 (a k)) (Finset.mem_univ k)
  have hpos : ∀ k, 0 < S.w d (a k) := fun k =>
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hs.ne k))
  have lie_103 : 0 < n746359 (S.w d) a := lt_of_lt_of_le (hpos 0) (hle 0)
  have h_loc_1455 : e721402 (S.w d) c = max (S.w d (a i)) (S.w d (a j)) / n746359 (S.w d) a := by
    rw [e721402, hc0, hc1, hnA]
  have hmN : max (S.w d (a i)) (S.w d (a j)) < n746359 (S.w d) a := by
    rw [h_loc_1455] at hem
    exact (div_lt_one₀ lie_103).mp hem
  have hX1 : max (exists_factorial_unit_bound D (S.w d) c * f670928 D (S.w d) a) (exi_136 D (S.w d) (S.δ d) c 2 ^ 2) ≤ X :=
    le_of_pow_le_pow_left₀ (n := 2) (by norm_num) zero_le hxi
  have hXe : (e721402 (S.w d) c * f670928 D (S.w d) a) ^ 2 ≤ X := by
    rw [measure_regular_on, if_pos hem, hep] at hR
    by_cases hp : exists_factorial_unit_bound D (S.w d) c < e721402 (S.w d) c * f670928 D (S.w d) a
    · have hq : e721402 (S.w d) c * f670928 D (S.w d) a ≤ exi_136 D (S.w d) (S.δ d) c 2 :=
        not_lt.mp fun h => hR ⟨hp, h⟩
      exact (pow_le_pow_left₀ zero_le hq 2).trans ((le_max_right _ _).trans hX1)
    · refine le_trans ?_ ((le_max_left _ _).trans hX1)
      rw [pow_two]
      exact mul_le_mul' (not_lt.mp hp) (mul_le_of_le_one_left zero_le hem.le)
  obtain ⟨i', h_arg_7964, h_arg_5105⟩ : ∃ i', S.w d (a i') = max (S.w d (a i)) (S.w d (a j)) ∧
      (i' = i ∨ i' = j) := by
    rcases le_total (S.w d (a i)) (S.w d (a j)) with h | h
    · exact ⟨j, (max_eq_right h).symm, Or.inr rfl⟩
    · exact ⟨i, (max_eq_left h).symm, Or.inl rfl⟩
  have hi'0 : S.wei_121 (a i') = n746359 S.wei_121 a := by
    obtain ⟨l', h_arg_14044, hl'⟩ : ∃ l', (l' = i ∨ l' = j) ∧ S.wei_121 (a l') = n746359 S.wei_121 a := by
      rcases le_total (S.wei_121 (a i)) (S.wei_121 (a j)) with h | h
      · exact ⟨j, Or.inr rfl, (max_eq_right h).symm.trans (h_loc_7251 i j hij)⟩
      · exact ⟨i, Or.inl rfl, (max_eq_left h).symm.trans (h_loc_7251 i j hij)⟩
    have hd' : S.w d (a l') ≤ S.w d (a i') := by
      rw [h_arg_7964]
      rcases h_arg_14044 with h | h <;> rw [h]
      · exact le_max_left _ _
      · exact le_max_right _ _
    exact (base_values_equal S d ((h_le_5681 i').trans hl'.symm.le) hd').trans hl'
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun k => S.w d (a k)
  have h_loc_21313 : S.w d (a k) = n746359 (S.w d) a := hk.symm
  have matrix_comparison_of_local_data : S.wei_121 (a k) = n746359 S.wei_121 a := by
    obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      fun k => S.wei_121 (a k)
    exact (base_values_equal S d ((h_le_5681 k).trans hl.le)
      ((hle l).trans h_loc_21313.symm.le)).trans hl.symm
  have hki : k ≠ i' := by
    intro h
    rw [h, h_arg_7964] at h_loc_21313
    rw [h_loc_21313] at hmN
    exact lt_irrefl _ hmN
  obtain ⟨h_le_8244, hdiff⟩ := he.2 k i' hki matrix_comparison_of_local_data hi'0
  have h_loc_25207 : S.wei_121 (e * (a k ^ 8 + a i' ^ 8)) = f670928 D S.wei_121 a := by
    rw [map_mul, h_le_8244, he.1]
  have h0 : S.wei_121 (exi_101 D a k i' / (a k * a i') - e * (a k ^ 8 + a i' ^ 8)) <
      S.wei_121 (e * (a k ^ 8 + a i' ^ 8)) := by
    rw [h_loc_25207]
    exact hdiff
  have h_loc_21031 := Valuation.map_eq_of_sub_lt _ (directional_valuation_lt_of_base_lt_2 S h0 d)
  have hsum : S.w d (a k ^ 8 + a i' ^ 8) = n746359 (S.w d) a ^ 8 := by
    rw [Valuation.map_add_eq_of_lt_left, map_pow, h_loc_21313]
    rw [map_pow, map_pow, h_loc_21313, h_arg_7964]
    exact pow_lt_pow_left₀ hmN zero_le (by norm_num)
  have h_loc_4764 : e721402 (S.w d) c * n746359 (S.w d) a = S.w d (a i') := by
    rw [h_loc_1455, div_mul_cancel₀ _ lie_103.ne', h_arg_7964]
  have exc_101 : 0 < e721402 (S.w d) c := by
    refine zero_lt_iff.mpr fun h0 => ?_
    rw [h0, zero_mul] at h_loc_4764
    exact (hpos i').ne' h_loc_4764.symm
  have hP : S.w d (exi_101 D a k i') = S.w d e * n746359 (S.w d) a ^ 8 *
      (n746359 (S.w d) a * (e721402 (S.w d) c * n746359 (S.w d) a)) := by
    rw [Valuation.map_div, map_mul, map_mul, hsum, h_loc_21313, ← h_loc_4764] at h_loc_21031
    exact (div_eq_iff (mul_pos lie_103 (mul_pos exc_101 lie_103)).ne').mp h_loc_21031
  have mat_106 : S.w d (exi_101 D a k i') ≤ f670928 D (S.w d) a * n746359 (S.w d) a ^ 2 := by
    unfold f670928
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 lie_103.ne')]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (exi_101 D a q.1 q.2))
      (Finset.mem_univ (k, i'))
  have hQ := hdiag (S.w d (a i')) (by rw [h_arg_7964]; exact le_max_left _ _)
    (by rw [h_arg_7964]; exact le_max_right _ _)
  rw [← h_loc_4764] at hQ
  have e1 : e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4) =
      e ^ 2 * ((a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by ring
  have e2 : e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4) =
      e ^ 2 * ((a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) := by ring
  rw [e1, e2]
  constructor
  · rw [map_mul, map_pow]
    exact (scaled_quadratic_bound _ _ _ _ _ _ lie_103 exc_101 hP mat_106 hQ.1).trans hXe
  · rw [map_mul, map_pow]
    exact (scaled_quadratic_bound _ _ _ _ _ _ lie_103 exc_101 hP mat_106 hQ.2).trans hXe

theorem directional_bound_of_correspondence_29 (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : LatticeSpanningWitness D S.wei_121 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.wei_121 a ^ 4)
    (hO : ¬ ∀ i j, S.wei_121 (a i - a j) < n746359 S.wei_121 a)
    (h_loc_7251 : ∀ i j, i ≠ j → max (S.wei_121 (a i)) (S.wei_121 (a j)) = n746359 S.wei_121 a)
    (hX : X = f670928 D S.wei_121 a ^ 2) (hjm : wei_130 D S.wei_121 S.δ0 a ≤ f670928 D S.wei_121 a)
    (h_loc_6260 : ∀ k, val_173 D S.wei_121 S.δ0 (tra_100 k a) ≤ S.wei_121 2 * f670928 D S.wei_121 a ^ 2)
    (h1 : S.wei_121 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.wei_121 a ^ 4 ∧ S.wei_121 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4 ∧
      S.wei_121 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4)
    (e : F) (he : S.wei_121 e * n746359 S.wei_121 a ^ 8 = f670928 D S.wei_121 a ∧ ∀ i j, i ≠ j → S.wei_121 (a i) = n746359 S.wei_121 a →
      S.wei_121 (a j) = n746359 S.wei_121 a → S.wei_121 (a i ^ 8 + a j ^ 8) = n746359 S.wei_121 a ^ 8 ∧
        S.wei_121 (exi_101 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.wei_121 a)
    (d : S.Dir) (hd : ¬ ∃ q, measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q))
    (hd' : ∃ q, e721402 (S.w d) (exi_103 a (algebraMap K F z) q) < 1) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hxi : valuation_parameter_1 D (S.w d) (S.δ d) a (algebraMap K F z) ≤ X ^ 2 := ht.1.2.2.2 d
  unfold valuation_parameter_1 at hxi
  rw [dif_neg hd, dif_pos hd'] at hxi
  obtain ⟨σ, τ, u, hστ, hc, hu⟩ := twist_eq_unit_mul_permutation a (algebraMap K F z) hd'.choose
  have hu1 : ∀ i, S.w d (u i) = 1 := fun i => by
    rcases hu i with h | h <;> rw [h]
    · exact map_one _
    · exact mapped_root_valuation_eq_one _ z hz
  have hD : ∀ i, D (u i) = 0 := fun i => by
    rcases hu i with h | h <;> rw [h]
    · exact D.map_one_eq_zero
    · exact D.map_algebraMap z
  obtain ⟨h_le_1258, hnA, hep⟩ := unit_scaled_permutation_invariance D (S.w d) a _ u σ τ hστ hc hu1 hD
  have hinj : Function.Injective σ :=
    Finite.injective_iff_surjective.mpr fun i => ⟨τ i, hστ i⟩
  have hei_103 : σ 0 ≠ σ 1 := hinj.ne (by decide)
  exact pair_max_eq_height D S a _ X hs h_loc_7251 e he d (σ 0) (σ 1) hei_103 (h_le_1258 0) (h_le_1258 1) hnA hep
    hd'.choose_spec (fun h => hd ⟨_, h⟩) hxi
    (fun m hi hj => maximal_fourth_differences S a hs h1 d (σ 0) (σ 1) hei_103 m hi hj)

theorem directional_valuation_strict_comparison {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData p K F D) (g h : F) (hgh : S.wei_121 g < S.wei_121 h) (d : S.Dir) :
    S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    simp at hgh
  have h_le_545 : S.w d h ≠ 0 := by simpa using hh
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact zero_lt_iff.mpr h_le_545
  have hg0 : S.wei_121 g ≠ 0 := by simpa using hg
  have log_height_linear_family : S.wei_121 h ≠ 0 := by simpa using hh
  have hgd : S.w d g ≠ 0 := by simpa using hg
  have h_loc_9437 : ∀ {γ γ' : Γ}, γ ≠ 0 → γ' ≠ 0 →
      (γ < γ' ↔ eta_100 γ < eta_100 γ' ∨ eta_100 γ = eta_100 γ' ∧ sum_109 γ' < sum_109 γ) := by
    intro γ γ' h1 h2
    have e : γ < γ' ↔ toLex (eta_100 γ, -sum_109 γ) < toLex (eta_100 γ', -sum_109 γ') := by
      conv_lhs => rw [eq_of_power_series_of_neg_coeff_zero h1, eq_of_power_series_of_neg_coeff_zero h2]
      rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
    rw [e, Prod.Lex.toLex_lt_toLex]
    simp only [neg_lt_neg_iff]
  have hl : eta_100 (S.wei_121 g) < eta_100 (S.wei_121 h) := by
    rcases (h_loc_9437 hg0 log_height_linear_family).mp hgh with h1 | ⟨-, h2⟩
    · exact h1
    · rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1] at h2
      exact absurd h2 (lt_irrefl _)
  exact (h_loc_9437 hgd h_le_545).mpr (Or.inl (by rw [S.size, S.size]; exact hl))

theorem coordinate_le_first_pair_max_1 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (h : ¬ e721402 w c < 1) (k : Fin 4) : w (c k) ≤ max (w (c 0)) (w (c 1)) := by
  have hk : w (c k) ≤ n746359 w c := Finset.le_sup (f := fun k => w (c k)) (Finset.mem_univ k)
  refine le_trans hk ?_
  by_cases hN : n746359 w c = 0
  · rw [hN]
    exact zero_le'
  simp only [e721402, not_lt] at h
  rwa [le_div_iff₀ (zero_lt_iff.mpr hN), one_mul] at h

theorem four_max_of_pair_bounds {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (i j : Fin 4) (h0 : w (a 0) ≤ max (w (a i)) (w (a j)))
    (h1 : w (a 1) ≤ max (w (a i)) (w (a j))) (h2 : w (a 2) ≤ max (w (a i)) (w (a j)))
    (h3 : w (a 3) ≤ max (w (a i)) (w (a j))) :
    w (a i) = n746359 w a ∨ w (a j) = n746359 w a := by
  have hm : max (w (a i)) (w (a j)) = n746359 w a := by
    apply le_antisymm
    · exact max_le (Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ i))
        (Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ j))
    · refine Finset.sup_le fun k _ => ?_
      fin_cases k
      · exact h0
      · exact h1
      · exact h2
      · exact h3
  rcases max_choice (w (a i)) (w (a j)) with h | h <;> rw [h] at hm
  · exact Or.inl hm
  · exact Or.inr hm

theorem maximal_scale_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (e : F) (i j : Fin 4) (B y : F)
    (hN : n746359 S.wei_121 a ≠ 0) (hB : S.wei_121 B = n746359 S.wei_121 a ^ 4) (hy : S.wei_121 y ≤ n746359 S.wei_121 a ^ 8)
    (hby : a i ^ 8 + a j ^ 8 - B ^ 2 = 2 * y) (he0 : S.wei_121 e * n746359 S.wei_121 a ^ 8 = f670928 D S.wei_121 a)
    (hl : S.wei_121 (exi_101 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.wei_121 a)
    (d : S.Dir) (hai : a i ≠ 0) (hi : S.w d (a i) = n746359 (S.w d) a)
    (hj : S.w d (a j) = n746359 (S.w d) a) :
    S.w d e * S.w d B ^ 2 ≤ f670928 D (S.w d) a := by
  have h2 : S.wei_121 2 < 1 := by simpa using S.small
  have h_loc_9978 : 0 < n746359 S.wei_121 a ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h_loc_20404 : S.wei_121 (B ^ 2) = n746359 S.wei_121 a ^ 8 := by
    rw [Valuation.map_pow, hB, ← pow_mul]
  have uniform_points_of_field_descent : S.wei_121 (2 * y) < S.wei_121 (B ^ 2) := by
    rw [h_loc_20404, Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_mul' le_rfl hy) (mul_lt_of_lt_one_left h_loc_9978 h2)
  have hs : a i ^ 8 + a j ^ 8 = B ^ 2 + 2 * y := by rw [← hby]; ring
  have hs0 : S.wei_121 (a i ^ 8 + a j ^ 8) = n746359 S.wei_121 a ^ 8 := by
    rw [hs, Valuation.map_add_eq_of_lt_left _ uniform_points_of_field_descent, h_loc_20404]
  have module_condition_of_valuation_and_aut : S.w d (a i ^ 8 + a j ^ 8) = S.w d B ^ 2 := by
    rw [hs, Valuation.map_add_eq_of_lt_left _ (directional_valuation_strict_comparison S _ _ uniform_points_of_field_descent d), Valuation.map_pow]
  have uniform_points_of_dehomogenization : S.wei_121 (e * (a i ^ 8 + a j ^ 8)) = f670928 D S.wei_121 a := by
    rw [Valuation.map_mul, hs0, he0]
  have hl' : S.wei_121 (exi_101 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) <
      S.wei_121 (e * (a i ^ 8 + a j ^ 8)) := by
    rw [uniform_points_of_dehomogenization]
    exact hl
  have h_diff_61 : S.w d (exi_101 D a i j / (a i * a j)) = S.w d e * S.w d B ^ 2 := by
    have eq : exi_101 D a i j / (a i * a j) = e * (a i ^ 8 + a j ^ 8) +
        (exi_101 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) := by ring
    rw [eq, Valuation.map_add_eq_of_lt_left _ (directional_valuation_strict_comparison S _ _ hl' d),
      Valuation.map_mul, module_condition_of_valuation_and_aut]
  rw [← h_diff_61]
  have h_loc_1758 : n746359 (S.w d) a ≠ 0 := by
    rw [← hi]
    simpa using hai
  have hp : S.w d (exi_101 D a i j) ≤ f670928 D (S.w d) a * n746359 (S.w d) a ^ 2 := by
    unfold f670928
    rw [div_mul_cancel₀ _ (pow_ne_zero _ h_loc_1758)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (exi_101 D a q.1 q.2))
      (Finset.mem_univ (i, j))
  rw [map_div₀, Valuation.map_mul, hi, hj, ← sq]
  calc S.w d (exi_101 D a i j) / n746359 (S.w d) a ^ 2
      ≤ f670928 D (S.w d) a * n746359 (S.w d) a ^ 2 / n746359 (S.w d) a ^ 2 := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul' hp le_rfl
    _ = f670928 D (S.w d) a := mul_div_cancel_right₀ _ (pow_ne_zero _ h_loc_1758)

theorem valuation_mixed_products_le {F : Type} [Field F] (w : Valuation F Γ) (e P R Q : F) (T X : Γ)
    (hP : w e * w P ^ 2 ≤ T) (hR : w e * w R ^ 2 ≤ T) (hQ : w e * w Q ^ 2 ≤ T)
    (hT : T ^ 4 ≤ X ^ 2) :
    w (e ^ 2 * P ^ 2 * R * Q) ≤ X ∧ w (e ^ 2 * P * R ^ 2 * Q) ≤ X := by
  have integral_base_eq : T ^ 2 * T * T = T ^ 4 := by rw [← pow_succ, ← pow_succ]
  constructor
  · apply le_of_pow_le_pow_left₀ two_ne_zero zero_le'
    have e1 : w (e ^ 2 * P ^ 2 * R * Q) ^ 2 =
        (w e * w P ^ 2) ^ 2 * (w e * w R ^ 2) * (w e * w Q ^ 2) := by
      simp only [map_mul, sq]
      ac_rfl
    rw [e1]
    exact le_trans (integral_base_eq ▸ mul_le_mul' (mul_le_mul' (pow_le_pow_left' hP 2) hR) hQ) hT
  · apply le_of_pow_le_pow_left₀ two_ne_zero zero_le'
    have e1 : w (e ^ 2 * P * R ^ 2 * Q) ^ 2 =
        (w e * w R ^ 2) ^ 2 * (w e * w P ^ 2) * (w e * w Q ^ 2) := by
      simp only [map_mul, sq]
      ac_rfl
    rw [e1]
    exact le_trans (integral_base_eq ▸ mul_le_mul' (mul_le_mul' (pow_le_pow_left' hR 2) hP) hQ) hT

theorem directional_bound_of_correspondence_9 (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : LatticeSpanningWitness D S.wei_121 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.wei_121 a ^ 4)
    (hO : ¬ ∀ i j, S.wei_121 (a i - a j) < n746359 S.wei_121 a)
    (h_loc_7251 : ∀ i j, i ≠ j → max (S.wei_121 (a i)) (S.wei_121 (a j)) = n746359 S.wei_121 a)
    (hX : X = f670928 D S.wei_121 a ^ 2) (hjm : wei_130 D S.wei_121 S.δ0 a ≤ f670928 D S.wei_121 a)
    (h_loc_6260 : ∀ k, val_173 D S.wei_121 S.δ0 (tra_100 k a) ≤ S.wei_121 2 * f670928 D S.wei_121 a ^ 2)
    (h1 : S.wei_121 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.wei_121 a ^ 4 ∧ S.wei_121 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4 ∧
      S.wei_121 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4)
    (e : F) (he : S.wei_121 e * n746359 S.wei_121 a ^ 8 = f670928 D S.wei_121 a ∧ ∀ i j, i ≠ j → S.wei_121 (a i) = n746359 S.wei_121 a →
      S.wei_121 (a j) = n746359 S.wei_121 a → S.wei_121 (a i ^ 8 + a j ^ 8) = n746359 S.wei_121 a ^ 8 ∧
        S.wei_121 (exi_101 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.wei_121 a)
    (d : S.Dir) (hd : ¬ ∃ q, measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q))
    (hd' : ¬ ∃ q, e721402 (S.w d) (exi_103 a (algebraMap K F z) q) < 1) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hN : n746359 S.wei_121 a ≠ 0 := by
    have h0 : S.wei_121 (a 0) ≤ n746359 S.wei_121 a :=
      Finset.le_sup (f := fun i => S.wei_121 (a i)) (Finset.mem_univ 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hs.ne 0)) h0)
  have hT : f670928 D (S.w d) a ^ 4 ≤ X ^ 2 := by
    have h := ht.1.2.2.2 d
    unfold valuation_parameter_1 at h
    rw [dif_neg hd, dif_neg hd'] at h
    exact le_trans (pow_le_pow_left' (le_max_left _ _) 4) h
  have coordinate_height_bound_one : S.w d (algebraMap K F z) = 1 := by
    have h_loc_9582 : S.w d (algebraMap K F z) ^ 8 = 1 := by
      rw [← Valuation.map_pow, ← map_pow, hz, map_neg, map_one, Valuation.map_neg,
        Valuation.map_one]
    rcases lt_trichotomy (S.w d (algebraMap K F z)) 1 with h | h | h
    · exact absurd h_loc_9582 (ne_of_lt ((pow_lt_one_iff (by norm_num)).mpr h))
    · exact h
    · exact absurd h_loc_9582 (ne_of_gt ((one_lt_pow_iff (by norm_num)).mpr h))
  have hc : ∀ q k, S.w d (exi_103 a (algebraMap K F z) q k) ≤
      max (S.w d (exi_103 a (algebraMap K F z) q 0)) (S.w d (exi_103 a (algebraMap K F z) q 1)) :=
    fun q k => coordinate_le_first_pair_max_1 (S.w d) _ (fun h => hd' ⟨q, h⟩) k
  have prime_value_eq_inv := four_max_of_pair_bounds (S.w d) a 0 1
    (le_max_left _ _)
    (le_max_right _ _)
    (by simpa [exi_103, max_101, pro_100, exi_116, coordinate_height_bound_one] using hc (0, false) 2)
    (by simpa [exi_103, max_101, pro_100, exi_116, coordinate_height_bound_one] using hc (0, false) 3)
  have h_le_8510 := four_max_of_pair_bounds (S.w d) a 2 3
    (by simpa [exi_103, max_101, pro_100, exi_116, coordinate_height_bound_one] using hc (0, true) 2)
    (by simpa [exi_103, max_101, pro_100, exi_116, coordinate_height_bound_one] using hc (0, true) 3)
    (le_max_left _ _)
    (le_max_right _ _)
  have h_le_2707 := four_max_of_pair_bounds (S.w d) a 0 2
    (le_max_left _ _)
    (by simpa [exi_103, max_101, pro_100, exi_116, coordinate_height_bound_one] using hc (1, false) 2)
    (le_max_right _ _)
    (by simpa [exi_103, max_101, pro_100, exi_116, coordinate_height_bound_one] using hc (1, false) 3)
  have h_loc_5370 := four_max_of_pair_bounds (S.w d) a 1 3
    (by simpa [exi_103, max_101, pro_100, exi_116, coordinate_height_bound_one] using hc (1, true) 2)
    (le_max_left _ _)
    (by simpa [exi_103, max_101, pro_100, exi_116, coordinate_height_bound_one] using hc (1, true) 3)
    (le_max_right _ _)
  have translated_term_eq_add_sub := four_max_of_pair_bounds (S.w d) a 0 3
    (le_max_left _ _)
    (by simpa [exi_103, max_101, pro_100, exi_116, coordinate_height_bound_one] using hc (2, false) 3)
    (by simpa [exi_103, max_101, pro_100, exi_116, coordinate_height_bound_one] using hc (2, false) 2)
    (le_max_right _ _)
  have inf_preserves_matrix_invariants := four_max_of_pair_bounds (S.w d) a 2 1
    (by simpa [exi_103, max_101, pro_100, exi_116, coordinate_height_bound_one] using hc (2, true) 2)
    (le_max_right _ _)
    (le_max_left _ _)
    (by simpa [exi_103, max_101, pro_100, exi_116, coordinate_height_bound_one] using hc (2, true) 3)
  have hcd : ∀ i, S.w d (a i) = n746359 (S.w d) a → S.wei_121 (a i) = n746359 S.wei_121 a := by
    intro i hi
    by_contra h0
    obtain ⟨eventually_eq_of_equal_invariants, -, hj0⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun k => S.wei_121 (a k))
    have e0 : n746359 S.wei_121 a = S.wei_121 (a eventually_eq_of_equal_invariants) := hj0
    have hlt : S.wei_121 (a i) < S.wei_121 (a eventually_eq_of_equal_invariants) := by
      rw [← e0]
      exact lt_of_le_of_ne (Finset.le_sup (f := fun k => S.wei_121 (a k)) (Finset.mem_univ i)) h0
    have h3 := directional_valuation_strict_comparison S _ _ hlt d
    have h4 : S.w d (a eventually_eq_of_equal_invariants) ≤ n746359 (S.w d) a :=
      Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ eventually_eq_of_equal_invariants)
    rw [hi] at h3
    exact lt_irrefl _ (lt_of_lt_of_le h3 h4)
  have key : ∀ i j, i ≠ j → ∀ B y : F, S.wei_121 B = n746359 S.wei_121 a ^ 4 → S.wei_121 y ≤ n746359 S.wei_121 a ^ 8 →
      a i ^ 8 + a j ^ 8 - B ^ 2 = 2 * y → S.w d (a i) = n746359 (S.w d) a →
      S.w d (a j) = n746359 (S.w d) a → S.w d e * S.w d B ^ 2 ≤ f670928 D (S.w d) a :=
    fun i j hij B y hB hy hby hi hj => maximal_scale_comparison S a e i j B y hN hB hy hby he.1
      (he.2 i j hij (hcd i hi) (hcd j hj)).2 d (hs.ne i) hi hj
  have hle : ∀ i, S.wei_121 (a i) ≤ n746359 S.wei_121 a := fun i =>
    Finset.le_sup (f := fun k => S.wei_121 (a k)) (Finset.mem_univ i)
  have h_le_5867 : ∀ i j, S.wei_121 (a i ^ 4 * a j ^ 4) ≤ n746359 S.wei_121 a ^ 8 := fun i j => by
    rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
      show (8 : ℕ) = 4 + 4 from rfl, pow_add]
    exact mul_le_mul' (pow_le_pow_left' (hle i) 4) (pow_le_pow_left' (hle j) 4)
  have number_field_eq : ∀ i, S.wei_121 (a i ^ 8) ≤ n746359 S.wei_121 a ^ 8 := fun i => by
    rw [Valuation.map_pow]
    exact pow_le_pow_left' (hle i) 8
  have h_le_6547 : S.wei_121 (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) ≤ n746359 S.wei_121 a ^ 8 :=
    Valuation.map_add_le _ (Valuation.map_sub_le _ (number_field_eq 1) (number_field_eq 0)) (h_le_5867 0 2)
  have h_le_6052 : S.wei_121 (a 2 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 1 ^ 4) ≤ n746359 S.wei_121 a ^ 8 :=
    Valuation.map_add_le _ (Valuation.map_sub_le _ (number_field_eq 2) (number_field_eq 0)) (h_le_5867 0 1)
  have h_loc_3087 := key 0 1 (by decide) _ _ h1.1 (h_le_5867 0 1) (by ring)
  have h_loc_19479 := key 0 2 (by decide) _ _ h1.2.1 (h_le_5867 0 2) (by ring)
  have h_loc_4298 := key 1 2 (by decide) _ _ h1.2.2 (h_le_5867 1 2) (by ring)
  have h_loc_1206 := key 0 3 (by decide) _ _ h1.2.2 (h_le_5867 1 2) (by linear_combination hs.eq)
  have h_le_6086 := key 1 3 (by decide) _ _ h1.2.1 h_le_6547 (by linear_combination hs.eq)
  have h_le_4899 := key 2 3 (by decide) _ _ h1.1 h_le_6052 (by linear_combination hs.eq)
  have fin := valuation_mixed_products_le (S.w d) e (a 0 ^ 4 - a 1 ^ 4) (a 0 ^ 4 - a 2 ^ 4)
    (a 1 ^ 4 - a 2 ^ 4) (f670928 D (S.w d) a) X
  by_cases t0 : S.w d (a 0) = n746359 (S.w d) a
  · by_cases t1 : S.w d (a 1) = n746359 (S.w d) a
    · by_cases t2 : S.w d (a 2) = n746359 (S.w d) a
      · exact fin (h_loc_3087 t0 t1) (h_loc_19479 t0 t2) (h_loc_4298 t1 t2) hT
      · have matrix_submodule_bound_combined := h_le_8510.resolve_left t2
        exact fin (h_loc_3087 t0 t1) (h_le_6086 t1 matrix_submodule_bound_combined) (h_loc_1206 t0 matrix_submodule_bound_combined) hT
    · have t2 := inf_preserves_matrix_invariants.resolve_right t1
      have matrix_submodule_bound_combined := h_loc_5370.resolve_left t1
      exact fin (h_le_4899 t2 matrix_submodule_bound_combined) (h_loc_19479 t0 t2) (h_loc_1206 t0 matrix_submodule_bound_combined) hT
  · have t1 := prime_value_eq_inv.resolve_left t0
    have t2 := h_le_2707.resolve_left t0
    have matrix_submodule_bound_combined := translated_term_eq_add_sub.resolve_left t0
    exact fin (h_le_4899 t2 matrix_submodule_bound_combined) (h_le_6086 t1 matrix_submodule_bound_combined) (h_loc_4298 t1 t2) hT

theorem directional_valuation_strict_mono {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData p K F D) {x y : F} (h : S.wei_121 x < S.wei_121 y) (d : S.Dir) :
    S.w d x < S.w d y := by
  have hy : y ≠ 0 := by rintro rfl; simp at h
  have hy0 : S.w d y ≠ 0 := by simpa using hy
  by_cases hx : x = 0
  · rw [hx, map_zero]; exact zero_lt_iff.mpr hy0
  have hx0 : S.wei_121 x ≠ 0 := by simpa using hx
  have h_loc_1219 : S.wei_121 y ≠ 0 := by simpa using hy
  have hxd : S.w d x ≠ 0 := by simpa using hx
  have hl : eta_100 (S.wei_121 x) < eta_100 (S.wei_121 y) := by
    have e := h
    rw [eq_of_power_series_of_neg_coeff_zero hx0, eq_of_power_series_of_neg_coeff_zero h_loc_1219, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
      Prod.Lex.toLex_lt_toLex] at e
    rcases e with e | ⟨-, e⟩
    · simpa using e
    · simp [S.sum_compl_eq_zero_1] at e
  rw [eq_of_power_series_of_neg_coeff_zero hxd, eq_of_power_series_of_neg_coeff_zero hy0, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex]
  left
  simpa [S.size] using hl

theorem directional_value_eq_of_close {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData p K F D) {x y : F} (h : S.wei_121 (x - y) < S.wei_121 y)
    (d : S.Dir) : S.w d x = S.w d y := by
  have e : x = (x - y) + y := by ring
  rw [e, Valuation.map_add_eq_of_lt_right _ (directional_valuation_strict_mono S h d)]

theorem directional_constant_eq_one {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData p K F D) (c : K) (h : S.wei_121 (algebraMap K F c) = 1)
    (d : S.Dir) : S.w d (algebraMap K F c) = 1 := by
  have hc : algebraMap K F c ≠ 0 := by
    intro h0; rw [h0, map_zero] at h; exact zero_ne_one h
  refine eq_limit_of_normalized_gap (by simpa using hc) one_ne_zero ?_ ?_
  · rw [S.size, h]
  · rw [S.const d c, ← h, S.sum_compl_eq_zero_1]

theorem directional_bound_of_correspondence_27 (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : LatticeSpanningWitness D S.wei_121 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.wei_121 a ^ 4)
    (hO : ¬ ∀ i j, S.wei_121 (a i - a j) < n746359 S.wei_121 a)
    (h_loc_7251 : ∀ i j, i ≠ j → max (S.wei_121 (a i)) (S.wei_121 (a j)) = n746359 S.wei_121 a)
    (hX : X = f670928 D S.wei_121 a ^ 2) (hjm : wei_130 D S.wei_121 S.δ0 a ≤ f670928 D S.wei_121 a)
    (h_loc_6260 : ∀ k, val_173 D S.wei_121 S.δ0 (tra_100 k a) ≤ S.wei_121 2 * f670928 D S.wei_121 a ^ 2)
    (h1 : S.wei_121 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.wei_121 a ^ 4 ∧ S.wei_121 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4 ∧
      S.wei_121 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4)
    (e : F) (he : S.wei_121 e * n746359 S.wei_121 a ^ 8 = f670928 D S.wei_121 a ∧ ∀ i j, i ≠ j → S.wei_121 (a i) = n746359 S.wei_121 a →
      S.wei_121 (a j) = n746359 S.wei_121 a → S.wei_121 (a i ^ 8 + a j ^ 8) = n746359 S.wei_121 a ^ 8 ∧
        S.wei_121 (exi_101 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.wei_121 a)
    (hK : ∃ c : K, S.wei_121 (algebraMap K F c) = 1 ∧ S.wei_121 (algebraMap K F c - 1) = 1 ∧
      S.wei_121 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4 ∧
      S.wei_121 ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) < n746359 S.wei_121 a ^ 4)
    (hG : ∀ d, S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) = X) :
    ∀ i j, i ≠ j → S.wei_121 (a i) = n746359 S.wei_121 a → S.wei_121 (a j) = n746359 S.wei_121 a →
      ∀ d, S.w d (exi_101 D a i j / (a i * a j)) ≤ f670928 D S.wei_121 a := by
  intro i j hij hi hj d
  obtain ⟨c, hc1, nor_101, hR, hPc⟩ := hK
  have hai : ∀ k, S.wei_121 (a k) ≤ n746359 S.wei_121 a := fun k =>
    Finset.le_sup (f := fun i => S.wei_121 (a i)) (Finset.mem_univ k)
  have hN : n746359 S.wei_121 a ≠ 0 := by
    intro h0
    have h_loc_19828 := hai 0
    rw [h0] at h_loc_19828
    exact hs.ne 0 ((Valuation.zero_iff _).mp (le_antisymm h_loc_19828 zero_le))
  have h2 : S.wei_121 (2 : F) < 1 := by simpa using S.small
  have polynomial_relations : 0 < n746359 S.wei_121 a ^ 4 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h_loc_9978 : 0 < n746359 S.wei_121 a ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h4 : ∀ k, S.wei_121 (a k ^ 4) ≤ n746359 S.wei_121 a ^ 4 := fun k => by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le (hai k) 4
  have h_loc_9582 : ∀ k l, S.wei_121 (a k ^ 4 * a l ^ 4) ≤ n746359 S.wei_121 a ^ 8 := fun k l =>
    calc S.wei_121 (a k ^ 4 * a l ^ 4) = S.wei_121 (a k ^ 4) * S.wei_121 (a l ^ 4) := map_mul _ _ _
      _ ≤ n746359 S.wei_121 a ^ 4 * n746359 S.wei_121 a ^ 4 := mul_le_mul' (h4 k) (h4 l)
      _ = n746359 S.wei_121 a ^ 8 := by rw [← pow_add]
  have h_le_1065 : S.wei_121 (a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4) < n746359 S.wei_121 a ^ 4 := by
    have e : (a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4) ^ 2 = 2 * (a 1 ^ 4 * a 1 ^ 4 +
        a 2 ^ 4 * a 2 ^ 4 + a 0 ^ 4 * a 1 ^ 4 + a 0 ^ 4 * a 2 ^ 4 + a 0 ^ 4 * a 3 ^ 4 +
        a 1 ^ 4 * a 2 ^ 4 + a 1 ^ 4 * a 3 ^ 4 + a 2 ^ 4 * a 3 ^ 4) := by
      linear_combination hs.eq
    have hu : S.wei_121 (a 1 ^ 4 * a 1 ^ 4 + a 2 ^ 4 * a 2 ^ 4 + a 0 ^ 4 * a 1 ^ 4 +
        a 0 ^ 4 * a 2 ^ 4 + a 0 ^ 4 * a 3 ^ 4 + a 1 ^ 4 * a 2 ^ 4 + a 1 ^ 4 * a 3 ^ 4 +
        a 2 ^ 4 * a 3 ^ 4) ≤ n746359 S.wei_121 a ^ 8 := by
      repeat' apply Valuation.map_add_le
      all_goals exact h_loc_9582 _ _
    have hsq : S.wei_121 (a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4) ^ 2 < (n746359 S.wei_121 a ^ 4) ^ 2 := by
      rw [← map_pow, e, map_mul, ← pow_mul]
      calc _ ≤ S.wei_121 2 * n746359 S.wei_121 a ^ 8 := mul_le_mul' le_rfl hu
        _ < n746359 S.wei_121 a ^ 8 := mul_lt_of_lt_one_left h_loc_9978 h2
    exact (pow_lt_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hsq
  have eval2_smul_of_is_homogeneous : ∀ t, S.wei_121 t ≤ n746359 S.wei_121 a ^ 4 →
      S.wei_121 (a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4 - 2 * t) < n746359 S.wei_121 a ^ 4 := fun t ht =>
    lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h_le_1065 (by
      rw [map_mul]
      calc _ ≤ S.wei_121 2 * n746359 S.wei_121 a ^ 4 := mul_le_mul' le_rfl ht
        _ < n746359 S.wei_121 a ^ 4 := mul_lt_of_lt_one_left polynomial_relations h2))
  have hwc := directional_constant_eq_one S c hc1
  have hc' : S.wei_121 (algebraMap K F (1 - c)) = 1 := by
    rw [map_sub, map_one, Valuation.map_sub_swap, nor_101]
  have h_loc_13041 : ∀ d, S.w d (a 0 ^ 4 - a 1 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have h : S.wei_121 ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) <
        S.wei_121 (algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) := by
      rw [map_mul, hc1, one_mul, hR]; exact hPc
    intro d
    rw [directional_value_eq_of_close S h d, map_mul, hwc, one_mul]
  have h_loc_7783 : ∀ d, S.w d (a 1 ^ 4 - a 2 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have h : S.wei_121 ((a 1 ^ 4 - a 2 ^ 4) - algebraMap K F (1 - c) * (a 0 ^ 4 - a 2 ^ 4)) <
        S.wei_121 (algebraMap K F (1 - c) * (a 0 ^ 4 - a 2 ^ 4)) := by
      rw [map_mul, hc', one_mul, hR]
      have e : (a 1 ^ 4 - a 2 ^ 4) - algebraMap K F (1 - c) * (a 0 ^ 4 - a 2 ^ 4) =
          -((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) := by
        rw [map_sub, map_one]; ring
      rw [e, Valuation.map_neg]; exact hPc
    intro d
    rw [directional_value_eq_of_close S h d, map_mul, directional_constant_eq_one S _ hc', one_mul]
  have h_loc_5483 : ∀ d, S.w d (a 0 ^ 4 - a 3 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have h : S.wei_121 ((a 0 ^ 4 - a 3 ^ 4) - (a 1 ^ 4 - a 2 ^ 4)) < S.wei_121 (a 1 ^ 4 - a 2 ^ 4) := by
      have e : (a 0 ^ 4 - a 3 ^ 4) - (a 1 ^ 4 - a 2 ^ 4) =
          a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4 - 2 * (a 1 ^ 4 + a 3 ^ 4) := by ring
      rw [e, h1.2.2]; exact eval2_smul_of_is_homogeneous _ (Valuation.map_add_le _ (h4 1) (h4 3))
    intro d; rw [directional_value_eq_of_close S h d, h_loc_7783]
  have h13 : ∀ d, S.w d (a 1 ^ 4 - a 3 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have h : S.wei_121 ((a 1 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 2 ^ 4)) < S.wei_121 (a 0 ^ 4 - a 2 ^ 4) := by
      have e : (a 1 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 2 ^ 4) =
          a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4 - 2 * (a 0 ^ 4 + a 3 ^ 4) := by ring
      rw [e, hR]; exact eval2_smul_of_is_homogeneous _ (Valuation.map_add_le _ (h4 0) (h4 3))
    intro d; rw [directional_value_eq_of_close S h d]
  have h23 : ∀ d, S.w d (a 2 ^ 4 - a 3 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have h : S.wei_121 ((a 2 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 1 ^ 4)) < S.wei_121 (a 0 ^ 4 - a 1 ^ 4) := by
      have e : (a 2 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 1 ^ 4) =
          a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4 - 2 * (a 0 ^ 4 + a 3 ^ 4) := by ring
      rw [e, h1.1]; exact eval2_smul_of_is_homogeneous _ (Valuation.map_add_le _ (h4 0) (h4 3))
    intro d; rw [directional_value_eq_of_close S h d, h_loc_13041]
  have hsym : ∀ k l d, S.w d (a k ^ 4 - a l ^ 4) = S.w d (a l ^ 4 - a k ^ 4) := by
    intro k l d; rw [← Valuation.map_neg, neg_sub]
  have hT : S.w d (a i ^ 4 - a j ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | exact h_loc_13041 d | exact rfl | exact h_loc_7783 d | exact h_loc_5483 d | exact h13 d | exact h23 d
      | exact (hsym _ _ d).trans (h_loc_13041 d) | exact hsym _ _ d | exact (hsym _ _ d).trans (h_loc_7783 d)
      | exact (hsym _ _ d).trans (h_loc_5483 d) | exact (hsym _ _ d).trans (h13 d)
      | exact (hsym _ _ d).trans (h23 d)
  obtain ⟨hy, happ⟩ := he.2 i j hij hi hj
  have hsq : S.w d ((a i ^ 4 - a j ^ 4) ^ 2) = S.w d (a i ^ 8 + a j ^ 8) := by
    have h : S.wei_121 ((a i ^ 4 - a j ^ 4) ^ 2 - (a i ^ 8 + a j ^ 8)) < S.wei_121 (a i ^ 8 + a j ^ 8) := by
      have e : (a i ^ 4 - a j ^ 4) ^ 2 - (a i ^ 8 + a j ^ 8) = -(2 * (a i ^ 4 * a j ^ 4)) := by
        ring
      rw [e, Valuation.map_neg, map_mul, hy]
      calc _ ≤ S.wei_121 2 * n746359 S.wei_121 a ^ 8 := mul_le_mul' le_rfl (h_loc_9582 i j)
        _ < n746359 S.wei_121 a ^ 8 := mul_lt_of_lt_one_left h_loc_9978 h2
    exact directional_value_eq_of_close S h d
  have hE : S.wei_121 (e * (a i ^ 8 + a j ^ 8)) = f670928 D S.wei_121 a := by rw [map_mul, hy, he.1]
  have hla : S.w d (exi_101 D a i j / (a i * a j)) = S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    rw [directional_value_eq_of_close S (by rw [hE]; exact happ) d, map_mul, ← hsq, map_pow, hT]
  have hG' := hG d
  simp only [map_mul, map_pow, h_loc_13041 d, h_loc_7783 d] at hG'
  have key : (S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2) ^ 2 = f670928 D S.wei_121 a ^ 2 := by
    rw [← hX, ← hG']
    simp only [mul_pow, pow_succ, pow_zero, one_mul]
    ac_rfl
  rw [hla]
  exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp (le_of_eq key)

end ValuationRestriction_6

theorem directional_bound_of_correspondence_31 (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X) (ho : LatticeSpanningWitness D S.wei_121 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.wei_121 a ^ 4)
    (hO : ¬ ∀ i j, S.wei_121 (a i - a j) < n746359 S.wei_121 a) :
    (∃ c : K, S.wei_121 (algebraMap K F c) = 1 ∧ S.wei_121 (algebraMap K F c - 1) = 1 ∧
      S.wei_121 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4 ∧
      S.wei_121 ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) < n746359 S.wei_121 a ^ 4) ∧
    (∀ i j, i ≠ j → S.wei_121 (a i) = n746359 S.wei_121 a → S.wei_121 (a j) = n746359 S.wei_121 a → ∃ κ : K,
      S.wei_121 (algebraMap K F κ) = f670928 D S.wei_121 a ∧
      S.wei_121 (exi_101 D a i j / (a i * a j) - algebraMap K F κ) < f670928 D S.wei_121 a) := by
  have hN : n746359 S.wei_121 a ≠ 0 := by
    have h0 : S.wei_121 (a 0) ≤ n746359 S.wei_121 a :=
      Finset.le_sup (f := fun i => S.wei_121 (a i)) (Finset.mem_univ 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hs.ne 0)) h0)
  obtain ⟨h_loc_7251, hX, hjm, h_loc_6260⟩ := ValuationRestriction_6.directional_bound_of_correspondence_16 lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht ho hA hB hO
  have key : (S.wei_121 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.wei_121 a ^ 4 ∧ S.wei_121 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4 ∧
      S.wei_121 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4) ∧ ∃ e : F, S.wei_121 e * n746359 S.wei_121 a ^ 8 = f670928 D S.wei_121 a ∧ ∀ i j, i ≠ j → S.wei_121 (a i) = n746359 S.wei_121 a →
      S.wei_121 (a j) = n746359 S.wei_121 a → S.wei_121 (a i ^ 8 + a j ^ 8) = n746359 S.wei_121 a ^ 8 ∧
        S.wei_121 (exi_101 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.wei_121 a := by
    by_cases szp_100 : ∀ i, S.wei_121 (a i) = n746359 S.wei_121 a
    · have h_loc_22034 := ValuationRestriction_6.directional_quadruple_bound lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht ho hA hB hO h_loc_7251 hX hjm h_loc_6260 szp_100
      have hlo_128 := ValuationRestriction_6.directional_bound_of_correspondence_21 lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht ho hA hB hO h_loc_7251 hX hjm h_loc_6260 szp_100
      obtain ⟨hP, hR⟩ := ValuationRestriction_6.directional_transformation_bound lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht ho hA hB hO h_loc_7251 hX hjm h_loc_6260 szp_100 h_loc_22034 hlo_128
      have hQ := ValuationRestriction_6.directional_bound_of_correspondence_11 lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht ho hA hB hO h_loc_7251 hX hjm h_loc_6260 szp_100 h_loc_22034 hlo_128
      exact ⟨⟨hP, hR, hQ⟩, ValuationRestriction_6.directional_bound_of_correspondence_30 lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht ho hA hB hO h_loc_7251 hX hjm h_loc_6260 szp_100 h_loc_22034 hlo_128 ⟨hP, hR, hQ⟩⟩
    · have hk : ∃ k, S.wei_121 (a k) < n746359 S.wei_121 a := by
        push_neg at szp_100
        obtain ⟨k, hk⟩ := szp_100
        exact ⟨k, lt_of_le_of_ne (Finset.le_sup (f := fun i => S.wei_121 (a i)) (Finset.mem_univ k)) hk⟩
      have h1 := ValuationRestriction_6.directional_bound_of_correspondence_7 lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht ho hA hB hO h_loc_7251 hX hjm h_loc_6260 hk
      exact ⟨h1, ValuationRestriction_6.directional_bound_of_correspondence_3 lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht ho hA hB hO h_loc_7251 hX hjm h_loc_6260 hk h1⟩
  obtain ⟨h1, e, he⟩ := key
  have he0 := he.1
  have h_loc_15186 := he.2
  have hT : f670928 D S.wei_121 a ≠ 0 := fun h => ht.1.1 (by rw [hX, h]; exact zero_pow two_ne_zero)
  have h_loc_24386 : 0 < X := zero_lt_iff.mpr ht.1.1
  have polynomial_relations : n746359 S.wei_121 a ^ 4 ≠ 0 := pow_ne_zero _ hN
  have hP0 : a 0 ^ 4 - a 1 ^ 4 ≠ 0 := fun h => polynomial_relations (by rw [← h1.1, h, map_zero])
  have hlo_118 : a 0 ^ 4 - a 2 ^ 4 ≠ 0 := fun h => polynomial_relations (by rw [← h1.2.1, h, map_zero])
  have h_ne_zero_368 : a 1 ^ 4 - a 2 ^ 4 ≠ 0 := fun h => polynomial_relations (by rw [← h1.2.2, h, map_zero])
  have h_ne_zero_447 : e ≠ 0 := by
    rintro rfl
    apply hT
    rw [← he0, map_zero, zero_mul]
  have h_loc_18931 : e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h_ne_zero_447) hP0) (pow_ne_zero _ hlo_118)) h_ne_zero_368
  have h_loc_9521 : S.wei_121 (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) = X := by
    simp only [map_mul, map_pow, h1.1, h1.2.1, h1.2.2]
    rw [hX, ← he0, mul_pow, ← pow_mul, ← pow_mul]
    simp only [mul_assoc, ← pow_add]
  have h_loc_19712 : ∀ d, S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧ S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
    intro d
    by_cases h_prime_12 : ∃ q, measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q)
    · exact ValuationRestriction_6.directional_bound_of_correspondence_13 lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht ho hA hB hO h_loc_7251 hX hjm h_loc_6260 h1 e he d h_prime_12
    · by_cases h_loc_17252 : ∃ q, e721402 (S.w d) (exi_103 a (algebraMap K F z) q) < 1
      · exact ValuationRestriction_6.directional_bound_of_correspondence_29 lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht ho hA hB hO h_loc_7251 hX hjm h_loc_6260 h1 e he d h_prime_12 h_loc_17252
      · exact ValuationRestriction_6.directional_bound_of_correspondence_9 lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht ho hA hB hO h_loc_7251 hX hjm h_loc_6260 h1 e he d h_prime_12 h_loc_17252
  have h_loc_24413 : ∀ d, S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) = X := fun d =>
    directional_family_uniform_bound S X ht.1.1 ht.1.2.1 (fun d => S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4))) (fun d => by simpa using h_loc_18931)
      (fun d => (h_loc_19712 d).2) (fun d => by rw [S.size, h_loc_9521]) _ h_loc_18931 (by rw [h_loc_9521]) (fun d => le_rfl) d
  have h2 : ∀ d, S.w d ((a 0 ^ 4 - a 1 ^ 4) / (a 0 ^ 4 - a 2 ^ 4)) ≤ 1 := by
    intro d
    have eq : (a 0 ^ 4 - a 1 ^ 4) / (a 0 ^ 4 - a 2 ^ 4) = (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) / (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) := by
      rw [div_eq_div_iff hlo_118 h_loc_18931]
      ring
    rw [eq, map_div₀, h_loc_24413 d, div_le_one₀ h_loc_24386]
    exact (h_loc_19712 d).1
  have hK := maximal_fourth_difference_estimate S a hN h1.1 h1.2.1 h1.2.2 h2
  have h4 := ValuationRestriction_6.directional_bound_of_correspondence_27 lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht ho hA hB hO h_loc_7251 hX hjm h_loc_6260 h1 e he hK h_loc_24413
  refine ⟨hK, maximal_coordinate_implication S a hs fun i j hij hi hj => ⟨?_, h4 i j hij hi hj⟩⟩
  obtain ⟨hu, hl⟩ := h_loc_15186 i j hij hi hj
  have wed_100 : S.wei_121 (e * (a i ^ 8 + a j ^ 8)) = f670928 D S.wei_121 a := by rw [map_mul, hu, he0]
  have eq : exi_101 D a i j / (a i * a j) = e * (a i ^ 8 + a j ^ 8) +
      (exi_101 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) := by ring
  rw [eq, Valuation.map_add_eq_of_lt_left _ (by rw [wed_100]; exact hl), wed_100]

theorem lex_value_lt_iff {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    γ < γ' ↔ eta_100 γ < eta_100 γ' ∨ (eta_100 γ = eta_100 γ' ∧ sum_109 γ' < sum_109 γ) := by
  have e : γ < γ' ↔ toLex (eta_100 γ, -sum_109 γ) < toLex (eta_100 γ', -sum_109 γ') := by
    conv_lhs => rw [eq_of_power_series_of_neg_coeff_zero h, eq_of_power_series_of_neg_coeff_zero h']
    rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
  rw [e, Prod.Lex.toLex_lt_toLex]
  constructor
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by simp only at h2; omega⟩
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by simp only; omega⟩

theorem directional_lt_of_base_lt_1 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) {g h : F} (hgh : S.wei_121 g < S.wei_121 h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    rw [map_zero] at hgh
    exact absurd hgh (not_lt.mpr zero_le)
  have h_loc_18591 : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact zero_lt_iff.mpr h_loc_18591
  have h_loc_4404 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have h_ne_zero_682 : S.wei_121 g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have h_le_5240 : S.wei_121 h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  have hl : eta_100 (S.wei_121 g) < eta_100 (S.wei_121 h) := by
    rcases (lex_value_lt_iff h_ne_zero_682 h_le_5240).mp hgh with h1 | ⟨-, h2⟩
    · exact h1
    · rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1] at h2
      exact absurd h2 (lt_irrefl 0)
  exact (lex_value_lt_iff h_loc_4404 h_loc_18591).mpr (Or.inl (by rw [S.size, S.size]; exact hl))

theorem directional_unit_constant {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) (c : K) (hc : S.wei_121 (algebraMap K F c) = 1) :
    S.w d (algebraMap K F c) = 1 := by
  have hc0 : algebraMap K F c ≠ 0 := by
    intro h
    rw [h, map_zero] at hc
    exact zero_ne_one hc
  refine eq_limit_of_normalized_gap ((Valuation.ne_zero_iff _).mpr hc0) one_ne_zero ?_ ?_
  · rw [S.size, hc]
  · rw [S.const]
    simp [sum_109]
    rfl

theorem valuation_root_eq_one_1 {F : Type} [Field F] (v : Valuation F Γ) {x : F} (hx : x ^ 8 = -1) :
    v x = 1 := by
  have h_loc_9582 : v x ^ 8 = 1 := by rw [← map_pow, hx, Valuation.map_neg, map_one]
  rcases lt_trichotomy (v x) 1 with h | h | h
  · exact absurd h_loc_9582 (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
  · exact h
  · exact absurd h_loc_9582 (ne_of_gt (one_lt_pow₀ h (by norm_num)))

theorem unequal_dominant_difference_contradiction {F : Type} [Field F] (v : Valuation F Γ) {p q r : F}
    (h : v (p - q) = v (q - r)) (hq : v q < v p) (hr : v r < v p) : False := by
  have e1 : v (p - q) = v p := Valuation.map_sub_eq_of_lt_left v hq
  have spe_100 : v (q - r) < v p := Valuation.map_sub_lt v hq hr
  rw [← h, e1] at spe_100
  exact lt_irrefl _ spe_100

theorem valuation_square_sum_and_difference {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 < 1) {p q : F}
    {T : Γ} (hT : T ≠ 0) (hp : v p = T) (hq : v q = T) (hd : v (p - q) = T) :
    v (p ^ 2 - q ^ 2) = T ^ 2 ∧ v (p ^ 2 + q ^ 2) = T ^ 2 := by
  have polynomial_relation_iff : 0 < T * T := zero_lt_iff.mpr (mul_ne_zero hT hT)
  have hsq : v ((p - q) ^ 2) = T ^ 2 := by rw [map_pow, hd]
  have hs1 : v (2 * q * (p - q)) < v ((p - q) ^ 2) := by
    rw [hsq, map_mul, map_mul, hq, hd, mul_assoc, sq]
    exact mul_lt_of_lt_one_left polynomial_relation_iff h2
  have det_eq_weight_two_minor : v (2 * p * q) < v ((p - q) ^ 2) := by
    rw [hsq, map_mul, map_mul, hp, hq, mul_assoc, sq]
    exact mul_lt_of_lt_one_left polynomial_relation_iff h2
  constructor
  · have e : p ^ 2 - q ^ 2 = (p - q) ^ 2 + 2 * q * (p - q) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left v hs1, hsq]
  · have e : p ^ 2 + q ^ 2 = (p - q) ^ 2 + 2 * p * q := by ring
    rw [e, Valuation.map_add_eq_of_lt_left v det_eq_weight_two_minor, hsq]

theorem four_values_no_unique_max (x : Fin 4 → Γ) (B : Γ) (hle : ∀ k, x k ≤ B) (hex : ∃ k, x k = B)
    (adjoint_relation_of_local_coordinates : ¬ (x 1 < x 0 ∧ x 2 < x 0)) (T1 : ¬ (x 0 < x 1 ∧ x 2 < x 1))
    (adjoint_translation_formula : ¬ (x 0 < x 2 ∧ x 1 < x 2)) (U : ¬ (x 0 < x 3 ∧ x 1 < x 3 ∧ x 2 < x 3))
    (h_loc_11240 : ¬ (x 0 = B ∧ x 1 = B ∧ x 2 < B ∧ x 3 < B))
    (h_loc_16555 : ¬ (x 0 = B ∧ x 2 = B ∧ x 1 < B ∧ x 3 < B))
    (h_loc_11657 : ¬ (x 1 = B ∧ x 2 = B ∧ x 0 < B ∧ x 3 < B))
    (i j : Fin 4) (hij : i ≠ j) (hi : x i < B) (hj : x j < B) : False := by
  have hN : ¬ (x 0 < B ∧ x 1 < B ∧ x 2 < B ∧ x 3 < B) := by
    rintro ⟨a0, a1, a2, a3⟩
    obtain ⟨m, hm⟩ := hex
    fin_cases m <;> simp_all
  clear hex
  have analytic_at_of_local_condition := hle 0
  have l1 := hle 1
  have exists_square_decomposition_of_quartic := hle 2
  have exi_119 := hle 3
  clear hle
  rcases analytic_at_of_local_condition.lt_or_eq with h0 | h0 <;> rcases l1.lt_or_eq with h1 | h1 <;>
    rcases exists_square_decomposition_of_quartic.lt_or_eq with h2 | h2 <;> rcases exi_119.lt_or_eq with h3 | h3 <;>
    fin_cases i <;> fin_cases j <;> simp_all

theorem square_relation_equal_differences {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F) (B : Γ)
    (hB : B ≠ 0) (h2 : v 2 < 1) (hle : ∀ k, v (b k) ≤ B) (hex : ∃ k, v (b k) = B)
    (heq : b 0 ^ 2 + b 3 ^ 2 = b 1 ^ 2 + b 2 ^ 2)
    (h1 : v (b 0 - b 1) = v (b 0 - b 2)) (h3 : v (b 2 - b 1) = v (b 0 - b 2))
    (i j : Fin 4) (hij : i ≠ j) (hi : v (b i) < B) (hj : v (b j) < B) : False := by
  have frame_sub_ne_zero : v (b 1 - b 0) = v (b 0 - b 2) := by rw [Valuation.map_sub_swap, h1]
  have h_loc_20796 : v (b 1 - b 2) = v (b 0 - b 2) := by rw [Valuation.map_sub_swap, h3]
  have frame_endpoint_sub_ne_zero : v (b 2 - b 0) = v (b 0 - b 2) := Valuation.map_sub_swap _ _ _
  have adjoint_relation_of_local_coordinates : ¬ (v (b 1) < v (b 0) ∧ v (b 2) < v (b 0)) := fun ⟨hq, hr⟩ =>
    unequal_dominant_difference_contradiction v (p := b 0) (q := b 1) (r := b 2) (by rw [h1, h_loc_20796]) hq hr
  have T1 : ¬ (v (b 0) < v (b 1) ∧ v (b 2) < v (b 1)) := fun ⟨hq, hr⟩ =>
    unequal_dominant_difference_contradiction v (p := b 1) (q := b 0) (r := b 2) (by rw [frame_sub_ne_zero]) hq hr
  have adjoint_translation_formula : ¬ (v (b 0) < v (b 2) ∧ v (b 1) < v (b 2)) := fun ⟨hq, hr⟩ =>
    unequal_dominant_difference_contradiction v (p := b 2) (q := b 0) (r := b 1) (by rw [frame_endpoint_sub_ne_zero, h1]) hq hr
  have h_lt_310 : ∀ k l, v (b k) < v (b l) → v (b k ^ 2) < v (b l ^ 2) := fun k l h => by
    rw [map_pow, map_pow]
    exact pow_lt_pow_left₀ h zero_le (by norm_num)
  have U : ¬ (v (b 0) < v (b 3) ∧ v (b 1) < v (b 3) ∧ v (b 2) < v (b 3)) := by
    rintro ⟨symmetric_shear_conjugation, g1, g2⟩
    have e : b 3 ^ 2 = b 1 ^ 2 + b 2 ^ 2 - b 0 ^ 2 := by linear_combination heq
    have := Valuation.map_sub_lt v (Valuation.map_add_lt v (h_lt_310 1 3 g1) (h_lt_310 2 3 g2))
      (h_lt_310 0 3 symmetric_shear_conjugation)
    rw [← e] at this
    exact lt_irrefl _ this
  have small : ∀ k l, v (b k) < B → v (b l) < B →
      v (b k ^ 2 - b l ^ 2) < B ^ 2 ∧ v (b k ^ 2 + b l ^ 2) < B ^ 2 := fun k l hk hl => by
    have hk' : v (b k ^ 2) < B ^ 2 := by
      rw [map_pow]; exact pow_lt_pow_left₀ hk zero_le (by norm_num)
    have hl' : v (b l ^ 2) < B ^ 2 := by
      rw [map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
    exact ⟨Valuation.map_sub_lt v hk' hl', Valuation.map_add_lt v hk' hl'⟩
  have h_loc_11240 : ¬ (v (b 0) = B ∧ v (b 1) = B ∧ v (b 2) < B ∧ v (b 3) < B) := by
    rintro ⟨symmetric_shear_conjugation, g1, g2, lift_compatibility_of_intertwining⟩
    have hV : v (b 0 - b 2) = B := by
      rw [Valuation.map_sub_eq_of_lt_left v (by rw [symmetric_shear_conjugation]; exact g2), symmetric_shear_conjugation]
    have := (valuation_square_sum_and_difference v h2 hB symmetric_shear_conjugation g1 (h1.trans hV)).1
    have e : b 0 ^ 2 - b 1 ^ 2 = b 2 ^ 2 - b 3 ^ 2 := by linear_combination heq
    rw [e] at this
    exact absurd this (ne_of_lt (small 2 3 g2 lift_compatibility_of_intertwining).1)
  have h_loc_16555 : ¬ (v (b 0) = B ∧ v (b 2) = B ∧ v (b 1) < B ∧ v (b 3) < B) := by
    rintro ⟨symmetric_shear_conjugation, g2, g1, lift_compatibility_of_intertwining⟩
    have hV : v (b 0 - b 1) = B := by
      rw [Valuation.map_sub_eq_of_lt_left v (by rw [symmetric_shear_conjugation]; exact g1), symmetric_shear_conjugation]
    have := (valuation_square_sum_and_difference v h2 hB symmetric_shear_conjugation g2 (h1.symm.trans hV)).1
    have e : b 0 ^ 2 - b 2 ^ 2 = b 1 ^ 2 - b 3 ^ 2 := by linear_combination heq
    rw [e] at this
    exact absurd this (ne_of_lt (small 1 3 g1 lift_compatibility_of_intertwining).1)
  have h_loc_11657 : ¬ (v (b 1) = B ∧ v (b 2) = B ∧ v (b 0) < B ∧ v (b 3) < B) := by
    rintro ⟨g1, g2, symmetric_shear_conjugation, lift_compatibility_of_intertwining⟩
    have hV : v (b 1 - b 0) = B := by
      rw [Valuation.map_sub_eq_of_lt_left v (by rw [g1]; exact symmetric_shear_conjugation), g1]
    have := (valuation_square_sum_and_difference v h2 hB g2 g1 (h3.trans (frame_sub_ne_zero.symm.trans hV))).2
    have e : b 2 ^ 2 + b 1 ^ 2 = b 0 ^ 2 + b 3 ^ 2 := by linear_combination -heq
    rw [e] at this
    exact absurd this (ne_of_lt (small 0 3 symmetric_shear_conjugation lift_compatibility_of_intertwining).2)
  exact four_values_no_unique_max (fun k => v (b k)) B hle hex adjoint_relation_of_local_coordinates T1 adjoint_translation_formula U h_loc_11240 h_loc_16555 h_loc_11657 i j hij hi hj

theorem height_eq_of_same_values {F : Type} [Field F] (v : Valuation F Γ) (a b : Fin 4 → F)
    (h1 : ∀ k, ∃ l, v (b k) = v (a l)) (h2 : ∀ l, ∃ k, v (a l) = v (b k)) :
    n746359 v b = n746359 v a := by
  unfold n746359
  apply le_antisymm
  · refine Finset.sup_le fun k _ => ?_
    obtain ⟨l, hl⟩ := h1 k
    rw [hl]
    exact Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ l)
  · refine Finset.sup_le fun l _ => ?_
    obtain ⟨k, hk⟩ := h2 l
    rw [hk]
    exact Finset.le_sup (f := fun i => v (b i)) (Finset.mem_univ k)

theorem max_pair_comparison {F : Type} [Field F] (v : Valuation F Γ) (a b : Fin 4 → F)
    (i j : Fin 4) (hij : i ≠ j) (hi : v (b 0) = v (a i)) (hj : v (b 1) = v (a j))
    (hn : n746359 v b = n746359 v a) (ha : n746359 v a ≠ 0)
    (hno : ∀ i j, i ≠ j → v (a i) < n746359 v a → v (a j) < n746359 v a → False) : ¬ e721402 v b < 1 := by
  intro h
  unfold e721402 at h
  rw [hn, div_lt_one₀ (zero_lt_iff.mpr ha), max_lt_iff, hi, hj] at h
  exact hno i j hij h.1 h.2

theorem directional_bound_of_correspondence_22 (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X) (ho : LatticeSpanningWitness D S.wei_121 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1) (hO : ¬ ∀ i j, S.wei_121 (a i - a j) < n746359 S.wei_121 a)
    (hK : (∃ c : K, S.wei_121 (algebraMap K F c) = 1 ∧ S.wei_121 (algebraMap K F c - 1) = 1 ∧
      S.wei_121 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4 ∧
      S.wei_121 ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) < n746359 S.wei_121 a ^ 4)) :
    ∀ d q, ¬ e721402 (S.w d) (exi_103 a (algebraMap K F z) q) < 1 := by
  intro d
  obtain ⟨c, hc1, nor_101, hB0, hlt⟩ := hK
  have h2 : S.w d 2 < 1 := by
    have := directional_lt_of_base_lt_1 S d (g := 2) (h := 1) (by rw [map_one]; simpa using S.small)
    rwa [map_one] at this
  have h_loc_18056 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hζ : S.w d (algebraMap K F z) = 1 := valuation_root_eq_one_1 _ h_loc_18056
  have h_le_1258 : S.w d (algebraMap K F c) = 1 := directional_unit_constant S d c hc1
  have h_loc_2520 : S.w d (algebraMap K F c - 1) = 1 := by
    rw [← map_one (algebraMap K F), ← map_sub]
    exact directional_unit_constant S d _ (by rw [map_sub, map_one]; exact nor_101)
  have hlt' : S.w d ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) <
      S.w d (a 0 ^ 4 - a 2 ^ 4) := directional_lt_of_base_lt_1 S d (by rw [hB0]; exact hlt)
  have e1 : S.w d (a 0 ^ 4 - a 1 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have e : a 0 ^ 4 - a 1 ^ 4 = algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4) +
        ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) := by ring
    have h' : S.w d (algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
      rw [map_mul, h_le_1258, one_mul]
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [h']; exact hlt'), h']
  have spe_100 : S.w d (a 2 ^ 4 - a 1 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have e : a 2 ^ 4 - a 1 ^ 4 = (algebraMap K F c - 1) * (a 0 ^ 4 - a 2 ^ 4) +
        ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) := by ring
    have h' : S.w d ((algebraMap K F c - 1) * (a 0 ^ 4 - a 2 ^ 4)) =
        S.w d (a 0 ^ 4 - a 2 ^ 4) := by
      rw [map_mul, h_loc_2520, one_mul]
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [h']; exact hlt'), h']
  have hle : ∀ k, S.w d (a k) ≤ n746359 (S.w d) a := fun k =>
    Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ k)
  have hnA : n746359 (S.w d) a ≠ 0 := by
    intro h
    have := hle 0
    rw [h] at this
    exact hs.ne 0 ((Valuation.zero_iff _).mp (le_antisymm this zero_le))
  have hno : ∀ i j, i ≠ j → S.w d (a i) < n746359 (S.w d) a → S.w d (a j) < n746359 (S.w d) a →
      False := by
    intro i j hij hi hj
    obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.w d (a i))
    refine square_relation_equal_differences (S.w d) (fun k => a k ^ 4) (n746359 (S.w d) a ^ 4) (pow_ne_zero _ hnA)
      h2 (fun k => ?_) ⟨m, ?_⟩ ?_ e1 spe_100 i j hij ?_ ?_
    · simp only [map_pow]
      exact pow_le_pow_left₀ zero_le (hle k) 4
    · simp only [map_pow]
      have hm' : n746359 (S.w d) a = S.w d (a m) := hm
      rw [hm']
    · have := hs.eq
      linear_combination this
    · simp only [map_pow]
      exact pow_lt_pow_left₀ hi zero_le (by norm_num)
    · simp only [map_pow]
      exact pow_lt_pow_left₀ hj zero_le (by norm_num)
  rintro ⟨i, s⟩
  fin_cases i <;> cases s
  · exact max_pair_comparison _ a _ 0 1 (by decide) (by simp [exi_103, max_101, pro_100])
      (by simp [exi_103, max_101, pro_100]) (by simp [exi_103, max_101, pro_100]) hnA hno
  · exact max_pair_comparison _ a _ 2 3 (by decide) (by simp [exi_103, max_101, pro_100, exi_116])
      (by simp [exi_103, max_101, pro_100, exi_116])
      (height_eq_of_same_values _ a _
        (fun k => by fin_cases k <;> simp [exi_103, max_101, pro_100, exi_116, Fin.exists_fin_succ])
        (fun l => by fin_cases l <;> simp [exi_103, max_101, pro_100, exi_116, Fin.exists_fin_succ]))
      hnA hno
  · exact max_pair_comparison _ a _ 0 2 (by decide) (by simp [exi_103, max_101, pro_100])
      (by simp [exi_103, max_101, pro_100])
      (height_eq_of_same_values _ a _
        (fun k => by fin_cases k <;> simp [exi_103, max_101, pro_100, Fin.exists_fin_succ])
        (fun l => by fin_cases l <;> simp [exi_103, max_101, pro_100, Fin.exists_fin_succ]))
      hnA hno
  · exact max_pair_comparison _ a _ 1 3 (by decide) (by simp [exi_103, max_101, pro_100, exi_116])
      (by simp [exi_103, max_101, pro_100, exi_116])
      (height_eq_of_same_values _ a _
        (fun k => by fin_cases k <;> simp [exi_103, max_101, pro_100, exi_116, Fin.exists_fin_succ])
        (fun l => by fin_cases l <;> simp [exi_103, max_101, pro_100, exi_116, Fin.exists_fin_succ]))
      hnA hno
  · exact max_pair_comparison _ a _ 0 3 (by decide) (by simp [exi_103, max_101, pro_100])
      (by simp [exi_103, max_101, pro_100, hζ])
      (height_eq_of_same_values _ a _
        (fun k => by fin_cases k <;> simp [exi_103, max_101, pro_100, hζ, Fin.exists_fin_succ])
        (fun l => by fin_cases l <;> simp [exi_103, max_101, pro_100, hζ, Fin.exists_fin_succ]))
      hnA hno
  · exact max_pair_comparison _ a _ 2 1 (by decide) (by simp [exi_103, max_101, pro_100, exi_116])
      (by simp [exi_103, max_101, pro_100, exi_116, hζ])
      (height_eq_of_same_values _ a _
        (fun k => by fin_cases k <;> simp [exi_103, max_101, pro_100, exi_116, hζ, Fin.exists_fin_succ])
        (fun l => by fin_cases l <;> simp [exi_103, max_101, pro_100, exi_116, hζ, Fin.exists_fin_succ]))
      hnA hno

theorem lt_of_leading_lt {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : eta_100 γ < eta_100 γ') :
    γ < γ' := by
  rw [eq_of_power_series_of_neg_coeff_zero h, eq_of_power_series_of_neg_coeff_zero h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem leading_strict_mono_of_order_eq {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : sum_109 γ = 0)
    (ho' : sum_109 γ' = 0) (hlt : γ < γ') : eta_100 γ < eta_100 γ' := by
  rw [eq_of_power_series_of_neg_coeff_zero h, eq_of_power_series_of_neg_coeff_zero h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex] at hlt
  rcases hlt with hlt | ⟨-, hlt⟩
  · exact hlt
  · simp only at hlt
    omega

theorem directional_valuation_algebra_map {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) (c : K) :
    S.w d (algebraMap K F c) = S.wei_121 (algebraMap K F c) := by
  by_cases hc : algebraMap K F c = 0
  · rw [hc, map_zero, map_zero]
  · exact eq_limit_of_normalized_gap (by simpa using hc) (by simpa using hc) (S.size d _)
      (by rw [S.const d c, S.sum_compl_eq_zero_1])

theorem directional_strict_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) {x y : F}
    (h : S.wei_121 x < S.wei_121 y) : S.w d x < S.w d y := by
  have hy : y ≠ 0 := by
    rintro rfl
    simp at h
  by_cases hx : x = 0
  · subst hx
    rw [map_zero]
    exact zero_lt_iff.mpr (by simpa using hy)
  · apply lt_of_leading_lt (by simpa using hx) (by simpa using hy)
    rw [S.size, S.size]
    exact leading_strict_mono_of_order_eq (by simpa using hx) (by simpa using hy) (S.sum_compl_eq_zero_1 x) (S.sum_compl_eq_zero_1 y) h

theorem valuation_eighth_root_neg_one_4 {F : Type} [Field F] (w : Valuation F Γ) {ζ : F}
    (h : ζ ^ 8 = -1) : w ζ = 1 := by
  have h_loc_9582 : w ζ ^ 8 = 1 := by rw [← map_pow, h, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with hl | he | hg
  · exact absurd h_loc_9582 (ne_of_lt (pow_lt_one₀ zero_le hl (by norm_num)))
  · exact he
  · exact absurd h_loc_9582 (ne_of_gt (one_lt_pow₀ hg (by norm_num)))

theorem exists_twist_permutation {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    ∃ σ : Fin 4 → Fin 4, Function.Bijective σ ∧ ∃ u : Fin 4 → F, (∀ k, u k = 1 ∨ u k = ζ) ∧
      ∀ k, exi_103 a ζ q k = u k * a (σ k) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact ⟨![0, 1, 2, 3], by decide, fun _ => 1, fun _ => Or.inl rfl,
      fun k => by fin_cases k <;> simp [exi_103, max_101, pro_100]⟩
  · exact ⟨![2, 3, 0, 1], by decide, fun _ => 1, fun _ => Or.inl rfl,
      fun k => by fin_cases k <;> simp [exi_103, max_101, pro_100, exi_116]⟩
  · exact ⟨![0, 2, 1, 3], by decide, fun _ => 1, fun _ => Or.inl rfl,
      fun k => by fin_cases k <;> simp [exi_103, max_101, pro_100]⟩
  · exact ⟨![1, 3, 0, 2], by decide, fun _ => 1, fun _ => Or.inl rfl,
      fun k => by fin_cases k <;> simp [exi_103, max_101, pro_100, exi_116]⟩
  · exact ⟨![0, 3, 2, 1], by decide, ![1, ζ, 1, ζ], fun k => by fin_cases k <;> simp,
      fun k => by fin_cases k <;> simp [exi_103, max_101, pro_100]⟩
  · exact ⟨![2, 1, 0, 3], by decide, ![1, ζ, 1, ζ], fun k => by fin_cases k <;> simp,
      fun k => by fin_cases k <;> simp [exi_103, max_101, pro_100, exi_116]⟩

theorem exists_value_preserving_permutation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (q : Fin 3 × Bool) :
    ∃ σ : Fin 4 → Fin 4, Function.Bijective σ ∧
      (∀ k, w (exi_103 a (algebraMap K F z) q k) = w (a (σ k))) ∧
      ∀ k l, w (exi_101 D (exi_103 a (algebraMap K F z) q) k l) = w (exi_101 D a (σ k) (σ l)) := by
  obtain ⟨σ, hσ, u, hu, hb⟩ := exists_twist_permutation a (algebraMap K F z) q
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hw : ∀ k, w (u k) = 1 := fun k => by
    rcases hu k with h | h
    · rw [h, map_one]
    · rw [h]
      exact valuation_eighth_root_neg_one_4 w hζ
  have hD : ∀ k, D (u k) = 0 := fun k => by
    rcases hu k with h | h
    · rw [h, Derivation.map_one_eq_zero]
    · rw [h, Derivation.map_algebraMap]
  refine ⟨σ, hσ, fun k => by rw [hb, map_mul, hw, one_mul], fun k l => ?_⟩
  have e : exi_101 D (exi_103 a (algebraMap K F z) q) k l = u k * u l * exi_101 D a (σ k) (σ l) := by
    simp only [exi_101, hb, Derivation.leibniz, hD, smul_eq_mul]
    ring
  rw [e, map_mul, map_mul, hw, hw, one_mul, one_mul]

theorem height_eq_of_permuted_values {F : Type} [Field F] (w : Valuation F Γ) (a b : Fin 4 → F)
    (σ : Fin 4 → Fin 4) (hσ : Function.Bijective σ) (hb : ∀ k, w (b k) = w (a (σ k))) :
    n746359 w b = n746359 w a := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun k _ => by
      rw [hb]
      exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ (σ k))
  · exact Finset.sup_le fun k _ => by
      obtain ⟨j, rfl⟩ := hσ.2 k
      rw [← hb]
      exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ j)

theorem first_or_second_maximal {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (N : Γ) (hN : N ≠ 0) (hnA : n746359 w b = N) (h0 : w (b 0) ≤ N) (h1 : w (b 1) ≤ N)
    (h : ¬ e721402 w b < 1) : w (b 0) = N ∨ w (b 1) = N := by
  unfold e721402 at h
  rw [hnA, div_lt_one₀ (zero_lt_iff.mpr hN), not_lt] at h
  rcases max_choice (w (b 0)) (w (b 1)) with e | e
  · rw [e] at h
    exact Or.inl (le_antisymm h0 h)
  · rw [e] at h
    exact Or.inr (le_antisymm h1 h)

theorem pairwise_disjunction {P : Fin 4 → Prop} (e1 : P 0 ∨ P 1) (e2 : P 0 ∨ P 2)
    (spe_100 : P 0 ∨ P 3) (finite_prime_condition_of_max_valuation_diff : P 2 ∨ P 3) (integral_polynomial_hypothesis_of_aux_conditions : P 1 ∨ P 3) (eval_zero_combination_eq_sq : P 2 ∨ P 1) :
    ∀ k l, k ≠ l → P k ∨ P l := by
  intro k l exists_compatible_local_transform
  fin_cases k <;> fin_cases l <;> simp at exists_compatible_local_transform ⊢ <;> tauto

theorem exists_constant_differential_scale {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) (a : Fin 4 → F) (eva_108 : ∀ i, a i ≠ 0)
    (i j : Fin 4) (κ : K) (hκ : S.wei_121 (algebraMap K F κ) = f670928 D S.wei_121 a)
    (hl : S.wei_121 (exi_101 D a i j / (a i * a j) - algebraMap K F κ) < f670928 D S.wei_121 a) :
    S.w d (exi_101 D a i j) = f670928 D S.wei_121 a * (S.w d (a i) * S.w d (a j)) := by
  rw [← hκ] at hl
  have h2 := directional_strict_comparison S d hl
  have h3 := (S.w d).map_add_eq_of_lt_left h2
  rw [add_sub_cancel, directional_valuation_algebra_map, hκ] at h3
  have e : exi_101 D a i j = exi_101 D a i j / (a i * a j) * (a i * a j) :=
    (div_mul_cancel₀ _ (mul_ne_zero (eva_108 i) (eva_108 j))).symm
  rw [e, map_mul, h3, map_mul]

theorem directional_bound_of_correspondence_25 (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X) (ho : LatticeSpanningWitness D S.wei_121 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.wei_121 a ^ 4)
    (hO : ¬ ∀ i j, S.wei_121 (a i - a j) < n746359 S.wei_121 a)
    (hK : (∃ c : K, S.wei_121 (algebraMap K F c) = 1 ∧ S.wei_121 (algebraMap K F c - 1) = 1 ∧
      S.wei_121 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4 ∧
      S.wei_121 ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) < n746359 S.wei_121 a ^ 4) ∧
    (∀ i j, i ≠ j → S.wei_121 (a i) = n746359 S.wei_121 a → S.wei_121 (a j) = n746359 S.wei_121 a → ∃ κ : K,
      S.wei_121 (algebraMap K F κ) = f670928 D S.wei_121 a ∧
      S.wei_121 (exi_101 D a i j / (a i * a j) - algebraMap K F κ) < f670928 D S.wei_121 a))
    (hF : ∀ d q, ¬ e721402 (S.w d) (exi_103 a (algebraMap K F z) q) < 1) :
    ∀ d q, ¬ measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q) := by
  intro d q0 hlo_118
  have eva_108 : ∀ i, a i ≠ 0 := hs.ne
  have hX : X ≠ 0 := ht.1.1
  have h_lt_475 : f670928 D S.wei_121 a ≠ 0 := by
    intro h0
    apply hX
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  have hN : n746359 (S.w d) a ≠ 0 := by
    intro h0
    have : S.w d (a 0) ≤ n746359 (S.w d) a :=
      Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ 0)
    rw [h0] at this
    exact eva_108 0 (by simpa using le_antisymm this zero_le)
  have hsub : ∀ k, S.wei_121 (a k) ≠ n746359 S.wei_121 a → S.w d (a k) ≠ n746359 (S.w d) a := by
    intro k hk
    obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.wei_121 (a i))
    have h1 : S.wei_121 (a k) < S.wei_121 (a m) := by
      rw [← hm]
      exact lt_of_le_of_ne (Finset.le_sup (f := fun i => S.wei_121 (a i)) (Finset.mem_univ k)) hk
    have h2 := directional_strict_comparison S d h1
    exact ne_of_lt (lt_of_lt_of_le h2
      (Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ m)))
  have hG : ∀ q, S.w d (exi_103 a (algebraMap K F z) q 0) = n746359 (S.w d) a ∨
      S.w d (exi_103 a (algebraMap K F z) q 1) = n746359 (S.w d) a := by
    intro q
    obtain ⟨σ, hσ, hwb, -⟩ := exists_value_preserving_permutation D (S.w d) a z hz q
    have hnA := height_eq_of_permuted_values (S.w d) a _ σ hσ hwb
    refine first_or_second_maximal (S.w d) _ _ hN hnA ?_ ?_ (hF d q)
    · rw [hwb]
      exact Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ _)
    · rw [hwb]
      exact Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ _)
  have h_loc_4452 : S.w d (algebraMap K F z) = 1 :=
    valuation_eighth_root_neg_one_4 _ (by rw [← map_pow, hz, map_neg, map_one])
  have h_ne_17 : ∀ k l, k ≠ l → S.w d (a k) = n746359 (S.w d) a ∨ S.w d (a l) = n746359 (S.w d) a := by
    have e1 := hG (0, false)
    have e2 := hG (1, false)
    have spe_100 := hG (2, false)
    have finite_prime_condition_of_max_valuation_diff := hG (0, true)
    have integral_polynomial_hypothesis_of_aux_conditions := hG (1, true)
    have eval_zero_combination_eq_sq := hG (2, true)
    simp [exi_103, max_101, pro_100, exi_116, h_loc_4452] at e1 e2 spe_100 finite_prime_condition_of_max_valuation_diff integral_polynomial_hypothesis_of_aux_conditions eval_zero_combination_eq_sq
    exact pairwise_disjunction (P := fun i => S.w d (a i) = n746359 (S.w d) a) e1 e2 spe_100 finite_prime_condition_of_max_valuation_diff integral_polynomial_hypothesis_of_aux_conditions eval_zero_combination_eq_sq
  have hlo_168 : ∀ i j, i ≠ j → S.w d (a i) = n746359 (S.w d) a → S.w d (a j) = n746359 (S.w d) a →
      f670928 D S.wei_121 a * n746359 (S.w d) a ^ 2 ≤ S.w d (exi_101 D a i j) := by
    intro i j hij hi hj
    have mul_vec_mem_kernel : S.wei_121 (a i) = n746359 S.wei_121 a := by
      by_contra h
      exact hsub i h hi
    have hj0 : S.wei_121 (a j) = n746359 S.wei_121 a := by
      by_contra h
      exact hsub j h hj
    obtain ⟨κ, hκ, hl⟩ := hK.2 i j hij mul_vec_mem_kernel hj0
    rw [exists_constant_differential_scale S d a eva_108 i j κ hκ hl, hi, hj, sq]
  have lie_word_bound_condition : ∀ q, f670928 D S.wei_121 a ≤ o153732 D (S.w d) (exi_103 a (algebraMap K F z) q) := by
    intro q
    obtain ⟨σ, hσ, hwb, mat_106⟩ := exists_value_preserving_permutation D (S.w d) a z hz q
    have hnA := height_eq_of_permuted_values (S.w d) a _ σ hσ hwb
    have hnn : o153732 D (S.w d) (exi_103 a (algebraMap K F z) q) =
        max (S.w d (exi_101 D a (σ 0) (σ 1))) (S.w d (exi_101 D a (σ 2) (σ 3))) / n746359 (S.w d) a ^ 2 := by
      unfold o153732
      rw [hnA, mat_106, mat_106]
    rw [hnn, le_div_iff₀ (zero_lt_iff.mpr (pow_ne_zero 2 hN))]
    by_cases hei_103 : S.w d (a (σ 0)) = n746359 (S.w d) a ∧ S.w d (a (σ 1)) = n746359 (S.w d) a
    · exact le_trans (hlo_168 _ _ (hσ.1.ne (by decide)) hei_103.1 hei_103.2) (le_max_left _ _)
    · have hx : ∃ x, ¬ S.w d (a x) = n746359 (S.w d) a ∧ x ≠ σ 2 ∧ x ≠ σ 3 := by
        by_cases h0 : S.w d (a (σ 0)) = n746359 (S.w d) a
        · exact ⟨σ 1, fun h => hei_103 ⟨h0, h⟩, hσ.1.ne (by decide), hσ.1.ne (by decide)⟩
        · exact ⟨σ 0, h0, hσ.1.ne (by decide), hσ.1.ne (by decide)⟩
      obtain ⟨x, hx, hx2, hx3⟩ := hx
      have h2 := (h_ne_17 x (σ 2) hx2).resolve_left hx
      have h3 := (h_ne_17 x (σ 3) hx3).resolve_left hx
      exact le_trans (hlo_168 _ _ (hσ.1.ne (by decide)) h2 h3) (le_max_right _ _)
  have h : ∃ q, measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q) := ⟨q0, hlo_118⟩
  have hq := h.choose_spec
  set b := exi_103 a (algebraMap K F z) h.choose with h_arg_12842
  have hxi : valuation_parameter_1 D (S.w d) (S.δ d) a (algebraMap K F z) = distinguished_value_1 D (S.w d) (S.δ d) b := by
    unfold valuation_parameter_1
    rw [dif_pos h]
  unfold measure_regular_on at hq
  rw [if_neg (hF d h.choose)] at hq
  have hlt : o153732 D (S.w d) b < f670928 D (S.w d) b := hq.2.2.1
  have hz2 : (o153732 D (S.w d) b * f670928 D (S.w d) b) ^ 2 ≤ distinguished_value_1 D (S.w d) (S.δ d) b := by
    unfold distinguished_value_1
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have noe_100 : distinguished_value_1 D (S.w d) (S.δ d) b ≤ f670928 D S.wei_121 a ^ 4 := by
    rw [← hxi, ← hB]
    exact ht.1.2.2.2 d
  have hk := lie_word_bound_condition h.choose
  have hpos : 0 < f670928 D S.wei_121 a := zero_lt_iff.mpr h_lt_475
  have hm : f670928 D S.wei_121 a * f670928 D S.wei_121 a < o153732 D (S.w d) b * f670928 D (S.w d) b :=
    calc f670928 D S.wei_121 a * f670928 D S.wei_121 a ≤ o153732 D (S.w d) b * f670928 D S.wei_121 a :=
          mul_le_mul_of_nonneg_right hk zero_le
      _ < o153732 D (S.w d) b * f670928 D (S.w d) b :=
        mul_lt_mul_of_pos_left (lt_of_le_of_lt hk hlt) (lt_of_lt_of_le hpos hk)
  have par_101 := pow_lt_pow_left₀ hm zero_le (n := 2) (by norm_num)
  rw [← sq, ← pow_mul] at par_101
  exact absurd (lt_of_lt_of_le par_101 (le_trans hz2 noe_100)) (lt_irrefl _)

theorem first_coordinate_order_preserving {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hle : γ ≤ γ') :
    eta_100 γ ≤ eta_100 γ' := by
  have e : γ ≤ γ' ↔ toLex (eta_100 γ, -sum_109 γ) ≤ toLex (eta_100 γ', -sum_109 γ') := by
    conv_lhs => rw [eq_of_power_series_of_neg_coeff_zero h, eq_of_power_series_of_neg_coeff_zero h']
    rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rcases Prod.Lex.toLex_le_toLex.mp (e.mp hle) with h1 | ⟨h2, -⟩
  · exact h1.le
  · exact h2.le

theorem value_lt_of_log_lt {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : eta_100 γ < eta_100 γ') :
    γ < γ' :=
  lt_of_not_ge fun hle => absurd (first_coordinate_order_preserving h' h hle) (not_le.mpr hl)

theorem base_valuation_le_of_directional {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0)
    (hle : S.w d g ≤ S.w d h) : S.wei_121 g ≤ S.wei_121 h := by
  have hg0 : S.wei_121 g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have log_height_linear_family : S.wei_121 h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  have hl : eta_100 (S.wei_121 g) ≤ eta_100 (S.wei_121 h) := by
    rw [← S.size d g, ← S.size d h]
    exact first_coordinate_order_preserving ((Valuation.ne_zero_iff _).mpr hg)
      ((Valuation.ne_zero_iff _).mpr hh) hle
  rcases hl.lt_or_eq with hl | hl
  · exact (value_lt_of_log_lt hg0 log_height_linear_family hl).le
  · exact (eq_limit_of_normalized_gap hg0 log_height_linear_family hl (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1])).le

theorem directional_lt_of_strict_base_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0)
    (hlt : S.wei_121 g < S.wei_121 h) : S.w d g < S.w d h := by
  have hg0 : S.wei_121 g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have log_height_linear_family : S.wei_121 h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  have hl : eta_100 (S.wei_121 g) < eta_100 (S.wei_121 h) := by
    rcases (first_coordinate_order_preserving hg0 log_height_linear_family hlt.le).lt_or_eq with hl | hl
    · exact hl
    · exact absurd (eq_limit_of_normalized_gap hg0 log_height_linear_family hl (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1])) hlt.ne
  apply value_lt_of_log_lt ((Valuation.ne_zero_iff _).mpr hg)
    ((Valuation.ne_zero_iff _).mpr hh)
  rw [S.size d g, S.size d h]
  exact hl

theorem base_max_of_directional_max_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (i : Fin 4) (hi : S.w d (a i) = n746359 (S.w d) a) : S.wei_121 (a i) = n746359 S.wei_121 a := by
  apply le_antisymm (Finset.le_sup (f := fun k => S.wei_121 (a k)) (Finset.mem_univ i))
  apply Finset.sup_le
  intro k _
  apply base_valuation_le_of_directional S d (ha k) (ha i)
  rw [hi]
  exact Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ k)

theorem one_of_pair_attains_height {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (i j : Fin 4) (h : n746359 w a ≤ max (w (a i)) (w (a j))) :
    w (a i) = n746359 w a ∨ w (a j) = n746359 w a := by
  have hi : w (a i) ≤ n746359 w a := Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ i)
  have hj : w (a j) ≤ n746359 w a := Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ j)
  rcases max_choice (w (a i)) (w (a j)) with e | e
  · rw [e] at h
    exact Or.inl (le_antisymm hi h)
  · rw [e] at h
    exact Or.inr (le_antisymm hj h)

theorem height_le_first_pair_max {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (ha : a 0 ≠ 0) (h : ¬ e721402 w a < 1) : n746359 w a ≤ max (w (a 0)) (w (a 1)) := by
  have hpos : 0 < n746359 w a :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ha))
      (Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ 0))
  unfold e721402 at h
  rw [div_lt_one₀ hpos] at h
  exact not_lt.mp h

theorem height_le_half_turn_height {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) :
    n746359 w a ≤ n746359 w (exi_116 a) := by
  apply Finset.sup_le
  intro k _
  have e : a k = exi_116 a (k + 2) := by fin_cases k <;> rfl
  rw [e]
  exact Finset.le_sup (f := fun k => w (exi_116 a k)) (Finset.mem_univ _)

theorem pairwise_maximal_coordinate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (X : Γ) (ha : ∀ i, a i ≠ 0)
    (hB : X ^ 2 = f670928 D S.wei_121 a ^ 4)
    (hK : ∀ i j, i ≠ j → S.wei_121 (a i) = n746359 S.wei_121 a → S.wei_121 (a j) = n746359 S.wei_121 a → ∃ κ : K,
      S.wei_121 (algebraMap K F κ) = f670928 D S.wei_121 a ∧
      S.wei_121 (exi_101 D a i j / (a i * a j) - algebraMap K F κ) < f670928 D S.wei_121 a)
    (d : S.Dir) (i j : Fin 4) (hij : i ≠ j) (hi : S.w d (a i) = n746359 (S.w d) a)
    (hj : S.w d (a j) = n746359 (S.w d) a) : X ^ 2 ≤ f670928 D (S.w d) a ^ 4 := by
  rw [hB]
  apply pow_le_pow_left'
  obtain ⟨κ, hκ, hr⟩ :=
    hK i j hij (base_max_of_directional_max_2 S d a ha i hi) (base_max_of_directional_max_2 S d a ha j hj)
  by_cases h_loc_8506 : algebraMap K F κ = 0
  · rw [← hκ, h_loc_8506, map_zero]
    exact zero_le
  have h_mem_449 : S.w d (algebraMap K F κ) = S.wei_121 (algebraMap K F κ) :=
    eq_limit_of_normalized_gap ((Valuation.ne_zero_iff _).mpr h_loc_8506) ((Valuation.ne_zero_iff _).mpr h_loc_8506)
      (S.size d _) (by rw [S.const, S.sum_compl_eq_zero_1])
  have hwr : S.w d (exi_101 D a i j / (a i * a j)) = S.w d (algebraMap K F κ) := by
    apply Valuation.map_eq_of_sub_lt
    by_cases hz : exi_101 D a i j / (a i * a j) - algebraMap K F κ = 0
    · rw [hz, map_zero]
      exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr h_loc_8506)
    · exact directional_lt_of_strict_base_bound S d hz h_loc_8506 (by rw [hκ]; exact hr)
  have mat_106 : exi_101 D a i j = exi_101 D a i j / (a i * a j) * (a i * a j) :=
    (div_mul_cancel₀ _ (mul_ne_zero (ha i) (ha j))).symm
  have hN : n746359 (S.w d) a ≠ 0 := hi ▸ (Valuation.ne_zero_iff _).mpr (ha i)
  rw [← hκ, ← h_mem_449, ← hwr]
  unfold f670928
  rw [le_div_iff₀ (zero_lt_iff.mpr (pow_ne_zero 2 hN))]
  calc S.w d (exi_101 D a i j / (a i * a j)) * n746359 (S.w d) a ^ 2 = S.w d (exi_101 D a i j) := by
        rw [mat_106, map_mul, map_mul, hi, hj, sq, div_mul_cancel₀ _ (mul_ne_zero (ha i) (ha j))]
    _ ≤ _ := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (exi_101 D a q.1 q.2))
        (Finset.mem_univ (i, j))

theorem directional_bound_of_correspondence_33 (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice) (h_loc_21030 : pol_101) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : Com_101 D a) (ht : Top S a (algebraMap K F z) X) (ho : LatticeSpanningWitness D S.wei_121 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.wei_121 a ^ 4)
    (hO : ¬ ∀ i j, S.wei_121 (a i - a j) < n746359 S.wei_121 a)
    (hK : (∃ c : K, S.wei_121 (algebraMap K F c) = 1 ∧ S.wei_121 (algebraMap K F c - 1) = 1 ∧
      S.wei_121 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.wei_121 a ^ 4 ∧
      S.wei_121 ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) < n746359 S.wei_121 a ^ 4) ∧
    (∀ i j, i ≠ j → S.wei_121 (a i) = n746359 S.wei_121 a → S.wei_121 (a j) = n746359 S.wei_121 a → ∃ κ : K,
      S.wei_121 (algebraMap K F κ) = f670928 D S.wei_121 a ∧
      S.wei_121 (exi_101 D a i j / (a i * a j) - algebraMap K F κ) < f670928 D S.wei_121 a))
    (hF : ∀ d q, ¬ e721402 (S.w d) (exi_103 a (algebraMap K F z) q) < 1)
    (hG : ∀ d q, ¬ measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q)) :
    ∀ d, X ^ 2 ≤ f670928 D (S.w d) a ^ 4 := by
  intro d
  have ha := hs.ne
  have e0 : exi_103 a (algebraMap K F z) (0, false) = a := by simp [exi_103, max_101, pro_100]
  have e1 : exi_103 a (algebraMap K F z) (0, true) = exi_116 a := by simp [exi_103, max_101, pro_100]
  have hei_103 := hF d (0, false)
  have h23 := hF d (0, true)
  rw [e0] at hei_103
  rw [e1] at h23
  have h_lt_695 := one_of_pair_attains_height (S.w d) a 0 1 (height_le_first_pair_max (S.w d) a (ha 0) hei_103)
  have h_lt_796 : S.w d (a 2) = n746359 (S.w d) a ∨ S.w d (a 3) = n746359 (S.w d) a := by
    apply one_of_pair_attains_height (S.w d) a 2 3
    exact le_trans (height_le_half_turn_height (S.w d) a)
      (height_le_first_pair_max (S.w d) (exi_116 a) (ha 2) h23)
  have st := pairwise_maximal_coordinate S a X ha hB hK.2 d
  rcases h_lt_695 with h0 | h0 <;> rcases h_lt_796 with h2 | h2
  · exact st 0 2 (by decide) h0 h2
  · exact st 0 3 (by decide) h0 h2
  · exact st 1 2 (by decide) h0 h2
  · exact st 1 3 (by decide) h0 h2

end fermionic_vacuum_relations_1

theorem fermionic_vacuum_relations_1 : FermionicVacuumRelations valuation_extension_condition_19 := by
  intro lattice_period_condition_holds h_le_3895 h_loc_21030 K F _ _ _ _ _ D S a z X hz hs ht ho
  have hA := fermionic_vacuum_relations_1.directional_bound_of_correspondence_17 lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht ho
  have hB := fermionic_vacuum_relations_1.directional_bound_of_correspondence_14 lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht ho hA
  have key : (∀ d q, ¬ e721402 (S.w d) (exi_103 a (algebraMap K F z) q) < 1) ∧
      (∀ d, ¬ ∃ q, measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q)) ∧
      ∀ d, X ^ 2 ≤ f670928 D (S.w d) a ^ 4 := by
    by_cases hO : ∀ i j, S.wei_121 (a i - a j) < n746359 S.wei_121 a
    · have hC := fermionic_vacuum_relations_1.directional_bound_of_correspondence_28 lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht ho hA hB hO
      have hD := fermionic_vacuum_relations_1.directional_bound_of_correspondence_23 lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht ho hA hB hO hC
      exact ⟨hC, fun d ⟨q, hq⟩ => (hD d).1 q hq, fun d => (hD d).2⟩
    · have hK := fermionic_vacuum_relations_1.directional_bound_of_correspondence_31 lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht ho hA hB hO
      have hF := fermionic_vacuum_relations_1.directional_bound_of_correspondence_22 lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht ho hA hO hK.1
      have hG := fermionic_vacuum_relations_1.directional_bound_of_correspondence_25 lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht ho hA hB hO hK hF
      have hH := fermionic_vacuum_relations_1.directional_bound_of_correspondence_33 lattice_period_condition_holds h_le_3895 h_loc_21030 D S a z X hz hs ht ho hA hB hO hK hF hG
      exact ⟨hF, fun d ⟨q, hq⟩ => hG d q hq, hH⟩
  intro d
  refine fermionic_vacuum_relations_1.directional_valuation_bound_of_top S a _ X ht key.2.1 (fun d => ?_) d
  have h2 : ¬ ∃ q, e721402 (S.w d) (exi_103 a (algebraMap K F z) q) < 1 := fun ⟨q, hq⟩ => key.1 d q hq
  unfold valuation_parameter_1
  rw [dif_neg (key.2.1 d), dif_neg h2]
  exact le_trans (key.2.2 d) (pow_le_pow_left' (le_max_left _ _) 4)

end w_arith.ExtValProp
