import P.FieldValuedPoint_M60413

noncomputable section

namespace w_arith.LevelSeven_1

open w_arith.PolyValuations w_arith.BaseValGeom Polynomial Equiv
open Classical

namespace PolynomialValuation_5

theorem log_deriv_div_21 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : exists_integral_adjoint_separator D (x / y) = exists_integral_adjoint_separator D x - exists_integral_adjoint_separator D y := by
  have h := D.leibniz (x / y) y
  rw [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at h
  unfold exists_integral_adjoint_separator
  rw [h]
  field_simp
  ring

theorem scaled_seventh_product_le {B A N c a b a' o def_101 : Γ} (h : B * o ≤ a' * def_101)
    (h1 : a' * a * def_101 ^ 7 * c ≤ N) (hb : b ≤ A) (ha' : a' ≤ A) :
    B ^ 7 * (a * b * o ^ 7 * c) ≤ A ^ 7 * N := by
  calc B ^ 7 * (a * b * o ^ 7 * c) = b * (a * (B * o) ^ 7 * c) := by
        rw [mul_pow]; simp only [mul_comm, mul_left_comm, mul_assoc]
    _ ≤ b * (a * (a' * def_101) ^ 7 * c) :=
        mul_le_mul' le_rfl
          (mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)) le_rfl)
    _ = (b * a' ^ 6) * (a' * a * def_101 ^ 7 * c) := by
        rw [mul_pow, show a' ^ 7 = a' ^ 6 * a' by rw [← pow_succ]]
        simp only [mul_comm, mul_left_comm, mul_assoc]
    _ ≤ (A * A ^ 6) * N := mul_le_mul' (mul_le_mul' hb (pow_le_pow_left₀ zero_le ha' 6)) h1
    _ = A ^ 7 * N := by rw [← pow_succ']

theorem seventh_power_bound_of_common_bound {B A N c a b a' b' o def_101 ist_100 : Γ} (h : B * o ≤ max (a' * def_101) (b' * ist_100))
    (h1 : a' * a * def_101 ^ 7 * c ≤ N) (h2 : b' * b * ist_100 ^ 7 * c ≤ N) (ha : a ≤ A) (hb : b ≤ A)
    (ha' : a' ≤ A) (hb' : b' ≤ A) : B ^ 7 * (a * b * o ^ 7 * c) ≤ A ^ 7 * N := by
  rcases max_choice (a' * def_101) (b' * ist_100) with hm | hm <;> rw [hm] at h
  · exact scaled_seventh_product_le h h1 hb ha'
  · rw [mul_comm a b]
    exact scaled_seventh_product_le h h2 ha hb'

theorem pair_sum_seventh_mul_height_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : Com_101 D u) :
    w (u 0 + u 1) ^ 7 * f670928 D w u ≤ n746359 w u ^ 7 * o153732 D w u := by
  have eva_108 := hu.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  obtain ⟨l, hl⟩ : ∃ l : Fin 4 → F, ∀ i, exists_integral_adjoint_separator D (u i) = l i := ⟨fun i => exists_integral_adjoint_separator D (u i), fun _ => rfl⟩
  have hD : u 0 * l 0 + u 1 * l 1 + u 2 * l 2 + u 3 * l 3 = 0 := by
    have e : ∀ i, u i * l i = D (u i) := fun i => by
      rw [← hl i, exists_integral_adjoint_separator, mul_div_cancel₀ _ (eva_108 i)]
    rw [e, e, e, e, ← map_add, ← map_add, ← map_add, hsum, map_zero]
  have hom : ∀ i j, exists_integral_adjoint_separator D (u i / u j) = l i - l j := fun i j => by
    rw [log_deriv_div_21 D (eva_108 i) (eva_108 j), hl, hl]
  set A := n746359 w u with h_arg_14139
  have hle : ∀ i, w (u i) ≤ A := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hpp : ∀ i j, pp D w u i j = w (u i) * w (u j) * w (l i - l j) ^ 7 * (A ^ 2)⁻¹ := by
    intro i j
    simp only [pp]
    rw [hom, map_mul, map_mul, map_pow, div_eq_mul_inv]
  have hsym : ∀ i j, pp D w u i j = pp D w u j i := by
    intro i j
    rw [hpp, hpp, Valuation.map_sub_swap w (l i) (l j), mul_comm (w (u i))]
  have hei_103 : pp D w u 0 1 ≤ o153732 D w u := le_max_left _ _
  have h23 : pp D w u 2 3 ≤ o153732 D w u := le_max_right _ _
  have hlo_156 : pp D w u 1 0 ≤ o153732 D w u := hsym 0 1 ▸ hei_103
  have h32 : pp D w u 3 2 ≤ o153732 D w u := hsym 2 3 ▸ h23
  have hdiag : ∀ i, pp D w u i i ≤ o153732 D w u := fun i => by
    rw [hpp, sub_self, map_zero, zero_pow (by norm_num), mul_zero, zero_mul]
    exact zero_le
  have hB : w (u 0 + u 1) ≤ A := le_trans (Valuation.map_add w _ _) (max_le (hle 0) (hle 1))
  have h_loc_18716 : ∀ i j, pp D w u i j ≤ o153732 D w u →
      w (u 0 + u 1) ^ 7 * pp D w u i j ≤ A ^ 7 * o153732 D w u := fun i j h =>
    mul_le_mul' (pow_le_pow_left₀ zero_le hB 7) h
  have h_loc_4251 : ∀ i i' j j' : Fin 4, u i + u i' = u 0 + u 1 →
      u i * l i + u i' * l i' + u j * l j + u j' * l j' = 0 →
      u i + u i' + u j + u j' = 0 →
      pp D w u i' i ≤ o153732 D w u → pp D w u j' j ≤ o153732 D w u →
      w (u 0 + u 1) ^ 7 * pp D w u i j ≤ A ^ 7 * o153732 D w u := by
    intro i i' j j' hb h_loc_19869 hs hi hj
    have local_valuation_transfer_of_variable_family : (u 0 + u 1) * (l i - l j) = -(u i' * (l i' - l i) + u j' * (l j' - l j)) := by
      rw [← hb]; linear_combination h_loc_19869 - l j * hs
    have wed_100 : w (u 0 + u 1) * w (l i - l j) ≤
        max (w (u i') * w (l i' - l i)) (w (u j') * w (l j' - l j)) := by
      rw [← map_mul, ← map_mul, ← map_mul, local_valuation_transfer_of_variable_family, Valuation.map_neg]
      exact Valuation.map_add w _ _
    rw [hpp] at hi hj ⊢
    exact seventh_power_bound_of_common_bound wed_100 hi hj (hle i) (hle j) (hle i') (hle j')
  have h_loc_5799 := h_loc_4251 1 0 3 2 (add_comm _ _) (by linear_combination hD) (by linear_combination hsum)
    hei_103 h23
  have hlo_114 := h_loc_4251 0 1 3 2 rfl (by linear_combination hD) (by linear_combination hsum) hlo_156 h23
  have hle_128 := h_loc_4251 1 0 2 3 (add_comm _ _) (by linear_combination hD) (by linear_combination hsum)
    hei_103 h32
  have h_loc_1488 := h_loc_4251 0 1 2 3 rfl (by linear_combination hD) (by linear_combination hsum) hlo_156 h32
  have key : ∀ c : Fin 4 × Fin 4, w (u 0 + u 1) ^ 7 * pp D w u c.1 c.2 ≤ A ^ 7 * o153732 D w u := by
    rintro ⟨i, j⟩
    have h4 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
    rcases h4 i with rfl | rfl | rfl | rfl <;> rcases h4 j with rfl | rfl | rfl | rfl
    · exact h_loc_18716 _ _ (hdiag 0)
    · exact h_loc_18716 _ _ hei_103
    · exact h_loc_1488
    · exact hlo_114
    · exact h_loc_18716 _ _ hlo_156
    · exact h_loc_18716 _ _ (hdiag 1)
    · exact hle_128
    · exact h_loc_5799
    · rw [hsym 2 0]; exact h_loc_1488
    · rw [hsym 2 1]; exact hle_128
    · exact h_loc_18716 _ _ (hdiag 2)
    · exact h_loc_18716 _ _ h23
    · rw [hsym 3 0]; exact hlo_114
    · rw [hsym 3 1]; exact h_loc_5799
    · exact h_loc_18716 _ _ h32
    · exact h_loc_18716 _ _ (hdiag 3)
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
  have hep : f670928 D w u = pp D w u c.1 c.2 := hc
  rw [hep]
  exact key c

theorem derivation_eq_mul_log_derivative {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x : F} (hx : x ≠ 0) : D x = x * exists_integral_adjoint_separator D x := by
  unfold exists_integral_adjoint_separator; field_simp

theorem log_deriv_ratio {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : exists_integral_adjoint_separator D (x / y) = exists_integral_adjoint_separator D x - exists_integral_adjoint_separator D y := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem log_deriv_neg_eq_1 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) : exists_integral_adjoint_separator D (-x) = exists_integral_adjoint_separator D x := by
  unfold exists_integral_adjoint_separator; rw [map_neg, neg_div_neg_eq]

theorem power_estimate_of_strict_gap {s β N L B J E n : Γ} (hs1 : s < 1) (hβ : 0 < β) (h_loc_19268 : β < s)
    (hB : B ≤ max (s * N) (β * L)) (hE : E = s * L ^ 7) (hn : n = max (s * s * N ^ 7) (B ^ 7))
    (h_loc_10796 : n < E) (hpos : 0 < E * n) (mem_base_of_mem_dvr_localizations : β ^ 7 * E ^ 2 / s ^ 5 ≤ E * n)
    (hjs : (J ^ 7 / s ^ 5) ^ 2 ≤ E * n) :
    n = s * s * N ^ 7 ∧ 0 < L ∧ 0 < N ∧ J ^ 2 < L * s * N ∧ B ^ 2 < L * s * N ∧
      β ^ 2 * L ^ 2 < L * s * N ∧ β * L * B < L * s * N := by
  have hs0 : 0 < s := hβ.trans h_loc_19268
  have hsne : s ≠ 0 := hs0.ne'
  have h_ne_zero_507 : β ≠ 0 := hβ.ne'
  have h_loc_1323 : E * n ≠ 0 := hpos.ne'
  have h_loc_1940 : E ≠ 0 := left_ne_zero_of_mul h_loc_1323
  have form_nonneg_of_mem : n ≠ 0 := right_ne_zero_of_mul h_loc_1323
  have h_lt_325 : L ≠ 0 := by
    rintro rfl
    exact h_loc_1940 (by rw [hE]; simp)
  have hLp : 0 < L := zero_lt_iff.2 h_lt_325
  have h_le_1699 : β < 1 := h_loc_19268.trans hs1
  have shifted_commutator_sandwich_eq_zero : β ^ 7 * E ≤ s ^ 5 * n := by
    rw [div_le_iff₀ (pow_pos hs0 5)] at mem_base_of_mem_dvr_localizations
    have e1 : β ^ 7 * E ^ 2 = (β ^ 7 * E) * E := by field_simp
    have e2 : E * n * s ^ 5 = (s ^ 5 * n) * E := by field_simp
    rw [e1, e2] at mem_base_of_mem_dvr_localizations
    exact (mul_le_mul_iff_of_pos_right (zero_lt_iff.2 h_loc_1940)).1 mem_base_of_mem_dvr_localizations
  have h_le_6222 : s ^ 5 < s := by
    have : s ^ 5 = s * s ^ 4 := by field_simp
    rw [this]
    calc s * s ^ 4 < s * 1 := mul_lt_mul_of_pos_left (pow_lt_one₀ zero_le (hs1) (by norm_num)) hs0
      _ = s := mul_one s
  have hnn : n = s * s * N ^ 7 := by
    rw [hn]
    refine max_eq_left ?_
    rcases le_max_iff.1 hB with hB1 | hB1
    ·
      have a1 : B ^ 7 ≤ (s * N) ^ 7 := pow_le_pow_left₀ zero_le hB1 7
      have a2 : (s * N) ^ 7 = (s * s * N ^ 7) * s ^ 5 := by field_simp
      rw [a2] at a1
      exact a1.trans (mul_le_of_le_one_right' (pow_le_one₀ zero_le hs1.le))
    ·
      by_contra h
      have h' : n = B ^ 7 := by rw [hn, max_eq_right (le_of_not_ge h)]
      have a1 : n ≤ (β * L) ^ 7 := by rw [h']; exact pow_le_pow_left₀ zero_le hB1 7
      have a2 : β ^ 7 * E ≤ β ^ 7 * (s ^ 5 * L ^ 7) := by
        calc β ^ 7 * E ≤ s ^ 5 * n := shifted_commutator_sandwich_eq_zero
          _ ≤ s ^ 5 * (β * L) ^ 7 := mul_le_mul' le_rfl a1
          _ = β ^ 7 * (s ^ 5 * L ^ 7) := by field_simp
      have a3 : E ≤ s ^ 5 * L ^ 7 := (mul_le_mul_iff_of_pos_left (pow_pos hβ 7)).1 a2
      rw [hE] at a3
      have le_one_sub_inv_mul : s ^ 5 * L ^ 7 < s * L ^ 7 := mul_lt_mul_of_pos_right h_le_6222 (pow_pos hLp 7)
      exact absurd a3 (not_le.2 le_one_sub_inv_mul)
  have lie_103 : N ≠ 0 := by
    rintro rfl
    exact form_nonneg_of_mem (by rw [hnn]; simp)
  have h_lt_359 : 0 < N := zero_lt_iff.2 lie_103
  have hM : 0 < L * s * N := mul_pos (mul_pos hLp hs0) h_lt_359
  have mul_106 : β ^ 7 * L ^ 7 ≤ s ^ 6 * N ^ 7 := by
    have a1 : s * (β ^ 7 * L ^ 7) ≤ s * (s ^ 6 * N ^ 7) := by
      calc s * (β ^ 7 * L ^ 7) = β ^ 7 * E := by rw [hE]; field_simp
        _ ≤ s ^ 5 * n := shifted_commutator_sandwich_eq_zero
        _ = s * (s ^ 6 * N ^ 7) := by rw [hnn]; field_simp
    exact (mul_le_mul_iff_of_pos_left hs0).1 a1
  have h_lt_1081 : β ^ 2 * L ^ 2 < L * s * N := by
    refine lt_of_pow_lt_pow_left' 7 ?_
    have h_le_5509 : β ^ 7 < s := (pow_le_of_le_one zero_le h_le_1699.le (by norm_num)).trans_lt h_loc_19268
    calc (β ^ 2 * L ^ 2) ^ 7 = (β ^ 7 * L ^ 7) * (β ^ 7 * L ^ 7) := by field_simp
      _ ≤ (s ^ 6 * N ^ 7) * (β ^ 7 * L ^ 7) := mul_le_mul' mul_106 le_rfl
      _ = (s ^ 6 * N ^ 7 * L ^ 7) * β ^ 7 := by field_simp
      _ < (s ^ 6 * N ^ 7 * L ^ 7) * s :=
          mul_lt_mul_of_pos_left h_le_5509
            (mul_pos (mul_pos (pow_pos hs0 6) (pow_pos h_lt_359 7)) (pow_pos hLp 7))
      _ = (L * s * N) ^ 7 := by field_simp
  have h_loc_12207 : B < L := by
    refine lt_of_pow_lt_pow_left' 7 ?_
    calc B ^ 7 ≤ n := by rw [hn]; exact le_max_right _ _
      _ < E := h_loc_10796
      _ = s * L ^ 7 := hE
      _ ≤ L ^ 7 := mul_le_of_le_one_left' hs1.le
  have hsN : 0 < s * N := mul_pos hs0 h_lt_359
  have submodule_independence : B ^ 2 < L * s * N := by
    rcases le_max_iff.1 hB with hB1 | hB1
    · calc B ^ 2 = B * B := pow_two B
        _ ≤ B * (s * N) := mul_le_mul' le_rfl hB1
        _ < L * (s * N) := mul_lt_mul_of_pos_right h_loc_12207 hsN
        _ = L * s * N := (mul_assoc _ _ _).symm
    · calc B ^ 2 ≤ (β * L) ^ 2 := pow_le_pow_left₀ zero_le hB1 2
        _ = β ^ 2 * L ^ 2 := mul_pow _ _ _
        _ < L * s * N := h_lt_1081
  have blo_104 : J ^ 2 < L * s * N := by
    refine lt_of_pow_lt_pow_left' 7 ?_
    rw [div_pow, div_le_iff₀ (pow_pos (pow_pos hs0 5) 2), hE, hnn] at hjs
    have h_lt_1280 : s ^ 6 < 1 := pow_lt_one₀ zero_le hs1 (by norm_num)
    calc (J ^ 2) ^ 7 = (J ^ 7) ^ 2 := by field_simp
      _ ≤ s * L ^ 7 * (s * s * N ^ 7) * (s ^ 5) ^ 2 := hjs
      _ = (L * s * N) ^ 7 * s ^ 6 := by field_simp
      _ < (L * s * N) ^ 7 * 1 := mul_lt_mul_of_pos_left h_lt_1280 (pow_pos hM 7)
      _ = (L * s * N) ^ 7 := mul_one _
  have h_lt_413 : β * L * B < L * s * N := by
    rcases le_max_iff.1 hB with hB1 | hB1
    · calc β * L * B ≤ β * L * (s * N) := mul_le_mul' le_rfl hB1
        _ = β * (L * s * N) := by field_simp
        _ < 1 * (L * s * N) := mul_lt_mul_of_pos_right h_le_1699 hM
        _ = L * s * N := one_mul _
    · calc β * L * B ≤ β * L * (β * L) := mul_le_mul' le_rfl hB1
        _ = β ^ 2 * L ^ 2 := by field_simp
        _ < L * s * N := h_lt_1081
  exact ⟨hnn, hLp, h_lt_359, blo_104, submodule_independence, h_lt_1081, h_lt_413⟩

theorem tuple_max_comp_perm {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : n746359 w (u ∘ σ) = n746359 w u := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    calc w (u i) = w ((u ∘ σ) (σ.symm i)) := by simp
      _ ≤ n746359 w (u ∘ σ) := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))

theorem pair_weight_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp; rw [tuple_max_comp_perm]; rfl

theorem pair_height_comp_equiv {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) : f670928 D w (u ∘ σ) = f670928 D w u := by
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [pair_weight_perm]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    calc pp D w u c.1 c.2 = pp D w (u ∘ σ) (σ.symm c.1) (σ.symm c.2) := by
          rw [pair_weight_perm]; simp
      _ ≤ f670928 D w (u ∘ σ) := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
          (Finset.mem_univ (σ.symm c.1, σ.symm c.2))

theorem generic_relations_comp_perm_6 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : Com_101 D u) (σ : Equiv.Perm (Fin 4)) : Com_101 D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  mat_109 := by
    obtain ⟨i, j, h⟩ := hu.mat_109
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem zero_sum_pair_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (h2 : (2 : F) ≠ 0)
    (eva_108 : ∀ i, u i ≠ 0) (analytic_polynomial_condition_of_special_linear : u 0 + u 1 ≠ 0) (hsum : u 0 + u 1 + u 2 + u 3 = 0)
    (hδ : WeightedFiberEstimate 2 w δ) (hq : QuadraticValuationEstimates w δ q) (hN : SquareCornerBounds D w u) (h13 : w (u 1) < w (u 3))
    (hz : strict_valuation_product_bounds D w δ u = (f670928 D w u * o153732 D w u) ^ 7) (hpos : 0 < f670928 D w u * o153732 D w u)
    (hep : f670928 D w u ≤ pp D w u 1 3) :
    (f670928 D w u * o153732 D w u) ^ 7 ≤ exists_fixed_tripotent_of_idempotent w u (valuation_test_element D δ q u / u 0) := by
  have h0 := eva_108 0
  have h1 := eva_108 1
  have h2' := eva_108 2
  have h3 := eva_108 3
  have h_le_4175 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 h3
  have hbs : u 0 + u 1 = -(u 2 + u 3) := by linear_combination hsum
  have hbw : w (u 0 + u 1) = w (u 2 + u 3) := by rw [hbs, Valuation.map_neg]
  have hei_103 : w (u 0) = w (u 1) := by
    calc w (u 0) = w ((u 0 + u 1) - u 1) := by ring_nf
      _ = w (u 1) := by rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w hN.2.1
  have h23 : w (u 2) = w (u 3) := by
    calc w (u 2) = w ((u 2 + u 3) - u 3) := by ring_nf
      _ = w (u 3) := by
        rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w (hbw ▸ hN.2.2)
  have hnA : n746359 w u = w (u 3) := by
    refine le_antisymm (Finset.sup_le fun i _ => ?_)
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3))
    rcases i with ⟨_ | _ | _ | _ | n, hn⟩
    · exact (hei_103.trans_lt h13).le
    · exact h13.le
    · exact h23.le
    · exact le_rfl
    · omega
  have tan_101 : w (u 0 / u 3) = w (u 1 / u 3) := by rw [map_div₀, map_div₀, hei_103]
  have rat_norm_inv_two_le_one : w (u 2 / u 3) = 1 := by rw [map_div₀, h23, div_self h_le_4175]
  have h_loc_14010 : w (u 0 / u 1) = 1 := by
    rw [map_div₀, hei_103, div_self ((Valuation.ne_zero_iff w).2 h1)]
  have hs1 : w (u 1 / u 3) < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 h_le_4175)]; exact h13
  have h_ne_zero_1056 : 0 < w ((u 0 + u 1) / u 3) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (div_ne_zero analytic_polynomial_condition_of_special_linear h3))
  have h_loc_19268 : w ((u 0 + u 1) / u 3) < w (u 1 / u 3) := by
    rw [map_div₀, map_div₀]
    exact (div_lt_div_iff_of_pos_right (zero_lt_iff.2 h_le_4175)).2 hN.2.1
  have hpp : ∀ i j, pp D w u i j =
      w (u i / u 3) * w (u j / u 3) * w (exists_integral_adjoint_separator D (u i) - exists_integral_adjoint_separator D (u j)) ^ 7 := by
    intro i j
    unfold pp
    rw [hnA, log_deriv_ratio D (eva_108 i) (eva_108 j)]
    simp only [map_div₀, map_mul, map_pow]
    field_simp
  have hE : f670928 D w u = w (u 1 / u 3) * w (exists_integral_adjoint_separator D (u 1) - exists_integral_adjoint_separator D (u 3)) ^ 7 := by
    apply le_antisymm
    · rw [hpp, div_self h3, map_one, mul_one] at hep; exact hep
    · have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
        (Finset.mem_univ (1, 3))
      rw [hpp, div_self h3, map_one, mul_one] at this; exact this
  have hn : o153732 D w u = max (w (u 1 / u 3) * w (u 1 / u 3) * w (exists_integral_adjoint_separator D (u 0) - exists_integral_adjoint_separator D (u 1)) ^ 7)
      (w (exists_integral_adjoint_separator D (u 2) - exists_integral_adjoint_separator D (u 3)) ^ 7) := by
    unfold o153732; rw [hpp, hpp, tan_101, rat_norm_inv_two_le_one, div_self h3, map_one, one_mul, one_mul]
  have h_loc_8666 : u 2 * exists_integral_adjoint_separator D (u 2) = -(u 0 * exists_integral_adjoint_separator D (u 0) + u 1 * exists_integral_adjoint_separator D (u 1) + u 3 * exists_integral_adjoint_separator D (u 3)) := by
    rw [← derivation_eq_mul_log_derivative D h2', ← derivation_eq_mul_log_derivative D h0, ← derivation_eq_mul_log_derivative D h1,
      ← derivation_eq_mul_log_derivative D h3]
    have : u 2 = -(u 0 + u 1 + u 3) := by linear_combination hsum
    rw [this, map_neg, map_add, map_add]
  have h_loc_25128 : exists_integral_adjoint_separator D ((u 0 + u 1) / u 3) =
      (u 0 * exists_integral_adjoint_separator D (u 0) + u 1 * exists_integral_adjoint_separator D (u 1)) / (u 0 + u 1) - exists_integral_adjoint_separator D (u 3) := by
    rw [log_deriv_ratio D analytic_polynomial_condition_of_special_linear h3, ← derivation_eq_mul_log_derivative D h0, ← derivation_eq_mul_log_derivative D h1, ← map_add]
    rfl
  have h_mem_1283 : u 2 / u 3 * (exists_integral_adjoint_separator D (u 2) - exists_integral_adjoint_separator D (u 3)) =
      -(u 0 / u 3 * (exists_integral_adjoint_separator D (u 0) - exists_integral_adjoint_separator D (u 1))) - (u 0 + u 1) / u 3 * (exists_integral_adjoint_separator D (u 1) - exists_integral_adjoint_separator D (u 3)) := by
    field_simp
    linear_combination h_loc_8666 - exists_integral_adjoint_separator D (u 3) * hsum
  have h_loc_20842 : (u 0 + u 1) / u 3 * exists_integral_adjoint_separator D ((u 0 + u 1) / u 3) =
      -(u 2 / u 3 * (exists_integral_adjoint_separator D (u 2) - exists_integral_adjoint_separator D (u 3))) := by
    rw [h_loc_25128]
    field_simp
    linear_combination h_loc_8666 - exists_integral_adjoint_separator D (u 3) * hsum
  have hB : w (exists_integral_adjoint_separator D (u 2) - exists_integral_adjoint_separator D (u 3)) ≤ max (w (u 1 / u 3) * w (exists_integral_adjoint_separator D (u 0) - exists_integral_adjoint_separator D (u 1)))
      (w ((u 0 + u 1) / u 3) * w (exists_integral_adjoint_separator D (u 1) - exists_integral_adjoint_separator D (u 3))) := by
    have := congrArg w h_mem_1283
    rw [map_mul, rat_norm_inv_two_le_one, one_mul] at this
    rw [this]
    refine (Valuation.map_sub w _ _).trans (max_le_max (le_of_eq ?_) (le_of_eq ?_))
    · rw [Valuation.map_neg, map_mul, tan_101]
    · rw [map_mul]
  have aev_102 : scaled_from_cols_weight_le w u = w (u 1 / u 3) := by
    unfold scaled_from_cols_weight_le; rw [hnA, hei_103, max_self, h23, max_self, min_eq_left h13.le, map_div₀]
  unfold strict_valuation_product_bounds at hz
  have mem_base_of_mem_dvr_localizations := (le_max_of_le_left (le_max_right _ _)).trans hz.le
  have hjs := (le_max_of_le_right (le_max_right _ _)).trans hz.le
  rw [pow_le_pow_iff_left₀ zero_le zero_le (by norm_num), hnA, ← map_div₀, aev_102] at mem_base_of_mem_dvr_localizations
  rw [show valuation_threshold_1 D w δ u ^ 14 = (valuation_threshold_1 D w δ u ^ 2) ^ 7 by rw [← pow_mul],
    pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)] at hjs
  have h_loc_11980 : valuation_threshold_1 D w δ u = w ((u 0 + u 1) / u 3 * sec_103 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 7 /
      w (u 1 / u 3) ^ 5 := by
    unfold valuation_threshold_1
    simp only [hN, ↓reduceIte]
    rw [hnA, ← map_pow w (u 3), ← map_mul]
    have : (∏ i, u i) * distinguished_field_element_5 D δ u ^ 7 * u 3 ^ 3 =
        ((u 0 + u 1) / u 3 * sec_103 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 7 / (u 1 / u 3) ^ 5 *
          (u 0 / u 1 * (u 2 / u 3)) := by
      unfold distinguished_field_element_5; rw [Fin.prod_univ_four]; field_simp
    rw [this, map_mul, map_mul, h_loc_14010, rat_norm_inv_two_le_one, mul_one, mul_one, map_div₀, map_pow, map_pow]
  rw [h_loc_11980] at hjs
  obtain ⟨hnn, hLp, h_lt_359, blo_104, submodule_independence, h_lt_1081, h_lt_413⟩ :=
    power_estimate_of_strict_gap hs1 h_ne_zero_1056 h_loc_19268 hB hE hn hN.1 hpos mem_base_of_mem_dvr_localizations hjs
  have h_lt_325 : exists_integral_adjoint_separator D (u 1) - exists_integral_adjoint_separator D (u 3) ≠ 0 := (Valuation.ne_zero_iff w).1 hLp.ne'
  have lie_103 : exists_integral_adjoint_separator D (u 0) - exists_integral_adjoint_separator D (u 1) ≠ 0 := (Valuation.ne_zero_iff w).1 h_lt_359.ne'
  have hT : (u 0 + u 1) / u 3 * (exists_integral_adjoint_separator D ((u 0 + u 1) / u 3) - (exists_integral_adjoint_separator D (u 1) - exists_integral_adjoint_separator D (u 3))) =
      u 0 / u 3 * (exists_integral_adjoint_separator D (u 0) - exists_integral_adjoint_separator D (u 1)) := by
    rw [h_loc_25128]; field_simp; ring
  have hU : -u 1 / u 3 = -(u 1 / u 3) := neg_div _ _
  have h_le_1665 : exists_integral_adjoint_separator D (-u 1 / u 3) = exists_integral_adjoint_separator D (u 1) - exists_integral_adjoint_separator D (u 3) := by
    rw [hU, log_deriv_neg_eq_1, log_deriv_ratio D h1 h3]
  have hne_101 : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero analytic_polynomial_condition_of_special_linear h3
  have h_loc_1941 : u 1 / u 3 ≠ 0 := div_ne_zero h1 h3
  have hUne : -u 1 / u 3 ≠ 0 := by rw [hU]; exact neg_ne_zero.2 h_loc_1941
  have h_loc_8829 : w ((u 0 + u 1) / u 3 * exists_integral_adjoint_separator D ((u 0 + u 1) / u 3)) = w (exists_integral_adjoint_separator D (u 2) - exists_integral_adjoint_separator D (u 3)) := by
    rw [h_loc_20842, Valuation.map_neg, map_mul, rat_norm_inv_two_le_one, one_mul]
  have prime_bound_le : δ 0 = 0 := by
    have := hδ.mul 0 0
    simpa using this
  have h_loc_23814 : w (δ (u 1 / u 3) + δ (-(u 1 / u 3))) ≤ w 2 * w (u 1 / u 3) := by
    have := hδ.add (u 1 / u 3) (-(u 1 / u 3))
    rw [add_neg_cancel, prime_bound_le, Valuation.map_neg, max_self,
      show (0 : F) - δ (u 1 / u 3) - δ (-(u 1 / u 3)) = -(δ (u 1 / u 3) + δ (-(u 1 / u 3))) by ring,
      Valuation.map_neg] at this
    simpa using this
  have h_loc_20463 : (u 0 + u 1) / u 3 * sec_103 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3) =
      (u 0 + u 1) / u 3 * sec_103 D δ (u 1 / u 3) ((u 0 + u 1) / u 3) -
        (δ (u 1 / u 3) + δ (-(u 1 / u 3))) * D ((u 0 + u 1) / u 3) / (2 * (u 1 / u 3)) := by
    rw [hU]; unfold sec_103 symbol; rw [map_neg]; field_simp; ring
  have exists_norm_reduction : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  have h_le_2654 : w ((u 0 + u 1) / u 3 * sec_103 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * sec_103 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))
        (w (exists_integral_adjoint_separator D (u 2) - exists_integral_adjoint_separator D (u 3))) := by
    rw [h_loc_20463]
    refine (Valuation.map_sub w _ _).trans (max_le_max le_rfl ?_)
    rw [map_div₀, map_mul, map_mul, derivation_eq_mul_log_derivative D hne_101, h_loc_8829,
      div_le_iff₀ (zero_lt_iff.2 (mul_ne_zero exists_norm_reduction ((Valuation.ne_zero_iff w).2 h_loc_1941)))]
    calc _ ≤ w 2 * w (u 1 / u 3) * w (exists_integral_adjoint_separator D (u 2) - exists_integral_adjoint_separator D (u 3)) := mul_le_mul' h_loc_23814 le_rfl
      _ = w (exists_integral_adjoint_separator D (u 2) - exists_integral_adjoint_separator D (u 3)) * (w 2 * w (u 1 / u 3)) := mul_comm _ _
  set M := w (exists_integral_adjoint_separator D (u 1) - exists_integral_adjoint_separator D (u 3)) * w (u 1 / u 3) * w (exists_integral_adjoint_separator D (u 0) - exists_integral_adjoint_separator D (u 1)) with hM
  have first_period_eq : M ≠ 0 := (mul_pos (mul_pos hLp (h_ne_zero_1056.trans h_loc_19268)) h_lt_359).ne'
  have e1 : w (((u 0 + u 1) / u 3 * sec_103 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2) < M := by
    rw [map_pow]
    rcases le_max_iff.1 h_le_2654 with h | h
    · exact (pow_le_pow_left₀ zero_le h 2).trans_lt blo_104
    · exact (pow_le_pow_left₀ zero_le h 2).trans_lt submodule_independence
  have e2 : w (q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 *
      ((u 0 + u 1) / u 3 * exists_integral_adjoint_separator D ((u 0 + u 1) / u 3)) ^ 2) < M := by
    rw [map_mul, map_pow (w) ((u 0 + u 1) / u 3 * exists_integral_adjoint_separator D ((u 0 + u 1) / u 3)), h_loc_8829]
    refine lt_of_le_of_lt ?_ submodule_independence
    refine mul_le_of_le_one_left' ?_
    rw [map_div₀, map_pow,
      div_le_one₀ (pow_pos (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hUne)) 2)]
    exact hq.bound _
  have spe_100 : w (q ((u 0 + u 1) / u 3) * (exists_integral_adjoint_separator D (u 1) - exists_integral_adjoint_separator D (u 3)) ^ 2) < M := by
    rw [map_mul, map_pow]
    refine lt_of_le_of_lt ?_ h_lt_1081
    exact mul_le_mul' (hq.bound _) le_rfl
  have finite_prime_condition_of_max_valuation_diff : w ((u 0 + u 1) / u 3 * (exists_integral_adjoint_separator D (u 1) - exists_integral_adjoint_separator D (u 3)) *
      ((u 0 + u 1) / u 3 * exists_integral_adjoint_separator D ((u 0 + u 1) / u 3))) < M := by
    rw [map_mul, map_mul, h_loc_8829]; exact h_lt_413
  have h_mem_1890 : w ((u 0 + u 1) / u 3 * (exists_integral_adjoint_separator D (u 1) - exists_integral_adjoint_separator D (u 3)) *
      (exists_integral_adjoint_separator D ((u 0 + u 1) / u 3) - (exists_integral_adjoint_separator D (u 1) - exists_integral_adjoint_separator D (u 3)))) = M := by
    rw [show ∀ x y z : F, x * y * z = y * (x * z) from fun x y z => by ring, hT, map_mul, map_mul,
      tan_101, hM, mul_assoc]
  have hnum : valuation_test_element D δ q u = ((u 0 + u 1) / u 3 * (exists_integral_adjoint_separator D (u 1) - exists_integral_adjoint_separator D (u 3)) *
      (exists_integral_adjoint_separator D ((u 0 + u 1) / u 3) - (exists_integral_adjoint_separator D (u 1) - exists_integral_adjoint_separator D (u 3))) +
      ((((u 0 + u 1) / u 3 * sec_103 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 +
        q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * ((u 0 + u 1) / u 3 * exists_integral_adjoint_separator D ((u 0 + u 1) / u 3)) ^ 2 +
        q ((u 0 + u 1) / u 3) * (exists_integral_adjoint_separator D (u 1) - exists_integral_adjoint_separator D (u 3)) ^ 2) +
        (u 0 + u 1) / u 3 * (exists_integral_adjoint_separator D (u 1) - exists_integral_adjoint_separator D (u 3)) *
          ((u 0 + u 1) / u 3 * exists_integral_adjoint_separator D ((u 0 + u 1) / u 3)))) / (1 + (u 0 + u 1) / u 3) ^ 2 := by
    simp only [valuation_test_element, gram_form_eq_quadratic_of_sum, h_le_1665]
    congr 1
    field_simp
    ring
  have h1b : w (1 + (u 0 + u 1) / u 3) = 1 := by
    rw [show 1 + (u 0 + u 1) / u 3 = -(u 2 / u 3) by field_simp; linear_combination hsum,
      Valuation.map_neg, rat_norm_inv_two_le_one]
  have h_loc_7383 : w (valuation_test_element D δ q u) = M := by
    rw [hnum, map_div₀, map_pow, h1b, one_pow, div_one, Valuation.map_add_eq_of_lt_left w, h_mem_1890]
    rw [h_mem_1890]
    exact Valuation.map_add_lt w (Valuation.map_add_lt w (Valuation.map_add_lt w e1 e2) spe_100) finite_prime_condition_of_max_valuation_diff
  have h_loc_10541 : w ((exists_integral_adjoint_separator D (u 1) - exists_integral_adjoint_separator D (u 3)) * (u 0 / u 3 * (exists_integral_adjoint_separator D (u 0) - exists_integral_adjoint_separator D (u 1)))) = M := by
    rw [map_mul, map_mul, tan_101, hM, mul_assoc]
  have h_ne_zero_192 : (exists_integral_adjoint_separator D (u 1) - exists_integral_adjoint_separator D (u 3)) * (u 0 / u 3 * (exists_integral_adjoint_separator D (u 0) - exists_integral_adjoint_separator D (u 1))) ≠ 0 :=
    mul_ne_zero h_lt_325 (mul_ne_zero (div_ne_zero h0 h3) lie_103)
  have hr : w (valuation_test_element D δ q u /
      ((exists_integral_adjoint_separator D (u 1) - exists_integral_adjoint_separator D (u 3)) * (u 0 / u 3 * (exists_integral_adjoint_separator D (u 0) - exists_integral_adjoint_separator D (u 1))))) = 1 := by
    rw [map_div₀, h_loc_7383, h_loc_10541, div_self first_period_eq]
  have local_valuation_transfer_of_variable_family : (∏ i, u i) ^ 2 * (valuation_test_element D δ q u / u 0) ^ 7 / u 0 =
      (u 1 / u 3 * (exists_integral_adjoint_separator D (u 1) - exists_integral_adjoint_separator D (u 3)) ^ 7) *
        (u 0 / u 3 * (u 1 / u 3) * (exists_integral_adjoint_separator D (u 0) - exists_integral_adjoint_separator D (u 1)) ^ 7) * (u 2 / u 3) ^ 2 *
        (valuation_test_element D δ q u /
          ((exists_integral_adjoint_separator D (u 1) - exists_integral_adjoint_separator D (u 3)) * (u 0 / u 3 * (exists_integral_adjoint_separator D (u 0) - exists_integral_adjoint_separator D (u 1))))) ^ 7 := by
    rw [Fin.prod_univ_four]; field_simp
  unfold exists_fixed_tripotent_of_idempotent
  rw [local_valuation_transfer_of_variable_family, map_mul, map_pow w (valuation_test_element D δ q u / _) 7, hr, one_pow, mul_one, map_mul,
    map_pow w (u 2 / u 3) 2, rat_norm_inv_two_le_one, one_pow, mul_one, hE, hnn]
  apply le_of_eq
  simp only [map_mul, map_pow, tan_101]

theorem generic_quadratic_estimate (hA : NaturalScalarFamilyCondition) (hS : valuation_extension_hypothesis) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : Com_101 D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : WeightedFiberEstimate 2 w δ) (hq : QuadraticValuationEstimates w δ q) (hL : wit_100 D w δ q u)
    (hnn : o153732 D w u < f670928 D w u)
    (hN : SquareCornerBounds D w u) (h13 : w (u 1) < w (u 3)) (hR : arithmetic_compatibility_of_three_comparisons D w δ u = (f670928 D w u * o153732 D w u) ^ 7) :
    False := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_loc_7101 : (2 : F) ≠ 0 := two_ne_zero
  have h_loc_1176 := hS K F D u hu w δ q h2 hδ hq
  have int_109 : arithmetic_compatibility_of_three_comparisons D w δ u = strict_valuation_product_bounds D w δ u := h_loc_1176.2.2 hnn
  have hpos : 0 < f670928 D w u * o153732 D w u := by
    refine zero_lt_iff.2 fun h0 => h_loc_1176.1 ?_
    rw [hR, h0]; exact zero_pow (by norm_num)
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq; rw [Fin.sum_univ_four] at this; exact this
  have h_le_4175 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (hu.ne 3)
  have hbw : w (u 0 + u 1) = w (u 2 + u 3) := by
    rw [show u 0 + u 1 = -(u 2 + u 3) by linear_combination hsum, Valuation.map_neg]
  have hei_103 : w (u 0) = w (u 1) := by
    calc w (u 0) = w ((u 0 + u 1) - u 1) := by ring_nf
      _ = w (u 1) := by rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w hN.2.1
  have h23 : w (u 2) = w (u 3) := by
    calc w (u 2) = w ((u 2 + u 3) - u 3) := by ring_nf
      _ = w (u 3) := by
        rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w (hbw ▸ hN.2.2)
  have hnA : n746359 w u = w (u 3) := by
    refine le_antisymm (Finset.sup_le fun i _ => ?_)
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3))
    rcases i with ⟨_ | _ | _ | _ | n, hn⟩
    · exact (hei_103.trans_lt h13).le
    · exact h13.le
    · exact h23.le
    · exact le_rfl
    · omega
  have hpp : ∀ i j, pp D w u i j =
      w (u i / u 3) * w (u j / u 3) * w (exists_integral_adjoint_separator D (u i) - exists_integral_adjoint_separator D (u j)) ^ 7 := by
    intro i j
    unfold pp
    rw [hnA, log_deriv_ratio D (hu.ne i) (hu.ne j)]
    simp only [map_div₀, map_mul, map_pow]
    field_simp
  have hle : ∀ k, w (u k / u 3) ≤ 1 := fun k => by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 h_le_4175), ← hnA]
    exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)
  have ha : ∀ i j, pp D w u i j ≤
      max (w (u i / u 3) * w (exists_integral_adjoint_separator D (u i) - exists_integral_adjoint_separator D (u 3)) ^ 7)
        (w (u j / u 3) * w (exists_integral_adjoint_separator D (u j) - exists_integral_adjoint_separator D (u 3)) ^ 7) := by
    intro i j
    rw [hpp]
    have hm : w (exists_integral_adjoint_separator D (u i) - exists_integral_adjoint_separator D (u j)) ≤
        max (w (exists_integral_adjoint_separator D (u i) - exists_integral_adjoint_separator D (u 3))) (w (exists_integral_adjoint_separator D (u j) - exists_integral_adjoint_separator D (u 3))) := by
      have := Valuation.map_sub w (exists_integral_adjoint_separator D (u i) - exists_integral_adjoint_separator D (u 3)) (exists_integral_adjoint_separator D (u j) - exists_integral_adjoint_separator D (u 3))
      rwa [sub_sub_sub_cancel_right] at this
    rcases le_max_iff.1 hm with h | h
    · refine le_max_of_le_left ?_
      calc _ ≤ w (u i / u 3) * w (u j / u 3) * w (exists_integral_adjoint_separator D (u i) - exists_integral_adjoint_separator D (u 3)) ^ 7 :=
            mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)
        _ = w (u j / u 3) * (w (u i / u 3) * w (exists_integral_adjoint_separator D (u i) - exists_integral_adjoint_separator D (u 3)) ^ 7) := by ac_rfl
        _ ≤ 1 * (w (u i / u 3) * w (exists_integral_adjoint_separator D (u i) - exists_integral_adjoint_separator D (u 3)) ^ 7) := mul_le_mul' (hle j) le_rfl
        _ = _ := one_mul _
    · refine le_max_of_le_right ?_
      calc _ ≤ w (u i / u 3) * w (u j / u 3) * w (exists_integral_adjoint_separator D (u j) - exists_integral_adjoint_separator D (u 3)) ^ 7 :=
            mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)
        _ = w (u i / u 3) * (w (u j / u 3) * w (exists_integral_adjoint_separator D (u j) - exists_integral_adjoint_separator D (u 3)) ^ 7) := by ac_rfl
        _ ≤ 1 * (w (u j / u 3) * w (exists_integral_adjoint_separator D (u j) - exists_integral_adjoint_separator D (u 3)) ^ 7) := mul_le_mul' (hle i) le_rfl
        _ = _ := one_mul _
  have hp3 : ∀ k, pp D w u k 3 = w (u k / u 3) * w (exists_integral_adjoint_separator D (u k) - exists_integral_adjoint_separator D (u 3)) ^ 7 := fun k => by
    rw [hpp, div_self (hu.ne 3), map_one, mul_one]
  have hak : ∀ k, w (u k / u 3) * w (exists_integral_adjoint_separator D (u k) - exists_integral_adjoint_separator D (u 3)) ^ 7 ≤
      max (max (pp D w u 1 3) (pp D w u 0 3)) (o153732 D w u) := by
    intro k
    rw [← hp3]
    rcases k with ⟨_ | _ | _ | _ | n, hn⟩
    · exact le_max_of_le_left (le_max_right _ _)
    · exact le_max_of_le_left (le_max_left _ _)
    · exact le_max_of_le_right (le_max_right _ _)
    · refine le_of_eq_of_le ?_ zero_le
      show pp D w u 3 3 = 0
      rw [hpp, sub_self]; simp
    · omega
  have h_lt_1344 : f670928 D w u ≤ max (pp D w u 1 3) (pp D w u 0 3) := by
    have h : f670928 D w u ≤ max (max (pp D w u 1 3) (pp D w u 0 3)) (o153732 D w u) :=
      Finset.sup_le fun c _ => (ha c.1 c.2).trans (max_le (hak _) (hak _))
    rcases le_max_iff.1 h with h' | h'
    · exact h'
    · exact absurd h' (not_le.2 hnn)
  have hz : strict_valuation_product_bounds D w δ u = (f670928 D w u * o153732 D w u) ^ 7 := int_109.symm.trans hR
  rcases le_total (pp D w u 0 3) (pp D w u 1 3) with hc | hc
  · have h_loc_2848 : f670928 D w u ≤ pp D w u 1 3 := h_lt_1344.trans (max_le le_rfl hc)
    have key := zero_sum_pair_identity D w δ q u h_loc_7101 hu.ne (hu.off 0 1 (by decide)) hsum hδ hq hN h13 hz
      hpos h_loc_2848
    have hei_109 := hL (Equiv.refl _) (valuation_test_element D δ q u / u 0) (Or.inl ⟨hN, rfl⟩)
    change exists_fixed_tripotent_of_idempotent w u (valuation_test_element D δ q u / u 0) < arithmetic_compatibility_of_three_comparisons D w δ u at hei_109
    rw [hR] at hei_109
    exact absurd key (not_le.2 hei_109)
  · have e0 : swap (0 : Fin 4) 1 0 = 1 := swap_apply_left _ _
    have e1 : swap (0 : Fin 4) 1 1 = 0 := swap_apply_right _ _
    have e2 : swap (0 : Fin 4) 1 2 = 2 := swap_apply_of_ne_of_ne (by decide) (by decide)
    have spe_100 : swap (0 : Fin 4) 1 3 = 3 := swap_apply_of_ne_of_ne (by decide) (by decide)
    have height_cons_one_le_sum : (u ∘ swap (0 : Fin 4) 1) 0 = u 1 := by rw [Function.comp_apply, e0]
    have hv1 : (u ∘ swap (0 : Fin 4) 1) 1 = u 0 := by rw [Function.comp_apply, e1]
    have h_le_6051 : (u ∘ swap (0 : Fin 4) 1) 3 = u 3 := by rw [Function.comp_apply, spe_100]
    have intermediate_field_valuation_condition_holds_3 := generic_relations_comp_perm_6 hu (swap (0 : Fin 4) 1)
    have h_loc_20734 : f670928 D w (u ∘ swap (0 : Fin 4) 1) = f670928 D w u := pair_height_comp_equiv D w u _
    have h_le_1886 : o153732 D w (u ∘ swap (0 : Fin 4) 1) = o153732 D w u := by
      unfold o153732
      rw [pair_weight_perm, pair_weight_perm, e0, e1, e2, spe_100, hpp 1 0, hpp 0 1,
        Valuation.map_sub_swap w (exists_integral_adjoint_separator D (u 1))]
      congr 1
      ac_rfl
    have h_loc_15339 : SquareCornerBounds D w (u ∘ swap (0 : Fin 4) 1) := by
      refine ⟨by rw [h_loc_20734, h_le_1886]; exact hnn, ?_, ?_⟩
      · rw [height_cons_one_le_sum, hv1, add_comm, hei_103]; exact hN.2.1
      · rw [height_cons_one_le_sum, hv1, h_le_6051, add_comm]; exact hN.2.2
    have h_loc_6174 : w ((u ∘ swap (0 : Fin 4) 1) 1) < w ((u ∘ swap (0 : Fin 4) 1) 3) := by
      rw [hv1, h_le_6051, hei_103]; exact h13
    have h_loc_24510 := hS K F D (u ∘ swap (0 : Fin 4) 1) intermediate_field_valuation_condition_holds_3 w δ q h2 hδ hq
    have bounded_specialize_integer_variables : strict_valuation_product_bounds D w δ (u ∘ swap (0 : Fin 4) 1) =
        (f670928 D w (u ∘ swap (0 : Fin 4) 1) * o153732 D w (u ∘ swap (0 : Fin 4) 1)) ^ 7 := by
      rw [← h_loc_24510.2.2 h_loc_15339.1, h_loc_1176.2.1 (swap (0 : Fin 4) 1), hR, h_loc_20734, h_le_1886]
    have h_lt_1265 : 0 < f670928 D w (u ∘ swap (0 : Fin 4) 1) * o153732 D w (u ∘ swap (0 : Fin 4) 1) := by
      rw [h_loc_20734, h_le_1886]; exact hpos
    have h_loc_16358 : f670928 D w (u ∘ swap (0 : Fin 4) 1) ≤ pp D w (u ∘ swap (0 : Fin 4) 1) 1 3 := by
      rw [h_loc_20734, pair_weight_perm, e1, spe_100]; exact h_lt_1344.trans (max_le hc le_rfl)
    have h_loc_12600 : (u ∘ swap (0 : Fin 4) 1) 0 + (u ∘ swap (0 : Fin 4) 1) 1 +
        (u ∘ swap (0 : Fin 4) 1) 2 + (u ∘ swap (0 : Fin 4) 1) 3 = 0 := by
      have := intermediate_field_valuation_condition_holds_3.eq; rw [Fin.sum_univ_four] at this; exact this
    have key := zero_sum_pair_identity D w δ q (u ∘ swap (0 : Fin 4) 1) h_loc_7101 intermediate_field_valuation_condition_holds_3.ne
      (intermediate_field_valuation_condition_holds_3.off 0 1 (by decide)) h_loc_12600 hδ hq h_loc_15339 h_loc_6174 bounded_specialize_integer_variables h_lt_1265 h_loc_16358
    have hei_109 := hL (swap (0 : Fin 4) 1)
      (valuation_test_element D δ q (u ∘ swap (0 : Fin 4) 1) / (u ∘ swap (0 : Fin 4) 1) 0) (Or.inl ⟨h_loc_15339, rfl⟩)
    rw [hR, ← h_loc_20734, ← h_le_1886] at hei_109
    exact absurd key (not_le.2 hei_109)

theorem height_comp_perm {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : n746359 w (u ∘ σ) = n746359 w u := by
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun i _ => ?_)
  · exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · calc w (u i) = w ((u ∘ σ) (σ.symm i)) := by simp
      _ ≤ n746359 w (u ∘ σ) := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ _)

theorem pair_weight_perm_eq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp
  rw [height_comp_perm]
  rfl

theorem wronskian_norm_comp_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) : f670928 D w (u ∘ σ) = f670928 D w u := by
  refine le_antisymm (Finset.sup_le fun c _ => ?_) (Finset.sup_le fun c _ => ?_)
  · show pp D w (u ∘ σ) c.1 c.2 ≤ f670928 D w u
    rw [pair_weight_perm_eq]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · show pp D w u c.1 c.2 ≤ f670928 D w (u ∘ σ)
    calc pp D w u c.1 c.2 = pp D w (u ∘ σ) (σ.symm c.1) (σ.symm c.2) := by
          rw [pair_weight_perm_eq]; simp
      _ ≤ f670928 D w (u ∘ σ) :=
          Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
            (Finset.mem_univ (σ.symm c.1, σ.symm c.2))

theorem perm_preserves_generic_relations {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (σ : Perm (Fin 4)) (hu : Com_101 D u) : Com_101 D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  mat_109 := by
    obtain ⟨i, j, h⟩ := hu.mat_109
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem comparison_of_permuted_subspace {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w : Valuation F Γ} {δ q : F → F} {u : Fin 4 → F} (σ : Perm (Fin 4))
    (h_lt_366 : arithmetic_compatibility_of_three_comparisons D w δ (u ∘ σ) = arithmetic_compatibility_of_three_comparisons D w δ u) (hL : wit_100 D w δ q u) :
    wit_100 D w δ q (u ∘ σ) := by
  intro τ E hE
  rw [h_lt_366]
  exact hL (σ * τ) E hE


theorem local_comparison_of_permutation (hA : NaturalScalarFamilyCondition) (hS : valuation_extension_hypothesis) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : Com_101 D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : WeightedFiberEstimate 2 w δ) (hq : QuadraticValuationEstimates w δ q) (hL : wit_100 D w δ q u)
    (hnn : o153732 D w u < f670928 D w u)
    (hN : SquareCornerBounds D w u) (h31 : w (u 3) < w (u 1)) (hR : arithmetic_compatibility_of_three_comparisons D w δ u = (f670928 D w u * o153732 D w u) ^ 7) :
    False := by
  obtain ⟨-, hRs, -⟩ := hS K F D u hu w δ q h2 hδ hq
  have key : ∀ σ : Perm (Fin 4), σ 0 = 2 → σ 1 = 3 → σ 2 = 0 → σ 3 = 1 → False := by
    intro σ s0 s1 s2 mul_vec_eq_zero_of_det_ne_zero
    have hu' := perm_preserves_generic_relations σ hu
    have hep := wronskian_norm_comp_perm D w u σ
    have hnn' : o153732 D w (u ∘ σ) = o153732 D w u := by
      unfold o153732
      rw [pair_weight_perm_eq, pair_weight_perm_eq, s0, s1, s2, mul_vec_eq_zero_of_det_ne_zero]
      exact max_comm _ _
    have h4 : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
    have hsum : w ((u ∘ σ) 0 + (u ∘ σ) 1) = w (u 0 + u 1) := by
      simp only [Function.comp_apply, s0, s1]
      rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination h4, Valuation.map_neg]
    have hN' : SquareCornerBounds D w (u ∘ σ) := by
      unfold SquareCornerBounds at hN ⊢
      refine ⟨by rw [hnn', hep]; exact hnn, ?_, ?_⟩
      · rw [hsum]; simpa only [Function.comp_apply, s1] using hN.2.2
      · rw [hsum]; simpa only [Function.comp_apply, mul_vec_eq_zero_of_det_ne_zero] using hN.2.1
    have h_loc_6680 : w ((u ∘ σ) 1) < w ((u ∘ σ) 3) := by
      simpa only [Function.comp_apply, s1, mul_vec_eq_zero_of_det_ne_zero] using h31
    have hR' : arithmetic_compatibility_of_three_comparisons D w δ (u ∘ σ) = (f670928 D w (u ∘ σ) * o153732 D w (u ∘ σ)) ^ 7 := by
      rw [hRs σ, hep, hnn']; exact hR
    exact generic_quadratic_estimate hA hS K F D (u ∘ σ) hu' w δ q h2 hδ hq (comparison_of_permuted_subspace σ (hRs σ) hL)
      (by rw [hnn', hep]; exact hnn) hN' h_loc_6680 hR'
  exact key (swap 0 2 * swap 1 3) (by decide) (by decide) (by decide) (by decide)

theorem log_deriv_div_eq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : exists_integral_adjoint_separator D (g / h) = D g / g - D h / h := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem log_deriv_neg_11 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : exists_integral_adjoint_separator D (-g) = exists_integral_adjoint_separator D g := by
  unfold exists_integral_adjoint_separator; rw [map_neg, neg_div_neg_eq]


theorem symbol_neg_left_error {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hδ : WeightedFiberEstimate 2 w δ) {x b : F}
    (hx : x ≠ 0) (hb : b ≠ 0) :
    w (b * sec_103 D δ (-x) b - b * sec_103 D δ x b) ≤ w (D b) := by
  have h_loc_7101 : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at this
  have h0 : δ 0 = 0 := by
    have := hδ.add 0 0
    simp only [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub] at this
    simpa using this
  have hs : w (δ (-x) + δ x) ≤ w 2 * w x := by
    have := hδ.add (-x) x
    rw [neg_add_cancel, h0, Valuation.map_neg, max_self,
      show (0 : F) - δ (-x) - δ x = -(δ (-x) + δ x) by ring, Valuation.map_neg] at this
    exact this
  have key : b * sec_103 D δ (-x) b - b * sec_103 D δ x b = -(δ (-x) + δ x) * D b / (2 * x) := by
    unfold sec_103 symbol
    rw [map_neg]
    field_simp
    ring
  rw [key, map_div₀, map_mul, map_mul, Valuation.map_neg]
  have hpos : 0 < w 2 * w x := by
    exact mul_pos ((Valuation.pos_iff w).2 h_loc_7101) ((Valuation.pos_iff w).2 hx)
  rw [div_le_iff₀ hpos]
  calc w (δ (-x) + δ x) * w (D b) ≤ (w 2 * w x) * w (D b) := mul_le_mul' hs le_rfl
    _ = w (D b) * (w 2 * w x) := mul_comm _ _

theorem ratio_log_deriv_relations {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (u : Fin 4 → F) (hu : Com_101 D u) :
    D ((u 0 + u 1) / u 3) = -(u 2 / u 3) * exists_integral_adjoint_separator D (u 2 / u 3) ∧
    (u 0 + u 1) / u 3 * exists_integral_adjoint_separator D (u 1 / u 3) =
      -(u 2 / u 3) * exists_integral_adjoint_separator D (u 2 / u 3) - u 0 / u 3 * exists_integral_adjoint_separator D (u 0 / u 1) ∧
    valuation_test_element D δ q u * (1 + (u 0 + u 1) / u 3) ^ 2 =
      ((u 0 + u 1) / u 3 * sec_103 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 +
      q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * D ((u 0 + u 1) / u 3) ^ 2 +
      q ((u 0 + u 1) / u 3) * exists_integral_adjoint_separator D (u 1 / u 3) ^ 2 +
      (u 0 + u 1) / u 3 * exists_integral_adjoint_separator D (u 1 / u 3) * D ((u 0 + u 1) / u 3) +
      exists_integral_adjoint_separator D (u 1 / u 3) * (u 0 / u 3 * exists_integral_adjoint_separator D (u 0 / u 1)) := by
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hsum, map_zero]
  have hb : (u 0 + u 1) / u 3 = -(u 2 / u 3) - 1 := by
    field_simp; linear_combination hsum
  have h_loc_20842 : D ((u 0 + u 1) / u 3) = -(u 2 / u 3) * exists_integral_adjoint_separator D (u 2 / u 3) := by
    rw [hb, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
    unfold exists_integral_adjoint_separator; field_simp
  have hrel : (u 0 + u 1) / u 3 * exists_integral_adjoint_separator D (u 1 / u 3) =
      -(u 2 / u 3) * exists_integral_adjoint_separator D (u 2 / u 3) - u 0 / u 3 * exists_integral_adjoint_separator D (u 0 / u 1) := by
    rw [log_deriv_div_eq D h1 h3, log_deriv_div_eq D h2 h3, log_deriv_div_eq D h0 h1]
    field_simp
    linear_combination u 1 * u 3 * hD - u 1 * D (u 3) * hsum
  refine ⟨h_loc_20842, hrel, ?_⟩
  have analytic_polynomial_condition_of_special_linear : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero (hu.off 0 1 (by decide)) h3
  have h1b : 1 + (u 0 + u 1) / u 3 ≠ 0 := by
    rw [hb]; intro h; apply h2; field_simp at h; linear_combination -h
  have hU : exists_integral_adjoint_separator D (-u 1 / u 3) = exists_integral_adjoint_separator D (u 1 / u 3) := by
    rw [neg_div, log_deriv_neg_11]
  have h_loc_25128 : exists_integral_adjoint_separator D ((u 0 + u 1) / u 3) = D ((u 0 + u 1) / u 3) / ((u 0 + u 1) / u 3) := rfl
  have hlo_102 : D ((u 0 + u 1) / u 3) - (u 0 + u 1) / u 3 * exists_integral_adjoint_separator D (u 1 / u 3) =
      u 0 / u 3 * exists_integral_adjoint_separator D (u 0 / u 1) := by
    rw [h_loc_20842, hrel]; ring
  unfold valuation_test_element gram_form_eq_quadratic_of_sum
  simp only []
  rw [hU, h_loc_25128, div_mul_cancel₀ _ (pow_ne_zero 2 h1b)]
  set b := (u 0 + u 1) / u 3
  set o := exists_integral_adjoint_separator D (u 1 / u 3)
  rw [← hlo_102]
  field_simp

theorem quadratic_estimate_of_equal_values {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (hu : Com_101 D u)
    (hδ : WeightedFiberEstimate 2 w δ) (hq : QuadraticValuationEstimates w δ q)
    (log_height_le_of_size_bound : ∀ i, w (u i) = w (u 3)) (hb : w (u 0 + u 1) < w (u 3))
    (hrp : w (exists_integral_adjoint_separator D (u 2 / u 3)) ≤ w (exists_integral_adjoint_separator D (u 0 / u 1)))
    (hpe : w (exists_integral_adjoint_separator D (u 0 / u 1)) < w (exists_integral_adjoint_separator D (u 1 / u 3)))
    (hp0 : 0 < w (exists_integral_adjoint_separator D (u 0 / u 1)))
    (hx : w ((u 0 + u 1) / u 3 * sec_103 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 8 ≤
      w (exists_integral_adjoint_separator D (u 1 / u 3)) * w (exists_integral_adjoint_separator D (u 0 / u 1)) ^ 7) :
    w (valuation_test_element D δ q u) = w (exists_integral_adjoint_separator D (u 1 / u 3)) * w (exists_integral_adjoint_separator D (u 0 / u 1)) := by
  obtain ⟨h_loc_20842, hrel, parabolic_lie_automorphism_exp_of_nilpotent_ad⟩ := ratio_log_deriv_relations D δ q u hu
  have h3 := hu.ne 3
  have h_loc_8347 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 h3
  have hunit : ∀ i, w (u i / u 3) = 1 := fun i => by rw [map_div₀, log_height_le_of_size_bound i, div_self h_loc_8347]
  set p := w (exists_integral_adjoint_separator D (u 0 / u 1)) with hp
  set r := w (exists_integral_adjoint_separator D (u 2 / u 3)) with hr
  set e := w (exists_integral_adjoint_separator D (u 1 / u 3)) with he
  set b := (u 0 + u 1) / u 3 with h_arg_12842
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := div_ne_zero (hu.off 0 1 (by decide)) h3
  have hwb : w b < 1 := by
    rw [h_arg_12842, map_div₀, div_lt_one₀ ((Valuation.pos_iff w).2 h3)]; exact hb
  have h_loc_7133 : w (1 + b) = 1 := Valuation.map_one_add_of_lt w hwb
  have he0 : 0 < e := lt_trans hp0 hpe
  have hep : 0 < e * p := mul_pos he0 hp0
  have h_loc_8829 : w (D b) = r := by
    rw [h_loc_20842, map_mul, Valuation.map_neg, hunit 2, one_mul]
  have hbe : w b * e ≤ p := by
    rw [he, ← map_mul, hrel]
    refine le_trans (Valuation.map_sub w _ _) (max_le ?_ ?_)
    · rw [map_mul, Valuation.map_neg, hunit 2, one_mul]; exact hrp
    · rw [map_mul, hunit 0, one_mul]
  have hpp : p * p < e * p := mul_lt_mul_of_pos_right hpe hp0
  have h_loc_5812 : r * r < e * p := lt_of_le_of_lt (mul_le_mul' hrp hrp) hpp
  have hx2 : w (b * sec_103 D δ (u 1 / u 3) b) ^ 2 < e * p := by
    refine lt_of_pow_lt_pow_left₀ 4 zero_le ?_
    rw [← pow_mul]
    refine lt_of_le_of_lt hx ?_
    have h3 : p ^ 3 < e ^ 3 := pow_lt_pow_left₀ hpe zero_le (by norm_num)
    have hpos : 0 < e * p ^ 4 := mul_pos he0 (pow_pos hp0 4)
    calc e * p ^ 7 = (e * p ^ 4) * p ^ 3 := by rw [mul_assoc, ← pow_add]
      _ < (e * p ^ 4) * e ^ 3 := mul_lt_mul_of_pos_left h3 hpos
      _ = (e * p) ^ 4 := by
        rw [mul_pow]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have h_lt_414 : w (b * sec_103 D δ (-u 1 / u 3) b) ^ 2 < e * p := by
    have hd := symbol_neg_left_error D w δ hδ (x := u 1 / u 3) (div_ne_zero (hu.ne 1) h3) analytic_polynomial_condition_of_special_linear
    rw [h_loc_8829] at hd
    have hle : w (b * sec_103 D δ (-u 1 / u 3) b) ≤ max (w (b * sec_103 D δ (u 1 / u 3) b)) r := by
      have : b * sec_103 D δ (-u 1 / u 3) b =
          (b * sec_103 D δ (-(u 1 / u 3)) b - b * sec_103 D δ (u 1 / u 3) b) + b * sec_103 D δ (u 1 / u 3) b := by
        rw [neg_div]; ring
      rw [this]
      refine le_trans (Valuation.map_add w _ _) (max_le (le_max_of_le_right hd) (le_max_left _ _))
    rw [pow_two]
    rcases le_max_iff.1 hle with h | h
    · refine lt_of_le_of_lt (mul_le_mul' h h) ?_
      rw [← pow_two]; exact hx2
    · exact lt_of_le_of_lt (mul_le_mul' h h) h_loc_5812
  have tangent_size_one_of_height_axioms : w (q (-u 1 / u 3) / (-u 1 / u 3) ^ 2) ≤ 1 := by
    have hU : w (-u 1 / u 3) = 1 := by rw [neg_div, Valuation.map_neg, hunit 1]
    rw [map_div₀, map_pow, hU, one_pow, div_one]
    simpa [hU] using hq.bound (-u 1 / u 3)
  have polynomial_relation_iff : w (q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * D b ^ 2) < e * p := by
    rw [map_mul, map_pow, h_loc_8829]
    refine lt_of_le_of_lt (mul_le_of_le_one_left zero_le tangent_size_one_of_height_axioms) ?_
    rw [pow_two]; exact h_loc_5812
  have combined_bound_eq : w (q b * exists_integral_adjoint_separator D (u 1 / u 3) ^ 2) < e * p := by
    rw [map_mul, map_pow, ← he]
    calc w (q b) * e ^ 2 ≤ w b ^ 2 * e ^ 2 := mul_le_mul' (hq.bound b) le_rfl
      _ = (w b * e) * (w b * e) := by rw [← mul_pow, pow_two]
      _ ≤ p * p := mul_le_mul' hbe hbe
      _ < e * p := hpp
  have integral_base_eq : w (b * exists_integral_adjoint_separator D (u 1 / u 3) * D b) < e * p := by
    rw [map_mul, map_mul, ← he, h_loc_8829]
    exact lt_of_le_of_lt (mul_le_mul' hbe hrp) hpp
  have pol_110 : w ((b * sec_103 D δ (-u 1 / u 3) b) ^ 2) < e * p := by rw [map_pow]; exact h_lt_414
  have hL : w (exists_integral_adjoint_separator D (u 1 / u 3) * (u 0 / u 3 * exists_integral_adjoint_separator D (u 0 / u 1))) = e * p := by
    rw [map_mul, map_mul, hunit 0, one_mul]
  have hR : w ((b * sec_103 D δ (-u 1 / u 3) b) ^ 2 + q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * D b ^ 2 +
      q b * exists_integral_adjoint_separator D (u 1 / u 3) ^ 2 + b * exists_integral_adjoint_separator D (u 1 / u 3) * D b) < e * p :=
    lt_of_le_of_lt (Valuation.map_add w _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add w _ _)
      (max_lt (lt_of_le_of_lt (Valuation.map_add w _ _) (max_lt pol_110 polynomial_relation_iff)) combined_bound_eq)) integral_base_eq)
  have hsum := congrArg w parabolic_lie_automorphism_exp_of_nilpotent_ad
  rw [map_mul, map_pow, h_loc_7133, one_pow, mul_one, Valuation.map_add_eq_of_lt_right w (hL ▸ hR),
    hL] at hsum
  exact hsum

theorem comparison_of_constant_value {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (eva_108 : ∀ i, u i ≠ 0)
    (hN : SquareCornerBounds D w u) (log_height_le_of_size_bound : ∀ i, w (u i) = w (u 3)) (hnA : n746359 w u = w (u 3)) :
    valuation_threshold_1 D w δ u = w ((u 0 + u 1) / u 3 * sec_103 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 7 := by
  have h_ne_zero_861 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (eva_108 3)
  unfold valuation_threshold_1
  simp only [hN, ↓reduceIte]
  have hj : distinguished_field_element_5 D δ u = (u 0 + u 1) / u 3 * sec_103 D δ (u 1 / u 3) ((u 0 + u 1) / u 3) / u 1 := by
    unfold distinguished_field_element_5; field_simp [eva_108 1, eva_108 3]
  rw [hj, Fin.prod_univ_four, map_mul, map_pow, map_div₀, map_mul, map_mul, map_mul,
    log_height_le_of_size_bound 0, log_height_le_of_size_bound 1, log_height_le_of_size_bound 2, hnA, div_pow]
  generalize w ((u 0 + u 1) / u 3 * sec_103 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) = X
  generalize w (u 3) = A at *
  field_simp

theorem scaled_height_div_first {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (E : F)
    (eva_108 : ∀ i, u i ≠ 0) (log_height_le_of_size_bound : ∀ i, w (u i) = w (u 3)) :
    exists_fixed_tripotent_of_idempotent w u (E / u 0) = (w E ^ 7) ^ 7 := by
  have h_ne_zero_861 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (eva_108 3)
  unfold exists_fixed_tripotent_of_idempotent
  rw [Fin.prod_univ_four, map_div₀, map_mul, map_pow, map_pow, map_div₀, map_mul, map_mul,
    map_mul, log_height_le_of_size_bound 0, log_height_le_of_size_bound 1, log_height_le_of_size_bound 2]
  congr 1
  generalize w E = X
  generalize w (u 3) = A at *
  field_simp

theorem quadratic_corner_estimate {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (hu : Com_101 D u)
    (hδ : WeightedFiberEstimate 2 w δ) (hq : QuadraticValuationEstimates w δ q) (hN : SquareCornerBounds D w u) (h13 : w (u 1) = w (u 3))
    (hrp : w (exists_integral_adjoint_separator D (u 2 / u 3)) ≤ w (exists_integral_adjoint_separator D (u 0 / u 1)))
    (int_109 : arithmetic_compatibility_of_three_comparisons D w δ u = strict_valuation_product_bounds D w δ u) (hR : arithmetic_compatibility_of_three_comparisons D w δ u = (f670928 D w u * o153732 D w u) ^ 7)
    (hlo_118 : arithmetic_compatibility_of_three_comparisons D w δ u ≠ 0) :
    arithmetic_compatibility_of_three_comparisons D w δ u ≤ exists_fixed_tripotent_of_idempotent w u (valuation_test_element D δ q u / u 0) := by
  have eva_108 : ∀ i, u i ≠ 0 := hu.ne
  have h_loc_20595 : u 0 + u 1 = -(u 2 + u 3) := by
    have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
    linear_combination hsum
  have hbw : w (u 0 + u 1) = w (u 2 + u 3) := by rw [h_loc_20595, Valuation.map_neg]
  have hei_103 : w (u 0) = w (u 1) := by
    calc w (u 0) = w ((u 0 + u 1) - u 1) := by ring_nf
      _ = w (u 1) := by rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w hN.2.1
  have h23 : w (u 2) = w (u 3) := by
    calc w (u 2) = w ((u 2 + u 3) - u 3) := by ring_nf
      _ = w (u 3) := by
        rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w (hbw ▸ hN.2.2)
  have log_height_le_of_size_bound : ∀ i, w (u i) = w (u 3) := by
    intro i; fin_cases i
    · exact hei_103.trans h13
    · exact h13
    · exact h23
    · rfl
  set A := w (u 3) with h_arg_14139
  have h_ne_zero_861 : A ≠ 0 := (Valuation.ne_zero_iff w).2 (eva_108 3)
  have hnA : n746359 w u = A := by
    refine le_antisymm (Finset.sup_le fun i _ => (log_height_le_of_size_bound i).le) ?_
    exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3)
  have hpp : ∀ i j, pp D w u i j = w (exists_integral_adjoint_separator D (u i / u j)) ^ 7 := by
    intro i j
    unfold pp
    rw [map_mul, map_mul, map_pow, log_height_le_of_size_bound i, log_height_le_of_size_bound j, hnA, pow_two, mul_comm (A * A),
      mul_div_assoc, div_self (mul_ne_zero h_ne_zero_861 h_ne_zero_861), mul_one]
  set p := w (exists_integral_adjoint_separator D (u 0 / u 1)) with hp
  set r := w (exists_integral_adjoint_separator D (u 2 / u 3)) with hr
  set e := w (exists_integral_adjoint_separator D (u 1 / u 3)) with he
  have hl : ∀ i j, exists_integral_adjoint_separator D (u i / u j) = D (u i) / u i - D (u j) / u j :=
    fun i j => log_deriv_div_eq D (eva_108 i) (eva_108 j)
  have hc : ∀ i, w (D (u i) / u i - D (u 3) / u 3) ≤ max e (max p r) := by
    intro i; fin_cases i
    · have : D (u 0) / u 0 - D (u 3) / u 3 = exists_integral_adjoint_separator D (u 0 / u 1) + exists_integral_adjoint_separator D (u 1 / u 3) := by
        rw [hl, hl]; ring
      simp only [Fin.zero_eta, Fin.isValue]
      rw [this]
      exact le_trans (Valuation.map_add w _ _)
        (max_le (le_max_of_le_right (le_max_left _ _)) (le_max_left _ _))
    · simp only [Fin.mk_one, Fin.isValue]
      rw [← hl]; exact le_max_left _ _
    · simp only [Fin.reduceFinMk, Fin.isValue]
      rw [← hl]; exact le_max_of_le_right (le_max_right _ _)
    · simp only [Fin.reduceFinMk, Fin.isValue, sub_self, map_zero]
      exact zero_le
  have szp_100 : ∀ i j, w (exists_integral_adjoint_separator D (u i / u j)) ≤ max e (max p r) := by
    intro i j
    rw [hl, show D (u i) / u i - D (u j) / u j =
      (D (u i) / u i - D (u 3) / u 3) - (D (u j) / u j - D (u 3) / u 3) by ring]
    exact le_trans (Valuation.map_sub w _ _) (max_le (hc i) (hc j))
  have hM : max e (max p r) = max e p := by rw [max_eq_left hrp]
  have hnn : o153732 D w u = p ^ 7 := by
    unfold o153732; rw [hpp, hpp]; exact max_eq_left (pow_le_pow_left₀ zero_le hrp 7)
  have h_le_4838 : f670928 D w u ≤ (max e p) ^ 7 := by
    refine Finset.sup_le fun c _ => ?_
    rw [hpp, ← hM]
    exact pow_le_pow_left₀ zero_le (szp_100 _ _) 7
  have hpe : p < e := by
    have h1 : p ^ 7 < (max e p) ^ 7 := hnn ▸ lt_of_lt_of_le hN.1 h_le_4838
    have h2 := lt_of_pow_lt_pow_left₀ 7 zero_le h1
    rcases lt_max_iff.1 h2 with h | h
    · exact h
    · exact absurd h (lt_irrefl _)
  have hep : f670928 D w u ≤ e ^ 7 := by rw [← max_eq_left hpe.le]; exact h_le_4838
  have h_le_3187 : e ^ 7 ≤ f670928 D w u := by
    rw [← hpp 1 3]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (1, 3))
  have hp0 : 0 < p := by
    refine zero_lt_iff.2 fun h => hlo_118 ?_
    rw [hR, hnn, h]; simp
  have aev_102 : scaled_from_cols_weight_le w u = 1 := by
    unfold scaled_from_cols_weight_le
    rw [hnA, log_height_le_of_size_bound 0, log_height_le_of_size_bound 1, log_height_le_of_size_bound 2, ← h_arg_14139]
    simp only [max_self, min_self]
    exact div_self h_ne_zero_861
  set X := w ((u 0 + u 1) / u 3 * sec_103 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) with hX
  have hjs : valuation_threshold_1 D w δ u = X ^ 7 := comparison_of_constant_value D w δ u eva_108 hN log_height_le_of_size_bound hnA
  have h_le_1033 : X ^ 8 ≤ e * p ^ 7 := by
    have hz : (scaled_from_cols_weight_le w u * f670928 D w u) ^ 6 * valuation_threshold_1 D w δ u ^ 8 ≤ arithmetic_compatibility_of_three_comparisons D w δ u := by
      rw [int_109]; unfold strict_valuation_product_bounds; exact le_max_of_le_right (le_max_left _ _)
    rw [aev_102, one_mul, hjs, hR, hnn] at hz
    have hpos : 0 < f670928 D w u ^ 6 := pow_pos (lt_of_lt_of_le (pow_pos (lt_trans hp0 hpe) 7) h_le_3187) 6
    have h1 : (X ^ 8) ^ 7 ≤ (e * p ^ 7) ^ 7 := by
      refine le_of_mul_le_mul_left ?_ hpos
      calc f670928 D w u ^ 6 * (X ^ 8) ^ 7 = f670928 D w u ^ 6 * (X ^ 7) ^ 8 := by rw [← pow_mul, ← pow_mul]
        _ ≤ (f670928 D w u * p ^ 7) ^ 7 := hz
        _ = f670928 D w u ^ 6 * (f670928 D w u * (p ^ 7) ^ 7) := by
          rw [mul_pow, ← mul_assoc, ← pow_succ]
        _ ≤ f670928 D w u ^ 6 * (e ^ 7 * (p ^ 7) ^ 7) := mul_le_mul' le_rfl (mul_le_mul' hep le_rfl)
        _ = f670928 D w u ^ 6 * (e * p ^ 7) ^ 7 := by rw [mul_pow]
    exact le_of_pow_le_pow_left₀ (by norm_num) zero_le h1
  have h_loc_17769 : ∀ i, w (u i) = w (u 3) := log_height_le_of_size_bound
  have h_loc_9143 := quadratic_estimate_of_equal_values D w δ q u hu hδ hq h_loc_17769 hN.2.2 hrp hpe hp0 h_le_1033
  have h_loc_6260 : exists_fixed_tripotent_of_idempotent w u (valuation_test_element D δ q u / u 0) = ((e * p) ^ 7) ^ 7 := by
    rw [scaled_height_div_first w u _ eva_108 log_height_le_of_size_bound, h_loc_9143]
  rw [h_loc_6260, hR, hnn]
  refine pow_le_pow_left₀ zero_le ?_ 7
  rw [mul_pow]
  exact mul_le_mul' hep le_rfl

theorem generic_relations_reindex {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : Com_101 D u) (σ : Equiv.Perm (Fin 4)) : Com_101 D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne := fun i => hu.ne (σ i)
  off := fun i j h => hu.off (σ i) (σ j) (σ.injective.ne h)
  mat_109 := by
    obtain ⟨i, j, h⟩ := hu.mat_109
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem height_reindex_1 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : n746359 w (u ∘ σ) = n746359 w u := by
  unfold n746359
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun i _ => ?_)
  · exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem pair_weight_comp_equiv {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp; rw [height_reindex_1]; rfl

theorem wronskian_norm_reindex {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    f670928 D w (u ∘ σ) = f670928 D w u := by
  unfold f670928
  refine le_antisymm (Finset.sup_le fun c _ => ?_) (Finset.sup_le fun c _ => ?_)
  · rw [pair_weight_comp_equiv]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [pair_weight_comp_equiv] using this

theorem local_comparison_equal_values (hA : NaturalScalarFamilyCondition) (hS : valuation_extension_hypothesis) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : Com_101 D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : WeightedFiberEstimate 2 w δ) (hq : QuadraticValuationEstimates w δ q) (hL : wit_100 D w δ q u)
    (hnn : o153732 D w u < f670928 D w u)
    (hN : SquareCornerBounds D w u) (h13 : w (u 1) = w (u 3)) (hR : arithmetic_compatibility_of_three_comparisons D w δ u = (f670928 D w u * o153732 D w u) ^ 7) :
    False := by
  have h_loc_1176 := hS K F D u hu w δ q h2 hδ hq
  have hlo_118 : arithmetic_compatibility_of_three_comparisons D w δ u ≠ 0 := h_loc_1176.1
  have int_109 : arithmetic_compatibility_of_three_comparisons D w δ u = strict_valuation_product_bounds D w δ u := h_loc_1176.2.2 hnn
  by_cases hrp : w (exists_integral_adjoint_separator D (u 2 / u 3)) ≤ w (exists_integral_adjoint_separator D (u 0 / u 1))
  · have twisted_real_part_cosine_bound := quadratic_corner_estimate D w δ q u hu hδ hq hN h13 hrp int_109 hR hlo_118
    have hei_109 := hL (Equiv.refl _) (valuation_test_element D δ q u / u 0)
      (Or.inl ⟨by simpa using hN, by simp⟩)
    simp only [Equiv.coe_refl, Function.comp_id] at hei_109
    exact absurd twisted_real_part_cosine_bound (not_le.2 hei_109)
  · set σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3 with hσ
    have h_le_6533 : σ 0 = 2 := by decide
    have hσ1 : σ 1 = 3 := by decide
    have hσ2 : σ 2 = 0 := by decide
    have h_mem_1640 : σ 3 = 1 := by decide
    have height_cons_one_le_sum : (u ∘ σ) 0 = u 2 := by simp [h_le_6533]
    have hv1 : (u ∘ σ) 1 = u 3 := by simp [hσ1]
    have polynomial_span_condition_holds : (u ∘ σ) 2 = u 0 := by simp [hσ2]
    have h_le_6051 : (u ∘ σ) 3 = u 1 := by simp [h_mem_1640]
    have hvs : Com_101 D (u ∘ σ) := generic_relations_reindex hu σ
    have h_loc_24510 := hS K F D (u ∘ σ) hvs w δ q h2 hδ hq
    have h_loc_16840 : arithmetic_compatibility_of_three_comparisons D w δ (u ∘ σ) = arithmetic_compatibility_of_three_comparisons D w δ u := h_loc_1176.2.1 σ
    have h_loc_20734 : f670928 D w (u ∘ σ) = f670928 D w u := wronskian_norm_reindex D w u σ
    have h_le_1886 : o153732 D w (u ∘ σ) = o153732 D w u := by
      unfold o153732; rw [pair_weight_comp_equiv, pair_weight_comp_equiv, h_le_6533, hσ1, hσ2, h_mem_1640]
      exact max_comm _ _
    have h_loc_20595 : u 0 + u 1 = -(u 2 + u 3) := by
      have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
      linear_combination hsum
    have hbw : w (u 2 + u 3) = w (u 0 + u 1) := by rw [h_loc_20595, Valuation.map_neg]
    have h_loc_15339 : SquareCornerBounds D w (u ∘ σ) := by
      refine ⟨by rw [h_loc_20734, h_le_1886]; exact hnn, ?_, ?_⟩
      · rw [height_cons_one_le_sum, hv1, hbw]; exact h13 ▸ hN.2.1
      · rw [height_cons_one_le_sum, hv1, h_le_6051, hbw]; exact hN.2.1
    have h_loc_6174 : w ((u ∘ σ) 1) = w ((u ∘ σ) 3) := by rw [hv1, h_le_6051]; exact h13.symm
    have h_le_6193 : w (exists_integral_adjoint_separator D ((u ∘ σ) 2 / (u ∘ σ) 3)) ≤ w (exists_integral_adjoint_separator D ((u ∘ σ) 0 / (u ∘ σ) 1)) := by
      rw [height_cons_one_le_sum, hv1, polynomial_span_condition_holds, h_le_6051]; exact (not_le.1 hrp).le
    have twisted_real_part_cosine_bound := quadratic_corner_estimate D w δ q (u ∘ σ) hvs hδ hq h_loc_15339 h_loc_6174 h_le_6193
      (h_loc_24510.2.2 (by rw [h_loc_20734, h_le_1886]; exact hnn)) (by rw [h_loc_16840, hR, h_loc_20734, h_le_1886]) (h_loc_16840 ▸ hlo_118)
    have hei_109 := hL σ (valuation_test_element D δ q (u ∘ σ) / (u ∘ σ) 0) (Or.inl ⟨h_loc_15339, rfl⟩)
    rw [h_loc_16840] at twisted_real_part_cosine_bound
    exact absurd twisted_real_part_cosine_bound (not_le.2 hei_109)

theorem order_div_of_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : exists_integral_adjoint_separator D (x / y) = exists_integral_adjoint_separator D x - exists_integral_adjoint_separator D y := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem log_deriv_apply_neg {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) : exists_integral_adjoint_separator D (-x) = exists_integral_adjoint_separator D x := by
  unfold exists_integral_adjoint_separator
  rw [map_neg, neg_div_neg_eq]

theorem factor_log_deriv_formula {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) {g h : F} (hg : g ≠ 0) (hk : h ≠ 0) :
    sec_103 D δ g h = (δ g / g * exists_integral_adjoint_separator D h - δ h / h * exists_integral_adjoint_separator D g) / 2 := by
  unfold sec_103 symbol exists_integral_adjoint_separator
  field_simp

theorem weighted_map_zero_1 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} (hδ : WeightedFiberEstimate 2 w δ) :
    δ 0 = 0 := by
  have h := hδ.mul 0 0
  simp only [mul_zero, map_zero, zero_mul, sub_zero] at h
  exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)

theorem weighted_map_one_le {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} (hδ : WeightedFiberEstimate 2 w δ) :
    w (δ 1) ≤ w 2 := by
  have h := hδ.mul 1 1
  simp only [mul_one, one_mul, map_one] at h
  rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at h

theorem valuation_half_sum_le_max {F : Type} [Field F] {w : Valuation F Γ} (h_loc_7101 : (2 : F) ≠ 0)
    {e1 e2 def_101 ist_100 : F} (h1 : w e1 ≤ w 2) (h2 : w e2 ≤ w 2) :
    w ((e1 * def_101 + e2 * ist_100) / 2) ≤ max (w def_101) (w ist_100) := by
  have exists_norm_reduction : 0 < w 2 := (Valuation.pos_iff w).2 h_loc_7101
  rw [map_div₀, div_le_iff₀ exists_norm_reduction]
  refine le_trans (Valuation.map_add w _ _) (max_le ?_ ?_)
  · rw [map_mul, mul_comm]
    exact mul_le_mul' (le_max_left _ _) h1
  · rw [map_mul, mul_comm]
    exact mul_le_mul' (le_max_right _ _) h2

theorem symbol_neg_neg_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : WeightedFiberEstimate 2 w δ) (h_loc_7101 : (2 : F) ≠ 0) {x y : F}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    w (sec_103 D δ (-x) (-y) - sec_103 D δ x y) ≤ max (w (exists_integral_adjoint_separator D x)) (w (exists_integral_adjoint_separator D y)) := by
  have e : sec_103 D δ (-x) (-y) - sec_103 D δ x y =
      ((δ (-y) + δ y) / y * exists_integral_adjoint_separator D x + (-(δ (-x) + δ x) / x) * exists_integral_adjoint_separator D y) / 2 := by
    rw [factor_log_deriv_formula D δ (neg_ne_zero.2 hx) (neg_ne_zero.2 hy), factor_log_deriv_formula D δ hx hy,
      log_deriv_apply_neg, log_deriv_apply_neg]
    field_simp
    ring
  have hn : ∀ z : F, z ≠ 0 → w ((δ (-z) + δ z) / z) ≤ w 2 := by
    intro z hz
    have h := hδ.add z (-z)
    rw [add_neg_cancel, weighted_map_zero_1 hδ, Valuation.map_neg, max_self] at h
    rw [show (0 : F) - δ z - δ (-z) = -(δ (-z) + δ z) by ring, Valuation.map_neg] at h
    have hz' : 0 < w z := (Valuation.pos_iff w).2 hz
    rw [map_div₀, div_le_iff₀ hz']
    exact h
  rw [e]
  refine valuation_half_sum_le_max h_loc_7101 (hn y hy) ?_
  rw [neg_div, Valuation.map_neg]
  exact hn x hx

theorem symbol_div_inv_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : WeightedFiberEstimate 2 w δ) (h_loc_7101 : (2 : F) ≠ 0) {A B : F}
    (hA : A ≠ 0) (hB : B ≠ 0) :
    w (sec_103 D δ (1 / A) (B / A) + sec_103 D δ A B) ≤ max (w (exists_integral_adjoint_separator D (B / A))) (w (exists_integral_adjoint_separator D A)) := by
  have hBA : B / A ≠ 0 := div_ne_zero hB hA
  have e : sec_103 D δ (1 / A) (B / A) + sec_103 D δ A B =
      ((A * δ (1 / A) + δ A / A) * exists_integral_adjoint_separator D (B / A) +
        (δ (B / A) / (B / A) + δ A / A - δ B / B) * exists_integral_adjoint_separator D A) / 2 := by
    rw [factor_log_deriv_formula D δ (one_div_ne_zero hA) hBA, factor_log_deriv_formula D δ hA hB,
      order_div_of_ne_zero D one_ne_zero hA, order_div_of_ne_zero D hB hA]
    have h1 : exists_integral_adjoint_separator D (1 : F) = 0 := by unfold exists_integral_adjoint_separator; simp
    rw [h1]
    field_simp
    ring
  rw [e]
  have h_lt_62 : 0 < w A := (Valuation.pos_iff w).2 hA
  have hwB : 0 < w B := (Valuation.pos_iff w).2 hB
  refine valuation_half_sum_le_max h_loc_7101 ?_ ?_
  · have h := hδ.mul A (1 / A)
    rw [mul_one_div_cancel hA, map_div₀, map_one, mul_one_div_cancel h_lt_62.ne', mul_one] at h
    have e2 : A * δ (1 / A) + δ A / A = δ 1 - (δ 1 - A * δ (1 / A) - 1 / A * δ A) := by ring
    rw [e2]
    refine le_trans (Valuation.map_sub w _ _) (max_le (weighted_map_one_le hδ) h)
  · have h := hδ.mul (B / A) A
    rw [div_mul_cancel₀ B hA, map_div₀, div_mul_cancel₀ _ h_lt_62.ne'] at h
    have e2 : δ (B / A) / (B / A) + δ A / A - δ B / B =
        -((δ B - B / A * δ A - A * δ (B / A)) / B) := by
      field_simp
      ring
    rw [e2, Valuation.map_neg, map_div₀, div_le_iff₀ hwB]
    exact h

theorem gram_form_value_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ q : F → F} (hq : QuadraticValuationEstimates w δ q) {g h : F} (hg : g ≠ 0) (hk : h ≠ 0) :
    w (gram_form_eq_quadratic_of_sum D δ q g h) ≤ max (w (sec_103 D δ g h)) (max (w (exists_integral_adjoint_separator D g)) (w (exists_integral_adjoint_separator D h))) ^ 2 := by
  set m := max (w (sec_103 D δ g h)) (max (w (exists_integral_adjoint_separator D g)) (w (exists_integral_adjoint_separator D h)))
  have hj : w (sec_103 D δ g h) ≤ m := le_max_left _ _
  have hg' : w (exists_integral_adjoint_separator D g) ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hh' : w (exists_integral_adjoint_separator D h) ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  have tangent_size_one_of_height_axioms : ∀ z : F, z ≠ 0 → w (q z / z ^ 2) ≤ 1 := by
    intro z hz
    have hz2 : 0 < w z ^ 2 := pow_pos ((Valuation.pos_iff w).2 hz) 2
    rw [map_div₀, map_pow, div_le_iff₀ hz2, one_mul]
    exact hq.bound z
  unfold gram_form_eq_quadratic_of_sum
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
  · rw [map_pow]; exact pow_le_pow_left₀ zero_le hj 2
  · rw [map_mul, map_pow, ← one_mul (m ^ 2)]
    exact mul_le_mul' (tangent_size_one_of_height_axioms g hg) (pow_le_pow_left₀ zero_le hh' 2)
  · rw [map_mul, map_pow, ← one_mul (m ^ 2)]
    exact mul_le_mul' (tangent_size_one_of_height_axioms h hk) (pow_le_pow_left₀ zero_le hg' 2)
  · rw [map_mul, pow_two]; exact mul_le_mul' hg' hh'

theorem quadratic_operator_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (eva_108 : ∀ i, v i ≠ 0) (h_loc_7101 : (2 : F) ≠ 0)
    (hδ : WeightedFiberEstimate 2 w δ) (hq : QuadraticValuationEstimates w δ q) (a s X : Γ) (ha : 0 < a) (h_loc_13632 : w (v 2) = a)
    (h3a : w (v 3) = a) (h0 : w (v 0) ≤ s * a) (h1 : w (v 1) ≤ s * a) (hs : s < 1) (hX : 0 < X)
    (hK : (w (v 0) * w (v 1) * w (sec_103 D δ (v 1 / v 3) (v 0 / v 3)) ^ 7 / a ^ 2) ^ 2 ≤ X)
    (h_le_2917 : (s * (w (v 0) * a * w (exists_integral_adjoint_separator D (v 0 / v 3)) ^ 7 / a ^ 2)) ^ 2 ≤ X)
    (h_lt_844 : (s * (w (v 1) * a * w (exists_integral_adjoint_separator D (v 1 / v 3)) ^ 7 / a ^ 2)) ^ 2 ≤ X)
    (hP : X ≤ (w (v 1) * a * w (exists_integral_adjoint_separator D (v 1 / v 3)) ^ 7 / a ^ 2) *
      (w (v 0) * w (v 1) * w (exists_integral_adjoint_separator D (v 0 / v 1)) ^ 7 / a ^ 2))
    (h23 : w (exists_integral_adjoint_separator D (v 2 / v 3)) < w (exists_integral_adjoint_separator D (v 0 / v 1))) :
    X ^ 7 ≤ exists_fixed_tripotent_of_idempotent w v (v 0 * transfer_derivation_bounds D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2 +
      exists_integral_adjoint_separator D (v 1 / v 3) * recursive_weight_bound D v / v 2) := by
  have hx0 : 0 < w (v 0) := (Valuation.pos_iff w).2 (eva_108 0)
  have hx1 : 0 < w (v 1) := (Valuation.pos_iff w).2 (eva_108 1)
  have h_le_6051 : v 3 ≠ 0 := eva_108 3
  set x0 := w (v 0) with h_arg_1791
  set x1 := w (v 1) with h_mem_1148
  set first_threshold_lower_bound := w (exists_integral_adjoint_separator D (v 1 / v 3)) with h_arg_5895
  set h_ne_zero_217 := w (exists_integral_adjoint_separator D (v 0 / v 1)) with h_arg_13238
  set h_loc_13107 := w (exists_integral_adjoint_separator D (v 0 / v 3)) with h_arg_7436
  set eval_to_adjoin := w (sec_103 D δ (v 1 / v 3) (v 0 / v 3)) with h_loc_10649
  set DedekindArithmetic_1 := x1 * a * first_threshold_lower_bound ^ 7 / a ^ 2 with h_arg_10124
  set h_le_1856 := x0 * x1 * h_ne_zero_217 ^ 7 / a ^ 2 with h_arg_7031
  have h_lt_117 : 0 < DedekindArithmetic_1 * h_le_1856 := lt_of_lt_of_le hX hP
  have h_le_4704 : 0 < first_threshold_lower_bound := by
    refine zero_lt_iff.2 fun h => (left_ne_zero_of_mul h_lt_117.ne') ?_
    rw [h_arg_10124, h]; simp
  have h_loc_20108 : 0 < h_ne_zero_217 := by
    refine zero_lt_iff.2 fun h => (right_ne_zero_of_mul h_lt_117.ne') ?_
    rw [h_arg_7031, h]; simp
  set c := x0 * x1 ^ 2 * a ^ 4 with hcd
  have hΦ : c * (first_threshold_lower_bound * h_ne_zero_217 / a) ^ 7 = DedekindArithmetic_1 * h_le_1856 := by
    rw [hcd, h_arg_10124, h_arg_7031]
    field_simp
  have key : ∀ y : Γ, c * y ^ 7 < X → y < first_threshold_lower_bound * h_ne_zero_217 / a := by
    intro y hy
    by_contra hc
    push Not at hc
    have := mul_le_mul' (le_refl c) (pow_le_pow_left₀ zero_le hc 7)
    rw [hΦ] at this
    exact absurd (lt_of_lt_of_le hy (hP.trans this)) (lt_irrefl _)
  have hxa : x0 / a ≤ s := (div_le_iff₀ ha).2 h0
  have h_le_6105 : x1 / a ≤ s := (div_le_iff₀ ha).2 h1
  have h_lt_1280 : s ^ 6 * X < X := mul_lt_of_lt_one_left hX (pow_lt_one₀ zero_le hs (by norm_num))
  set exi_136 := exists_integral_adjoint_separator D (v 1 / v 3) * exists_integral_adjoint_separator D (v 0 / v 1) / v 2 with h_le_6766
  have hmn : w exi_136 = first_threshold_lower_bound * h_ne_zero_217 / a := by
    rw [h_le_6766, map_div₀, map_mul, h_loc_13632]
  have hE : v 0 * transfer_derivation_bounds D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2 + exists_integral_adjoint_separator D (v 1 / v 3) * recursive_weight_bound D v / v 2 =
      exi_136 + (exists_integral_adjoint_separator D (v 1 / v 3) * exists_integral_adjoint_separator D (v 2 / v 3) / v 2 +
        v 0 * transfer_derivation_bounds D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2) := by
    rw [h_le_6766]; unfold recursive_weight_bound; ring
  have hr1 : w (exists_integral_adjoint_separator D (v 1 / v 3) * exists_integral_adjoint_separator D (v 2 / v 3) / v 2) < w exi_136 := by
    rw [hmn, map_div₀, map_mul, h_loc_13632]
    set h_le_3729 := w (exists_integral_adjoint_separator D (v 2 / v 3))
    show first_threshold_lower_bound * h_le_3729 / a < first_threshold_lower_bound * h_ne_zero_217 / a
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h23 h_le_4704) (inv_pos.2 ha)
  have h_loc_12741 : transfer_derivation_bounds D δ q (v ∘ Equiv.swap 0 2) = gram_form_eq_quadratic_of_sum D δ q (-(v 1 / v 3)) (-(v 0 / v 3)) := by
    unfold transfer_derivation_bounds
    simp [Function.comp, Equiv.swap_apply_of_ne_of_ne, neg_div]
  have hjn : w (sec_103 D δ (-(v 1 / v 3)) (-(v 0 / v 3))) ≤ max eval_to_adjoin (max first_threshold_lower_bound h_loc_13107) := by
    have e := symbol_neg_neg_bound D hδ h_loc_7101 (div_ne_zero (eva_108 1) h_le_6051) (div_ne_zero (eva_108 0) h_le_6051)
    rw [show sec_103 D δ (-(v 1 / v 3)) (-(v 0 / v 3)) = (sec_103 D δ (-(v 1 / v 3)) (-(v 0 / v 3)) -
      sec_103 D δ (v 1 / v 3) (v 0 / v 3)) + sec_103 D δ (v 1 / v 3) (v 0 / v 3) by ring]
    exact le_trans (Valuation.map_add w _ _)
      (max_le (le_trans e (le_max_right _ _)) (le_max_left _ _))
  have h_loc_13043 : w (transfer_derivation_bounds D δ q (v ∘ Equiv.swap 0 2)) ≤ max eval_to_adjoin (max first_threshold_lower_bound h_loc_13107) ^ 2 := by
    rw [h_loc_12741]
    refine le_trans (gram_form_value_le D hq (neg_ne_zero.2 (div_ne_zero (eva_108 1) h_le_6051))
      (neg_ne_zero.2 (div_ne_zero (eva_108 0) h_le_6051))) (pow_le_pow_left₀ zero_le ?_ 2)
    rw [log_deriv_apply_neg, log_deriv_apply_neg]
    exact max_le hjn
      (max_le (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _)))
  have h_loc_5629 : ∀ t : Γ, c * (x0 * t ^ 2 / a ^ 2) ^ 7 < X → x0 * t ^ 2 / a ^ 2 < w exi_136 := by
    intro t ht; rw [hmn]; exact key _ ht
  have hmax : x0 * max eval_to_adjoin (max first_threshold_lower_bound h_loc_13107) ^ 2 / a ^ 2 < w exi_136 := by
    rcases max_choice eval_to_adjoin (max first_threshold_lower_bound h_loc_13107) with hm | hm <;> rw [hm]
    · refine h_loc_5629 _ (lt_of_le_of_lt ?_ h_lt_1280)
      have e : c * (x0 * eval_to_adjoin ^ 2 / a ^ 2) ^ 7 = (x0 / a) ^ 6 * (x0 * x1 * eval_to_adjoin ^ 7 / a ^ 2) ^ 2 := by
        rw [hcd]; field_simp
      rw [e]
      exact mul_le_mul' (pow_le_pow_left₀ zero_le hxa 6) hK
    · rcases max_choice first_threshold_lower_bound h_loc_13107 with hm' | hm' <;> rw [hm'] <;>
        refine h_loc_5629 _ (lt_of_le_of_lt ?_ h_lt_1280)
      · have e : c * (x0 * first_threshold_lower_bound ^ 2 / a ^ 2) ^ 7 = (x0 / a) ^ 6 * ((x0 / a) * DedekindArithmetic_1) ^ 2 := by
          rw [hcd, h_arg_10124]; field_simp
        rw [e]
        refine mul_le_mul' (pow_le_pow_left₀ zero_le hxa 6) (le_trans ?_ h_lt_844)
        exact pow_le_pow_left₀ zero_le (mul_le_mul' hxa le_rfl) 2
      · have e : c * (x0 * h_loc_13107 ^ 2 / a ^ 2) ^ 7 =
            (x0 / a) ^ 6 * ((x1 / a) * (x0 * a * h_loc_13107 ^ 7 / a ^ 2)) ^ 2 := by
          rw [hcd]; field_simp
        rw [e]
        refine mul_le_mul' (pow_le_pow_left₀ zero_le hxa 6) (le_trans ?_ h_le_2917)
        exact pow_le_pow_left₀ zero_le (mul_le_mul' h_le_6105 le_rfl) 2
  have rea_104 : w (v 0 * transfer_derivation_bounds D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2) < w exi_136 := by
    refine lt_of_le_of_lt ?_ hmax
    rw [map_div₀, map_mul, map_pow, h_loc_13632, div_le_iff₀ (pow_pos ha 2),
      div_mul_cancel₀ _ (pow_pos ha 2).ne']
    exact mul_le_mul' le_rfl h_loc_13043
  have hw : w (v 0 * transfer_derivation_bounds D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2 + exists_integral_adjoint_separator D (v 1 / v 3) * recursive_weight_bound D v / v 2) =
      w exi_136 := by
    rw [hE]
    exact Valuation.map_add_eq_of_lt_left w (Valuation.map_add_lt w hr1 rea_104)
  unfold exists_fixed_tripotent_of_idempotent
  refine pow_le_pow_left₀ zero_le (le_trans hP (le_of_eq ?_)) 7
  rw [map_div₀, map_mul, map_pow, map_pow, hw, hmn, Fin.prod_univ_four, map_mul, map_mul, map_mul,
    h_loc_13632, h3a, ← hΦ, hcd]
  field_simp
  rfl

theorem le_of_seventh_pow_le_2 {x y : Γ} (h : x ^ 7 ≤ y ^ 7) : x ≤ y :=
  le_of_not_gt fun hc => absurd h (not_le.2 (pow_lt_pow_left₀ hc zero_le (by norm_num)))

theorem tuple_norm_eq_of_attained {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (a : Γ)
    (hle : ∀ i, w (v i) ≤ a) (k : Fin 4) (hk : w (v k) = a) : n746359 w v = a :=
  le_antisymm (Finset.sup_le fun i _ => hle i)
    (hk ▸ Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ k))

theorem symbol_skew {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : sec_103 D δ g h = -sec_103 D δ h g := by
  unfold sec_103 symbol
  rw [mul_comm h g]
  ring

theorem pp_self {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) (hi : u i ≠ 0) : pp D w u i i = 0 := by
  unfold pp exists_integral_adjoint_separator
  rw [div_self hi]
  simp

theorem pp_comm_1 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) (hi : u i ≠ 0) (hj : u j ≠ 0) :
    pp D w u j i = pp D w u i j := by
  unfold pp
  have e : exists_integral_adjoint_separator D (u j / u i) = -exists_integral_adjoint_separator D (u i / u j) := by
    rw [order_div_of_ne_zero D hj hi, order_div_of_ne_zero D hi hj]; ring
  rw [e, neg_pow, show ((-1 : F) ^ 7) = -1 by norm_num, neg_one_mul, mul_neg, Valuation.map_neg,
    mul_comm (u j) (u i)]

theorem tuple_norm_of_last_pair {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (eva_108 : ∀ i, u i ≠ 0) (a : Γ) (hA : n746359 w u = a)
    (h_loc_13632 : w (u 2) = a) (h3a : w (u 3) = a) (k : Fin 4) (hk : w (u k) ≤ a) :
    pp D w u k 2 ≤ max (pp D w u k 3) (pp D w u 2 3) := by
  have e : exists_integral_adjoint_separator D (u k / u 2) = exists_integral_adjoint_separator D (u k / u 3) - exists_integral_adjoint_separator D (u 2 / u 3) := by
    rw [order_div_of_ne_zero D (eva_108 k) (eva_108 2), order_div_of_ne_zero D (eva_108 k) (eva_108 3),
      order_div_of_ne_zero D (eva_108 2) (eva_108 3)]; ring
  have hb : w (exists_integral_adjoint_separator D (u k / u 2)) ≤ max (w (exists_integral_adjoint_separator D (u k / u 3))) (w (exists_integral_adjoint_separator D (u 2 / u 3))) := by
    rw [e]; exact Valuation.map_sub w _ _
  unfold pp
  simp only [map_mul, map_pow, hA, h_loc_13632, h3a]
  rcases le_max_iff.1 hb with h | h
  · exact le_max_of_le_left (div_le_div_of_nonneg_right
      (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)) zero_le)
  · exact le_max_of_le_right (div_le_div_of_nonneg_right
      (mul_le_mul' (mul_le_mul' hk le_rfl) (pow_le_pow_left₀ zero_le h 7)) zero_le)

theorem weighted_log_deriv_ratio_eq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (eva_108 : ∀ i, u i ≠ 0) (hsum : u 0 + u 1 + u 2 + u 3 = 0) :
    u 2 * exists_integral_adjoint_separator D (u 2 / u 3) = -((u 0 + u 1) * exists_integral_adjoint_separator D (u 1 / u 3)) - u 0 * exists_integral_adjoint_separator D (u 0 / u 1) ∧
    u 2 * exists_integral_adjoint_separator D (u 2 / u 3) = -((u 0 + u 1) * exists_integral_adjoint_separator D (u 0 / u 3)) + u 1 * exists_integral_adjoint_separator D (u 0 / u 1) := by
  have hl : ∀ i, u i * exists_integral_adjoint_separator D (u i) = D (u i) := fun i => by unfold exists_integral_adjoint_separator; field_simp [eva_108 i]
  have hD : u 0 * exists_integral_adjoint_separator D (u 0) + u 1 * exists_integral_adjoint_separator D (u 1) + u 2 * exists_integral_adjoint_separator D (u 2) + u 3 * exists_integral_adjoint_separator D (u 3) = 0 := by
    rw [hl, hl, hl, hl, ← map_add, ← map_add, ← map_add, hsum, map_zero]
  rw [order_div_of_ne_zero D (eva_108 2) (eva_108 3), order_div_of_ne_zero D (eva_108 1) (eva_108 3),
    order_div_of_ne_zero D (eva_108 0) (eva_108 1), order_div_of_ne_zero D (eva_108 0) (eva_108 3)]
  constructor <;> linear_combination hD - exists_integral_adjoint_separator D (u 3) * hsum

theorem scaled_max_bound {a s E N prime_value_eq_inv h_le_8510 hermitian_pairing_eq_twice_norm_sq xj h_arg_1788 h_ne_zero_217 h_le_3729 : Γ} (ha : 0 < a) (hs0 : 0 < s)
    (hs : s < 1) (hE : 0 < E) (hxi : hermitian_pairing_eq_twice_norm_sq = s * a) (hxj : xj ≤ hermitian_pairing_eq_twice_norm_sq)
    (h : a * h_le_3729 ≤ max (hermitian_pairing_eq_twice_norm_sq * h_arg_1788) (xj * h_ne_zero_217)) (hpi : hermitian_pairing_eq_twice_norm_sq * a * h_arg_1788 ^ 7 / a ^ 2 ≤ E)
    (h_lt_370 : prime_value_eq_inv = hermitian_pairing_eq_twice_norm_sq * xj * h_ne_zero_217 ^ 7 / a ^ 2) (h_loc_6044 : h_le_8510 = h_le_3729 ^ 7) (hN : N = max prime_value_eq_inv h_le_8510)
    (hsN : s ^ 2 * E ≤ N) : h_le_8510 ≤ prime_value_eq_inv := by
  have h_le_5614 : 0 < a ^ 7 := pow_pos ha 7
  rcases le_max_iff.1 h with h1 | h1
  · by_contra hc
    push Not at hc
    have h_lt_359 : N = h_le_8510 := by rw [hN]; exact max_eq_right hc.le
    have e : (hermitian_pairing_eq_twice_norm_sq * h_arg_1788) ^ 7 = a ^ 7 * (s ^ 6 * (hermitian_pairing_eq_twice_norm_sq * a * h_arg_1788 ^ 7 / a ^ 2)) := by
      rw [hxi]; field_simp
    have h7 : a ^ 7 * h_le_8510 ≤ a ^ 7 * (s ^ 6 * E) := by
      rw [h_loc_6044, ← mul_pow]
      calc (a * h_le_3729) ^ 7 ≤ (hermitian_pairing_eq_twice_norm_sq * h_arg_1788) ^ 7 := pow_le_pow_left₀ zero_le h1 7
        _ = a ^ 7 * (s ^ 6 * (hermitian_pairing_eq_twice_norm_sq * a * h_arg_1788 ^ 7 / a ^ 2)) := e
        _ ≤ a ^ 7 * (s ^ 6 * E) := mul_le_mul' le_rfl (mul_le_mul' le_rfl hpi)
    have h_loc_9582 := (mul_le_mul_iff_of_pos_left h_le_5614).1 h7
    have hlt : s ^ 6 * E < s ^ 2 * E := by
      rw [show s ^ 6 * E = s ^ 4 * (s ^ 2 * E) by rw [← mul_assoc, ← pow_add]]
      exact mul_lt_of_lt_one_left (mul_pos (pow_pos hs0 2) hE)
        (pow_lt_one₀ zero_le hs (by norm_num))
    exact absurd ((hsN.trans (le_of_eq h_lt_359)).trans h_loc_9582) (not_le.2 hlt)
  · have hia : hermitian_pairing_eq_twice_norm_sq ≤ a := by rw [hxi]; exact mul_le_of_le_one_left zero_le hs.le
    have h7 : a ^ 7 * h_le_8510 ≤ a ^ 7 * prime_value_eq_inv := by
      rw [h_loc_6044, ← mul_pow]
      calc (a * h_le_3729) ^ 7 ≤ (xj * h_ne_zero_217) ^ 7 := pow_le_pow_left₀ zero_le h1 7
        _ = xj ^ 5 * (xj * (xj    * h_ne_zero_217 ^ 7)) := by field_simp
        _ ≤ a ^ 5 * (hermitian_pairing_eq_twice_norm_sq * (xj * h_ne_zero_217 ^ 7)) :=
          mul_le_mul' (pow_le_pow_left₀ zero_le (hxj.trans hia) 5) (mul_le_mul' hxj le_rfl)
        _ = a ^ 7 * prime_value_eq_inv := by rw [h_lt_370]; field_simp
    exact (mul_le_mul_iff_of_pos_left h_le_5614).1 h7

theorem pair_sum_max_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (M a : Γ)
    (h0 : w (u 0) ≤ M) (h1 : w (u 1) ≤ M) (h_lt_686 : M < a) (h2 : w (u 2) = a) (h3 : w (u 3) = a)
    (hei_103 : w (u 0 + u 1) = M) (h23 : w (u 2 + u 3) = M) (i j k : Fin 4) (hij : i ≠ j)
    (hki : k ≠ i) (hkj : k ≠ j) : ¬ (w (u i + u j) < w (u j) ∧ w (u i + u j) < w (u k)) := by
  have m : ∀ p r, w (u p) < a → w (u r) = a → w (u p + u r) = a ∧ w (u r + u p) = a :=
    fun p r hp hr => ⟨(Valuation.map_add_eq_of_lt_right w (hr ▸ hp)).trans hr,
      (Valuation.map_add_eq_of_lt_left w (hr ▸ hp)).trans hr⟩
  have hlo_156 : w (u 1 + u 0) = M := by rw [add_comm]; exact hei_103
  have h32 : w (u 3 + u 2) = M := by rw [add_comm]; exact h23
  obtain ⟨h_ne_143, h_le_6587⟩ := m 0 2 (lt_of_le_of_lt h0 h_lt_686) h2
  obtain ⟨h_loc_5483, h_le_6153⟩ := m 0 3 (lt_of_le_of_lt h0 h_lt_686) h3
  obtain ⟨h12, h21⟩ := m 1 2 (lt_of_le_of_lt h1 h_lt_686) h2
  obtain ⟨h13, h31⟩ := m 1 3 (lt_of_le_of_lt h1 h_lt_686) h3
  rintro ⟨hA, hB⟩
  have hc : ∀ n : Fin 4, n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by decide
  rcases hc i with rfl | rfl | rfl | rfl <;> rcases hc j with rfl | rfl | rfl | rfl <;>
    rcases hc k with rfl | rfl | rfl | rfl <;>
    first | exact hij rfl | exact hki rfl | exact hkj rfl | order

theorem generic_fiber_quadratic_bound (hA : NaturalScalarFamilyCondition) (hS : valuation_extension_hypothesis) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : Com_101 D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : WeightedFiberEstimate 2 w δ) (hq : QuadraticValuationEstimates w δ q) (hL : wit_100 D w δ q u)
    (hnn : o153732 D w u < f670928 D w u)
    (hN : ¬ SquareCornerBounds D w u) (hV : max (w (u 0)) (w (u 1)) < n746359 w u)
    (hbe : w (u 0 + u 1) = scaled_from_cols_weight_le w u * n746359 w u) (aev_102 : scaled_from_cols_weight_le w u < 1) (hR : arithmetic_compatibility_of_three_comparisons D w δ u = (f670928 D w u * o153732 D w u) ^ 7) :
    False := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_loc_7101 : (2 : F) ≠ 0 := two_ne_zero
  have eva_108 := hu.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hpos : ∀ i, 0 < w (u i) := fun i => (Valuation.pos_iff w).2 (eva_108 i)
  obtain ⟨a, eventually_det_norm_controls_sum⟩ : ∃ a, n746359 w u = a := ⟨_, rfl⟩
  rw [eventually_det_norm_controls_sum] at hV hbe
  have h_lt_1153 : w (u 0) < a := lt_of_le_of_lt (le_max_left _ _) hV
  have h_le_4977 : w (u 1) < a := lt_of_le_of_lt (le_max_right _ _) hV
  have hle : ∀ i, w (u i) ≤ a := fun i =>
    eventually_det_norm_controls_sum ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hb : w (u 0 + u 1) < a := lt_of_le_of_lt (Valuation.map_add w _ _) hV
  have h_lt_1181 : w (u 2 + u 3) = w (u 0 + u 1) := by
    rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg]
  have h_le_2175 : w (u 2 + u 3) < a := h_lt_1181 ▸ hb
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  have hk' : w (u k) = a := hk.symm.trans eventually_det_norm_controls_sum
  have hlo_110 : ∀ n : Fin 4, n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by decide
  have h23 : w (u 2) = a ∧ w (u 3) = a := by
    rcases hlo_110 k with rfl | rfl | rfl | rfl
    · exact absurd hk' h_lt_1153.ne
    · exact absurd hk' h_le_4977.ne
    · refine ⟨hk', ?_⟩
      rw [show u 3 = (u 2 + u 3) + -u 2 by ring, Valuation.map_add_eq_of_lt_right w
        (by rwa [Valuation.map_neg, hk']), Valuation.map_neg, hk']
    · refine ⟨?_, hk'⟩
      rw [show u 2 = (u 2 + u 3) + -u 3 by ring, Valuation.map_add_eq_of_lt_right w
        (by rwa [Valuation.map_neg, hk']), Valuation.map_neg, hk']
  obtain ⟨h_loc_13632, h3a⟩ := h23
  have ha : 0 < a := h_loc_13632 ▸ hpos 2
  have hsa : scaled_from_cols_weight_le w u * a = max (w (u 0)) (w (u 1)) := by
    unfold scaled_from_cols_weight_le
    rw [eventually_det_norm_controls_sum, div_mul_cancel₀ _ ha.ne', h_loc_13632, h3a, max_self]
    exact min_eq_left hV.le
  set s := scaled_from_cols_weight_le w u with module_condition_of_valuation_and_aut
  have h_le_4394 : w (u 0) ≤ s * a := hsa ▸ le_max_left _ _
  have h_le_5290 : w (u 1) ≤ s * a := hsa ▸ le_max_right _ _
  have hs0 : 0 < s := by
    refine zero_lt_iff.2 fun h => ?_
    rw [h, zero_mul] at hsa
    exact (lt_of_lt_of_le (hpos 0) (le_max_left _ _)).ne hsa
  have h_lt_686 : s * a < a := mul_lt_of_lt_one_left ha aev_102
  have h_loc_1176 := hS K F D u hu w δ q h2 hδ hq
  have int_109 : arithmetic_compatibility_of_three_comparisons D w δ u = strict_valuation_product_bounds D w δ u := h_loc_1176.2.2 hnn
  set E := f670928 D w u with h_le_3797
  set N := o153732 D w u with h_loc_1758
  set X := E * N with h_mem_1673
  have h_lt_565 : 0 < X := zero_lt_iff.2 fun h => h_loc_1176.1 (by rw [hR, h]; simp)
  have hE : 0 < E := lt_of_le_of_lt zero_le hnn
  have mem_base_of_mem_dvr_localizations : (s * E) ^ 2 ≤ X := by
    have h1 : ((w (u 0 + u 1) / n746359 w u) ^ 7 * E ^ 2 / s ^ 5) ^ 7 ≤ arithmetic_compatibility_of_three_comparisons D w δ u := by
      rw [int_109]; unfold strict_valuation_product_bounds; exact le_max_of_le_left (le_max_right _ _)
    have e : ((w (u 0 + u 1) / n746359 w u) ^ 7 * E ^ 2 / s ^ 5) ^ 7 = ((s * E) ^ 2) ^ 7 := by
      rw [hbe, eventually_det_norm_controls_sum]
      field_simp
    rw [e, hR] at h1
    exact le_of_seventh_pow_le_2 h1
  have hjs : valuation_threshold_1 D w δ u ^ 2 ≤ X := by
    have h1 : valuation_threshold_1 D w δ u ^ 14 ≤ arithmetic_compatibility_of_three_comparisons D w δ u := by
      rw [int_109]; unfold strict_valuation_product_bounds; exact le_max_of_le_right (le_max_right _ _)
    rw [show valuation_threshold_1 D w δ u ^ 14 = (valuation_threshold_1 D w δ u ^ 2) ^ 7 by rw [← pow_mul], hR] at h1
    exact le_of_seventh_pow_le_2 h1
  have hpp : ∀ i j, pp D w u i j = w (u i) * w (u j) * w (exists_integral_adjoint_separator D (u i / u j)) ^ 7 / a ^ 2 := by
    intro i j; unfold pp; rw [map_mul, map_mul, map_pow, eventually_det_norm_controls_sum]
  have h_le_1213 : ∀ i j, pp D w u i j ≤ E := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have h_le_2536 : E ≤ max (pp D w u 0 3) (pp D w u 1 3) := by
    set coordinate_valuation_1 := max (max (pp D w u 0 1) (pp D w u 2 3)) (max (pp D w u 0 3) (pp D w u 1 3))
    have eq_zero_or_one_2 : pp D w u 0 1 ≤ coordinate_valuation_1 := le_max_of_le_left (le_max_left _ _)
    have h_loc_22253 : pp D w u 2 3 ≤ coordinate_valuation_1 := le_max_of_le_left (le_max_right _ _)
    have h_lt_924 : pp D w u 0 3 ≤ coordinate_valuation_1 := le_max_of_le_right (le_max_left _ _)
    have h_lt_1004 : pp D w u 1 3 ≤ coordinate_valuation_1 := le_max_of_le_right (le_max_right _ _)
    have h_lt_708 : pp D w u 0 2 ≤ coordinate_valuation_1 :=
      (tuple_norm_of_last_pair D w u eva_108 a eventually_det_norm_controls_sum h_loc_13632 h3a 0 (hle 0)).trans (max_le h_lt_924 h_loc_22253)
    have h_loc_22368 : pp D w u 1 2 ≤ coordinate_valuation_1 :=
      (tuple_norm_of_last_pair D w u eva_108 a eventually_det_norm_controls_sum h_loc_13632 h3a 1 (hle 1)).trans (max_le h_lt_1004 h_loc_22253)
    have hsy : ∀ i j, pp D w u j i = pp D w u i j := fun i j =>
      pp_comm_1 D w u i j (eva_108 i) (eva_108 j)
    have homogeneous_component_eq_self_1 : ∀ i, pp D w u i i ≤ coordinate_valuation_1 := fun i =>
      (pp_self D w u i (eva_108 i)).le.trans zero_le
    have h_loc_3017 : E ≤ coordinate_valuation_1 := by
      refine Finset.sup_le fun c _ => ?_
      rcases c with ⟨i, j⟩
      show pp D w u i j ≤ coordinate_valuation_1
      rcases hlo_110 i with rfl | rfl | rfl | rfl <;> rcases hlo_110 j with rfl | rfl | rfl | rfl <;>
        first
          | exact homogeneous_component_eq_self_1 _
          | exact eq_zero_or_one_2
          | exact h_loc_22253
          | exact h_lt_924
          | exact h_lt_1004
          | exact h_lt_708
          | exact h_loc_22368
          | exact (hsy _ _).trans_le eq_zero_or_one_2
          | exact (hsy _ _).trans_le h_loc_22253
          | exact (hsy _ _).trans_le h_lt_924
          | exact (hsy _ _).trans_le h_lt_1004
          | exact (hsy _ _).trans_le h_lt_708
          | exact (hsy _ _).trans_le h_loc_22368
    exact (le_max_iff.1 h_loc_3017).resolve_left (not_le.2 hnn)
  have hsN : s ^ 2 * E ≤ N := by
    refine (mul_le_mul_iff_of_pos_left hE).1 ?_
    rw [show E * (s ^ 2 * E) = (s * E) ^ 2 by rw [mul_pow, mul_comm, pow_two E, mul_assoc]]
    exact mem_base_of_mem_dvr_localizations
  have local_valuation_transfer_of_variable_family := weighted_log_deriv_ratio_eq D u eva_108 hsum
  have h_le_7713 : pp D w u 2 3 ≤ pp D w u 0 1 := by
    have h_loc_6044 : pp D w u 2 3 = w (exists_integral_adjoint_separator D (u 2 / u 3)) ^ 7 := by
      rw [hpp, h_loc_13632, h3a]; field_simp
    have h_loc_20288 : w (u 2 * exists_integral_adjoint_separator D (u 2 / u 3)) = a * w (exists_integral_adjoint_separator D (u 2 / u 3)) := by rw [map_mul, h_loc_13632]
    rcases le_total (w (u 0)) (w (u 1)) with hl | hl
    · have hxi : w (u 1) = s * a := by rw [hsa, max_eq_right hl]
      refine scaled_max_bound ha hs0 aev_102 hE  hxi hl ?_ ((hpp 1 3).symm.trans_le (h_le_1213 1 3) |>.trans_eq'
        (by rw [h3a])) (by rw [hpp, mul_comm (w (u 0))]) h_loc_6044 rfl hsN
      rw [← h_loc_20288, local_valuation_transfer_of_variable_family.1]
      refine le_trans (Valuation.map_sub w _ _) (max_le_max ?_ ?_)
      · rw [Valuation.map_neg, map_mul, hbe, hxi]
      · rw [map_mul]
    · have hxi : w (u 0) = s * a := by rw [hsa, max_eq_left hl]
      refine scaled_max_bound ha hs0 aev_102 hE  hxi hl ?_ ((hpp 0 3).symm.trans_le (h_le_1213 0 3) |>.trans_eq'
        (by rw [h3a])) (hpp 0 1) h_loc_6044 rfl hsN
      rw [← h_loc_20288, local_valuation_transfer_of_variable_family.2]
      refine le_trans (Valuation.map_add w _ _) (max_le_max ?_ ?_)
      · rw [Valuation.map_neg, map_mul, hbe, hxi]
      · rw [map_mul]
  have h_loc_18919 : N = pp D w u 0 1 := max_eq_left h_le_7713
  have h_lt_897 : 0 < pp D w u 0 1 := by
    rw [← h_loc_18919]; exact zero_lt_iff.2 fun h => h_lt_565.ne' (by rw [h_mem_1673, h, mul_zero])
  have h_lt_1016 : w (exists_integral_adjoint_separator D (u 2 / u 3)) < w (exists_integral_adjoint_separator D (u 0 / u 1)) := by
    have h_loc_6044 : pp D w u 2 3 = w (exists_integral_adjoint_separator D (u 2 / u 3)) ^ 7 := by rw [hpp, h_loc_13632, h3a]; field_simp
    have h_loc_20108 : 0 < w (exists_integral_adjoint_separator D (u 0 / u 1)) :=
      zero_lt_iff.2 fun h => h_lt_897.ne' (by rw [hpp, h]; simp)
    have h_loc_19128 : pp D w u 0 1 ≤ s ^ 2 * w (exists_integral_adjoint_separator D (u 0 / u 1)) ^ 7 := by
      have e : pp D w u 0 1 = (w (u 0) / a) * (w (u 1) / a) * w (exists_integral_adjoint_separator D (u 0 / u 1)) ^ 7 := by
        rw [hpp]; field_simp
      rw [e, pow_two]
      exact mul_le_mul' (mul_le_mul' ((div_le_iff₀ ha).2 h_le_4394) ((div_le_iff₀ ha).2 h_le_5290)) le_rfl
    refine lt_of_pow_lt_pow_left' 7 ?_
    rw [← h_loc_6044]
    exact lt_of_le_of_lt (h_le_7713.trans h_loc_19128)
      (mul_lt_of_lt_one_left (pow_pos h_loc_20108 7) (pow_lt_one₀ zero_le aev_102 (by norm_num)))
  have blo_104 := symbol_div_inv_bound D hδ h_loc_7101 (div_ne_zero (eva_108 1) (eva_108 3)) (div_ne_zero (eva_108 0) (eva_108 3))
  rw [one_div_div, div_div_div_cancel_right₀ (eva_108 3)] at blo_104
  have h_inj_43 : w (sec_103 D δ (u 1 / u 3) (u 0 / u 3)) ≤ max (w (sec_103 D δ (u 3 / u 1) (u 0 / u 1)))
      (max (w (exists_integral_adjoint_separator D (u 0 / u 1))) (w (exists_integral_adjoint_separator D (u 1 / u 3)))) := by
    rw [show sec_103 D δ (u 1 / u 3) (u 0 / u 3) = (sec_103 D δ (u 3 / u 1) (u 0 / u 1) +
      sec_103 D δ (u 1 / u 3) (u 0 / u 3)) - sec_103 D δ (u 3 / u 1) (u 0 / u 1) by ring]
    exact le_trans (Valuation.map_sub w _ _) (max_le (le_max_of_le_right blo_104) (le_max_left _ _))
  have h_loc_11980 : valuation_threshold_1 D w δ u = w (u 0) * w (u 1) * w (sec_103 D δ (u 3 / u 1) (u 0 / u 1)) ^ 7 / a ^ 2 := by
    unfold valuation_threshold_1
    rw [if_neg hN, if_neg (by rw [eventually_det_norm_controls_sum]; exact h_lt_1153.ne)]
    unfold jacobian_matrix_identity exi_116
    have hnA : n746359 w ![u 2, u 3, u 0, u 1] = a := tuple_norm_eq_of_attained w _ a
      (fun i => by rcases hlo_110 i with rfl | rfl | rfl | rfl <;> simp [hle]) 0 (by simp [h_loc_13632])
    rw [hnA]
    simp [Fin.prod_univ_four, map_mul, h_loc_13632, h3a]
    field_simp
  have hK : (w (u 0) * w (u 1) * w (sec_103 D δ (u 1 / u 3) (u 0 / u 3)) ^ 7 / a ^ 2) ^ 2 ≤ X := by
    have mono : ∀ t, w (sec_103 D δ (u 1 / u 3) (u 0 / u 3)) ≤ t →
        w (u 0) * w (u 1) * w (sec_103 D δ (u 1 / u 3) (u 0 / u 3)) ^ 7 / a ^ 2 ≤
          w (u 0) * w (u 1) * t ^ 7 / a ^ 2 := fun t h =>
      div_le_div_of_nonneg_right (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)) zero_le
    rcases max_choice (w (sec_103 D δ (u 3 / u 1) (u 0 / u 1)))
      (max (w (exists_integral_adjoint_separator D (u 0 / u 1))) (w (exists_integral_adjoint_separator D (u 1 / u 3)))) with hm | hm <;> rw [hm] at h_inj_43
    · exact (pow_le_pow_left₀ zero_le ((mono _ h_inj_43).trans_eq h_loc_11980.symm) 2).trans hjs
    · rcases max_choice (w (exists_integral_adjoint_separator D (u 0 / u 1))) (w (exists_integral_adjoint_separator D (u 1 / u 3))) with hm' | hm' <;>
        rw [hm'] at h_inj_43
      · refine (pow_le_pow_left₀ zero_le ((mono _ h_inj_43).trans_eq (hpp 0 1).symm) 2).trans ?_
        rw [← h_loc_18919, pow_two, h_mem_1673]
        exact mul_le_mul' hnn.le le_rfl
      · refine (pow_le_pow_left₀ zero_le ((mono _ h_inj_43).trans ?_) 2).trans mem_base_of_mem_dvr_localizations
        have e : w (u 0) * w (u 1) * w (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 7 / a ^ 2 =
            (w (u 0) / a) * pp D w u 1 3 := by
          rw [hpp, h3a]; field_simp
        rw [e]
        exact mul_le_mul' ((div_le_iff₀ ha).2 h_le_4394) (h_le_1213 1 3)
  have h_loc_20962 : pp D w u 0 3 = w (u 0) * a * w (exists_integral_adjoint_separator D (u 0 / u 3)) ^ 7 / a ^ 2 := by rw [hpp, h3a]
  have h_loc_23281 : pp D w u 1 3 = w (u 1) * a * w (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 7 / a ^ 2 := by rw [hpp, h3a]
  have h_le_2917 : (s * (w (u 0) * a * w (exists_integral_adjoint_separator D (u 0 / u 3)) ^ 7 / a ^ 2)) ^ 2 ≤ X := by
    rw [← h_loc_20962]; exact (pow_le_pow_left₀ zero_le (mul_le_mul' le_rfl (h_le_1213 0 3)) 2).trans mem_base_of_mem_dvr_localizations
  have h_lt_844 : (s * (w (u 1) * a * w (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 7 / a ^ 2)) ^ 2 ≤ X := by
    rw [← h_loc_23281]; exact (pow_le_pow_left₀ zero_le (mul_le_mul' le_rfl (h_le_1213 1 3)) 2).trans mem_base_of_mem_dvr_localizations
  have h_loc_4955 : ∀ (σ : Perm (Fin 4)) (i : Fin 3), ¬ SquareCornerBounds D w (mul_eq_map_inv_of_inv_eq i (u ∘ σ)) := by
    intro σ i log_size_le
    have hg : Function.Injective (fun n => σ (Equiv.swap (1 : Fin 4) i.succ n)) :=
      σ.injective.comp (Equiv.swap _ _).injective
    exact pair_sum_max_bound w u (s * a) a h_le_4394 h_le_5290 h_lt_686 h_loc_13632 h3a hbe (h_lt_1181.trans hbe)
      (σ (Equiv.swap 1 i.succ 0)) (σ (Equiv.swap 1 i.succ 1)) (σ (Equiv.swap 1 i.succ 3))
      (fun h => absurd (hg h) (by decide)) (fun h => absurd (hg h) (by decide))
      (fun h => absurd (hg h) (by decide)) ⟨log_size_le.2.1, log_size_le.2.2⟩
  rcases le_max_iff.1 h_le_2536 with specialize_rename_eq_aeval | specialize_rename_eq_aeval
  ·
    set v := u ∘ ⇑(Equiv.swap (0 : Fin 4) 1) with h_loc_15804
    have height_cons_one_le_sum : v 0 = u 1 := by simp [h_loc_15804]
    have hv1 : v 1 = u 0 := by simp [h_loc_15804]
    have polynomial_span_condition_holds : v 2 = u 2 := by simp [h_loc_15804, Equiv.swap_apply_of_ne_of_ne]
    have h_le_6051 : v 3 = u 3 := by simp [h_loc_15804, Equiv.swap_apply_of_ne_of_ne]
    have h_loc_8863 : w (exists_integral_adjoint_separator D (u 1 / u 0)) = w (exists_integral_adjoint_separator D (u 0 / u 1)) := by
      rw [order_div_of_ne_zero D (eva_108 1) (eva_108 0), order_div_of_ne_zero D (eva_108 0) (eva_108 1),
        ← Valuation.map_neg, neg_sub]
    have h_mem_1051 : X ≤ (w (u 0) * a * w (exists_integral_adjoint_separator D (u 0 / u 3)) ^ 7 / a ^ 2) *
        (w (u 1) * w (u 0) * w (exists_integral_adjoint_separator D (u 0 / u 1)) ^ 7 / a ^ 2) := by
      rw [← h_loc_20962, mul_comm (w (u 1)) (w (u 0)), ← hpp 0 1, ← h_loc_18919, h_mem_1673]
      exact mul_le_mul' specialize_rename_eq_aeval le_rfl
    have h_loc_6260 := quadratic_operator_estimate D w δ q v (fun i => eva_108 _) h_loc_7101 hδ hq a s X ha
      (by rw [polynomial_span_condition_holds]; exact h_loc_13632) (by rw [h_le_6051]; exact h3a) (by rw [height_cons_one_le_sum]; exact h_le_5290)
      (by rw [hv1]; exact h_le_4394) aev_102 h_lt_565
      (by rw [height_cons_one_le_sum, hv1, h_le_6051, symbol_skew D δ (u 0 / u 3), Valuation.map_neg,
        mul_comm (w (u 1))]; exact hK)
      (by rw [height_cons_one_le_sum, h_le_6051]; exact h_lt_844) (by rw [hv1, h_le_6051]; exact h_le_2917)
      (by rw [height_cons_one_le_sum, hv1, h_le_6051, h_loc_8863]; exact h_mem_1051) (by rw [height_cons_one_le_sum, hv1, polynomial_span_condition_holds, h_le_6051, h_loc_8863]; exact h_lt_1016)
    have hnA : n746359 w v = a := tuple_norm_eq_of_attained w v a (fun i => hle _) 2 (by rw [polynomial_span_condition_holds]; exact h_loc_13632)
    have hIs : valuation_constraint D w δ q v (v 0 * transfer_derivation_bounds D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2 +
        exists_integral_adjoint_separator D (v 1 / v 3) * recursive_weight_bound D v / v 2) :=
      Or.inr ⟨fun i => h_loc_4955 _ i, Or.inr ⟨by rw [hnA, height_cons_one_le_sum]; exact h_le_4977, by rw [hnA, polynomial_span_condition_holds]; exact h_loc_13632,
        by rw [hnA, h_le_6051]; exact h3a, rfl⟩⟩
    have hei_109 := hL (Equiv.swap 0 1) _ hIs
    rw [hR] at hei_109
    exact absurd (lt_of_le_of_lt h_loc_6260 hei_109) (lt_irrefl _)
  ·
    have h_loc_14659 : X ≤ (w (u 1) * a * w (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 7 / a ^ 2) *
        (w (u 0) * w (u 1) * w (exists_integral_adjoint_separator D (u 0 / u 1)) ^ 7 / a ^ 2) := by
      rw [← h_loc_23281, ← hpp 0 1, ← h_loc_18919, h_mem_1673]
      exact mul_le_mul' specialize_rename_eq_aeval le_rfl
    have h_loc_6260 := quadratic_operator_estimate D w δ q u eva_108 h_loc_7101 hδ hq a s X ha h_loc_13632 h3a h_le_4394 h_le_5290 aev_102 h_lt_565 hK h_le_2917
      h_lt_844 h_loc_14659 h_lt_1016
    have hIs : valuation_constraint D w δ q u (u 0 * transfer_derivation_bounds D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 +
        exists_integral_adjoint_separator D (u 1 / u 3) * recursive_weight_bound D u / u 2) :=
      Or.inr ⟨fun i => h_loc_4955 1 i, Or.inr ⟨by rw [eventually_det_norm_controls_sum]; exact h_lt_1153, by rw [eventually_det_norm_controls_sum]; exact h_loc_13632,
        by rw [eventually_det_norm_controls_sum]; exact h3a, rfl⟩⟩
    have hei_109 : exists_fixed_tripotent_of_idempotent w u _ < arithmetic_compatibility_of_three_comparisons D w δ u := hL 1 _ hIs
    rw [hR] at hei_109
    exact absurd (lt_of_le_of_lt h_loc_6260 hei_109) (lt_irrefl _)

theorem tuple_norm_perm_le {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (τ : Perm (Fin 4)) : n746359 w (u ∘ τ) ≤ n746359 w u := by
  unfold n746359
  exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (τ i))

theorem tuple_norm_perm_eq {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (τ : Perm (Fin 4)) : n746359 w (u ∘ τ) = n746359 w u := by
  refine le_antisymm (tuple_norm_perm_le w u τ) ?_
  have h := tuple_norm_perm_le w (u ∘ τ) τ.symm
  have e : (u ∘ τ) ∘ τ.symm = u := by funext i; simp
  rwa [e] at h

theorem pair_value_perm_apply {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ τ) i j = pp D w u (τ i) (τ j) := by
  unfold pp
  rw [tuple_norm_perm_eq w u τ]
  rfl

theorem pair_height_perm_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) : f670928 D w (u ∘ τ) ≤ f670928 D w u := by
  unfold f670928
  refine Finset.sup_le fun c _ => ?_
  rw [pair_value_perm_apply D w u τ c.1 c.2]
  exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
    (Finset.mem_univ (τ c.1, τ c.2))

theorem wronskian_norm_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) : f670928 D w (u ∘ τ) = f670928 D w u := by
  refine le_antisymm (pair_height_perm_le D w u τ) ?_
  have h := pair_height_perm_le D w (u ∘ τ) τ.symm
  have e : (u ∘ τ) ∘ τ.symm = u := by funext i; simp
  rwa [e] at h

theorem generic_relations_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (τ : Perm (Fin 4)) (hu : Com_101 D u) : Com_101 D (u ∘ τ) := by
  obtain ⟨heq, eva_108, hoff, h_cont_63⟩ := hu
  refine ⟨?_, fun i => eva_108 _, fun i j hij => hoff _ _ (τ.injective.ne hij), ?_⟩
  · show ∑ i, u (τ i) = 0
    rw [Equiv.sum_comp τ u]
    exact heq
  · obtain ⟨i, j, h⟩ := h_cont_63
    exact ⟨τ.symm i, τ.symm j, by simpa using h⟩

theorem subspace_condition_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (τ : Perm (Fin 4))
    (hR : arithmetic_compatibility_of_three_comparisons D w δ (u ∘ τ) = arithmetic_compatibility_of_three_comparisons D w δ u) (hL : wit_100 D w δ q u) : wit_100 D w δ q (u ∘ τ) := by
  intro σ E hE
  rw [hR]
  exact hL (τ * σ) E hE

theorem local_comparison_pair_sums (hA : NaturalScalarFamilyCondition) (hS : valuation_extension_hypothesis) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : Com_101 D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : WeightedFiberEstimate 2 w δ) (hq : QuadraticValuationEstimates w δ q) (hL : wit_100 D w δ q u)
    (hnn : o153732 D w u < f670928 D w u)
    (hN : ¬ SquareCornerBounds D w u) (hV : max (w (u 2)) (w (u 3)) < n746359 w u)
    (hbe : w (u 0 + u 1) = scaled_from_cols_weight_le w u * n746359 w u) (aev_102 : scaled_from_cols_weight_le w u < 1) (hR : arithmetic_compatibility_of_three_comparisons D w δ u = (f670928 D w u * o153732 D w u) ^ 7) :
    False := by
  obtain ⟨τ, e0, e1, e2, spe_100⟩ : ∃ τ : Perm (Fin 4), τ 0 = 2 ∧ τ 1 = 3 ∧ τ 2 = 0 ∧ τ 3 = 1 :=
    ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by decide, by decide, by decide, by decide⟩
  have c0 : (u ∘ τ) 0 = u 2 := by rw [Function.comp_apply, e0]
  have c1 : (u ∘ τ) 1 = u 3 := by rw [Function.comp_apply, e1]
  have c2 : (u ∘ τ) 2 = u 0 := by rw [Function.comp_apply, e2]
  have curve_point_vanishing_of_fiber_hypotheses : (u ∘ τ) 3 = u 1 := by rw [Function.comp_apply, spe_100]
  have hu' := generic_relations_perm D u τ hu
  have h_loc_4634 : arithmetic_compatibility_of_three_comparisons D w δ (u ∘ τ) = arithmetic_compatibility_of_three_comparisons D w δ u := (hS K F D u hu w δ q h2 hδ hq).2.1 τ
  have hnA := tuple_norm_perm_eq w u τ
  have hep := wronskian_norm_perm D w u τ
  have hnn' : o153732 D w (u ∘ τ) = o153732 D w u := by
    unfold o153732
    rw [pair_value_perm_apply, pair_value_perm_apply, e0, e1, e2, spe_100, max_comm]
  have h_ne_zero_706 : scaled_from_cols_weight_le w (u ∘ τ) = scaled_from_cols_weight_le w u := by
    unfold scaled_from_cols_weight_le
    rw [hnA, c0, c1, c2, curve_point_vanishing_of_fiber_hypotheses, min_comm]
  have hs : ∑ i, u i = 0 := hu.eq
  rw [Fin.sum_univ_four] at hs
  have hb : w (u 0 + u 1) = w (u 2 + u 3) := by
    rw [show u 0 + u 1 = -(u 2 + u 3) by linear_combination hs, Valuation.map_neg]
  refine generic_fiber_quadratic_bound hA hS K F D (u ∘ τ) hu' w δ q h2 hδ hq (subspace_condition_perm D w δ q u τ h_loc_4634 hL)
    (by rw [hnn', hep]; exact hnn) ?_ (by rw [c0, c1, hnA]; exact hV)
    (by rw [c0, c1, h_ne_zero_706, hnA, ← hb]; exact hbe) (by rw [h_ne_zero_706]; exact aev_102)
    (by rw [h_loc_4634, hep, hnn']; exact hR)
  intro hN'
  apply hN
  unfold SquareCornerBounds at hN' ⊢
  rw [c0, c1, curve_point_vanishing_of_fiber_hypotheses, ← hb, hnn', hep] at hN'
  exact ⟨hN'.1, hN'.2.2, hN'.2.1⟩

theorem log_deriv_ratio_eq_sub {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : exists_integral_adjoint_separator D (x / y) = D x / x - D y / y := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem symbol_neg_reciprocal_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0) {V c : F}
    (hV : V ≠ 0) (hc : c ≠ 0) :
    w (sec_103 D δ (-1 / V) (c * (-1 / V)) + sec_103 D δ V c) ≤ max (w (exists_integral_adjoint_separator D V)) (w (exists_integral_adjoint_separator D c)) := by
  have e2 : w ((2 : ℕ) : F) = w 2 := by norm_num
  have hU : (-1 / V : F) ≠ 0 := div_ne_zero (neg_ne_zero.2 one_ne_zero) hV
  have hUV : -1 / V * V = -1 := by field_simp
  have h_loc_16229 : D (-1 / V) = D V / V ^ 2 := by
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_neg,
      Derivation.map_one_eq_zero]
    field_simp
    simp
  have has_matrix_derivative_at_ratio : δ 0 = 0 := by
    have h := hδ.add 0 0
    rw [add_zero, Valuation.map_zero, max_self, mul_zero,
      show δ 0 - δ 0 - δ 0 = -δ 0 by ring, Valuation.map_neg] at h
    exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)
  have exists_normalized_moment_derivative : w (δ 1) ≤ w 2 := by
    have h := hδ.mul 1 1
    simp only [mul_one, one_mul, Valuation.map_one, e2] at h
    rw [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at h
    exact h
  have h_le_2954 : w (δ (-1)) ≤ w 2 := by
    have h := hδ.add 1 (-1)
    rw [add_neg_cancel, has_matrix_derivative_at_ratio, Valuation.map_neg, Valuation.map_one, max_self, mul_one, e2] at h
    calc w (δ (-1)) = w (-(0 - δ 1 - δ (-1)) - δ 1) := congrArg w (by ring)
      _ ≤ max (w (-(0 - δ 1 - δ (-1)))) (w (δ 1)) := Valuation.map_sub w _ _
      _ ≤ w 2 := max_le (by rw [Valuation.map_neg]; exact h) exists_normalized_moment_derivative
  have key : 2 * (sec_103 D δ (-1 / V) (c * (-1 / V)) + sec_103 D δ V c) =
      -(D c / c) * ((-1 / V) * δ V + V * δ (-1 / V)) -
        (δ (c * (-1 / V)) - c * δ (-1 / V) - (-1 / V) * δ c) / (c * (-1 / V)) *
          (D (-1 / V) / (-1 / V)) := by
    simp only [sec_103, symbol, Derivation.leibniz, smul_eq_mul, h_loc_16229]
    field_simp
    ring
  have h_mem_1579 : w (-1 / V) * w V = 1 := by
    rw [← Valuation.map_mul, hUV, Valuation.map_neg, Valuation.map_one]
  have hA2 : w ((-1 / V) * δ V + V * δ (-1 / V)) ≤ w 2 := by
    have h := hδ.mul (-1 / V) V
    rw [hUV, e2, h_mem_1579, mul_one] at h
    calc _ = w (δ (-1) - (δ (-1) - (-1 / V) * δ V - V * δ (-1 / V))) := congrArg w (by ring)
      _ ≤ max (w (δ (-1))) (w (δ (-1) - (-1 / V) * δ V - V * δ (-1 / V))) :=
          Valuation.map_sub w _ _
      _ ≤ w 2 := max_le h_le_2954 h
  have hA1 : w ((δ (c * (-1 / V)) - c * δ (-1 / V) - (-1 / V) * δ c) / (c * (-1 / V))) ≤ w 2 := by
    have h := hδ.mul c (-1 / V)
    rw [e2] at h
    rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 (mul_ne_zero hc hU)), map_mul]
    exact h
  have h_loc_24371 : w (D (-1 / V) / (-1 / V)) = w (exists_integral_adjoint_separator D V) := by
    rw [h_loc_16229, show D V / V ^ 2 / (-1 / V) = -(D V / V) by field_simp, Valuation.map_neg]
    rfl
  have h_loc_3471 : w 2 * w (sec_103 D δ (-1 / V) (c * (-1 / V)) + sec_103 D δ V c) ≤
      w 2 * max (w (exists_integral_adjoint_separator D V)) (w (exists_integral_adjoint_separator D c)) := by
    rw [← Valuation.map_mul, key]
    refine (Valuation.map_sub w _ _).trans (max_le ?_ ?_)
    · rw [Valuation.map_mul, Valuation.map_neg, mul_comm]
      exact mul_le_mul' hA2 (le_max_right _ _)
    · rw [Valuation.map_mul, h_loc_24371]
      exact mul_le_mul' hA1 (le_max_left _ _)
  by_contra hcon
  push Not at hcon
  exact absurd h_loc_3471 (not_le.2 (mul_lt_mul_of_pos_left hcon ((Valuation.pos_iff w).2 h2)))

theorem scaled_gram_ratio_eq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (u : Fin 4 → F) (hsum : u 0 + u 1 + u 2 + u 3 = 0) (eva_108 : ∀ i, u i ≠ 0)
    (h23 : u 2 + u 3 ≠ 0) :
    ((u 2 + u 3) / u 1) ^ 2 * gram_form_eq_quadratic_of_sum D δ q (-u 3 / u 1) ((u 2 + u 3) / u 1) +
        (u 2 + u 3) / u 1 * exists_integral_adjoint_separator D (-u 3 / u 1) * (exists_integral_adjoint_separator D ((u 2 + u 3) / u 1) - exists_integral_adjoint_separator D (-u 3 / u 1)) =
      -(u 0 * (u 0 + u 1) * exists_integral_adjoint_separator D (u 1 / u 3) ^ 2 / u 1 ^ 2) +
        (((u 2 + u 3) / u 1) ^ 2 * sec_103 D δ (-u 3 / u 1) ((u 2 + u 3) / u 1) ^ 2 +
          ((u 2 + u 3) / u 1) ^ 2 * (q (-u 3 / u 1) / (-u 3 / u 1) ^ 2) *
            exists_integral_adjoint_separator D ((u 2 + u 3) / u 1) ^ 2 +
          q ((u 2 + u 3) / u 1) * exists_integral_adjoint_separator D (-u 3 / u 1) ^ 2 +
          ((u 2 + u 3) / u 1) ^ 2 * exists_integral_adjoint_separator D (u 1 / u 3) ^ 2 +
          -(u 0 ^ 2 * exists_integral_adjoint_separator D (u 1 / u 3) * exists_integral_adjoint_separator D (u 0 / u 1) / u 1 ^ 2)) := by
  have h0 : u 0 = -(u 1 + u 2 + u 3) := by linear_combination hsum
  have form_nonneg_of_mem := eva_108 0
  have hn1 := eva_108 1
  have hn2 := eva_108 2
  have hn3 := eva_108 3
  have h_loc_14675 : u 1 + u 2 + u 3 ≠ 0 := fun h => form_nonneg_of_mem (by rw [h0, h, neg_zero])
  unfold gram_form_eq_quadratic_of_sum
  simp only [exists_integral_adjoint_separator, Derivation.leibniz_div, smul_eq_mul, map_add, map_neg]
  rw [h0]
  simp only [map_add, map_neg]
  field_simp
  ring

theorem seventh_power_gap (a c G e n : Γ) (ha : 0 < a) (hc : 0 < c) (he : 0 < e)
    (h : (e * n) ^ 7 < ((G / c) ^ 7 * e ^ 2 / (a / c) ^ 5) ^ 7) :
    n * (a ^ 5 * c ^ 2) < G ^ 7 * e := by
  have ha' := ha.ne'
  have hc' := hc.ne'
  have h1 : e * n < (G / c) ^ 7 * e ^ 2 / (a / c) ^ 5 := lt_of_pow_lt_pow_left₀ 7 zero_le h
  have h2 : (G / c) ^ 7 * e ^ 2 / (a / c) ^ 5 * (a ^ 5 * c ^ 2) = e * (G ^ 7 * e) := by
    field_simp
  have h4 := mul_lt_mul_of_pos_right h1 (mul_pos (pow_pos ha 5) (pow_pos hc 2))
  rw [h2, mul_assoc] at h4
  exact lt_of_mul_lt_mul_left' h4

theorem false_of_gap_le_left (a c G e n Y : Γ) (ha : 0 < a) (hc : 0 < c) (h_le_2568 : G < a) (hac : a ≤ c)
    (hpp : a * a * Y ^ 7 / c ^ 2 ≤ n) (hK : n * (a ^ 5 * c ^ 2) < G ^ 7 * e)
    (he : e ≤ a / c * Y ^ 7) : False := by
  have ha' := ha.ne'
  have hc' := hc.ne'
  have e1 : a * a * Y ^ 7 / c ^ 2 * (a ^ 5 * c ^ 2) = a ^ 7 * Y ^ 7 := by field_simp
  have polynomial_matrix_identity_2 : G ^ 7 * (a / c) ≤ a ^ 7 := by
    calc G ^ 7 * (a / c) ≤ a ^ 7 * 1 :=
          mul_le_mul' (pow_le_pow_left₀ zero_le h_le_2568.le 7) ((div_le_one₀ hc).2 hac)
      _ = a ^ 7 := mul_one _
  have : a ^ 7 * Y ^ 7 < a ^ 7 * Y ^ 7 := calc
    a ^ 7 * Y ^ 7 = a * a * Y ^ 7 / c ^ 2 * (a ^ 5 * c ^ 2) := e1.symm
    _ ≤ n * (a ^ 5 * c ^ 2) := mul_le_mul' hpp le_rfl
    _ < G ^ 7 * e := hK
    _ ≤ G ^ 7 * (a / c * Y ^ 7) := mul_le_mul' le_rfl he
    _ = G ^ 7 * (a / c) * Y ^ 7 := (mul_assoc _ _ _).symm
    _ ≤ a ^ 7 * Y ^ 7 := mul_le_mul' polynomial_matrix_identity_2 le_rfl
  exact lt_irrefl _ this

theorem false_of_gap_le_right (a c G e n Z : Γ) (ha : 0 < a) (hc : 0 < c) (h_le_2568 : G < a) (hac : a ≤ c)
    (hpp : c * c * Z ^ 7 / c ^ 2 ≤ n) (hK : n * (a ^ 5 * c ^ 2) < G ^ 7 * e)
    (he : e ≤ a / c * Z ^ 7) : False := by
  have ha' := ha.ne'
  have hc' := hc.ne'
  have e1 : c * c * Z ^ 7 / c ^ 2 * (a ^ 5 * c ^ 2) = (a ^ 5 * c ^ 2) * Z ^ 7 := by field_simp
  have polynomial_matrix_identity_2 : G ^ 7 * (a / c) ≤ a ^ 5 * c ^ 2 := by
    calc G ^ 7 * (a / c) ≤ a ^ 7 * 1 :=
          mul_le_mul' (pow_le_pow_left₀ zero_le h_le_2568.le 7) ((div_le_one₀ hc).2 hac)
      _ = a ^ 5 * a ^ 2 := by rw [mul_one, ← pow_add]
      _ ≤ a ^ 5 * c ^ 2 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hac 2)
  have : (a ^ 5 * c ^ 2) * Z ^ 7 < (a ^ 5 * c ^ 2) * Z ^ 7 := calc
    (a ^ 5 * c ^ 2) * Z ^ 7 = c * c * Z ^ 7 / c ^ 2 * (a ^ 5 * c ^ 2) := e1.symm
    _ ≤ n * (a ^ 5 * c ^ 2) := mul_le_mul' hpp le_rfl
    _ < G ^ 7 * e := hK
    _ ≤ G ^ 7 * (a / c * Z ^ 7) := mul_le_mul' le_rfl he
    _ = G ^ 7 * (a / c) * Z ^ 7 := (mul_assoc _ _ _).symm
    _ ≤ (a ^ 5 * c ^ 2) * Z ^ 7 := mul_le_mul' polynomial_matrix_identity_2 le_rfl
  exact lt_irrefl _ this

theorem mul_lt_of_exact_gap (a c G e n X Y : Γ) (ha : 0 < a) (hc : 0 < c) (hac : a ≤ c)
    (hpp : a * a * Y ^ 7 / c ^ 2 ≤ n) (hK : n * (a ^ 5 * c ^ 2) < G ^ 7 * e)
    (he : e = a / c * X ^ 7) : Y * a < G * X := by
  have ha' := ha.ne'
  have hc' := hc.ne'
  have e1 : a * a * Y ^ 7 / c ^ 2 * (a ^ 5 * c ^ 2) = (Y * a) ^ 7 := by field_simp
  have h1 : a / c * X ^ 7 ≤ X ^ 7 := by
    calc a / c * X ^ 7 ≤ 1 * X ^ 7 := mul_le_mul' ((div_le_one₀ hc).2 hac) le_rfl
      _ = X ^ 7 := one_mul _
  have : (Y * a) ^ 7 < (G * X) ^ 7 := calc
    (Y * a) ^ 7 = a * a * Y ^ 7 / c ^ 2 * (a ^ 5 * c ^ 2) := e1.symm
    _ ≤ n * (a ^ 5 * c ^ 2) := mul_le_mul' hpp le_rfl
    _ < G ^ 7 * e := hK
    _ ≤ G ^ 7 * X ^ 7 := by rw [he]; exact mul_le_mul' le_rfl h1
    _ = (G * X) ^ 7 := (mul_pow _ _ _).symm
  exact lt_of_pow_lt_pow_left₀ 7 zero_le this

theorem sixth_power_comparison (a c G X complex_block_matrix e s j : Γ) (ha : 0 < a) (hc : 0 < c) (hG : 0 < G) (hX : 0 < X)
    (h_le_2568 : G < a) (hs : s = a / c) (he : e = a / c * X ^ 7)
    (hj : j = a * a * c * c * (G * complex_block_matrix / (a * c)) ^ 7 * c ^ 3)
    (h : (s * e) ^ 6 * j ^ 8 ≤ ((G / c) ^ 7 * e ^ 2 / s ^ 5) ^ 7) : G * complex_block_matrix ^ 2 < a * X ^ 2 := by
  subst hs he hj
  have ha' := ha.ne'
  have hc' := hc.ne'
  have hG' := hG.ne'
  have hX' := hX.ne'
  have hM : 0 < G ^ 49 * X ^ 42 / (a ^ 28 * c ^ 28) :=
    div_pos (mul_pos (pow_pos hG _) (pow_pos hX _)) (mul_pos (pow_pos ha _) (pow_pos hc _))
  have e1 : (a / c * (a / c * X ^ 7)) ^ 6 * (a * a * c * c * (G * complex_block_matrix / (a * c)) ^ 7 * c ^ 3) ^ 8 =
      (G * complex_block_matrix ^ 8) ^ 7 * (G ^ 49 * X ^ 42 / (a ^ 28 * c ^ 28)) := by field_simp
  have e2 : ((G / c) ^ 7 * (a / c * X ^ 7) ^ 2 / (a / c) ^ 5) ^ 7 =
      (a * X ^ 8) ^ 7 * (G ^ 49 * X ^ 42 / (a ^ 28 * c ^ 28)) := by field_simp
  rw [e1, e2] at h
  have h1 : G * complex_block_matrix ^ 8 ≤ a * X ^ 8 := by
    by_contra hc1
    push Not at hc1
    exact absurd h (not_le.2 (mul_lt_mul_of_pos_right
      (pow_lt_pow_left₀ hc1 zero_le (by norm_num)) hM))
  by_contra blo_104
  push Not at blo_104
  have spe_100 : (G * complex_block_matrix ^ 2) ^ 4 = G ^ 3 * (G * complex_block_matrix ^ 8) := by field_simp
  have finite_prime_condition_of_max_valuation_diff : (a * X ^ 2) ^ 4 = a ^ 3 * (a * X ^ 8) := by field_simp
  have h5 : a ^ 3 * (a * X ^ 8) ≤ G ^ 3 * (a * X ^ 8) := by
    calc a ^ 3 * (a * X ^ 8) = (a * X ^ 2) ^ 4 := finite_prime_condition_of_max_valuation_diff.symm
      _ ≤ (G * complex_block_matrix ^ 2) ^ 4 := pow_le_pow_left₀ zero_le blo_104 4
      _ = G ^ 3 * (G * complex_block_matrix ^ 8) := spe_100
      _ ≤ G ^ 3 * (a * X ^ 8) := mul_le_mul' le_rfl h1
  exact absurd h5 (not_le.2 (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h_le_2568 zero_le (by norm_num))
    (mul_pos ha (pow_pos hX 8))))

theorem pair_of_scaled_bounds (a G X Y complex_sequence_estimate : Γ) (ha : 0 < a) (hG : 0 < G) (hX : 0 < X) (h_le_2568 : G < a)
    (h_loc_20638 : Y * a < G * X) (blo_104 : G * complex_sequence_estimate ^ 2 < a * X ^ 2) :
    (G / a) ^ 2 * complex_sequence_estimate ^ 2 < a * G * X ^ 2 / a ^ 2 ∧
      (G / a) ^ 2 * (a * Y / G) ^ 2 < a * G * X ^ 2 / a ^ 2 ∧
      (G / a) ^ 2 * X ^ 2 < a * G * X ^ 2 / a ^ 2 ∧
      a ^ 2 * X * Y / a ^ 2 < a * G * X ^ 2 / a ^ 2 := by
  have ha' := ha.ne'
  have hG' := hG.ne'
  have hk : 0 < G / a ^ 2 := div_pos hG (pow_pos ha 2)
  have leibniz_defect_le_1 : a * G * X ^ 2 / a ^ 2 = G / a ^ 2 * (a * X ^ 2) := by field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e1 : (G / a) ^ 2 * complex_sequence_estimate ^ 2 = G / a ^ 2 * (G * complex_sequence_estimate ^ 2) := by field_simp
    rw [e1, leibniz_defect_le_1]
    exact mul_lt_mul_of_pos_left blo_104 hk
  · have hYX : Y ≤ X := by
      have : Y * a < X * a :=
        lt_of_lt_of_le h_loc_20638 (by rw [mul_comm X]; exact mul_le_mul' h_le_2568.le le_rfl)
      exact (lt_of_mul_lt_mul_right' this).le
    have e1 : (G / a) ^ 2 * (a * Y / G) ^ 2 = 1 / a * (Y * (Y * a)) := by field_simp
    have e2 : a * G * X ^ 2 / a ^ 2 = 1 / a * (X * (G * X)) := by field_simp
    rw [e1, e2]
    refine mul_lt_mul_of_pos_left ?_ (div_pos zero_lt_one ha)
    calc Y * (Y * a) ≤ X * (Y * a) := mul_le_mul' hYX le_rfl
      _ < X * (G * X) := mul_lt_mul_of_pos_left h_loc_20638 hX
  · have e1 : (G / a) ^ 2 * X ^ 2 = G / a ^ 2 * (G * X ^ 2) := by field_simp
    rw [e1, leibniz_defect_le_1]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right h_le_2568 (pow_pos hX 2)) hk
  · have e1 : a ^ 2 * X * Y / a ^ 2 = X / a * (Y * a) := by field_simp
    have e2 : a * G * X ^ 2 / a ^ 2 = X / a * (G * X) := by field_simp
    rw [e1, e2]
    exact mul_lt_mul_of_pos_left h_loc_20638 (div_pos hX ha)

theorem seventh_power_ratio_eq (a c G X : Γ) (ha : a ≠ 0) (hc : c ≠ 0) :
    (c * c * a * a) ^ 2 * (a * G * X ^ 2 / a ^ 2 / c) ^ 7 / c =
      (G / c) ^ 7 * (a / c * X ^ 7) ^ 2 / (a / c) ^ 5 := by
  field_simp

theorem comparison_factorization {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (u : Fin 4 → F) (w : Valuation F Γ) (hL : wit_100 D w δ q u)
    (hR : arithmetic_compatibility_of_three_comparisons D w δ u = ((w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / scaled_from_cols_weight_le w u ^ 5) ^ 7)
    (hnA : n746359 w u = w (u 3)) (aev_102 : scaled_from_cols_weight_le w u = w (u 1) / w (u 3))
    (h_loc_11287 : f670928 D w u = w (u 1) / w (u 3) * w (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 7)
    (h_arg_9157 : pp D w u 1 3 = w (u 1) / w (u 3) * w (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 7)
    (hnn : o153732 D w u < f670928 D w u) (h_loc_17431 : ∀ j, w (u j) ≤ w (u 3)) (hw0 : w (u 0) = w (u 1))
    (exists_norm_reduction : w (u 2) = w (u 3)) (h_lt_1181 : w (u 2 + u 3) = w (u 0 + u 1))
    (h_le_2568 : w (u 0 + u 1) < w (u 1)) (h13 : w (u 1) < w (u 3)) (ha : 0 < w (u 1)) (hc : 0 < w (u 3))
    (hwH : w (((u 2 + u 3) / u 1) ^ 2 * gram_form_eq_quadratic_of_sum D δ q (-u 3 / u 1) ((u 2 + u 3) / u 1) +
        (u 2 + u 3) / u 1 * exists_integral_adjoint_separator D (-u 3 / u 1) * (exists_integral_adjoint_separator D ((u 2 + u 3) / u 1) - exists_integral_adjoint_separator D (-u 3 / u 1))) =
      w (u 1) * w (u 0 + u 1) * w (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 2 / w (u 1) ^ 2)
    (h1b : w (1 + (u 2 + u 3) / u 1) = 1) : False := by
  set X := w (exists_integral_adjoint_separator D (u 1 / u 3)) with h_loc_21112
  have h_loc_15029 : ∀ v : Fin 4 → F, pp D w v 3 1 ≤ f670928 D w v := fun v =>
    Finset.le_sup (f := fun p : Fin 4 × Fin 4 => pp D w v p.1 p.2) (Finset.mem_univ (3, 1))
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  have hs0 : σ 0 = 2 := by decide
  have hs1 : σ 1 = 3 := by decide
  have det_eq_weight_two_minor : σ 2 = 0 := by decide
  have h_le_7763 : σ 3 = 1 := by decide
  have h_le_6533 : (u ∘ σ) 0 = u 2 := by rw [Function.comp_apply, hs0]
  have hσ1 : (u ∘ σ) 1 = u 3 := by rw [Function.comp_apply, hs1]
  have hσ2 : (u ∘ σ) 2 = u 0 := by rw [Function.comp_apply, det_eq_weight_two_minor]
  have h_mem_1640 : (u ∘ σ) 3 = u 1 := by rw [Function.comp_apply, h_le_7763]
  have hH : valuation_test_element D δ q (u ∘ σ) =
      (((u 2 + u 3) / u 1) ^ 2 * gram_form_eq_quadratic_of_sum D δ q (-u 3 / u 1) ((u 2 + u 3) / u 1) +
        (u 2 + u 3) / u 1 * exists_integral_adjoint_separator D (-u 3 / u 1) * (exists_integral_adjoint_separator D ((u 2 + u 3) / u 1) - exists_integral_adjoint_separator D (-u 3 / u 1))) /
        (1 + (u 2 + u 3) / u 1) ^ 2 := by
    simp only [valuation_test_element, h_le_6533, hσ1, h_mem_1640]
  have h_loc_8783 : w (valuation_test_element D δ q (u ∘ σ)) = w (u 1) * w (u 0 + u 1) * X ^ 2 / w (u 1) ^ 2 := by
    rw [hH, map_div₀, hwH, map_pow, h1b, one_pow, div_one]
  have h_loc_14972 : n746359 w (u ∘ σ) = w (u 3) :=
    le_antisymm (Finset.sup_le fun j _ => h_loc_17431 (σ j))
      (by rw [← hσ1]; exact Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ 1))
  have h_loc_17970 : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
    intro i j; unfold pp; rw [h_loc_14972, hnA]; rfl
  have h_loc_15339 : SquareCornerBounds D w (u ∘ σ) := by
    refine ⟨?_, ?_, ?_⟩
    · have h_le_1886 : o153732 D w (u ∘ σ) = o153732 D w u := by
        unfold w_arith.LevelSeven_1.o153732; rw [h_loc_17970, h_loc_17970, hs0, hs1, det_eq_weight_two_minor, h_le_7763, max_comm]
      have h_loc_20734 : pp D w u 1 3 ≤ f670928 D w (u ∘ σ) := by
        rw [show pp D w u 1 3 = pp D w (u ∘ σ) 3 1 by rw [h_loc_17970, h_le_7763, hs1]]
        exact h_loc_15029 (u ∘ σ)
      rw [h_le_1886]
      calc o153732 D w u < f670928 D w u := hnn
        _ = pp D w u 1 3 := by rw [h_loc_11287, h_arg_9157]
        _ ≤ _ := h_loc_20734
    · rw [h_le_6533, hσ1, h_lt_1181]; exact h_le_2568.trans h13
    · rw [h_le_6533, hσ1, h_mem_1640, h_lt_1181]; exact h_le_2568
  have hei_109 := hL σ (valuation_test_element D δ q (u ∘ σ) / (u ∘ σ) 0) (Or.inl ⟨h_loc_15339, rfl⟩)
  unfold exists_fixed_tripotent_of_idempotent at hei_109
  rw [hR, hnA, aev_102, h_loc_11287, Fin.prod_univ_four, h_le_6533, hσ1, hσ2, h_mem_1640, map_div₀, map_mul, map_pow,
    map_pow, map_div₀, map_mul, map_mul, map_mul, h_loc_8783, hw0, exists_norm_reduction,
    ← seventh_power_ratio_eq (w (u 1)) (w (u 3)) (w (u 0 + u 1)) X ha.ne' hc.ne'] at hei_109
  exact lt_irrefl _ hei_109

theorem generic_tuple_estimate (hA : NaturalScalarFamilyCondition) (hS : valuation_extension_hypothesis) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : Com_101 D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : WeightedFiberEstimate 2 w δ) (hq : QuadraticValuationEstimates w δ q) (hL : wit_100 D w δ q u)
    (hnn : o153732 D w u < f670928 D w u)
    (hN : SquareCornerBounds D w u) (h13 : w (u 1) < w (u 3)) (h_loc_20930 : (f670928 D w u * o153732 D w u) ^ 7 < arithmetic_compatibility_of_three_comparisons D w δ u)
    (hR : arithmetic_compatibility_of_three_comparisons D w δ u = ((w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / scaled_from_cols_weight_le w u ^ 5) ^ 7) :
    False := by
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have eva_108 := hu.ne
  have form_nonneg_of_mem := eva_108 0
  have hn1 := eva_108 1
  have hn2 := eva_108 2
  have hn3 := eva_108 3
  have dimension_eq_1 : (2 : F) ≠ 0 := by
    have h := (_root_.map_ne_zero (algebraMap K F)).2 (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at h
  have h_loc_7519 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have h_ne_zero_315 : u 2 + u 3 ≠ 0 := hu.off 2 3 (by decide)
  have h_loc_20595 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
  have h_lt_1181 : w (u 2 + u 3) = w (u 0 + u 1) := by rw [h_loc_20595, Valuation.map_neg]
  have hw0 : w (u 0) = w (u 1) := by
    calc w (u 0) = w ((u 0 + u 1) - u 1) := by ring_nf
      _ = w (u 1) := by
        rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w hN.2.1
  have exists_norm_reduction : w (u 2) = w (u 3) := by
    calc w (u 2) = w ((u 2 + u 3) - u 3) := by ring_nf
      _ = w (u 3) := by
        rw [Valuation.map_sub_swap]
        exact Valuation.map_sub_eq_of_lt_left w (by rw [h_lt_1181]; exact hN.2.2)
  have ha : 0 < w (u 1) := (Valuation.pos_iff w).2 hn1
  have hc : 0 < w (u 3) := (Valuation.pos_iff w).2 hn3
  have hG : 0 < w (u 0 + u 1) := (Valuation.pos_iff w).2 h_loc_7519
  have h_le_2568 : w (u 0 + u 1) < w (u 1) := hN.2.1
  have h_loc_17431 : ∀ j, w (u j) ≤ w (u 3) := by
    intro j
    match j with
    | 0 => exact (hw0.trans_lt h13).le
    | 1 => exact h13.le
    | 2 => exact exists_norm_reduction.le
    | 3 => exact le_rfl
  have hnA : n746359 w u = w (u 3) :=
    le_antisymm (Finset.sup_le fun j _ => h_loc_17431 j)
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3))
  have aev_102 : scaled_from_cols_weight_le w u = w (u 1) / w (u 3) := by
    unfold scaled_from_cols_weight_le; rw [hnA, hw0, exists_norm_reduction, max_self, max_self, min_eq_left h13.le]
  have hom : ∀ i j, exists_integral_adjoint_separator D (u i / u j) = D (u i) / u i - D (u j) / u j :=
    fun i j => log_deriv_ratio_eq_sub D (eva_108 i) (eva_108 j)
  set X := w (exists_integral_adjoint_separator D (u 1 / u 3)) with h_loc_21112
  set Y := w (exists_integral_adjoint_separator D (u 0 / u 1)) with h_loc_21456
  set Z := w (exists_integral_adjoint_separator D (u 2 / u 3)) with h_arg_7554
  have hm : ∀ i, w (D (u i) / u i - D (u 3) / u 3) ≤ max X (max Y Z) := by
    intro i
    match i with
    | 0 =>
      rw [show D (u 0) / u 0 - D (u 3) / u 3 = exists_integral_adjoint_separator D (u 0 / u 1) + exists_integral_adjoint_separator D (u 1 / u 3) by
        rw [hom, hom]; ring]
      exact (Valuation.map_add w _ _).trans
        (max_le (le_max_of_le_right (le_max_left _ _)) (le_max_left _ _))
    | 1 => rw [← hom]; exact le_max_left _ _
    | 2 => rw [← hom]; exact le_max_of_le_right (le_max_right _ _)
    | 3 => rw [sub_self, Valuation.map_zero]; exact zero_le
  have analytic_polynomial_bound_condition_holds : ∀ i j, w (exists_integral_adjoint_separator D (u i / u j)) ≤ max X (max Y Z) := by
    intro i j
    rw [hom i j, show D (u i) / u i - D (u j) / u j =
      (D (u i) / u i - D (u 3) / u 3) - (D (u j) / u j - D (u 3) / u 3) by ring]
    exact (Valuation.map_sub w _ _).trans (max_le (hm i) (hm j))
  have hdiag : ∀ i, pp D w u i i = 0 := by
    intro i; unfold pp; rw [div_self (eva_108 i)]; simp [exists_integral_adjoint_separator]
  have hsym : ∀ i j, pp D w u i j = pp D w u j i := by
    intro i j; unfold pp; rw [hom i j, hom j i]; congr 1
    rw [show u j * u i * (D (u j) / u j - D (u i) / u i) ^ 7 =
      -(u i * u j * (D (u i) / u i - D (u j) / u j) ^ 7) by ring, Valuation.map_neg]
  have h_loc_25051 : ∀ i j, w (u i) * w (u j) = w (u 1) * w (u 3) →
      pp D w u i j = w (u 1) / w (u 3) * w (exists_integral_adjoint_separator D (u i / u j)) ^ 7 := by
    intro i j hij
    unfold pp
    rw [map_mul, map_mul, map_pow, hij, hnA]
    have := hc.ne'
    field_simp
  have h_loc_16358 : f670928 D w u ≤ max (o153732 D w u) (w (u 1) / w (u 3) * max X (max Y Z) ^ 7) := by
    have h_loc_4251 : ∀ i j, w (u i) * w (u j) = w (u 1) * w (u 3) →
        pp D w u i j ≤ max (o153732 D w u) (w (u 1) / w (u 3) * max X (max Y Z) ^ 7) := by
      intro i j hij
      rw [h_loc_25051 i j hij]
      exact le_max_of_le_right (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (analytic_polynomial_bound_condition_holds i j) 7))
    have h_loc_6422 : pp D w u 0 1 ≤ o153732 D w u := le_max_left _ _
    have h_loc_7165 : pp D w u 2 3 ≤ o153732 D w u := le_max_right _ _
    unfold w_arith.LevelSeven_1.f670928
    refine Finset.sup_le fun p _ => ?_
    obtain ⟨i, j⟩ := p
    dsimp only
    match i, j with
    | 0, 0 => rw [hdiag]; exact zero_le
    | 1, 1 => rw [hdiag]; exact zero_le
    | 2, 2 => rw [hdiag]; exact zero_le
    | 3, 3 => rw [hdiag]; exact zero_le
    | 0, 1 => exact le_max_of_le_left h_loc_6422
    | 1, 0 => rw [hsym]; exact le_max_of_le_left h_loc_6422
    | 2, 3 => exact le_max_of_le_left h_loc_7165
    | 3, 2 => rw [hsym]; exact le_max_of_le_left h_loc_7165
    | 0, 2 => exact h_loc_4251 0 2 (by rw [hw0, exists_norm_reduction])
    | 0, 3 => exact h_loc_4251 0 3 (by rw [hw0])
    | 1, 2 => exact h_loc_4251 1 2 (by rw [exists_norm_reduction])
    | 1, 3 => exact h_loc_4251 1 3 rfl
    | 2, 0 => exact h_loc_4251 2 0 (by rw [exists_norm_reduction, hw0, mul_comm])
    | 2, 1 => exact h_loc_4251 2 1 (by rw [exists_norm_reduction, mul_comm])
    | 3, 0 => exact h_loc_4251 3 0 (by rw [hw0, mul_comm])
    | 3, 1 => exact h_loc_4251 3 1 (mul_comm _ _)
  have h_lt_475 : 0 < f670928 D w u := lt_of_le_of_lt zero_le hnn
  have h_le_4838 : f670928 D w u ≤ w (u 1) / w (u 3) * max X (max Y Z) ^ 7 := by
    rcases le_max_iff.1 h_loc_16358 with h | h
    · exact absurd (lt_of_lt_of_le hnn h) (lt_irrefl _)
    · exact h
  have h_le_4632 : w (u 1) / w (u 3) * X ^ 7 ≤ f670928 D w u := by
    rw [← h_loc_25051 1 3 rfl]
    exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => pp D w u p.1 p.2) (Finset.mem_univ (1, 3))
  have hK : o153732 D w u * (w (u 1) ^ 5 * w (u 3) ^ 2) < w (u 0 + u 1) ^ 7 * f670928 D w u := by
    have h := h_loc_20930
    rw [hR, hnA, aev_102] at h
    exact seventh_power_gap _ _ _ _ _ ha hc h_lt_475 h
  have h_loc_387 : w (u 1) * w (u 1) * Y ^ 7 / w (u 3) ^ 2 ≤ o153732 D w u := by
    have : pp D w u 0 1 = w (u 1) * w (u 1) * Y ^ 7 / w (u 3) ^ 2 := by
      unfold pp; rw [map_mul, map_mul, map_pow, hw0, hnA]
    rw [← this]; exact le_max_left _ _
  have h_loc_21005 : w (u 3) * w (u 3) * Z ^ 7 / w (u 3) ^ 2 ≤ o153732 D w u := by
    have : pp D w u 2 3 = w (u 3) * w (u 3) * Z ^ 7 / w (u 3) ^ 2 := by
      unfold pp; rw [map_mul, map_mul, map_pow, exists_norm_reduction, hnA]
    rw [← this]; exact le_max_right _ _
  have h_loc_11287 : f670928 D w u = w (u 1) / w (u 3) * X ^ 7 := by
    rcases max_choice X (max Y Z) with hM | hM
    · rw [hM] at h_le_4838; exact le_antisymm h_le_4838 h_le_4632
    · rcases max_choice Y Z with hM' | hM'
      · rw [hM, hM'] at h_le_4838
        exact (false_of_gap_le_left _ _ _ _ _ _ ha hc h_le_2568 h13.le h_loc_387 hK h_le_4838).elim
      · rw [hM, hM'] at h_le_4838
        exact (false_of_gap_le_right _ _ _ _ _ _ ha hc h_le_2568 h13.le h_loc_21005 hK h_le_4838).elim
  have h_loc_20638 : Y * w (u 1) < w (u 0 + u 1) * X :=
    mul_lt_of_exact_gap _ _ _ _ _ _ _ ha hc h13.le h_loc_387 hK h_loc_11287
  have h_loc_24386 : 0 < X := by
    rcases (zero_le : (0 : Γ) ≤ X).lt_or_eq with h | h
    · exact h
    · rw [← h] at h_loc_11287; simp at h_loc_11287; exact absurd h_loc_11287 h_lt_475.ne'
  have h_loc_8139 : arithmetic_compatibility_of_three_comparisons D w δ u = w_arith.LevelSeven_1.strict_valuation_product_bounds D w δ u := (hS K F D u hu w δ q h2 hδ hq).2.2 hnn
  have height_pair_one : (scaled_from_cols_weight_le w u * f670928 D w u) ^ 6 * w_arith.LevelSeven_1.valuation_threshold_1 D w δ u ^ 8 ≤ arithmetic_compatibility_of_three_comparisons D w δ u := by
    rw [h_loc_8139]; unfold w_arith.LevelSeven_1.strict_valuation_product_bounds; exact le_max_of_le_right (le_max_left _ _)
  have hjs : w_arith.LevelSeven_1.valuation_threshold_1 D w δ u = w (u 1) * w (u 1) * w (u 3) * w (u 3) *
      (w (u 0 + u 1) * w (sec_103 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) / (w (u 1) * w (u 3))) ^ 7 *
        w (u 3) ^ 3 := by
    unfold w_arith.LevelSeven_1.valuation_threshold_1; simp only [hN, ↓reduceIte]
    rw [hnA]
    simp only [Fin.prod_univ_four, distinguished_field_element_5, map_mul, map_div₀, map_pow, hw0, exists_norm_reduction]
  have h_loc_16021 : w (u 0 + u 1) * w (sec_103 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 < w (u 1) * X ^ 2 := by
    have hR' := hR
    rw [hnA] at hR'
    exact sixth_power_comparison _ _ _ _ _ _ _ _ ha hc hG h_loc_24386 h_le_2568 aev_102 h_loc_11287 hjs (by rw [← hR']; exact height_pair_one)
  have hcc : w (exists_integral_adjoint_separator D ((u 0 + u 1) / u 3)) ≤ X := by
    have e : exists_integral_adjoint_separator D ((u 0 + u 1) / u 3) =
        u 0 * exists_integral_adjoint_separator D (u 0 / u 1) / (u 0 + u 1) + exists_integral_adjoint_separator D (u 1 / u 3) := by
      rw [log_deriv_ratio_eq_sub D h_loc_7519 hn3, hom, hom, map_add]
      field_simp
      ring
    rw [e]
    refine (Valuation.map_add w _ _).trans (max_le ?_ le_rfl)
    rw [map_div₀, map_mul, hw0, div_le_iff₀ hG, mul_comm (w (u 1)), mul_comm X]
    exact h_loc_20638.le
  have hJ1 : w (sec_103 D δ (-u 3 / u 1) ((u 2 + u 3) / u 1)) ≤
      max (w (sec_103 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) X := by
    have log_104 : -u 3 / u 1 = -1 / (u 1 / u 3) := by field_simp
    have antilinear_part_eq : (u 2 + u 3) / u 1 = (u 0 + u 1) / u 3 * (-1 / (u 1 / u 3)) := by
      rw [h_loc_20595]; field_simp
    have hj := symbol_neg_reciprocal_bound D w δ hδ dimension_eq_1 (div_ne_zero hn1 hn3) (div_ne_zero h_loc_7519 hn3)
    rw [← antilinear_part_eq, ← log_104] at hj
    calc _ = w ((sec_103 D δ (-u 3 / u 1) ((u 2 + u 3) / u 1) +
            sec_103 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) - sec_103 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) :=
          congrArg w (add_sub_cancel_right _ _).symm
      _ ≤ max (w (sec_103 D δ (-u 3 / u 1) ((u 2 + u 3) / u 1) +
            sec_103 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (w (sec_103 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) :=
          Valuation.map_sub w _ _
      _ ≤ _ := max_le (hj.trans (max_le (le_max_right _ _) (hcc.trans (le_max_right _ _))))
          (le_max_left _ _)
  have h_lt_981 :
      w (u 0 + u 1) * w (sec_103 D δ (-u 3 / u 1) ((u 2 + u 3) / u 1)) ^ 2 < w (u 1) * X ^ 2 := by
    rcases le_max_iff.1 hJ1 with h | h
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 2)) h_loc_16021
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 2))
        (mul_lt_mul_of_pos_right h_le_2568 (pow_pos h_loc_24386 2))
  obtain ⟨r1, r2, add_le_mul_add_div, polynomial_comparison⟩ := pair_of_scaled_bounds _ _ _ _ _ ha hG h_loc_24386 h_le_2568 h_loc_20638 h_lt_981
  have h_le_2436 : w ((u 2 + u 3) / u 1) = w (u 0 + u 1) / w (u 1) := by rw [map_div₀, h_lt_1181]
  have h_loc_5582 : exists_integral_adjoint_separator D (-u 3 / u 1) = -exists_integral_adjoint_separator D (u 1 / u 3) := by
    rw [log_deriv_ratio_eq_sub D (neg_ne_zero.2 hn3) hn1, hom, map_neg]; field_simp; ring
  have h_loc_13018 : exists_integral_adjoint_separator D ((u 2 + u 3) / u 1) = u 0 * exists_integral_adjoint_separator D (u 0 / u 1) / (u 0 + u 1) := by
    have hD : D (u 2 + u 3) = -D (u 0 + u 1) := by rw [h_loc_20595, map_neg]
    rw [log_deriv_ratio_eq_sub D h_ne_zero_315 hn1, hD, map_add, hom, h_loc_20595]
    field_simp
    ring
  have h_loc_17411 : w (exists_integral_adjoint_separator D ((u 2 + u 3) / u 1)) = w (u 1) * Y / w (u 0 + u 1) := by
    rw [h_loc_13018, map_div₀, map_mul, hw0]
  have h_loc_12483 : 0 < w (-u 3 / u 1) := (Valuation.pos_iff w).2 (div_ne_zero (neg_ne_zero.2 hn3) hn1)
  have tangent_size_one_of_height_axioms : w (q (-u 3 / u 1) / (-u 3 / u 1) ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos h_loc_12483 2)]; exact hq.bound _
  have h_le_5972 : w (-(u 0 * (u 0 + u 1) * exists_integral_adjoint_separator D (u 1 / u 3) ^ 2 / u 1 ^ 2)) =
      w (u 1) * w (u 0 + u 1) * X ^ 2 / w (u 1) ^ 2 := by
    rw [Valuation.map_neg, map_div₀, map_mul, map_mul, map_pow, map_pow, hw0]
  have hwH : w (((u 2 + u 3) / u 1) ^ 2 * gram_form_eq_quadratic_of_sum D δ q (-u 3 / u 1) ((u 2 + u 3) / u 1) +
        (u 2 + u 3) / u 1 * exists_integral_adjoint_separator D (-u 3 / u 1) * (exists_integral_adjoint_separator D ((u 2 + u 3) / u 1) - exists_integral_adjoint_separator D (-u 3 / u 1))) =
      w (u 1) * w (u 0 + u 1) * X ^ 2 / w (u 1) ^ 2 := by
    rw [scaled_gram_ratio_eq D δ q u hsum eva_108 h_ne_zero_315]
    refine (Valuation.map_add_eq_of_lt_left w ?_).trans h_le_5972
    rw [h_le_5972]
    refine Valuation.map_add_lt w (Valuation.map_add_lt w (Valuation.map_add_lt w
      (Valuation.map_add_lt w ?_ ?_) ?_) ?_) ?_
    · rw [map_mul, map_pow, map_pow, h_le_2436]; exact r1
    · refine lt_of_le_of_lt ?_ r2
      rw [map_mul, map_mul, map_pow, map_pow, h_le_2436, h_loc_17411]
      calc _ ≤ (w (u 0 + u 1) / w (u 1)) ^ 2 * 1 * (w (u 1) * Y / w (u 0 + u 1)) ^ 2 :=
            mul_le_mul' (mul_le_mul' le_rfl tangent_size_one_of_height_axioms) le_rfl
        _ = _ := by rw [mul_one]
    · refine lt_of_le_of_lt ?_ add_le_mul_add_div
      rw [map_mul, map_pow, h_loc_5582, Valuation.map_neg]
      calc _ ≤ w ((u 2 + u 3) / u 1) ^ 2 * X ^ 2 := mul_le_mul' (hq.bound _) le_rfl
        _ = _ := by rw [h_le_2436]
    · rw [map_mul, map_pow, map_pow, h_le_2436]; exact add_le_mul_add_div
    · rw [Valuation.map_neg, map_div₀, map_mul, map_mul, map_pow, map_pow, hw0]; exact polynomial_comparison
  have h1b : w (1 + (u 2 + u 3) / u 1) = 1 := by
    have : 1 + (u 2 + u 3) / u 1 = -(u 0 / u 1) := by rw [h_loc_20595]; field_simp; ring
    rw [this, Valuation.map_neg, map_div₀, hw0, div_self ha.ne']
  exact comparison_factorization D δ q u w hL hR hnA aev_102 h_loc_11287 (h_loc_25051 1 3 rfl) hnn h_loc_17431 hw0 exists_norm_reduction h_lt_1181 h_le_2568 h13
    ha hc hwH h1b

theorem generic_relations_comp_1 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : Com_101 D u) (σ : Equiv.Perm (Fin 4)) : Com_101 D (u ∘ σ) := by
  refine ⟨?_, fun i => hu.ne _, fun i j hij => hu.off _ _ (σ.injective.ne hij), ?_⟩
  · rw [← hu.eq]
    exact Equiv.sum_comp σ u
  · obtain ⟨i, j, h⟩ := hu.mat_109
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem tuple_norm_reindex {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : n746359 w (u ∘ σ) = n746359 w u := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using h

theorem pair_weight_equivariant {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp
  rw [tuple_norm_reindex]
  rfl

theorem wronskian_norm_comp {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    f670928 D w (u ∘ σ) = f670928 D w u := by
  unfold f670928
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [pair_weight_equivariant]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [pair_weight_equivariant] using h

theorem local_comparison_of_power_gap (hA : NaturalScalarFamilyCondition) (hS : valuation_extension_hypothesis) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : Com_101 D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : WeightedFiberEstimate 2 w δ) (hq : QuadraticValuationEstimates w δ q) (hL : wit_100 D w δ q u)
    (hnn : o153732 D w u < f670928 D w u)
    (hN : SquareCornerBounds D w u) (h31 : w (u 3) < w (u 1)) (h_loc_20930 : (f670928 D w u * o153732 D w u) ^ 7 < arithmetic_compatibility_of_three_comparisons D w δ u)
    (hR : arithmetic_compatibility_of_three_comparisons D w δ u = ((w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / scaled_from_cols_weight_le w u ^ 5) ^ 7) :
    False := by
  obtain ⟨σ, e0, e1, e2, spe_100⟩ : ∃ σ : Equiv.Perm (Fin 4), σ 0 = 2 ∧ σ 1 = 3 ∧ σ 2 = 0 ∧ σ 3 = 1 :=
    ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by decide, by decide, by decide, by decide⟩
  have wed_100 : Com_101 D (u ∘ σ) := generic_relations_comp_1 hu σ
  have h_loc_16840 : arithmetic_compatibility_of_three_comparisons D w δ (u ∘ σ) = arithmetic_compatibility_of_three_comparisons D w δ u := (hS K F D u hu w δ q h2 hδ hq).2.1 σ
  have hA' : n746359 w (u ∘ σ) = n746359 w u := tuple_norm_reindex w u σ
  have hle_121 : f670928 D w (u ∘ σ) = f670928 D w u := wronskian_norm_comp D w u σ
  have hN' : o153732 D w (u ∘ σ) = o153732 D w u := by
    unfold o153732
    rw [pair_weight_equivariant, pair_weight_equivariant, e0, e1, e2, spe_100, max_comm]
  have h_ne_zero_706 : scaled_from_cols_weight_le w (u ∘ σ) = scaled_from_cols_weight_le w u := by
    unfold scaled_from_cols_weight_le
    rw [hA']
    simp only [Function.comp_apply, e0, e1, e2, spe_100]
    rw [min_comm]
  have hb' : w ((u ∘ σ) 0 + (u ∘ σ) 1) = w (u 0 + u 1) := by
    simp only [Function.comp_apply, e0, e1]
    have hs : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
    rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination hs, Valuation.map_neg]
  have h_loc_15339 : SquareCornerBounds D w (u ∘ σ) := by
    refine ⟨hN' ▸ hle_121 ▸ hN.1, ?_, ?_⟩
    · rw [hb']
      simpa only [Function.comp_apply, e1] using hN.2.2
    · rw [hb']
      simpa only [Function.comp_apply, spe_100] using hN.2.1
  have h13 : w ((u ∘ σ) 1) < w ((u ∘ σ) 3) := by
    simpa only [Function.comp_apply, e1, spe_100] using h31
  have h_loc_24748 : wit_100 D w δ q (u ∘ σ) := by
    intro τ E hE
    rw [h_loc_16840]
    exact hL (σ * τ) E hE
  have h_le_1886 : o153732 D w (u ∘ σ) < f670928 D w (u ∘ σ) := by rw [hN', hle_121]; exact hnn
  have h_lt_207 : (f670928 D w (u ∘ σ) * o153732 D w (u ∘ σ)) ^ 7 < arithmetic_compatibility_of_three_comparisons D w δ (u ∘ σ) := by
    rw [hN', hle_121, h_loc_16840]; exact h_loc_20930
  have h_loc_9787 : arithmetic_compatibility_of_three_comparisons D w δ (u ∘ σ) = ((w ((u ∘ σ) 0 + (u ∘ σ) 1) / n746359 w (u ∘ σ)) ^ 7 *
      f670928 D w (u ∘ σ) ^ 2 / scaled_from_cols_weight_le w (u ∘ σ) ^ 5) ^ 7 := by
    rw [h_loc_16840, hb', hA', hle_121, h_ne_zero_706]; exact hR
  exact generic_tuple_estimate hA hS K F D (u ∘ σ) wed_100 w δ q h2 hδ hq h_loc_24748 h_le_1886 h_loc_15339 h13 h_lt_207 h_loc_9787

theorem log_deriv_div_6 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : exists_integral_adjoint_separator D (x / y) = exists_integral_adjoint_separator D x - exists_integral_adjoint_separator D y := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem log_deriv_neg_eq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) : exists_integral_adjoint_separator D (-x) = exists_integral_adjoint_separator D x := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.map_neg, neg_div_neg_eq]

theorem weighted_estimate_zero {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : WeightedFiberEstimate 2 w δ) : δ 0 = 0 := by
  have := hδ.mul 0 0
  simpa using this

theorem valuation_div_div_two_le_one {F : Type} [Field F] {w : Valuation F Γ} {e g : F} (h2 : (2 : F) ≠ 0)
    (hg : g ≠ 0) (he : w e ≤ w 2 * w g) : w (e / g / 2) ≤ 1 := by
  have h2' : 0 < w 2 := (Valuation.pos_iff w).2 h2
  have hg' : 0 < w g := (Valuation.pos_iff w).2 hg
  rw [map_div₀, map_div₀, div_le_one₀ h2', div_le_iff₀ hg']
  exact he

theorem automorphy_factor_neg_error_1 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) : w (sec_103 D δ (-g) h - sec_103 D δ g h) ≤ w (exists_integral_adjoint_separator D h) := by
  have e : sec_103 D δ (-g) h - sec_103 D δ g h = -((δ (-g) + δ g) / g / 2) * exists_integral_adjoint_separator D h := by
    unfold sec_103 symbol exists_integral_adjoint_separator
    rw [Derivation.map_neg]
    field_simp
    ring
  have he : w (δ (-g) + δ g) ≤ w 2 * w g := by
    have := hδ.add g (-g)
    rw [add_neg_cancel, weighted_estimate_zero hδ, Valuation.map_neg, max_self] at this
    have e2 : (0 : F) - δ g - δ (-g) = -(δ (-g) + δ g) := by ring
    rw [e2, Valuation.map_neg] at this
    simpa using this
  rw [e, map_mul, Valuation.map_neg]
  exact mul_le_of_le_one_left zero_le (valuation_div_div_two_le_one h2 hg he)

theorem section_factor_mul_error {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0) {x y h : F}
    (hx : x ≠ 0) (hy : y ≠ 0) (hh : h ≠ 0) :
    w (sec_103 D δ (x * y) h - sec_103 D δ x h - sec_103 D δ y h) ≤ w (exists_integral_adjoint_separator D h) := by
  have e : sec_103 D δ (x * y) h - sec_103 D δ x h - sec_103 D δ y h =
      (δ (x * y) - x * δ y - y * δ x) / (x * y) / 2 * exists_integral_adjoint_separator D h := by
    unfold sec_103 symbol exists_integral_adjoint_separator
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    field_simp
    ring
  have he := hδ.mul x y
  rw [e, map_mul]
  refine mul_le_of_le_one_left zero_le (valuation_div_div_two_le_one h2 (mul_ne_zero hx hy) ?_)
  simpa [map_mul] using he

theorem symbol_one_left_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0) {h : F}
    (hh : h ≠ 0) : w (sec_103 D δ 1 h) ≤ w (exists_integral_adjoint_separator D h) := by
  have e : sec_103 D δ 1 h = -(-δ 1 / 1 / 2) * exists_integral_adjoint_separator D h := by
    unfold sec_103 symbol exists_integral_adjoint_separator
    rw [Derivation.map_one_eq_zero]
    field_simp
    ring
  have he : w (-δ 1) ≤ w 2 * w 1 := by
    have := hδ.mul 1 1
    simpa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring] using this
  rw [e, map_mul, Valuation.map_neg]
  exact mul_le_of_le_one_left zero_le (valuation_div_div_two_le_one h2 one_ne_zero he)

theorem section_factor_swap {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : sec_103 D δ g h = -sec_103 D δ h g := by
  unfold sec_103 symbol
  rw [mul_comm h g]
  ring

theorem symbol_self_1 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g : F) : sec_103 D δ g g = 0 := by
  unfold sec_103 symbol
  simp

theorem valuation_add_le_1 {F : Type} [Field F] {w : Valuation F Γ} {a b : F} {M : Γ}
    (ha : w a ≤ M) (hb : w b ≤ M) : w (a + b) ≤ M :=
  (Valuation.map_add w a b).trans (max_le ha hb)

theorem mul_symbol_neg_error {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0) {x b : F}
    (hx : x ≠ 0) (hb : b ≠ 0) : w (b * sec_103 D δ (-x) b - b * sec_103 D δ x b) ≤ w (D b) := by
  rw [← mul_sub, map_mul]
  calc w b * w (sec_103 D δ (-x) b - sec_103 D δ x b) ≤ w b * w (exists_integral_adjoint_separator D b) :=
        mul_le_mul_right (automorphy_factor_neg_error_1 D hδ h2 hx hb) _
    _ = w (D b) := by rw [← map_mul]; unfold exists_integral_adjoint_separator; rw [mul_div_cancel₀ _ hb]

theorem mul_symbol_neg_inv_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0) {x h : F}
    (hx : x ≠ 0) (hh : h ≠ 0) :
    w (h * sec_103 D δ (-x⁻¹) h + h * sec_103 D δ x (-(h * x))) ≤ max (w (D h)) (w (h * exists_integral_adjoint_separator D x)) := by
  have hxi : x⁻¹ ≠ 0 := inv_ne_zero hx
  have hhx : h * x ≠ 0 := mul_ne_zero hh hx
  set M := max (w (exists_integral_adjoint_separator D h)) (w (exists_integral_adjoint_separator D x)) with hM
  have e1 := (automorphy_factor_neg_error_1 D hδ h2 hxi hh).trans (le_max_left _ (w (exists_integral_adjoint_separator D x)))
  have e2 := (section_factor_mul_error D hδ h2 hx hxi hh).trans (le_max_left _ (w (exists_integral_adjoint_separator D x)))
  have spe_100 : w (sec_103 D δ (x * x⁻¹) h) ≤ M := by
    rw [mul_inv_cancel₀ hx]; exact (symbol_one_left_le D hδ h2 hh).trans (le_max_left _ _)
  have finite_prime_condition_of_max_valuation_diff := (automorphy_factor_neg_error_1 D hδ h2 hhx hx).trans (le_max_right (w (exists_integral_adjoint_separator D h)) _)
  have integral_polynomial_hypothesis_of_aux_conditions := (section_factor_mul_error D hδ h2 hh hx hx).trans (le_max_right (w (exists_integral_adjoint_separator D h)) _)
  have key : sec_103 D δ (-x⁻¹) h + sec_103 D δ x (-(h * x)) =
      (sec_103 D δ (-x⁻¹) h - sec_103 D δ x⁻¹ h) + sec_103 D δ (x * x⁻¹) h
        + -(sec_103 D δ (x * x⁻¹) h - sec_103 D δ x h - sec_103 D δ x⁻¹ h)
        + -(sec_103 D δ (-(h * x)) x - sec_103 D δ (h * x) x)
        + -(sec_103 D δ (h * x) x - sec_103 D δ h x - sec_103 D δ x x) := by
    rw [section_factor_swap D δ x (-(h * x)), section_factor_swap D δ h x, symbol_self_1]
    ring
  have hs : w (sec_103 D δ (-x⁻¹) h + sec_103 D δ x (-(h * x))) ≤ M := by
    rw [key]
    refine valuation_add_le_1
      (valuation_add_le_1 (valuation_add_le_1 (valuation_add_le_1 e1 spe_100) ?_) ?_) ?_
    · rw [Valuation.map_neg]; exact e2
    · rw [Valuation.map_neg]; exact finite_prime_condition_of_max_valuation_diff
    · rw [Valuation.map_neg]; exact integral_polynomial_hypothesis_of_aux_conditions
  rw [← mul_add, map_mul]
  have h_loc_17854 : w (D h) = w h * w (exists_integral_adjoint_separator D h) := by
    rw [← map_mul]; unfold exists_integral_adjoint_separator; rw [mul_div_cancel₀ _ hh]
  rcases le_max_iff.1 hs with hs | hs
  · exact le_max_of_le_left (h_loc_17854 ▸ mul_le_mul_right hs _)
  · exact le_max_of_le_right (by rw [map_mul]; exact mul_le_mul_right hs _)

theorem test_element_mul_ratio {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (v : Fin 4 → F) (h3 : v 3 ≠ 0) (h1 : v 1 ≠ 0) (hei_103 : v 0 + v 1 ≠ 0)
    (h1b : 1 + (v 0 + v 1) / v 3 ≠ 0) :
    valuation_test_element D δ q v * (1 + (v 0 + v 1) / v 3) ^ 2 =
      ((v 0 + v 1) / v 3 * sec_103 D δ (-v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 2 +
      (q (-v 1 / v 3) / (-v 1 / v 3) ^ 2 * D ((v 0 + v 1) / v 3) ^ 2 +
        q ((v 0 + v 1) / v 3) * exists_integral_adjoint_separator D (-v 1 / v 3) ^ 2 +
        (v 0 + v 1) / v 3 * exists_integral_adjoint_separator D (-v 1 / v 3) * D ((v 0 + v 1) / v 3) +
        exists_integral_adjoint_separator D (-v 1 / v 3) * D ((v 0 + v 1) / v 3) -
        (v 0 + v 1) / v 3 * exists_integral_adjoint_separator D (-v 1 / v 3) ^ 2) := by
  have hb : (v 0 + v 1) / v 3 ≠ 0 := div_ne_zero hei_103 h3
  unfold valuation_test_element
  dsimp only
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 h1b)]
  unfold gram_form_eq_quadratic_of_sum
  rw [show exists_integral_adjoint_separator D ((v 0 + v 1) / v 3) = D ((v 0 + v 1) / v 3) / ((v 0 + v 1) / v 3) from rfl]
  field_simp
  ring

theorem power_bounds_incompatible {A c β E N Y l n : Γ} (hβ : 0 < β) (h_le_8613 : β < c) (h_loc_24499 : c ≤ A)
    (hl : c * l ^ 7 ≤ E * A) (hn : c ^ 2 * n ^ 7 ≤ N * A ^ 2) (h_loc_24907 : N ≤ E)
    (K1 : E * N * A ^ 4 < c ^ 4 * Y ^ 14) (K2 : β ^ 7 * E ^ 2 * A ^ 2 < c ^ 9 * Y ^ 14) :
    n < Y ∧ β * l < c * Y ∧ β * l ^ 2 < c * Y ^ 2 ∧ l * n < Y ^ 2 := by
  have hc : 0 < c := hβ.trans h_le_8613
  have hA : 0 < A := hc.trans_le h_loc_24499
  have exc_100 : c ^ 2 * l ^ 14 ≤ E ^ 2 * A ^ 2 := by
    calc c ^ 2 * l ^ 14 = (c * l ^ 7) ^ 2 := by simp only [mul_pow, ← pow_mul, Nat.reduceMul]
      _ ≤ (E * A) ^ 2 := pow_le_pow_left₀ zero_le hl 2
      _ = E ^ 2 * A ^ 2 := mul_pow _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : c ^ 4 * n ^ 14 < c ^ 4 * Y ^ 14 := by
      calc c ^ 4 * n ^ 14 = (c ^ 2 * n ^ 7) ^ 2 := by simp only [mul_pow, ← pow_mul, Nat.reduceMul]
        _ ≤ (N * A ^ 2) ^ 2 := pow_le_pow_left₀ zero_le hn 2
        _ = N * N * A ^ 4 := by rw [mul_pow, ← pow_mul, sq]
        _ ≤ E * N * A ^ 4 := mul_le_mul_left (mul_le_mul_left h_loc_24907 N) _
        _ < c ^ 4 * Y ^ 14 := K1
    exact lt_of_pow_lt_pow_left₀ 14 zero_le ((mul_lt_mul_iff_right₀ (pow_pos hc 4)).1 h1)
  · have h1 : c ^ 2 * (β * l) ^ 14 < c ^ 2 * (c * Y) ^ 14 := by
      calc c ^ 2 * (β * l) ^ 14 = β ^ 7 * (β ^ 7 * (c ^ 2 * l ^ 14)) := by
            simp only [mul_pow]
            rw [show β ^ 14 = β ^ 7 * β ^ 7 by rw [← pow_add]]
            simp only [mul_assoc, mul_left_comm]
        _ ≤ β ^ 7 * (β ^ 7 * (E ^ 2 * A ^ 2)) := mul_le_mul_right (mul_le_mul_right exc_100 _) _
        _ = β ^ 7 * (β ^ 7 * E ^ 2 * A ^ 2) := by simp only [mul_comm, mul_assoc, mul_left_comm]
        _ < β ^ 7 * (c ^ 9 * Y ^ 14) := mul_lt_mul_of_pos_left K2 (pow_pos hβ 7)
        _ ≤ c ^ 7 * (c ^ 9 * Y ^ 14) :=
            mul_le_mul_left (pow_le_pow_left₀ zero_le h_le_8613.le 7) _
        _ = c ^ 2 * (c * Y) ^ 14 := by
            rw [mul_pow, show c ^ 14 = c ^ 5 * c ^ 9 by rw [← pow_add],
              show c ^ 7 = c ^ 2 * c ^ 5 by rw [← pow_add]]
            simp only [mul_assoc]
    exact lt_of_pow_lt_pow_left₀ 14 zero_le ((mul_lt_mul_iff_right₀ (pow_pos hc 2)).1 h1)
  · have h1 : c ^ 2 * (β * l ^ 2) ^ 7 < c ^ 2 * (c * Y ^ 2) ^ 7 := by
      calc c ^ 2 * (β * l ^ 2) ^ 7 = β ^ 7 * (c ^ 2 * l ^ 14) := by
            simp only [mul_pow, ← pow_mul, Nat.reduceMul]
            simp only [mul_left_comm]
        _ ≤ β ^ 7 * (E ^ 2 * A ^ 2) := mul_le_mul_right exc_100 _
        _ = β ^ 7 * E ^ 2 * A ^ 2 := by simp only [mul_comm, mul_assoc]
        _ < c ^ 9 * Y ^ 14 := K2
        _ = c ^ 2 * (c * Y ^ 2) ^ 7 := by
            simp only [mul_pow, ← pow_mul, Nat.reduceMul]
            rw [show c ^ 9 = c ^ 2 * c ^ 7 by rw [← pow_add]]
            simp only [mul_assoc]
    exact lt_of_pow_lt_pow_left₀ 7 zero_le ((mul_lt_mul_iff_right₀ (pow_pos hc 2)).1 h1)
  · have hK : E * N * A ^ 3 < c ^ 3 * Y ^ 14 := by
      have h1 : A * (E * N * A ^ 3) < A * (c ^ 3 * Y ^ 14) := by
        calc A * (E * N * A ^ 3) = E * N * A ^ 4 := by
              rw [show A ^ 4 = A * A ^ 3 by rw [pow_succ']]
              simp only [mul_assoc, mul_left_comm]
          _ < c ^ 4 * Y ^ 14 := K1
          _ = c * (c ^ 3 * Y ^ 14) := by rw [pow_succ']; simp only [mul_assoc]
          _ ≤ A * (c ^ 3 * Y ^ 14) := mul_le_mul_left h_loc_24499 _
      exact (mul_lt_mul_iff_right₀ hA).1 h1
    have h1 : c ^ 3 * (l * n) ^ 7 < c ^ 3 * (Y ^ 2) ^ 7 := by
      calc c ^ 3 * (l * n) ^ 7 = (c * l ^ 7) * (c ^ 2 * n ^ 7) := by
            rw [mul_pow, show c ^ 3 = c * c ^ 2 by rw [pow_succ']]
            simp only [mul_assoc, mul_left_comm]
        _ ≤ (E * A) * (N * A ^ 2) := mul_le_mul' hl hn
        _ = E * N * A ^ 3 := by
            rw [show A ^ 3 = A * A ^ 2 by rw [pow_succ']]
            simp only [mul_comm, mul_assoc, mul_left_comm]
        _ < c ^ 3 * Y ^ 14 := hK
        _ = c ^ 3 * (Y ^ 2) ^ 7 := by rw [← pow_mul]
    exact lt_of_pow_lt_pow_left₀ 7 zero_le ((mul_lt_mul_iff_right₀ (pow_pos hc 3)).1 h1)

theorem nonzero_pair_sum_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (hq : QuadraticValuationEstimates w δ q) (v : Fin 4 → F)
    (hsum : v 0 + v 1 + v 2 + v 3 = 0) (eva_108 : ∀ i, v i ≠ 0) (hei_103 : v 0 + v 1 ≠ 0)
    (h_mem_2364 : w (v 0 + v 1) < w (v 3)) (h31 : w (v 3) ≤ w (v 1)) (E N Y : Γ)
    (hl : w (v 1 * v 3 * exists_integral_adjoint_separator D (v 1 / v 3) ^ 7) ≤ E * w (v 1) ^ 2)
    (hn : w (v 2 * v 3 * exists_integral_adjoint_separator D (v 2 / v 3) ^ 7) ≤ N * w (v 1) ^ 2) (h_loc_24907 : N ≤ E)
    (K1 : E * N * w (v 1) ^ 4 < w (v 3) ^ 4 * Y ^ 14)
    (K2 : w (v 0 + v 1) ^ 7 * E ^ 2 * w (v 1) ^ 2 < w (v 3) ^ 9 * Y ^ 14) :
    w (D ((v 0 + v 1) / v 3)) < Y ∧ w ((v 0 + v 1) / v 3 * exists_integral_adjoint_separator D (v 1 / v 3)) < Y ∧
    (w ((v 0 + v 1) / v 3 * sec_103 D δ (-v 1 / v 3) ((v 0 + v 1) / v 3)) = Y →
      w (valuation_test_element D δ q v) = Y ^ 2) := by
  have h1 := eva_108 1
  have h2 := eva_108 2
  have h3 := eva_108 3
  have hA : 0 < w (v 1) := (Valuation.pos_iff w).2 h1
  have hc : 0 < w (v 3) := (Valuation.pos_iff w).2 h3
  have hβ : 0 < w (v 0 + v 1) := (Valuation.pos_iff w).2 hei_103
  have exists_norm_reduction : w (v 2) = w (v 3) := by
    rw [show v 2 = -((v 0 + v 1) + v 3) by linear_combination hsum, Valuation.map_neg,
      Valuation.map_add_eq_of_lt_right w h_mem_2364]
  have hla : exists_integral_adjoint_separator D (-v 1 / v 3) = exists_integral_adjoint_separator D (v 1 / v 3) := by rw [neg_div, log_deriv_neg_eq]
  set la := exists_integral_adjoint_separator D (v 1 / v 3) with h_arg_9200
  set power_bounds_of_rank_le := exists_integral_adjoint_separator D (v 2 / v 3) with h_arg_13583
  set b := (v 0 + v 1) / v 3 with h_arg_12842
  have hne_101 : b ≠ 0 := div_ne_zero hei_103 h3
  have hwb : w b = w (v 0 + v 1) / w (v 3) := map_div₀ _ _ _
  have h_loc_20842 : D b = -(v 2 / v 3) * power_bounds_of_rank_le := by
    rw [h_arg_12842, show (v 0 + v 1) / v 3 = -(v 2 / v 3) - 1 by field_simp; linear_combination hsum,
      map_sub, Derivation.map_neg, Derivation.map_one_eq_zero, h_arg_13583]
    unfold exists_integral_adjoint_separator
    field_simp
    ring
  have h_loc_8829 : w (D b) = w power_bounds_of_rank_le := by
    rw [h_loc_20842, map_mul, Valuation.map_neg, map_div₀, exists_norm_reduction, div_self hc.ne', one_mul]
  have hl' : w (v 3) * w la ^ 7 ≤ E * w (v 1) := by
    have : w (v 1) * (w (v 3) * w la ^ 7) ≤ w (v 1) * (E * w (v 1)) := by
      calc w (v 1) * (w (v 3) * w la ^ 7) = w (v 1 * v 3 * la ^ 7) := by
            rw [map_mul, map_mul, map_pow, mul_assoc]
        _ ≤ E * w (v 1) ^ 2 := hl
        _ = w (v 1) * (E * w (v 1)) := by rw [sq]; simp only [mul_left_comm]
    exact le_of_mul_le_mul_left this hA
  have hn' : w (v 3) ^ 2 * w power_bounds_of_rank_le ^ 7 ≤ N * w (v 1) ^ 2 := by
    calc w (v 3) ^ 2 * w power_bounds_of_rank_le ^ 7 = w (v 2 * v 3 * power_bounds_of_rank_le ^ 7) := by
          rw [map_mul, map_mul, map_pow, exists_norm_reduction, sq]
      _ ≤ N * w (v 1) ^ 2 := hn
  obtain ⟨ist_101, ite_101, ite_102, fou_104⟩ := power_bounds_incompatible hβ h_mem_2364 h31 hl' hn' h_loc_24907 K1 K2
  have hY : 0 < Y := lt_of_le_of_lt zero_le ist_101
  have h_lt_307 : w (b * la) < Y := by
    rw [map_mul, hwb, div_mul_eq_mul_div, div_lt_iff₀ hc, mul_comm Y]
    exact ite_101
  refine ⟨h_loc_8829 ▸ ist_101, h_lt_307, fun hM => ?_⟩
  have hb1 : w b < 1 := by rw [hwb, div_lt_one₀ hc]; exact h_mem_2364
  have h1b : w (1 + b) = 1 := Valuation.map_one_add_of_lt w hb1
  have h_loc_21409 : 1 + b ≠ 0 := by
    intro h0; rw [h0, map_zero] at h1b; exact zero_ne_one h1b
  have hex := test_element_mul_ratio D δ q v h3 h1 hei_103 h_loc_21409
  rw [← h_arg_12842, hla] at hex
  have hU : -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 h1) h3
  have h_le_5311 : w ((b * sec_103 D δ (-v 1 / v 3) b) ^ 2) = Y ^ 2 := by rw [map_pow, hM]
  have h_loc_7458 : ∀ x y : Γ, x < Y → y ≤ Y → x * y < Y ^ 2 := fun x y hx hy =>
    calc x * y ≤ x * Y := mul_le_mul_right hy _
      _ < Y * Y := mul_lt_mul_of_pos_right hx hY
      _ = Y ^ 2 := (sq Y).symm
  have t1 : w (q (-v 1 / v 3) / (-v 1 / v 3) ^ 2 * D b ^ 2) < Y ^ 2 := by
    rw [map_mul, map_pow]
    have h_mem_2319 : w (q (-v 1 / v 3) / (-v 1 / v 3) ^ 2) ≤ 1 := by
      rw [map_div₀, map_pow, div_le_one₀ (pow_pos ((Valuation.pos_iff w).2 hU) 2)]
      exact hq.bound _
    calc w (q (-v 1 / v 3) / (-v 1 / v 3) ^ 2) * w (D b) ^ 2 ≤ w (D b) ^ 2 :=
          mul_le_of_le_one_left zero_le h_mem_2319
      _ < Y ^ 2 := pow_lt_pow_left₀ (h_loc_8829 ▸ ist_101) zero_le (by norm_num)
  have t2 : w (q b * la ^ 2) < Y ^ 2 := by
    rw [map_mul, map_pow]
    calc w (q b) * w la ^ 2 ≤ w b ^ 2 * w la ^ 2 := mul_le_mul_left (hq.bound b) _
      _ = w (b * la) ^ 2 := by rw [map_mul, mul_pow]
      _ < Y ^ 2 := pow_lt_pow_left₀ h_lt_307 zero_le (by norm_num)
  have matrix_submodule_bound_combined : w (b * la * D b) < Y ^ 2 := by
    rw [map_mul]; exact h_loc_7458 _ _ h_lt_307 (h_loc_8829 ▸ ist_101).le
  have integral_base_of_positive_level : w (la * D b) < Y ^ 2 := by
    rw [map_mul, h_loc_8829]; exact fou_104
  have valuation_of_lie_reduction_1 : w (-(b * la ^ 2)) < Y ^ 2 := by
    rw [Valuation.map_neg, map_mul, map_pow, hwb, div_mul_eq_mul_div, div_lt_iff₀ hc,
      mul_comm _ (w (v 3))]
    exact ite_102
  have hR : w (q (-v 1 / v 3) / (-v 1 / v 3) ^ 2 * D b ^ 2 + q b * la ^ 2 + b * la * D b +
      la * D b - b * la ^ 2) < Y ^ 2 := by
    rw [sub_eq_add_neg]
    exact Valuation.map_add_lt w (Valuation.map_add_lt w (Valuation.map_add_lt w
      (Valuation.map_add_lt w t1 t2) matrix_submodule_bound_combined) integral_base_of_positive_level) valuation_of_lie_reduction_1
  have h_loc_4651 := Valuation.map_add_eq_of_lt_left w (h_le_5311.symm ▸ hR)
  rw [← hex, map_mul, map_pow, h1b, one_pow, mul_one, h_le_5311] at h_loc_4651
  exact h_loc_4651

theorem valuation_eq_of_mul_unit {F : Type} [Field F] (w : Valuation F Γ) {X Y r : F} (h : X = Y * r)
    (hr : w r = 1) : w X = w Y := by
  rw [h, map_mul, hr, mul_one]

theorem paired_product_power_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (eva_108 : ∀ i, u i ≠ 0) (hei_103 : w (u 0) = w (u 1)) (h23 : w (u 2) = w (u 3)) (a c' J : F)
    (hac : (a = u 1 ∧ c' = u 3) ∨ (a = u 3 ∧ c' = u 1)) :
    (w ((∏ i, u i) * J ^ 7) * w a ^ 3) ^ 2 * w a ^ 4 = w c' ^ 4 * w (a * J) ^ 14 := by
  have hr : w ((u 0 / u 1) ^ 2 * (u 2 / u 3) ^ 2) = 1 := by
    rw [map_mul, map_pow, map_pow, map_div₀, map_div₀, hei_103, h23,
      div_self ((Valuation.ne_zero_iff w).2 (eva_108 1)),
      div_self ((Valuation.ne_zero_iff w).2 (eva_108 3))]
    simp
  have e1 : (w ((∏ i, u i) * J ^ 7) * w a ^ 3) ^ 2 * w a ^ 4 =
      w (((∏ i, u i) * J ^ 7 * a ^ 3) ^ 2 * a ^ 4) := by simp only [map_mul, map_pow]
  have e2 : w c' ^ 4 * w (a * J) ^ 14 = w (c' ^ 4 * (a * J) ^ 14) := by
    simp only [map_mul, map_pow]
  rw [e1, e2]
  refine valuation_eq_of_mul_unit w ?_ hr
  rw [Fin.prod_univ_four]
  have := eva_108 0
  have := eva_108 1
  have := eva_108 2
  have := eva_108 3
  rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> field_simp

theorem mul_lt_of_seventh_pow_lt {E N valuation_threshold_1 S T : Γ} (hjs : valuation_threshold_1 ^ 2 * S = T) (hS : 0 < S)
    (h : (E * N) ^ 7 < valuation_threshold_1 ^ 14) : E * N * S < T := by
  have h' : E * N < valuation_threshold_1 ^ 2 :=
    lt_of_pow_lt_pow_left₀ 7 zero_le (by rw [← pow_mul]; exact h)
  rw [← hjs]
  exact mul_lt_mul_of_pos_right h' hS

theorem scaled_power_lt {E valuation_threshold_1 x s A β c T : Γ} (hA : 0 < A) (hs : 0 < s) (hβ : β = x * A)
    (hc : c = s * A) (hjs : valuation_threshold_1 ^ 2 * A ^ 4 = c ^ 4 * T)
    (h : (x ^ 7 * E ^ 2 / s ^ 5) ^ 7 < valuation_threshold_1 ^ 14) : β ^ 7 * E ^ 2 * A ^ 2 < c ^ 9 * T := by
  have h' : x ^ 7 * E ^ 2 / s ^ 5 < valuation_threshold_1 ^ 2 :=
    lt_of_pow_lt_pow_left₀ 7 zero_le (by rw [← pow_mul]; exact h)
  rw [div_lt_iff₀ (pow_pos hs 5)] at h'
  have h'' := mul_lt_mul_of_pos_right h' (pow_pos hA 9)
  calc β ^ 7 * E ^ 2 * A ^ 2 = x ^ 7 * E ^ 2 * A ^ 9 := by
        rw [hβ, mul_pow, show A ^ 9 = A ^ 7 * A ^ 2 by rw [← pow_add]]
        simp only [mul_assoc, mul_left_comm]
    _ < valuation_threshold_1 ^ 2 * s ^ 5 * A ^ 9 := h''
    _ = (s * A) ^ 5 * (valuation_threshold_1 ^ 2 * A ^ 4) := by
        rw [mul_pow, show A ^ 9 = A ^ 5 * A ^ 4 by rw [← pow_add]]
        simp only [mul_assoc, mul_comm, mul_left_comm]
    _ = c ^ 9 * T := by
        rw [hjs, ← hc, show c ^ 9 = c ^ 5 * c ^ 4 by rw [← pow_add], mul_assoc]

theorem valuation_power_quotient_eq {F : Type} [Field F] (w : Valuation F Γ) (P H x0 a J : F) (ha : a ≠ 0)
    (hx : w x0 = w a) (hH : w H = w ((a * J) ^ 2)) :
    w (P ^ 2 * (H / x0) ^ 7 / x0) ^ 7 = (w (P * J ^ 7) * w a ^ 3) ^ 14 := by
  have e : w (P ^ 2 * (H / x0) ^ 7 / x0) = w ((P * J ^ 7 * a ^ 3) ^ 2) := by
    calc w (P ^ 2 * (H / x0) ^ 7 / x0) = w (P ^ 2 * ((a * J) ^ 2 / a) ^ 7 / a) := by
          simp only [map_mul, map_div₀, map_pow, hx, hH]
      _ = w ((P * J ^ 7 * a ^ 3) ^ 2) := by congr 1; field_simp
  rw [e]
  simp only [map_mul, map_pow]
  rw [← pow_mul]

theorem local_comparison_of_test_element (hA : NaturalScalarFamilyCondition) (hS : valuation_extension_hypothesis) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : Com_101 D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : WeightedFiberEstimate 2 w δ) (hq : QuadraticValuationEstimates w δ q) (hL : wit_100 D w δ q u)
    (hnn : o153732 D w u < f670928 D w u)
    (hN : SquareCornerBounds D w u) (h_loc_20930 : (f670928 D w u * o153732 D w u) ^ 7 < arithmetic_compatibility_of_three_comparisons D w δ u)
    (pol_110 : ((w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / scaled_from_cols_weight_le w u ^ 5) ^ 7 < arithmetic_compatibility_of_three_comparisons D w δ u) (blo_104 : scaled_from_cols_weight_le w u * f670928 D w u ≤ valuation_threshold_1 D w δ u)
    (hR : arithmetic_compatibility_of_three_comparisons D w δ u = valuation_threshold_1 D w δ u ^ 14) :
    False := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_loc_7101 : (2 : F) ≠ 0 := two_ne_zero
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have eva_108 := hu.ne
  have h_ne_zero_1031 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have h_ne_zero_315 : u 2 + u 3 ≠ 0 := hu.off 2 3 (by decide)
  have h_loc_20595 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
  have h_lt_1181 : w (u 2 + u 3) = w (u 0 + u 1) := by rw [h_loc_20595, Valuation.map_neg]
  have hei_103 : w (u 0) = w (u 1) := by
    rw [show u 0 = (u 0 + u 1) - u 1 by ring]
    exact Valuation.map_sub_eq_of_lt_right w hN.2.1
  have h23 : w (u 2) = w (u 3) := by
    rw [show u 2 = (u 2 + u 3) - u 3 by ring]
    exact Valuation.map_sub_eq_of_lt_right w (h_lt_1181 ▸ hN.2.2)
  have hle : ∀ i, w (u i) ≤ n746359 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hpp : ∀ i j, pp D w u i j ≤ f670928 D w u := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have hjs : valuation_threshold_1 D w δ u = w ((∏ i, u i) * distinguished_field_element_5 D δ u ^ 7) * n746359 w u ^ 3 := by
    unfold valuation_threshold_1; simp only [hN, ↓reduceIte]
  rw [hR, hjs] at h_loc_20930 pol_110
  have h_loc_24907 : o153732 D w u ≤ f670928 D w u := hN.1.le
  have hpos : ∀ i, 0 < w (u i) := fun i => (Valuation.pos_iff w).2 (eva_108 i)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  change n746359 w u = w (u i) at hi
  have h_mem_2233 : n746359 w u = w (u 1) ∨ n746359 w u = w (u 3) := by
    fin_cases i
    · left; simpa [hei_103] using hi
    · left; simpa using hi
    · right; simpa [h23] using hi
    · right; simpa using hi
  rcases h_mem_2233 with hA1 | complex_derivative_eq
  ·
    have h31 : w (u 3) ≤ w (u 1) := hA1 ▸ hle 3
    have hl : w (u 1 * u 3 * exists_integral_adjoint_separator D (u 1 / u 3) ^ 7) ≤ f670928 D w u * w (u 1) ^ 2 := by
      have := hpp 1 3
      unfold pp at this
      rwa [hA1, div_le_iff₀ (pow_pos (hpos 1) 2)] at this
    have hn : w (u 2 * u 3 * exists_integral_adjoint_separator D (u 2 / u 3) ^ 7) ≤ o153732 D w u * w (u 1) ^ 2 := by
      have : pp D w u 2 3 ≤ o153732 D w u := le_max_right _ _
      unfold pp at this
      rwa [hA1, div_le_iff₀ (pow_pos (hpos 1) 2)] at this
    have hsq := paired_product_power_bound w u eva_108 hei_103 h23 (u 1) (u 3) (distinguished_field_element_5 D δ u) (Or.inl ⟨rfl, rfl⟩)
    have aev_102 : scaled_from_cols_weight_le w u = w (u 3) / w (u 1) := by
      unfold scaled_from_cols_weight_le
      rw [hei_103, h23, max_self, max_self, min_eq_right h31, hA1]
    rw [aev_102, hA1, ← map_div₀, ← map_div₀] at pol_110
    rw [hA1] at h_loc_20930
    have K1 := mul_lt_of_seventh_pow_lt hsq (pow_pos (hpos 1) 4) h_loc_20930
    have K2 := scaled_power_lt (hpos 1) ((Valuation.pos_iff w).2 (div_ne_zero (eva_108 3) (eva_108 1)))
      (by rw [← map_mul, div_mul_cancel₀ _ (eva_108 1)]) (by rw [← map_mul, div_mul_cancel₀ _ (eva_108 1)])
      hsq pol_110
    obtain ⟨h_loc_20842, -, hfin⟩ := nonzero_pair_sum_estimate D w δ q hq u hsum eva_108 h_ne_zero_1031 hN.2.2 h31 _ _ _ hl hn h_loc_24907
      K1 K2
    have split_variable_equiv : u 1 * distinguished_field_element_5 D δ u = (u 0 + u 1) / u 3 * sec_103 D δ (u 1 / u 3) ((u 0 + u 1) / u 3) := by
      have h1 := eva_108 1
      have h3 := eva_108 3
      unfold distinguished_field_element_5
      field_simp
    have hmn := mul_symbol_neg_error D hδ h_loc_7101 (div_ne_zero (eva_108 1) (eva_108 3))
      (div_ne_zero h_ne_zero_1031 (eva_108 3))
    rw [← neg_div] at hmn
    have hM := Valuation.map_eq_of_sub_lt w (lt_of_le_of_lt hmn (by rw [← split_variable_equiv]; exact h_loc_20842))
    rw [← split_variable_equiv] at hM
    have hH := hfin hM
    have hIs : valuation_constraint D w δ q (u ∘ ⇑(1 : Perm (Fin 4))) (valuation_test_element D δ q u / u 0) := by
      simp only [Perm.coe_one, Function.comp_id]
      exact Or.inl ⟨hN, rfl⟩
    have hei_109 := hL 1 _ hIs
    simp only [Perm.coe_one, Function.comp_id] at hei_109
    unfold exists_fixed_tripotent_of_idempotent at hei_109
    rw [valuation_power_quotient_eq w _ _ _ _ _ (eva_108 1) hei_103 (by rw [hH, map_pow]), hR, hjs, hA1] at hei_109
    exact lt_irrefl _ hei_109
  ·
    have h13 : w (u 1) ≤ w (u 3) := complex_derivative_eq ▸ hle 1
    obtain ⟨σ, h_le_6533, hσ1, hσ2, h_mem_1640⟩ : ∃ σ : Perm (Fin 4), σ 0 = 2 ∧ σ 1 = 3 ∧ σ 2 = 0 ∧ σ 3 = 1 :=
      ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by decide, by decide, by decide, by decide⟩
    have height_cons_one_le_sum : (u ∘ σ) 0 = u 2 := by rw [Function.comp_apply, h_le_6533]
    have hv1 : (u ∘ σ) 1 = u 3 := by rw [Function.comp_apply, hσ1]
    have polynomial_span_condition_holds : (u ∘ σ) 2 = u 0 := by rw [Function.comp_apply, hσ2]
    have h_le_6051 : (u ∘ σ) 3 = u 1 := by rw [Function.comp_apply, h_mem_1640]
    have hl : w ((u ∘ σ) 1 * (u ∘ σ) 3 * exists_integral_adjoint_separator D ((u ∘ σ) 1 / (u ∘ σ) 3) ^ 7) ≤
        f670928 D w u * w ((u ∘ σ) 1) ^ 2 := by
      have := hpp 3 1
      unfold pp at this
      rwa [hv1, h_le_6051, complex_derivative_eq.symm, ← div_le_iff₀ (pow_pos (hpos 3 |>.trans_eq complex_derivative_eq.symm) 2)]
    have hn : w ((u ∘ σ) 2 * (u ∘ σ) 3 * exists_integral_adjoint_separator D ((u ∘ σ) 2 / (u ∘ σ) 3) ^ 7) ≤
        o153732 D w u * w ((u ∘ σ) 1) ^ 2 := by
      have : pp D w u 0 1 ≤ o153732 D w u := le_max_left _ _
      unfold pp at this
      rwa [hv1, polynomial_span_condition_holds, h_le_6051, complex_derivative_eq.symm, ← div_le_iff₀ (pow_pos (hpos 3 |>.trans_eq complex_derivative_eq.symm) 2)]
    have hsq := paired_product_power_bound w u eva_108 hei_103 h23 (u 3) (u 1) (distinguished_field_element_5 D δ u) (Or.inr ⟨rfl, rfl⟩)
    have aev_102 : scaled_from_cols_weight_le w u = w (u 1) / w (u 3) := by
      unfold scaled_from_cols_weight_le
      rw [hei_103, h23, max_self, max_self, min_eq_left h13, complex_derivative_eq]
    rw [aev_102, complex_derivative_eq, ← map_div₀, ← map_div₀] at pol_110
    rw [complex_derivative_eq] at h_loc_20930
    have K1 := mul_lt_of_seventh_pow_lt hsq (pow_pos (hpos 3) 4) h_loc_20930
    have K2 := scaled_power_lt (hpos 3) ((Valuation.pos_iff w).2 (div_ne_zero (eva_108 1) (eva_108 3)))
      (by rw [← map_mul, div_mul_cancel₀ _ (eva_108 3)]) (by rw [← map_mul, div_mul_cancel₀ _ (eva_108 3)])
      hsq pol_110
    obtain ⟨h_loc_20842, h_lt_307, hfin⟩ := nonzero_pair_sum_estimate D w δ q hq (u ∘ σ)
      (by rw [height_cons_one_le_sum, hv1, polynomial_span_condition_holds, h_le_6051]; linear_combination hsum) (fun i => eva_108 (σ i))
      (by rw [height_cons_one_le_sum, hv1]; exact h_ne_zero_315) (by rw [height_cons_one_le_sum, hv1, h_le_6051, h_lt_1181]; exact hN.2.1)
      (by rw [hv1, h_le_6051]; exact h13) _ _ _ hl hn h_loc_24907 (by rw [hv1, h_le_6051]; exact K1)
      (by rw [height_cons_one_le_sum, hv1, h_le_6051, h_lt_1181]; exact K2)
    rw [height_cons_one_le_sum, hv1, h_le_6051, h_loc_20595] at h_loc_20842 h_lt_307 hfin
    have h1 := eva_108 1
    have h3 := eva_108 3
    have hx : u 1 / u 3 ≠ 0 := div_ne_zero h1 h3
    have hh : -(u 0 + u 1) / u 1 ≠ 0 := div_ne_zero (neg_ne_zero.2 h_ne_zero_1031) h1
    have hmi := mul_symbol_neg_inv_bound D hδ h_loc_7101 hx hh
    have antilinear_part_eq : -(-(u 0 + u 1) / u 1 * (u 1 / u 3)) = (u 0 + u 1) / u 3 := by field_simp
    have log_104 : -(u 1 / u 3)⁻¹ = -u 3 / u 1 := by rw [inv_div, neg_div]
    have h_loc_23184 : w (-(u 0 + u 1) / u 1 * exists_integral_adjoint_separator D (u 1 / u 3)) =
        w (-(u 0 + u 1) / u 1 * exists_integral_adjoint_separator D (u 3 / u 1)) := by
      rw [log_deriv_div_6 D h1 h3, log_deriv_div_6 D h3 h1,
        show exists_integral_adjoint_separator D (u 1) - exists_integral_adjoint_separator D (u 3) = -(exists_integral_adjoint_separator D (u 3) - exists_integral_adjoint_separator D (u 1)) by ring, mul_neg,
        Valuation.map_neg]
    rw [antilinear_part_eq, log_104, h_loc_23184] at hmi
    have split_variable_equiv : u 3 * distinguished_field_element_5 D δ u = -(-(u 0 + u 1) / u 1 * sec_103 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) := by
      unfold distinguished_field_element_5
      field_simp
    have hM := Valuation.map_eq_of_sub_lt w (y := -(u 0 + u 1) / u 1 *
        sec_103 D δ (-u 3 / u 1) (-(u 0 + u 1) / u 1))
      (x := -(-(u 0 + u 1) / u 1 * sec_103 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))
      (by rw [sub_neg_eq_add, ← split_variable_equiv]; exact lt_of_le_of_lt hmi (max_lt h_loc_20842 h_lt_307))
    rw [← split_variable_equiv] at hM
    have hH := hfin hM
    have h_loc_14972 : n746359 w (u ∘ σ) = n746359 w u := by
      refine le_antisymm (Finset.sup_le fun i _ => hle (σ i)) ?_
      rw [complex_derivative_eq, ← hv1]
      exact Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ 1)
    have h_loc_19779 : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
      intro i j
      unfold pp
      rw [h_loc_14972]
      rfl
    have hep : f670928 D w u ≤ f670928 D w (u ∘ σ) := by
      refine Finset.sup_le fun c _ => ?_
      calc pp D w u c.1 c.2 = pp D w (u ∘ σ) (σ.symm c.1) (σ.symm c.2) := by
            rw [h_loc_19779, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        _ ≤ f670928 D w (u ∘ σ) := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
            (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    have h_le_1886 : o153732 D w (u ∘ σ) = o153732 D w u := by
      unfold o153732
      rw [h_loc_19779, h_loc_19779, h_le_6533, hσ1, hσ2, h_mem_1640, max_comm]
    have h_loc_15339 : SquareCornerBounds D w (u ∘ σ) := by
      refine ⟨h_le_1886 ▸ lt_of_lt_of_le hN.1 hep, ?_, ?_⟩
      · rw [height_cons_one_le_sum, hv1, h_lt_1181]; exact h_lt_1181 ▸ hN.2.2
      · rw [height_cons_one_le_sum, hv1, h_le_6051, h_lt_1181]; exact hN.2.1
    have hei_109 := hL σ _ (Or.inl ⟨h_loc_15339, rfl⟩)
    unfold exists_fixed_tripotent_of_idempotent at hei_109
    have height_bound_prod : ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u
    rw [height_bound_prod, height_cons_one_le_sum, valuation_power_quotient_eq w _ _ _ _ _ h3 h23 (by rw [hH, map_pow]), hR, hjs, complex_derivative_eq] at hei_109
    exact lt_irrefl _ hei_109

theorem operator_unit_bounds {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : WeightedFiberEstimate 2 w δ) : w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h0 : δ 0 = 0 := by
    have := hδ.add 0 0
    simpa using this
  have h1 : w (δ 1) ≤ w 2 := by
    have := hδ.mul 1 1
    simpa using this
  refine ⟨h1, ?_⟩
  have := hδ.add 1 (-1)
  simp only [add_neg_cancel, h0, zero_sub, Nat.cast_ofNat, map_one, Valuation.map_neg] at this
  rw [show -δ 1 - δ (-1) = -(δ 1 + δ (-1)) by ring, Valuation.map_neg, max_self,
    mul_one] at this
  calc w (δ (-1)) = w ((δ 1 + δ (-1)) - δ 1) := by ring_nf
    _ ≤ max (w (δ 1 + δ (-1))) (w (δ 1)) := Valuation.map_sub w _ _
    _ ≤ w 2 := max_le this h1

theorem automorphy_factor_swap {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : sec_103 D δ h g = - sec_103 D δ g h := by
  unfold sec_103 symbol; ring

theorem symbol_diag {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g : F) : sec_103 D δ g g = 0 := by
  unfold sec_103 symbol; ring

theorem valuation_factor_mul {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0) {g g' h : F}
    (hg : g ≠ 0) (hg' : g' ≠ 0) (hh : h ≠ 0) :
    w (sec_103 D δ (g * g') h - sec_103 D δ g h - sec_103 D δ g' h) ≤ w (exists_integral_adjoint_separator D h) := by
  have e : sec_103 D δ (g * g') h - sec_103 D δ g h - sec_103 D δ g' h =
      (δ (g * g') - g * δ g' - g' * δ g) / (g * g') * exists_integral_adjoint_separator D h / 2 := by
    unfold sec_103 symbol exists_integral_adjoint_separator; rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; field_simp; ring
  have hm := hδ.mul g g'
  have exists_norm_reduction : 0 < w 2 := (Valuation.pos_iff w).2 h2
  have hgg : 0 < w (g * g') := (Valuation.pos_iff w).2 (mul_ne_zero hg hg')
  rw [e, map_div₀, map_mul, map_div₀, div_le_iff₀ exists_norm_reduction]
  have h' : w (δ (g * g') - g * δ g' - g' * δ g) / w (g * g') ≤ w 2 := by
    rw [div_le_iff₀ hgg, map_mul]; simpa using hm
  calc _ ≤ w 2 * w (exists_integral_adjoint_separator D h) := mul_le_mul_left h' _
    _ = _ := mul_comm _ _

theorem automorphy_factor_unit_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (h2 : (2 : F) ≠ 0) {c h : F} (hc : D c = 0) (hc1 : w c = 1)
    (h_loc_23814 : w (δ c) ≤ w 2) (hh : h ≠ 0) : w (sec_103 D δ c h) ≤ w (exists_integral_adjoint_separator D h) := by
  have hc0 : c ≠ 0 := fun e => by simp [e] at hc1
  have e : sec_103 D δ c h = δ c / c * exists_integral_adjoint_separator D h / 2 := by
    unfold sec_103 symbol exists_integral_adjoint_separator; rw [hc]; field_simp; ring
  have exists_norm_reduction : 0 < w 2 := (Valuation.pos_iff w).2 h2
  rw [e, map_div₀, map_mul, map_div₀, hc1, div_one, div_le_iff₀ exists_norm_reduction]
  calc _ ≤ w 2 * w (exists_integral_adjoint_separator D h) := mul_le_mul_left h_loc_23814 _
    _ = _ := mul_comm _ _

theorem valuation_add_sub_add_le {F : Type} [Field F] (w : Valuation F Γ) {M : Γ} {x y z t : F}
    (hx : w x ≤ M) (hy : w y ≤ M) (hz : w z ≤ M) (ht : w t ≤ M) : w (x + y - (z + t)) ≤ M :=
  le_trans (Valuation.map_sub w _ _) (max_le (le_trans (Valuation.map_add w _ _) (max_le hx hy))
    (le_trans (Valuation.map_add w _ _) (max_le hz ht)))

theorem neg_log_derivative_eq_self {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : exists_integral_adjoint_separator D (-g) = exists_integral_adjoint_separator D g := by
  unfold exists_integral_adjoint_separator; rw [map_neg, neg_div_neg_eq]

theorem log_deriv_inv_value {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) {g : F} (hg : g ≠ 0) : w (exists_integral_adjoint_separator D g⁻¹) = w (exists_integral_adjoint_separator D g) := by
  have : exists_integral_adjoint_separator D g⁻¹ = - exists_integral_adjoint_separator D g := by
    unfold exists_integral_adjoint_separator; rw [Derivation.leibniz_inv, smul_eq_mul]; field_simp
  rw [this, Valuation.map_neg]

theorem symbol_negation_error {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0) {a b : F}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    w (sec_103 D δ (-a) (-b) - sec_103 D δ a b) ≤ max (w (exists_integral_adjoint_separator D a)) (w (exists_integral_adjoint_separator D b)) := by
  have hd := operator_unit_bounds hδ
  have e1 := valuation_factor_mul D hδ h2 (g := -1) (g' := a) (h := -b) (by norm_num) ha
    (neg_ne_zero.2 hb)
  have e2 := valuation_factor_mul D hδ h2 (g := -1) (g' := b) (h := a) (by norm_num) hb ha
  have c1 := automorphy_factor_unit_bound D h2 (c := -1) (h := -b) (by simp) (by simp) hd.2
    (neg_ne_zero.2 hb)
  have c2 := automorphy_factor_unit_bound D h2 (c := -1) (h := a) (by simp) (by simp) hd.2 ha
  rw [neg_log_derivative_eq_self] at e1 c1
  rw [neg_one_mul] at e1 e2
  have s1 := automorphy_factor_swap D δ (-b) a
  have s2 := automorphy_factor_swap D δ a b
  have e : sec_103 D δ (-a) (-b) - sec_103 D δ a b =
      (sec_103 D δ (-a) (-b) - sec_103 D δ (-1) (-b) - sec_103 D δ a (-b)) + sec_103 D δ (-1) (-b) -
        ((sec_103 D δ (-b) a - sec_103 D δ (-1) a - sec_103 D δ b a) + sec_103 D δ (-1) a) := by
    linear_combination s1 - s2
  rw [e]
  exact valuation_add_sub_add_le w (e1.trans (le_max_right _ _)) (c1.trans (le_max_right _ _))
    (e2.trans (le_max_left _ _)) (c2.trans (le_max_left _ _))

theorem symbol_inv_mul_error {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0) {a b : F}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    w (sec_103 D δ b⁻¹ (a * b⁻¹) - sec_103 D δ a b) ≤ max (w (exists_integral_adjoint_separator D a)) (w (exists_integral_adjoint_separator D b)) := by
  have hd := operator_unit_bounds hδ
  have pri_105 : b⁻¹ ≠ 0 := inv_ne_zero hb
  have spe_100 := valuation_factor_mul D hδ h2 (g := a) (g' := b⁻¹) (h := b⁻¹) ha pri_105 pri_105
  have finite_prime_condition_of_max_valuation_diff := valuation_factor_mul D hδ h2 (g := b) (g' := b⁻¹) (h := a) hb pri_105 ha
  have c := automorphy_factor_unit_bound D h2 (c := 1) (h := a) (by simp) (by simp) hd.1 ha
  rw [log_deriv_inv_value D w hb] at spe_100
  rw [mul_inv_cancel₀ hb] at finite_prime_condition_of_max_valuation_diff
  have mul_vec_eq_zero_of_det_ne_zero := automorphy_factor_swap D δ (a * b⁻¹) b⁻¹
  have determinant_product_equations_of_pos := automorphy_factor_swap D δ b⁻¹ a
  have det_102 := automorphy_factor_swap D δ a b
  have z := symbol_diag D δ b⁻¹
  have e : sec_103 D δ b⁻¹ (a * b⁻¹) - sec_103 D δ a b = sec_103 D δ 1 a + 0 -
      ((sec_103 D δ (a * b⁻¹) b⁻¹ - sec_103 D δ a b⁻¹ - sec_103 D δ b⁻¹ b⁻¹) +
        (sec_103 D δ 1 a - sec_103 D δ b a - sec_103 D δ b⁻¹ a)) := by
    linear_combination mul_vec_eq_zero_of_det_ne_zero - determinant_product_equations_of_pos - z - det_102
  rw [e]
  exact valuation_add_sub_add_le w (c.trans (le_max_left _ _)) (by simp)
    (spe_100.trans (le_max_right _ _)) (finite_prime_condition_of_max_valuation_diff.trans (le_max_left _ _))

theorem symbol_dominates_log_derivs {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ q : F → F} (hq : QuadraticValuationEstimates w δ q) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0)
    (hlt : max (w (exists_integral_adjoint_separator D g)) (w (exists_integral_adjoint_separator D h)) < w (sec_103 D δ g h)) :
    w (gram_form_eq_quadratic_of_sum D δ q g h) = w (sec_103 D δ g h) ^ 2 := by
  have h_loc_9598 : w (q g / g ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos ((Valuation.pos_iff w).2 hg) 2)]
    exact hq.bound g
  have h_le_3097 : w (q h / h ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos ((Valuation.pos_iff w).2 hh) 2)]
    exact hq.bound h
  have hY : w (q g / g ^ 2 * exists_integral_adjoint_separator D h ^ 2 + q h / h ^ 2 * exists_integral_adjoint_separator D g ^ 2 + exists_integral_adjoint_separator D g * exists_integral_adjoint_separator D h) <
      w (sec_103 D δ g h ^ 2) := by
    rw [map_pow]
    refine lt_of_le_of_lt ?_ (pow_lt_pow_left₀ hlt zero_le two_ne_zero)
    refine le_trans (Valuation.map_add w _ _)
      (max_le (le_trans (Valuation.map_add w _ _) (max_le ?_ ?_)) ?_)
    · rw [map_mul, map_pow]
      calc _ ≤ 1 * w (exists_integral_adjoint_separator D h) ^ 2 := mul_le_mul_left h_loc_9598 _
        _ ≤ _ := by rw [one_mul]; exact pow_le_pow_left₀ zero_le (le_max_right _ _) 2
    · rw [map_mul, map_pow]
      calc _ ≤ 1 * w (exists_integral_adjoint_separator D g) ^ 2 := mul_le_mul_left h_le_3097 _
        _ ≤ _ := by rw [one_mul]; exact pow_le_pow_left₀ zero_le (le_max_left _ _) 2
    · rw [map_mul, sq]; exact mul_le_mul' (le_max_left _ _) (le_max_right _ _)
  have lie_generators_eq_smul : gram_form_eq_quadratic_of_sum D δ q g h = sec_103 D δ g h ^ 2 +
      (q g / g ^ 2 * exists_integral_adjoint_separator D h ^ 2 + q h / h ^ 2 * exists_integral_adjoint_separator D g ^ 2 + exists_integral_adjoint_separator D g * exists_integral_adjoint_separator D h) := by
    unfold gram_form_eq_quadratic_of_sum; ring
  rw [lie_generators_eq_smul, Valuation.map_add_eq_of_lt_left w hY, map_pow]

theorem generic_relations_reindex_3 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : Com_101 D u) (σ : Perm (Fin 4)) : Com_101 D (u ∘ σ) where
  eq := by simpa using (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  mat_109 := by
    obtain ⟨i, j, h⟩ := hu.mat_109
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem tuple_sup_perm_eq {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : n746359 w (u ∘ σ) = n746359 w u := by
  unfold n746359
  exact le_antisymm
    (Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i)))
    (Finset.sup_le fun i _ => by
      simpa using Finset.le_sup (f := fun j => w ((u ∘ σ) j)) (Finset.mem_univ (σ.symm i)))

theorem lt_of_scaled_seventh_pow_lt {A P Q s e p J X Y : Γ} (hA : 0 < A) (blo_104 : s * e < J)
    (differential_compatibility_5 : J * A ^ 4 = A * A * (P * Q) * Y ^ 7) (hs : Q ≤ s * A) (hp : p * A ^ 2 = P * A * X ^ 7)
    (hpe : p ≤ e) : X < Y := by
  by_contra h
  have h1 : J * A ^ 4 ≤ s * e * A ^ 4 := calc
    J * A ^ 4 = A * A * (P * Q) * Y ^ 7 := differential_compatibility_5
    _ ≤ A * A * (P * Q) * X ^ 7 := mul_le_mul_right (pow_le_pow_left₀ zero_le (not_lt.1 h) 7) _
    _ = Q * (P * A * X ^ 7) * A := by ac_rfl
    _ = Q * (p * A ^ 2) * A := by rw [hp]
    _ ≤ s * A * (p * A ^ 2) * A := mul_le_mul_left (mul_le_mul_left hs _) _
    _ = s * p * A ^ 4 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    _ ≤ s * e * A ^ 4 := mul_le_mul_left (mul_le_mul_right hpe _) _
  exact absurd (mul_lt_mul_of_pos_right blo_104 (pow_pos hA 4)) (not_lt.2 h1)

theorem last_values_eq_height {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) {u : Fin 4 → F} (hu : Com_101 D u)
    (hV : max (w (u 0)) (w (u 1)) < n746359 w u) : w (u 2) = n746359 w u ∧ w (u 3) = n746359 w u := by
  have hs : u 2 + u 3 = -(u 0 + u 1) := by
    have := hu.eq
    simp only [Fin.sum_univ_four] at this
    linear_combination this
  have hb : w (u 2 + u 3) < n746359 w u := by
    rw [hs, Valuation.map_neg]; exact lt_of_le_of_lt (Valuation.map_add w _ _) hV
  have le : ∀ i, w (u i) ≤ n746359 w u := fun i => Finset.le_sup (f := fun i => w (u i))
    (Finset.mem_univ i)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  change n746359 w u = w (u i) at hi
  have h_le_4506 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
  rcases h_le_4506 with rfl | rfl | rfl | rfl
  · exact absurd hV (not_lt.2 (hi ▸ le_max_left _ _))
  · exact absurd hV (not_lt.2 (hi ▸ le_max_right _ _))
  · refine ⟨hi.symm, le_antisymm (le 3) (not_lt.1 fun h3 => ?_)⟩
    rw [Valuation.map_add_eq_of_lt_left w (hi ▸ h3), ← hi] at hb
    exact lt_irrefl _ hb
  · refine ⟨le_antisymm (le 2) (not_lt.1 fun h2 => ?_), hi.symm⟩
    rw [Valuation.map_add_eq_of_lt_right w (hi ▸ h2), ← hi] at hb
    exact lt_irrefl _ hb

theorem local_comparison_small_pair (hA : NaturalScalarFamilyCondition) (hS : valuation_extension_hypothesis) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : Com_101 D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : WeightedFiberEstimate 2 w δ) (hq : QuadraticValuationEstimates w δ q) (hL : wit_100 D w δ q u)
    (hnn : o153732 D w u < f670928 D w u)
    (hN : ¬ SquareCornerBounds D w u) (hV : max (w (u 0)) (w (u 1)) < n746359 w u)
    (hbe : w (u 0 + u 1) = scaled_from_cols_weight_le w u * n746359 w u) (aev_102 : scaled_from_cols_weight_le w u < 1) (h_loc_20930 : (f670928 D w u * o153732 D w u) ^ 7 < arithmetic_compatibility_of_three_comparisons D w δ u)
    (blo_104 : scaled_from_cols_weight_le w u * f670928 D w u < valuation_threshold_1 D w δ u) (hR : arithmetic_compatibility_of_three_comparisons D w δ u = valuation_threshold_1 D w δ u ^ 14) :
    False := by
  have h_loc_7101 : (2 : F) ≠ 0 := fun h =>
    two_ne_zero ((algebraMap K F).injective (by rw [map_ofNat, h, map_zero]))
  have h_ne_zero_1198 : 0 < n746359 w u := lt_of_le_of_lt zero_le hV
  obtain ⟨hu2, hu3⟩ := last_values_eq_height w hu hV
  have eva_108 : ∀ i, u i ≠ 0 := hu.ne
  have h_loc_20881 : scaled_from_cols_weight_le w u * n746359 w u = max (w (u 0)) (w (u 1)) := by
    unfold scaled_from_cols_weight_le; rw [hu2, hu3, max_self, min_eq_left hV.le, div_mul_cancel₀ _ h_ne_zero_1198.ne']
  have hs : u 2 + u 3 = -(u 0 + u 1) := by
    have := hu.eq
    simp only [Fin.sum_univ_four] at this
    linear_combination this
  set a := u 0 / u 3 with h_arg_1638
  set b := u 1 / u 3 with h_arg_11181
  have ha : a ≠ 0 := div_ne_zero (eva_108 0) (eva_108 3)
  have hb : b ≠ 0 := div_ne_zero (eva_108 1) (eva_108 3)
  have h_loc_14526 : u 3 / u 1 = b⁻¹ := by rw [h_arg_11181, inv_div]
  have h_loc_17818 : u 0 / u 1 = a * b⁻¹ := by
    rw [h_arg_1638, h_arg_11181, inv_div, div_mul_div_comm, mul_comm (u 3) (u 1),
      mul_div_mul_right _ _ (eva_108 3)]
  set Y := w (sec_103 D δ b⁻¹ (a * b⁻¹)) with hY
  have hjs : valuation_threshold_1 D w δ u * n746359 w u ^ 4 = n746359 w u * n746359 w u * (w (u 0) * w (u 1)) * Y ^ 7 := by
    have hnx : n746359 w (exi_116 u) = n746359 w u := by
      refine le_antisymm (Finset.sup_le fun i _ => ?_) ?_
      · fin_cases i <;> simp [exi_116] <;>
          exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ _)
      · calc n746359 w u = w (exi_116 u 0) := by simp [exi_116, hu2]
          _ ≤ _ := Finset.le_sup (f := fun i      => w (exi_116 u i)) (Finset.mem_univ 0)
    unfold valuation_threshold_1
    rw [if_neg hN, if_neg (ne_of_lt (lt_of_le_of_lt (le_max_left _ _) hV))]
    unfold jacobian_matrix_identity
    rw [hnx, div_mul_cancel₀ _ (pow_ne_zero 4 h_ne_zero_1198.ne')]
    have c0 : exi_116 u 0 = u 2 := rfl
    have c1 : exi_116 u 1 = u 3 := rfl
    have c2 : exi_116 u 2 = u 0 := rfl
    have curve_point_vanishing_of_fiber_hypotheses : exi_116 u 3 = u 1 := rfl
    rw [Fin.prod_univ_four, c0, c1, c2, curve_point_vanishing_of_fiber_hypotheses, h_loc_14526, h_loc_17818, map_mul, map_pow, map_mul, map_mul,
      map_mul, hu2, hu3]
    ac_rfl
  have h_loc_2332 : w (exists_integral_adjoint_separator D a) < Y := by
    refine lt_of_scaled_seventh_pow_lt h_ne_zero_1198 blo_104 hjs (by rw [h_loc_20881]; exact le_max_right _ _) ?_
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (0, 3)))
    unfold pp
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 h_ne_zero_1198.ne'), map_mul, map_mul, map_pow, hu3]
  have h_le_6741 : w (exists_integral_adjoint_separator D b) < Y := by
    have hlo_147 : valuation_threshold_1 D w δ u * n746359 w u ^ 4 = n746359 w u * n746359 w u * (w (u 1) * w (u 0)) * Y ^ 7 := by
      rw [hjs, mul_comm (w (u 0))]
    refine lt_of_scaled_seventh_pow_lt h_ne_zero_1198 blo_104 hlo_147 (by rw [h_loc_20881]; exact le_max_left _ _) ?_
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (1, 3)))
    unfold pp
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 h_ne_zero_1198.ne'), map_mul, map_mul, map_pow, hu3]
  have hM : max (w (exists_integral_adjoint_separator D a)) (w (exists_integral_adjoint_separator D b)) < Y := max_lt h_loc_2332 h_le_6741
  have hab : w (sec_103 D δ a b) = Y := by
    refine Valuation.map_eq_of_sub_lt w ?_
    rw [Valuation.map_sub_swap]
    exact lt_of_le_of_lt (symbol_inv_mul_error D hδ h_loc_7101 ha hb) hM
  have hnab : w (sec_103 D δ (-a) (-b)) = Y := by
    rw [← hab]
    refine Valuation.map_eq_of_sub_lt w ?_
    rw [hab]
    exact lt_of_le_of_lt (symbol_negation_error D hδ h_loc_7101 ha hb) hM
  have complex_function_pairing : w (gram_form_eq_quadratic_of_sum D δ q (-a) (-b)) = Y ^ 2 := by
    rw [symbol_dominates_log_derivs D hq (neg_ne_zero.2 ha) (neg_ne_zero.2 hb), hnab]
    rw [neg_log_derivative_eq_self, neg_log_derivative_eq_self, hnab]
    exact hM
  let σ : Perm (Fin 4) := swap 0 1 * swap 0 2
  have hs0 : σ 0 = 2 := by decide
  have hs1 : σ 1 = 0 := by decide
  have det_eq_weight_two_minor : σ 2 = 1 := by decide
  have h_le_7763 : σ 3 = 3 := by decide
  have height_cons_one_le_sum : (u ∘ σ) 0 = u 2 := by rw [Function.comp_apply, hs0]
  have hv1 : (u ∘ σ) 1 = u 0 := by rw [Function.comp_apply, hs1]
  have polynomial_span_condition_holds : (u ∘ σ) 2 = u 1 := by rw [Function.comp_apply, det_eq_weight_two_minor]
  have h_le_6051 : (u ∘ σ) 3 = u 3 := by rw [Function.comp_apply, h_le_7763]
  have intermediate_field_valuation_condition_holds_3 := generic_relations_reindex_3 hu σ
  have h_loc_14972 : n746359 w (u ∘ σ) = n746359 w u := tuple_sup_perm_eq w u σ
  have hnot : ∀ v' : Fin 4 → F, Com_101 D v' → w (v' 0 + v' 1) = n746359 w v' → ¬ SquareCornerBounds D w v' := by
    intro v' hv' he hN'
    have hpos : 0 < n746359 w v' := lt_of_lt_of_le ((Valuation.pos_iff w).2 (hv'.ne 0))
      (Finset.le_sup (f := fun i => w (v' i)) (Finset.mem_univ 0))
    have key := pair_sum_seventh_mul_height_le D w v' hv'
    rw [he] at key
    exact absurd key (not_le.2 (mul_lt_mul_of_pos_left hN'.1 (pow_pos hpos 7)))
  have h_loc_19040 : ∀ i, ¬ SquareCornerBounds D w (mul_eq_map_inv_of_inv_eq i (u ∘ σ)) := by
    intro i
    have hme_100 : Com_101 D (mul_eq_map_inv_of_inv_eq i (u ∘ σ)) := generic_relations_reindex_3 intermediate_field_valuation_condition_holds_3 _
    have hnt : n746359 w (mul_eq_map_inv_of_inv_eq i (u ∘ σ)) = n746359 w u := by unfold mul_eq_map_inv_of_inv_eq; rw [tuple_sup_perm_eq, h_loc_14972]
    fin_cases i
    · refine hnot _ hme_100 ?_
      rw [hnt]
      show w ((u ∘ σ) 0 + (u ∘ σ) 1) = n746359 w u
      rw [height_cons_one_le_sum, hv1]
      exact (Valuation.map_add_eq_of_lt_left w
        (by rw [hu2]; exact lt_of_le_of_lt (le_max_left _ _) hV)).trans hu2
    · refine hnot _ hme_100 ?_
      rw [hnt]
      show w ((u ∘ σ) 0 + (u ∘ σ) 2) = n746359 w u
      rw [height_cons_one_le_sum, polynomial_span_condition_holds]
      exact (Valuation.map_add_eq_of_lt_left w
        (by rw [hu2]; exact lt_of_le_of_lt (le_max_right _ _) hV)).trans hu2
    · intro hN'
      have h3 := hN'.2.2
      change w ((u ∘ σ) 0 + (u ∘ σ) 3) < w ((u ∘ σ) 1) at h3
      rw [height_cons_one_le_sum, h_le_6051, hv1, hs, Valuation.map_neg, hbe, h_loc_20881] at h3
      exact absurd h3 (not_lt.2 (le_max_left _ _))
  have hIs : valuation_constraint D w δ q (u ∘ σ) (transfer_derivation_bounds D δ q (u ∘ σ) / (u ∘ σ) 0) :=
    Or.inr ⟨h_loc_19040, Or.inl ⟨by rw [h_loc_14972, height_cons_one_le_sum, hu2], rfl⟩⟩
  have hei_109 := hL σ _ hIs
  have h_loc_12741 : transfer_derivation_bounds D δ q (u ∘ σ) = gram_form_eq_quadratic_of_sum D δ q (-a) (-b) := by
    unfold transfer_derivation_bounds; rw [hv1, polynomial_span_condition_holds, h_le_6051, neg_div, neg_div]
  refine absurd hei_109 (not_lt.2 ?_)
  rw [hR]
  unfold exists_fixed_tripotent_of_idempotent
  rw [h_loc_12741, Fin.prod_univ_four, height_cons_one_le_sum, hv1, polynomial_span_condition_holds, h_le_6051]
  rw [map_div₀, map_mul, map_pow, map_pow, map_div₀, complex_function_pairing, map_mul, map_mul, map_mul, hu2, hu3]
  have key : (n746359 w u * w (u 0) * w (u 1) * n746359 w u) ^ 2 * (Y ^ 2 / n746359 w u) ^ 7 / n746359 w u =
      valuation_threshold_1 D w δ u ^ 2 := by
    have h_loc_9582 : n746359 w u ^ 8 ≠ 0 := pow_ne_zero 8 h_ne_zero_1198.ne'
    apply mul_right_cancel₀ h_loc_9582
    rw [div_pow, ← mul_div_assoc, div_div, show n746359 w u ^ 7 * n746359 w u = n746359 w u ^ 8 by
      rw [← pow_succ], div_mul_cancel₀ _ h_loc_9582, show valuation_threshold_1 D w δ u ^ 2 * n746359 w u ^ 8 =
      (valuation_threshold_1 D w δ u * n746359 w u ^ 4) ^ 2 by rw [mul_pow, ← pow_mul], hjs]
    simp only [mul_pow, ← pow_mul]
    rw [Nat.mul_comm 2 7]
    ac_rfl
  rw [key, ← pow_mul]

theorem weighted_map_neg_error {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : WeightedFiberEstimate 2 w δ) (x : F) : w (δ (-x) + δ x) ≤ w 2 * w x := by
  have h0 : δ 0 = 0 := by
    have h := hδ.add 0 0
    simp only [add_zero, map_zero, max_self, mul_zero] at h
    have : δ 0 - δ 0 - δ 0 = 0 := (Valuation.zero_iff w).1 (le_antisymm h zero_le)
    linear_combination -this
  have h := hδ.add x (-x)
  rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at h
  have e : δ (-x) + δ x = -(0 - δ x - δ (-x)) := by ring
  rw [e, Valuation.map_neg]
  exact h

theorem symbol_double_neg_error {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : WeightedFiberEstimate 2 w δ) (h2 : (2 : F) ≠ 0) {x y : F}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    w (sec_103 D δ (-x) (-y) - sec_103 D δ x y) ≤ max (w (exists_integral_adjoint_separator D x)) (w (exists_integral_adjoint_separator D y)) := by
  have key : sec_103 D δ (-x) (-y) - sec_103 D δ x y =
      (δ (-y) + δ y) / (2 * y) * exists_integral_adjoint_separator D x - (δ (-x) + δ x) / (2 * x) * exists_integral_adjoint_separator D y := by
    unfold sec_103 symbol exists_integral_adjoint_separator
    simp only [map_neg]
    field_simp
    ring
  have hb : ∀ z : F, z ≠ 0 → w ((δ (-z) + δ z) / (2 * z)) ≤ 1 := by
    intro z hz
    have hp : 0 < w (2 * z) := (Valuation.pos_iff w).2 (mul_ne_zero h2 hz)
    rw [Valuation.map_div, div_le_one₀ hp, Valuation.map_mul]
    exact weighted_map_neg_error hδ z
  rw [key]
  refine le_trans (Valuation.map_sub w _ _) (max_le ?_ ?_)
  · rw [Valuation.map_mul]
    exact le_trans (mul_le_of_le_one_left' (hb y hy)) (le_max_left _ _)
  · rw [Valuation.map_mul]
    exact le_trans (mul_le_of_le_one_left' (hb x hx)) (le_max_right _ _)

theorem log_deriv_mul_18 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : exists_integral_adjoint_separator D (x * y) = exists_integral_adjoint_separator D x + exists_integral_adjoint_separator D y := by
  unfold exists_integral_adjoint_separator
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem local_comparison_of_negation (hA : NaturalScalarFamilyCondition) (hS : valuation_extension_hypothesis) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : Com_101 D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : WeightedFiberEstimate 2 w δ) (hq : QuadraticValuationEstimates w δ q) (hL : wit_100 D w δ q u)
    (hnn : o153732 D w u < f670928 D w u)
    (hN : ¬ SquareCornerBounds D w u) (hV : max (w (u 2)) (w (u 3)) < n746359 w u)
    (hbe : w (u 0 + u 1) = scaled_from_cols_weight_le w u * n746359 w u) (aev_102 : scaled_from_cols_weight_le w u < 1) (h_loc_20930 : (f670928 D w u * o153732 D w u) ^ 7 < arithmetic_compatibility_of_three_comparisons D w δ u)
    (blo_104 : scaled_from_cols_weight_le w u * f670928 D w u < valuation_threshold_1 D w δ u) (hR : arithmetic_compatibility_of_three_comparisons D w δ u = valuation_threshold_1 D w δ u ^ 14) :
    False := by
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hle : ∀ i, w (u i) ≤ n746359 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have h_loc_10225 : w (u 2) < n746359 w u := lt_of_le_of_lt (le_max_left _ _) hV
  have h_le_4774 : w (u 3) < n746359 w u := lt_of_le_of_lt (le_max_right _ _) hV
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  have h_loc_1265 : n746359 w u = w (u i) := hi
  have h0 : w (u 0) = n746359 w u := by
    refine le_antisymm (hle 0) (not_lt.1 fun h => ?_)
    have h1 : w (u 1) < n746359 w u := by
      have e : u 1 = -(u 0 + u 2 + u 3) := by linear_combination hs
      rw [e, Valuation.map_neg]
      exact Valuation.map_add_lt w (Valuation.map_add_lt w h h_loc_10225) h_le_4774
    have : w (u i) < n746359 w u := by
      fin_cases i
      · exact h
      · exact h1
      · exact h_loc_10225
      · exact h_le_4774
    exact (ne_of_lt this) h_loc_1265.symm
  have h1 : w (u 1) = n746359 w u := by
    refine le_antisymm (hle 1) (not_lt.1 fun h => ?_)
    have h_loc_23187 : w (u 0) < n746359 w u := by
      have e : u 0 = -(u 1 + u 2 + u 3) := by linear_combination hs
      rw [e, Valuation.map_neg]
      exact Valuation.map_add_lt w (Valuation.map_add_lt w h h_loc_10225) h_le_4774
    exact absurd h0 (ne_of_lt h_loc_23187)
  have h_loc_18819 : ∀ j, ¬ SquareCornerBounds D w (mul_eq_map_inv_of_inv_eq j u) := by
    intro j hj
    have h2' := hj.2.1
    fin_cases j
    · exact hN (by simpa [mul_eq_map_inv_of_inv_eq] using hj)
    · simp [mul_eq_map_inv_of_inv_eq, Equiv.swap_apply_of_ne_of_ne] at h2'
      rw [Valuation.map_add_eq_of_lt_left w (h0 ▸ h_loc_10225)] at h2'
      exact absurd (lt_trans h2' h_loc_10225) (by rw [h0]; exact lt_irrefl _)
    · simp [mul_eq_map_inv_of_inv_eq, Equiv.swap_apply_of_ne_of_ne] at h2'
      rw [Valuation.map_add_eq_of_lt_left w (h0 ▸ h_le_4774)] at h2'
      exact absurd (lt_trans h2' h_le_4774) (by rw [h0]; exact lt_irrefl _)
  have hjs : valuation_threshold_1 D w δ u = jacobian_matrix_identity D w δ u := by
    simp only [valuation_threshold_1, hN, h0, ↓reduceIte]
  have hA : 0 < n746359 w u := lt_of_lt_of_le ((Valuation.pos_iff w).2 (hu.ne 0)) (hle 0)
  have h_ne_zero_861 : n746359 w u ≠ 0 := hA.ne'
  set m := max (w (u 2)) (w (u 3)) with hm
  have twm_100 : 0 < w (u 2) := (Valuation.pos_iff w).2 (hu.ne 2)
  have analytic_tensor_entry : 0 < w (u 3) := (Valuation.pos_iff w).2 (hu.ne 3)
  have hm0 : 0 < m := lt_of_lt_of_le twm_100 (le_max_left _ _)
  have h_ne_zero_706 : scaled_from_cols_weight_le w u = m / n746359 w u := by
    unfold scaled_from_cols_weight_le; rw [h0, h1, max_self, min_eq_right hV.le]
  have hjk : jacobian_matrix_identity D w δ u =
      w (u 2) * w (u 3) * w (sec_103 D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 / n746359 w u ^ 2 := by
    unfold jacobian_matrix_identity
    rw [Fin.prod_univ_four, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul,
      Valuation.map_mul, Valuation.map_pow, h0, h1]
    field_simp
  have hpp : ∀ i j, pp D w u i j ≤ f670928 D w u := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have hJ' : scaled_from_cols_weight_le w u * f670928 D w u < jacobian_matrix_identity D w δ u := hjs ▸ blo_104
  have step : ∀ i j x, w (u i) * w (u j) = n746359 w u * x →
      m * x * w (exists_integral_adjoint_separator D (u i / u j)) ^ 7 <
        w (u 2) * w (u 3) * w (sec_103 D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 := by
    intro i j x hij
    have hlt := lt_of_le_of_lt (mul_le_mul' (le_refl (scaled_from_cols_weight_le w u)) (hpp i j)) hJ'
    have e1 : scaled_from_cols_weight_le w u * pp D w u i j = m * x * w (exists_integral_adjoint_separator D (u i / u j)) ^ 7 / n746359 w u ^ 2 := by
      unfold pp
      rw [h_ne_zero_706, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, hij]
      field_simp
    rw [e1, hjk] at hlt
    have hp2 : 0 < n746359 w u ^ 2 := pow_pos hA 2
    have := mul_lt_mul_of_pos_right hlt hp2
    rwa [div_mul_cancel₀ _ hp2.ne', div_mul_cancel₀ _ hp2.ne'] at this
  have h_le_4113 : w (exists_integral_adjoint_separator D (u 1 / u 3)) < w (sec_103 D δ (u 1 / u 3) (u 2 / u 3)) := by
    have h := step 1 3 (w (u 3)) (by rw [h1])
    have h' : m * w (u 3) * w (exists_integral_adjoint_separator D (u 1 / u 3)) ^ 7 <
        m * w (u 3) * w (sec_103 D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 :=
      lt_of_lt_of_le h (mul_le_mul' (mul_le_mul' (le_max_left _ _) le_rfl) le_rfl)
    exact lt_of_pow_lt_pow_left' 7 (lt_of_mul_lt_mul_left' h')
  have h_loc_25128 : w (exists_integral_adjoint_separator D (u 2 / u 1)) < w (sec_103 D δ (u 1 / u 3) (u 2 / u 3)) := by
    have h := step 2 1 (w (u 2)) (by rw [h1, mul_comm])
    have h' : m * w (u 2) * w (exists_integral_adjoint_separator D (u 2 / u 1)) ^ 7 <
        m * w (u 2) * w (sec_103 D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 :=
      lt_of_lt_of_le h (by
        rw [mul_comm m (w (u 2))]
        exact mul_le_mul' (mul_le_mul' le_rfl (le_max_right _ _)) le_rfl)
    exact lt_of_pow_lt_pow_left' 7 (lt_of_mul_lt_mul_left' h')
  have h_loc_20787 : w (exists_integral_adjoint_separator D (u 2 / u 3)) < w (sec_103 D δ (u 1 / u 3) (u 2 / u 3)) := by
    have e : u 2 / u 3 = u 2 / u 1 * (u 1 / u 3) := by
      field_simp [hu.ne 1, hu.ne 3]
    calc w (exists_integral_adjoint_separator D (u 2 / u 3)) = w (exists_integral_adjoint_separator D (u 2 / u 1) + exists_integral_adjoint_separator D (u 1 / u 3)) := by
          rw [e, log_deriv_mul_18 D (div_ne_zero (hu.ne 2) (hu.ne 1))
            (div_ne_zero (hu.ne 1) (hu.ne 3))]
      _ < _ := Valuation.map_add_lt w h_loc_25128 h_le_4113
  have h_loc_7101 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  have hon : ∀ x y : F, exists_integral_adjoint_separator D (-x / y) = exists_integral_adjoint_separator D (x / y) := by
    intro x y; unfold exists_integral_adjoint_separator; rw [neg_div, map_neg, neg_div_neg_eq]
  have h_loc_24068 : w (sec_103 D δ (-u 1 / u 3) (-u 2 / u 3)) = w (sec_103 D δ (u 1 / u 3) (u 2 / u 3)) := by
    have hd := symbol_double_neg_error D hδ h_loc_7101 (div_ne_zero (hu.ne 1) (hu.ne 3))
      (div_ne_zero (hu.ne 2) (hu.ne 3))
    have hd' := lt_of_le_of_lt hd (max_lt h_le_4113 h_loc_20787)
    rw [neg_div, neg_div]
    calc _ = w (sec_103 D δ (u 1 / u 3) (u 2 / u 3) +
          (sec_103 D δ (-(u 1 / u 3)) (-(u 2 / u 3)) - sec_103 D δ (u 1 / u 3) (u 2 / u 3))) := by ring_nf
      _ = _ := Valuation.map_add_eq_of_lt_left w hd'
  have hqb : ∀ x : F, x ≠ 0 → w (q x / x ^ 2) ≤ 1 := by
    intro x hx
    have hp : 0 < w (x ^ 2) := (Valuation.pos_iff w).2 (pow_ne_zero 2 hx)
    rw [Valuation.map_div, div_le_one₀ hp, Valuation.map_pow]
    exact hq.bound x
  have complex_function_pairing : w (transfer_derivation_bounds D δ q u) = w (sec_103 D δ (u 1 / u 3) (u 2 / u 3)) ^ 2 := by
    set eventually_eq_of_equal_invariants := w (sec_103 D δ (u 1 / u 3) (u 2 / u 3)) with hj0
    have ha' : w (exists_integral_adjoint_separator D (-u 1 / u 3)) < eventually_eq_of_equal_invariants := (hon _ _).symm ▸ h_le_4113
    have hb' : w (exists_integral_adjoint_separator D (-u 2 / u 3)) < eventually_eq_of_equal_invariants := (hon _ _).symm ▸ h_loc_20787
    have hg : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (hu.ne 1)) (hu.ne 3)
    have hh' : -u 2 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (hu.ne 2)) (hu.ne 3)
    have h_lt_731 : 0 < eventually_eq_of_equal_invariants := lt_of_le_of_lt zero_le h_le_4113
    have sq : ∀ a b : Γ, a < eventually_eq_of_equal_invariants → b < eventually_eq_of_equal_invariants → a * b < eventually_eq_of_equal_invariants ^ 2 := fun a b ha hb => by
      rw [pow_two]
      calc a * b ≤ a * eventually_eq_of_equal_invariants := mul_le_mul' le_rfl hb.le
        _ < eventually_eq_of_equal_invariants * eventually_eq_of_equal_invariants := mul_lt_mul_of_pos_right ha h_lt_731
    unfold transfer_derivation_bounds gram_form_eq_quadratic_of_sum
    rw [show ∀ a b c d : F, a + b + c + d = a + (b + c + d) from fun a b c d => by ring]
    rw [Valuation.map_add_eq_of_lt_left w, Valuation.map_pow, h_loc_24068]
    rw [Valuation.map_pow, h_loc_24068]
    refine Valuation.map_add_lt w (Valuation.map_add_lt w ?_ ?_) ?_
    · rw [Valuation.map_mul, Valuation.map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (hqb _ hg))
        (by rw [pow_two]; exact sq _ _ hb' hb')
    · rw [Valuation.map_mul, Valuation.map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (hqb _ hh'))
        (by rw [pow_two]; exact sq _ _ ha' ha')
    · rw [Valuation.map_mul]
      exact sq _ _ ha' hb'
  have hIs : valuation_constraint D w δ q u (transfer_derivation_bounds D δ q u / u 0) := Or.inr ⟨h_loc_18819, Or.inl ⟨h0, rfl⟩⟩
  have hei_109 := hL (Equiv.refl _) _ hIs
  have h_loc_6260 : exists_fixed_tripotent_of_idempotent w u (transfer_derivation_bounds D δ q u / u 0) = arithmetic_compatibility_of_three_comparisons D w δ u := by
    rw [hR, hjs]
    unfold exists_fixed_tripotent_of_idempotent jacobian_matrix_identity
    rw [Valuation.map_div, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
      Valuation.map_div, complex_function_pairing, h0, Valuation.map_mul, Valuation.map_pow]
    field_simp
  exact lt_irrefl _ (h_loc_6260 ▸ hei_109)


theorem has_sum_fourfold_product {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : Com_101 D u) : u 0 + u 1 + u 2 + u 3 = 0 := by
  simpa [Fin.sum_univ_four] using hu.eq

theorem valuation_le_coordinate_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    w (u i) ≤ n746359 w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem valuation_max_pos_of_generic {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) {u : Fin 4 → F} (hu : Com_101 D u) : 0 < n746359 w u :=
  lt_of_lt_of_le ((Valuation.pos_iff w).2 (hu.ne 0)) (valuation_le_coordinate_bound w u 0)

theorem block_ratio_mul_sup {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (hA : 0 < n746359 w u) :
    scaled_from_cols_weight_le w u * n746359 w u = min (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) := by
  unfold scaled_from_cols_weight_le; exact div_mul_cancel₀ _ hA.ne'

theorem block_height_le_one {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (hA : 0 < n746359 w u) :
    scaled_from_cols_weight_le w u ≤ 1 := by
  unfold scaled_from_cols_weight_le
  rw [div_le_one₀ hA]
  exact le_trans (min_le_left _ _) (max_le (valuation_le_coordinate_bound w u 0) (valuation_le_coordinate_bound w u 1))

theorem scaled_height_pos {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) {u : Fin 4 → F} (hu : Com_101 D u) : 0 < scaled_from_cols_weight_le w u := by
  have hA := valuation_max_pos_of_generic w hu
  unfold scaled_from_cols_weight_le
  refine div_pos ?_ hA
  refine lt_min (lt_of_lt_of_le ((Valuation.pos_iff w).2 (hu.ne 0)) (le_max_left _ _))
    (lt_of_lt_of_le ((Valuation.pos_iff w).2 (hu.ne 2)) (le_max_left _ _))

theorem pair_sum_eq_scaled_norm {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) {u : Fin 4 → F} (hu : Com_101 D u) (hnn : o153732 D w u < f670928 D w u)
    (hN : ¬ SquareCornerBounds D w u) : w (u 0 + u 1) = scaled_from_cols_weight_le w u * n746359 w u := by
  rw [block_ratio_mul_sup w u (valuation_max_pos_of_generic w hu)]
  have h23 : u 0 + u 1 = -(u 2 + u 3) := by linear_combination has_sum_fourfold_product hu
  have hb : w (u 0 + u 1) = w (u 2 + u 3) := by rw [h23, Valuation.map_neg]
  apply le_antisymm
  · exact le_min (Valuation.map_add w _ _) (hb ▸ Valuation.map_add w _ _)
  · unfold SquareCornerBounds at hN
    push Not at hN
    rcases le_or_gt (w (u 1)) (w (u 0 + u 1)) with h1 | h1
    · apply min_le_of_left_le
      refine max_le ?_ h1
      calc w (u 0) = w ((u 0 + u 1) - u 1) := by ring_nf
        _ ≤ max (w (u 0 + u 1)) (w (u 1)) := Valuation.map_sub w _ _
        _ = w (u 0 + u 1) := max_eq_left h1
    · have h3 : w (u 3) ≤ w (u 2 + u 3) := hb ▸ hN hnn h1
      apply min_le_of_right_le
      rw [hb]
      refine max_le ?_ h3
      calc w (u 2) = w ((u 2 + u 3) - u 3) := by ring_nf
        _ ≤ max (w (u 2 + u 3)) (w (u 3)) := Valuation.map_sub w _ _
        _ = w (u 2 + u 3) := max_eq_left h3

theorem block_height_lt_one {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) {u : Fin 4 → F} (hu : Com_101 D u) (hnn : o153732 D w u < f670928 D w u)
    (hN : ¬ SquareCornerBounds D w u) : scaled_from_cols_weight_le w u < 1 := by
  have hA := valuation_max_pos_of_generic w hu
  refine lt_of_le_of_ne (block_height_le_one w u hA) fun h1 => ?_
  have hb := pair_sum_eq_scaled_norm w hu hnn hN
  rw [h1, one_mul] at hb
  have key := pair_sum_seventh_mul_height_le D w u hu
  rw [hb] at key
  exact absurd key (not_le.2 (mul_lt_mul_of_pos_left hnn (pow_pos hA 7)))

theorem pair_lt_of_block_height_lt_one {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (hA : 0 < n746359 w u)
    (h : scaled_from_cols_weight_le w u < 1) : max (w (u 0)) (w (u 1)) < n746359 w u ∨ max (w (u 2)) (w (u 3)) < n746359 w u := by
  unfold scaled_from_cols_weight_le at h
  rw [div_lt_one₀ hA] at h
  exact min_lt_iff.1 h

theorem lt_sq_mul_of_pow_lt {E N s : Γ} (h_arg_11938 : 0 < E) (h : (E * N) ^ 7 < (s * E) ^ 14) : N < s ^ 2 * E := by
  have h' : (E * N) ^ 7 < (E * (s ^ 2 * E)) ^ 7 := by
    rw [show (E * (s ^ 2 * E)) ^ 7 = (s * E) ^ 14 by
      rw [mul_left_comm, ← pow_two, ← mul_pow, ← pow_mul]]
    exact h
  have h'' := lt_of_pow_lt_pow_left' 7 h'
  exact lt_of_mul_lt_mul_left' h''


theorem normalized_pair_sum_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) {u : Fin 4 → F} (hu : Com_101 D u) (hN : SquareCornerBounds D w u) (h13 : w (u 1) = w (u 3)) :
    ((w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / scaled_from_cols_weight_le w u ^ 5) ^ 7 ≤ (f670928 D w u * o153732 D w u) ^ 7 := by
  have hA := valuation_max_pos_of_generic w hu
  have h_loc_20595 : u 0 + u 1 = -(u 2 + u 3) := by linear_combination has_sum_fourfold_product hu
  have hb : w (u 0 + u 1) = w (u 2 + u 3) := by rw [h_loc_20595, Valuation.map_neg]
  have hei_103 : w (u 0) = w (u 1) := by
    calc w (u 0) = w ((u 0 + u 1) - u 1) := by ring_nf
      _ = w (u 1) := by rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w hN.2.1
  have h23 : w (u 2) = w (u 3) := by
    calc w (u 2) = w ((u 2 + u 3) - u 3) := by ring_nf
      _ = w (u 3) := by
        rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w (hb ▸ hN.2.2)
  have hnA : n746359 w u = w (u 1) := by
    refine le_antisymm (Finset.sup_le fun i _ => ?_) (valuation_le_coordinate_bound w u 1)
    rcases i with ⟨_ | _ | _ | _ | n, hn⟩
    · exact hei_103.le
    · exact le_rfl
    · exact (h23.trans h13.symm).le
    · exact h13.symm.le
    · omega
  have aev_102 : scaled_from_cols_weight_le w u = 1 := by
    have eva_108 : w (u 1) ≠ 0 := (Valuation.ne_zero_iff w).2 (hu.ne 1)
    unfold scaled_from_cols_weight_le
    rw [hnA, hei_103, h23, ← h13, max_self, min_self, div_self eva_108]
  rw [aev_102, one_pow, div_one]
  refine pow_le_pow_left₀ zero_le ?_ 7
  rw [pow_two, ← mul_assoc, mul_comm _ (f670928 D w u)]
  refine mul_le_mul' le_rfl ?_
  have key := pair_sum_seventh_mul_height_le D w u hu
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hA 7), mul_comm (o153732 D w u)]
  exact key

end PolynomialValuation_5

theorem intermediate_field_linear_independence_3 : intermediate_field_independence_condition_2 := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hδ hq hL hnn
  have h_loc_1176 := hS K F D u hu w δ q h2 hδ hq
  have int_109 : arithmetic_compatibility_of_three_comparisons D w δ u = strict_valuation_product_bounds D w δ u := h_loc_1176.2.2 hnn
  have h_ne_zero_1198 := PolynomialValuation_5.valuation_max_pos_of_generic w hu
  have hE : 0 < f670928 D w u := lt_of_le_of_lt zero_le hnn
  have hs1 : scaled_from_cols_weight_le w u ≤ 1 := PolynomialValuation_5.block_height_le_one w u h_ne_zero_1198
  have hs0 : 0 < scaled_from_cols_weight_le w u := PolynomialValuation_5.scaled_height_pos w hu
  unfold w_arith.LevelSeven_1.strict_valuation_product_bounds at int_109
  set R := arithmetic_compatibility_of_three_comparisons D w δ u with h_loc_18331
  set E := f670928 D w u with h_loc_18443
  set N := o153732 D w u with h_loc_22791
  set s := scaled_from_cols_weight_le w u with h_arg_579
  set J := valuation_threshold_1 D w δ u with h_loc_2352
  set b := w (u 0 + u 1) with h_arg_12842
  set A := n746359 w u with h_arg_14139
  have h_le_425 : (E * N) ^ 7 ≤ R := int_109 ▸ le_max_of_le_left (le_max_left _ _)
  have h_le_6303 : ((b / A) ^ 7 * E ^ 2 / s ^ 5) ^ 7 ≤ R := int_109 ▸ le_max_of_le_left (le_max_right _ _)
  have h_le_5312 : (s * E) ^ 6 * J ^ 8 ≤ R := int_109 ▸ le_max_of_le_right (le_max_left _ _)
  have h_le_7274 : J ^ 14 ≤ R := int_109 ▸ le_max_of_le_right (le_max_right _ _)
  have h_loc_20930 : (E * N) ^ 7 < R := by
    by_contra hc
    have h_loc_20263 : R = (E * N) ^ 7 := le_antisymm (not_lt.1 hc) h_le_425
    by_cases hN : SquareCornerBounds D w u
    · rcases lt_trichotomy (w (u 1)) (w (u 3)) with h | h | h
      · exact PolynomialValuation_5.generic_quadratic_estimate hA hS K F D u hu w δ q h2 hδ hq hL hnn hN h h_loc_20263
      · exact PolynomialValuation_5.local_comparison_equal_values hA hS K F D u hu w δ q h2 hδ hq hL hnn hN h h_loc_20263
      · exact PolynomialValuation_5.local_comparison_of_permutation hA hS K F D u hu w δ q h2 hδ hq hL hnn hN h h_loc_20263
    · have hbe := PolynomialValuation_5.pair_sum_eq_scaled_norm w hu hnn hN
      have hslt := PolynomialValuation_5.block_height_lt_one w hu hnn hN
      rcases PolynomialValuation_5.pair_lt_of_block_height_lt_one w u h_ne_zero_1198 hslt with hV | hV
      · exact PolynomialValuation_5.generic_fiber_quadratic_bound hA hS K F D u hu w δ q h2 hδ hq hL hnn hN hV hbe hslt h_loc_20263
      · exact PolynomialValuation_5.local_comparison_pair_sums hA hS K F D u hu w δ q h2 hδ hq hL hnn hN hV hbe hslt h_loc_20263
  have h_loc_14013 : ∀ X : Γ, ((b / A) ^ 7 * E ^ 2 / s ^ 5) ^ 7 ≤ X → (s * E) ^ 6 * J ^ 8 ≤ X →
      J ^ 14 ≤ X → R ≤ X := by
    intro X h1 h2' h3
    have : R ≤ max ((E * N) ^ 7) X := by
      rw [int_109]
      exact max_le (max_le (le_max_left _ _) (le_max_of_le_right h1))
        (max_le (le_max_of_le_right h2') (le_max_of_le_right h3))
    rcases le_max_iff.1 this with h | h
    · exact absurd (lt_of_lt_of_le h_loc_20930 h) (lt_irrefl _)
    · exact h
  by_cases hN : SquareCornerBounds D w u
  ·
    have pol_110 : ((b / A) ^ 7 * E ^ 2 / s ^ 5) ^ 7 < R := by
      rcases lt_trichotomy (w (u 1)) (w (u 3)) with h | h | h
      · by_contra hc
        exact PolynomialValuation_5.generic_tuple_estimate hA hS K F D u hu w δ q h2 hδ hq hL hnn hN h h_loc_20930
          (le_antisymm (not_lt.1 hc) h_le_6303)
      · exact lt_of_le_of_lt (PolynomialValuation_5.normalized_pair_sum_bound w hu hN h) h_loc_20930
      · by_contra hc
        exact PolynomialValuation_5.local_comparison_of_power_gap hA hS K F D u hu w δ q h2 hδ hq hL hnn hN h h_loc_20930
          (le_antisymm (not_lt.1 hc) h_le_6303)
    have blo_104 : J < s * E := by
      by_contra hc
      push Not at hc
      refine PolynomialValuation_5.local_comparison_of_test_element hA hS K F D u hu w δ q h2 hδ hq hL hnn hN h_loc_20930 pol_110 hc
        (le_antisymm ?_ h_le_7274)
      have h_le_8288 : (s * E) ^ 6 * J ^ 8 ≤ J ^ 14 := by
        rw [show J ^ 14 = J ^ 6 * J ^ 8 by rw [← pow_add]]
        exact mul_le_mul' (pow_le_pow_left₀ zero_le hc 6) le_rfl
      have : R ≤ max (max ((E * N) ^ 7) (((b / A) ^ 7 * E ^ 2 / s ^ 5) ^ 7)) (J ^ 14) := by
        rw [int_109]
        exact max_le (le_max_left _ _) (max_le (le_max_of_le_right h_le_8288) (le_max_right _ _))
      rcases le_max_iff.1 this with h | h
      · exact absurd (lt_of_lt_of_le (max_lt h_loc_20930 pol_110) h) (lt_irrefl _)
      · exact h
    have h_le_4206 : J ^ 14 ≤ (s * E) ^ 6 * J ^ 8 := by
      rw [show J ^ 14 = J ^ 6 * J ^ 8 by rw [← pow_add]]
      exact mul_le_mul' (pow_le_pow_left₀ zero_le blo_104.le 6) le_rfl
    have h_loc_5742 : R = (s * E) ^ 6 * J ^ 8 := by
      refine le_antisymm ?_ h_le_5312
      have : R ≤ max (max ((E * N) ^ 7) (((b / A) ^ 7 * E ^ 2 / s ^ 5) ^ 7)) ((s * E) ^ 6 * J ^ 8) := by
        rw [int_109]
        exact max_le (le_max_left _ _) (max_le (le_max_right _ _) (le_max_of_le_right h_le_4206))
      rcases le_max_iff.1 this with h | h
      · exact absurd (lt_of_lt_of_le (max_lt h_loc_20930 pol_110) h) (lt_irrefl _)
      · exact h
    have polynomial_relation_iff : (s * E) ^ 6 * J ^ 8 ≤ (s * E) ^ 14 := by
      rw [show (s * E) ^ 14 = (s * E) ^ 6 * (s * E) ^ 8 by rw [← pow_add]]
      exact mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le blo_104.le 8)
    refine ⟨PolynomialValuation_5.lt_sq_mul_of_pow_lt hE (lt_of_lt_of_le h_loc_20930 (h_loc_5742 ▸ polynomial_relation_iff)), fun h => absurd hN h,
      fun _ => ⟨h_loc_5742, blo_104, h_loc_20930, pol_110⟩⟩
  ·
    have hbe : b = s * A := PolynomialValuation_5.pair_sum_eq_scaled_norm w hu hnn hN
    have hslt := PolynomialValuation_5.block_height_lt_one w hu hnn hN
    have h_loc_15895 : ((b / A) ^ 7 * E ^ 2 / s ^ 5) ^ 7 = (s * E) ^ 14 := by
      rw [hbe, mul_div_cancel_right₀ _ h_ne_zero_1198.ne']
      have h7 : s ^ 7 * E ^ 2 / s ^ 5 = (s * E) ^ 2 := by
        rw [show s ^ 7 * E ^ 2 = s ^ 5 * (s * E) ^ 2 by rw [mul_pow, ← mul_assoc, ← pow_add]]
        exact mul_div_cancel_left₀ _ (pow_ne_zero _ hs0.ne')
      rw [h7, ← pow_mul]
    have blo_104 : J ≤ s * E := by
      by_contra hc
      push Not at hc
      have hlt : (s * E) ^ 14 < J ^ 14 := pow_lt_pow_left₀ hc zero_le (by norm_num)
      have hR : R = J ^ 14 := by
        refine le_antisymm (h_loc_14013 _ (h_loc_15895 ▸ hlt.le) ?_ le_rfl) h_le_7274
        rw [show J ^ 14 = J ^ 6 * J ^ 8 by rw [← pow_add]]
        exact mul_le_mul' (pow_le_pow_left₀ zero_le hc.le 6) le_rfl
      rcases PolynomialValuation_5.pair_lt_of_block_height_lt_one w u h_ne_zero_1198 hslt with hV | hV
      · exact PolynomialValuation_5.local_comparison_small_pair hA hS K F D u hu w δ q h2 hδ hq hL hnn hN hV hbe hslt h_loc_20930 hc hR
      · exact PolynomialValuation_5.local_comparison_of_negation hA hS K F D u hu w δ q h2 hδ hq hL hnn hN hV hbe hslt h_loc_20930 hc hR
    have h_loc_20263 : R = (s * E) ^ 14 := by
      refine le_antisymm (h_loc_14013 _ h_loc_15895.le ?_ (pow_le_pow_left₀ zero_le blo_104 14)) (h_loc_15895 ▸ h_le_6303)
      rw [show (s * E) ^ 14 = (s * E) ^ 6 * (s * E) ^ 8 by rw [← pow_add]]
      exact mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le blo_104 8)
    exact ⟨PolynomialValuation_5.lt_sq_mul_of_pow_lt hE (h_loc_20263 ▸ h_loc_20930), fun _ => ⟨hslt, h_loc_20263⟩, fun h => absurd h hN⟩

end w_arith.LevelSeven_1
