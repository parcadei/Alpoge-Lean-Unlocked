import P.FieldValuedPoint_M60787

noncomputable section

namespace w_arith.ExtValProp

open Classical w_arith.PolyValuations w_arith.BaseValGeom IntermediateField

namespace fermionic_vacuum_relations_hold

def mk (r : ℝ) (n : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem eq_lex_coordinates_of_ne_zero {x : Γ} (hx : x ≠ 0) : x = mk (eta_100 x) (-sum_109 x) := by
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  simp only [mk, eta_100, sum_109, hx, dite_false, WithZero.unzero_coe, neg_neg]
  rfl

theorem lex_real_part_of_pair (r : ℝ) (n : ℤ) : eta_100 (mk r n) = r := by
  simp [eta_100, mk]

theorem mem_level_of_galois_compatibility (r : ℝ) (n : ℤ) : sum_109 (mk r n) = -n := by
  simp [sum_109, mk]

theorem lex_le_iff_1 {r r' : ℝ} {n n' : ℤ} : mk r n ≤ mk r' n' ↔ r < r' ∨ (r = r' ∧ n ≤ n') := by
  simp only [mk, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  exact Prod.Lex.toLex_le_toLex

theorem mk_lt_mk_iff_1 {r r' : ℝ} {n n' : ℤ} : mk r n < mk r' n' ↔ r < r' ∨ (r = r' ∧ n < n') := by
  simp only [mk, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
  exact Prod.Lex.toLex_lt_toLex

theorem fin_four_cases_1 (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

theorem eq_zero_of_finsum_eq_zero {ι : Type} (f : ι → ℤ) (hfin : {d | f d ≠ 0}.Finite) (hsum : ∑ᶠ d, f d = 0)
    (hpos : ∀ d, 0 ≤ f d) (d0 : ι) : f d0 = 0 := by
  classical
  set s : Finset ι := hfin.toFinset ∪ {d0} with hs
  have hsub : Function.support f ⊆ ↑s := by
    intro d hd
    exact Finset.mem_union_left _ (hfin.mem_toFinset.mpr hd)
  rw [finsum_eq_sum_of_support_subset f hsub] at hsum
  have h1 := Finset.single_le_sum (fun i _ => hpos i) (show d0 ∈ s by simp [hs])
  have h2 := hpos d0
  have h3 := Finset.sum_nonneg (fun i (_ : i ∈ s) => hpos i)
  omega

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem norm_lt_one_of_weight_lt_one (S : DirectionalValuationData 2 K F D) {x y : F} (h : S.wei_121 x < S.wei_121 y) (d : S.Dir) :
    S.w d x < S.w d y := by
  have hy : y ≠ 0 := by rintro rfl; simp at h
  by_cases hx : x = 0
  · subst hx
    simp only [map_zero]
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy)
  have e1 := eq_lex_coordinates_of_ne_zero ((Valuation.ne_zero_iff S.wei_121).mpr hx)
  have e2 := eq_lex_coordinates_of_ne_zero ((Valuation.ne_zero_iff S.wei_121).mpr hy)
  rw [S.sum_compl_eq_zero_1] at e1 e2
  rw [e1, e2, mk_lt_mk_iff_1] at h
  have spe_100 := eq_lex_coordinates_of_ne_zero ((Valuation.ne_zero_iff (S.w d)).mpr hx)
  have finite_prime_condition_of_max_valuation_diff := eq_lex_coordinates_of_ne_zero ((Valuation.ne_zero_iff (S.w d)).mpr hy)
  rw [S.size] at spe_100 finite_prime_condition_of_max_valuation_diff
  rw [spe_100, finite_prime_condition_of_max_valuation_diff, mk_lt_mk_iff_1]
  rcases h with h | ⟨_, h⟩
  · exact Or.inl h
  · simp at h

theorem order_nonneg_of_le_base (S : DirectionalValuationData 2 K F D) {g : F} (hg : g ≠ 0) (d : S.Dir)
    (h : S.w d g ≤ S.wei_121 g) : 0 ≤ sum_109 (S.w d g) := by
  have e1 := eq_lex_coordinates_of_ne_zero ((Valuation.ne_zero_iff S.wei_121).mpr hg)
  rw [S.sum_compl_eq_zero_1] at e1
  have spe_100 := eq_lex_coordinates_of_ne_zero ((Valuation.ne_zero_iff (S.w d)).mpr hg)
  rw [S.size] at spe_100
  rw [spe_100, e1, lex_le_iff_1] at h
  rcases h with h | ⟨_, h⟩
  · exact absurd h (lt_irrefl _)
  · omega

theorem deriv_sym_line (S : DirectionalValuationData 2 K F D) {g : F} (hg : g ≠ 0) (d : S.Dir) (h : sum_109 (S.w d g) = 0) :
    S.w d g = S.wei_121 g := by
  have e1 := eq_lex_coordinates_of_ne_zero ((Valuation.ne_zero_iff S.wei_121).mpr hg)
  rw [S.sum_compl_eq_zero_1] at e1
  have spe_100 := eq_lex_coordinates_of_ne_zero ((Valuation.ne_zero_iff (S.w d)).mpr hg)
  rw [S.size] at spe_100
  rw [spe_100, h]
  exact e1.symm

def supported_monomial_degree_bound (w : Valuation F Γ) (a : Fin 4 → F) : Γ := max (w (a 0)) (w (a 1))

def dot_product_singleton_words (w : Valuation F Γ) (a : Fin 4 → F) : Γ := max (w (a 2)) (w (a 3))

def sum_vanishes_iff_on_uniqueness_sets (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) : Γ :=
  Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D a q.1 q.2)

def mul_mem_both (D : Derivation K F F) (a : Fin 4 → F) (i j : Fin 4) : F := exi_101 D a i j / (a i * a j)

theorem valuation_max_four_eq (w : Valuation F Γ) (a : Fin 4 → F) : n746359 w a = max (supported_monomial_degree_bound w a) (dot_product_singleton_words w a) := by
  unfold n746359 supported_monomial_degree_bound dot_product_singleton_words
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    rcases fin_four_cases_1 i with rfl | rfl | rfl | rfl <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _)

theorem derivation_entry_eq_vec_mul_inverse (w : Valuation F Γ) (a : Fin 4 → F) (h : ∀ i, a i ≠ 0) :
    derivation_embedding_entry D w a = sum_vanishes_iff_on_uniqueness_sets D w a / (supported_monomial_degree_bound w a * dot_product_singleton_words w a) := by
  have h1 : supported_monomial_degree_bound w a ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff w).mpr (h 0)) (le_max_left _ _))
  have h2 : dot_product_singleton_words w a ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff w).mpr (h 2)) (le_max_left _ _))
  have hN : max (supported_monomial_degree_bound w a) (dot_product_singleton_words w a) ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.mpr h1) (le_max_left _ _))
  have hn : min (supported_monomial_degree_bound w a) (dot_product_singleton_words w a) ≠ 0 := by
    rcases min_choice (supported_monomial_degree_bound w a) (dot_product_singleton_words w a) with e | e <;> rw [e] <;> assumption
  show sum_vanishes_iff_on_uniqueness_sets D w a / n746359 w a ^ 2 / (min (supported_monomial_degree_bound w a) (dot_product_singleton_words w a) / n746359 w a) = _
  rw [valuation_max_four_eq, ← max_mul_min (supported_monomial_degree_bound w a) (dot_product_singleton_words w a)]
  field_simp

theorem fiber_sum_pos (w : Valuation F Γ) {a : Fin 4 → F} (hs : Com_101 D a) : 0 < sum_vanishes_iff_on_uniqueness_sets D w a :=
  lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hs.mat_109 0 1 (by decide)))
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D a q.1 q.2)) (Finset.mem_univ (0, 1)))

theorem wronskian_le_max (w : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) : w (exi_101 D a i j) ≤ sum_vanishes_iff_on_uniqueness_sets D w a :=
  Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D a q.1 q.2)) (Finset.mem_univ (i, j))

theorem wronskian_self_1 (a : Fin 4 → F) (i : Fin 4) : exi_101 D a i i = 0 := by
  simp only [exi_101]; ring

theorem minor_swap_eq_neg (a : Fin 4 → F) (i j : Fin 4) : exi_101 D a j i = -exi_101 D a i j := by
  simp only [exi_101]; ring

theorem min_115 (a : Fin 4 → F) (i j k : Fin 4) :
    a k * exi_101 D a i j = a i * exi_101 D a k j - a j * exi_101 D a k i := by
  simp only [exi_101]; ring

theorem pair_difference_identity (a : Fin 4 → F) (h : ∀ i, a i ≠ 0) (i j k l : Fin 4) :
    mul_mem_both D a k l - mul_mem_both D a i j = mul_mem_both D a j l - mul_mem_both D a i k := by
  unfold mul_mem_both exi_101
  have := h i; have := h j; have := h k; have := h l
  field_simp
  ring

theorem derivation_eighth_power_balance [CharZero F] {b : Fin 4 → F} (he : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
  have h := congrArg D he
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat] at h
  have h_loc_9582 : (8 : F) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h_loc_9582
  linear_combination h

theorem eighth_power_derivation_relation {b : Fin 4 → F} (he : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2)) :
    b 2 ^ 7 * b 1 * exi_101 D b 2 3 - b 0 ^ 7 * b 3 * exi_101 D b 0 1 = loc_100 b * exi_101 D b 1 3 := by
  unfold loc_100 exi_101
  linear_combination (-(b 1 * D (b 3))) * he + (b 1 * b 3) * hD

theorem eighth_power_derivation_identity {b : Fin 4 → F} (he : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2)) :
    b 3 ^ 7 * b 0 * exi_101 D b 2 3 - b 1 ^ 7 * b 2 * exi_101 D b 0 1 = loc_100 b * exi_101 D b 0 2 := by
  unfold loc_100 exi_101
  linear_combination (-(b 0 * D (b 2))) * he + (b 0 * b 2) * hD

end fermionic_vacuum_relations_hold

namespace fermionic_vacuum_relations_hold

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem normalized_lt_iff {x m T N : Γ} (hN : 0 < N) : x / N ^ 2 < m / N * (T / N ^ 2) ↔ N * x < m * T := by
  rw [div_mul_div_comm, div_lt_div_iff₀ (pow_pos hN 2) (mul_pos hN (pow_pos hN 2))]
  rw [show x * (N * N ^ 2) = (N * x) * N ^ 2 by ac_rfl]
  exact mul_lt_mul_iff_of_pos_right (pow_pos hN 2)

theorem valuation_eq_of_pow_sub_lt_1 (w : Valuation F Γ) {x y : F} {N : Γ} (hmax : max (w x) (w y) = N)
    (h : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  have hx : w x ≤ N := hmax ▸ le_max_left _ _
  have hy : w y ≤ N := hmax ▸ le_max_right _ _
  rcases max_choice (w x) (w y) with e | e
  · have h_loc_6434 : w x = N := e ▸ hmax
    refine ⟨h_loc_6434, ?_⟩
    by_contra eva_108
    have hlt : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow, h_loc_6434]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hy eva_108) zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left w hlt, map_pow, h_loc_6434] at h
    exact lt_irrefl _ h
  · have h_le_2894 : w y = N := e ▸ hmax
    refine ⟨?_, h_le_2894⟩
    by_contra eva_108
    have hlt : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow, h_le_2894]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hx eva_108) zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right w hlt, map_pow, h_le_2894] at h
    exact lt_irrefl _ h

theorem valuation_size_transform (w : Valuation F Γ) (a : Fin 4 → F) : n746359 w (exi_116 a) = n746359 w a := by
  rw [valuation_max_four_eq, valuation_max_four_eq, max_comm]
  rfl

theorem pair_swap_eq_comp_swaps (a : Fin 4 → F) : exi_116 a = fun i => a (i + 2) := by
  funext i
  rcases fin_four_cases_1 i with rfl | rfl | rfl | rfl <;> rfl

theorem reindexed_height_eq (w : Valuation F Γ) (a : Fin 4 → F) : sum_vanishes_iff_on_uniqueness_sets D w (exi_116 a) = sum_vanishes_iff_on_uniqueness_sets D w a := by
  have e : ∀ i : Fin 4, i + 2 + 2 = i := by decide
  unfold sum_vanishes_iff_on_uniqueness_sets
  rw [pair_swap_eq_comp_swaps]
  apply le_antisymm
  · apply Finset.sup_le
    intro q _
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D a q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))
  · apply Finset.sup_le
    intro q _
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D (fun i => a (i + 2)) q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))
    have h2 : exi_101 D (fun i => a (i + 2)) (q.1 + 2) (q.2 + 2) = exi_101 D a q.1 q.2 := by
      simp only [exi_101, e]
    rw [h2] at this
    exact this

theorem mat_110 [CharZero F] (w : Valuation F Γ) (δ : F → F) {b : Fin 4 → F}
    (he : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (eva_108 : ∀ i, b i ≠ 0) (hT : 0 < sum_vanishes_iff_on_uniqueness_sets D w b)
    (hR : measure_regular_on D w δ b) :
    dot_product_singleton_words w b * w (exi_101 D b 0 1) < supported_monomial_degree_bound w b * sum_vanishes_iff_on_uniqueness_sets D w b ∧ supported_monomial_degree_bound w b * w (exi_101 D b 2 3) < dot_product_singleton_words w b * sum_vanishes_iff_on_uniqueness_sets D w b ∧
    w (exi_101 D b 0 1) < sum_vanishes_iff_on_uniqueness_sets D w b ∧ w (exi_101 D b 2 3) < sum_vanishes_iff_on_uniqueness_sets D w b := by
  have hx : ∀ i, 0 < w (b i) := fun i => (Valuation.pos_iff w).mpr (eva_108 i)
  have hm1 : 0 < supported_monomial_degree_bound w b := lt_of_lt_of_le (hx 0) (le_max_left _ _)
  have hNe : n746359 w b = max (supported_monomial_degree_bound w b) (dot_product_singleton_words w b) := valuation_max_four_eq w b
  have hN : 0 < n746359 w b := by rw [hNe]; exact lt_of_lt_of_le hm1 (le_max_left _ _)
  have h_loc_7437 : supported_monomial_degree_bound w b ≤ n746359 w b := hNe ▸ le_max_left _ _
  have h_le_2809 : dot_product_singleton_words w b ≤ n746359 w b := hNe ▸ le_max_right _ _
  unfold measure_regular_on at hR
  split_ifs at hR with hem
  · have h_loc_3235 : supported_monomial_degree_bound w b < n746359 w b := by
      have h := hem
      unfold e721402 at h
      rw [div_lt_iff₀ hN, one_mul] at h
      exact h
    have h1 : n746359 w b * w (exi_101 D b 0 1) < supported_monomial_degree_bound w b * sum_vanishes_iff_on_uniqueness_sets D w b := by
      have h := hR.1
      unfold exists_factorial_unit_bound e721402 f670928 at h
      exact (normalized_lt_iff hN).mp h
    have par_101 : dot_product_singleton_words w b = n746359 w b := by
      rcases lt_max_iff.mp (hNe ▸ h_loc_3235) with h | h
      · exact absurd h (lt_irrefl _)
      · rw [hNe, max_eq_right h.le]
    have scaled_corrections_mem_valuation_subring : w (exi_101 D b 0 1) < sum_vanishes_iff_on_uniqueness_sets D w b :=
      (mul_lt_mul_iff_of_pos_left hN).mp (h1.trans_le (mul_le_mul' h_loc_7437 le_rfl))
    have hbe : w (loc_100 b) ≤ supported_monomial_degree_bound w b ^ 8 := by
      unfold loc_100
      refine (w.map_sub _ _).trans (max_le ?_ ?_) <;> rw [map_pow]
      · exact pow_le_pow_left' (le_max_left _ _) 8
      · exact pow_le_pow_left' (le_max_right _ _) 8
    have h_loc_17294 : supported_monomial_degree_bound w b ^ 8 < n746359 w b ^ 8 := pow_lt_pow_left₀ h_loc_3235 zero_le (by norm_num)
    have h_exists_3 := valuation_eq_of_pow_sub_lt_1 w (x := b 2) (y := b 3) (N := n746359 w b) par_101 (by
      rw [show b 2 ^ 8 - b 3 ^ 8 = loc_100 b by unfold loc_100; linear_combination -he]
      exact hbe.trans_lt h_loc_17294)
    have hD := derivation_eighth_power_balance (D := D) he
    have hB : n746359 w b ^ 7 * (supported_monomial_degree_bound w b * w (exi_101 D b 2 3)) ≤ supported_monomial_degree_bound w b ^ 8 * sum_vanishes_iff_on_uniqueness_sets D w b := by
      have eval2_smul_of_is_homogeneous : supported_monomial_degree_bound w b ^ 7 * (n746359 w b * w (exi_101 D b 0 1)) < supported_monomial_degree_bound w b ^ 8 * sum_vanishes_iff_on_uniqueness_sets D w b := by
        rw [show supported_monomial_degree_bound w b ^ 8 * sum_vanishes_iff_on_uniqueness_sets D w b = supported_monomial_degree_bound w b ^ 7 * (supported_monomial_degree_bound w b * sum_vanishes_iff_on_uniqueness_sets D w b) by
          rw [pow_succ, mul_assoc]]
        exact mul_lt_mul_of_pos_left h1 (pow_pos hm1 7)
      by_cases hk : w (b 0) ≤ w (b 1)
      · have hx1 : w (b 1) = supported_monomial_degree_bound w b := (max_eq_right hk).symm
        have e := eighth_power_derivation_relation he hD
        have wed_100 := w.map_add (b 0 ^ 7 * b 3 * exi_101 D b 0 1) (loc_100 b * exi_101 D b 1 3)
        rw [← eq_add_of_sub_eq' e] at wed_100
        simp only [map_mul, map_pow, h_exists_3.1, h_exists_3.2, hx1] at wed_100
        rw [show n746359 w b ^ 7 * (supported_monomial_degree_bound w b * w (exi_101 D b 2 3)) =
          n746359 w b ^ 7 * supported_monomial_degree_bound w b * w (exi_101 D b 2 3) from (mul_assoc _ _ _).symm]
        refine wed_100.trans (max_le ?_ ?_)
        · refine le_trans ?_ eval2_smul_of_is_homogeneous.le
          rw [show supported_monomial_degree_bound w b ^ 7 * (n746359 w b * w (exi_101 D b 0 1)) =
            supported_monomial_degree_bound w b ^ 7 * n746359 w b * w (exi_101 D b 0 1) from (mul_assoc _ _ _).symm]
          exact mul_le_mul' (mul_le_mul' (pow_le_pow_left' (le_max_left _ _) 7) le_rfl) le_rfl
        · exact mul_le_mul' hbe (wronskian_le_max w b 1 3)
      · have hx0 : w (b 0) = supported_monomial_degree_bound w b := (max_eq_left (le_of_not_ge hk)).symm
        have e := eighth_power_derivation_identity he hD
        have wed_100 := w.map_add (b 1 ^ 7 * b 2 * exi_101 D b 0 1) (loc_100 b * exi_101 D b 0 2)
        rw [← eq_add_of_sub_eq' e] at wed_100
        simp only [map_mul, map_pow, h_exists_3.1, h_exists_3.2, hx0] at wed_100
        rw [show n746359 w b ^ 7 * (supported_monomial_degree_bound w b * w (exi_101 D b 2 3)) =
          n746359 w b ^ 7 * supported_monomial_degree_bound w b * w (exi_101 D b 2 3) from (mul_assoc _ _ _).symm]
        refine wed_100.trans (max_le ?_ ?_)
        · refine le_trans ?_ eval2_smul_of_is_homogeneous.le
          rw [show supported_monomial_degree_bound w b ^ 7 * (n746359 w b * w (exi_101 D b 0 1)) =
            supported_monomial_degree_bound w b ^ 7 * n746359 w b * w (exi_101 D b 0 1) from (mul_assoc _ _ _).symm]
          exact mul_le_mul' (mul_le_mul' (pow_le_pow_left' (le_max_right _ _) 7) le_rfl) le_rfl
        · exact mul_le_mul' hbe (wronskian_le_max w b 0 2)
    have polynomial_data_11 : 0 < n746359 w b ^ 7 := pow_pos hN 7
    have h_le_2842 : supported_monomial_degree_bound w b ^ 7 < n746359 w b ^ 7 := pow_lt_pow_left₀ h_loc_3235 zero_le (by norm_num)
    have BinaryPolynomial_1 : w (exi_101 D b 2 3) < sum_vanishes_iff_on_uniqueness_sets D w b := by
      have h2 : n746359 w b ^ 7 * (supported_monomial_degree_bound w b * w (exi_101 D b 2 3)) < n746359 w b ^ 7 * (supported_monomial_degree_bound w b * sum_vanishes_iff_on_uniqueness_sets D w b) := by
        refine hB.trans_lt ?_
        rw [show supported_monomial_degree_bound w b ^ 8 * sum_vanishes_iff_on_uniqueness_sets D w b = supported_monomial_degree_bound w b ^ 7 * (supported_monomial_degree_bound w b * sum_vanishes_iff_on_uniqueness_sets D w b) by
          rw [pow_succ, mul_assoc]]
        exact mul_lt_mul_of_pos_right h_le_2842 (mul_pos hm1 hT)
      exact (mul_lt_mul_iff_of_pos_left hm1).mp ((mul_lt_mul_iff_of_pos_left polynomial_data_11).mp h2)
    have A2 : supported_monomial_degree_bound w b * w (exi_101 D b 2 3) < dot_product_singleton_words w b * sum_vanishes_iff_on_uniqueness_sets D w b := by
      rw [par_101]
      have h2 : n746359 w b ^ 7 * (supported_monomial_degree_bound w b * w (exi_101 D b 2 3)) < n746359 w b ^ 7 * (n746359 w b * sum_vanishes_iff_on_uniqueness_sets D w b) := by
        refine hB.trans_lt ?_
        rw [show n746359 w b ^ 7 * (n746359 w b * sum_vanishes_iff_on_uniqueness_sets D w b) = n746359 w b ^ 8 * sum_vanishes_iff_on_uniqueness_sets D w b by
          rw [pow_succ (n746359 w b) 7, mul_assoc]]
        exact mul_lt_mul_of_pos_right h_loc_17294 hT
      exact (mul_lt_mul_iff_of_pos_left polynomial_data_11).mp h2
    exact ⟨by rw [par_101]; exact h1, A2, scaled_corrections_mem_valuation_subring, BinaryPolynomial_1⟩
  · have h_loc_8674 : supported_monomial_degree_bound w b = n746359 w b := by
      refine le_antisymm h_loc_7437 ?_
      have h := not_lt.mp hem
      unfold e721402 at h
      rw [le_div_iff₀ hN, one_mul] at h
      exact h
    have h_loc_22098 : dot_product_singleton_words w b = n746359 w b := by
      have h := hR.1
      unfold e721402 at h
      rw [valuation_size_transform] at h
      exact (div_eq_one_iff_eq hN.ne').mp h
    have hnn : max (w (exi_101 D b 0 1)) (w (exi_101 D b 2 3)) < sum_vanishes_iff_on_uniqueness_sets D w b := by
      have h := hR.2.2.1
      unfold o153732 f670928 at h
      exact (div_lt_div_iff_of_pos_right (pow_pos hN 2)).mp h
    have scaled_corrections_mem_valuation_subring := lt_of_le_of_lt (le_max_left _ _) hnn
    have BinaryPolynomial_1 := lt_of_le_of_lt (le_max_right _ _) hnn
    rw [h_loc_8674, h_loc_22098]
    exact ⟨mul_lt_mul_of_pos_left scaled_corrections_mem_valuation_subring hN, mul_lt_mul_of_pos_left BinaryPolynomial_1 hN, scaled_corrections_mem_valuation_subring, BinaryPolynomial_1⟩

theorem strict_valuation_product_bounds [CharZero F] (w : Valuation F Γ) (δ : F → F) {a : Fin 4 → F} (hs : Com_101 D a)
    (s : Bool) (hR : measure_regular_on D w δ (max_101 s a)) :
    dot_product_singleton_words w a * w (exi_101 D a 0 1) < supported_monomial_degree_bound w a * sum_vanishes_iff_on_uniqueness_sets D w a ∧ supported_monomial_degree_bound w a * w (exi_101 D a 2 3) < dot_product_singleton_words w a * sum_vanishes_iff_on_uniqueness_sets D w a ∧
    w (exi_101 D a 0 1) < sum_vanishes_iff_on_uniqueness_sets D w a ∧ w (exi_101 D a 2 3) < sum_vanishes_iff_on_uniqueness_sets D w a := by
  cases s
  · exact mat_110 w δ hs.eq hs.ne (fiber_sum_pos w hs) hR
  · have he : exi_116 a 0 ^ 8 + exi_116 a 3 ^ 8 = exi_116 a 1 ^ 8 + exi_116 a 2 ^ 8 := by
      show a 2 ^ 8 + a 1 ^ 8 = a 3 ^ 8 + a 0 ^ 8
      linear_combination -hs.eq
    have eva_108 : ∀ i, exi_116 a i ≠ 0 := by
      intro i
      rcases fin_four_cases_1 i with rfl | rfl | rfl | rfl <;> exact hs.ne _
    have hT : 0 < sum_vanishes_iff_on_uniqueness_sets D w (exi_116 a) := by rw [reindexed_height_eq]; exact fiber_sum_pos w hs
    have h := mat_110 w δ he eva_108 hT hR
    rw [reindexed_height_eq] at h
    exact ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

end fermionic_vacuum_relations_hold

namespace fermionic_vacuum_relations_hold

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem first_pair_entry_le_bound (w : Valuation F Γ) (a : Fin 4 → F) {i : Fin 4} (hi : i = 0 ∨ i = 1) :
    w (a i) ≤ supported_monomial_degree_bound w a := by
  rcases hi with rfl | rfl
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem last_pair_value_le_max (w : Valuation F Γ) (a : Fin 4 → F) {i : Fin 4} (hi : i = 2 ∨ i = 3) :
    w (a i) ≤ dot_product_singleton_words w a := by
  rcases hi with rfl | rfl
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem wronskian_value_swap_1 (w : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) :
    w (exi_101 D a j i) = w (exi_101 D a i j) := by
  rw [minor_swap_eq_neg a i j, Valuation.map_neg]

theorem last_minor_strict_bound (w : Valuation F Γ) {a : Fin 4 → F} (eva_108 : ∀ i, a i ≠ 0) (hT : 0 < sum_vanishes_iff_on_uniqueness_sets D w a)
    (A1 : dot_product_singleton_words w a * w (exi_101 D a 0 1) < supported_monomial_degree_bound w a * sum_vanishes_iff_on_uniqueness_sets D w a)
    (A2 : supported_monomial_degree_bound w a * w (exi_101 D a 2 3) < dot_product_singleton_words w a * sum_vanishes_iff_on_uniqueness_sets D w a)
    (scaled_corrections_mem_valuation_subring : w (exi_101 D a 0 1) < sum_vanishes_iff_on_uniqueness_sets D w a) (BinaryPolynomial_1 : w (exi_101 D a 2 3) < sum_vanishes_iff_on_uniqueness_sets D w a)
    (k l : Fin 4) (hk : k = 0 ∨ k = 1) (hl : l = 2 ∨ l = 3) (hxk : w (a k) = supported_monomial_degree_bound w a)
    (hxl : w (a l) = dot_product_singleton_words w a) : sum_vanishes_iff_on_uniqueness_sets D w a = w (exi_101 D a k l) := by
  have hm1 : 0 < supported_monomial_degree_bound w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (eva_108 0)) (le_max_left _ _)
  have par_101 : 0 < dot_product_singleton_words w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (eva_108 2)) (le_max_left _ _)
  have hp1 : ∀ i j : Fin 4, (i = 0 ∨ i = 1) → (j = 0 ∨ j = 1) →
      w (exi_101 D a i j) ≤ w (exi_101 D a 0 1) := by
    rintro i j (rfl | rfl) (rfl | rfl)
    · simp [wronskian_self_1]
    · exact le_rfl
    · rw [wronskian_value_swap_1 w a 0 1]
    · simp [wronskian_self_1]
  have hp2 : ∀ i j : Fin 4, (i = 2 ∨ i = 3) → (j = 2 ∨ j = 3) →
      w (exi_101 D a i j) ≤ w (exi_101 D a 2 3) := by
    rintro i j (rfl | rfl) (rfl | rfl)
    · simp [wronskian_self_1]
    · exact le_rfl
    · rw [wronskian_value_swap_1 w a 2 3]
    · simp [wronskian_self_1]
  have hc : ∀ i j : Fin 4, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) →
      w (exi_101 D a i j) ≤ w (exi_101 D a k l) ∨ w (exi_101 D a i j) < sum_vanishes_iff_on_uniqueness_sets D w a := by
    intro i j hi hj
    have s1 : supported_monomial_degree_bound w a * w (exi_101 D a i j) ≤ supported_monomial_degree_bound w a * w (exi_101 D a k j) ∨
        supported_monomial_degree_bound w a * w (exi_101 D a i j) ≤ dot_product_singleton_words w a * w (exi_101 D a 0 1) := by
      have wed_100 := w.map_sub (a i * exi_101 D a k j) (a j * exi_101 D a k i)
      rw [← min_115 a i j k, map_mul, map_mul, map_mul, hxk] at wed_100
      rcases le_max_iff.mp wed_100 with h | h
      · exact Or.inl (h.trans (mul_le_mul' (first_pair_entry_le_bound w a hi) le_rfl))
      · exact Or.inr (h.trans (mul_le_mul' (last_pair_value_le_max w a hj) (hp1 k i hk hi)))
    have s2 : dot_product_singleton_words w a * w (exi_101 D a k j) ≤ supported_monomial_degree_bound w a * w (exi_101 D a 2 3) ∨
        dot_product_singleton_words w a * w (exi_101 D a k j) ≤ dot_product_singleton_words w a * w (exi_101 D a k l) := by
      have wed_100 := w.map_sub (a k * exi_101 D a l j) (a j * exi_101 D a l k)
      rw [← min_115 a k j l, map_mul, map_mul, map_mul, hxl, hxk] at wed_100
      rcases le_max_iff.mp wed_100 with h | h
      · exact Or.inl (h.trans (mul_le_mul' le_rfl (hp2 l j hl hj)))
      · refine Or.inr (h.trans (mul_le_mul' (last_pair_value_le_max w a hj) ?_))
        rw [wronskian_value_swap_1 w a k l]
    rcases s1 with s1 | s1
    · rcases s2 with s2 | s2
      · right
        have h3 : w (exi_101 D a k j) < sum_vanishes_iff_on_uniqueness_sets D w a :=
          (mul_lt_mul_iff_of_pos_left par_101).mp (s2.trans_lt A2)
        exact (mul_lt_mul_iff_of_pos_left hm1).mp
          (s1.trans_lt (mul_lt_mul_of_pos_left h3 hm1))
      · left
        have h3 : w (exi_101 D a k j) ≤ w (exi_101 D a k l) := le_of_mul_le_mul_left s2 par_101
        exact le_of_mul_le_mul_left (s1.trans (mul_le_mul' le_rfl h3)) hm1
    · right
      exact (mul_lt_mul_iff_of_pos_left hm1).mp (s1.trans_lt A1)
  have hc' : ∀ i j : Fin 4, (j = 0 ∨ j = 1) → (i = 2 ∨ i = 3) →
      w (exi_101 D a i j) ≤ w (exi_101 D a k l) ∨ w (exi_101 D a i j) < sum_vanishes_iff_on_uniqueness_sets D w a := by
    intro i j hj hi
    rw [wronskian_value_swap_1 w a j i]
    exact hc j i hj hi
  have szp_100 : ∀ i j : Fin 4, w (exi_101 D a i j) ≤ w (exi_101 D a k l) ∨ w (exi_101 D a i j) < sum_vanishes_iff_on_uniqueness_sets D w a := by
    intro i j
    rcases fin_four_cases_1 i with rfl | rfl | rfl | rfl <;> rcases fin_four_cases_1 j with rfl | rfl | rfl | rfl
    all_goals first
      | exact Or.inl (by rw [wronskian_self_1, map_zero]; exact zero_le)
      | exact Or.inr scaled_corrections_mem_valuation_subring
      | exact Or.inr (by rw [wronskian_value_swap_1 w a 0 1]; exact scaled_corrections_mem_valuation_subring)
      | exact Or.inr BinaryPolynomial_1
      | exact Or.inr (by rw [wronskian_value_swap_1 w a 2 3]; exact BinaryPolynomial_1)
      | exact hc _ _ (by decide) (by decide)
      | exact hc' _ _ (by decide) (by decide)
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => w (exi_101 D a q.1 q.2))
  have hq' : sum_vanishes_iff_on_uniqueness_sets D w a = w (exi_101 D a q.1 q.2) := hq
  refine le_antisymm ?_ (wronskian_le_max w a k l)
  rcases szp_100 q.1 q.2 with h | h
  · rw [hq']; exact h
  · rw [← hq'] at h; exact absurd h (lt_irrefl _)

theorem fiber_minor_estimate (w : Valuation F Γ) {a : Fin 4 → F} (hs : Com_101 D a)
    (A1 : dot_product_singleton_words w a * w (exi_101 D a 0 1) < supported_monomial_degree_bound w a * sum_vanishes_iff_on_uniqueness_sets D w a)
    (A2 : supported_monomial_degree_bound w a * w (exi_101 D a 2 3) < dot_product_singleton_words w a * sum_vanishes_iff_on_uniqueness_sets D w a)
    (scaled_corrections_mem_valuation_subring : w (exi_101 D a 0 1) < sum_vanishes_iff_on_uniqueness_sets D w a) (BinaryPolynomial_1 : w (exi_101 D a 2 3) < sum_vanishes_iff_on_uniqueness_sets D w a)
    (k l : Fin 4) (hk : k = 0 ∨ k = 1) (hl : l = 2 ∨ l = 3) (hxk : w (a k) = supported_monomial_degree_bound w a)
    (hxl : w (a l) = dot_product_singleton_words w a) : derivation_embedding_entry D w a = w (mul_mem_both D a k l) := by
  rw [derivation_entry_eq_vec_mul_inverse w a hs.ne, mul_mem_both, Valuation.map_div, map_mul, hxk, hxl,
    last_minor_strict_bound w hs.ne (fiber_sum_pos w hs) A1 A2 scaled_corrections_mem_valuation_subring BinaryPolynomial_1 k l hk hl hxk hxl]

def transfer_of_algebraic_independent_images (w : Valuation F Γ) (a : Fin 4 → F) : Fin 4 := if w (a 0) ≤ w (a 1) then 1 else 0

def opposite_eigenvalues_mul_eq_one (w : Valuation F Γ) (a : Fin 4 → F) : Fin 4 := if w (a 2) ≤ w (a 3) then 3 else 2

theorem first_pair_max_spec (w : Valuation F Γ) (a : Fin 4 → F) :
    (transfer_of_algebraic_independent_images w a = 0 ∨ transfer_of_algebraic_independent_images w a = 1) ∧ w (a (transfer_of_algebraic_independent_images w a)) = supported_monomial_degree_bound w a := by
  unfold transfer_of_algebraic_independent_images supported_monomial_degree_bound
  split_ifs with h
  · exact ⟨Or.inr rfl, (max_eq_right h).symm⟩
  · exact ⟨Or.inl rfl, (max_eq_left (le_of_not_ge h)).symm⟩

theorem last_pair_max_spec (w : Valuation F Γ) (a : Fin 4 → F) :
    (opposite_eigenvalues_mul_eq_one w a = 2 ∨ opposite_eigenvalues_mul_eq_one w a = 3) ∧ w (a (opposite_eigenvalues_mul_eq_one w a)) = dot_product_singleton_words w a := by
  unfold opposite_eigenvalues_mul_eq_one dot_product_singleton_words
  split_ifs with h
  · exact ⟨Or.inr rfl, (max_eq_right h).symm⟩
  · exact ⟨Or.inl rfl, (max_eq_left (le_of_not_ge h)).symm⟩

theorem cross_pair_ne_zero {a : Fin 4 → F} (hs : Com_101 D a) {k l : Fin 4} (hk : k = 0 ∨ k = 1)
    (hl : l = 2 ∨ l = 3) : mul_mem_both D a k l ≠ 0 := by
  have exists_compatible_local_transform : k ≠ l := by
    rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> decide
  exact div_ne_zero (hs.mat_109 k l exists_compatible_local_transform) (mul_ne_zero (hs.ne k) (hs.ne l))

theorem scaled_minor_comparison (w : Valuation F Γ) {a : Fin 4 → F} (hs : Com_101 D a)
    (A1 : dot_product_singleton_words w a * w (exi_101 D a 0 1) < supported_monomial_degree_bound w a * sum_vanishes_iff_on_uniqueness_sets D w a)
    (A2 : supported_monomial_degree_bound w a * w (exi_101 D a 2 3) < dot_product_singleton_words w a * sum_vanishes_iff_on_uniqueness_sets D w a)
    (scaled_corrections_mem_valuation_subring : w (exi_101 D a 0 1) < sum_vanishes_iff_on_uniqueness_sets D w a) (BinaryPolynomial_1 : w (exi_101 D a 2 3) < sum_vanishes_iff_on_uniqueness_sets D w a)
    (com_109 shifted_commutator_sandwich_eq_zero analytic_at_of_local_condition : Fin 4) (matrix_comparison_of_local_data : com_109 = 0 ∨ com_109 = 1) (val_151 : shifted_commutator_sandwich_eq_zero = 0 ∨ shifted_commutator_sandwich_eq_zero = 1) (hlo_200 : analytic_at_of_local_condition = 2 ∨ analytic_at_of_local_condition = 3)
    (hx0 : w (a com_109) = supported_monomial_degree_bound w a) (hx1 : w (a shifted_commutator_sandwich_eq_zero) = supported_monomial_degree_bound w a) (hxl : w (a analytic_at_of_local_condition) = dot_product_singleton_words w a) :
    w (mul_mem_both D a com_109 shifted_commutator_sandwich_eq_zero) < w (mul_mem_both D a com_109 analytic_at_of_local_condition) := by
  have hpos : 0 < w (mul_mem_both D a com_109 analytic_at_of_local_condition) := (Valuation.pos_iff w).mpr (cross_pair_ne_zero hs matrix_comparison_of_local_data hlo_200)
  have hm1 : 0 < supported_monomial_degree_bound w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hs.ne 0)) (le_max_left _ _)
  have par_101 : 0 < dot_product_singleton_words w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hs.ne 2)) (le_max_left _ _)
  have hr : w (mul_mem_both D a com_109 analytic_at_of_local_condition) = sum_vanishes_iff_on_uniqueness_sets D w a / (supported_monomial_degree_bound w a * dot_product_singleton_words w a) := by
    rw [← fiber_minor_estimate w hs A1 A2 scaled_corrections_mem_valuation_subring BinaryPolynomial_1 com_109 analytic_at_of_local_condition matrix_comparison_of_local_data hlo_200 hx0 hxl, derivation_entry_eq_vec_mul_inverse w a hs.ne]
  have h_loc_3471 : w (exi_101 D a 0 1) / (supported_monomial_degree_bound w a * supported_monomial_degree_bound w a) < sum_vanishes_iff_on_uniqueness_sets D w a / (supported_monomial_degree_bound w a * dot_product_singleton_words w a) := by
    rw [div_lt_div_iff₀ (mul_pos hm1 hm1) (mul_pos hm1 par_101)]
    have h := mul_lt_mul_of_pos_left A1 hm1
    calc w (exi_101 D a 0 1) * (supported_monomial_degree_bound w a * dot_product_singleton_words w a) = supported_monomial_degree_bound w a * (dot_product_singleton_words w a * w (exi_101 D a 0 1)) := by ac_rfl
      _ < supported_monomial_degree_bound w a * (supported_monomial_degree_bound w a * sum_vanishes_iff_on_uniqueness_sets D w a) := h
      _ = sum_vanishes_iff_on_uniqueness_sets D w a * (supported_monomial_degree_bound w a * supported_monomial_degree_bound w a) := by ac_rfl
  rcases matrix_comparison_of_local_data with rfl | rfl <;> rcases val_151 with rfl | rfl
  · simp only [mul_mem_both, wronskian_self_1, zero_div, map_zero]; exact hpos
  · rw [mul_mem_both, Valuation.map_div, map_mul, hx0, hx1, hr]; exact h_loc_3471
  · rw [mul_mem_both, Valuation.map_div, map_mul, hx0, hx1, hr, wronskian_value_swap_1 w a 0 1]; exact h_loc_3471
  · simp only [mul_mem_both, wronskian_self_1, zero_div, map_zero]; exact hpos

theorem fiberwise_minor_estimate (w : Valuation F Γ) {a : Fin 4 → F} (hs : Com_101 D a)
    (A1 : dot_product_singleton_words w a * w (exi_101 D a 0 1) < supported_monomial_degree_bound w a * sum_vanishes_iff_on_uniqueness_sets D w a)
    (A2 : supported_monomial_degree_bound w a * w (exi_101 D a 2 3) < dot_product_singleton_words w a * sum_vanishes_iff_on_uniqueness_sets D w a)
    (scaled_corrections_mem_valuation_subring : w (exi_101 D a 0 1) < sum_vanishes_iff_on_uniqueness_sets D w a) (BinaryPolynomial_1 : w (exi_101 D a 2 3) < sum_vanishes_iff_on_uniqueness_sets D w a)
    (com_109 analytic_at_of_local_condition l1 : Fin 4) (matrix_comparison_of_local_data : com_109 = 0 ∨ com_109 = 1) (hlo_200 : analytic_at_of_local_condition = 2 ∨ analytic_at_of_local_condition = 3) (level_ne_one : l1 = 2 ∨ l1 = 3)
    (hx0 : w (a com_109) = supported_monomial_degree_bound w a) (hy0 : w (a analytic_at_of_local_condition) = dot_product_singleton_words w a) (hy1 : w (a l1) = dot_product_singleton_words w a) :
    w (mul_mem_both D a analytic_at_of_local_condition l1) < w (mul_mem_both D a com_109 analytic_at_of_local_condition) := by
  have hpos : 0 < w (mul_mem_both D a com_109 analytic_at_of_local_condition) := (Valuation.pos_iff w).mpr (cross_pair_ne_zero hs matrix_comparison_of_local_data hlo_200)
  have hm1 : 0 < supported_monomial_degree_bound w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hs.ne 0)) (le_max_left _ _)
  have par_101 : 0 < dot_product_singleton_words w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hs.ne 2)) (le_max_left _ _)
  have hr : w (mul_mem_both D a com_109 analytic_at_of_local_condition) = sum_vanishes_iff_on_uniqueness_sets D w a / (supported_monomial_degree_bound w a * dot_product_singleton_words w a) := by
    rw [← fiber_minor_estimate w hs A1 A2 scaled_corrections_mem_valuation_subring BinaryPolynomial_1 com_109 analytic_at_of_local_condition matrix_comparison_of_local_data hlo_200 hx0 hy0, derivation_entry_eq_vec_mul_inverse w a hs.ne]
  have h_loc_3471 : w (exi_101 D a 2 3) / (dot_product_singleton_words w a * dot_product_singleton_words w a) < sum_vanishes_iff_on_uniqueness_sets D w a / (supported_monomial_degree_bound w a * dot_product_singleton_words w a) := by
    rw [div_lt_div_iff₀ (mul_pos par_101 par_101) (mul_pos hm1 par_101)]
    have h := mul_lt_mul_of_pos_left A2 par_101
    calc w (exi_101 D a 2 3) * (supported_monomial_degree_bound w a * dot_product_singleton_words w a) = dot_product_singleton_words w a * (supported_monomial_degree_bound w a * w (exi_101 D a 2 3)) := by ac_rfl
      _ < dot_product_singleton_words w a * (dot_product_singleton_words w a * sum_vanishes_iff_on_uniqueness_sets D w a) := h
      _ = sum_vanishes_iff_on_uniqueness_sets D w a * (dot_product_singleton_words w a * dot_product_singleton_words w a) := by ac_rfl
  rcases hlo_200 with rfl | rfl <;> rcases level_ne_one with rfl | rfl
  · simp only [mul_mem_both, wronskian_self_1, zero_div, map_zero]; exact hpos
  · rw [mul_mem_both, Valuation.map_div, map_mul, hy0, hy1, hr]; exact h_loc_3471
  · rw [mul_mem_both, Valuation.map_div, map_mul, hy0, hy1, hr, wronskian_value_swap_1 w a 2 3]; exact h_loc_3471
  · simp only [mul_mem_both, wronskian_self_1, zero_div, map_zero]; exact hpos

end fermionic_vacuum_relations_hold

namespace fermionic_vacuum_relations_hold

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem degree_bound_coarsening (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (d : S.Dir) :
    S.wei_121 (a (transfer_of_algebraic_independent_images (S.w d) a)) = supported_monomial_degree_bound S.wei_121 a := by
  obtain ⟨hk, hxk⟩ := first_pair_max_spec S.wei_121 a
  obtain ⟨hk', h_loc_1286⟩ := first_pair_max_spec (S.w d) a
  refine le_antisymm (first_pair_entry_le_bound S.wei_121 a hk') (not_lt.mp fun hlt => ?_)
  rw [← hxk] at hlt
  have h := norm_lt_one_of_weight_lt_one S hlt d
  rw [h_loc_1286] at h
  exact absurd (first_pair_entry_le_bound (S.w d) a hk) (not_le.mpr h)

theorem word_weight_coarsening (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (d : S.Dir) :
    S.wei_121 (a (opposite_eigenvalues_mul_eq_one (S.w d) a)) = dot_product_singleton_words S.wei_121 a := by
  obtain ⟨hl, hxl⟩ := last_pair_max_spec S.wei_121 a
  obtain ⟨hl', h_le_588⟩ := last_pair_max_spec (S.w d) a
  refine le_antisymm (last_pair_value_le_max S.wei_121 a hl') (not_lt.mp fun hlt => ?_)
  rw [← hxl] at hlt
  have h := norm_lt_one_of_weight_lt_one S hlt d
  rw [h_le_588] at h
  exact absurd (last_pair_value_le_max (S.w d) a hl) (not_le.mpr h)

end fermionic_vacuum_relations_hold

theorem fermionic_vacuum_relations_hold : FermionicVacuumRelations intermediate_valuation_hypothesis_3 := by
  intro _ _ _ K F _ _ _ _ _ D S a z X _ hs hF hmax
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨_, _, ⟨⟨s, hR, _⟩, _⟩, _⟩ := hF
  obtain ⟨A1, A2, scaled_corrections_mem_valuation_subring, BinaryPolynomial_1⟩ := fermionic_vacuum_relations_hold.strict_valuation_product_bounds S.wei_121 S.δ0 hs s hR
  obtain ⟨hk, hxk⟩ := fermionic_vacuum_relations_hold.first_pair_max_spec S.wei_121 a
  obtain ⟨hl, hxl⟩ := fermionic_vacuum_relations_hold.last_pair_max_spec S.wei_121 a
  have hg0 := fermionic_vacuum_relations_hold.cross_pair_ne_zero hs hk hl
  have hw0 : derivation_embedding_entry D S.wei_121 a =
      S.wei_121 (fermionic_vacuum_relations_hold.mul_mem_both D a (fermionic_vacuum_relations_hold.transfer_of_algebraic_independent_images S.wei_121 a) (fermionic_vacuum_relations_hold.opposite_eigenvalues_mul_eq_one S.wei_121 a)) :=
    fermionic_vacuum_relations_hold.fiber_minor_estimate S.wei_121 hs A1 A2 scaled_corrections_mem_valuation_subring BinaryPolynomial_1 _ _ hk hl hxk hxl
  have hlo_102 : ∀ d, S.w d (fermionic_vacuum_relations_hold.mul_mem_both D a (fermionic_vacuum_relations_hold.transfer_of_algebraic_independent_images S.wei_121 a) (fermionic_vacuum_relations_hold.opposite_eigenvalues_mul_eq_one S.wei_121 a)) ≤
      derivation_embedding_entry D (S.w d) a := by
    intro d
    obtain ⟨hk', h_loc_1286⟩ := fermionic_vacuum_relations_hold.first_pair_max_spec (S.w d) a
    obtain ⟨hl', h_le_588⟩ := fermionic_vacuum_relations_hold.last_pair_max_spec (S.w d) a
    have hm1 : 0 < fermionic_vacuum_relations_hold.supported_monomial_degree_bound (S.w d) a :=
      lt_of_lt_of_le ((Valuation.pos_iff _).mpr (hs.ne 0)) (le_max_left _ _)
    have par_101 : 0 < fermionic_vacuum_relations_hold.dot_product_singleton_words (S.w d) a :=
      lt_of_lt_of_le ((Valuation.pos_iff _).mpr (hs.ne 2)) (le_max_left _ _)
    have h1 : S.w d (fermionic_vacuum_relations_hold.mul_mem_both D a (fermionic_vacuum_relations_hold.transfer_of_algebraic_independent_images (S.w d) a) (fermionic_vacuum_relations_hold.opposite_eigenvalues_mul_eq_one (S.w d) a)) ≤
        derivation_embedding_entry D (S.w d) a := by
      rw [fermionic_vacuum_relations_hold.derivation_entry_eq_vec_mul_inverse _ _ hs.ne, fermionic_vacuum_relations_hold.mul_mem_both, Valuation.map_div, map_mul, h_loc_1286, h_le_588]
      exact (div_le_div_iff_of_pos_right (mul_pos hm1 par_101)).mpr (fermionic_vacuum_relations_hold.wronskian_le_max _ _ _ _)
    refine le_of_eq_of_le ?_ h1
    apply Valuation.map_eq_of_sub_lt
    rw [fermionic_vacuum_relations_hold.pair_difference_identity a hs.ne]
    refine lt_of_le_of_lt ((S.w d).map_sub _ _) (max_lt ?_ ?_)
    · exact fermionic_vacuum_relations_hold.norm_lt_one_of_weight_lt_one S (fermionic_vacuum_relations_hold.fiberwise_minor_estimate S.wei_121 hs A1 A2 scaled_corrections_mem_valuation_subring BinaryPolynomial_1 _ _ _ hk' hl' hl
        (fermionic_vacuum_relations_hold.degree_bound_coarsening S a d) (fermionic_vacuum_relations_hold.word_weight_coarsening S a d) hxl) d
    · exact fermionic_vacuum_relations_hold.norm_lt_one_of_weight_lt_one S (fermionic_vacuum_relations_hold.scaled_minor_comparison S.wei_121 hs A1 A2 scaled_corrections_mem_valuation_subring BinaryPolynomial_1 _ _ _ hk' hk hl'
        (fermionic_vacuum_relations_hold.degree_bound_coarsening S a d) hxk (fermionic_vacuum_relations_hold.word_weight_coarsening S a d)) d
  have finite_criterion_of_specialization : ∀ d, sum_109 (S.w d (fermionic_vacuum_relations_hold.mul_mem_both D a (fermionic_vacuum_relations_hold.transfer_of_algebraic_independent_images S.wei_121 a)
      (fermionic_vacuum_relations_hold.opposite_eigenvalues_mul_eq_one S.wei_121 a))) = 0 := by
    have hnn : ∀ d, 0 ≤ sum_109 (S.w d (fermionic_vacuum_relations_hold.mul_mem_both D a (fermionic_vacuum_relations_hold.transfer_of_algebraic_independent_images S.wei_121 a)
        (fermionic_vacuum_relations_hold.opposite_eigenvalues_mul_eq_one S.wei_121 a))) :=
      fun d => fermionic_vacuum_relations_hold.order_nonneg_of_le_base S hg0 d ((hlo_102 d).trans ((hmax d).trans hw0.le))
    intro d
    exact fermionic_vacuum_relations_hold.eq_zero_of_finsum_eq_zero _ (S.fin _) (S.sum _) hnn d
  have heq : ∀ d, S.w d (fermionic_vacuum_relations_hold.mul_mem_both D a (fermionic_vacuum_relations_hold.transfer_of_algebraic_independent_images S.wei_121 a) (fermionic_vacuum_relations_hold.opposite_eigenvalues_mul_eq_one S.wei_121 a)) =
      S.wei_121 (fermionic_vacuum_relations_hold.mul_mem_both D a (fermionic_vacuum_relations_hold.transfer_of_algebraic_independent_images S.wei_121 a) (fermionic_vacuum_relations_hold.opposite_eigenvalues_mul_eq_one S.wei_121 a)) :=
    fun d => fermionic_vacuum_relations_hold.deriv_sym_line S hg0 d (finite_criterion_of_specialization d)
  refine ⟨rfl, fun d => le_antisymm (hmax d) ?_, ?_⟩
  · rw [hw0, ← heq d]
    exact hlo_102 d
  intro hei_103 h23
  have prime_bound_of_valuation_reduction : fermionic_vacuum_relations_hold.transfer_of_algebraic_independent_images S.wei_121 a = 1 := by
    unfold fermionic_vacuum_relations_hold.transfer_of_algebraic_independent_images
    rw [if_pos hei_103.le]
  have el : fermionic_vacuum_relations_hold.opposite_eigenvalues_mul_eq_one S.wei_121 a = 3 := by
    unfold fermionic_vacuum_relations_hold.opposite_eigenvalues_mul_eq_one
    rw [if_pos h23.le]
  rw [prime_bound_of_valuation_reduction, el] at heq hg0
  obtain ⟨c, hc⟩ := S.scale (fermionic_vacuum_relations_hold.mul_mem_both D a 1 3)
  have hc0 : algebraMap K F c ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hc
    exact hg0 ((Valuation.zero_iff _).mp hc)
  have h_loc_3511 : S.wei_121 (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff _).mpr hc0
  have hcd : ∀ d, S.w d (algebraMap K F c) = S.wei_121 (algebraMap K F c) :=
    fun d => fermionic_vacuum_relations_hold.deriv_sym_line S hc0 d (S.const d c)
  have hreg : ∀ d, S.w d (fermionic_vacuum_relations_hold.mul_mem_both D a 1 3 / algebraMap K F c) ≤ 1 := by
    intro d
    rw [Valuation.map_div, heq d, hcd d, hc, div_self h_loc_3511]
  obtain ⟨c', hc'⟩ := S.regular _ hreg
  have h_le_3732 : S.wei_121 (fermionic_vacuum_relations_hold.mul_mem_both D a 1 3 / algebraMap K F c) = 1 := by
    rw [Valuation.map_div, hc, div_self h_loc_3511]
  have h_le_2307 : S.wei_121 (algebraMap K F c') = 1 := by
    rw [← h_le_3732]
    apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap, h_le_3732]
    exact hc'
  refine ⟨-(c * c'), ?_⟩
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have e : lam D a - algebraMap K F (-(c * c')) =
      -(algebraMap K F c * (fermionic_vacuum_relations_hold.mul_mem_both D a 1 3 / algebraMap K F c - algebraMap K F c')) := by
    unfold lam fermionic_vacuum_relations_hold.mul_mem_both
    rw [fermionic_vacuum_relations_hold.minor_swap_eq_neg a 1 3, map_neg, map_mul]
    field_simp
    ring
  rw [e]
  simp only [Valuation.map_neg, map_neg, map_mul, h_le_2307, mul_one]
  calc S.wei_121 (algebraMap K F c) * S.wei_121 (fermionic_vacuum_relations_hold.mul_mem_both D a 1 3 / algebraMap K F c -
        algebraMap K F c') < S.wei_121 (algebraMap K F c) * 1 :=
        mul_lt_mul_of_pos_left hc' (zero_lt_iff.mpr h_loc_3511)
    _ = S.wei_121 (algebraMap K F c) := mul_one _

end w_arith.ExtValProp
