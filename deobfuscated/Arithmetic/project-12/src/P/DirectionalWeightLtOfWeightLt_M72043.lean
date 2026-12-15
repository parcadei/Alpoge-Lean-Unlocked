import P.FieldValuedPoint_M60787

noncomputable section

namespace w_arith.ExtValProp

open Classical w_arith.PolyValuations w_arith.BaseValGeom IntermediateField

namespace ValuedVacuum


theorem fir_103 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (finite_criterion_of_specialization : sum_109 x = sum_109 y) (h : x < y) : eta_100 x < eta_100 y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at finite_criterion_of_specialization ⊢
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt] at h
  have h2 : (ofLex (Multiplicative.toAdd x')).2 = (ofLex (Multiplicative.toAdd y')).2 := by omega
  rcases Prod.Lex.lt_iff.mp h with h | ⟨_, h⟩
  · exact h
  · exact absurd h2 (ne_of_lt h)

theorem lto_106 {x y : Γ} (hy : y ≠ 0) (h : eta_100 x < eta_100 y) (hx : x ≠ 0) : x < y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [eta_100, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt]
  exact Prod.Lex.lt_iff.mpr (Or.inl h)

theorem dir_102 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) {x y : F} (h : S.wei_121 x < S.wei_121 y) (d : S.Dir) : S.w d x < S.w d y := by
  have hy0 : S.wei_121 y ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  have hy : y ≠ 0 := fun h' => hy0 (by simp [h'])
  have hdy : S.w d y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  by_cases hx : x = 0
  · subst hx; simpa using zero_lt_iff.mpr hdy
  have hx0 : S.wei_121 x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have hl := fir_103 hx0 hy0 (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1]) h
  rw [← S.size d x, ← S.size d y] at hl
  exact lto_106 hdy hl ((Valuation.ne_zero_iff _).mpr hx)

theorem dir_103 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (e : S.Dir → Γ) (g : F) (k : ℕ)
    (hd : ∀ d, ∃ H, S.w d H * n746359 (S.w d) a ^ k ≤ e d ∧ S.wei_121 (g - H) < S.wei_121 g) :
    ∀ d, S.w d g * n746359 (S.w d) a ^ k ≤ e d := by
  intro d
  obtain ⟨H, hH, hc⟩ := hd d
  have h1 := dir_102 S hc d
  have h2 : S.w d g ≤ max (S.w d H) (S.w d (g - H)) := by
    simpa using Valuation.map_add (S.w d) H (g - H)
  rcases le_max_iff.mp h2 with h | h
  · exact le_trans (mul_le_mul_left h _) hH
  · exact absurd h (not_le.mpr h1)

theorem sup_103 {b : Fin 4 → Γ} : Finset.univ.sup b = max (max (b 0) (b 1)) (max (b 2) (b 3)) := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => by fin_cases i <;> simp
  · exact max_le (max_le (Finset.le_sup (Finset.mem_univ 0)) (Finset.le_sup (Finset.mem_univ 1)))
      (max_le (Finset.le_sup (Finset.mem_univ 2)) (Finset.le_sup (Finset.mem_univ 3)))

theorem val_185 {F : Type} [Field F] (v : Valuation F Γ) {ζ : F} (hζ : ζ ^ 8 = -1) : v ζ = 1 := by
  have h : v ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
  rcases lt_trichotomy (v ζ) 1 with h1 | h1 | h1
  · exact absurd h (ne_of_lt (pow_lt_one₀ zero_le h1 (by norm_num)))
  · exact h1
  · exact absurd h (ne_of_gt (one_lt_pow₀ h1 (by norm_num)))

theorem val_153 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) (k : Fin 4) :
    n746359 v (tra_100 k c) = n746359 v c := by
  fin_cases k <;> simp [tra_100, exi_116, n746359, sup_103, max_comm, max_left_comm]

theorem sup_104 {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F) {ζ : F} (hζ : v ζ = 1)
    (q : Fin 3 × Bool) : n746359 v (exi_103 a ζ q) = n746359 v a := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> simp [exi_103, max_101, pro_100, exi_116, n746359, sup_103, hζ, max_comm, max_left_comm]

def val_154 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ)
    (δ : F → F) (c : Fin 4 → F) : F :=
  if v (c 0) = n746359 v c then gro_100 D δ c else if v (c 2) = n746359 v c then dis_108 D δ c
  else dis_108 D δ ![c 0, c 2, c 1, c 3]

theorem dif_104 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) : val_173 D v δ c = n746359 v c * v (val_154 D v δ c) := by
  unfold val_173 val_154; split_ifs <;> rfl

theorem dis_113 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) : ∃ k, dis_105 D v δ c = val_173 D v δ (tra_100 k c) := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => val_173 D v δ (tra_100 k c))
  exact ⟨k, hk⟩


theorem ord_102 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : eta_100 x = eta_100 y) (h : x ≤ y) :
    sum_109 y ≤ sum_109 x := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le] at h
  rcases Prod.Lex.le_iff.mp h with h | ⟨_, h⟩
  · exact absurd hl (ne_of_lt h)
  · omega

theorem eqo_101 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : eta_100 x = eta_100 y)
    (ho : sum_109 x = sum_109 y) : x = y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  have h : x' = y' := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    exact Prod.ext hl (by omega)
  rw [h]

theorem ent_100 {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F) (j : Fin 4) :
    v (a j) ≤ n746359 v a :=
  Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ j)

theorem dir_117 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (e : S.Dir → Γ) (E : Γ) (g : F)
    (k : ℕ) (hk : 0 < k) (h_loc_13491 : E < S.wei_121 g * n746359 S.wei_121 a ^ k)
    (hle : ∀ d, e d ≤ S.wei_121 g * n746359 S.wei_121 a ^ k)
    (complex_function_pairing : ∀ d, S.w d g * n746359 (S.w d) a ^ k ≤ max (e d) E)
    (i : Fin 4) (hi : S.wei_121 (a i) = n746359 S.wei_121 a) (d : S.Dir) :
    S.w d (a i) = n746359 (S.w d) a ∧ e d = S.wei_121 g * n746359 S.wei_121 a ^ k := by
  have lie_103 : S.wei_121 g * n746359 S.wei_121 a ^ k ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h_loc_13491)
  have hg : g ≠ 0 := by
    rintro rfl
    exact lie_103 (by simp)
  have hgi : g * a i ^ k ≠ 0 := mul_ne_zero hg (pow_ne_zero _ (ha i))
  have hw0 : S.wei_121 (g * a i ^ k) = S.wei_121 g * n746359 S.wei_121 a ^ k := by rw [map_mul, map_pow, hi]
  have h_loc_2064 : sum_109 (S.wei_121 g * n746359 S.wei_121 a ^ k) = 0 := by rw [← hw0]; exact S.sum_compl_eq_zero_1 _
  have hM : ∀ d, S.w d (g * a i ^ k) ≤ S.w d g * n746359 (S.w d) a ^ k := by
    intro d
    rw [map_mul, map_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le (ent_100 _ a i) k) zero_le
  have hP : ∀ d, S.w d (g * a i ^ k) ≤ S.wei_121 g * n746359 S.wei_121 a ^ k := fun d =>
    le_trans (hM d) (le_trans (complex_function_pairing d) (max_le (hle d) h_loc_13491.le))
  have hpos : ∀ d, 0 ≤ sum_109 (S.w d (g * a i ^ k)) := by
    intro d
    have h := ord_102 ((Valuation.ne_zero_iff _).mpr hgi) lie_103
      (by rw [S.size, hw0]) (hP d)
    rwa [h_loc_2064] at h
  have house_zero_2 : ∀ d, sum_109 (S.w d (g * a i ^ k)) = 0 := by
    have hs := S.sum (g * a i ^ k)
    have hf := S.fin (g * a i ^ k)
    intro d
    by_contra eva_108
    rw [finsum_eq_sum _ hf] at hs
    have hmem : d ∈ hf.toFinset := by simpa using eva_108
    exact eva_108 ((Finset.sum_eq_zero_iff_of_nonneg (fun d _ => hpos d)).mp hs d hmem)
  have hPN : S.w d (g * a i ^ k) = S.wei_121 g * n746359 S.wei_121 a ^ k :=
    eqo_101 ((Valuation.ne_zero_iff _).mpr hgi) lie_103 (by rw [S.size, hw0])
      (by rw [house_zero_2, h_loc_2064])
  have hMN : S.w d g * n746359 (S.w d) a ^ k = S.wei_121 g * n746359 S.wei_121 a ^ k :=
    le_antisymm (le_trans (complex_function_pairing d) (max_le (hle d) h_loc_13491.le)) (hPN ▸ hM d)
  refine ⟨?_, ?_⟩
  · apply le_antisymm (ent_100 _ a i)
    have hgd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
    have h2 : S.w d g * S.w d (a i) ^ k = S.w d g * n746359 (S.w d) a ^ k := by
      rw [← map_pow, ← map_mul, hPN, hMN]
    exact le_of_pow_le_pow_left₀ (Nat.pos_iff_ne_zero.mp hk) zero_le
      (mul_left_cancel₀ hgd h2).symm.le
  · apply le_antisymm (hle d)
    have h3 := complex_function_pairing d
    rw [hMN] at h3
    rcases le_max_iff.mp h3 with h | h
    · exact h
    · exact absurd h (not_le.mpr h_loc_13491)

theorem dir_105 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (e : S.Dir → Γ) (E : Γ) (g : F)
    (k : ℕ) (hk : 0 < k) (hE : sum_109 E = 0) (h_loc_13491 : E < S.wei_121 g * n746359 S.wei_121 a ^ k)
    (hle : ∀ d, e d ≤ S.wei_121 g * n746359 S.wei_121 a ^ k)
    (complex_function_pairing : ∀ d, S.w d g * n746359 (S.w d) a ^ k ≤ max (e d) E) :
    ¬ TranslatedFrame S a ∧ ∀ d, e d = S.wei_121 g * n746359 S.wei_121 a ^ k := by
  refine ⟨?_, fun d => ?_⟩
  · rintro ⟨i, j, hi, hj⟩
    obtain ⟨c, hc⟩ := S.regular (a j / a i) (fun d => by
      rw [map_div₀, (dir_117 S a ha e E g k hk h_loc_13491 hle complex_function_pairing i hi d).1]
      exact div_le_one_of_le₀ (ent_100 _ a j) zero_le)
    exact hj c hc
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.wei_121 (a i))
    exact (dir_117 S a ha e E g k hk h_loc_13491 hle complex_function_pairing i hi.symm d).2

theorem min_101 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ : F) (a : Fin 4 → F) (k : Fin 4) :
    m768693 D δ' a k - m768693 D δ a k = 4 * (
      (δ' (a (k.succAbove 0)) - δ (a (k.succAbove 0)) - φ * D (a (k.succAbove 0))) *
        exi_101 D a (k.succAbove 1) (k.succAbove 2) -
      (δ' (a (k.succAbove 1)) - δ (a (k.succAbove 1)) - φ * D (a (k.succAbove 1))) *
        exi_101 D a (k.succAbove 0) (k.succAbove 2) +
      (δ' (a (k.succAbove 2)) - δ (a (k.succAbove 2)) - φ * D (a (k.succAbove 2))) *
        exi_101 D a (k.succAbove 0) (k.succAbove 1)) := by
  simp only [m768693, row_100, exi_101, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Fin.succ_zero_eq_one]
  ring

theorem wro_109 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) :
    v (exi_101 D a i j) ≤ f670928 D v a * n746359 v a ^ 2 := by
  by_cases h0 : n746359 v a = 0
  · have ha : ∀ l, a l = 0 := fun l => by
      have : v (a l) ≤ n746359 v a := Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ l)
      rw [h0] at this
      exact (Valuation.zero_iff v).mp (le_antisymm this zero_le)
    simp [exi_101, ha]
  · rw [f670928, div_mul_cancel₀ _ (pow_ne_zero _ h0)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (exi_101 D a q.1 q.2))
      (Finset.mem_univ (i, j))

theorem tri_100 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (φ : F) (a : Fin 4 → F)
    (h : ∀ i, v (δ' (a i) - δ (a i) - φ * D (a i)) ≤ v 2 * v (a i)) (i j l : Fin 4) :
    v ((δ' (a i) - δ (a i) - φ * D (a i)) * exi_101 D a j l) ≤ v 2 * (f670928 D v a * n746359 v a ^ 3) := by
  rw [Valuation.map_mul]
  have hi : v (a i) ≤ n746359 v a := Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ i)
  calc v (δ' (a i) - δ (a i) - φ * D (a i)) * v (exi_101 D a j l)
      ≤ (v 2 * n746359 v a) * (f670928 D v a * n746359 v a ^ 2) :=
        mul_le_mul' (le_trans (h i) (mul_le_mul_right hi _)) (wro_109 D v a j l)
    _ = v 2 * (f670928 D v a * n746359 v a ^ 3) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem cof_100 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (φ : F) (a : Fin 4 → F)
    (h : ∀ i, v (δ' (a i) - δ (a i) - φ * D (a i)) ≤ v 2 * v (a i)) (k : Fin 4) :
    v (m768693 D δ' a k - m768693 D δ a k) ≤ v 8 * (f670928 D v a * n746359 v a ^ 3) := by
  rw [min_101 D δ δ' φ a k, Valuation.map_mul]
  have h_loc_9582 : v 8 = v 4 * v 2 := by rw [← Valuation.map_mul]; norm_num
  rw [h_loc_9582, mul_assoc (v 4)]
  refine mul_le_mul_right (α := Γ) ?_ _
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (tri_100 D v δ δ' φ a h _ _ _))
  refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_) <;>
    exact tri_100 D v δ δ' φ a h _ _ _

theorem max_119 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (v : Valuation F Γ) {a : Fin 4 → F} (hs : Com_101 D a) (j : Fin 4)
    (h : ∀ i, i ≠ j → v (a i) < n746359 v a) : False := by
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => v (a i))
  have hN : n746359 v a = v (a k) := hk
  have hkj : k = j := by
    by_contra eva_108
    exact lt_irrefl _ (hN ▸ h k eva_108)
  subst hkj
  have hp : ∀ i, i ≠ k → v (a i ^ 8) < v (a k ^ 8) := fun i hi => by
    rw [map_pow, map_pow, ← hN]
    exact pow_lt_pow_left₀ (h i hi) zero_le (by norm_num)
  have he := hs.eq
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  · have e : a 0 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 3 ^ 8 := by linear_combination he
    have := v.map_sub_lt (v.map_add_lt (hp 1 (by decide)) (hp 2 (by decide))) (hp 3 (by decide))
    rw [← e] at this
    exact lt_irrefl _ this
  · have e : a 1 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 2 ^ 8 := by linear_combination -he
    have := v.map_sub_lt (v.map_add_lt (hp 0 (by decide)) (hp 3 (by decide))) (hp 2 (by decide))
    rw [← e] at this
    exact lt_irrefl _ this
  · have e : a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 1 ^ 8 := by linear_combination -he
    have := v.map_sub_lt (v.map_add_lt (hp 0 (by decide)) (hp 3 (by decide))) (hp 1 (by decide))
    rw [← e] at this
    exact lt_irrefl _ this
  · have e : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8 := by linear_combination he
    have := v.map_sub_lt (v.map_add_lt (hp 1 (by decide)) (hp 2 (by decide))) (hp 0 (by decide))
    rw [← e] at this
    exact lt_irrefl _ this

theorem fir_104 {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F) {ζ : F}
    (hζ : v ζ = 1) (hN : 0 < n746359 v a) (q : Fin 3 × Bool) (hq : e721402 v (exi_103 a ζ q) < 1) :
    v (exi_103 a ζ q 0) < n746359 v a ∧ v (exi_103 a ζ q 1) < n746359 v a := by
  unfold e721402 at hq
  rw [sup_104 v a hζ q, div_lt_one₀ hN, max_lt_iff] at hq
  exact hq

theorem sma_108 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hs : Com_101 D a)
    (q q' : Fin 3 × Bool) (hq : e721402 v (exi_103 a ζ q) < 1) (hq' : e721402 v (exi_103 a ζ q') < 1) : q = q' := by
  have hz := val_185 v hζ
  have hN : 0 < n746359 v a :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr (hs.ne 0)))
    (Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ 0))
  have h := fir_104 v a hz hN q hq
  have h' := fir_104 v a hz hN q' hq'
  have key := max_119 v hs
  obtain ⟨i, s⟩ := q
  obtain ⟨i', s'⟩ := q'
  fin_cases i <;> cases s <;> fin_cases i' <;> cases s' <;>
    simp [exi_103, max_101, pro_100, exi_116, map_mul, hz] at h h' ⊢ <;>
    obtain ⟨h0, h1⟩ := h <;> obtain ⟨h2, h3⟩ := h' <;>
    first
    | (refine (key 0 ?_).elim; intro i hi
       fin_cases i <;> first | exact absurd rfl hi | assumption)
    | (refine (key 1 ?_).elim; intro i hi
       fin_cases i <;> first | exact absurd rfl hi | assumption)
    | (refine (key 2 ?_).elim; intro i hi
       fin_cases i <;> first | exact absurd rfl hi | assumption)
    | (refine (key 3 ?_).elim; intro i hi
       fin_cases i <;> first | exact absurd rfl hi | assumption)

theorem cha_105 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    CharZero F :=
  charZero_of_injective_algebraMap (algebraMap K F).injective

theorem val_130 {F : Type} [Field F] (v : Valuation F Γ) (n : ℕ) : v (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact le_trans (Valuation.map_add _ _ _) (max_le ih (le_of_eq (map_one v)))

theorem min_123 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (h : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    a 2 ^ 7 * a 1 * exi_101 D a 2 3 - a 0 ^ 7 * a 3 * exi_101 D a 0 1 = loc_100 a * exi_101 D a 1 3 := by
  have := cha_105 (K := K) (F := F)
  have hD := congrArg D h
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hD
  have hD' : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
    have h_loc_9582 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h_loc_9582
    norm_num at hD
    linear_combination hD
  simp only [exi_101, loc_100]
  linear_combination (-(a 1) * D (a 3)) * h + (a 1 * a 3) * hD'

theorem sub_101 {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 < 1) (x : F)
    (hx : v (x ^ 8 - 1) < 1) : v (x - 1) < 1 := by
  by_contra hy
  rw [not_lt] at hy
  have hpos : (0 : Γ) < v (x - 1) := lt_of_lt_of_le zero_lt_one hy
  have hk : ∀ (n k : ℕ), k ≤ 7 → v ((n : F) * (x - 1) ^ k) ≤ v (x - 1) ^ 7 := by
    intro n k hk
    rw [Valuation.map_mul, map_pow]
    calc v (n : F) * v (x - 1) ^ k ≤ 1 * v (x - 1) ^ k :=
          mul_le_mul_left (val_130 v n) _
      _ = v (x - 1) ^ k := one_mul _
      _ ≤ v (x - 1) ^ 7 := pow_le_pow_right₀ hy hk
  have hP : v ((4 : ℕ) * (x - 1) ^ 7 + (14 : ℕ) * (x - 1) ^ 6 + (28 : ℕ) * (x - 1) ^ 5 +
      (35 : ℕ) * (x - 1) ^ 4 + (28 : ℕ) * (x - 1) ^ 3 + (14 : ℕ) * (x - 1) ^ 2 +
      (4 : ℕ) * (x - 1) ^ 1) ≤ v (x - 1) ^ 7 := by
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (hk _ _ (by norm_num)))
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (hk _ _ (by norm_num)))
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (hk _ _ (by norm_num)))
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (hk _ _ (by norm_num)))
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (hk _ _ (by norm_num)))
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (hk _ _ (by norm_num)))
    exact hk _ _ (by norm_num)
  have he : (x - 1) ^ 8 = (x ^ 8 - 1) - 2 * ((4 : ℕ) * (x - 1) ^ 7 + (14 : ℕ) * (x - 1) ^ 6 +
      (28 : ℕ) * (x - 1) ^ 5 + (35 : ℕ) * (x - 1) ^ 4 + (28 : ℕ) * (x - 1) ^ 3 +
      (14 : ℕ) * (x - 1) ^ 2 + (4 : ℕ) * (x - 1) ^ 1) := by
    push_cast; ring
  have h7 : v (x - 1) ^ 7 ≤ v (x - 1) ^ 8 := pow_le_pow_right₀ hy (by norm_num)
  have h1 : 1 ≤ v (x - 1) ^ 8 := one_le_pow₀ hy
  have hlt : v ((x - 1) ^ 8) < v (x - 1) ^ 8 := by
    rw [he]
    refine Valuation.map_sub_lt _ (lt_of_lt_of_le hx h1) ?_
    rw [Valuation.map_mul]
    calc v 2 * _ ≤ v 2 * v (x - 1) ^ 7 := mul_le_mul_right hP _
      _ < 1 * v (x - 1) ^ 7 := by
          apply mul_lt_mul_of_pos_right h2 (pow_pos hpos 7)
      _ = v (x - 1) ^ 7 := one_mul _
      _ ≤ v (x - 1) ^ 8 := h7
  rw [map_pow] at hlt
  exact lt_irrefl _ hlt

theorem val_156 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) :
    n746359 v (exi_116 c) = n746359 v c := by
  simpa [tra_100] using val_153 v c 2

theorem inv_101 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (c : Fin 4 → F) :
    o153732 D v (exi_116 c) = o153732 D v c := by
  simp only [o153732, val_156]
  rw [max_comm]
  rfl

theorem pai_100 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (c : Fin 4 → F) :
    f670928 D v (exi_116 c) = f670928 D v c := by
  have h : ∀ i j, exi_101 D (exi_116 c) i j = exi_101 D c (i + 2) (j + 2) := by
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  have h4 : ∀ i : Fin 4, i + 2 + 2 = i := by decide
  simp only [f670928, val_156]
  congr 1
  apply le_antisymm
  · apply Finset.sup_le
    intro q _
    rw [h]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (exi_101 D c q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))
  · apply Finset.sup_le
    intro q _
    have e : exi_101 D c q.1 q.2 = exi_101 D (exi_116 c) (q.1 + 2) (q.2 + 2) := by rw [h, h4, h4]
    rw [e]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (exi_101 D (exi_116 c) q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))

theorem eqo_100 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : eta_100 x = eta_100 y)
    (ho : sum_109 x = sum_109 y) : x = y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  have h : ofLex (Multiplicative.toAdd x') = ofLex (Multiplicative.toAdd y') :=
    Prod.ext hl (by omega)
  rw [ofLex_inj] at h
  rw [Multiplicative.toAdd.injective h]

theorem dir_119 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) : S.w d 2 = S.wei_121 2 := by
  have := cha_105 (K := K) (F := F)
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  apply eqo_100 ((Valuation.ne_zero_iff _).mpr h2)
    ((Valuation.ne_zero_iff _).mpr h2) (S.size d 2)
  rw [S.sum_compl_eq_zero_1, e, S.const]

theorem fou_100 {F : Type} [Field F] (v : Valuation F Γ) (s : Bool) (c : Fin 4 → F) :
    n746359 v (max_101 s c) = n746359 v c := by
  cases s <;> simp [max_101, val_156]

theorem inv_107 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (s : Bool) (c : Fin 4 → F) :
    o153732 D v (max_101 s c) = o153732 D v c := by
  cases s <;> simp [max_101, inv_101]

theorem min_106 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (s : Bool) (c : Fin 4 → F) :
    f670928 D v (max_101 s c) = f670928 D v c := by
  cases s <;> simp [max_101, pai_100]

theorem twisted_fiber_estimate (hC : Choice) (hT : pol_101) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a) (q : Fin 3 × Bool)
    (hq : measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q)) (d : S.Dir) :
    ∃ s, measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (q.1, s)) ∧
      zpow_mul_mem_padic_int_iff D (S.w d) (S.δ d) a (algebraMap K F z) =
        valuation_threshold D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (q.1, s)) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨s, hs'⟩ := ((hT K F D S a z X hz hs).2 d).2.2 q.1 ⟨q.2, hq⟩
  have h2 : S.w d 2 < 1 := by rw [dir_119]; exact S.small
  exact ⟨s, hs', ((hC K F D (S.w d) (S.δ d) a _ h2 (S.ap d) hζ hs (q.1, s)).2 hs').2.1⟩

theorem pai_110 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (c : Fin 4 → F) (j : Fin 4)
    (hj : v (c j) = n746359 v c) (p : F) (hp : p = exi_101 D c 0 1 ∨ p = exi_101 D c 2 3) (i i' : Fin 4) :
    v (p * exi_101 D c i i' / c j ^ 6) * n746359 v c ^ 2 ≤ o153732 D v c * f670928 D v c := by
  by_cases h0 : n746359 v c = 0
  · rw [h0]; simp
  have hp1 : v p ≤ max (v (exi_101 D c 0 1)) (v (exi_101 D c 2 3)) := by
    rcases hp with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hp2 : v (exi_101 D c i i') ≤ Finset.univ.sup fun q : Fin 4 × Fin 4 => v (exi_101 D c q.1 q.2) :=
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (exi_101 D c q.1 q.2)) (Finset.mem_univ (i, i'))
  have e1 : v (p * exi_101 D c i i' / c j ^ 6) * n746359 v c ^ 2 =
      v p * v (exi_101 D c i i') / (n746359 v c ^ 2 * n746359 v c ^ 2) := by
    rw [Valuation.map_div, Valuation.map_mul, map_pow, hj, div_mul_eq_mul_div,
      div_eq_div_iff (pow_ne_zero _ h0) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h0))]
    simp only [mul_assoc, ← pow_add, Nat.reduceAdd]
  rw [e1, o153732, f670928, div_mul_div_comm]
  exact div_le_div_of_nonneg_right (mul_le_mul' hp1 hp2) zero_le'

theorem las_103 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (c : Fin 4 → F) (hc : Com_101 D c) (hem : e721402 S.wei_121 c < 1) :
    S.wei_121 (c 3) = n746359 S.wei_121 c ∧ ∀ d, S.w d (c 3) = n746359 (S.w d) c := by
  have hn : ∀ v : Valuation F Γ,
      n746359 v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := fun v => sup_103
  have hc3 : c 3 ≠ 0 := hc.ne 3
  have hpos : (0 : Γ) < n746359 S.wei_121 c := by
    rw [hn]
    exact lt_of_lt_of_le ((Valuation.pos_iff _).mpr hc3)
      (le_trans (le_max_right _ _) (le_max_right _ _))
  have hei_103 : max (S.wei_121 (c 0)) (S.wei_121 (c 1)) < n746359 S.wei_121 c := (div_lt_one₀ hpos).mp hem
  have hbe : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * hc.eq
  have h_lt_524 : S.wei_121 (c 2 ^ 8 - c 3 ^ 8) < n746359 S.wei_121 c ^ 8 := by
    rw [hbe]
    refine Valuation.map_sub_lt _ ?_ ?_ <;> rw [map_pow] <;>
      refine pow_lt_pow_left₀ (lt_of_le_of_lt ?_ hei_103) zero_le' (by norm_num)
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hm : max (S.wei_121 (c 2)) (S.wei_121 (c 3)) = n746359 S.wei_121 c := by
    have e := hn S.wei_121
    rcases le_total (max (S.wei_121 (c 0)) (S.wei_121 (c 1))) (max (S.wei_121 (c 2)) (S.wei_121 (c 3))) with h | h
    · rw [e, max_eq_right h]
    · rw [e, max_eq_left h] at hei_103
      exact absurd hei_103 (lt_irrefl _)
  have h23 : S.wei_121 (c 2) = S.wei_121 (c 3) := by
    by_contra eva_108
    rcases lt_or_gt_of_ne eva_108 with h | h
    · have e : S.wei_121 (c 2 ^ 8 - c 3 ^ 8) = S.wei_121 (c 3) ^ 8 := by
        rw [Valuation.map_sub_eq_of_lt_right _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)), map_pow]
      have spe_100 : S.wei_121 (c 3) = n746359 S.wei_121 c := by rw [← hm, max_eq_right (le_of_lt h)]
      rw [e, spe_100] at h_lt_524
      exact lt_irrefl _ h_lt_524
    · have e : S.wei_121 (c 2 ^ 8 - c 3 ^ 8) = S.wei_121 (c 2) ^ 8 := by
        rw [Valuation.map_sub_eq_of_lt_left _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)), map_pow]
      have e2 : S.wei_121 (c 2) = n746359 S.wei_121 c := by rw [← hm, max_eq_left (le_of_lt h)]
      rw [e, e2] at h_lt_524
      exact lt_irrefl _ h_lt_524
  have h3 : S.wei_121 (c 3) = n746359 S.wei_121 c := by rw [← hm, h23, max_self]
  have h_le_6051 : (0 : Γ) < S.wei_121 (c 3) := (Valuation.pos_iff _).mpr hc3
  have h_le_3716 : S.wei_121 ((c 2 / c 3) ^ 8 - 1) < 1 := by
    have e : (c 2 / c 3) ^ 8 - 1 = (c 2 ^ 8 - c 3 ^ 8) / c 3 ^ 8 := by field_simp
    rw [e, Valuation.map_div, map_pow, div_lt_one₀ (pow_pos h_le_6051 8), h3]
    exact h_lt_524
  have h_loc_19040 := sub_101 S.wei_121 S.small (c 2 / c 3) h_le_3716
  have hlt : S.wei_121 (c 2 - c 3) < S.wei_121 (c 3) := by
    have e : c 2 - c 3 = c 3 * (c 2 / c 3 - 1) := by field_simp
    rw [e, Valuation.map_mul]
    calc S.wei_121 (c 3) * S.wei_121 (c 2 / c 3 - 1) < S.wei_121 (c 3) * 1 :=
          mul_lt_mul_of_pos_left h_loc_19040 h_le_6051
      _ = S.wei_121 (c 3) := mul_one _
  refine ⟨h3, fun d => ?_⟩
  have h_mem_1088 : S.w d (c 2) = S.w d (c 3) := Valuation.map_eq_of_sub_lt _ (dir_102 S hlt d)
  have h0d : S.w d (c 0) < S.w d (c 3) :=
    dir_102 S (lt_of_le_of_lt (le_max_left _ _) (hei_103.trans_eq h3.symm)) d
  have h_prime_12 : S.w d (c 1) < S.w d (c 3) :=
    dir_102 S (lt_of_le_of_lt (le_max_right _ _) (hei_103.trans_eq h3.symm)) d
  rw [hn, h_mem_1088, max_self, max_eq_right (max_le h0d.le h_prime_12.le)]

theorem twisted_fiber_directional_bound (hC : Choice) (hT : pol_101) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a) (q : Fin 3 × Bool)
    (hq : measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q))
    (smo_100 : zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z) =
      o153732 D S.wei_121 (exi_103 a (algebraMap K F z) q) * f670928 D S.wei_121 (exi_103 a (algebraMap K F z) q))
    (g : F) (hg0 : S.wei_121 g * n746359 S.wei_121 (exi_103 a (algebraMap K F z) q) ^ 2 =
      o153732 D S.wei_121 (exi_103 a (algebraMap K F z) q) * f670928 D S.wei_121 (exi_103 a (algebraMap K F z) q))
    (hgd : ∀ d, S.w d g * n746359 (S.w d) (exi_103 a (algebraMap K F z) q) ^ 2 ≤
      o153732 D (S.w d) (exi_103 a (algebraMap K F z) q) * f670928 D (S.w d) (exi_103 a (algebraMap K F z) q))
    (hnd : ∀ d s, measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (q.1, s)) →
      ¬ distinguished_value_1 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (q.1, s)) ≤
        (S.w d 2 * (e721402 (S.w d) (exi_103 a (algebraMap K F z) (q.1, s)) *
          f670928 D (S.w d) (exi_103 a (algebraMap K F z) (q.1, s))) ^ 2) ^ 2 →
      o153732 D (S.w d) (exi_103 a (algebraMap K F z) q) * f670928 D (S.w d) (exi_103 a (algebraMap K F z) q) ≤
        max (dis_105 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (q.1, s))) (S.wei_121 2 * X)) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.wei_121 g * n746359 S.wei_121 a ^ k = zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * n746359 (S.w d) a ^ k ≤
        max (zpow_mul_mem_padic_int_iff D (S.w d) (S.δ d) a (algebraMap K F z)) (S.wei_121 2 * X) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hA : ∀ v : Valuation F Γ, n746359 v a = n746359 v (exi_103 a (algebraMap K F z) q) :=
    fun v => (sup_104 v a (val_185 v hζ) q).symm
  refine ⟨g, 2, by norm_num, by rw [smo_100, hA, hg0], fun d => ?_⟩
  rw [hA]
  obtain ⟨s, h_loc_13445, product_index_transfer⟩ := twisted_fiber_estimate hC hT K F D S a z X hz hs q hq d
  have hb := hgd d
  rw [product_index_transfer, valuation_threshold]
  split_ifs with hle_126
  · have hnn : o153732 D (S.w d) (exi_103 a (algebraMap K F z) (q.1, s)) *
        f670928 D (S.w d) (exi_103 a (algebraMap K F z) (q.1, s)) =
        o153732 D (S.w d) (exi_103 a (algebraMap K F z) q) * f670928 D (S.w d) (exi_103 a (algebraMap K F z) q) := by
      have e : exi_103 a (algebraMap K F z) (q.1, s) = max_101 s (pro_100 (algebraMap K F z) q.1 a) := rfl
      have e' : exi_103 a (algebraMap K F z) q = max_101 q.2 (pro_100 (algebraMap K F z) q.1 a) := rfl
      rw [e, e', inv_107, min_106, inv_107, min_106]
    rw [hnn]
    exact le_trans hb (le_max_left _ _)
  · exact le_trans hb (hnd d s h_loc_13445 hle_126)

theorem dir_134 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (c : Fin 4 → F) (hc : Com_101 D c) (j : Fin 4)
    (hj0 : S.wei_121 (c j) = n746359 S.wei_121 c) (h_loc_2026 : ∀ d, S.w d (c j) = n746359 (S.w d) c) :
    ∃ g : F, S.wei_121 g * n746359 S.wei_121 c ^ 2 = o153732 D S.wei_121 c * f670928 D S.wei_121 c ∧
      ∀ d, S.w d g * n746359 (S.w d) c ^ 2 ≤ o153732 D (S.w d) c * f670928 D (S.w d) c := by
  obtain ⟨p, hp, h_loc_17970⟩ : ∃ p, (p = exi_101 D c 0 1 ∨ p = exi_101 D c 2 3) ∧
      S.wei_121 p = max (S.wei_121 (exi_101 D c 0 1)) (S.wei_121 (exi_101 D c 2 3)) := by
    rcases le_total (S.wei_121 (exi_101 D c 0 1)) (S.wei_121 (exi_101 D c 2 3)) with h | h
    · exact ⟨_, Or.inr rfl, (max_eq_right h).symm⟩
    · exact ⟨_, Or.inl rfl, (max_eq_left h).symm⟩
  obtain ⟨r, -, hr⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D c q.1 q.2))
  refine ⟨p * exi_101 D c r.1 r.2 / c j ^ 6, ?_,
    fun d => pai_110 D (S.w d) c j (h_loc_2026 d) p hp r.1 r.2⟩
  have h0 : n746359 S.wei_121 c ≠ 0 := by
    rw [← hj0]; exact (Valuation.ne_zero_iff _).mpr (hc.ne j)
  rw [o153732, f670928, hr, ← h_loc_17970, Valuation.map_div, Valuation.map_mul, map_pow, hj0,
    div_mul_div_comm, div_mul_eq_mul_div,
    div_eq_div_iff (pow_ne_zero _ h0) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h0))]
  simp only [mul_assoc, ← pow_add, Nat.reduceAdd]

theorem pow_103 {F : Type} [Field F] (v : Valuation F Γ) (x : F)
    (hx : v (x - 1) < 1) (n : ℕ) : v (x ^ n - 1) < 1 := by
  have h1 : v x = 1 := by
    have := Valuation.map_eq_of_sub_lt v (x := (1 : F)) (y := x) (by rwa [map_one])
    rwa [map_one] at this
  rw [← geom_sum_mul, Valuation.map_mul]
  have hs : v (∑ i ∈ Finset.range n, x ^ i) ≤ 1 :=
    Valuation.map_sum_le v fun i _ => by rw [map_pow, h1, one_pow]
  calc v (∑ i ∈ Finset.range n, x ^ i) * v (x - 1) ≤ 1 * v (x - 1) := mul_le_mul_left hs _
    _ < 1 := by rw [one_mul]; exact hx

theorem val_142 {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (hy : y ≠ 0)
    (h : v (x / y - 1) < 1) : v (x - y) < v y := by
  have wed_100 : (0 : Γ) < v y := (Valuation.pos_iff _).mpr hy
  have e : x - y = y * (x / y - 1) := by field_simp
  rw [e, Valuation.map_mul]
  calc v y * v (x / y - 1) < v y * 1 := mul_lt_mul_of_pos_left h wed_100
    _ = v y := mul_one _

theorem val_192 {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 < 1) (x y : F)
    (N : Γ) (hy0 : y ≠ 0) (hm : max (v x) (v y) = N) (hb : v (x ^ 8 - y ^ 8) < N ^ 8) :
    v x = N ∧ v y = N ∧ v (x / y - 1) < 1 := by
  have hxy : v x = v y := by
    by_contra eva_108
    rcases lt_or_gt_of_ne eva_108 with h | h
    · rw [Valuation.map_sub_eq_of_lt_right _ (by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)), map_pow,
        ← hm, max_eq_right h.le] at hb
      exact lt_irrefl _ hb
    · rw [Valuation.map_sub_eq_of_lt_left _ (by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)), map_pow,
        ← hm, max_eq_left h.le] at hb
      exact lt_irrefl _ hb
  have h_le_2894 : v y = N := by rw [← hm, hxy, max_self]
  refine ⟨hxy.trans h_le_2894, h_le_2894, sub_101 v h2 _ ?_⟩
  have wed_100 : (0 : Γ) < v y := (Valuation.pos_iff _).mpr hy0
  have e : (x / y) ^ 8 - 1 = (x ^ 8 - y ^ 8) / y ^ 8 := by field_simp
  rw [e, Valuation.map_div, map_pow, div_lt_one₀ (pow_pos wed_100 8), h_le_2894]
  exact hb

theorem val_196 {F : Type} [Field F] (v : Valuation F Γ) (x y u P : F) (N m : Γ)
    (hx : v x = N) (hy : v y = N) (hy0 : y ≠ 0) (hP : v P ≤ m) (hm : 0 < m) (hN : 0 < N)
    (hq : v (u / y - 1) < 1) : v (x * P * (u ^ 7 - y ^ 7)) < m * N ^ 8 := by
  have e : u ^ 7 - y ^ 7 = y ^ 7 * ((u / y) ^ 7 - 1) := by field_simp
  have hr := pow_103 v _ hq 7
  rw [e, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, hx, hy]
  calc N * v P * (N ^ 7 * v ((u / y) ^ 7 - 1)) ≤ N * m * (N ^ 7 * v ((u / y) ^ 7 - 1)) :=
        mul_le_mul_left (mul_le_mul_right hP N) _
    _ < N * m * (N ^ 7 * 1) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hr (pow_pos hN 7)) (mul_pos hN hm)
    _ = m * N ^ 8 := by rw [mul_one, mul_comm N m, mul_assoc, ← pow_succ']

theorem uni_105 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ) (hem : e721402 w c = 1)
    (hE : 0 < f670928 D w c) (h2 : 0 < w 2)
    (hX : distinguished_value_1 D w δ c ≤ X ^ 2) (h_loc_15676 : w 2 * X < o153732 D w c * f670928 D w c)
    (hle_126 : distinguished_value_1 D w δ c ≤ (w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2) :
    o097893 w c * f670928 D w c < o153732 D w c := by
  have hpos : p531163 D w c ≤ distinguished_value_1 D w δ c := by
    unfold distinguished_value_1; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
  rw [hem, one_mul] at hle_126
  simp only [p531163, hem, one_pow, one_mul, mul_one] at hpos
  rcases le_or_gt (o097893 w c) (w 4) with hb | hb
  · have hlo_139 : 0 < w 4 := by rw [h4]; exact pow_pos h2 2
    rw [max_eq_right hb, div_le_iff₀ hlo_139] at hpos
    have h1 : f670928 D w c ^ 4 * o097893 w c ^ 2 < (o153732 D w c * f670928 D w c) ^ 2 := by
      calc f670928 D w c ^ 4 * o097893 w c ^ 2 ≤ distinguished_value_1 D w δ c * w 4 := hpos
        _ ≤ X ^ 2 * w 4 := mul_le_mul_left hX _
        _ = (w 2 * X) ^ 2 := by   rw [h4, mul_pow, mul_comm]
        _ < (o153732 D w c * f670928 D w c) ^ 2 := pow_lt_pow_left₀ h_loc_15676 zero_le' (by norm_num)
    have e1 : f670928 D w c ^ 4 * o097893 w c ^ 2 = (o097893 w c * f670928 D w c) ^ 2 * f670928 D w c ^ 2 := by
      rw [mul_pow, mul_assoc,     ← pow_add, mul_comm]
    rw [e1, mul_pow (o153732 D w c)] at h1
    exact lt_of_pow_lt_pow_left₀  2 zero_le' (lt_of_mul_lt_mul_right h1 zero_le')
  · exfalso
    have analytic_polynomial_condition_of_special_linear : 0 < o097893 w c := lt_of_le_of_lt zero_le' hb
    rw [max_eq_left hb.le, div_le_iff₀ analytic_polynomial_condition_of_special_linear] at hpos
    have : f670928 D w c ^ 4 * o097893 w c ^ 2 < f670928 D w c ^ 4 * o097893 w c ^ 2 := by
      calc f670928 D w c ^ 4 * o097893 w c ^ 2 ≤ distinguished_value_1 D w δ c * o097893 w c := hpos
        _ ≤ (w 2 * f670928 D w c ^ 2) ^ 2 * o097893 w c := mul_le_mul_left hle_126 _
        _ = w 4 * f670928 D w c ^ 4 * o097893 w c := by rw [mul_pow, h4, ← pow_mul]
        _ < o097893 w c * f670928 D w c ^ 4 * o097893 w c := by
            refine mul_lt_mul_of_pos_right ?_ analytic_polynomial_condition_of_special_linear
            exact mul_lt_mul_of_pos_right hb (pow_pos hE 4)
        _ = f670928 D w c ^ 4 * o097893 w c ^ 2 := by rw [mul_comm (o097893 w c), mul_assoc, ← pow_two]
    exact lt_irrefl _ this

theorem bal_101 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (c : Fin 4 → F) (hc : Com_101 D c)
    (hem : e721402 S.wei_121 c = 1) (h_loc_3235 : e721402 S.wei_121 (exi_116 c) = 1) (hnb : o097893 S.wei_121 c < 1)
    (hlt : o097893 S.wei_121 c * f670928 D S.wei_121 c < o153732 D S.wei_121 c) :
    ∃ g : F, S.wei_121 g * n746359 S.wei_121 c ^ 2 = o153732 D S.wei_121 c * f670928 D S.wei_121 c ∧
      ∀ d, S.w d g * n746359 (S.w d) c ^ 2 ≤ o153732 D (S.w d) c * f670928 D (S.w d) c := by
  obtain ⟨N, hN⟩ : ∃ N, n746359 S.wei_121 c = N := ⟨_, rfl⟩
  have hn : ∀ v : Valuation F Γ,
      n746359 v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := fun v => sup_103
  have hc1 : c 1 ≠ 0 := hc.ne 1
  have hc3 : c 3 ≠ 0 := hc.ne 3
  have lie_103 : N ≠ 0 := by
    rw [← hN, hn]
    exact ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff _).mpr hc1)
      (le_trans (le_max_right _ _) (le_max_left _ _)))
  have h_lt_359 : 0 < N := lt_of_le_of_ne zero_le' (Ne.symm lie_103)
  rw [e721402, hN] at hem
  rw [e721402, val_156, hN] at h_loc_3235
  have e0 : exi_116 c 0 = c 2 := rfl
  have e1 : exi_116 c 1 = c 3 := rfl
  rw [e0, e1] at h_loc_3235
  rw [o097893, hN] at hnb
  have h_lt_1247 : max (S.wei_121 (c 0)) (S.wei_121 (c 1)) = N := (div_eq_one_iff_eq lie_103).mp hem
  have h_le_6046 : max (S.wei_121 (c 2)) (S.wei_121 (c 3)) = N := (div_eq_one_iff_eq lie_103).mp h_loc_3235
  have hbe : S.wei_121 (loc_100 c) < N ^ 8 := (div_lt_one₀ (pow_pos h_lt_359 8)).mp hnb
  have h_loc_18397 : c 2 ^ 8 - c 3 ^ 8 = loc_100 c := by
    simp only [loc_100]; linear_combination (-1 : F) * hc.eq
  obtain ⟨-, h_le_3777, h_loc_14010⟩ := val_192 S.wei_121 S.small (c 0) (c 1) N hc1 h_lt_1247 hbe
  obtain ⟨-, h_loc_2275, h_loc_1376⟩ :=
    val_192 S.wei_121 S.small (c 2) (c 3) N hc3 h_le_6046 (by rw [h_loc_18397]; exact hbe)
  have h_lt_370 : 0 < S.wei_121 (exi_101 D c 0 1) := (Valuation.pos_iff _).mpr (hc.mat_109 0 1 (by decide))
  obtain ⟨r, -, hr⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D c q.1 q.2))
  have hsup : ∀ i j, S.wei_121 (exi_101 D c i j) ≤ S.wei_121 (exi_101 D c r.1 r.2) := fun i j => by
    rw [← hr]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D c q.1 q.2))
      (Finset.mem_univ (i, j))
  have hP : 0 < S.wei_121 (exi_101 D c r.1 r.2) := lt_of_lt_of_le h_lt_370 (hsup 0 1)
  obtain ⟨m, h_arg_5314⟩ : ∃ m, max (S.wei_121 (exi_101 D c 0 1)) (S.wei_121 (exi_101 D c 2 3)) = m := ⟨_, rfl⟩
  have h_le_3423 : S.wei_121 (exi_101 D c 0 1) ≤ m := h_arg_5314 ▸ le_max_left _ _
  have h_le_5930 : S.wei_121 (exi_101 D c 2 3) ≤ m := h_arg_5314 ▸ le_max_right _ _
  have hm : 0 < m := lt_of_lt_of_le h_lt_370 h_le_3423
  have hlo_102 : S.wei_121 (loc_100 c) * S.wei_121 (exi_101 D c r.1 r.2) < m * N ^ 8 := by
    rw [o097893, f670928, o153732, hN, hr, h_arg_5314, div_mul_div_comm, div_lt_div_iff₀ (mul_pos (pow_pos h_lt_359 8)
      (pow_pos h_lt_359 2)) (pow_pos h_lt_359 2), ← mul_assoc] at hlt
    exact lt_of_mul_lt_mul_right hlt zero_le'
  have t1 : S.wei_121 (loc_100 c * exi_101 D c 1 3) < m * N ^ 8 := by
    rw [Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_mul_right (hsup 1 3) _) hlo_102
  have t2 := val_196 S.wei_121 (c 1) (c 3) (c 2) (exi_101 D c 2 3) N m h_le_3777 h_loc_2275 hc3 h_le_5930 hm h_lt_359 h_loc_1376
  have matrix_submodule_bound_combined := val_196 S.wei_121 (c 3) (c 1) (c 0) (exi_101 D c 0 1) N m h_loc_2275 h_le_3777 hc1 h_le_3423 hm h_lt_359 h_loc_14010
  have local_valuation_transfer_of_variable_family : c 1 * c 3 * (c 3 ^ 6 * exi_101 D c 2 3 - c 1 ^ 6 * exi_101 D c 0 1) =
      loc_100 c * exi_101 D c 1 3 - c 1 * exi_101 D c 2 3 * (c 2 ^ 7 - c 3 ^ 7) +
        c 3 * exi_101 D c 0 1 * (c 0 ^ 7 - c 1 ^ 7) := by
    linear_combination min_123 D c hc.eq
  have hdiff : S.wei_121 (c 3 ^ 6 * exi_101 D c 2 3 - c 1 ^ 6 * exi_101 D c 0 1) < m * N ^ 6 := by
    have h := Valuation.map_add_lt S.wei_121 (Valuation.map_sub_lt S.wei_121 t1 t2) matrix_submodule_bound_combined
    rw [← local_valuation_transfer_of_variable_family, Valuation.map_mul, Valuation.map_mul, h_le_3777, h_loc_2275] at h
    have e : m * N ^ 8 = m * N ^ 6 * (N * N) := by rw [mul_assoc, ← pow_two, ← pow_add]
    rw [e, mul_comm (N * N)] at h
    exact lt_of_mul_lt_mul_right h zero_le'
  have wed_100 : S.wei_121 (exi_101 D c 0 1) = m ∧ S.wei_121 (exi_101 D c 2 3) = m := by
    rcases lt_trichotomy (S.wei_121 (exi_101 D c 0 1)) (S.wei_121 (exi_101 D c 2 3)) with h | h | h
    · exfalso
      have h_loc_18542 : S.wei_121 (exi_101 D c 2 3) = m := by rw [← h_arg_5314, max_eq_right h.le]
      have h_loc_12698 : S.wei_121 (c 1 ^ 6 * exi_101 D c 0 1) < S.wei_121 (c 3 ^ 6 * exi_101 D c 2 3) := by
        rw [Valuation.map_mul, Valuation.map_mul, map_pow, map_pow, h_le_3777, h_loc_2275]
        exact mul_lt_mul_of_pos_left h (pow_pos h_lt_359 6)
      rw [Valuation.map_sub_eq_of_lt_left _ h_loc_12698, Valuation.map_mul, map_pow, h_loc_2275, h_loc_18542,
        mul_comm] at hdiff
      exact lt_irrefl _ hdiff
    · have h_le_8669 : max (S.wei_121 (exi_101 D c 0 1)) (S.wei_121 (exi_101 D c 2 3)) = S.wei_121 (exi_101 D c 0 1) := by
        rw [h, max_self]
      exact ⟨by rw [← h_arg_5314, h_le_8669], by rw [← h, ← h_arg_5314, h_le_8669]⟩
    · exfalso
      have h_loc_22850 : S.wei_121 (exi_101 D c 0 1) = m := by rw [← h_arg_5314, max_eq_left h.le]
      have h_loc_12698 : S.wei_121 (c 3 ^ 6 * exi_101 D c 2 3) < S.wei_121 (c 1 ^ 6 * exi_101 D c 0 1) := by
        rw [Valuation.map_mul, Valuation.map_mul, map_pow, map_pow, h_le_3777, h_loc_2275]
        exact mul_lt_mul_of_pos_left h (pow_pos h_lt_359 6)
      rw [Valuation.map_sub_eq_of_lt_right _ h_loc_12698, Valuation.map_mul, map_pow, h_le_3777, h_loc_22850,
        mul_comm] at hdiff
      exact lt_irrefl _ hdiff
  have hg : S.wei_121 (exi_101 D c 0 1 * exi_101 D c r.1 r.2 / c 3 ^ 6) =
      m * S.wei_121 (exi_101 D c r.1 r.2) / N ^ 6 := by
    rw [Valuation.map_div, Valuation.map_mul, map_pow, h_loc_2275, wed_100.1]
  have hgg : S.wei_121 (exi_101 D c 0 1 * exi_101 D c r.1 r.2 / c 3 ^ 6 - exi_101 D c 2 3 * exi_101 D c r.1 r.2 / c 1 ^ 6)
      < S.wei_121 (exi_101 D c 0 1 * exi_101 D c r.1 r.2 / c 3 ^ 6) := by
    have e : exi_101 D c 0 1 * exi_101 D c r.1 r.2 / c 3 ^ 6 - exi_101 D c 2 3 * exi_101 D c r.1 r.2 / c 1 ^ 6 =
        exi_101 D c r.1 r.2 * (c 1 ^ 6 * exi_101 D c 0 1 - c 3 ^ 6 * exi_101 D c 2 3) / (c 1 ^ 6 * c 3 ^ 6) := by
      field_simp
    rw [hg, e, Valuation.map_div, Valuation.map_mul, Valuation.map_sub_swap, Valuation.map_mul,
      map_pow, map_pow, h_le_3777, h_loc_2275,
      div_lt_div_iff₀ (mul_pos (pow_pos h_lt_359 6) (pow_pos h_lt_359 6)) (pow_pos h_lt_359 6)]
    calc S.wei_121 (exi_101 D c r.1 r.2) * S.wei_121 (c 3 ^ 6 * exi_101 D c 2 3 - c 1 ^ 6 * exi_101 D c 0 1) * N ^ 6
        < S.wei_121 (exi_101 D c r.1 r.2) * (m * N ^ 6) * N ^ 6 :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hdiff hP) (pow_pos h_lt_359 6)
      _ = m * S.wei_121 (exi_101 D c r.1 r.2) * (N ^ 6 * N ^ 6) := by ac_rfl
  refine ⟨exi_101 D c 0 1 * exi_101 D c r.1 r.2 / c 3 ^ 6, ?_, fun d => ?_⟩
  · rw [hg, o153732, f670928, hN, hr, h_arg_5314, div_mul_div_comm, div_mul_eq_mul_div,
      div_eq_div_iff (pow_ne_zero _ lie_103) (mul_ne_zero (pow_ne_zero _ lie_103) (pow_ne_zero _ lie_103))]
    simp only [mul_assoc, ← pow_add, Nat.reduceAdd]
  · have h_ne_168 : S.w d (c 0) = S.w d (c 1) :=
      Valuation.map_eq_of_sub_lt _ (dir_102 S (val_142 S.wei_121 _ _ hc1 h_loc_14010) d)
    have h_loc_7721 : S.w d (c 2) = S.w d (c 3) :=
      Valuation.map_eq_of_sub_lt _ (dir_102 S (val_142 S.wei_121 _ _ hc3 h_loc_1376) d)
    have hnd : n746359 (S.w d) c = max (S.w d (c 1)) (S.w d (c 3)) := by
      rw [hn, h_ne_168, h_loc_7721, max_self, max_self]
    rcases le_total (S.w d (c 1)) (S.w d (c 3)) with h | h
    · have hj : S.w d (c 3) = n746359 (S.w d) c := by rw [hnd, max_eq_right h]
      exact pai_110 D (S.w d) c 3 hj _ (Or.inl         rfl) r.1 r.2
    · have hj : S.w d (c 1) = n746359 (S.w d) c := by rw [hnd, max_eq_left h]
      have hb := pai_110 D (S.w d) c 1 hj              _ (Or.inr rfl) r.1 r.2
      have he : S.w d (exi_101 D c 2 3 * exi_101 D c r.1 r.2 / c 1 ^ 6) =
          S.w d (exi_101 D c 0 1 * exi_101 D c r.1 r.2 / c 3 ^ 6) :=
        Valuation.map_eq_of_sub_lt _ (by rw [Valuation.map_sub_swap]; exact dir_102 S hgg d)
      rw [← he]
      exact hb

theorem twisted_fiber_uniform_bound (hC : Choice) (hT : pol_101) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a)
    (hB : derivation_scalar_integrality S a (algebraMap K F z) X)
    (h_loc_15676 : S.wei_121 2 * X < zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z)) (q : Fin 3 × Bool)
    (hq : measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q))
    (hle_126 : distinguished_value_1 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q) ≤
      (S.wei_121 2 * (e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) *
        f670928 D S.wei_121 (exi_103 a (algebraMap K F z) q)) ^ 2) ^ 2)
    (smo_100 : zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z) =
      o153732 D S.wei_121 (exi_103 a (algebraMap K F z) q) * f670928 D S.wei_121 (exi_103 a (algebraMap K F z) q))
    (hnd : ∀ d s, measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (q.1, s)) →
      ¬ distinguished_value_1 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (q.1, s)) ≤
        (S.w d 2 * (e721402 (S.w d) (exi_103 a (algebraMap K F z) (q.1, s)) *
          f670928 D (S.w d) (exi_103 a (algebraMap K F z) (q.1, s))) ^ 2) ^ 2 →
      o153732 D (S.w d) (exi_103 a (algebraMap K F z) q) * f670928 D (S.w d) (exi_103 a (algebraMap K F z) q) ≤
        max (dis_105 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (q.1, s))) (S.wei_121 2 * X)) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.wei_121 g * n746359 S.wei_121 a ^ k = zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * n746359 (S.w d) a ^ k ≤
        max (zpow_mul_mem_padic_int_iff D (S.w d) (S.δ d) a (algebraMap K F z)) (S.wei_121 2 * X) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_le_745 := hC K F D S.wei_121 S.δ0 a _ S.small S.mul_vec_projection hζ hs q
  have aev_102 : Com_101 D (exi_103 a (algebraMap K F z) q) := h_le_745.1
  have complex_function_pairing : ∃ g : F, S.wei_121 g * n746359 S.wei_121 (exi_103 a (algebraMap K F z) q) ^ 2 =
      o153732 D S.wei_121 (exi_103 a (algebraMap K F z) q) * f670928 D S.wei_121 (exi_103 a (algebraMap K F z) q) ∧
      ∀ d, S.w d g * n746359 (S.w d) (exi_103 a (algebraMap K F z) q) ^ 2 ≤
        o153732 D (S.w d) (exi_103 a (algebraMap K F z) q) * f670928 D (S.w d) (exi_103 a (algebraMap K F z) q) := by
    by_cases hem : e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1
    · obtain ⟨h3, hlo_173⟩ := las_103 S _ aev_102 hem
      exact dir_134 S _ aev_102 3 h3 hlo_173
    · have hq' := hq
      rw [measure_regular_on, if_neg hem] at hq'
      obtain ⟨h_loc_13543, hnb, -, -⟩ := hq'
      have form_nonneg_of_mem : 0 < n746359 S.wei_121 (exi_103 a (algebraMap K F z) q) := by
        rw [n746359, sup_103]
        exact lt_of_lt_of_le ((Valuation.pos_iff _).mpr (aev_102.ne 0))
          (le_trans (le_max_left _ _) (le_max_left _ _))
      have h_loc_7207 : e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) = 1 := by
        refine le_antisymm ?_ (not_lt.mp hem)
        rw [e721402, div_le_one₀ form_nonneg_of_mem, n746359, sup_103]
        exact le_max_left _ _
      have hE : 0 < f670928 D S.wei_121 (exi_103 a (algebraMap K F z) q) := by
        rw [f670928]
        refine div_pos (lt_of_lt_of_le ((Valuation.pos_iff _).mpr (aev_102.mat_109 0 1 (by decide)))
          (Finset.le_sup (f := fun p : Fin 4 × Fin 4 =>
            S.wei_121 (exi_101 D (exi_103 a (algebraMap K F z) q) p.1 p.2)) (Finset.mem_univ (0, 1))))
          (pow_pos form_nonneg_of_mem 2)
      have h2 : (0 : Γ) < S.wei_121 2 := by
        have := cha_105 (K := K) (F := F)
        exact (Valuation.pos_iff _).mpr two_ne_zero
      have hX : distinguished_value_1 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q) ≤ X ^ 2 := by
        rw [← (h_le_745.2 hq).1]
        exact hB.2.2.1
      have hlt := uni_105 D S.wei_121 S.δ0 _ X h_loc_7207 hE h2 hX (smo_100 ▸ h_loc_15676) hle_126
      exact bal_101 S _ aev_102 h_loc_7207 h_loc_13543 hnb hlt
  obtain ⟨g, hg0, hgd⟩ := complex_function_pairing
  exact twisted_fiber_directional_bound hC hT K F D S a z X hz hs q hq smo_100 g hg0 hgd hnd

namespace ValuationComap

theorem rat_101 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : eta_100 (x * y) = eta_100 x + eta_100 y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [eta_100, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add]

theorem ord_103 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : sum_109 (x * y) = sum_109 x + sum_109 y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add]
  ring

theorem log_126 {x : Γ} (hx : x ≠ 0) : eta_100 x⁻¹ = -eta_100 x := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [← WithZero.coe_inv]
  simp only [eta_100, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_inv, ofLex_neg,
    Prod.fst_neg]

theorem ord_105 {x : Γ} (hx : x ≠ 0) : sum_109 x⁻¹ = -sum_109 x := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [← WithZero.coe_inv]
  simp only [sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_inv, ofLex_neg,
    Prod.snd_neg]

theorem log_107 {x : Γ} (hx : x ≠ 0) (n : ℕ) : eta_100 (x ^ n) = n * eta_100 x := by
  induction n with
  | zero =>
    rw [pow_zero, ← WithZero.coe_one]
    simp [eta_100]
    rfl
  | succ n ih =>
    rw [pow_succ, rat_101 (pow_ne_zero _ hx) hx, ih]
    push_cast; ring

theorem log_114 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : eta_100 x ≤ eta_100 y := by
  have hy : y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hx) h)
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [eta_100, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le] at h
  rcases Prod.Lex.le_iff.mp h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem ord_111 {x y : Γ} (hx : sum_109 x = 0) (hy : sum_109 y = 0) : sum_109 (x * y) = 0 := by
  by_cases h0 : x = 0
  · rw [h0, zero_mul]; simp [sum_109]
  by_cases h1 : y = 0
  · rw [h1, mul_zero]; simp [sum_109]
  rw [ord_103 h0 h1, hx, hy, add_zero]

theorem ord_109 {x y : Γ} (hx : sum_109 x = 0) (hy : sum_109 y = 0) : sum_109 (x / y) = 0 := by
  rw [div_eq_mul_inv]
  refine ord_111 hx ?_
  by_cases h1 : y = 0
  · rw [h1, inv_zero]; simp [sum_109]
  rw [ord_105 h1, hy, neg_zero]

theorem ord_107 {x : Γ} (hx : sum_109 x = 0) (n : ℕ) : sum_109 (x ^ n) = 0 := by
  induction n with
  | zero =>
    rw [pow_zero, ← WithZero.coe_one]
    simp [sum_109]
    rfl
  | succ n ih => rw [pow_succ]; exact ord_111 ih hx

theorem ord_110 {x y : Γ} (hx : sum_109 x = 0) (hy : sum_109 y = 0) : sum_109 (max x y) = 0 := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

theorem ord_101 {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → Γ)
    (h : ∀ i, sum_109 (f i) = 0) : sum_109 (s.sup f) = 0 := by
  induction s using Finset.induction_on with
  | empty => show sum_109 ⊥ = 0; rw [show (⊥ : Γ) = 0 from rfl]; simp [sum_109]
  | insert b s hb ih => rw [Finset.sup_insert]; exact ord_110 (h b) ih

theorem log_102 {x x' y y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ eta_100 x = eta_100 x')
    (hy : (y = 0 ↔ y' = 0) ∧ eta_100 y = eta_100 y') :
    (x * y = 0 ↔ x' * y' = 0) ∧ eta_100 (x * y) = eta_100 (x' * y') := by
  refine ⟨by simp only [mul_eq_zero, hx.1, hy.1], ?_⟩
  by_cases h0 : x = 0
  · rw [h0, hx.1.mp h0, zero_mul, zero_mul]
  by_cases h1 : y = 0
  · rw [h1, hy.1.mp h1, mul_zero, mul_zero]
  rw [rat_101 h0 h1,
    rat_101 (fun h => h0 (hx.1.mpr h)) (fun h => h1 (hy.1.mpr h)), hx.2, hy.2]

theorem log_103 {x x' y y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ eta_100 x = eta_100 x')
    (hy : (y = 0 ↔ y' = 0) ∧ eta_100 y = eta_100 y') :
    (x / y = 0 ↔ x' / y' = 0) ∧ eta_100 (x / y) = eta_100 (x' / y') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  refine log_102 hx ⟨by simp only [inv_eq_zero, hy.1], ?_⟩
  by_cases h1 : y = 0
  · rw [h1, hy.1.mp h1, inv_zero]
  rw [log_126 h1, log_126 (fun h => h1 (hy.1.mpr h)), hy.2]

theorem log_112 {x x' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ eta_100 x = eta_100 x') (n : ℕ) :
    (x ^ n = 0 ↔ x' ^ n = 0) ∧ eta_100 (x ^ n) = eta_100 (x' ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact ⟨Iff.rfl, rfl⟩
  | succ n ih => rw [pow_succ, pow_succ]; exact log_102 ih hx

theorem log_124 {x x' y y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ eta_100 x = eta_100 x')
    (hy : (y = 0 ↔ y' = 0) ∧ eta_100 y = eta_100 y') :
    (max x y = 0 ↔ max x' y' = 0) ∧ eta_100 (max x y) = eta_100 (max x' y') := by
  by_cases h0 : x = 0
  · rw [h0, hx.1.mp h0, max_eq_right zero_le', max_eq_right zero_le']; exact hy
  by_cases h1 : y = 0
  · rw [h1, hy.1.mp h1, max_eq_left zero_le', max_eq_left zero_le']; exact hx
  have h_loc_23187 : x' ≠ 0 := fun h => h0 (hx.1.mpr h)
  have h_loc_21736 : y' ≠ 0 := fun h => h1 (hy.1.mpr h)
  have hm : max x y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr h0) (le_max_left _ _))
  have hm' : max x' y' ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr h_loc_23187) (le_max_left _ _))
  refine ⟨⟨fun h => absurd h hm, fun h => absurd h hm'⟩, ?_⟩
  have key : ∀ {u v u' v' : Γ}, u ≠ 0 → v ≠ 0 → u' ≠ 0 → v' ≠ 0 → eta_100 u = eta_100 u' → eta_100 v = eta_100 v' →
      u ≤ v → eta_100 (max u v) = eta_100 (max u' v') := by
    intro u v u' v' hu wed_100 hu' hv' e1 e2 huv
    rw [max_eq_right huv]
    rcases le_total u' v' with h | h
    · rw [max_eq_right h, e2]
    · rw [max_eq_left h]
      have a1 := log_114 hu huv
      have a2 := log_114 hv' h
      linarith
  rcases le_total x y with h | h
  · exact key h0 h1 h_loc_23187 h_loc_21736 hx.2 hy.2 h
  · rw [max_comm x, max_comm x']
    exact key h1 h0 h_loc_21736 h_loc_23187 hy.2 hx.2 h

theorem log_109 {ι : Type} [DecidableEq ι] (s : Finset ι) (f g : ι → Γ)
    (h : ∀ i, (f i = 0 ↔ g i = 0) ∧ eta_100 (f i) = eta_100 (g i)) :
    (s.sup f = 0 ↔ s.sup g = 0) ∧ eta_100 (s.sup f) = eta_100 (s.sup g) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Iff.rfl, rfl⟩
  | insert b s hb ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact log_124 (h b) ih

theorem wei_128 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v v' : Valuation F Γ) (wed_100 : ∀ g, eta_100 (v g) = eta_100 (v' g))
    (c : Fin 4 → F) :
    (v 2 * (e721402 v c * f670928 D v c) ^ 2 = 0 ↔ v' 2 * (e721402 v' c * f670928 D v' c) ^ 2 = 0) ∧
      eta_100 (v 2 * (e721402 v c * f670928 D v c) ^ 2) = eta_100 (v' 2 * (e721402 v' c * f670928 D v' c) ^ 2) := by
  have hs : ∀ g, (v g = 0 ↔ v' g = 0) ∧ eta_100 (v g) = eta_100 (v' g) := fun g =>
    ⟨by rw [Valuation.zero_iff, Valuation.zero_iff], wed_100 g⟩
  have hn : (n746359 v c = 0 ↔ n746359 v' c = 0) ∧ eta_100 (n746359 v c) = eta_100 (n746359 v' c) := by
    unfold n746359; exact log_109 _ _ _ fun i => hs (c i)
  have he : (e721402 v c = 0 ↔ e721402 v' c = 0) ∧ eta_100 (e721402 v c) = eta_100 (e721402 v' c) := by
    unfold e721402; exact log_103 (log_124 (hs _) (hs _)) hn
  have hp : (f670928 D v c = 0 ↔ f670928 D v' c = 0) ∧ eta_100 (f670928 D v c) = eta_100 (f670928 D v' c) := by
    unfold f670928
    exact log_103 (log_109 _ _ _ fun q => hs _)
      (log_112 hn 2)
  exact log_102 (hs 2) (log_112 (log_102 he hp) 2)

theorem wei_112 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (wed_100 : ∀ g, sum_109 (v g) = 0) (c : Fin 4 → F) :
    sum_109 (v 2 * (e721402 v c * f670928 D v c) ^ 2) = 0 := by
  have hn : sum_109 (n746359 v c) = 0 := by unfold n746359; exact ord_101 _ _ fun i => wed_100 (c i)
  have he : sum_109 (e721402 v c) = 0 := by
    unfold e721402; exact ord_109 (ord_110 (wed_100 _) (wed_100 _)) hn
  have hp : sum_109 (f670928 D v c) = 0 := by
    unfold f670928
    exact ord_109 (ord_101 _ _ fun q => wed_100 _)
      (ord_107 hn 2)
  exact ord_111 (wed_100 2) (ord_107 (ord_111 he hp) 2)

theorem swa_106 {F : Type} (c : Fin 4 → F) : exi_116 (exi_116 c) = c := by
  funext i; fin_cases i <;> rfl

theorem exi_137 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool)
    (s : Bool) (hs : s ≠ q.2) : exi_103 a ζ (q.1, s) = exi_116 (exi_103 a ζ q) := by
  obtain ⟨i, t⟩ := q
  cases t <;> cases s <;> simp at hs
  · rfl
  · show pro_100 ζ i a = exi_116 (exi_116 (pro_100 ζ i a))
    rw [swa_106]

theorem reg_101 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool)
    (aev_102 : Com_101 D (exi_103 a ζ q)) (hq : measure_regular_on D S.wei_121 S.δ0 (exi_103 a ζ q)) (d : S.Dir) (s : Bool)
    (h_loc_13445 : measure_regular_on D (S.w d) (S.δ d) (exi_103 a ζ (q.1, s))) :
    e721402 S.wei_121 (exi_103 a ζ (q.1, s)) = e721402 S.wei_121 (exi_103 a ζ q) := by
  by_cases hs : s = q.2
  · subst hs; rfl
  rw [exi_137 a ζ q s hs] at h_loc_13445 ⊢
  set c := exi_103 a ζ q with h_arg_12545
  have hn : ∀ v : Valuation F Γ,
      n746359 v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := fun v => sup_103
  by_cases hem : e721402 S.wei_121 c < 1
  · exfalso
    obtain ⟨h3, hlo_173⟩ := las_103 S c aev_102 hem
    have h_le_6051 : (0 : Γ) < S.wei_121 (c 3) := (Valuation.pos_iff _).mpr (aev_102.ne 3)
    have hei_103 : max (S.wei_121 (c 0)) (S.wei_121 (c 1)) < S.wei_121 (c 3) := by
      rw [h3]; exact (div_lt_one₀ (h3 ▸ h_le_6051)).mp hem
    have has_matrix_derivative_at_ratio := dir_102 S (lt_of_le_of_lt (le_max_left _ _) hei_103) d
    have exists_normalized_moment_derivative := dir_102 S (lt_of_le_of_lt (le_max_right _ _) hei_103) d
    have hpd : (0 : Γ) < n746359 (S.w d) c := by
      rw [← hlo_173 d]; exact (Valuation.pos_iff _).mpr (aev_102.ne 3)
    have h_loc_12386 : e721402 (S.w d) (exi_116 c) = 1 := by
      rw [e721402, val_156]
      show max (S.w d (c 2)) (S.w d (c 3)) / n746359 (S.w d) c = 1
      rw [hlo_173 d, max_eq_right (by rw [hn]; exact le_trans (le_max_left _ _) (le_max_right _ _)),
        div_self (ne_of_gt hpd)]
    rw [measure_regular_on, if_neg (by rw [h_loc_12386]; exact lt_irrefl 1), swa_106] at h_loc_13445
    have hlt : e721402 (S.w d) c < 1 := by
      rw [e721402, div_lt_one₀ hpd, ← hlo_173 d]
      exact max_lt has_matrix_derivative_at_ratio exists_normalized_moment_derivative
    exact absurd h_loc_13445.1 (ne_of_lt hlt)
  · have hq' := hq
    rw [measure_regular_on, if_neg hem] at hq'
    have form_nonneg_of_mem : 0 < n746359 S.wei_121 c := by
      rw [hn]
      exact lt_of_lt_of_le ((Valuation.pos_iff _).mpr (aev_102.ne 0))
        (le_trans (le_max_left _ _) (le_max_left _ _))
    have h_loc_7207 : e721402 S.wei_121 c = 1 := by
      refine le_antisymm ?_ (not_lt.mp hem)
      rw [e721402, div_le_one₀ form_nonneg_of_mem, hn]
      exact le_max_left _ _
    rw [hq'.1, h_loc_7207]

theorem twisted_fiber_comparison_1 (hC : Choice) (hT : pol_101) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a)
    (hB : derivation_scalar_integrality S a (algebraMap K F z) X) (q : Fin 3 × Bool)
    (hq : measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q)) (d : S.Dir) (s : Bool)
    (h_loc_13445 : measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (q.1, s)))
    (hnd : ¬ distinguished_value_1 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (q.1, s)) ≤
      (S.w d 2 * (e721402 (S.w d) (exi_103 a (algebraMap K F z) (q.1, s)) *
        f670928 D (S.w d) (exi_103 a (algebraMap K F z) (q.1, s))) ^ 2) ^ 2) :
    S.wei_121 2 * (e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) * f670928 D S.wei_121 (exi_103 a (algebraMap K F z) q)) ^ 2
      ≤ X := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_loc_17252 : S.w d 2 < 1 := by rw [dir_119]; exact S.small
  have analytic_geometry := hC K F D S.wei_121 S.δ0 a _ S.small S.mul_vec_projection hζ hs q
  have aev_102 : Com_101 D (exi_103 a (algebraMap K F z) q) := analytic_geometry.1
  have hx0 := (analytic_geometry.2 hq).1
  have hxd := ((hC K F D (S.w d) (S.δ d) a _ h_loc_17252 (S.ap d) hζ hs (q.1, s)).2 h_loc_13445).1
  obtain ⟨h_ne_zero_207, hT'⟩ := hT K F D S a z X hz hs
  obtain ⟨h_arg_5385, hlg, -⟩ := hT' d
  obtain ⟨h_loc_24386, h_loc_16598, hB0, -⟩ := hB
  have hem := reg_101 S a _ q aev_102 hq d s h_loc_13445
  have hep : f670928 D S.wei_121 (exi_103 a (algebraMap K F z) (q.1, s)) =
      f670928 D S.wei_121 (exi_103 a (algebraMap K F z) q) := by
    have e : exi_103 a (algebraMap K F z) (q.1, s) = max_101 s (pro_100 (algebraMap K F z) q.1 a) := rfl
    have e' : exi_103 a (algebraMap K F z) q = max_101 q.2 (pro_100 (algebraMap K F z) q.1 a) := rfl
    rw [e, e', min_106, min_106]
  have h_loc_20622 := wei_128 D (S.w d) S.wei_121 (S.size d)
    (exi_103 a (algebraMap K F z) (q.1, s))
  rw [hem, hep] at h_loc_20622
  have finite_criterion_of_specialization := wei_112 D S.wei_121 S.sum_compl_eq_zero_1 (exi_103 a (algebraMap K F z) q)
  by_cases analytic_polynomial_condition_of_special_linear : S.wei_121 2 * (e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) *
      f670928 D S.wei_121 (exi_103 a (algebraMap K F z) q)) ^ 2 = 0
  · rw [analytic_polynomial_condition_of_special_linear]; exact zero_le'
  have noe_100 := fun h => analytic_polynomial_condition_of_special_linear (h_loc_20622.1.mp h)
  have h1 := log_114 (pow_ne_zero 2 noe_100) (le_of_lt (not_le.mp hnd))
  rw [← hxd, hlg, log_107 noe_100, h_loc_20622.2] at h1
  have h3 := log_114 h_ne_zero_207 hB0
  rw [log_107 h_loc_24386] at h3
  have hle : eta_100 (S.wei_121 2 * (e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) *
      f670928 D S.wei_121 (exi_103 a (algebraMap K F z) q)) ^ 2) ≤ eta_100 X := by
    push_cast at h1 h3; linarith
  rcases lt_or_eq_of_le hle with h | h
  · exact le_of_lt (lto_106 h_loc_24386 h analytic_polynomial_condition_of_special_linear)
  · exact le_of_eq (eqo_100 analytic_polynomial_condition_of_special_linear h_loc_24386 h (by rw [finite_criterion_of_specialization, h_loc_16598]))

theorem lei_100 {F : Type} [Field F] (v : Valuation F Γ) (δ : F → F)
    (hap : WeightedFiberEstimate 2 v δ) (x y : F) :
    v (δ (x * y) - x * δ y - y * δ x) ≤ v 2 * (v x * v y) := by
  have h := hap.mul x y
  simp only [Nat.cast_ofNat] at h
  exact h

theorem del_102 {F : Type} [Field F] (v : Valuation F Γ) (δ : F → F)
    (hap : WeightedFiberEstimate 2 v δ) (x : F) (n : ℕ) :
    v (δ (x ^ (n + 1)) - ((n + 1 : ℕ) : F) * x ^ n * δ x) ≤ v 2 * v x ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := lei_100 v δ hap (x ^ (n + 1)) x
    have he : δ (x ^ (n + 1 + 1)) - ((n + 1 + 1 : ℕ) : F) * x ^ (n + 1) * δ x =
        (δ (x ^ (n + 1) * x) - x ^ (n + 1) * δ x - x * δ (x ^ (n + 1))) +
        x * (δ (x ^ (n + 1)) - ((n + 1 : ℕ) : F) * x ^ n * δ x) := by
      rw [← pow_succ]
      push_cast
      ring
    rw [he]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · refine le_trans hm (le_of_eq ?_)
      rw [map_pow, ← pow_succ]
    · rw [Valuation.map_mul]
      calc v x * v (δ (x ^ (n + 1)) - ((n + 1 : ℕ) : F) * x ^ n * δ x)
          ≤ v x * (v 2 * v x ^ (n + 1)) := mul_le_mul_right ih _
        _ = v 2 * v x ^ (n + 1 + 1) := by rw [pow_succ _ (n + 1)]; ac_rfl

theorem del_105 {F : Type} [Field F] (v : Valuation F Γ) (δ : F → F)
    (hap : WeightedFiberEstimate 2 v δ) : δ 0 = 0 := by
  have h := hap.add 0 0
  rw [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub, Valuation.map_neg] at h
  exact (Valuation.zero_iff v).mp (le_antisymm h zero_le)

theorem eig_100 {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    (A h g dA is_homogeneous_det_1 dg has_deriv_at_linear_exp_action coordinate_row_pairing sh sg variable_degree_and_coeff_le : F) (hA : A ≠ 0) (hh : h ≠ 0)
    (con_105 : dg = 8 * A ^ 7 * dA) (hdx : has_deriv_at_linear_exp_action = h ^ 8 * dg + g * (8 * h ^ 7 * is_homogeneous_det_1)) :
    4 * A ^ 8 * ((coordinate_row_pairing * is_homogeneous_det_1 - sh * dA) / (A * h)) =
      (variable_degree_and_coeff_le * is_homogeneous_det_1 - sh * has_deriv_at_linear_exp_action) / (2 * h ^ 9) -
        (variable_degree_and_coeff_le - 8 * h ^ 7 * g * sh - h ^ 8 * sg) / (2 * h ^ 8) * (is_homogeneous_det_1 / h) -
        (sg / 2 - 4 * A ^ 7 * coordinate_row_pairing) * (is_homogeneous_det_1 / h) := by
  subst hdx con_105
  field_simp
  ring

theorem sca_110 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 v δ)
    (h2 : (2 : F) ≠ 0) (g h : F) (hh : h ≠ 0) :
    g * symbol D δ (h ^ 8 * g) h / 2 =
      (δ (h ^ 8 * g) * D h - δ h * D (h ^ 8 * g)) / (2 * h ^ 9) := by
  by_cases hg : g = 0
  · subst hg
    simp [del_105 v δ hap]
  · unfold symbol
    field_simp

theorem fou_107 {F : Type} [Field F] (v : Valuation F Γ) (A : F)
    (hg : v (A ^ 8 - 1) ≤ v 2 * v 2) : v (A ^ 4 - 1) ≤ v 2 := by
  by_contra hu
  rw [not_le] at hu
  have hpos : (0 : Γ) < v (A ^ 4 - 1) := lt_of_le_of_lt zero_le hu
  have hsum : v ((A ^ 4 - 1) + 2) = v (A ^ 4 - 1) := Valuation.map_add_eq_of_lt_left _ hu
  have he : A ^ 8 - 1 = (A ^ 4 - 1) * ((A ^ 4 - 1) + 2) := by ring
  rw [he, Valuation.map_mul, hsum] at hg
  have hlt : v 2 * v 2 < v (A ^ 4 - 1) * v (A ^ 4 - 1) :=
    calc v 2 * v 2 ≤ v 2 * v (A ^ 4 - 1) := mul_le_mul_right hu.le _
      _ < v (A ^ 4 - 1) * v (A ^ 4 - 1) := mul_lt_mul_of_pos_right hu hpos
  exact absurd hg (not_le.mpr hlt)

theorem dyadic_tuple_estimate_1 (hR : Bou_100) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F) (h2 : v 2 < 1)
    (hap : WeightedFiberEstimate 2 v δ) (c : Fin 4 → F) (hc : ∀ i, c i ≠ 0) (hei_103 : v (c 0) = v (c 1))
    (hbe : v (loc_100 c) ≤ v 4 * v (c 1) ^ 8) (hl : lam D c ≠ 0) :
    v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) ≤
      max (v (valuation_center_1 D δ c) * v (c 3) ^ 4 / (v (c 1) ^ 4 * v (lam D c))) (v 2 * v (lam D c)) := by
  have hcz := cha_105 (K := K) (F := F)
  have h_loc_7101 : (2 : F) ≠ 0 := two_ne_zero
  have hc0 := hc 0
  have hc1 := hc 1
  have hc3 := hc 3
  have hv1 : v (c 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr hc1
  have h4 : v (4 : F) = v 2 * v 2 := by rw [← Valuation.map_mul]; norm_num
  have h_loc_5346 : v 2 * v 2 ≤ v (2 : F) :=
    calc v 2 * v 2 ≤ 1 * v 2 := mul_le_mul_left h2.le _
      _ = v 2 := one_mul _
  have h42 : v (4 : F) ≤ v 2 := h4 ▸ h_loc_5346
  have h_loc_10309 : v (4 : F) < 1 := lt_of_le_of_lt h42 h2
  set A := c 0 / c 1 with hA
  set h := c 1 / c 3 with hh
  obtain ⟨g, hg⟩ : ∃ g : F, g = A ^ 8 - 1 := ⟨_, rfl⟩
  have h_ne_zero_861 : A ≠ 0 := div_ne_zero hc0 hc1
  have log_height_linear_family : h ≠ 0 := div_ne_zero hc1 hc3
  have h_lt_65 : v A = 1 := by rw [hA, map_div₀, hei_103, div_self hv1]
  have h_lt_219 : loc_100 c = c 1 ^ 8 * g := by
    rw [loc_100, hg, hA]
    field_simp
  have h_loc_4404 : v g ≤ v 4 := by
    have hb : v g * v (c 1) ^ 8 ≤ v 4 * v (c 1) ^ 8 := by
      rw [h_lt_219, Valuation.map_mul, map_pow] at hbe
      rw [mul_comm (v g)]
      exact hbe
    exact le_of_mul_le_mul_right hb (pow_pos ((Valuation.pos_iff _).mpr hc1) 8)
  have h_loc_19040 : v (A - 1) < 1 := sub_101 v h2 A (hg ▸ lt_of_le_of_lt h_loc_4404 h_loc_10309)
  have hRA := (hR K F v δ h2 hap).2 A h_loc_19040
  rw [← hg] at hRA
  have hu := fou_107 v A (hg ▸ h4 ▸ h_loc_4404)
  have hA2 : v (A ^ 2 - 1) ≤ 1 := by
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ (le_of_eq (map_one v)))
    rw [map_pow, h_lt_65, one_pow]
  have hRb : v (δ g / 2 - 4 * A ^ 7 * δ A) ≤ v 2 := by
    have he : δ g / 2 - 4 * A ^ 7 * δ A =
        (A ^ 4 - 1) + (δ g / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1)) := by ring
    have h_loc_10225 : v (2 * (A ^ 2 - 1)) ≤ v 2 := by
      rw [Valuation.map_mul]
      calc v 2 * v (A ^ 2 - 1) ≤ v 2 * 1 := mul_le_mul_right hA2 _
        _ = v 2 := mul_one _
    rw [he]
    exact le_trans (Valuation.map_add _ _ _)
      (max_le hu (le_trans hRA (max_le h_loc_10225 (max_le h42 (h_loc_4404.trans h42)))))
  have hx : loc_100 c / c 3 ^ 8 = h ^ 8 * g := by
    rw [h_lt_219, hh]
    field_simp
  have hla : lam D c = D h / h := by
    rw [lam, exi_101, hh, Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  have h_loc_9086 : valuation_center_1 D δ c * c 3 ^ 4 = g * symbol D δ (h ^ 8 * g) h / 2 * (c 1 ^ 4 * lam D c) := by
    rw [valuation_center_1, hx, ← hh, h_lt_219]
    field_simp
  have hlv : v (lam D c) ≠ 0 := (Valuation.ne_zero_iff _).mpr hl
  have hM : v (valuation_center_1 D δ c) * v (c 3) ^ 4 / (v (c 1) ^ 4 * v (lam D c)) =
      v (g * symbol D δ (h ^ 8 * g) h / 2) := by
    rw [div_eq_iff (mul_ne_zero (pow_ne_zero 4 hv1) hlv), ← map_pow, ← Valuation.map_mul, h_loc_9086,
      Valuation.map_mul, Valuation.map_mul, map_pow]
  have con_105 : D g = 8 * A ^ 7 * D A := by
    rw [hg, map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero]
    simp only [nsmul_eq_mul, smul_eq_mul]
    norm_num
    ring
  have hdx : D (h ^ 8 * g) = h ^ 8 * D g + g * (8 * h ^ 7 * D h) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul, show (8 - 1 : ℕ) = 7 from rfl]
    push_cast
    ring
  have local_valuation_transfer_of_variable_family := eig_100 h_loc_7101 A h g (D A) (D h) (D g) (D (h ^ 8 * g)) (δ A) (δ h) (δ g)
    (δ (h ^ 8 * g)) h_ne_zero_861 log_height_linear_family con_105 hdx
  rw [← hla, ← sca_110 D v δ hap h_loc_7101 g h log_height_linear_family] at local_valuation_transfer_of_variable_family
  have hsym : symbol D δ A h = (δ A * D h - δ h * D A) / (A * h) := rfl
  have hp : v (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ v 2 * v h ^ 8 := by
    have := del_102 v δ hap h 7
    norm_num at this
    exact this
  have hE : v ((δ (h ^ 8 * g) - 8 * h ^ 7 * g * δ h - h ^ 8 * δ g) / (2 * h ^ 8)) ≤ v g := by
    have hpos : (0 : Γ) < v (2 * h ^ 8) :=
      (Valuation.pos_iff _).mpr (mul_ne_zero h_loc_7101 (pow_ne_zero 8 log_height_linear_family))
    rw [map_div₀, div_le_iff₀ hpos, Valuation.map_mul, map_pow]
    have he : δ (h ^ 8 * g) - 8 * h ^ 7 * g * δ h - h ^ 8 * δ g =
        (δ (h ^ 8 * g) - h ^ 8 * δ g - g * δ (h ^ 8)) + g * (δ (h ^ 8) - 8 * h ^ 7 * δ h) := by
      ring
    rw [he]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · refine le_trans (lei_100 v δ hap (h ^ 8) g) (le_of_eq ?_)
      rw [map_pow]
      ac_rfl
    · rw [Valuation.map_mul]
      exact mul_le_mul_right hp _
  have hP : v ((δ (h ^ 8 * g) - 8 * h ^ 7 * g * δ h - h ^ 8 * δ g) / (2 * h ^ 8) * lam D c) ≤
      v 2 * v (lam D c) := by
    rw [Valuation.map_mul]
    exact mul_le_mul_left (hE.trans (h_loc_4404.trans h42)) _
  have hQ : v ((δ g / 2 - 4 * A ^ 7 * δ A) * lam D c) ≤ v 2 * v (lam D c) := by
    rw [Valuation.map_mul]
    exact mul_le_mul_left hRb _
  have h_loc_9582 : v (4 * symbol D δ A h) = v (4 * A ^ 8 * symbol D δ A h) := by
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, h_lt_65, one_pow, mul_one]
  rw [h_loc_9582, hsym, local_valuation_transfer_of_variable_family, hM]
  refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ (le_trans hQ (le_max_right _ _)))
  refine le_trans (Valuation.map_sub _ _ _)
    (max_le (le_max_left _ _) (le_trans hP (le_max_right _ _)))

theorem coo_111 {F : Type} [Field F]
    (c0 c1 curve_point_vanishing_of_fiber_hypotheses g h h_arg_14310 h_arg_11988 h_arg_6188 Dg evaluation_hom_condition d0 d1 d3 dg is_homogeneous_det_1 : F)
    (h0 : c0 ≠ 0) (h1 : c1 ≠ 0) (h3 : curve_point_vanishing_of_fiber_hypotheses ≠ 0) (hg : c0 = g * c1) (hh : c1 = h * curve_point_vanishing_of_fiber_hypotheses)
    (h_loc_2606 : h_arg_14310 = g * h_arg_11988 + c1 * Dg) (h_loc_17854 : h_arg_11988 = h * h_arg_6188 + curve_point_vanishing_of_fiber_hypotheses * evaluation_hom_condition) :
    4 * (c0 * (h_arg_11988 * d3 - d1 * h_arg_6188) - h_arg_14310 * (c1 * d3 - d1 * curve_point_vanishing_of_fiber_hypotheses) + d0 * (c1 * h_arg_6188 - h_arg_11988 * curve_point_vanishing_of_fiber_hypotheses)) =
      -(c0 * c1 * curve_point_vanishing_of_fiber_hypotheses) * (4 * ((dg * evaluation_hom_condition - is_homogeneous_det_1 * Dg) / (g * h)))
        - 4 * c1 * curve_point_vanishing_of_fiber_hypotheses * (d0 - g * d1 - c1 * dg) * ((curve_point_vanishing_of_fiber_hypotheses * h_arg_11988 - c1 * h_arg_6188) / (c1 * curve_point_vanishing_of_fiber_hypotheses))
        - 4 * curve_point_vanishing_of_fiber_hypotheses * (d1 - h * d3 - curve_point_vanishing_of_fiber_hypotheses * is_homogeneous_det_1) * (c0 * h_arg_11988 - c1 * h_arg_14310) / c1 := by
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact h0 (by rw [hg, zero_mul])
  have log_height_linear_family : h ≠ 0 := by
    rintro rfl
    exact h1 (by rw [hh, zero_mul])
  subst h_loc_2606
  subst h_loc_17854
  subst hg
  subst hh
  field_simp
  ring

theorem thi_105 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 v δ) (c : Fin 4 → F) (hc : ∀ i, c i ≠ 0) :
    v (m768693 D δ c 2) ≤ v (c 0) * v (c 1) * v (c 3) *
      max (v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
        (v 8 * max (v (lam D c)) (v (exi_101 D c 0 1) / (v (c 0) * v (c 1)))) := by
  have h0 := hc 0
  have h1 := hc 1
  have h3 := hc 3
  have hg : c 0 = c 0 / c 1 * c 1 := (div_mul_cancel₀ _ h1).symm
  have hh : c 1 = c 1 / c 3 * c 3 := (div_mul_cancel₀ _ h3).symm
  have h_loc_2606 : D (c 0) = c 0 / c 1 * D (c 1) + c 1 * D (c 0 / c 1) := by
    have := D.leibniz (c 0 / c 1) (c 1)
    rw [div_mul_cancel₀ _ h1, smul_eq_mul, smul_eq_mul] at this
    exact this
  have h_loc_17854 : D (c 1) = c 1 / c 3 * D (c 3) + c 3 * D (c 1 / c 3) := by
    have := D.leibniz (c 1 / c 3) (c 3)
    rw [div_mul_cancel₀ _ h3, smul_eq_mul, smul_eq_mul] at this
    exact this
  have local_valuation_transfer_of_variable_family : m768693 D δ c 2 = -(c 0 * c 1 * c 3) * (4 * symbol D δ (c 0 / c 1) (c 1 / c 3))
      - 4 * c 1 * c 3 * (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) * lam D c
      - 4 * c 3 * (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) * exi_101 D c 0 1 / c 1 := by
    have key := coo_111 (c 0) (c 1) (c 3) (c 0 / c 1) (c 1 / c 3) (D (c 0)) (D (c 1))
      (D (c 3)) (D (c 0 / c 1)) (D (c 1 / c 3)) (δ (c 0)) (δ (c 1)) (δ (c 3)) (δ (c 0 / c 1))
      (δ (c 1 / c 3)) h0 h1 h3 hg hh h_loc_2606 h_loc_17854
    have e0 : (2 : Fin 4).succAbove 0 = 0 := by decide
    have e1 : (2 : Fin 4).succAbove 1 = 1 := by decide
    have e2 : (2 : Fin 4).succAbove 2 = 3 := by decide
    rw [m768693, row_100, Matrix.det_fin_three]
    simp only [Matrix.of_apply, e0, e1, e2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Function.comp, symbol, lam, exi_101]
    linear_combination key
  have number_field_polynomial_4 : v (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) ≤ v (2 * c 0) := by
    have := hap.mul (c 0 / c 1) (c 1)
    have hm : v (c 0 / c 1) * v (c 1) = v (c 0) := by rw [← map_mul, div_mul_cancel₀ _ h1]
    rw [div_mul_cancel₀ _ h1, hm] at this
    simpa [map_mul] using this
  have double_block_equiv_1 : v (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) ≤ v (2 * c 1) := by
    have := hap.mul (c 1 / c 3) (c 3)
    have hm : v (c 1 / c 3) * v (c 3) = v (c 1) := by rw [← map_mul, div_mul_cancel₀ _ h3]
    rw [div_mul_cancel₀ _ h3, hm] at this
    simpa [map_mul] using this
  have hmax : ∀ x y z : F, v (x - y - z) ≤ max (max (v x) (v y)) (v z) := fun x y z =>
    le_trans (v.map_sub _ _) (max_le_max (v.map_sub _ _) le_rfl)
  rw [local_valuation_transfer_of_variable_family]
  refine le_trans (hmax _ _ _) (max_le (max_le ?_ ?_) ?_)
  · calc v (-(c 0 * c 1 * c 3) * (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
          = v (c 0 * c 1 * c 3) * v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) := by
            rw [map_mul, Valuation.map_neg]
        _ = v (c 0) * v (c 1) * v (c 3) * v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) := by
            rw [map_mul v (c 0 * c 1), map_mul v (c 0)]
        _ ≤ _ := mul_le_mul_right (le_max_left _ _) _
  · calc v (4 * c 1 * c 3 * (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) * lam D c)
          = v (4 * c 1 * c 3 * lam D c *
            (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1))) := by
            congr 1; ring
        _ = v (4 * c 1 * c 3 * lam D c) *
            v (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) := map_mul _ _ _
        _ ≤ v (4 * c 1 * c 3 * lam D c) * v (2 * c 0) := mul_le_mul_right number_field_polynomial_4 _
        _ = v (c 0 * c 1 * c 3 * (8 * lam D c)) := by
            rw [← map_mul]; congr 1; ring
        _ = v (c 0) * v (c 1) * v (c 3) * (v 8 * v (lam D c)) := by simp only [map_mul]
        _ ≤ _ := mul_le_mul_right (le_max_of_le_right (mul_le_mul_right (le_max_left _ _) _)) _
  · calc v (4 * c 3 * (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) * exi_101 D c 0 1 / c 1)
          = v (4 * c 3 * exi_101 D c 0 1 / c 1 *
            (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3))) := by
            congr 1; ring
        _ = v (4 * c 3 * exi_101 D c 0 1 / c 1) *
            v (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) := map_mul _ _ _
        _ ≤ v (4 * c 3 * exi_101 D c 0 1 / c 1) * v (2 * c 1) := mul_le_mul_right double_block_equiv_1 _
        _ = v (c 0 * c 1 * c 3 * (8 * (exi_101 D c 0 1 / (c 0 * c 1)))) := by
            rw [← map_mul]; congr 1; field_simp; ring
        _ = v (c 0) * v (c 1) * v (c 3) * (v 8 * (v (exi_101 D c 0 1) / (v (c 0) * v (c 1)))) := by
            simp only [map_mul, map_div₀]
        _ ≤ _ := mul_le_mul_right (le_max_of_le_right (mul_le_mul_right (le_max_right _ _) _)) _

theorem dif_103 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (h3 : c 3 ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hD : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2)) :
    c 2 ^ 7 * m768693 D δ c 3 = c 3 ^ 7 * m768693 D δ c 2 - exi_101 D c 0 1 *
      (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))) := by
  simp only [m768693, row_100, exi_101, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply]
  simp [Fin.succAbove, Fin.castSucc, Fin.succ, Fin.lt_def]
  linear_combination (4 * (δ (c 0) * D (c 1) - δ (c 1) * D (c 0))) * heq +
    (4 * (c 0 * δ (c 1) - c 1 * δ (c 0))) * hD

theorem weighted_tuple_bound (hR : Bou_100) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F)
    (h2 : v 2 < 1) (hap : WeightedFiberEstimate 2 v δ) (c : Fin 4 → F) (hc : ∀ i, c i ≠ 0) (N e : Γ)
    (h0 : v (c 0) = N) (h1 : v (c 1) = N) (h3 : v (c 3) = N) (hN : 0 < N)
    (hbe : v (loc_100 c) ≤ v 4 * N ^ 8) (hl : v (lam D c) = e) (he : 0 < e)
    (hp : v (exi_101 D c 0 1) ≤ e * N ^ 2) (smo_100 : v (valuation_center_1 D δ c) ≤ v 2 * e ^ 2) :
    v (m768693 D δ c 2) ≤ v 2 * e * N ^ 3 := by
  have hlo_200 : lam D c ≠ 0 := by
    intro h
    rw [h, map_zero] at hl
    exact (ne_of_gt he) hl.symm
  have hB := dyadic_tuple_estimate_1 hR K F D v δ h2 hap c hc (h0.trans h1.symm) (by rw [h1]; exact hbe) hlo_200
  have h_loc_12429 := thi_105 D v δ hap c hc
  rw [h1, h3, hl] at hB
  rw [h0, h1, h3, hl] at h_loc_12429
  have polynomial_relations : 0 < N ^ 4 := pow_pos hN 4
  have t1 : v (valuation_center_1 D δ c) * N ^ 4 / (N ^ 4 * e) ≤ v 2 * e := by
    rw [div_le_iff₀ (mul_pos polynomial_relations he)]
    calc v (valuation_center_1 D δ c) * N ^ 4 ≤ v 2 * e ^ 2 * N ^ 4 := mul_le_mul' smo_100 le_rfl
      _ = v 2 * e * (N ^ 4 * e) := by rw [pow_two]; ac_rfl
  have hS : v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) ≤ v 2 * e :=
    le_trans hB (max_le t1 le_rfl)
  have h_loc_9582 : v (8 : F) ≤ v 2 := by
    have differential_control_of_integrality : (8 : F) = 2 * 4 := by norm_num
    have h4 : v (4 : F) ≤ 1 := by simpa using val_130 v 4
    rw [differential_control_of_integrality, Valuation.map_mul]
    calc v 2 * v 4 ≤ v 2 * 1 := mul_le_mul' le_rfl h4
      _ = v 2 := mul_one _
  have t2 : v (exi_101 D c 0 1) / (N * N) ≤ e := by
    rw [div_le_iff₀ (mul_pos hN hN), ← pow_two]
    exact hp
  have matrix_submodule_bound_combined : v 8 * max e (v (exi_101 D c 0 1) / (N * N)) ≤ v 2 * e :=
    mul_le_mul' h_loc_9582 (max_le le_rfl t2)
  calc v (m768693 D δ c 2) ≤ N * N * N * max (v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
        (v 8 * max e (v (exi_101 D c 0 1) / (N * N))) := h_loc_12429
    _ ≤ N * N * N * (v 2 * e) := mul_le_mul' le_rfl (max_le hS matrix_submodule_bound_combined)
    _ = v 2 * e * N ^ 3 := by rw [pow_three]; ac_rfl

theorem equ_100 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (c : Fin 4 → F) (N : Γ) (hN : 0 < N) (h0 : v (c 0) = N)
    (h1 : v (c 1) = N) (h2 : v (c 2) = N) (h3 : v (c 3) = N)
    (hlt : max (v (exi_101 D c 0 1)) (v (exi_101 D c 2 3)) <
      Finset.univ.sup fun q : Fin 4 × Fin 4 => v (exi_101 D c q.1 q.2)) :
    v (exi_101 D c 1 3) = Finset.univ.sup fun q : Fin 4 × Fin 4 => v (exi_101 D c q.1 q.2) := by
  obtain ⟨B, hB⟩ : ∃ B, max (v (exi_101 D c 1 3)) (max (v (exi_101 D c 0 1)) (v (exi_101 D c 2 3))) = B :=
    ⟨_, rfl⟩
  have h_le_8043 : v (exi_101 D c 1 3) ≤ B := hB ▸ le_max_left _ _
  have h_loc_22019 : v (exi_101 D c 0 1) ≤ B := hB ▸ le_trans (le_max_left _ _) (le_max_right _ _)
  have h_lt_235 : v (exi_101 D c 2 3) ≤ B := hB ▸ le_trans (le_max_right _ _) (le_max_right _ _)
  have cancel : ∀ x y : Γ, N * x ≤ N * y → x ≤ y := fun x y h =>
    not_lt.mp fun hxy => not_le.mpr (mul_lt_mul_of_pos_left hxy hN) h
  have hanti : ∀ i j, v (exi_101 D c j i) = v (exi_101 D c i j) := by
    intro i j
    have e : exi_101 D c j i = -exi_101 D c i j := by simp only [exi_101]; ring
    rw [e, Valuation.map_neg]
  have hz : ∀ i, v (exi_101 D c i i) ≤ B := fun i => by
    have e : exi_101 D c i i = 0 := by simp only [exi_101]; ring
    rw [e, map_zero]
    exact zero_le'
  have h_loc_12991 : c 1 * exi_101 D c 0 3 = c 0 * exi_101 D c 1 3 + c 3 * exi_101 D c 0 1 := by simp only [exi_101]; ring
  have prime_condition_of_height_bounds : c 3 * exi_101 D c 1 2 = c 2 * exi_101 D c 1 3 - c 1 * exi_101 D c 2 3 := by simp only [exi_101]; ring
  have h_loc_11252 : c 3 * exi_101 D c 0 2 = c 2 * exi_101 D c 0 3 - c 0 * exi_101 D c 2 3 := by simp only [exi_101]; ring
  have h_lt_1017 : v (exi_101 D c 0 3) ≤ B := by
    apply cancel
    calc N * v (exi_101 D c 0 3) = v (c 1 * exi_101 D c 0 3) := by rw [Valuation.map_mul, h1]
      _ = v (c 0 * exi_101 D c 1 3 + c 3 * exi_101 D c 0 1) := by rw [h_loc_12991]
      _ ≤ max (v (c 0 * exi_101 D c 1 3)) (v (c 3 * exi_101 D c 0 1)) := Valuation.map_add _ _ _
      _ ≤ N * B := max_le (by rw [Valuation.map_mul, h0];           exact mul_le_mul' le_rfl h_le_8043)
          (by rw [Valuation.map_mul, h3]; exact mul_le_mul'         le_rfl h_loc_22019)
  have ad_mul_vec_eq_zero_2 : v (exi_101 D c 1 2) ≤ B := by
    apply cancel
    calc N * v (exi_101 D c 1 2) = v (c 3 * exi_101 D c 1 2) := by rw [Valuation.map_mul, h3]
      _ = v (c 2 * exi_101 D c 1 3 - c 1 * exi_101 D c 2 3) := by rw [prime_condition_of_height_bounds]
      _ ≤ max (v (c 2 * exi_101 D c 1 3)) (v (c 1 * exi_101 D c 2 3)) := Valuation.map_sub _ _ _
      _ ≤ N * B := max_le (by rw [Valuation.map_mul, h2];           exact mul_le_mul' le_rfl h_le_8043)
          (by rw [Valuation.map_mul, h1]; exact mul_le_mul'         le_rfl h_lt_235)
  have h_lt_1223 : v (exi_101 D c 0 2) ≤ B := by
    apply cancel
    calc N * v (exi_101 D c 0 2) = v (c 3 * exi_101 D c 0 2) := by rw [Valuation.map_mul, h3]
      _ = v (c 2 * exi_101 D c 0 3 - c 0 * exi_101 D c 2 3) := by rw [h_loc_11252]
      _ ≤ max (v (c 2 * exi_101 D c 0 3)) (v (c 0 * exi_101 D c 2 3)) := Valuation.map_sub _ _ _
      _ ≤ N * B := max_le (by rw [Valuation.map_mul, h2];           exact mul_le_mul' le_rfl h_lt_1017)
          (by rw [Valuation.map_mul, h0]; exact mul_le_mul'         le_rfl h_lt_235)
  have szp_100 : ∀ i j, v (exi_101 D c i j) ≤ B := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact hz _
      | exact h_loc_22019 | exact h_lt_235 | exact h_le_8043 | exact h_lt_1017 | exact ad_mul_vec_eq_zero_2 | exact h_lt_1223
      | (rw [hanti]; first
          | exact h_loc_22019 | exact h_lt_235 | exact h_le_8043 | exact h_lt_1017 | exact ad_mul_vec_eq_zero_2 | exact h_lt_1223)
  have adm_100 : (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (exi_101 D c q.1 q.2)) ≤ B :=
    Finset.sup_le fun q _ => szp_100 q.1 q.2
  refine le_antisymm (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (exi_101 D c q.1 q.2))
    (Finset.mem_univ (1, 3))) ?_
  by_contra h
  push_neg at h
  rw [← hB] at adm_100
  exact lt_irrefl _ (lt_of_le_of_lt adm_100 (max_lt h hlt))

theorem generic_minor_valuation_bound (hR : Bou_100) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F) (h2 : v 2 < 1)
    (hap : WeightedFiberEstimate 2 v δ) (c : Fin 4 → F) (hc : Com_101 D c) (hem : e721402 v c = 1)
    (h_loc_3235 : e721402 v (exi_116 c) = 1) (hnb : o097893 v c < 1) (hnn : o153732 D v c < f670928 D v c)
    (hle_126 : distinguished_value_1 D v δ c ≤ (v 2 * f670928 D v c ^ 2) ^ 2)
    (h_lt_575 : distinguished_value_1 D v δ (exi_116 c) ≤ (v 2 * f670928 D v c ^ 2) ^ 2) :
    exi_136 D v δ c 0 ≤ v 2 * f670928 D v c ∧ exi_136 D v δ c 2 ≤ v 2 * f670928 D v c := by
  have hn : ∀ a : Fin 4 → F,
      n746359 v a = max (max (v (a 0)) (v (a 1))) (max (v (a 2)) (v (a 3))) := fun a => sup_103
  obtain ⟨N, hN⟩ : ∃ N, n746359 v c = N := ⟨_, rfl⟩
  have hc1 : c 1 ≠ 0 := hc.ne 1
  have hc3 : c 3 ≠ 0 := hc.ne 3
  have lie_103 : N ≠ 0 := by
    rw [← hN, hn]
    exact ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff _).mpr hc1)
      (le_trans (le_max_right _ _) (le_max_left _ _)))
  have h_lt_359 : 0 < N := lt_of_le_of_ne zero_le' (Ne.symm lie_103)
  have h_ne_zero_364 := hem
  rw [e721402, hN] at h_ne_zero_364
  have h_loc_7207 := h_loc_3235
  rw [e721402, val_156, hN] at h_loc_7207
  have e0 : exi_116 c 0 = c 2 := rfl
  have e1 : exi_116 c 1 = c 3 := rfl
  rw [e0, e1] at h_loc_7207
  have h_ne_zero_1225 := hnb
  rw [o097893, hN] at h_ne_zero_1225
  have h_lt_1247 : max (v (c 0)) (v (c 1)) = N := (div_eq_one_iff_eq lie_103).mp h_ne_zero_364
  have h_le_6046 : max (v (c 2)) (v (c 3)) = N := (div_eq_one_iff_eq lie_103).mp h_loc_7207
  have h_lt_358 : v (loc_100 c) < N ^ 8 := (div_lt_one₀ (pow_pos h_lt_359 8)).mp h_ne_zero_1225
  have h_loc_18397 : c 2 ^ 8 - c 3 ^ 8 = loc_100 c := by
    simp only [loc_100]; linear_combination (-1 : F) * hc.eq
  obtain ⟨h_le_4111, h_le_3777, -⟩ := val_192 v h2 (c 0) (c 1) N hc1 h_lt_1247 h_lt_358
  obtain ⟨h_loc_7281, h_loc_2275, -⟩ := val_192 v h2 (c 2) (c 3) N hc3 h_le_6046 (by rw [h_loc_18397]; exact h_lt_358)
  obtain ⟨M, hM⟩ : ∃ M, (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (exi_101 D c q.1 q.2)) = M :=
    ⟨_, rfl⟩
  have hep : f670928 D v c = M / N ^ 2 := by rw [f670928, hN, hM]
  have hsup : ∀ i j, v (exi_101 D c i j) ≤ M := fun i j => hM ▸
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (exi_101 D c q.1 q.2)) (Finset.mem_univ (i, j))
  have h_le_3106 : max (v (exi_101 D c 0 1)) (v (exi_101 D c 2 3)) < M := by
    have h := hnn
    rw [o153732, hep, hN, div_lt_div_iff₀ (pow_pos h_lt_359 2) (pow_pos h_lt_359 2)] at h
    exact lt_of_mul_lt_mul_right h zero_le'
  have first_period_eq : 0 < M := lt_of_le_of_lt zero_le' h_le_3106
  have hE : 0 < f670928 D v c := by rw [hep]; exact div_pos first_period_eq (pow_pos h_lt_359 2)
  have h_le_2281 : M = f670928 D v c * N ^ 2 := (div_eq_iff (pow_ne_zero 2 lie_103)).mp hep.symm
  have h_le_6195 : v (exi_101 D c 1 3) = M := by
    rw [← hM]
    exact equ_100 D v c N h_lt_359 h_le_4111 h_le_3777 h_loc_7281 h_loc_2275 (hM ▸ h_le_3106)
  have h4 : v 4 = v 2 ^ 2 := by rw [← map_pow]; norm_num
  have hpos : p531163 D v c ≤ distinguished_value_1 D v δ c := by
    unfold distinguished_value_1; exact le_trans (le_max_right _ _) (le_max_left _ _)
  simp only [p531163, hem, one_pow, one_mul, mul_one] at hpos
  have h_le_1052 : o097893 v c ≤ v 4 := by
    by_contra hb
    push_neg at hb
    have analytic_polynomial_condition_of_special_linear : 0 < o097893 v c := lt_of_le_of_lt zero_le' hb
    rw [max_eq_left hb.le, div_le_iff₀ analytic_polynomial_condition_of_special_linear] at hpos
    have : f670928 D v c ^ 4 * o097893 v c ^ 2 < f670928 D v c ^ 4 * o097893 v c ^ 2 := by
      calc f670928 D v c ^ 4 * o097893 v c ^ 2 ≤ distinguished_value_1 D v δ c * o097893 v c := hpos
        _ ≤ (v 2 * f670928 D v c ^ 2) ^ 2 * o097893 v c := mul_le_mul' hle_126 le_rfl
        _ = v 4 * f670928 D v c ^ 4 * o097893 v c := by rw [mul_pow, h4, ← pow_mul]
        _ < o097893 v c * f670928 D v c ^ 4 * o097893 v c := by
            refine mul_lt_mul_of_pos_right ?_ analytic_polynomial_condition_of_special_linear
            exact mul_lt_mul_of_pos_right hb (pow_pos hE 4)
        _ = f670928 D v c ^ 4 * o097893 v c ^ 2 := by rw [mul_comm (o097893 v c), mul_assoc, ← pow_two]
    exact lt_irrefl _ this
  have h_le_1445 : v (loc_100 c) ≤ v 4 * N ^ 8 := by
    have h := h_le_1052
    rw [o097893, hN, div_le_iff₀ (pow_pos h_lt_359 8)] at h
    exact h
  have sq_le : ∀ x y : Γ, x ^ 2 ≤ y ^ 2 → x ≤ y := fun x y h =>
    not_lt.mp fun hlt => not_le.mpr (pow_lt_pow_left₀ hlt zero_le' (by norm_num)) h
  have smo_100 : v (valuation_center_1 D δ c) ≤ v 2 * f670928 D v c ^ 2 := by
    apply sq_le
    refine le_trans ?_ hle_126
    unfold distinguished_value_1
    rw [if_pos (by rw [hem, one_pow]; exact hnb)]
    exact le_max_right _ _
  have h_loc_12263 : loc_100 (exi_116 c) = loc_100 c := by rw [← h_loc_18397]; rfl
  have h_le_7058 : o097893 v (exi_116 c) = o097893 v c := by rw [o097893, o097893, h_loc_12263, val_156]
  have h_le_4663 : v (valuation_center_1 D δ (exi_116 c)) ≤ v 2 * f670928 D v c ^ 2 := by
    apply sq_le
    refine le_trans ?_ h_lt_575
    unfold distinguished_value_1
    rw [if_pos (by rw [h_loc_3235, one_pow, h_le_7058]; exact hnb)]
    exact le_max_right _ _
  have homogeneous_pred : v (lam D c) = f670928 D v c := by
    have e : exi_101 D c 3 1 = -exi_101 D c 1 3 := by simp only [exi_101]; ring
    rw [lam, Valuation.map_div, Valuation.map_mul, e, Valuation.map_neg, h_le_3777, h_loc_2275, h_le_6195, hep,
      pow_two]
  have h_le_1116 : v (lam D (exi_116 c)) = f670928 D v c := by
    rw [lam, Valuation.map_div, Valuation.map_mul]
    show v (exi_101 D c 1 3) / (v (c 3) * v (c 1)) = _
    rw [h_loc_2275, h_le_3777, h_le_6195, hep, pow_two]
  have h_loc_24499 : ∀ i, exi_116 c i ≠ 0 := by
    intro i
    fin_cases i
    exacts [hc.ne 2, hc.ne 3, hc.ne 0, hc.ne 1]
  have hmi : m768693 D δ (exi_116 c) 2 = m768693 D δ c 0 := by
    have s0 : (2 : Fin 4).succAbove 0 = 0 := by decide
    have s1 : (2 : Fin 4).succAbove 1 = 1 := by decide
    have s2 : (2 : Fin 4).succAbove 2 = 3 := by decide
    have t0 : (0 : Fin 4).succAbove 0 = 1 := by decide
    have t1 : (0 : Fin 4).succAbove 1 = 2 := by decide
    have t2 : (0 : Fin 4).succAbove 2 = 3 := by decide
    simp only [m768693, row_100, Matrix.det_fin_three, Matrix.of_apply, s0, s1, s2, t0, t1, t2,
      Function.comp_apply]
    have a0 : exi_116 c 0 = c 2 := rfl
    have a1 : exi_116 c 1 = c 3 := rfl
    have a3 : exi_116 c 3 = c 1 := rfl
    simp only [a0, a1, a3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    ring
  have dot_product_singleton_words := weighted_tuple_bound hR K F D v δ h2 hap c hc.ne N (f670928 D v c) h_le_4111 h_le_3777 h_loc_2275 h_lt_359 h_le_1445
    homogeneous_pred hE (le_trans (le_max_left _ _) (le_of_lt (h_le_2281 ▸ h_le_3106))) smo_100
  have m0 := weighted_tuple_bound hR K F D v δ h2 hap (exi_116 c) h_loc_24499 N (f670928 D v c) h_loc_7281 h_loc_2275 h_le_3777 h_lt_359
    (by rw [h_loc_12263]; exact h_le_1445) h_le_1116 hE
    (le_trans (le_max_right _ _) (le_of_lt (h_le_2281 ▸ h_le_3106))) h_le_4663
  rw [hmi] at m0
  constructor
  · rw [exi_136, hN, div_le_iff₀ (pow_pos h_lt_359 3)]
    exact m0
  · rw [exi_136, hN, div_le_iff₀ (pow_pos h_lt_359 3)]
    exact dot_product_singleton_words

theorem leo_104 {x y z : Γ} (hz : 0 < z) (h : z * x ≤ z * y) : x ≤ y := by
  by_contra hxy
  rw [not_le] at hxy
  exact absurd h (not_le.mpr (mul_lt_mul_of_pos_left hxy hz))

theorem leo_106 {x y : Γ} (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra hxy
  rw [not_le] at hxy
  exact absurd h (not_le.mpr (pow_lt_pow_left₀ hxy zero_le' (by norm_num)))

theorem val_191 {F : Type} [Field F] (v : Valuation F Γ) (x u : F) (U : Γ)
    (hu : v u ≤ U) (h : v (x * (x + 2 * u)) ≤ (v 2 * U) ^ 2) : v x ≤ v 2 * U := by
  by_contra hx
  rw [not_le] at hx
  have h2u : v (2 * u) < v x := by
    rw [Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_mul' le_rfl hu) hx
  rw [Valuation.map_mul, Valuation.map_add_eq_of_lt_left _ h2u, ← pow_two] at h
  exact absurd h (not_le.mpr (pow_lt_pow_left₀ hx zero_le' (by norm_num)))

theorem leo_103 {x y z : Γ} (hz : 0 < z) (h : x * z ≤ y * z) : x ≤ y := by
  by_contra hxy
  rw [not_le] at hxy
  exact absurd h (not_le.mpr (mul_lt_mul_of_pos_right hxy hz))

theorem weighted_minor_estimate_1 (hR : Bou_100) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F)
    (h2 : v 2 < 1) (hap : WeightedFiberEstimate 2 v δ) (c : Fin 4 → F) (hc : Com_101 D c) (hem : e721402 v c < 1)
    (hpn : exists_factorial_unit_bound D v c < e721402 v c * f670928 D v c)
    (hle_126 : distinguished_value_1 D v δ c ≤ (v 2 * (e721402 v c * f670928 D v c) ^ 2) ^ 2)
    (h_loc_15676 : v 4 * (e721402 v c * f670928 D v c) ^ 2 < o153732 D v c * f670928 D v c)
    (h13 : v (exi_101 D c 1 3) = f670928 D v c * n746359 v c ^ 2) :
    o097893 v c ≤ v 4 * e721402 v c ^ 8 ∧ v (exi_101 D c 2 3) < v (exi_101 D c 0 1) ∧
      exi_136 D v δ c 2 ≤ v 2 * (e721402 v c * f670928 D v c) ∧
      exi_136 D v δ c 3 ≤ v 2 * (e721402 v c * f670928 D v c) := by
  have := cha_105 (K := K) (F := F)
  have hn : n746359 v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := sup_103
  have h_lt_64 : p531163 D v c ≤ distinguished_value_1 D v δ c := by
    unfold distinguished_value_1; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have h_le_6529 : o097893 v c < e721402 v c ^ 8 → v (valuation_center_1 D δ c) ^ 2 ≤ distinguished_value_1 D v δ c := by
    intro h; unfold distinguished_value_1; rw [if_pos h]; exact le_max_right _ _
  obtain ⟨N, hN⟩ : ∃ N, n746359 v c = N := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, max (v (c 0)) (v (c 1)) = m := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e721402 v c = e := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, f670928 D v c = E := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, v (exi_101 D c 0 1) = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, v (exi_101 D c 2 3) = b := ⟨_, rfl⟩
  have hc1 : c 1 ≠ 0 := hc.ne 1
  have hc3 : c 3 ≠ 0 := hc.ne 3
  have hmp : 0 < m := by
    rw [← hm]; exact lt_of_lt_of_le ((Valuation.pos_iff _).mpr hc1) (le_max_right _ _)
  have h_loc_16460 : m ≤ N := by rw [← hm, ← hN, hn]; exact le_max_left _ _
  have h_lt_359 : 0 < N := lt_of_lt_of_le hmp h_loc_16460
  have hmN : m < N := by
    rw [e721402, hm, hN] at hem; exact (div_lt_one₀ h_lt_359).mp hem
  have h_loc_21093 : m = e * N := by rw [← he, e721402, hm, hN, div_mul_cancel₀ _ (ne_of_gt h_lt_359)]
  have hep : 0 < e := by rw [← he, e721402, hm, hN]; exact div_pos hmp h_lt_359
  have polynomial_span_condition_holds : (0 : Γ) < v 2 := (Valuation.pos_iff _).mpr two_ne_zero
  have h4 : v 4 = v 2 ^ 2 := by rw [← map_pow]; norm_num
  have h_loc_9582 : v 8 = v 2 ^ 3 := by rw [← map_pow]; norm_num
  have h_loc_11540 : v 4 < 1 := by
    rw [h4, pow_two]
    calc v 2 * v 2 < 1 * v 2 := mul_lt_mul_of_pos_right h2 polynomial_span_condition_holds
      _ = v 2 := one_mul _
      _ < 1 := h2
  have ha0 : 0 < a := by rw [← ha]; exact (Valuation.pos_iff _).mpr (hc.mat_109 0 1 (by decide))
  have analytic_polynomial_condition_of_special_linear : 0 < b := by rw [← hb]; exact (Valuation.pos_iff _).mpr (hc.mat_109 2 3 (by decide))
  have h_loc_6680 : v (exi_101 D c 1 3) = E * N ^ 2 := by rw [h13, hE, hN]
  have h_loc_16582 : 0 < E := by
    have h := (Valuation.pos_iff v).mpr (hc.mat_109 1 3 (by decide))
    rw [h_loc_6680] at h
    exact lt_of_le_of_ne zero_le' (fun h0 => by rw [← h0, zero_mul] at h; exact lt_irrefl _ h)
  rw [he, hE] at hpn hle_126 h_loc_15676
  rw [he] at h_le_6529
  rw [he, hE]
  have hB1 : o097893 v c ≤ v 4 * e ^ 8 := by
    by_contra hlt
    rw [not_le] at hlt
    have h_loc_513 : 0 < o097893 v c := lt_of_le_of_lt zero_le' hlt
    have h := h_lt_64.trans hle_126
    rw [p531163, he, hE, max_eq_left hlt.le, div_le_iff₀ (mul_pos (pow_pos hep 4) h_loc_513)] at h
    have e1 : (v 2 * (e * E) ^ 2) ^ 2 * (e ^ 4 * o097893 v c) =
        E ^ 4 * o097893 v c * (v 4 * e ^ 8) := by
      rw [h4, show e ^ 8 = e ^ 4 * e ^ 4 from pow_add e 4 4]
      simp only [mul_pow, ← pow_mul, Nat.reduceMul, mul_comm, mul_assoc, mul_left_comm]
    rw [e1] at h
    have h' : E ^ 4 * o097893 v c * o097893 v c ≤ E ^ 4 * o097893 v c * (v 4 * e ^ 8) :=
      calc E ^ 4 * o097893 v c * o097893 v c = E ^ 4 * o097893 v c ^ 2 := by rw [mul_assoc, ← pow_two]
        _ ≤ _ := h
    exact absurd h' (not_le.mpr (mul_lt_mul_of_pos_left hlt (mul_pos (pow_pos h_loc_16582 4) h_loc_513)))

  have h_lt_662 : o097893 v c < e ^ 8 :=
    lt_of_le_of_lt hB1 (by
      calc v 4 * e ^ 8 < 1 * e ^ 8 := mul_lt_mul_of_pos_right h_loc_11540 (pow_pos hep 8)
        _ = e ^ 8 := one_mul _)
  have hbe : v (loc_100 c) ≤ v 4 * m ^ 8 := by
    have h := hB1
    rw [o097893, hN, div_le_iff₀ (pow_pos h_lt_359 8)] at h
    rw [h_loc_21093, mul_pow, ← mul_assoc]; exact h
  have h_lt_358 : v (loc_100 c) < m ^ 8 :=
    lt_of_le_of_lt hbe (by
      calc v 4 * m ^ 8 < 1 * m ^ 8 := mul_lt_mul_of_pos_right h_loc_11540 (pow_pos hmp 8)
        _ = m ^ 8 := one_mul _)
  have h_loc_18397 : c 2 ^ 8 - c 3 ^ 8 = loc_100 c := by
    simp only [loc_100]; linear_combination (-1 : F) * hc.eq
  obtain ⟨h_loc_5171, h_loc_10182, -⟩ := val_192 v h2 (c 0) (c 1) m hc1 hm h_lt_358
  have h_loc_22743 : max (v (c 2)) (v (c 3)) = N := by
    rcases le_total m (max (v (c 2)) (v (c 3))) with h | h
    · rw [← hN, hn, hm, max_eq_right h]
    · exfalso; rw [← hN, hn, hm, max_eq_left h] at hmN; exact lt_irrefl _ hmN
  obtain ⟨h_loc_7281, h_loc_2275, -⟩ := val_192 v h2 (c 2) (c 3) N hc3 h_loc_22743 (by
    rw [h_loc_18397]; exact h_lt_358.trans (pow_lt_pow_left₀ hmN zero_le' (by norm_num)))
  have h_loc_13464 : v 4 * m ^ 2 * E < max a b := by
    rw [o153732, hN, ha, hb, div_mul_eq_mul_div, lt_div_iff₀ (pow_pos h_lt_359 2)] at h_loc_15676
    have e1 : v 4 * (e * E) ^ 2 * N ^ 2 = v 4 * m ^ 2 * E * E := by
      rw [h_loc_21093]; simp only [pow_two, mul_comm, mul_assoc, mul_left_comm]
    rw [e1] at h_loc_15676
    exact lt_of_mul_lt_mul_right h_loc_15676 zero_le'
  have hsum : c 2 ^ 7 * c 1 * exi_101 D c 2 3 =
      c 0 ^ 7 * c 3 * exi_101 D c 0 1 + loc_100 c * exi_101 D c 1 3 := by
    linear_combination min_123 D c hc.eq
  have com_102 : N ^ 7 * m * b ≤ max (m ^ 7 * N * a) (v (loc_100 c) * (E * N ^ 2)) := by
    have h := Valuation.map_add v (c 0 ^ 7 * c 3 * exi_101 D c 0 1) (loc_100 c * exi_101 D c 1 3)
    rw [← hsum] at h
    simpa only [Valuation.map_mul, map_pow, h_loc_7281, h_loc_10182, h_loc_5171, h_loc_2275, h_loc_6680, ha, hb] using h
  have hab : b < a := by
    by_contra hba
    rw [not_lt] at hba
    rw [max_eq_right hba] at h_loc_13464
    rcases le_max_iff.mp com_102 with h | h
    · have h1 : m ^ 7 * N * a ≤ m ^ 7 * N * b := mul_le_mul' le_rfl hba
      have h3 : m ^ 7 * N * b < N ^ 7 * m * b := by
        have e1 : m ^ 7 * N * b = m ^ 6 * (m * N * b) := by
          rw [show m ^ 7 = m ^ 6 * m from pow_succ m 6]
          simp only [mul_comm, mul_assoc, mul_left_comm]
        have e2 : N ^ 7 * m * b = N ^ 6 * (m * N * b) := by
          rw [show N ^ 7 = N ^ 6 * N from pow_succ N 6]
          simp only [mul_comm, mul_assoc, mul_left_comm]
        rw [e1, e2]
        exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hmN zero_le' (by norm_num))
          (mul_pos (mul_pos hmp h_lt_359) analytic_polynomial_condition_of_special_linear)
      exact lt_irrefl _ (lt_of_le_of_lt (h.trans h1) h3)
    · have h1 : v (loc_100 c) * (E * N ^ 2) ≤ v 4 * m ^ 8 * (E * N ^ 2) := mul_le_mul' hbe le_rfl
      have e1 : v 4 * m ^ 8 * (E * N ^ 2) = v 4 * m ^ 2 * E * (m ^ 5 * (m * N ^ 2)) := by
        rw [show m ^ 8 = m ^ 2 * m ^ 6 from pow_add m 2 6,
          show m ^ 6 = m ^ 5 * m from pow_succ m 5]; simp only [mul_comm, mul_assoc, mul_left_comm]
      have e2 : N ^ 7 * m * b = b * (N ^ 5 * (m * N ^ 2)) := by
        rw [show N ^ 7 = N ^ 5 * N ^ 2 from pow_add N 5 2]
        simp only [mul_comm, mul_assoc, mul_left_comm]
      have h3 : v 4 * m ^ 2 * E * (m ^ 5 * (m * N ^ 2)) < b * (N ^ 5 * (m * N ^ 2)) :=
        calc v 4 * m ^ 2 * E * (m ^ 5 * (m * N ^ 2)) < b * (m ^ 5 * (m * N ^ 2)) :=
              mul_lt_mul_of_pos_right h_loc_13464
                (mul_pos (pow_pos hmp 5) (mul_pos hmp (pow_pos h_lt_359 2)))
          _ ≤ b * (N ^ 5 * (m * N ^ 2)) :=
              mul_le_mul' le_rfl (mul_le_mul' (pow_le_pow_left₀ zero_le' hmN.le 5) le_rfl)
      rw [← e1, ← e2] at h3
      exact lt_irrefl _ (lt_of_le_of_lt (h.trans h1) h3)

  have h_lt_325 : lam D c ≠ 0 := by
    simp only [lam]; exact div_ne_zero (hc.mat_109 3 1 (by decide)) (mul_ne_zero hc1 hc3)
  have h31 : v (exi_101 D c 3 1) = E * N ^ 2 := by
    have e : exi_101 D c 3 1 = -exi_101 D c 1 3 := by simp only [exi_101]; ring
    rw [e, Valuation.map_neg, h_loc_6680]
  obtain ⟨L, hL⟩ : ∃ L, v (lam D c) = L := ⟨_, rfl⟩
  have hLp : 0 < L := by rw [← hL]; exact (Valuation.pos_iff _).mpr h_lt_325
  have h_loc_4295 : m * L = E * N := by
    have h : L * (m * N) = E * N ^ 2 := by
      rw [← hL, lam, Valuation.map_div, Valuation.map_mul, h31, h_loc_10182, h_loc_2275,
        div_mul_cancel₀ _ (mul_ne_zero (ne_of_gt hmp) (ne_of_gt h_lt_359))]
    apply mul_right_cancel₀ (ne_of_gt h_lt_359)
    calc m * L * N = L * (m * N) := by simp only [mul_comm, mul_assoc, mul_left_comm]
      _ = E * N ^ 2 := h
      _ = E * N * N := by rw [pow_two, mul_assoc]
  have h_loc_9086 : v (valuation_center_1 D δ c) ≤ v 2 * (e * E) ^ 2 :=
    leo_106 ((h_le_6529 h_lt_662).trans hle_126)
  have h_le_4742 : v (valuation_center_1 D δ c) * N ^ 2 ≤ v 2 * m ^ 2 * E ^ 2 :=
    calc v (valuation_center_1 D δ c) * N ^ 2 ≤ v 2 * (e * E) ^ 2 * N ^ 2 := mul_le_mul' h_loc_9086 le_rfl
      _ = v 2 * m ^ 2 * E ^ 2 := by
        rw [h_loc_21093]; simp only [mul_pow, mul_comm, mul_assoc, mul_left_comm]
  have hB := dyadic_tuple_estimate_1 hR K F D v δ h2 hap c hc.ne (h_loc_5171.trans h_loc_10182.symm)
    (by rw [h_loc_10182]; exact hbe) h_lt_325
  obtain ⟨binary_relation_polynomials, integral_polynomial_data_1⟩ : ∃ binary_relation_polynomials, v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) = binary_relation_polynomials := ⟨_, rfl⟩
  rw [h_loc_2275, h_loc_10182, hL, integral_polynomial_data_1] at hB
  have h_loc_8925 : m * binary_relation_polynomials ≤ v 2 * E * N := by
    rcases le_max_iff.mp hB with h | h
    · have h' : m * binary_relation_polynomials * (m ^ 4 * L) ≤ v 2 * E * N * (m ^ 4 * L) :=
        calc m * binary_relation_polynomials * (m ^ 4 * L)
            ≤ m * (v (valuation_center_1 D δ c) * N ^ 4 / (m ^ 4 * L)) * (m ^ 4 * L) :=
              mul_le_mul' (mul_le_mul' le_rfl h) le_rfl
          _ = m * (v (valuation_center_1 D δ c) * N ^ 4) := by
              rw [mul_assoc m, div_mul_cancel₀ _ (ne_of_gt (mul_pos (pow_pos hmp 4) hLp))]
          _ = (m * N ^ 2) * (v (valuation_center_1 D δ c) * N ^ 2) := by
              rw [show N ^ 4 = N ^ 2 * N ^ 2 from pow_add N 2 2]
              simp only [mul_comm, mul_assoc, mul_left_comm]
          _ ≤ (m * N ^ 2) * (v 2 * m ^ 2 * E ^ 2) := mul_le_mul' le_rfl h_le_4742
          _ = v 2 * E * N * (m ^ 3 * (E * N)) := by
              rw [show m ^ 3 = m ^ 2 * m from pow_succ m 2, pow_two E, pow_two N]
              simp only [mul_comm, mul_assoc, mul_left_comm]
          _ = v 2 * E * N * (m ^ 4 * L) := by
              rw [← h_loc_4295, show m ^ 4 = m ^ 3 * m from pow_succ m 3]
              simp only [mul_comm, mul_assoc, mul_left_comm]
      exact leo_103 (mul_pos (pow_pos hmp 4) hLp) h'
    · calc m * binary_relation_polynomials ≤ m * (v 2 * L) := mul_le_mul' le_rfl h
        _ = v 2 * (m * L) := by simp only [mul_comm, mul_assoc, mul_left_comm]
        _ = v 2 * E * N := by rw [h_loc_4295, mul_assoc]
  have hpa : a < m * E * N := by
    rw [exists_factorial_unit_bound, hN, ha, div_lt_iff₀ (pow_pos h_lt_359 2)] at hpn
    calc a < e * E * N ^ 2 := hpn
      _ = m * E * N := by rw [h_loc_21093, pow_two]; simp only [mul_comm, mul_assoc, mul_left_comm]
  have hC := thi_105 D v δ hap c hc.ne
  rw [h_loc_5171, h_loc_10182, h_loc_2275, integral_polynomial_data_1, hL, ha] at hC
  have h_le_2239 : v 8 ≤ v 2 := by
    rw [h_loc_9582, pow_succ]
    calc v 2 ^ 2 * v 2 ≤ 1 * v 2 := mul_le_mul' (by rw [← h4]; exact h_loc_11540.le) le_rfl
      _ = v 2 := one_mul _
  have hmM : m * max binary_relation_polynomials (v 8 * max L (a / (m * m))) ≤ v 2 * E * N := by
    rcases max_choice binary_relation_polynomials (v 8 * max L (a / (m * m))) with h | h <;> rw [h]
    · exact h_loc_8925
    · rcases max_choice L (a / (m * m)) with h' | h' <;> rw [h']
      · calc m * (v 8 * L) ≤ m * (v 2 * L) := mul_le_mul' le_rfl (mul_le_mul' h_le_2239 le_rfl)
          _ = v 2 * (m * L) := by simp only [mul_comm, mul_assoc, mul_left_comm]
          _ = v 2 * E * N := by rw [h_loc_4295, mul_assoc]
      · have h'' : m * (v 8 * (a / (m * m))) * m ≤ v 2 * E * N * m :=
          calc m * (v 8 * (a / (m * m))) * m ≤ m * (v 2 * (a / (m * m))) * m :=
                mul_le_mul' (mul_le_mul' le_rfl (mul_le_mul' h_le_2239 le_rfl)) le_rfl
            _ = v 2 * (a / (m * m) * (m * m)) := by simp only [mul_comm, mul_assoc, mul_left_comm]
            _ = v 2 * a := by rw [div_mul_cancel₀ _ (ne_of_gt (mul_pos hmp hmp))]
            _ ≤ v 2 * (m * E * N) := mul_le_mul' le_rfl hpa.le
            _ = v 2 * E * N * m := by simp only [mul_comm, mul_assoc, mul_left_comm]
        exact leo_103 hmp h''
  have polynomial_relation_iff : v (m768693 D δ c 2) ≤ v 2 * m * E * N ^ 2 :=
    calc v (m768693 D δ c 2) ≤ m * m * N * max binary_relation_polynomials (v 8 * max L (a / (m * m))) := hC
      _ = (m * N) * (m * max binary_relation_polynomials (v 8 * max L (a / (m * m)))) := by
        simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ (m * N) * (v 2 * E * N) := mul_le_mul' le_rfl hmM
      _ = v 2 * m * E * N ^ 2 := by rw [pow_two]; simp only [mul_comm, mul_assoc, mul_left_comm]
  have hconv : ∀ x : F, v x ≤ v 2 * m * E * N ^ 2 → v x / N ^ 3 ≤ v 2 * (e * E) := by
    intro x hx
    rw [div_le_iff₀ (pow_pos h_lt_359 3)]
    calc v x ≤ v 2 * m * E * N ^ 2 := hx
      _ = v 2 * (e * E) * N ^ 3 := by
        rw [h_loc_21093, show N ^ 3 = N ^ 2 * N from pow_succ N 2]
        simp only [mul_comm, mul_assoc, mul_left_comm]

  have hD : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
    have h_loc_18705 := congrArg D hc.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h_loc_18705
    have h_loc_20698 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h_loc_20698
    norm_num at h_loc_18705
    linear_combination h_loc_18705
  have local_valuation_transfer_of_variable_family := dif_103 D δ c hc3 hc.eq hD
  generalize hQ : 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
    c 2 ^ 7 * δ (c 2)) = Q at local_valuation_transfer_of_variable_family
  have hrel := (hR K F v δ h2 hap).1 c hc.eq
  rw [hQ, hN] at hrel
  have h_le_4468 : v (c 0 ^ 4 - c 1 ^ 4) ≤ v 2 * N ^ 4 := by
    apply val_191 v _ (c 1 ^ 4) (N ^ 4)
    · rw [map_pow, h_loc_10182]; exact pow_le_pow_left₀ zero_le' h_loc_16460 4
    · have e : (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 1 ^ 4 + 2 * c 1 ^ 4) = loc_100 c := by
        simp only [loc_100]; ring
      rw [e, mul_pow, show (N ^ 4) ^ 2 = N ^ 8 from (pow_mul N 4 2).symm, ← h4]
      exact hbe.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le' h_loc_16460 8))
  have h_le_1393 : v (c 3 ^ 4 - c 2 ^ 4) ≤ v 2 * N ^ 4 := by
    apply val_191 v _ (c 2 ^ 4) (N ^ 4)
    · exact le_of_eq (by rw [map_pow, h_loc_7281])
    · have e : (c 3 ^ 4 - c 2 ^ 4) * (c 3 ^ 4 - c 2 ^ 4 + 2 * c 2 ^ 4) = -loc_100 c := by
        simp only [loc_100]; linear_combination hc.eq
      rw [e, Valuation.map_neg, mul_pow, show (N ^ 4) ^ 2 = N ^ 8 from (pow_mul N 4 2).symm,
        ← h4]
      exact hbe.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le' h_loc_16460 8))
  have h_lt_1240 : v (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ≤ v 2 * N ^ 4 := by
    have e : c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4 =
        (c 0 ^ 4 - c 1 ^ 4) + (c 3 ^ 4 - c 2 ^ 4) := by ring
    rw [e]; exact (Valuation.map_add _ _ _).trans (max_le h_le_4468 h_le_1393)
  have hq : v ((c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2) ≤ v 2 * N ^ 8 := by
    rw [Valuation.map_div, map_pow, div_le_iff₀ polynomial_span_condition_holds]
    calc v (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 ≤ (v 2 * N ^ 4) ^ 2 :=
          pow_le_pow_left₀ zero_le' h_lt_1240 2
      _ = v 2 * N ^ 8 * v 2 := by
          rw [mul_pow, show (N ^ 4) ^ 2 = N ^ 8 from (pow_mul N 4 2).symm, pow_two]
          simp only [mul_comm, mul_assoc, mul_left_comm]
  have h_loc_18077 : v Q ≤ v 2 * N ^ 8 := by
    have e : Q = (Q + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2) -
        (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2 := by ring
    rw [e]; exact (Valuation.map_sub _ _ _).trans (max_le hrel hq)
  have h7 : N ^ 7 * v (m768693 D δ c 3) ≤ N ^ 7 * (v 2 * m * E * N ^ 2) := by
    have h := Valuation.map_sub v (c 3 ^ 7 * m768693 D δ c 2) (exi_101 D c 0 1 * Q)
    rw [← local_valuation_transfer_of_variable_family, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, map_pow,
      h_loc_7281, h_loc_2275, ha] at h
    refine h.trans (max_le (mul_le_mul' le_rfl polynomial_relation_iff) ?_)
    calc a * v Q ≤ (m * E * N) * (v 2 * N ^ 8) := mul_le_mul' hpa.le h_loc_18077
      _ = N ^ 7 * (v 2 * m * E * N ^ 2) := by
        rw [show N ^ 8 = N ^ 7 * N from pow_succ N 7, pow_two]
        simp only [mul_comm, mul_assoc, mul_left_comm]
  have h_loc_24669 : v (m768693 D δ c 3) ≤ v 2 * m * E * N ^ 2 := leo_104 (pow_pos h_lt_359 7) h7
  refine ⟨hB1, by rw [ha, hb]; exact hab, ?_, ?_⟩
  · rw [exi_136, hN]; exact hconv _ polynomial_relation_iff
  · rw [exi_136, hN]; exact hconv _ h_loc_24669

theorem generic_distinguished_value_bound (hR : Bou_100) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F) (h2 : v 2 < 1)
    (hap : WeightedFiberEstimate 2 v δ) (c : Fin 4 → F) (hc : Com_101 D c) (hem : e721402 v c < 1)
    (hpn : exists_factorial_unit_bound D v c < e721402 v c * f670928 D v c)
    (hle_126 : distinguished_value_1 D v δ c ≤ (v 2 * (e721402 v c * f670928 D v c) ^ 2) ^ 2)
    (h_loc_15676 : v 4 * (e721402 v c * f670928 D v c) ^ 2 < o153732 D v c * f670928 D v c)
    (h13 : v (exi_101 D c 1 3) = f670928 D v c * n746359 v c ^ 2) :
    o097893 v c ≤ v 4 * e721402 v c ^ 8 ∧ v (exi_101 D c 2 3) < v (exi_101 D c 0 1) ∧
      exi_136 D v δ c 2 ≤ v 2 * (e721402 v c * f670928 D v c) ∧ exi_136 D v δ c 3 ≤ v 2 * (e721402 v c * f670928 D v c) :=
  weighted_minor_estimate_1 hR K F D v δ h2 hap c hc hem hpn hle_126 h_loc_15676 h13

theorem val_106 {F : Type} [Field F] (v : Valuation F Γ) {x y z A B C : F}
    (h : x * A = y * B + z * C) (hlt : v (z * C) < v (x * A)) (hxy : v x = v y) (hx : x ≠ 0) :
    v B = v A := by
  have e : v (y * B) = v (x * A) := by
    have e1 : y * B = x * A + -(z * C) := by linear_combination -h
    rw [e1, Valuation.map_add_eq_of_lt_left _ (by rwa [Valuation.map_neg])]
  rw [Valuation.map_mul, Valuation.map_mul, ← hxy] at e
  exact mul_left_cancel₀ ((Valuation.ne_zero_iff _).mpr hx) e

theorem val_181 {F : Type} [Field F] (v : Valuation F Γ) {x y z A B C : F} {n : Γ}
    (h : x * A = y * B + z * C) (hx : v x = n) (hy : v y = n) (hz : v z = n) (hn : 0 < n) :
    v A ≤ max (v B) (v C) := by
  have e := congrArg v h
  rw [Valuation.map_mul, hx] at e
  rw [← mul_le_mul_iff_right₀ hn, e, ← max_mul_mul_left]
  calc v (y * B + z * C) ≤ max (v (y * B)) (v (z * C)) := Valuation.map_add _ _ _
    _ = max (n * v B) (n * v C) := by rw [Valuation.map_mul, Valuation.map_mul, hy, hz]

theorem dir_129 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) {T M A B : F} (h : T = A + M + B) (hA : S.wei_121 A < S.wei_121 M)
    (hB : S.wei_121 B < S.wei_121 M) (d : S.Dir) : S.w d T = S.w d M := by
  apply Valuation.map_eq_of_sub_lt
  apply dir_102 S _ d
  rw [show T - M = A + B by rw [h]; ring]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hA hB)

theorem min_122 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) : m768693 D δ (exi_116 c) 2 = m768693 D δ c 0 := by
  unfold m768693 row_100
  congr 1
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp [exi_116, Fin.succAbove, Fin.lt_def]
  ring

theorem min_127 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (c : Fin 4 → F) (B : Γ) (hei_103 : v (exi_101 D c 0 1) ≤ B)
    (h_ne_143 : v (exi_101 D c 0 2) ≤ B) (h_loc_5483 : v (exi_101 D c 0 3) ≤ B) (h12 : v (exi_101 D c 1 2) ≤ B)
    (h13 : v (exi_101 D c 1 3) ≤ B) (h23 : v (exi_101 D c 2 3) ≤ B) (i j : Fin 4) :
    v (exi_101 D c i j) ≤ B := by
  have hsym : ∀ i j, v (exi_101 D c i j) ≤ B → v (exi_101 D c j i) ≤ B := fun i j h => by
    rw [show exi_101 D c j i = -exi_101 D c i j by simp only [exi_101]; ring, Valuation.map_neg]; exact h
  have hdiag : ∀ i, v (exi_101 D c i i) ≤ B := fun i => by simp [exi_101]
  fin_cases i <;> fin_cases j
  all_goals first
    | exact hdiag _
    | exact hei_103 | exact h_ne_143 | exact h_loc_5483 | exact h12 | exact h13 | exact h23
    | exact hsym _ _ hei_103 | exact hsym _ _ h_ne_143 | exact hsym _ _ h_loc_5483
    | exact hsym _ _ h12 | exact hsym _ _ h13 | exact hsym _ _ h23

theorem val_105 {F : Type} [Field F] (v : Valuation F Γ) {x y P Q : F} (hx : x ≠ 0)
    (hyx : v y ≤ v x) (h : v (y ^ 6 * Q) = v (x ^ 6 * P)) : v P ≤ v Q := by
  by_contra hlt
  rw [not_le] at hlt
  have hx0 : 0 < v x := (Valuation.pos_iff _).mpr hx
  rw [Valuation.map_mul, Valuation.map_mul, map_pow, map_pow] at h
  have : v y ^ 6 * v Q < v x ^ 6 * v P :=
    lt_of_le_of_lt (mul_le_mul_left (pow_le_pow_left₀ zero_le' hyx 6) _)
      (mul_lt_mul_of_pos_left hlt (pow_pos hx0 6))
  exact absurd h (ne_of_lt this)

theorem sca_109 {μ t E n N : Γ} (hμ : μ ≤ t * E * N ^ 3)
    (h_loc_15676 : t ^ 2 * E ^ 2 < n * E) (hN : 0 < N) :
    N ^ 7 * μ ^ 2 < E * N ^ 2 * (N ^ 8 * N * (n * N ^ 2)) := by
  calc N ^ 7 * μ ^ 2 ≤ N ^ 7 * (t * E * N ^ 3) ^ 2 :=
        mul_le_mul_right (pow_le_pow_left₀ zero_le' hμ 2) _
    _ = t ^ 2 * E ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    _ < n * E * N ^ 13 := mul_lt_mul_of_pos_right h_loc_15676 (pow_pos hN 13)
    _ = E * N ^ 2 * (N ^ 8 * N * (n * N ^ 2)) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem mus_100 {μ t E n N : Γ} (hμ : μ ≤ t * E * N ^ 3)
    (h_loc_15676 : t ^ 2 * E ^ 2 < n * E) (hN : 0 < N) :
    μ ^ 2 < N * N * (E * N ^ 2) * (n * N ^ 2) := by
  calc μ ^ 2 ≤ (t * E * N ^ 3) ^ 2 := pow_le_pow_left₀ zero_le' hμ 2
    _ = t ^ 2 * E ^ 2 * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    _ < n * E * N ^ 6 := mul_lt_mul_of_pos_right h_loc_15676 (pow_pos hN 6)
    _ = N * N * (E * N ^ 2) * (n * N ^ 2) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem sca_105 {b E n N : Γ} (hlt : b * E < n) (hE : 0 < E) (hN : 0 < N) :
    E * N ^ 2 * (b * N ^ 8 * N * (E * N ^ 2)) < E * N ^ 2 * (N ^ 8 * N * (n * N ^ 2)) := by
  calc E * N ^ 2 * (b * N ^ 8 * N * (E * N ^ 2)) = b * E * (E * N ^ 13) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    _ < n * (E * N ^ 13) := mul_lt_mul_of_pos_right hlt (mul_pos hE (pow_pos hN 13))
    _ = E * N ^ 2 * (N ^ 8 * N * (n * N ^ 2)) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem bal_102 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (c : Fin 4 → F) (hc : Com_101 D c)
    (hem : e721402 S.wei_121 c = 1) (h_loc_3235 : e721402 S.wei_121 (exi_116 c) = 1) (hnb : o097893 S.wei_121 c < 1)
    (hnn : o153732 D S.wei_121 c < f670928 D S.wei_121 c) (hlt : o097893 S.wei_121 c * f670928 D S.wei_121 c < o153732 D S.wei_121 c)
    (hmi : exi_136 D S.wei_121 S.δ0 c 0 ≤ S.wei_121 2 * f670928 D S.wei_121 c ∧ exi_136 D S.wei_121 S.δ0 c 2 ≤ S.wei_121 2 * f670928 D S.wei_121 c)
    (h_loc_15676 : S.wei_121 4 * f670928 D S.wei_121 c ^ 2 < o153732 D S.wei_121 c * f670928 D S.wei_121 c) (d : S.Dir) :
    o153732 D (S.w d) c * f670928 D (S.w d) c ≤ dis_105 D (S.w d) (S.δ d) c := by
  have hn : ∀ v : Valuation F Γ,
      n746359 v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := fun v => sup_103
  have hc0 : c 0 ≠ 0 := hc.ne 0
  have hc1 : c 1 ≠ 0 := hc.ne 1
  have nor_101 : c 2 ≠ 0 := hc.ne 2
  have hc3 : c 3 ≠ 0 := hc.ne 3
  have hneg : ∀ (v : Valuation F Γ) (i j : Fin 4), v (exi_101 D c j i) = v (exi_101 D c i j) := by
    intro v i j
    rw [show exi_101 D c j i = -exi_101 D c i j by simp only [exi_101]; ring, Valuation.map_neg]
  obtain ⟨N, hN⟩ : ∃ N, n746359 S.wei_121 c = N := ⟨_, rfl⟩
  have lie_103 : N ≠ 0 := by
    rw [← hN, hn]
    exact ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff _).mpr hc1)
      (le_trans (le_max_right _ _) (le_max_left _ _)))
  have h_lt_359 : 0 < N := lt_of_le_of_ne zero_le' (Ne.symm lie_103)
  have h_lt_1247 : max (S.wei_121 (c 0)) (S.wei_121 (c 1)) = N := by
    have h := hem
    rw [e721402, hN] at h
    exact (div_eq_one_iff_eq lie_103).mp h
  have h_le_6046 : max (S.wei_121 (c 2)) (S.wei_121 (c 3)) = N := by
    have h := h_loc_3235
    rw [e721402, val_156, hN] at h
    exact (div_eq_one_iff_eq lie_103).mp h
  have hbe : S.wei_121 (loc_100 c) < N ^ 8 := by
    have h := hnb
    rw [o097893, hN] at h
    exact (div_lt_one₀ (pow_pos h_lt_359 8)).mp h
  have h_loc_18397 : c 2 ^ 8 - c 3 ^ 8 = loc_100 c := by
    simp only [loc_100]; linear_combination (-1 : F) * hc.eq
  obtain ⟨h_le_4111, h_le_3777, h_loc_14010⟩ := val_192 S.wei_121 S.small (c 0) (c 1) N hc1 h_lt_1247 hbe
  obtain ⟨h_loc_7281, h_loc_2275, h_loc_1376⟩ :=
    val_192 S.wei_121 S.small (c 2) (c 3) N hc3 h_le_6046 (by rw [h_loc_18397]; exact hbe)
  have h_lt_370 : 0 < S.wei_121 (exi_101 D c 0 1) := (Valuation.pos_iff _).mpr (hc.mat_109 0 1 (by decide))
  obtain ⟨r, -, hr⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D c q.1 q.2))
  have hsup : ∀ i j, S.wei_121 (exi_101 D c i j) ≤ S.wei_121 (exi_101 D c r.1 r.2) := fun i j => by
    rw [← hr]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D c q.1 q.2))
      (Finset.mem_univ (i, j))
  obtain ⟨m, h_arg_5314⟩ : ∃ m, max (S.wei_121 (exi_101 D c 0 1)) (S.wei_121 (exi_101 D c 2 3)) = m := ⟨_, rfl⟩
  have h_le_3423 : S.wei_121 (exi_101 D c 0 1) ≤ m := h_arg_5314 ▸ le_max_left _ _
  have h_le_5930 : S.wei_121 (exi_101 D c 2 3) ≤ m := h_arg_5314 ▸ le_max_right _ _
  have hm : 0 < m := lt_of_lt_of_le h_lt_370 h_le_3423
  have hlo_102 : S.wei_121 (loc_100 c) * S.wei_121 (exi_101 D c r.1 r.2) < m * N ^ 8 := by
    have h := hlt
    rw [o097893, f670928, o153732, hN, hr, h_arg_5314, div_mul_div_comm, div_lt_div_iff₀ (mul_pos (pow_pos h_lt_359 8)
      (pow_pos h_lt_359 2)) (pow_pos h_lt_359 2), ← mul_assoc] at h
    exact lt_of_mul_lt_mul_right h zero_le'
  have t1 : S.wei_121 (loc_100 c * exi_101 D c 1 3) < m * N ^ 8 := by
    rw [Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_mul_right (hsup 1 3) _) hlo_102
  have t2 := val_196 S.wei_121 (c 1) (c 3) (c 2) (exi_101 D c 2 3) N m h_le_3777 h_loc_2275 hc3 h_le_5930 hm h_lt_359 h_loc_1376
  have matrix_submodule_bound_combined := val_196 S.wei_121 (c 3) (c 1) (c 0) (exi_101 D c 0 1) N m h_loc_2275 h_le_3777 hc1 h_le_3423 hm h_lt_359 h_loc_14010
  have local_valuation_transfer_of_variable_family : c 1 * c 3 * (c 3 ^ 6 * exi_101 D c 2 3 - c 1 ^ 6 * exi_101 D c 0 1) =
      loc_100 c * exi_101 D c 1 3 - c 1 * exi_101 D c 2 3 * (c 2 ^ 7 - c 3 ^ 7) +
        c 3 * exi_101 D c 0 1 * (c 0 ^ 7 - c 1 ^ 7) := by
    linear_combination min_123 D c hc.eq
  have hdiff : S.wei_121 (c 3 ^ 6 * exi_101 D c 2 3 - c 1 ^ 6 * exi_101 D c 0 1) < m * N ^ 6 := by
    have h := Valuation.map_add_lt S.wei_121 (Valuation.map_sub_lt S.wei_121 t1 t2) matrix_submodule_bound_combined
    rw [← local_valuation_transfer_of_variable_family, Valuation.map_mul, Valuation.map_mul, h_le_3777, h_loc_2275] at h
    have e : m * N ^ 8 = m * N ^ 6 * (N * N) := by rw [mul_assoc, ← pow_two, ← pow_add]
    rw [e, mul_comm (N * N)] at h
    exact lt_of_mul_lt_mul_right h zero_le'
  have wed_100 : S.wei_121 (exi_101 D c 0 1) = m ∧ S.wei_121 (exi_101 D c 2 3) = m := by
    rcases lt_trichotomy (S.wei_121 (exi_101 D c 0 1)) (S.wei_121 (exi_101 D c 2 3)) with h | h | h
    · exfalso
      have h_loc_18542 : S.wei_121 (exi_101 D c 2 3) = m := by rw [← h_arg_5314, max_eq_right h.le]
      have h_loc_12698 : S.wei_121 (c 1 ^ 6 * exi_101 D c 0 1) < S.wei_121 (c 3 ^ 6 * exi_101 D c 2 3) := by
        rw [Valuation.map_mul, Valuation.map_mul, map_pow, map_pow, h_le_3777, h_loc_2275]
        exact mul_lt_mul_of_pos_left h (pow_pos h_lt_359 6)
      rw [Valuation.map_sub_eq_of_lt_left _ h_loc_12698, Valuation.map_mul, map_pow, h_loc_2275, h_loc_18542,
        mul_comm] at hdiff
      exact lt_irrefl _ hdiff
    · have h_le_8669 : max (S.wei_121 (exi_101 D c 0 1)) (S.wei_121 (exi_101 D c 2 3)) = S.wei_121 (exi_101 D c 0 1) := by
        rw [h, max_self]
      exact ⟨by rw [← h_arg_5314, h_le_8669], by rw [← h, ← h_arg_5314, h_le_8669]⟩
    · exfalso
      have h_loc_22850 : S.wei_121 (exi_101 D c 0 1) = m := by rw [← h_arg_5314, max_eq_left h.le]
      have h_loc_12698 : S.wei_121 (c 3 ^ 6 * exi_101 D c 2 3) < S.wei_121 (c 1 ^ 6 * exi_101 D c 0 1) := by
        rw [Valuation.map_mul, Valuation.map_mul, map_pow, map_pow, h_le_3777, h_loc_2275]
        exact mul_lt_mul_of_pos_left h (pow_pos h_lt_359 6)
      rw [Valuation.map_sub_eq_of_lt_right _ h_loc_12698, Valuation.map_mul, map_pow, h_le_3777, h_loc_22850,
        mul_comm] at hdiff
      exact lt_irrefl _ hdiff
  have hep : S.wei_121 (exi_101 D c r.1 r.2) = f670928 D S.wei_121 c * N ^ 2 := by
    rw [f670928, hN, hr, div_mul_cancel₀ _ (pow_ne_zero 2 lie_103)]
  have h_le_7010 : m = o153732 D S.wei_121 c * N ^ 2 := by
    rw [o153732, hN, h_arg_5314, div_mul_cancel₀ _ (pow_ne_zero 2 lie_103)]
  have h_loc_13651 : S.wei_121 (loc_100 c) = o097893 S.wei_121 c * N ^ 8 := by
    rw [o097893, hN, div_mul_cancel₀ _ (pow_ne_zero 8 lie_103)]
  have h_loc_19757 : m < S.wei_121 (exi_101 D c r.1 r.2) := by
    rw [h_le_7010, hep]; exact mul_lt_mul_of_pos_right hnn (pow_pos h_lt_359 2)
  have h_loc_1940 : 0 < f670928 D S.wei_121 c := lt_of_le_of_lt zero_le' hnn
  have maximal_valuation_difference : c 1 * exi_101 D c 0 3 = c 0 * exi_101 D c 1 3 + c 3 * exi_101 D c 0 1 := by simp only [exi_101]; ring
  have has_prescribed_valuation_weights_1 : c 3 * exi_101 D c 1 2 = c 2 * exi_101 D c 1 3 + c 1 * exi_101 D c 3 2 := by simp only [exi_101]; ring
  have has_prime_valuation_power_bound : c 1 * exi_101 D c 0 2 = c 0 * exi_101 D c 1 2 + c 2 * exi_101 D c 0 1 := by simp only [exi_101]; ring
  have exists_valuation_exponent_multiple : c 0 * exi_101 D c 1 3 = c 1 * exi_101 D c 0 3 + c 3 * exi_101 D c 1 0 := by simp only [exi_101]; ring
  have analytic_extension_condition_48 : c 2 * exi_101 D c 1 3 = c 3 * exi_101 D c 1 2 + c 1 * exi_101 D c 2 3 := by simp only [exi_101]; ring
  have rank_one_analytic_subfield_condition : c 0 * exi_101 D c 1 2 = c 1 * exi_101 D c 0 2 + c 2 * exi_101 D c 1 0 := by simp only [exi_101]; ring
  have h_lt_1017 : S.wei_121 (exi_101 D c 0 3) ≤ max (S.wei_121 (exi_101 D c 1 3)) m := by
    refine le_trans (val_181 S.wei_121 maximal_valuation_difference h_le_3777 h_le_4111 h_loc_2275 h_lt_359) ?_
    exact max_le_max le_rfl h_le_3423
  have ad_mul_vec_eq_zero_2 : S.wei_121 (exi_101 D c 1 2) ≤ max (S.wei_121 (exi_101 D c 1 3)) m := by
    refine le_trans (val_181 S.wei_121 has_prescribed_valuation_weights_1 h_loc_2275 h_loc_7281 h_le_3777 h_lt_359) ?_
    rw [hneg S.wei_121 2 3]
    exact max_le_max le_rfl h_le_5930
  have h_lt_1223 : S.wei_121 (exi_101 D c 0 2) ≤ max (S.wei_121 (exi_101 D c 1 3)) m := by
    refine le_trans (val_181 S.wei_121 has_prime_valuation_power_bound h_le_3777 h_le_4111 h_loc_7281 h_lt_359) ?_
    exact max_le ad_mul_vec_eq_zero_2 (le_trans h_le_3423 (le_max_right _ _))
  have szp_100 := min_127 D S.wei_121 c (max (S.wei_121 (exi_101 D c 1 3)) m)
    (le_trans h_le_3423 (le_max_right _ _)) h_lt_1223 h_lt_1017 ad_mul_vec_eq_zero_2 (le_max_left _ _)
    (le_trans h_le_5930 (le_max_right _ _))
  have h_lt_844 : S.wei_121 (exi_101 D c 1 3) = f670928 D S.wei_121 c * N ^ 2 := by
    rw [← hep]
    refine le_antisymm (hsup 1 3) ?_
    rcases le_max_iff.mp (szp_100 r.1 r.2) with h | h
    · exact h
    · exact absurd (lt_of_le_of_lt h h_loc_19757) (lt_irrefl _)
  rw [hep] at h_loc_19757
  have h_loc_12698 : S.wei_121 (c 1 * exi_101 D c 2 3) < S.wei_121 (c 2 * exi_101 D c 1 3) := by
    rw [Valuation.map_mul, Valuation.map_mul, h_le_3777, h_loc_7281, wed_100.2, h_lt_844]
    exact mul_lt_mul_of_pos_left h_loc_19757 h_lt_359
  have h_loc_14626 : S.wei_121 (exi_101 D c 1 2) = f670928 D S.wei_121 c * N ^ 2 :=
    (val_106 S.wei_121 analytic_extension_condition_48 h_loc_12698 (h_loc_7281.trans h_loc_2275.symm) nor_101).trans h_lt_844
  have h_ne_168 : S.w d (c 0) = S.w d (c 1) :=
    Valuation.map_eq_of_sub_lt _ (dir_102 S (val_142 S.wei_121 _ _ hc1 h_loc_14010) d)
  have h_loc_7721 : S.w d (c 2) = S.w d (c 3) :=
    Valuation.map_eq_of_sub_lt _ (dir_102 S (val_142 S.wei_121 _ _ hc3 h_loc_1376) d)
  have h_lt_299 : S.wei_121 (c 3 * exi_101 D c 1 0) < S.wei_121 (c 0 * exi_101 D c 1 3) := by
    rw [Valuation.map_mul, Valuation.map_mul, h_loc_2275, h_le_4111, hneg S.wei_121 0 1, wed_100.1, h_lt_844]
    exact mul_lt_mul_of_pos_left h_loc_19757 h_lt_359
  have h_loc_8445 : S.wei_121 (c 2 * exi_101 D c 1 0) < S.wei_121 (c 0 * exi_101 D c 1 2) := by
    rw [Valuation.map_mul, Valuation.map_mul, h_loc_7281, h_le_4111, hneg S.wei_121 0 1, wed_100.1, h_loc_14626]
    exact mul_lt_mul_of_pos_left h_loc_19757 h_lt_359
  have h_loc_15621 : S.w d (exi_101 D c 0 3) = S.w d (exi_101 D c 1 3) :=
    val_106 (S.w d) exists_valuation_exponent_multiple (dir_102 S h_lt_299 d) h_ne_168 hc0
  have h_ne_92 : S.w d (exi_101 D c 1 2) = S.w d (exi_101 D c 1 3) :=
    val_106 (S.w d) analytic_extension_condition_48 (dir_102 S h_loc_12698 d) h_loc_7721 nor_101
  have h_ne_139 : S.w d (exi_101 D c 0 2) = S.w d (exi_101 D c 1 2) :=
    val_106 (S.w d) rank_one_analytic_subfield_condition (dir_102 S h_loc_8445 d) h_ne_168 hc0
  have h_loc_9222 : S.w d (exi_101 D c 0 1) < S.w d (exi_101 D c 1 3) :=
    dir_102 S (by rw [wed_100.1, h_lt_844]; exact h_loc_19757) d
  have h_lt_953 : S.w d (exi_101 D c 2 3) < S.w d (exi_101 D c 1 3) :=
    dir_102 S (by rw [wed_100.2, h_lt_844]; exact h_loc_19757) d
  have hlo_157 : (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.w d (exi_101 D c q.1 q.2)) =
      S.w d (exi_101 D c 1 3) := by
    refine le_antisymm (Finset.sup_le fun q _ => ?_)
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (exi_101 D c q.1 q.2))
        (Finset.mem_univ (1, 3)))
    exact min_127 D (S.w d) c _ h_loc_9222.le (h_ne_139.trans h_ne_92).le h_loc_15621.le h_ne_92.le le_rfl
      h_lt_953.le q.1 q.2
  have h_ne_zero_101 : 0 < n746359 (S.w d) c := by
    rw [hn]
    exact lt_of_lt_of_le ((Valuation.pos_iff _).mpr hc1)
      (le_trans (le_max_right _ _) (le_max_left _ _))
  have h_loc_24579 : f670928 D (S.w d) c * n746359 (S.w d) c ^ 2 = S.w d (exi_101 D c 1 3) := by
    rw [f670928, hlo_157, div_mul_cancel₀ _ (pow_ne_zero 2 h_ne_zero_101.ne')]
  have h_loc_23304 : o153732 D (S.w d) c * n746359 (S.w d) c ^ 2 =
      max (S.w d (exi_101 D c 0 1)) (S.w d (exi_101 D c 2 3)) := by
    rw [o153732, div_mul_cancel₀ _ (pow_ne_zero 2 h_ne_zero_101.ne')]
  have h_le_3797 : S.w d (c 3 ^ 6 * exi_101 D c 2 3) = S.w d (c 1 ^ 6 * exi_101 D c 0 1) :=
    Valuation.map_eq_of_sub_lt _ (dir_102 S (by
      rw [Valuation.map_mul, map_pow, h_le_3777, wed_100.1, mul_comm (N ^ 6) m]; exact hdiff) d)
  obtain ⟨φ, hφ⟩ := S.compat d
  have h_loc_21848 : S.wei_121 4 ≤ 1 := by simpa using val_130 S.wei_121 4
  have h_loc_9582 : S.wei_121 8 ≤ S.wei_121 2 := by
    rw [show (8 : F) = 2 * 4 by norm_num, Valuation.map_mul]
    calc S.wei_121 2 * S.wei_121 4 ≤ S.wei_121 2 * 1 := mul_le_mul_right h_loc_21848 _
      _ = S.wei_121 2 := mul_one _
  have h_loc_24055 : ∀ k, exi_136 D S.wei_121 S.δ0 c k ≤ S.wei_121 2 * f670928 D S.wei_121 c →
      S.wei_121 (m768693 D (S.δ d) c k) ≤ S.wei_121 2 * f670928 D S.wei_121 c * N ^ 3 := by
    intro k hk
    rw [exi_136, hN, div_le_iff₀ (pow_pos h_lt_359 3)] at hk
    have hB := cof_100 D S.wei_121 S.δ0 (S.δ d) φ c (fun i => hφ (c i)) k
    rw [hN] at hB
    have e : m768693 D (S.δ d) c k = m768693 D S.δ0 c k + (m768693 D (S.δ d) c k - m768693 D S.δ0 c k) := by ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le hk ?_)
    calc _ ≤ S.wei_121 8 * (f670928 D S.wei_121 c * N ^ 3) := hB
      _ ≤ S.wei_121 2 * (f670928 D S.wei_121 c * N ^ 3) := mul_le_mul_left h_loc_9582 _
      _ = S.wei_121 2 * f670928 D S.wei_121 c * N ^ 3 := (mul_assoc _ _ _).symm
  have h_le_3245 := h_loc_24055 0 hmi.1
  have h_loc_22415 := h_loc_24055 2 hmi.2
  have h4 : S.wei_121 4 = S.wei_121 2 ^ 2 := by rw [← map_pow]; norm_num
  have h_loc_13464 : S.wei_121 2 ^ 2 * f670928 D S.wei_121 c ^ 2 < o153732 D S.wei_121 c * f670928 D S.wei_121 c := by
    rw [← h4]; exact h_loc_15676
  have hlast : S.wei_121 (exi_101 D c 1 3) * (S.wei_121 (loc_100 c) * N * S.wei_121 (exi_101 D c 1 3)) <
      S.wei_121 (exi_101 D c 1 3) * (N ^ 8 * N * m) := by
    rw [h_lt_844, h_loc_13651, h_le_7010]
    exact sca_105 hlt h_loc_1940 h_lt_359
  obtain ⟨Non_101, h_loc_1758⟩ : ∃ Non_101, n746359 (S.w d) c = Non_101 := ⟨_, rfl⟩
  rw [h_loc_1758] at h_ne_zero_101 h_loc_24579 h_loc_23304
  have hlo_125 : ∀ k, val_173 D (S.w d) (S.δ d) (tra_100 k c) ≤ dis_105 D (S.w d) (S.δ d) c := fun k =>
    Finset.le_sup (f := fun k => val_173 D (S.w d) (S.δ d) (tra_100 k c)) (Finset.mem_univ k)
  rcases lt_trichotomy (S.w d (c 1)) (S.w d (c 3)) with h | h | h
  ·
    have size_le_theta_pow : S.w d (c 3) = Non_101 := by
      rw [← h_loc_1758, hn, h_ne_168, h_loc_7721, max_self, max_self, max_eq_right h.le]
    have local_valuation_transfer_of_variable_family : dis_108 D (S.δ d) c * c 2 ^ 14 = c 0 ^ 7 * m768693 D (S.δ d) c 2 ^ 2 +
        exi_101 D c 1 3 * (c 2 ^ 8 * c 3 * exi_101 D c 0 1) + exi_101 D c 1 3 * (loc_100 c * c 0 * exi_101 D c 1 3) := by
      rw [dis_108, div_mul_cancel₀ _ (pow_ne_zero 14 nor_101)]; ring
    have hA : S.wei_121 (c 0 ^ 7 * m768693 D (S.δ d) c 2 ^ 2) <
        S.wei_121 (exi_101 D c 1 3 * (c 2 ^ 8 * c 3 * exi_101 D c 0 1)) := by
      simp only [Valuation.map_mul, map_pow]
      rw [h_le_4111, h_loc_7281, h_loc_2275, h_lt_844, wed_100.1, h_le_7010]
      exact sca_109 h_loc_22415 h_loc_13464 h_lt_359
    have hB : S.wei_121 (exi_101 D c 1 3 * (loc_100 c * c 0 * exi_101 D c 1 3)) <
        S.wei_121 (exi_101 D c 1 3 * (c 2 ^ 8 * c 3 * exi_101 D c 0 1)) := by
      simp only [Valuation.map_mul, map_pow]
      rw [h_le_4111, h_loc_7281, h_loc_2275, wed_100.1]
      exact hlast
    have hT := dir_129 S local_valuation_transfer_of_variable_family hA hB d
    have h_loc_7251 : S.w d (exi_101 D c 2 3) ≤ S.w d (exi_101 D c 0 1) :=
      val_105 (S.w d) hc3 h.le h_le_3797.symm
    have h_loc_6260 : val_173 D (S.w d) (S.δ d) (tra_100 0 c) = Non_101 * S.w d (dis_108 D (S.δ d) c) := by
      have hk : tra_100 0 c = c := rfl
      have h_loc_23187 : ¬ S.w d (c 0) = n746359 (S.w d) c := by
        rw [h_loc_1758, ← size_le_theta_pow, h_ne_168]; exact ne_of_lt h
      have h2' : S.w d (c 2) = n746359 (S.w d) c := by rw [h_loc_1758, ← size_le_theta_pow, h_loc_7721]
      rw [hk, val_173, if_neg h_loc_23187, if_pos h2', h_loc_1758]
    refine le_trans ?_ (hlo_125 0)
    rw [h_loc_6260, ← mul_le_mul_iff_left₀ (pow_pos h_ne_zero_101 13)]
    calc o153732 D (S.w d) c * f670928 D (S.w d) c * Non_101 ^ 13
        = (o153732 D (S.w d) c * Non_101 ^ 2) * (f670928 D (S.w d) c * Non_101 ^ 2) * Non_101 ^ 9 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = max (S.w d (exi_101 D c 0 1)) (S.w d (exi_101 D c 2 3)) * S.w d (exi_101 D c 1 3) * Non_101 ^ 9 := by
          rw [h_loc_23304, h_loc_24579]
      _ ≤ S.w d (exi_101 D c 0 1) * S.w d (exi_101 D c 1 3) * Non_101 ^ 9 :=
          mul_le_mul_left (mul_le_mul_left (max_le le_rfl h_loc_7251) _) _
      _ = S.w d (exi_101 D c 1 3 * (c 2 ^ 8 * c 3 * exi_101 D c 0 1)) := by
          simp only [Valuation.map_mul, map_pow]
          rw [h_loc_7721, size_le_theta_pow]
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = S.w d (dis_108 D (S.δ d) c * c 2 ^ 14) := hT.symm
      _ = Non_101 * S.w d (dis_108 D (S.δ d) c) * Non_101 ^ 13 := by
          simp only [Valuation.map_mul, map_pow]
          rw [h_loc_7721, size_le_theta_pow]
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  ·
    have hN1 : S.w d (c 1) = Non_101 := by
      rw [← h_loc_1758, hn, h_ne_168, h_loc_7721, max_self, max_self, h, max_self]
    have local_valuation_transfer_of_variable_family : gro_100 D (S.δ d) c * c 0 ^ 7 = m768693 D (S.δ d) c 0 ^ 2 +
        c 1 * c 2 * exi_101 D c 1 3 * exi_101 D c 2 3 + 0 := by
      rw [gro_100, div_mul_cancel₀ _ (pow_ne_zero 7 hc0)]; ring
    have hA : S.wei_121 (m768693 D (S.δ d) c 0 ^ 2) < S.wei_121 (c 1 * c 2 * exi_101 D c 1 3 * exi_101 D c 2 3) := by
      simp only [Valuation.map_mul, map_pow]
      rw [h_le_3777, h_loc_7281, h_lt_844, wed_100.2, h_le_7010]
      exact mus_100 h_le_3245 h_loc_13464 h_lt_359
    have hB : S.wei_121 (0 : F) < S.wei_121 (c 1 * c 2 * exi_101 D c 1 3 * exi_101 D c 2 3) := by
      rw [Valuation.map_zero]; exact lt_of_le_of_lt zero_le' hA
    have hT := dir_129 S local_valuation_transfer_of_variable_family hA hB d
    have h_loc_7251 : S.w d (exi_101 D c 0 1) ≤ S.w d (exi_101 D c 2 3) :=
      val_105 (S.w d) hc1 h.ge h_le_3797
    have h_loc_6260 : val_173 D (S.w d) (S.δ d) (tra_100 0 c) = Non_101 * S.w d (gro_100 D (S.δ d) c) := by
      have hk : tra_100 0 c = c := rfl
      have h_loc_23187 : S.w d (c 0) = n746359 (S.w d) c := by rw [h_loc_1758, ← hN1, h_ne_168]
      rw [hk, val_173, if_pos h_loc_23187, h_loc_1758]
    refine le_trans ?_ (hlo_125 0)
    rw [h_loc_6260, ← mul_le_mul_iff_left₀ (pow_pos h_ne_zero_101 6)]
    calc o153732 D (S.w d) c * f670928 D (S.w d) c * Non_101 ^ 6
        = (o153732 D (S.w d) c * Non_101 ^ 2) * (f670928 D (S.w d) c * Non_101 ^ 2) * Non_101 ^ 2 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = max (S.w d (exi_101 D c 0 1)) (S.w d (exi_101 D c 2 3)) * S.w d (exi_101 D c 1 3) * Non_101 ^ 2 := by
          rw [h_loc_23304, h_loc_24579]
      _ ≤ S.w d (exi_101 D c 2 3) * S.w d (exi_101 D c 1 3) * Non_101 ^ 2 :=
          mul_le_mul_left (mul_le_mul_left (max_le h_loc_7251 le_rfl) _) _
      _ = S.w d (c 1 * c 2 * exi_101 D c 1 3 * exi_101 D c 2 3) := by
          simp only [Valuation.map_mul]
          rw [h_loc_7721, ← h, hN1]
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = S.w d (gro_100 D (S.δ d) c * c 0 ^ 7) := hT.symm
      _ = Non_101 * S.w d (gro_100 D (S.δ d) c) * Non_101 ^ 6 := by
          simp only [Valuation.map_mul, map_pow]
          rw [h_ne_168, hN1]
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  ·
    have hN1 : S.w d (c 1) = Non_101 := by
      rw [← h_loc_1758, hn, h_ne_168, h_loc_7721, max_self, max_self, max_eq_left h.le]
    have local_valuation_transfer_of_variable_family : dis_108 D (S.δ d) (exi_116 c) * c 0 ^ 14 = c 2 ^ 7 * m768693 D (S.δ d) c 0 ^ 2 +
        exi_101 D c 3 1 * (c 0 ^ 8 * c 1 * exi_101 D c 2 3) + exi_101 D c 3 1 * (loc_100 c * c 2 * exi_101 D c 3 1) := by
      have e : dis_108 D (S.δ d) (exi_116 c) = (c 2 ^ 7 * m768693 D (S.δ d) c 0 ^ 2 + exi_101 D c 3 1 *
          (c 0 ^ 8 * c 1 * exi_101 D c 2 3 + loc_100 c * c 2 * exi_101 D c 3 1)) / c 0 ^ 14 := by
        rw [dis_108, min_122, ← h_loc_18397]; rfl
      rw [e, div_mul_cancel₀ _ (pow_ne_zero 14 hc0)]; ring
    have hA : S.wei_121 (c 2 ^ 7 * m768693 D (S.δ d) c 0 ^ 2) <
        S.wei_121 (exi_101 D c 3 1 * (c 0 ^ 8 * c 1 * exi_101 D c 2 3)) := by
      simp only [Valuation.map_mul, map_pow]
      rw [hneg S.wei_121 1 3, h_le_4111, h_le_3777, h_loc_7281, h_lt_844, wed_100.2, h_le_7010]
      exact sca_109 h_le_3245 h_loc_13464 h_lt_359
    have hB : S.wei_121 (exi_101 D c 3 1 * (loc_100 c * c 2 * exi_101 D c 3 1)) <
        S.wei_121 (exi_101 D c 3 1 * (c 0 ^ 8 * c 1 * exi_101 D c 2 3)) := by
      simp only [Valuation.map_mul, map_pow]
      rw [hneg S.wei_121 1 3, h_le_4111, h_le_3777, h_loc_7281, wed_100.2]
      exact hlast
    have hT := dir_129 S local_valuation_transfer_of_variable_family hA hB d
    have h_loc_7251 : S.w d (exi_101 D c 0 1) ≤ S.w d (exi_101 D c 2 3) :=
      val_105 (S.w d) hc1 h.le h_le_3797
    have h_loc_6260 : val_173 D (S.w d) (S.δ d) (tra_100 2 c) = Non_101 * S.w d (dis_108 D (S.δ d) (exi_116 c)) := by
      have hk : tra_100 2 c = exi_116 c := rfl
      have h_loc_23187 : ¬ S.w d (exi_116 c 0) = n746359 (S.w d) (exi_116 c) := by
        rw [val_156, h_loc_1758, ← hN1]
        show ¬ S.w d (c 2) = S.w d (c 1)
        rw [h_loc_7721]; exact ne_of_lt h
      have h2' : S.w d (exi_116 c 2) = n746359 (S.w d) (exi_116 c) := by
        rw [val_156, h_loc_1758, ← hN1]
        exact h_ne_168
      rw [hk, val_173, if_neg h_loc_23187, if_pos h2', val_156, h_loc_1758]
    refine le_trans ?_ (hlo_125 2)
    rw [h_loc_6260, ← mul_le_mul_iff_left₀ (pow_pos h_ne_zero_101 13)]
    calc o153732 D (S.w d) c * f670928 D (S.w d) c * Non_101 ^ 13
        = (o153732 D (S.w d) c * Non_101 ^ 2) * (f670928 D (S.w d) c * Non_101 ^ 2) * Non_101 ^ 9 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = max (S.w d (exi_101 D c 0 1)) (S.w d (exi_101 D c 2 3)) * S.w d (exi_101 D c 1 3) * Non_101 ^ 9 := by
          rw [h_loc_23304, h_loc_24579]
      _ ≤ S.w d (exi_101 D c 2 3) * S.w d (exi_101 D c 1 3) * Non_101 ^ 9 :=
          mul_le_mul_left (mul_le_mul_left (max_le h_loc_7251 le_rfl) _) _
      _ = S.w d (exi_101 D c 3 1 * (c 0 ^ 8 * c 1 * exi_101 D c 2 3)) := by
          simp only [Valuation.map_mul, map_pow]
          rw [hneg (S.w d) 1 3, h_ne_168, hN1]
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = S.w d (dis_108 D (S.δ d) (exi_116 c) * c 0 ^ 14) := hT.symm
      _ = Non_101 * S.w d (dis_108 D (S.δ d) (exi_116 c)) * Non_101 ^ 13 := by
          simp only [Valuation.map_mul, map_pow]
          rw [h_ne_168, hN1]
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem wro_103 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) :
    c 3 * (exi_101 D c 0 3 - exi_101 D c 0 2) = c 0 * exi_101 D c 2 3 - (c 2 - c 3) * exi_101 D c 0 3 ∧
      c 3 * (exi_101 D c 1 2 - exi_101 D c 1 3) = (c 2 - c 3) * exi_101 D c 1 3 - c 1 * exi_101 D c 2 3 := by
  constructor <;> simp only [exi_101] <;> ring

theorem mul_105 {x y N M : Γ} (hx : x < N) (hy : y ≤ M) (hM : 0 < M) :
    x * y < N * M :=
  lt_of_le_of_lt (mul_le_mul' le_rfl hy) (mul_lt_mul_of_pos_right hx hM)

theorem sma_103 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (c : Fin 4 → F) (N M : Γ) (h3 : v (c 3) = N) (h0 : v (c 0) < N)
    (h1 : v (c 1) < N) (h23 : v (c 2 - c 3) < N) (hM : ∀ i j, v (exi_101 D c i j) ≤ M)
    (hei_103 : v (exi_101 D c 0 1) < M) (h_loc_6044 : v (exi_101 D c 2 3) < M) (i j : Fin 4)
    (hij : v (exi_101 D c i j) = M) : v (exi_101 D c 0 2) = M ∨ v (exi_101 D c 1 3) = M := by
  have hMp : 0 < M := lt_of_le_of_lt zero_le' hei_103
  have hsym : ∀ i j, v (exi_101 D c j i) = v (exi_101 D c i j) := fun i j => by
    rw [show exi_101 D c j i = -exi_101 D c i j by simp only [exi_101]; ring, Valuation.map_neg]
  have hdiag : ∀ i, exi_101 D c i i = 0 := fun i => by simp only [exi_101]; ring
  obtain ⟨r1, r2⟩ := wro_103 D c
  have hlt : ∀ x y : F, v (c 3 * (x - y)) < N * M → v (x - y) < M := fun x y h => by
    rw [Valuation.map_mul, h3] at h; exact lt_of_mul_lt_mul_left h zero_le'
  have h_loc_24590 : v (exi_101 D c 0 3 - exi_101 D c 0 2) < M := hlt _ _ (by
    rw [r1]
    exact Valuation.map_sub_lt _
      (by rw [Valuation.map_mul]; exact mul_105 h0 h_loc_6044.le hMp)
      (by rw [Valuation.map_mul]; exact mul_105 h23 (hM 0 3) hMp))
  have h_loc_20796 : v (exi_101 D c 1 2 - exi_101 D c 1 3) < M := hlt _ _ (by
    rw [r2]
    exact Valuation.map_sub_lt _
      (by rw [Valuation.map_mul]; exact mul_105 h23 (hM 1 3) hMp)
      (by rw [Valuation.map_mul]; exact mul_105 h1 h_loc_6044.le hMp))
  have hlo_114 : v (exi_101 D c 0 3) = M → v (exi_101 D c 0 2) = M := fun h => by
    rw [← h]; exact Valuation.map_eq_of_sub_lt _ (by rw [Valuation.map_sub_swap, h]; exact h_loc_24590)
  have hle_128 : v (exi_101 D c 1 2) = M → v (exi_101 D c 1 3) = M := fun h => by
    rw [← h]; exact Valuation.map_eq_of_sub_lt _ (by rw [Valuation.map_sub_swap, h]; exact h_loc_20796)
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij
  all_goals first
    | exact Or.inl hij | exact Or.inr hij
    | exact Or.inl (by rw [← hsym]; exact hij) | exact Or.inr (by rw [← hsym]; exact hij)
    | exact Or.inl (hlo_114 hij) | exact Or.inr (hle_128 hij)
    | exact Or.inl (hlo_114 (by rw [← hsym]; exact hij))
    | exact Or.inr (hle_128 (by rw [← hsym]; exact hij))
    | (exfalso; rw [hdiag, map_zero] at hij; exact absurd hij (ne_of_lt hMp))
    | (exfalso; exact absurd hij (ne_of_lt hei_103)) | (exfalso; exact absurd hij (ne_of_lt h_loc_6044))
    | (exfalso; rw [hsym] at hij; exact absurd hij (ne_of_lt hei_103))
    | (exfalso; rw [hsym] at hij; exact absurd hij (ne_of_lt h_loc_6044))

theorem wei_125 {t e E n : Γ} (ht : t ≤ 1) (he : e ≤ 1)
    (h_loc_15676 : t ^ 2 * (e * E) ^ 2 < n * E) : e ^ 7 * max (t * (e * E)) (t ^ 3 * E) ^ 2 < E * n := by
  rw [mul_comm E n]
  refine lt_of_le_of_lt ?_ h_loc_15676
  rcases le_total (t * (e * E)) (t ^ 3 * E) with h | h
  · rw [max_eq_right h]
    have e1 : e ^ 7 * (t ^ 3 * E) ^ 2 = (e ^ 5 * t ^ 4) * (t ^ 2 * (e * E) ^ 2) := by
      simp only [mul_pow, ← pow_mul]
      rw [show e ^ 7 = e ^ 5 * e ^ 2 by rw [← pow_add],
        show t ^ (3 * 2) = t ^ 4 * t ^ 2 by rw [← pow_add]]
      simp only [mul_comm, mul_left_comm, mul_assoc]
    rw [e1]
    exact mul_le_of_le_one_left zero_le' (mul_le_one' (pow_le_one' he 5) (pow_le_one' ht 4))
  · rw [max_eq_left h, mul_pow, ← mul_assoc, mul_comm (e ^ 7)]
    rw [show t ^ 2 * e ^ 7 * (e * E) ^ 2 = e ^ 7 * (t ^ 2 * (e * E) ^ 2) by
      simp only [mul_comm, mul_left_comm, mul_assoc]]
    exact mul_le_of_le_one_left zero_le' (pow_le_one' he 7)

theorem eig_108 {t e E n : Γ} (he : e ≤ 1) (h_loc_15676 : t ^ 2 * (e * E) ^ 2 < n * E) :
    t ^ 2 * e ^ 8 * E < n := by
  have h1 : t ^ 2 * e ^ 2 * E < n := by
    have e1 : t ^ 2 * (e * E) ^ 2 = t ^ 2 * e ^ 2 * E * E := by
      rw [mul_pow, sq E]; simp only [mul_comm, mul_left_comm, mul_assoc]
    rw [e1] at h_loc_15676
    exact lt_of_mul_lt_mul_right h_loc_15676 zero_le'
  refine lt_of_le_of_lt ?_ h1
  refine mul_le_mul' (mul_le_mul' le_rfl ?_) le_rfl
  exact pow_le_pow_right_of_le_one' he (by norm_num)

theorem sma_101 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (δ : F → F) (c : Fin 4 → F) (d : S.Dir) (N e E n : Γ) (hN : 0 < N)
    (hE : 0 < E) (he : e ≤ 1) (h0 : S.wei_121 (c 0) ≤ e * N) (h2 : S.wei_121 (c 2) = N)
    (h3 : S.wei_121 (c 3) = N)
    (hmi : S.wei_121 (m768693 D δ c 2) ≤ max (S.wei_121 2 * (e * E)) (S.wei_121 2 ^ 3 * E) * N ^ 3)
    (hP : S.wei_121 (exi_101 D c 1 3) = E * N ^ 2) (hQ : S.wei_121 (exi_101 D c 0 1) = n * N ^ 2)
    (hB : S.wei_121 (loc_100 c) ≤ S.wei_121 2 ^ 2 * e ^ 8 * N ^ 8)
    (h_loc_15676 : S.wei_121 2 ^ 2 * (e * E) ^ 2 < n * E) :
    S.w d (dis_108 D δ c) =
      S.w d (exi_101 D c 1 3 * (c 2 ^ 8 * c 3 * exi_101 D c 0 1)) / S.w d (c 2) ^ 14 := by
  have ht : S.wei_121 2 ≤ 1 := S.small.le
  have hnum : dis_108 D δ c = (c 0 ^ 7 * m768693 D δ c 2 ^ 2 + (exi_101 D c 1 3 * (c 2 ^ 8 * c 3 * exi_101 D c 0 1) +
      exi_101 D c 1 3 * (loc_100 c * c 0 * exi_101 D c 1 3))) / c 2 ^ 14 := by
    simp only [dis_108]; ring
  have hY : S.wei_121 (exi_101 D c 1 3 * (c 2 ^ 8 * c 3 * exi_101 D c 0 1)) = E * N ^ 2 * (N ^ 11 * n) := by
    simp only [Valuation.map_mul, map_pow, hP, h2, h3, hQ]
    rw [show N ^ 11 = N ^ 8 * N * N ^ 2 by rw [← pow_succ, ← pow_add]]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have h_loc_13491 : 0 < E * N ^ 2 := mul_pos hE (pow_pos hN 2)
  have hX : S.wei_121 (c 0 ^ 7 * m768693 D δ c 2 ^ 2) <
      S.wei_121 (exi_101 D c 1 3 * (c 2 ^ 8 * c 3 * exi_101 D c 0 1)) := by
    rw [hY, Valuation.map_mul, map_pow, map_pow]
    have e1 : (e * N) ^ 7 * (max (S.wei_121 2 * (e * E)) (S.wei_121 2 ^ 3 * E) * N ^ 3) ^ 2 =
        e ^ 7 * max (S.wei_121 2 * (e * E)) (S.wei_121 2 ^ 3 * E) ^ 2 * N ^ 13 := by
      rw [mul_pow, mul_pow, ← pow_mul, show N ^ 13 = N ^ 7 * N ^ (3 * 2) by rw [← pow_add]]
      simp only [mul_comm, mul_left_comm, mul_assoc]
    have e2 : E * N ^ 2 * (N ^ 11 * n) = E * n * N ^ 13 := by
      rw [show N ^ 13 = N ^ 2 * N ^ 11 by rw [← pow_add]]
      simp only [mul_comm, mul_left_comm, mul_assoc]
    calc S.wei_121 (c 0) ^ 7 * S.wei_121 (m768693 D δ c 2) ^ 2
        ≤ (e * N) ^ 7 * (max (S.wei_121 2 * (e * E)) (S.wei_121 2 ^ 3 * E) * N ^ 3) ^ 2 :=
          mul_le_mul' (pow_le_pow_left₀ zero_le' h0 7) (pow_le_pow_left₀ zero_le' hmi 2)
      _ < E * N ^ 2 * (N ^ 11 * n) := by
          rw [e1, e2]
          exact mul_lt_mul_of_pos_right (wei_125 ht he h_loc_15676) (pow_pos hN 13)
  have int_109 : S.wei_121 (exi_101 D c 1 3 * (loc_100 c * c 0 * exi_101 D c 1 3)) <
      S.wei_121 (exi_101 D c 1 3 * (c 2 ^ 8 * c 3 * exi_101 D c 0 1)) := by
    rw [hY, Valuation.map_mul, hP]
    refine mul_lt_mul_of_pos_left ?_ h_loc_13491
    rw [Valuation.map_mul, Valuation.map_mul, hP]
    have hx0 : S.wei_121 (c 0) ≤ N := le_trans h0 (mul_le_of_le_one_left zero_le' he)
    calc S.wei_121 (loc_100 c) * S.wei_121 (c 0) * (E * N ^ 2) ≤ S.wei_121 (loc_100 c) * (N * (E * N ^ 2)) := by
          rw [mul_assoc]; exact mul_le_mul' le_rfl (mul_le_mul' hx0 le_rfl)
      _ ≤ S.wei_121 2 ^ 2 * e ^ 8 * N ^ 8 * (N * (E * N ^ 2)) :=
          mul_le_mul' hB le_rfl
      _ = S.wei_121 2 ^ 2 * e ^ 8 * E * N ^ 11 := by
          rw [show N ^ 11 = N ^ 8 * N * N ^ 2 by rw [← pow_succ, ← pow_add]]
          simp only [mul_comm, mul_left_comm, mul_assoc]
      _ < N ^ 11 * n := by
          rw [mul_comm (N ^ 11)]
          exact mul_lt_mul_of_pos_right (eig_108 he h_loc_15676) (pow_pos hN 11)
  have h_mem_1673 := dir_102 S hX d
  have h_diff_52 := dir_102 S int_109 d
  have h_loc_1991 := Valuation.map_add_eq_of_lt_left (S.w d) h_diff_52
  rw [hnum, Valuation.map_div, map_pow, Valuation.map_add_eq_of_lt_right _ (by rw [h_loc_1991]; exact h_mem_1673),
    h_loc_1991]

theorem min_109 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : m768693 D δ (tra_100 1 c) 2 = -m768693 D δ c 3 := by
  simp [m768693, row_100, Matrix.det_fin_three, tra_100, Fin.succAbove]
  ring

theorem dir_118 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (c : Fin 4 → F) (hc : Com_101 D c) (k : Fin 4) (d : S.Dir) (x : Γ)
    (h : exi_136 D S.wei_121 S.δ0 c k ≤ S.wei_121 2 * x) :
    S.wei_121 (m768693 D (S.δ d) c k) ≤
      max (S.wei_121 2 * x) (S.wei_121 2 ^ 3 * f670928 D S.wei_121 c) * n746359 S.wei_121 c ^ 3 := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have hB := cof_100 D S.wei_121 S.δ0 (S.δ d) φ c (fun i => hφ (c i)) k
  have hN : 0 < n746359 S.wei_121 c := lt_of_lt_of_le ((Valuation.pos_iff _).mpr (hc.ne 0))
    (Finset.le_sup (f := fun i => S.wei_121 (c i)) (Finset.mem_univ 0))
  have h_loc_9582 : S.wei_121 8 = S.wei_121 2 ^ 3 := by rw [← map_pow]; norm_num
  have h0 : S.wei_121 (m768693 D S.δ0 c k) ≤ S.wei_121 2 * x * n746359 S.wei_121 c ^ 3 := by
    rw [exi_136, div_le_iff₀ (pow_pos hN 3)] at h; exact h
  rw [h_loc_9582, ← mul_assoc] at hB
  have e : m768693 D (S.δ d) c k = m768693 D S.δ0 c k + (m768693 D (S.δ d) c k - m768693 D S.δ0 c k) := by ring
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · exact le_trans h0 (mul_le_mul' (le_max_left _ _) le_rfl)
  · exact le_trans hB (mul_le_mul' (le_max_right _ _) le_rfl)

theorem normalized_product_eq (N M p : Γ) (hN : N ≠ 0) :
    p / N ^ 2 * (M / N ^ 2) = N * (M * (N ^ 8 * N * p) / N ^ 14) := by
  rw [div_mul_div_comm, mul_div_assoc', div_eq_div_iff (mul_ne_zero (pow_ne_zero _ hN)
    (pow_ne_zero _ hN)) (pow_ne_zero _ hN)]
  rw [show N ^ 14 = N * (N ^ 8 * N) * (N ^ 2 * N ^ 2) by
    rw [← pow_succ, ← pow_succ', ← pow_add, ← pow_add]]
  simp only [mul_comm, mul_left_comm, mul_assoc]

theorem sma_109 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (c : Fin 4 → F) (hc : Com_101 D c)
    (hem : e721402 S.wei_121 c < 1) (hpn : exists_factorial_unit_bound D S.wei_121 c < e721402 S.wei_121 c * f670928 D S.wei_121 c)
    (hnb : o097893 S.wei_121 c ≤ S.wei_121 4 * e721402 S.wei_121 c ^ 8) (h23 : S.wei_121 (exi_101 D c 2 3) < S.wei_121 (exi_101 D c 0 1))
    (hmi : exi_136 D S.wei_121 S.δ0 c 2 ≤ S.wei_121 2 * (e721402 S.wei_121 c * f670928 D S.wei_121 c) ∧
      exi_136 D S.wei_121 S.δ0 c 3 ≤ S.wei_121 2 * (e721402 S.wei_121 c * f670928 D S.wei_121 c))
    (h_loc_15676 : S.wei_121 4 * (e721402 S.wei_121 c * f670928 D S.wei_121 c) ^ 2 < o153732 D S.wei_121 c * f670928 D S.wei_121 c) (d : S.Dir) :
    o153732 D (S.w d) c * f670928 D (S.w d) c ≤ dis_105 D (S.w d) (S.δ d) c := by
  have h_loc_17438 := hc.ne 3
  obtain ⟨h3, hlo_173⟩ := las_103 S c hc hem
  obtain ⟨N, hN⟩ : ∃ N, n746359 S.wei_121 c = N := ⟨_, rfl⟩
  have lie_103 : N ≠ 0 := by rw [← hN, ← h3]; exact (Valuation.ne_zero_iff _).mpr h_loc_17438
  have h_lt_359 : 0 < N := lt_of_le_of_ne zero_le' (Ne.symm lie_103)
  rw [hN] at h3
  obtain ⟨e, he⟩ : ∃ e, e721402 S.wei_121 c = e := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, f670928 D S.wei_121 c = E := ⟨_, rfl⟩
  have h_loc_7427 : max (S.wei_121 (c 0)) (S.wei_121 (c 1)) = e * N := by
    rw [← he, e721402, hN, div_mul_cancel₀ _ lie_103]
  rw [he, hE] at hpn hmi h_loc_15676
  rw [he] at hnb hem
  have h0 : S.wei_121 (c 0) ≤ e * N := h_loc_7427 ▸ le_max_left _ _
  have h1 : S.wei_121 (c 1) ≤ e * N := h_loc_7427 ▸ le_max_right _ _
  have heN : e * N < N := mul_lt_of_lt_one_left h_lt_359 hem
  have h_loc_18397 : c 2 ^ 8 - c 3 ^ 8 = loc_100 c := by simp only [loc_100]; linear_combination (-1 : F) * hc.eq
  have h4 : S.wei_121 4 = S.wei_121 2 ^ 2 := by rw [← map_pow]; norm_num
  have hB : S.wei_121 (loc_100 c) ≤ S.wei_121 2 ^ 2 * e ^ 8 * N ^ 8 := by
    rw [o097893, hN, div_le_iff₀ (pow_pos h_lt_359 8), h4] at hnb; exact hnb
  have hB1 : S.wei_121 (loc_100 c) < N ^ 8 := lt_of_le_of_lt hB (mul_lt_of_lt_one_left (pow_pos h_lt_359 8)
      (lt_of_le_of_lt (mul_le_of_le_one_right zero_le' (pow_le_one' hem.le 8))
        (pow_lt_one₀ zero_le' S.small (by norm_num))))
  have h_loc_10168 : S.wei_121 (c 2) ≤ N := by
    rw [← hN]; exact Finset.le_sup (f := fun i => S.wei_121 (c i)) (Finset.mem_univ 2)
  obtain ⟨h2, -, h_loc_1376⟩ := val_192 S.wei_121 S.small (c 2) (c 3) N h_loc_17438
    (by rw [h3, max_eq_right h_loc_10168]) (by rw [h_loc_18397]; exact hB1)
  have hsub : S.wei_121 (c 2 - c 3) < S.wei_121 (c 3) := val_142 S.wei_121 _ _ h_loc_17438 h_loc_1376
  obtain ⟨r, -, hr⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D c q.1 q.2))
  have first_period_eq : S.wei_121 (exi_101 D c r.1 r.2) = E * N ^ 2 := by
    rw [← hE, f670928, hr, hN, div_mul_cancel₀ _ (pow_ne_zero 2 lie_103)]
  have hle_111 : ∀ i j, S.wei_121 (exi_101 D c i j) ≤ E * N ^ 2 := fun i j => by
    rw [← first_period_eq]
    exact (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D c q.1 q.2))
      (Finset.mem_univ (i, j))).trans_eq hr
  obtain ⟨n, hn⟩ : ∃ n, exists_factorial_unit_bound D S.wei_121 c = n := ⟨_, rfl⟩
  have hQ : S.wei_121 (exi_101 D c 0 1) = n * N ^ 2 := by
    rw [← hn, exists_factorial_unit_bound, hN, div_mul_cancel₀ _ (pow_ne_zero 2 lie_103)]
  have hnn : o153732 D S.wei_121 c = n := by rw [o153732, max_eq_left h23.le, ← hn, exists_factorial_unit_bound]
  rw [hnn, h4] at h_loc_15676
  rw [hn] at hpn
  have h_loc_16582 : 0 < E := by
    have hpos := lt_of_lt_of_le ((Valuation.pos_iff _).mpr (hc.mat_109 0 1 (by decide))) (hle_111 0 1)
    refine lt_of_le_of_ne zero_le' fun h => ?_
    rw [← h, zero_mul] at hpos
    exact lt_irrefl _ hpos
  have h_lt_370 : S.wei_121 (exi_101 D c 0 1) < S.wei_121 (exi_101 D c r.1 r.2) := by
    rw [hQ, first_period_eq]
    exact mul_lt_mul_of_pos_right (lt_of_lt_of_le hpn (mul_le_of_le_one_left zero_le' hem.le))
      (pow_pos h_lt_359 2)
  have has_matrix_derivative_at_ratio : S.w d (c 0) < n746359 (S.w d) c := by
    rw [← hlo_173 d]; exact dir_102 S (by rw [h3]; exact lt_of_le_of_lt h0 heN) d
  have exists_normalized_moment_derivative : S.w d (c 1) < n746359 (S.w d) c := by
    rw [← hlo_173 d]; exact dir_102 S (by rw [h3]; exact lt_of_le_of_lt h1 heN) d
  have has_deriv_at_linear_mul_difference : S.w d (c 2) = n746359 (S.w d) c := by
    rw [← hlo_173 d]; exact Valuation.map_eq_of_sub_lt _ (dir_102 S hsub d)
  have h_mem_1239 : S.w d (c 2 - c 3) < n746359 (S.w d) c := by rw [← hlo_173 d]; exact dir_102 S hsub d
  obtain ⟨pow_100, -, hrd⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.w d (exi_101 D c q.1 q.2))
  have hlo_157 : ∀ i j, S.w d (exi_101 D c i j) ≤ S.w d (exi_101 D c pow_100.1 pow_100.2) := fun i j =>
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (exi_101 D c q.1 q.2))
      (Finset.mem_univ (i, j))).trans_eq hrd
  have h_ne_168 : S.w d (exi_101 D c 0 1) < S.w d (exi_101 D c pow_100.1 pow_100.2) :=
    lt_of_lt_of_le (dir_102 S h_lt_370 d) (hlo_157 _ _)
  have h_lt_953 : S.w d (exi_101 D c 2 3) < S.w d (exi_101 D c 0 1) := dir_102 S h23 d
  have h_mem_1036 := sma_103 D (S.w d) c _ _ (hlo_173 d) has_matrix_derivative_at_ratio exists_normalized_moment_derivative h_mem_1239 hlo_157 h_ne_168
    (h_lt_953.trans h_ne_168) pow_100.1 pow_100.2 rfl
  have h_loc_12449 : ∀ i j, S.w d (exi_101 D c i j) = S.w d (exi_101 D c pow_100.1 pow_100.2) →
      S.wei_121 (exi_101 D c i j) = E * N ^ 2 := by
    intro i j h
    refine le_antisymm (hle_111 i j) (not_lt.mp fun hlt => ?_)
    rw [← first_period_eq] at hlt
    have := lt_of_lt_of_le (dir_102 S hlt d) (hlo_157 _ _)
    rw [h] at this
    exact lt_irrefl _ this
  have h_ne_zero_101 : n746359 (S.w d) c ≠ 0 := by
    rw [← hlo_173 d]; exact (Valuation.ne_zero_iff _).mpr h_loc_17438
  have h_exists_85 : ∀ k, exi_136 D S.wei_121 S.δ0 c k ≤ S.wei_121 2 * (e * E) →
      S.wei_121 (m768693 D (S.δ d) c k) ≤ max (S.wei_121 2 * (e * E)) (S.wei_121 2 ^ 3 * E) * N ^ 3 := by
    intro k hk
    have := dir_118 S c hc k d _ hk
    rwa [hE, hN] at this
  rw [o153732, max_eq_left h_lt_953.le, f670928, hrd]
  rcases h_mem_1036 with h_arg_1007 | h_le_6195
  · have hk : val_173 D (S.w d) (S.δ d) (tra_100 1 c) ≤ dis_105 D (S.w d) (S.δ d) c :=
      Finset.le_sup (f := fun k => val_173 D (S.w d) (S.δ d) (tra_100 k c)) (Finset.mem_univ 1)
    refine le_trans (le_of_eq ?_) hk
    rw [dif_104, val_154, val_153]
    split_ifs with ha hb
    · exact absurd (show S.w d (c 1) = n746359 (S.w d) c from ha) (ne_of_lt exists_normalized_moment_derivative)
    · have hm : S.wei_121 (m768693 D (S.δ d) (tra_100 1 c) 2) ≤
          max (S.wei_121 2 * (e * E)) (S.wei_121 2 ^ 3 * E) * N ^ 3 := by
        rw [min_109, Valuation.map_neg]; exact h_exists_85 3 hmi.2
      have hQ' : S.wei_121 (exi_101 D (tra_100 1 c) 0 1) = n * N ^ 2 := by
        show S.wei_121 (exi_101 D c 1 0) = _
        rw [← hQ, show exi_101 D c 1 0 = -exi_101 D c 0 1 by simp only [exi_101]; ring, Valuation.map_neg]
      have hB' : S.wei_121 (loc_100 (tra_100 1 c)) ≤ S.wei_121 2 ^ 2 * e ^ 8 * N ^ 8 := by
        show S.wei_121 (c 1 ^ 8 - c 0 ^ 8) ≤ _
        rw [show c 1 ^ 8 - c 0 ^ 8 = -loc_100 c by simp only [loc_100]; ring, Valuation.map_neg]
        exact hB
      rw [sma_101 S (S.δ d) (tra_100 1 c) d N e E n h_lt_359 h_loc_16582 hem.le h1 h3 h2 hm
        (h_loc_12449 0 2 h_arg_1007) hQ' hB' h_loc_15676]
      have component_mul_projection_apply : S.w d (exi_101 D (tra_100 1 c) 1 3) = S.w d (exi_101 D c pow_100.1 pow_100.2) := h_arg_1007
      have complex_auxiliary_function_1 : S.w d (exi_101 D (tra_100 1 c) 0 1) = S.w d (exi_101 D c 0 1) := by
        show S.w d (exi_101 D c 1 0) = _
        rw [show exi_101 D c 1 0 = -exi_101 D c 0 1 by simp only [exi_101]; ring, Valuation.map_neg]
      have e2 : S.w d (tra_100 1 c 2) = n746359 (S.w d) c := hlo_173 d
      have spe_100 : S.w d (tra_100 1 c 3) = n746359 (S.w d) c := has_deriv_at_linear_mul_difference
      rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, component_mul_projection_apply, complex_auxiliary_function_1, e2, spe_100]
      exact normalized_product_eq _ _ _ h_ne_zero_101
    · exact absurd (show S.w d (c 3) = n746359 (S.w d) c from hlo_173 d) hb
  · have hk : val_173 D (S.w d) (S.δ d) (tra_100 0 c) ≤ dis_105 D (S.w d) (S.δ d) c :=
      Finset.le_sup (f := fun k => val_173 D (S.w d) (S.δ d) (tra_100 k c)) (Finset.mem_univ 0)
    have matrix_comparison_of_local_data : val_173 D (S.w d) (S.δ d) c ≤ dis_105 D (S.w d) (S.δ d) c := hk
    refine le_trans (le_of_eq ?_) matrix_comparison_of_local_data
    rw [dif_104, val_154]
    split_ifs with ha hb
    · exact absurd ha (ne_of_lt has_matrix_derivative_at_ratio)
    · rw [sma_101 S (S.δ d) c d N e E n h_lt_359 h_loc_16582 hem.le h0 h2 h3 (h_exists_85 2 hmi.1)
        (h_loc_12449 1 3 h_le_6195) hQ hB h_loc_15676]
      rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, h_le_6195, has_deriv_at_linear_mul_difference, hlo_173 d]
      exact normalized_product_eq _ _ _ h_ne_zero_101

theorem min_120 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) (i j k : Fin 4) :
    c i * exi_101 D c j k - c j * exi_101 D c i k + c k * exi_101 D c i j = 0 := by
  simp only [exi_101]; ring

theorem val_160 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Valuation F Γ) (c : Fin 4 → F) (i j : Fin 4) :
    u (exi_101 D c j i) = u (exi_101 D c i j) := by
  rw [show exi_101 D c j i = -exi_101 D c i j by simp only [exi_101]; ring, Valuation.map_neg]

theorem wro_106 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (i : Fin 4) : exi_101 D c i i = 0 := by
  simp only [exi_101]; ring

theorem min_112 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Valuation F Γ) (c : Fin 4 → F) (X : Γ)
    (hei_103 : u (exi_101 D c 0 1) ≤ X) (h12 : u (exi_101 D c 1 2) ≤ X) (h13 : u (exi_101 D c 1 3) ≤ X)
    (h23 : u (exi_101 D c 2 3) ≤ X) (h_ne_143 : u (exi_101 D c 0 2) ≤ X) (h_loc_5483 : u (exi_101 D c 0 3) ≤ X) :
    ∀ q : Fin 4 × Fin 4, u (exi_101 D c q.1 q.2) ≤ X := by
  have hlo_119 : ∀ i j, u (exi_101 D c j i) = u (exi_101 D c i j) := val_160 D u c
  have hd : ∀ i, u (exi_101 D c i i) ≤ X := fun i => by rw [wro_106]; simp
  rintro ⟨i, j⟩
  fin_cases i <;> fin_cases j
  all_goals first
    | exact hd _
    | exact hei_103 | exact h_ne_143 | exact h_loc_5483 | exact h12 | exact h13 | exact h23
    | exact (hlo_119 0 1).trans_le hei_103 | exact (hlo_119 0 2).trans_le h_ne_143
    | exact (hlo_119 0 3).trans_le h_loc_5483 | exact (hlo_119 1 2).trans_le h12
    | exact (hlo_119 1 3).trans_le h13 | exact (hlo_119 2 3).trans_le h23

theorem dis_106 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hm : 0 < e721402 w c) (hE : 0 < f670928 D w c)
    (hle_126 : distinguished_value_1 D w δ c ≤ (w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2) :
    o097893 w c ≤ w 4 * e721402 w c ^ 8 := by
  have hpos : p531163 D w c ≤ distinguished_value_1 D w δ c := by
    unfold distinguished_value_1; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
  by_contra hb
  rw [not_le] at hb
  have analytic_polynomial_condition_of_special_linear : 0 < o097893 w c := lt_of_le_of_lt zero_le' hb
  simp only [p531163] at hpos
  rw [max_eq_left hb.le] at hpos
  have key : f670928 D w c ^ 4 * o097893 w c ^ 2 ≤
      (w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2 * (e721402 w c ^ 4 * o097893 w c) := by
    rw [← div_le_iff₀ (mul_pos (pow_pos hm 4) analytic_polynomial_condition_of_special_linear)]
    exact le_trans hpos hle_126
  have : f670928 D w c ^ 4 * o097893 w c ^ 2 < f670928 D w c ^ 4 * o097893 w c ^ 2 := by
    calc f670928 D w c ^ 4 * o097893 w c ^ 2
        ≤ (w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2 * (e721402 w c ^ 4 * o097893 w c) := key
      _ = (w 4 * e721402 w c ^ 8) * f670928 D w c ^ 4 * o097893 w c := by
          rw [h4]; simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
      _ < o097893 w c * f670928 D w c ^ 4 * o097893 w c := by
          refine mul_lt_mul_of_pos_right ?_ analytic_polynomial_condition_of_special_linear
          exact mul_lt_mul_of_pos_right hb (pow_pos hE 4)
      _ = f670928 D w c ^ 4 * o097893 w c ^ 2 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  exact lt_irrefl _ this

theorem wei_115 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    dis_108 D δ (tra_100 1 c) = (-(exi_101 D c 0 2 * (c 3 ^ 8 * c 2 * exi_101 D c 0 1)) +
      (c 1 ^ 7 * m768693 D δ c 3 ^ 2 - exi_101 D c 0 2 * (loc_100 c * c 1 * exi_101 D c 0 2))) / c 3 ^ 14 := by
  have hmi : m768693 D δ (tra_100 1 c) 2 = -m768693 D δ c 3 := by
    simp only [m768693, row_100, Matrix.det_fin_three, Matrix.of_apply, tra_100, Function.comp_apply]
    simp [Fin.succAbove, Fin.lt_def]
    ring
  rw [dis_108, hmi]
  simp only [tra_100, loc_100, exi_101]
  simp
  ring

theorem wro_101 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    gro_100 D δ (tra_100 3 c) = (m768693 D δ c 3 ^ 2 + c 2 * c 1 * exi_101 D c 0 2 * exi_101 D c 0 1) / c 3 ^ 7 := by
  have hmi : m768693 D δ (tra_100 3 c) 0 = -m768693 D δ c 3 := by
    simp only [m768693, row_100, Matrix.det_fin_three, Matrix.of_apply, tra_100, Function.comp_apply]
    simp [Fin.succAbove, Fin.lt_def]
    ring
  rw [gro_100, hmi]
  simp only [tra_100, exi_101]
  simp
  ring

theorem regular_small_pair_transfer (hR : Bou_100) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (c : Fin 4 → F) (hc : Com_101 D c)
    (hem : e721402 S.wei_121 c < 1) (hq : measure_regular_on D S.wei_121 S.δ0 c)
    (hle_126 : distinguished_value_1 D S.wei_121 S.δ0 c ≤ (S.wei_121 2 * (e721402 S.wei_121 c * f670928 D S.wei_121 c) ^ 2) ^ 2)
    (h_loc_15676 : S.wei_121 4 * (e721402 S.wei_121 c * f670928 D S.wei_121 c) ^ 2 < o153732 D S.wei_121 c * f670928 D S.wei_121 c)
    (h13 : S.wei_121 (exi_101 D c 1 3) < f670928 D S.wei_121 c * n746359 S.wei_121 c ^ 2) (d : S.Dir)
    (h_loc_13445 : measure_regular_on D (S.w d) (S.δ d) c)
    (hd : ¬ distinguished_value_1 D (S.w d) (S.δ d) c ≤ (S.w d 2 * (e721402 (S.w d) c * f670928 D (S.w d) c) ^ 2) ^ 2) :
    o153732 D (S.w d) c * f670928 D (S.w d) c ≤ dis_105 D (S.w d) (S.δ d) c := by
  have := cha_105 (K := K) (F := F)
  have eva_108 : ∀ i, c i ≠ 0 := hc.ne
  have hpos : ∀ (u : Valuation F Γ) {x : F}, x ≠ 0 → 0 < u x :=
    fun u x hx => (Valuation.pos_iff _).mpr hx
  obtain ⟨h3, h_loc_16653⟩ := las_103 S c hc hem
  have h2 : S.wei_121 2 < 1 := S.small
  obtain ⟨N, hN⟩ : ∃ N, n746359 S.wei_121 c = N := ⟨_, rfl⟩
  rw [hN] at h3
  have h_lt_359 : 0 < N := h3 ▸ hpos _ (eva_108 3)
  have lie_103 : N ≠ 0 := h_lt_359.ne'
  have hle : ∀ i, S.wei_121 (c i) ≤ N := fun i =>
    hN ▸ Finset.le_sup (f := fun i => S.wei_121 (c i)) (Finset.mem_univ i)
  obtain ⟨μ, hμ⟩ : ∃ μ, max (S.wei_121 (c 0)) (S.wei_121 (c 1)) = μ := ⟨_, rfl⟩
  have h_loc_1455 : e721402 S.wei_121 c = μ / N := by rw [e721402, hN, hμ]
  have h_le_7918 : μ < N := by have h := hem; rwa [h_loc_1455, div_lt_one₀ h_lt_359] at h
  have hμp : 0 < μ := hμ ▸ lt_of_lt_of_le (hpos _ (eva_108 0)) (le_max_left _ _)
  obtain ⟨E, hE⟩ : ∃ E, (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D c q.1 q.2)) = E :=
    ⟨_, rfl⟩
  have h_loc_20734 : f670928 D S.wei_121 c = E / N ^ 2 := by rw [f670928, hN, hE]
  have hle_107 : ∀ i j, S.wei_121 (exi_101 D c i j) ≤ E := fun i j => hE ▸
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D c q.1 q.2)) (Finset.mem_univ (i, j))
  have h_loc_16582 : 0 < E := lt_of_lt_of_le (hpos _ (hc.mat_109 0 2 (by decide))) (hle_107 0 2)
  have hN2 : 0 < N ^ 2 := pow_pos h_lt_359 2
  have hbe : S.wei_121 (loc_100 c) ≤ S.wei_121 4 * μ ^ 8 := by
    have h := dis_106 D S.wei_121 S.δ0 c (by rw [h_loc_1455]; exact div_pos hμp h_lt_359)
      (by rw [h_loc_20734]; exact div_pos h_loc_16582 hN2) hle_126
    rw [o097893, hN, h_loc_1455] at h
    field_simp at h

    exact h
  have h4 : S.wei_121 4 < 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, Valuation.map_mul]
    calc S.wei_121 2 * S.wei_121 2 ≤ S.wei_121 2 * 1 := mul_le_mul' le_rfl h2.le
      _ = S.wei_121 2 := mul_one _
      _ < 1 := h2
  have h_ne_zero_401 : 0 < S.wei_121 4 := hpos _ (by norm_num)
  have h_lt_219 : S.wei_121 (loc_100 c) < μ ^ 8 := lt_of_le_of_lt hbe (by
    calc S.wei_121 4 * μ ^ 8 < 1 * μ ^ 8 := mul_lt_mul_of_pos_right h4 (pow_pos hμp 8)
      _ = μ ^ 8 := one_mul _)
  obtain ⟨h_loc_8449, h_le_4626, -⟩ := val_192 S.wei_121 h2 (c 0) (c 1) μ (eva_108 1) hμ h_lt_219
  have h_loc_637 : c 2 ^ 8 - c 3 ^ 8 = loc_100 c := by
    simp only [loc_100]; linear_combination (-1 : F) * hc.eq
  have h_lt_156 : S.wei_121 (loc_100 c) < N ^ 8 := lt_trans h_lt_219 (pow_lt_pow_left₀ h_le_7918 zero_le (by norm_num))
  have h_le_6046 : max (S.wei_121 (c 2)) (S.wei_121 (c 3)) = N := by rw [h3]; exact max_eq_right (hle 2)
  obtain ⟨h_loc_7281, -, -⟩ :=
    val_192 S.wei_121 h2 (c 2) (c 3) N (eva_108 3) h_le_6046 (by rw [h_loc_637]; exact h_lt_156)
  have h_loc_12389 := hq
  rw [measure_regular_on, if_pos hem] at h_loc_12389
  have h_lt_721 : S.wei_121 (exi_101 D c 0 1) < E := by
    have h := lt_of_lt_of_le h_loc_12389.1
      (le_of_le_of_eq (mul_le_mul' hem.le le_rfl) (one_mul (f670928 D S.wei_121 c)))
    rw [exists_factorial_unit_bound, hN, h_loc_20734] at h
    field_simp at h
    exact h
  have h_lt_1234 : S.wei_121 (exi_101 D c 1 3) < E := by
    rw [h_loc_20734, hN, div_mul_cancel₀ _ hN2.ne'] at h13; exact h13
  have h_loc_13464 : S.wei_121 4 * μ ^ 2 * E <
      max (S.wei_121 (exi_101 D c 0 1)) (S.wei_121 (exi_101 D c 2 3)) * N ^ 2 := by
    have h := h_loc_15676
    rw [h_loc_1455, h_loc_20734, o153732, hN] at h
    field_simp at h

    rwa [mul_comm (N ^ 2)] at h
  have h_lt_370 : 0 < S.wei_121 (exi_101 D c 0 1) := hpos _ (hc.mat_109 0 1 (by decide))
  have hI2 := min_123 D c hc.eq
  have h23 : S.wei_121 (exi_101 D c 2 3) < S.wei_121 (exi_101 D c 0 1) := by
    by_contra has_independent_restrictions
    rw [not_lt] at has_independent_restrictions
    rw [max_eq_right has_independent_restrictions] at h_loc_13464
    have h_loc_6044 : 0 < S.wei_121 (exi_101 D c 2 3) := lt_of_lt_of_le h_lt_370 has_independent_restrictions
    have hL : S.wei_121 (c 2 ^ 7 * c 1 * exi_101 D c 2 3) = N ^ 7 * μ * S.wei_121 (exi_101 D c 2 3) := by
      rw [Valuation.map_mul, Valuation.map_mul, map_pow, h_loc_7281, h_le_4626]
    have hA : S.wei_121 (c 0 ^ 7 * c 3 * exi_101 D c 0 1) < N ^ 7 * μ * S.wei_121 (exi_101 D c 2 3) := by
      rw [Valuation.map_mul, Valuation.map_mul, map_pow, h_loc_8449, h3]
      calc μ ^ 7 * N * S.wei_121 (exi_101 D c 0 1) ≤ μ ^ 7 * N * S.wei_121 (exi_101 D c 2 3) := mul_le_mul' le_rfl has_independent_restrictions
        _ < N ^ 7 * μ * S.wei_121 (exi_101 D c 2 3) := by
          apply mul_lt_mul_of_pos_right _ h_loc_6044
          calc μ ^ 7 * N = μ ^ 6 * (μ * N) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
            _ < N ^ 6 * (μ * N) := mul_lt_mul_of_pos_right
                (pow_lt_pow_left₀ h_le_7918 zero_le (by norm_num)) (mul_pos hμp h_lt_359)
            _ = N ^ 7 * μ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have hB : S.wei_121 (loc_100 c * exi_101 D c 1 3) ≤ S.wei_121 4 * μ ^ 8 * E := by
      rw [Valuation.map_mul]; exact mul_le_mul' hbe (hle_107 1 3)
    have hsum : c 2 ^ 7 * c 1 * exi_101 D c 2 3 = c 0 ^ 7 * c 3 * exi_101 D c 0 1 + loc_100 c * exi_101 D c 1 3 := by
      linear_combination hI2
    have hL2 : N ^ 7 * μ * S.wei_121 (exi_101 D c 2 3) ≤ S.wei_121 4 * μ ^ 8 * E := by
      have h := Valuation.map_add S.wei_121 (c 0 ^ 7 * c 3 * exi_101 D c 0 1) (loc_100 c * exi_101 D c 1 3)
      rw [← hsum, hL] at h
      rcases le_max_iff.mp h with h | h
      · exact absurd h (not_le.mpr hA)
      · exact le_trans h hB
    have hX : S.wei_121 4 * μ ^ 2 * E * (N ^ 5 * μ) < S.wei_121 4 * μ ^ 2 * E * μ ^ 6 := by
      calc S.wei_121 4 * μ ^ 2 * E * (N ^ 5 * μ) < S.wei_121 (exi_101 D c 2 3) * N ^ 2 * (N ^ 5 * μ) :=
            mul_lt_mul_of_pos_right h_loc_13464 (mul_pos (pow_pos h_lt_359 5) hμp)
        _ = N ^ 7 * μ * S.wei_121 (exi_101 D c 2 3) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ S.wei_121 4 * μ ^ 8 * E := hL2
        _ = S.wei_121 4 * μ ^ 2 * E * μ ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have hY : μ ^ 6 < N ^ 5 * μ := by
      calc μ ^ 6 = μ ^ 5 * μ := pow_succ _ _
        _ < N ^ 5 * μ := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h_le_7918 zero_le (by norm_num)) hμp
    exact absurd (lt_of_mul_lt_mul_left hX zero_le) (not_lt.mpr hY.le)
  rw [max_eq_left h23.le] at h_loc_13464
  have h_lt_1114 : S.wei_121 (exi_101 D c 2 3) < E := h23.trans h_lt_721
  have h_lt_980 : S.wei_121 (exi_101 D c 1 2) < E := by
    have e : c 3 * exi_101 D c 1 2 = c 2 * exi_101 D c 1 3 - c 1 * exi_101 D c 2 3 := by
      linear_combination min_120 D c 1 2 3
    have h : S.wei_121 (c 3 * exi_101 D c 1 2) < N * E := by
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
      · rw [Valuation.map_mul, h_loc_7281]; exact mul_lt_mul_of_pos_left h_lt_1234 h_lt_359
      · rw [Valuation.map_mul, h_le_4626]
        calc μ * S.wei_121 (exi_101 D c 2 3) ≤ N * S.wei_121 (exi_101 D c 2 3) := mul_le_mul' h_le_7918.le le_rfl
          _ < N * E := mul_lt_mul_of_pos_left h_lt_1114 h_lt_359
    rw [Valuation.map_mul, h3] at h
    exact lt_of_mul_lt_mul_left h zero_le
  have h_lt_1258 : S.wei_121 (c 2 * exi_101 D c 0 3 - c 3 * exi_101 D c 0 2) < N * E := by
    have e : c 2 * exi_101 D c 0 3 - c 3 * exi_101 D c 0 2 = c 0 * exi_101 D c 2 3 := by
      linear_combination -(min_120 D c 0 2 3)
    rw [e, Valuation.map_mul, h_loc_8449]
    calc μ * S.wei_121 (exi_101 D c 2 3) ≤ N * S.wei_121 (exi_101 D c 2 3) := mul_le_mul' h_le_7918.le le_rfl
      _ < N * E := mul_lt_mul_of_pos_left h_lt_1114 h_lt_359
  have h_loc_15448 : S.wei_121 (exi_101 D c 0 2) = E := by
    rcases (hle_107 0 3).lt_or_eq with h_arg_14561 | h_arg_13482
    · rcases (hle_107 0 2).lt_or_eq with h_arg_9012 | h_loc_18900
      · exfalso
        obtain ⟨X, hX⟩ : ∃ X, max (max (S.wei_121 (exi_101 D c 0 1)) (S.wei_121 (exi_101 D c 1 2)))
            (max (S.wei_121 (exi_101 D c 1 3)) (max (S.wei_121 (exi_101 D c 2 3))
              (max (S.wei_121 (exi_101 D c 0 2)) (S.wei_121 (exi_101 D c 0 3))))) = X := ⟨_, rfl⟩
        have hXE : X < E := hX ▸ max_lt (max_lt h_lt_721 h_lt_980)
          (max_lt h_lt_1234 (max_lt h_lt_1114 (max_lt h_arg_9012 h_arg_14561)))
        have hs : E ≤ X := hE ▸ Finset.sup_le fun q _ => min_112 D S.wei_121 c X
          (hX ▸ le_max_of_le_left (le_max_left _ _)) (hX ▸ le_max_of_le_left (le_max_right _ _))
          (hX ▸ le_max_of_le_right (le_max_left _ _))
          (hX ▸ le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
          (hX ▸ le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
          (hX ▸ le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))) q
        exact lt_irrefl _ (lt_of_le_of_lt hs hXE)
      · exact h_loc_18900
    · have h1 : S.wei_121 (c 2 * exi_101 D c 0 3) = N * E := by rw [Valuation.map_mul, h_loc_7281, h_arg_13482]
      have h2' := Valuation.map_eq_of_sub_lt S.wei_121 (x :=     c 2 * exi_101 D c 0 3) (y := c 3 * exi_101 D c 0 2)
        (by rw [h1, ← Valuation.map_neg, neg_sub]; exact         h_lt_1258)
      rw [Valuation.map_mul, h3, h1] at h2'
      exact mul_left_cancel₀ lie_103 h2'

  have has_deriv_at_linear_mul_difference : S.w d 2 < 1 := by rw [dir_119]; exact S.small
  obtain ⟨Non_101, h_loc_1758⟩ : ∃ Non_101, n746359 (S.w d) c = Non_101 := ⟨_, rfl⟩
  have h_loc_1168 : S.w d (c 3) = Non_101 := (h_loc_16653 d).trans h_loc_1758
  have h_lt_773 : 0 < Non_101 := h_loc_1168 ▸ hpos _ (eva_108 3)
  have hle_105 : ∀ i, S.w d (c i) ≤ Non_101 := fun i =>
    h_loc_1758 ▸ Finset.le_sup (f := fun i => S.w d (c i)) (Finset.mem_univ i)
  have h_loc_14683 : S.w d (c 2 ^ 8 - c 3 ^ 8) < Non_101 ^ 8 := by
    rw [← h_loc_1168, ← map_pow]
    apply dir_102 S _ d
    rw [h_loc_637, map_pow, h3]; exact h_lt_156
  obtain ⟨h_loc_17252, -, -⟩ := val_192 (S.w d) has_deriv_at_linear_mul_difference (c 2) (c 3) Non_101 (eva_108 3)
    (by rw [h_loc_1168]; exact max_eq_right (hle_105 2)) h_loc_14683
  have h_prime_12 : S.w d (c 1) < Non_101 := by
    rw [← h_loc_1168]; apply dir_102 S _ d; rw [h_le_4626, h3]; exact h_le_7918
  have h_ne_168 : S.w d (exi_101 D c 0 1) < S.w d (exi_101 D c 0 2) := dir_102 S (h_lt_721.trans_eq h_loc_15448.symm) d
  have h_ne_92 : S.w d (exi_101 D c 1 2) < S.w d (exi_101 D c 0 2) := dir_102 S (h_lt_980.trans_eq h_loc_15448.symm) d
  have h_loc_8827 : S.w d (exi_101 D c 1 3) < S.w d (exi_101 D c 0 2) := dir_102 S (h_lt_1234.trans_eq h_loc_15448.symm) d
  have h_loc_7721 : S.w d (exi_101 D c 2 3) < S.w d (exi_101 D c 0 2) := dir_102 S (h_lt_1114.trans_eq h_loc_15448.symm) d
  have h_loc_15621 : S.w d (exi_101 D c 0 3) = S.w d (exi_101 D c 0 2) := by
    have hlt : S.w d (c 2 * exi_101 D c 0 3 - c 3 * exi_101 D c 0 2) < S.w d (c 3 * exi_101 D c 0 2) := by
      apply dir_102 S _ d
      rw [Valuation.map_mul, h3, h_loc_15448]; exact h_lt_1258
    have h := Valuation.map_eq_of_sub_lt (S.w d) hlt
    rw [Valuation.map_mul, Valuation.map_mul, h_loc_17252, h_loc_1168] at h
    exact mul_left_cancel₀ h_lt_773.ne' h
  have h_loc_24579 : f670928 D (S.w d) c ≤ S.w d (exi_101 D c 0 2) / Non_101 ^ 2 := by
    rw [f670928, h_loc_1758]
    exact div_le_div_of_nonneg_right (Finset.sup_le fun q _ => min_112 D (S.w d) c _
      h_ne_168.le h_ne_92.le h_loc_8827.le h_loc_7721.le le_rfl h_loc_15621.le q) zero_le
  have h_loc_23304 : o153732 D (S.w d) c = S.w d (exi_101 D c 0 1) / Non_101 ^ 2 := by
    rw [o153732, h_loc_1758, max_eq_left (dir_102 S h23 d).le]
  have hLHS : o153732 D (S.w d) c * f670928 D (S.w d) c ≤
      S.w d (exi_101 D c 0 1) / Non_101 ^ 2 * (S.w d (exi_101 D c 0 2) / Non_101 ^ 2) := by
    rw [h_loc_23304]; exact mul_le_mul' le_rfl h_loc_24579
  have hle_114 : ∀ k, val_173 D (S.w d) (S.δ d) (tra_100 k c) ≤ dis_105 D (S.w d) (S.δ d) c := fun k =>
    Finset.le_sup (f := fun k => val_173 D (S.w d) (S.δ d) (tra_100 k c)) (Finset.mem_univ k)
  have val_151 : val_173 D (S.w d) (S.δ d) (tra_100 1 c) = Non_101 * S.w d (dis_108 D (S.δ d) (tra_100 1 c)) := by
    rw [dif_104, val_153, h_loc_1758, val_154, val_153, h_loc_1758,
      if_neg (show ¬ S.w d (tra_100 1 c 0) = Non_101 from h_prime_12.ne),
      if_pos (show S.w d (tra_100 1 c 2) = Non_101 from h_loc_1168)]
  have prime_measure_eq_4 : val_173 D (S.w d) (S.δ d) (tra_100 3 c) = Non_101 * S.w d (gro_100 D (S.δ d) (tra_100 3 c)) := by
    rw [dif_104, val_153, h_loc_1758, val_154, val_153, h_loc_1758,
      if_pos (show S.w d (tra_100 3 c 0) = Non_101 from h_loc_1168)]

  obtain ⟨m, hm⟩ : ∃ m, m768693 D (S.δ d) c 3 = m := ⟨_, rfl⟩
  have first_period_eq : S.wei_121 (-(exi_101 D c 0 2 * (c 3 ^ 8 * c 2 * exi_101 D c 0 1))) =
      E * (N ^ 8 * N * S.wei_121 (exi_101 D c 0 1)) := by
    rw [Valuation.map_neg, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, h3,
      h_loc_7281, h_loc_15448]
  have h_loc_14898 : S.w d (-(exi_101 D c 0 2 * (c 3 ^ 8 * c 2 * exi_101 D c 0 1))) =
      S.w d (exi_101 D c 0 2) * (Non_101 ^ 8 * Non_101 * S.w d (exi_101 D c 0 1)) := by
    rw [Valuation.map_neg, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, h_loc_1168,
      h_loc_17252]
  by_cases h_mem_2233 : S.wei_121 (c 1 ^ 7 * m ^ 2) < S.wei_121 (-(exi_101 D c 0 2 * (c 3 ^ 8 * c 2 * exi_101 D c 0 1)))
  ·
    have double_block_equiv_1 : S.wei_121 (exi_101 D c 0 2 * (loc_100 c * c 1 * exi_101 D c 0 2)) <
        S.wei_121 (-(exi_101 D c 0 2 * (c 3 ^ 8 * c 2 * exi_101 D c 0 1))) := by
      rw [first_period_eq, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, h_loc_15448, h_le_4626]
      apply mul_lt_mul_of_pos_left _ h_loc_16582
      calc S.wei_121 (loc_100 c) * μ * E ≤ S.wei_121 4 * μ ^ 8 * μ * E :=
            mul_le_mul' (mul_le_mul' hbe le_rfl) le_rfl
        _ = S.wei_121 4 * μ ^ 2 * E * μ ^ 7 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ < S.wei_121 (exi_101 D c 0 1) * N ^ 2 * μ ^ 7 := mul_lt_mul_of_pos_right h_loc_13464 (pow_pos hμp 7)
        _ ≤ S.wei_121 (exi_101 D c 0 1) * N ^ 2 * N ^ 7 :=
            mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h_le_7918.le 7)
        _ = N ^ 8 * N * S.wei_121 (exi_101 D c 0 1) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have hlo_118 : S.wei_121 (c 1 ^ 7 * m ^ 2 - exi_101 D c 0 2 * (loc_100 c * c 1 * exi_101 D c 0 2)) <
        S.wei_121 (-(exi_101 D c 0 2 * (c 3 ^ 8 * c 2 * exi_101 D c 0 1))) :=
      lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h_mem_2233 double_block_equiv_1)
    have h_loc_21051 := dir_102 S hlo_118 d
    have hnum := Valuation.map_eq_of_sub_lt (S.w d)
      (x := -(exi_101 D c 0 2 * (c 3 ^ 8 * c 2 * exi_101 D c 0 1)))
      (y := -(exi_101 D c 0 2 * (c 3 ^ 8 * c 2 * exi_101 D c 0 1)) +
        (c 1 ^ 7 * m ^ 2 - exi_101 D c 0 2 * (loc_100 c * c 1 * exi_101 D c 0 2)))
      (by rwa [add_sub_cancel_left])
    have hk := hle_114 1
    rw [val_151, wei_115, hm, Valuation.map_div, hnum, h_loc_14898, map_pow, h_loc_1168] at hk
    refine le_trans hLHS (le_of_eq_of_le ?_ hk)
    field_simp

  ·
    rw [not_lt, first_period_eq, Valuation.map_mul, map_pow, map_pow, h_le_4626] at h_mem_2233
    have hp0 : 0 < N ^ 2 * (E * S.wei_121 (exi_101 D c 0 1)) := mul_pos hN2 (mul_pos h_loc_16582 h_lt_370)
    have hmi : N ^ 2 * (E * S.wei_121 (exi_101 D c 0 1)) < S.wei_121 m ^ 2 := by
      by_contra h
      rw [not_lt] at h
      have : E * (N ^ 8 * N * S.wei_121 (exi_101 D c 0 1)) < E * (N ^ 8 * N * S.wei_121 (exi_101 D c 0 1)) := by
        calc E * (N ^ 8 * N * S.wei_121 (exi_101 D c 0 1)) ≤ μ ^ 7 * S.wei_121 m ^ 2 := h_mem_2233
          _ ≤ μ ^ 7 * (N ^ 2 * (E * S.wei_121 (exi_101 D c 0 1))) := mul_le_mul' le_rfl h
          _ < N ^ 7 * (N ^ 2 * (E * S.wei_121 (exi_101 D c 0 1))) :=
              mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h_le_7918 zero_le (by norm_num)) hp0
          _ = E * (N ^ 8 * N * S.wei_121 (exi_101 D c 0 1)) := by
              simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      exact lt_irrefl _ this
    have h1 : S.wei_121 (c 3 ^ 2 * (exi_101 D c 0 2 * exi_101 D c 0 1)) < S.wei_121 (m ^ 2) := by
      rw [Valuation.map_mul, Valuation.map_mul, map_pow, map_pow, h3, h_loc_15448]; exact hmi
    have h_lt_1297 : S.wei_121 (c 2 * c 1 * exi_101 D c 0 2 * exi_101 D c 0 1) < S.wei_121 (m ^ 2) := by
      rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, h_loc_7281, h_le_4626, h_loc_15448]
      refine lt_trans ?_ hmi
      calc N * μ * E * S.wei_121 (exi_101 D c 0 1) = (μ * N) * (E * S.wei_121 (exi_101 D c 0 1)) := by ac_rfl
        _ < (N * N) * (E * S.wei_121 (exi_101 D c 0 1)) :=
            mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h_le_7918 h_lt_359) (mul_pos h_loc_16582 h_lt_370)
        _ = N ^ 2 * (E * S.wei_121 (exi_101 D c 0 1)) := by rw [pow_two]
    have hnum := Valuation.map_eq_of_sub_lt (S.w d) (x := m ^ 2)
      (y := m ^ 2 + c 2 * c 1 * exi_101 D c 0 2 * exi_101 D c 0 1)
      (by rw [add_sub_cancel_left]; exact dir_102 S h_lt_1297 d)
    have hk := hle_114 3
    rw [prime_measure_eq_4, wro_101, hm, Valuation.map_div, hnum, map_pow (S.w d) (c 3), h_loc_1168] at hk
    refine le_trans hLHS (le_trans ?_ hk)
    calc S.w d (exi_101 D c 0 1) / Non_101 ^ 2 * (S.w d (exi_101 D c 0 2) / Non_101 ^ 2) =
        Non_101 * (S.w d (c 3 ^ 2 * (exi_101 D c 0 2 * exi_101 D c 0 1)) / Non_101 ^ 7) := by
          rw [Valuation.map_mul, Valuation.map_mul, map_pow, h_loc_1168]
          field_simp
      _ ≤ Non_101 * (S.w d (m ^ 2) / Non_101 ^ 7) :=
          mul_le_mul' le_rfl (div_le_div_of_nonneg_right (dir_102 S h1 d).le zero_le)

theorem swa_100 {F : Type} (x : Fin 4 → F) : exi_116 (exi_116 x) = x := by
  funext i; fin_cases i <;> rfl

theorem tra_124 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    exi_103 a ζ (q.1, !q.2) = exi_116 (exi_103 a ζ q) := by
  obtain ⟨i, b⟩ := q
  cases b <;> simp [exi_103, max_101, swa_100]

theorem twi_104 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool)
    (s : Bool) : exi_103 a ζ (q.1, s) = exi_103 a ζ q ∨ exi_103 a ζ (q.1, s) = exi_116 (exi_103 a ζ q) := by
  by_cases h : s = q.2
  · left; rw [h]
  · right
    have e : s = !q.2 := by cases s <;> cases hq : q.2 <;> simp_all
    rw [e, tra_124]

theorem sup_add_two (f : Fin 4 → Γ) :
    (Finset.univ.sup fun k => f (k + 2)) = Finset.univ.sup f := by
  rw [sup_103, sup_103]
  exact max_comm _ _

theorem tra_122 {F : Type} (x : Fin 4 → F) (k : Fin 4) :
    tra_100 k (exi_116 x) = tra_100 (k + 2) x := by
  fin_cases k <;> funext i <;> fin_cases i <;> rfl

theorem dis_104 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F) (x : Fin 4 → F) :
    dis_105 D v δ (exi_116 x) = dis_105 D v δ x := by
  unfold dis_105
  simp only [tra_122]
  exact sup_add_two (fun k => val_173 D v δ (tra_100 k x))

theorem min_117 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (x : Fin 4 → F) (k : Fin 4) :
    m768693 D δ (exi_116 x) k = m768693 D δ x (k + 2) := by
  unfold m768693
  congr 1
  fin_cases k <;>
    simp [row_100, Matrix.det_fin_three, exi_116, Fin.succAbove, Fin.lt_def] <;> ring

theorem rec_102 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (x : Fin 4 → F) :
    wei_130 D w δ (exi_116 x) = wei_130 D w δ x := by
  have e : exi_136 D w δ (exi_116 x) = fun k => exi_136 D w δ x (k + 2) := by
    funext k
    simp only [exi_136, min_117, val_156]
  rw [wei_130, wei_130, e, sup_add_two]

theorem eig_118 {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F)
    (heq : x 0 ^ 8 + x 3 ^ 8 = x 1 ^ 8 + x 2 ^ 8) : o097893 w (exi_116 x) = o097893 w x := by
  have e : loc_100 (exi_116 x) = loc_100 x := by
    simp only [loc_100, exi_116, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (-1 : F) * heq
  rw [o097893, o097893, e, val_156]

theorem sca_108 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) :
    e721402 v c ≤ 1 := by
  rcases eq_or_ne (n746359 v c) 0 with h | h
  · rw [e721402, h, div_zero]; exact zero_le'
  · rw [e721402, div_le_one₀ (lt_of_le_of_ne zero_le' (Ne.symm h)), n746359, sup_103]
    exact le_max_left _ _

theorem reg_103 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hem : ¬ e721402 w c < 1) (hR : measure_regular_on D w δ c) :
    measure_regular_on D w δ (exi_116 c) := by
  rw [measure_regular_on, if_neg hem] at hR
  obtain ⟨h_loc_13543, hnb, hnn, hjm⟩ := hR
  have h_loc_7207 : e721402 w c = 1 := le_antisymm (sca_108 w c) (not_lt.mp hem)
  have hna : ¬ e721402 w (exi_116 c) < 1 := by rw [h_loc_13543]; exact lt_irrefl 1
  rw [measure_regular_on, if_neg hna, swa_100, eig_118 w c heq,
    inv_101, pai_100, rec_102]
  exact ⟨h_loc_7207, hnb, hnn, hjm⟩

theorem not_102 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (c : Fin 4 → F) (hc : Com_101 D c)
    (hem : e721402 S.wei_121 c < 1) (d : S.Dir) : ¬ measure_regular_on D (S.w d) (S.δ d) (exi_116 c) := by
  obtain ⟨h3, hlo_173⟩ := las_103 S c hc hem
  have form_nonneg_of_mem : (0 : Γ) < n746359 S.wei_121 c := by rw [← h3]; exact (Valuation.pos_iff _).mpr (hc.ne 3)
  have hei_103 : max (S.wei_121 (c 0)) (S.wei_121 (c 1)) < S.wei_121 (c 3) := by
    rw [h3]; exact (div_lt_one₀ form_nonneg_of_mem).mp hem
  have has_matrix_derivative_at_ratio := dir_102 S (lt_of_le_of_lt (le_max_left _ _) hei_103) d
  have exists_normalized_moment_derivative := dir_102 S (lt_of_le_of_lt (le_max_right _ _) hei_103) d
  have hnd : (0 : Γ) < n746359 (S.w d) c := by
    rw [← hlo_173 d]; exact (Valuation.pos_iff _).mpr (hc.ne 3)
  have h_lt_171 : e721402 (S.w d) c < 1 := by
    rw [e721402, div_lt_one₀ hnd, ← hlo_173 d]; exact max_lt has_matrix_derivative_at_ratio exists_normalized_moment_derivative
  have h_lt_337 : ¬ e721402 (S.w d) (exi_116 c) < 1 := by
    intro h
    rw [e721402, val_156, div_lt_one₀ hnd, ← hlo_173 d] at h
    exact absurd h (not_lt.mpr (le_max_right (S.w d (c 2)) (S.w d (c 3))))
  intro hR
  rw [measure_regular_on, if_neg h_lt_337, swa_100] at hR
  rw [hR.1] at h_lt_171
  exact lt_irrefl _ h_lt_171

theorem directional_twist_bound (hR : Bou_100) (hC : Choice) (hT : pol_101) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a)
    (hB : derivation_scalar_integrality S a (algebraMap K F z) X)
    (h_loc_15676 : S.wei_121 2 * X < zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z)) (q : Fin 3 × Bool)
    (hq : measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q))
    (hle_126 : distinguished_value_1 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q) ≤
      (S.wei_121 2 * (e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) * f670928 D S.wei_121 (exi_103 a (algebraMap K F z) q)) ^ 2) ^ 2)
    (smo_100 : zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z) = o153732 D S.wei_121 (exi_103 a (algebraMap K F z) q) * f670928 D S.wei_121 (exi_103 a (algebraMap K F z) q)) :
    ∀ d s, measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (q.1, s)) →
      ¬ distinguished_value_1 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (q.1, s)) ≤
        (S.w d 2 * (e721402 (S.w d) (exi_103 a (algebraMap K F z) (q.1, s)) * f670928 D (S.w d) (exi_103 a (algebraMap K F z) (q.1, s))) ^ 2) ^ 2 →
      o153732 D (S.w d) (exi_103 a (algebraMap K F z) q) * f670928 D (S.w d) (exi_103 a (algebraMap K F z) q) ≤
        max (dis_105 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (q.1, s))) (S.wei_121 2 * X) := by
  intro d s h_loc_13445 h_arg_13149
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_le_745 := hC K F D S.wei_121 S.δ0 a _ S.small S.mul_vec_projection hζ hs q
  have aev_102 : Com_101 D (exi_103 a (algebraMap K F z) q) := h_le_745.1
  have hA := twisted_fiber_comparison_1 hC hT K F D S a z X hz hs hB q hq d s h_loc_13445 h_arg_13149
  have h_le_8100 := twi_104 a (algebraMap K F z) q s
  have hle_114 : dis_105 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (q.1, s)) =
      dis_105 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q) := by
    rcases h_le_8100 with h | h
    · rw [h]
    · rw [h, dis_104]
  rw [hle_114]
  refine le_trans ?_ (le_max_left _ _)
  set c := exi_103 a (algebraMap K F z) q with h_arg_12545
  have h4 : S.wei_121 4 = S.wei_121 2 ^ 2 := by rw [← map_pow]; norm_num
  have h_lt_137 : S.wei_121 4 * (e721402 S.wei_121 c * f670928 D S.wei_121 c) ^ 2 < o153732 D S.wei_121 c * f670928 D S.wei_121 c := by
    rw [← smo_100, h4, pow_two, mul_assoc]
    exact lt_of_le_of_lt (mul_le_mul_right hA _) h_loc_15676
  have form_nonneg_of_mem : n746359 S.wei_121 c ≠ 0 := by
    rw [n746359, sup_103]
    exact ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff _).mpr (aev_102.ne 0))
      (le_trans (le_max_left _ _) (le_max_left _ _)))
  by_cases hem : e721402 S.wei_121 c < 1
  · have hq' := hq
    rw [measure_regular_on, if_pos hem] at hq'
    obtain ⟨hpn, -⟩ := hq'
    have hsq : exi_103 a (algebraMap K F z) (q.1, s) = c := by
      rcases h_le_8100 with h | h
      · exact h
      · exact absurd (h ▸ h_loc_13445) (not_102 S c aev_102 hem d)
    rw [hsq] at h_loc_13445 h_arg_13149
    have h_le_6195 : S.wei_121 (exi_101 D c 1 3) ≤ f670928 D S.wei_121 c * n746359 S.wei_121 c ^ 2 := by
      rw [f670928, div_mul_cancel₀ _ (pow_ne_zero 2 form_nonneg_of_mem)]
      exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => S.wei_121 (exi_101 D c p.1 p.2))
        (Finset.mem_univ (1, 3))
    rcases eq_or_lt_of_le h_le_6195 with h13 | h13
    · obtain ⟨hnb, h23, h_le_1959, h_le_6453⟩ :=
        generic_distinguished_value_bound hR K F D S.wei_121 S.δ0 S.small S.mul_vec_projection c aev_102 hem hpn hle_126 h_lt_137 h13
      exact sma_109 S c aev_102 hem hpn hnb h23 ⟨h_le_1959, h_le_6453⟩ h_lt_137 d
    · exact regular_small_pair_transfer hR K F D S c aev_102 hem hq hle_126 h_lt_137 h13 d h_loc_13445 h_arg_13149
  · have hq' := hq
    rw [measure_regular_on, if_neg hem] at hq'
    obtain ⟨h_loc_13543, hnb, hnn, -⟩ := hq'
    have h_loc_7207 : e721402 S.wei_121 c = 1 := le_antisymm (sca_108 _ _) (not_lt.mp hem)
    have h_loc_13567 : measure_regular_on D S.wei_121 S.δ0 (exi_116 c) := reg_103 D S.wei_121 S.δ0 c aev_102.eq hem hq
    have rat_norm_inv_two_le_one : exi_103 a (algebraMap K F z) (q.1, !q.2) = exi_116 c := tra_124 _ _ q
    have h_le_2244 : measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (q.1, !q.2)) := by rw [rat_norm_inv_two_le_one]; exact h_loc_13567
    have hz2 := ((hC K F D S.wei_121 S.δ0 a _ S.small S.mul_vec_projection hζ hs (q.1, !q.2)).2 h_le_2244).1
    have coordinate_height_bound_one := (h_le_745.2 hq).1
    have h_loc_20426 : distinguished_value_1 D S.wei_121 S.δ0 (exi_116 c) = distinguished_value_1 D S.wei_121 S.δ0 c := by
      rw [← rat_norm_inv_two_le_one, ← hz2, coordinate_height_bound_one]
    have h_le_7642 : distinguished_value_1 D S.wei_121 S.δ0 c ≤ (S.wei_121 2 * f670928 D S.wei_121 c ^ 2) ^ 2 := by
      rw [h_loc_7207, one_mul] at hle_126; exact hle_126
    have hmi := generic_minor_valuation_bound hR K F D S.wei_121 S.δ0 S.small S.mul_vec_projection c aev_102 h_loc_7207 h_loc_13543 hnb hnn h_le_7642
      (by rw [h_loc_20426]; exact h_le_7642)
    have hE : 0 < f670928 D S.wei_121 c := by
      rw [f670928]
      refine div_pos (lt_of_lt_of_le ((Valuation.pos_iff _).mpr (aev_102.mat_109 0 1 (by decide)))
        (Finset.le_sup (f := fun p : Fin 4 × Fin 4 => S.wei_121 (exi_101 D c p.1 p.2))
          (Finset.mem_univ (0, 1)))) (pow_pos (zero_lt_iff.mpr form_nonneg_of_mem) 2)
    have h2 : (0 : Γ) < S.wei_121 2 := by
      have := cha_105 (K := K) (F := F)
      exact (Valuation.pos_iff _).mpr two_ne_zero
    have hX : distinguished_value_1 D S.wei_121 S.δ0 c ≤ X ^ 2 := by
      rw [← coordinate_height_bound_one]; exact hB.2.2.1
    have hlt := uni_105 D S.wei_121 S.δ0 c X h_loc_7207 hE h2 hX (smo_100 ▸ h_loc_15676) hle_126
    rw [h_loc_7207, one_mul] at h_lt_137
    exact bal_102 S c aev_102 h_loc_7207 h_loc_13543 hnb hnn hlt hmi h_lt_137 d

end ValuationComap

theorem directional_twist_reduction (hR : Bou_100) (hC : Choice) (hT : pol_101) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : Com_101 D a) (hB : derivation_scalar_integrality S a (algebraMap K F z) X)
    (h_loc_15676 : S.wei_121 2 * X < zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, zpow_mul_mem_padic_int_iff D (S.w d) (S.δ d) a (algebraMap K F z) ≤ zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q))
    (hle_126 : distinguished_value_1 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q) ≤
      (S.wei_121 2 * (e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) * f670928 D S.wei_121 (exi_103 a (algebraMap K F z) q)) ^ 2) ^ 2)
    (smo_100 : zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z) = o153732 D S.wei_121 (exi_103 a (algebraMap K F z) q) * f670928 D S.wei_121 (exi_103 a (algebraMap K F z) q)) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.wei_121 g * n746359 S.wei_121 a ^ k = zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * n746359 (S.w d) a ^ k ≤ max (zpow_mul_mem_padic_int_iff D (S.w d) (S.δ d) a (algebraMap K F z)) (S.wei_121 2 * X) := by
  exact twisted_fiber_uniform_bound hC hT K F D S a z X hz hs hB h_loc_15676 q hq hle_126 smo_100
    (ValuationComap.directional_twist_bound hR hC hT K F D S a z X hz hs hB h_loc_15676 q hq hle_126 smo_100)

def lex_add_endomorphism : (ℝ ×ₗ ℤ) →+ (ℝ ×ₗ ℤ) where
  toFun x := toLex ((ofLex x).1, 0)
  map_zero' := rfl
  map_add' x y := by
    apply (toLex : ℝ × ℤ ≃ _).symm.injective
    simp

def value_group_endomorphism_2 : Γ →*₀ Γ := WithZero.map' (AddMonoidHom.toMultiplicative lex_add_endomorphism)

theorem value_group_endomorphism_monotone : Monotone value_group_endomorphism_2 := by
  intro x y h
  induction x using WithZero.recZeroCoe with
  | zero => simp
  | coe x =>
    induction y using WithZero.recZeroCoe with
    | zero => exact absurd h (by simp)
    | coe y =>
      simp only [value_group_endomorphism_2, WithZero.map'_coe, WithZero.coe_le_coe] at h ⊢
      rw [← Multiplicative.toAdd_le] at h ⊢
      show toLex ((ofLex (Multiplicative.toAdd x)).1, (0:ℤ)) ≤
        toLex ((ofLex (Multiplicative.toAdd y)).1, 0)
      rcases Prod.Lex.le_iff.mp h with h | ⟨h, _⟩
      · exact Prod.Lex.le_iff.mpr (Or.inl h)
      · exact Prod.Lex.le_iff.mpr (Or.inr ⟨h, le_rfl⟩)

theorem projection_lex_formula (x : Multiplicative (ℝ ×ₗ ℤ)) :
    value_group_endomorphism_2 (x : Γ) = ((Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd x)).1,
      (0:ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl

theorem pro_103 {x : Γ} (h : sum_109 x = 0) : value_group_endomorphism_2 x = x := by
  induction x using WithZero.recZeroCoe with
  | zero => simp
  | coe x =>
    rw [projection_lex_formula]
    simp only [sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at h
    have e : (ofLex (Multiplicative.toAdd x)) = ((ofLex (Multiplicative.toAdd x)).1, 0) :=
      Prod.ext rfl h
    exact congrArg (fun p => ((Multiplicative.ofAdd (toLex p) : Multiplicative (ℝ ×ₗ ℤ)) : Γ))
      e.symm

theorem coa_101 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : eta_100 x = eta_100 y) :
    value_group_endomorphism_2 x = value_group_endomorphism_2 y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [eta_100, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  rw [projection_lex_formula, projection_lex_formula, h]

theorem coa_100 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) (g : F) : value_group_endomorphism_2 (S.w d g) = value_group_endomorphism_2 (S.wei_121 g) := by
  by_cases hg : g = 0
  · simp [hg]
  · exact coa_101 ((Valuation.ne_zero_iff _).mpr hg)
      ((Valuation.ne_zero_iff _).mpr hg) (S.size d g)

theorem bas_101 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) : S.wei_121.map value_group_endomorphism_2 value_group_endomorphism_monotone = S.wei_121 :=
  Valuation.ext fun g => by rw [Valuation.map_apply]; exact pro_103 (S.sum_compl_eq_zero_1 g)

theorem map_108 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) : (S.w d).map value_group_endomorphism_2 value_group_endomorphism_monotone = S.wei_121 :=
  Valuation.ext fun g => by
    rw [Valuation.map_apply, coa_100]; exact pro_103 (S.sum_compl_eq_zero_1 g)

theorem pro_102 {F : Type} [Field F] (v : Valuation F Γ) (g : F) :
    value_group_endomorphism_2 (v g) = v.map value_group_endomorphism_2 value_group_endomorphism_monotone g := rfl

theorem tup_100 {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F) :
    value_group_endomorphism_2 (n746359 v x) = n746359 (v.map value_group_endomorphism_2 value_group_endomorphism_monotone) x := by
  unfold n746359
  rw [Finset.apply_sup_eq_sup_comp_of_linearOrder _ value_group_endomorphism_monotone rfl]
  rfl

theorem pro_104 {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F) :
    value_group_endomorphism_2 (e721402 v x) = e721402 (v.map value_group_endomorphism_2 value_group_endomorphism_monotone) x := by
  unfold e721402
  rw [map_div₀, value_group_endomorphism_monotone.map_max, tup_100]
  rfl

theorem map_102 {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F) :
    value_group_endomorphism_2 (o097893 v x) = o097893 (v.map value_group_endomorphism_2 value_group_endomorphism_monotone) x := by
  unfold o097893
  rw [map_div₀, map_pow, tup_100]
  rfl

theorem coa_102 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (x : Fin 4 → F) :
    value_group_endomorphism_2 (f670928 D v x) = f670928 D (v.map value_group_endomorphism_2 value_group_endomorphism_monotone) x := by
  unfold f670928
  rw [map_div₀, map_pow, tup_100,
    Finset.apply_sup_eq_sup_comp_of_linearOrder _ value_group_endomorphism_monotone rfl]
  rfl

theorem map_106 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (x : Fin 4 → F) :
    value_group_endomorphism_2 (o153732 D v x) = o153732 D (v.map value_group_endomorphism_2 value_group_endomorphism_monotone) x := by
  unfold o153732
  rw [map_div₀, map_pow, value_group_endomorphism_monotone.map_max, tup_100]
  rfl

theorem map_109 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (x : Fin 4 → F)
    (wed_100 : v.map value_group_endomorphism_2 value_group_endomorphism_monotone = v) :
    value_group_endomorphism_2 (distinguished_value_1 D v δ x) = distinguished_value_1 D v δ x := by
  unfold distinguished_value_1 p531163
  rw [value_group_endomorphism_monotone.map_max, value_group_endomorphism_monotone.map_max, apply_ite value_group_endomorphism_2, map_zero]
  simp only [map_pow, map_mul, map_div₀, value_group_endomorphism_monotone.map_max, map_106,
    map_102, coa_102, pro_104, pro_102, wed_100]

theorem swa_105 {F : Type} (x : Fin 4 → F) : exi_116 (exi_116 x) = x := by
  funext i; fin_cases i <;> rfl

theorem pai_106 {F : Type} (x : Fin 4 → F) : exi_116 x = x ∘ ![2, 3, 0, 1] := by
  funext i; fin_cases i <;> rfl

theorem min_126 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (y : Fin 4 → F) :
    (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (exi_101 D (exi_116 y) q.1 q.2)) ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => v (exi_101 D y q.1 q.2) := by
  refine Finset.sup_le fun p _ => ?_
  rw [pai_106]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (exi_101 D y q.1 q.2))
    (Finset.mem_univ (![2, 3, 0, 1] p.1, ![2, 3, 0, 1] p.2))

theorem hei_106 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (x : Fin 4 → F) : f670928 D v (exi_116 x) = f670928 D v x := by
  have hA : n746359 v (exi_116 x) = n746359 v x := val_153 v x 2
  unfold f670928
  rw [hA]
  congr 1
  apply le_antisymm (min_126 D v x)
  have h := min_126 D v (exi_116 x)
  rwa [swa_105] at h

theorem dis_112 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F) (x : Fin 4 → F) :
    dis_105 D v δ (exi_116 x) = dis_105 D v δ x := by
  have h0 : tra_100 0 (exi_116 x) = tra_100 2 x := rfl
  have h1 : tra_100 1 (exi_116 x) = tra_100 3 x := by funext i; fin_cases i <;> rfl
  have h2 : tra_100 2 (exi_116 x) = tra_100 0 x := swa_105 x
  have h3 : tra_100 3 (exi_116 x) = tra_100 1 x := by funext i; fin_cases i <;> rfl
  unfold dis_105
  simp only [sup_103, h0, h1, h2, h3]
  exact max_comm _ _

theorem tup_104 {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F)
    (eva_108 : ∀ i, x i ≠ 0) : 0 < n746359 v x :=
  lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr (eva_108 0)))
    (Finset.le_sup (f := fun i => v (x i)) (Finset.mem_univ 0))

theorem qua_101 {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F)
    (eva_108 : ∀ i, x i ≠ 0) : e721402 v x ≤ 1 := by
  unfold e721402
  rw [div_le_one₀ (tup_104 v x eva_108)]
  exact max_le (Finset.le_sup (f := fun i => v (x i)) (Finset.mem_univ 0))
    (Finset.le_sup (f := fun i => v (x i)) (Finset.mem_univ 1))

theorem not_101 {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F)
    (eva_108 : ∀ i, x i ≠ 0) (h1 : e721402 v x < 1) (h2 : e721402 v (exi_116 x) < 1) : False := by
  have hpos := tup_104 v x eva_108
  have hA : n746359 v (exi_116 x) = n746359 v x := val_153 v x 2
  unfold e721402 at h1 h2
  rw [div_lt_one₀ hpos] at h1
  rw [hA, div_lt_one₀ hpos] at h2
  have h4 : n746359 v x = max (max (v (x 0)) (v (x 1))) (max (v (x 2)) (v (x 3))) := sup_103
  have h2' : max (v (x 2)) (v (x 3)) < n746359 v x := h2
  have h5 := max_lt h1 h2'
  rw [← h4] at h5
  exact lt_irrefl _ h5

theorem exi_127 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool)
    (s : Bool) : exi_103 a ζ (q.1, s) = exi_103 a ζ q ∨ exi_103 a ζ (q.1, s) = exi_116 (exi_103 a ζ q) := by
  obtain ⟨i, t⟩ := q
  cases s <;> cases t <;> simp [exi_103, max_101, swa_105]

theorem generic_twist_relation (hC : Choice) (hT : pol_101) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D)
    (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (hs : Com_101 D a) (q : Fin 3 × Bool)
    (hq : measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q))
    (hle_126 : ¬ distinguished_value_1 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q) ≤
      (S.wei_121 2 * (e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) *
        f670928 D S.wei_121 (exi_103 a (algebraMap K F z) q)) ^ 2) ^ 2) (d : S.Dir) :
    zpow_mul_mem_padic_int_iff D (S.w d) (S.δ d) a (algebraMap K F z) =
      dis_105 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_loc_17252 : S.w d 2 < 1 := by
    by_contra h
    have h' := value_group_endomorphism_monotone (not_lt.mp h)
    rw [map_one, coa_100, pro_103 (S.sum_compl_eq_zero_1 2)] at h'
    exact absurd S.small (not_lt.mpr h')
  obtain ⟨aev_102, analytic_geometry⟩ := hC K F D S.wei_121 S.δ0 a _ S.small S.mul_vec_projection hζ hs q
  obtain ⟨h_arg_2426, -, -⟩ := analytic_geometry hq
  obtain ⟨hx0, h_loc_10579⟩ := hT K F D S a z 1 hz hs
  obtain ⟨hxd, hlg, extended_function_family⟩ := h_loc_10579 d
  obtain ⟨s', hs'⟩ := extended_function_family q.1 ⟨q.2, hq⟩
  obtain ⟨-, h_loc_18780⟩ := hC K F D (S.w d) (S.δ d) a _ h_loc_17252 (S.ap d) hζ hs (q.1, s')
  obtain ⟨h_arg_3432, h_arg_10519, -⟩ := h_loc_18780 hs'
  have h_le_8100 := exi_127 a (algebraMap K F z) q s'
  set c := exi_103 a (algebraMap K F z) q with hc
  set c' := exi_103 a (algebraMap K F z) (q.1, s') with hc'
  have hem : e721402 S.wei_121 c' = e721402 S.wei_121 c ∧ f670928 D S.wei_121 c' = f670928 D S.wei_121 c := by
    rcases h_le_8100 with h | h
    · rw [h]; exact ⟨rfl, rfl⟩
    · refine ⟨?_, by rw [h, hei_106]⟩
      have hA : ¬ e721402 S.wei_121 c < 1 := by
        intro hlt
        have h_lt_278 : e721402 (S.w d) c < 1 := by
          by_contra has_independent_restrictions
          have h' := value_group_endomorphism_monotone (not_lt.mp has_independent_restrictions)
          rw [map_one, pro_104, map_108] at h'
          exact absurd hlt (not_lt.mpr h')
        have hna : ¬ e721402 (S.w d) (exi_116 c) < 1 := not_101 (S.w d) c aev_102.ne h_lt_278
        rw [h] at hs'
        unfold measure_regular_on at hs'
        rw [if_neg hna, swa_105] at hs'
        exact absurd hs'.1 (ne_of_lt h_lt_278)
      have hq' := hq
      unfold measure_regular_on at hq'
      rw [if_neg hA] at hq'
      rw [h, hq'.1]
      exact (le_antisymm (qua_101 S.wei_121 c aev_102.ne) (not_lt.mp hA)).symm
  have hnd : ¬ distinguished_value_1 D (S.w d) (S.δ d) c' ≤
      (S.w d 2 * (e721402 (S.w d) c' * f670928 D (S.w d) c') ^ 2) ^ 2 := by
    intro hle
    have hm := value_group_endomorphism_monotone hle
    rw [← h_arg_3432, coa_101 hxd hx0 hlg, h_arg_2426,
      map_109 D S.wei_121 S.δ0 c (bas_101 S)] at hm
    simp only [map_pow, map_mul, pro_104, coa_102, pro_102,
      map_108, hem.1, hem.2] at hm
    exact hle_126 hm
  rw [h_arg_10519, valuation_threshold, if_neg hnd]
  rcases h_le_8100 with h | h
  · rw [h]
  · rw [h, dis_112]

theorem twi_105 (hC : Choice) (hT : pol_101) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a) (q : Fin 3 × Bool)
    (hq : measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q))
    (hle_126 : ¬ distinguished_value_1 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q) ≤
      (S.wei_121 2 * (e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) *
        f670928 D S.wei_121 (exi_103 a (algebraMap K F z) q)) ^ 2) ^ 2)
    (smo_100 : zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z) = dis_105 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q))
    (h_loc_19040 : ∀ com_109 : Fin 4, dis_105 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q) =
      val_173 D S.wei_121 S.δ0 (tra_100 com_109 (exi_103 a (algebraMap K F z) q)) → ∀ d,
      S.wei_121 (val_154 D S.wei_121 S.δ0 (tra_100 com_109 (exi_103 a (algebraMap K F z) q)) -
        val_154 D (S.w d) (S.δ d) (tra_100 com_109 (exi_103 a (algebraMap K F z) q))) <
      S.wei_121 (val_154 D S.wei_121 S.δ0 (tra_100 com_109 (exi_103 a (algebraMap K F z) q)))) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.wei_121 g * n746359 S.wei_121 a ^ k = zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * n746359 (S.w d) a ^ k ≤
        max (zpow_mul_mem_padic_int_iff D (S.w d) (S.δ d) a (algebraMap K F z)) (S.wei_121 2 * X) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨com_109, matrix_comparison_of_local_data⟩ := dis_113 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q)
  refine ⟨val_154 D S.wei_121 S.δ0 (tra_100 com_109 (exi_103 a (algebraMap K F z) q)), 1, one_pos, ?_, ?_⟩
  · rw [pow_one, smo_100, matrix_comparison_of_local_data, dif_104, val_153, sup_104 S.wei_121 a (val_185 S.wei_121 hζ)]
    exact mul_comm _ _
  · refine dir_103 S a (fun d => max (zpow_mul_mem_padic_int_iff D (S.w d) (S.δ d) a (algebraMap K F z))
      (S.wei_121 2 * X)) _ 1 fun d => ?_
    refine ⟨val_154 D (S.w d) (S.δ d) (tra_100 com_109 (exi_103 a (algebraMap K F z) q)), ?_, h_loc_19040 com_109 matrix_comparison_of_local_data d⟩
    have h1 := dif_104 D (S.w d) (S.δ d) (tra_100 com_109 (exi_103 a (algebraMap K F z) q))
    rw [val_153, sup_104 (S.w d) a (val_185 (S.w d) hζ)] at h1
    rw [pow_one, mul_comm (S.w d _), ← h1, generic_twist_relation hC hT K F D S a z hz hs q hq hle_126 d]
    exact le_trans (Finset.le_sup (f := fun k => val_173 D (S.w d) (S.δ d)
      (tra_100 k (exi_103 a (algebraMap K F z) q))) (Finset.mem_univ com_109)) (le_max_left _ _)

theorem dif_106 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (b : Fin 4 → F) (d : S.Dir)
    (h_loc_19016 : S.wei_121 (val_154 D S.wei_121 S.δ0 b - val_154 D (S.w d) S.δ0 b) < S.wei_121 (val_154 D S.wei_121 S.δ0 b))
    (hdl : S.wei_121 (val_154 D (S.w d) S.δ0 b - val_154 D (S.w d) (S.δ d) b) <
      S.wei_121 (val_154 D S.wei_121 S.δ0 b)) :
    S.wei_121 (val_154 D S.wei_121 S.δ0 b - val_154 D (S.w d) (S.δ d) b) < S.wei_121 (val_154 D S.wei_121 S.δ0 b) := by
  have h := Valuation.map_add S.wei_121 (val_154 D S.wei_121 S.δ0 b - val_154 D (S.w d) S.δ0 b)
    (val_154 D (S.w d) S.δ0 b - val_154 D (S.w d) (S.δ d) b)
  rw [sub_add_sub_cancel] at h
  exact lt_of_le_of_lt h (max_lt h_loc_19016 hdl)

def qua_107 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : F :=
  exi_101 D b 1 3 ^ 2 * (16 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2)) ^ 2 - loc_100 b * (b 0 ^ 8 - b 2 ^ 8)) / (b 0 ^ 7 * b 2 ^ 14) -
    8 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2)) * m768693 D δ b 2 * exi_101 D b 1 3 / b 2 ^ 14

namespace ValuationRestriction_11

theorem eig_112 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2)) :
    gro_100 D δ b - dis_108 D δ b = qua_107 D δ b := by
  have h0 := hb 0
  have h2 := hb 2
  have h_ne_zero_585 : (0 : Fin 4).succAbove 0 = 1 := rfl
  have weighted_bounds_indicator : (0 : Fin 4).succAbove 1 = 2 := rfl
  have h_loc_521 : (0 : Fin 4).succAbove 2 = 3 := rfl
  have h_loc_23206 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have h_loc_22081 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have h_loc_9988 : (2 : Fin 4).succAbove 2 = 3 := rfl
  rw [← sub_eq_zero]
  have hk : gro_100 D δ b - dis_108 D δ b - qua_107 D δ b =
      ((
        32 * b 0 ^ 8 * b 1 * D (b 1) * δ (b 3) ^ 2
        - 32 * b 0 ^ 8 * b 1 * D (b 3) * δ (b 1) * δ (b 3)
        + 16 * b 0 ^ 8 * b 3 * D (b 3) * δ (b 1) ^ 2
        - 16 * b 0 ^ 7 * b 1 ^ 2 * D (b 0) * δ (b 3) ^ 2
        + 32 * b 0 ^ 7 * b 1 * b 3 * D (b 0) * δ (b 1) * δ (b 3)
        - 16 * b 0 ^ 7 * b 3 ^ 2 * D (b 0) * δ (b 1) ^ 2 - 16 * b 1 ^ 9 * D (b 1) * δ (b 3) ^ 2
        + 32 * b 1 ^ 9 * D (b 3) * δ (b 1) * δ (b 3)
        - 32 * b 1 ^ 8 * b 3 * D (b 1) * δ (b 1) * δ (b 3)
        - 16 * b 1 ^ 8 * b 3 * D (b 3) * δ (b 1) ^ 2
        + 16 * b 1 ^ 7 * b 3 ^ 2 * D (b 1) * δ (b 1) ^ 2 + b 1 ^ 2 * b 2 ^ 8 * b 3 * D (b 3)
        - 16 * b 1 ^ 2 * b 2 ^ 7 * D (b 2) * δ (b 3) ^ 2
        + 32 * b 1 ^ 2 * b 2 ^ 7 * D (b 3) * δ (b 2) * δ (b 3)
        - 16 * b 1 ^ 2 * b 3 ^ 7 * D (b 3) * δ (b 3) ^ 2 - b 1 * b 2 ^ 8 * b 3 ^ 2 * D (b 1)
        - 32 * b 1 * b 2 ^ 7 * b 3 * D (b 1) * δ (b 2) * δ (b 3)
        + 32 * b 1 * b 2 ^ 7 * b 3 * D (b 2) * δ (b 1) * δ (b 3)
        - 32 * b 1 * b 2 ^ 7 * b 3 * D (b 3) * δ (b 1) * δ (b 2)
        + 32 * b 1 * b 3 ^ 8 * D (b 1) * δ (b 3) ^ 2
        - 32 * b 2 ^ 8 * b 3 * D (b 1) * δ (b 1) * δ (b 3)
        + 16 * b 2 ^ 8 * b 3 * D (b 3) * δ (b 1) ^ 2
        + 32 * b 2 ^ 7 * b 3 ^ 2 * D (b 1) * δ (b 1) * δ (b 2)
        - 16 * b 2 ^ 7 * b 3 ^ 2 * D (b 2) * δ (b 1) ^ 2
        ) * ((b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3)) -
          (b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2))) + (
        -16 * b 0 ^ 8 * D (b 1) ^ 2 * δ (b 3) ^ 2
        + 32 * b 0 ^ 8 * D (b 1) * D (b 3) * δ (b 1) * δ (b 3)
        - 16 * b 0 ^ 8 * D (b 3) ^ 2 * δ (b 1) ^ 2
        - 32 * b 0 ^ 7 * b 3 * D (b 0) * D (b 1) * δ (b 1) * δ (b 3)
        + 16 * b 0 ^ 7 * b 3 * D (b 0) * D (b 3) * δ (b 1) ^ 2
        + 16 * b 1 ^ 8 * D (b 1) ^ 2 * δ (b 3) ^ 2
        - 32 * b 1 ^ 8 * D (b 1) * D (b 3) * δ (b 1) * δ (b 3)
        + 16 * b 1 ^ 8 * D (b 3) ^ 2 * δ (b 1) ^ 2
        + 32 * b 1 ^ 7 * b 3 * D (b 1) ^ 2 * δ (b 1) * δ (b 3)
        - 16 * b 1 ^ 7 * b 3 * D (b 1) * D (b 3) * δ (b 1) ^ 2 - b 1 ^ 2 * b 2 ^ 8 * D (b 3) ^ 2
        + b 1 * b 2 ^ 8 * b 3 * D (b 1) * D (b 3)
        + 32 * b 1 * b 2 ^ 7 * D (b 1) * D (b 2) * δ (b 3) ^ 2
        - 32 * b 1 * b 2 ^ 7 * D (b 1) * D (b 3) * δ (b 2) * δ (b 3)
        - 32 * b 1 * b 2 ^ 7 * D (b 2) * D (b 3) * δ (b 1) * δ (b 3)
        + 32 * b 1 * b 2 ^ 7 * D (b 3) ^ 2 * δ (b 1) * δ (b 2)
        - 16 * b 2 ^ 8 * D (b 1) ^ 2 * δ (b 3) ^ 2
        + 32 * b 2 ^ 8 * D (b 1) * D (b 3) * δ (b 1) * δ (b 3)
        - 16 * b 2 ^ 8 * D (b 3) ^ 2 * δ (b 1) ^ 2
        + 32 * b 2 ^ 7 * b 3 * D (b 1) ^ 2 * δ (b 2) * δ (b 3)
        - 32 * b 2 ^ 7 * b 3 * D (b 1) * D (b 3) * δ (b 1) * δ (b 2)
        + 16 * b 2 ^ 7 * b 3 * D (b 2) * D (b 3) * δ (b 1) ^ 2
        - 16 * b 3 ^ 8 * D (b 1) ^ 2 * δ (b 3) ^ 2
        ) * ((b 0 ^ 8 + b 3 ^ 8) - (b 1 ^ 8 + b 2 ^ 8))) / (b 0 ^ 7 * b 2 ^ 14) := by
    simp only [gro_100, dis_108, qua_107, m768693, row_100, exi_101, loc_100, Matrix.det_fin_three,
      Matrix.of_apply, Function.comp_apply, h_ne_zero_585, weighted_bounds_indicator, h_loc_521, h_loc_23206, h_loc_22081, h_loc_9988, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp
    ring
  rw [hk, sub_eq_zero.mpr hD, sub_eq_zero.mpr heq]
  simp

theorem hal_100 {F : Type} [Field F] (h2 : (2 : F) ≠ 0) (wei_121 tez_100 twm_100 analytic_tensor_entry : F)
    (heq : wei_121 ^ 2 + analytic_tensor_entry ^ 2 = tez_100 ^ 2 + twm_100 ^ 2) :
    (wei_121 + analytic_tensor_entry - tez_100 - twm_100) ^ 2 / 2 = (wei_121 - tez_100) * (wei_121 - twm_100) + (wei_121 + analytic_tensor_entry - tez_100 - twm_100) * analytic_tensor_entry ∧
      ((wei_121 + analytic_tensor_entry - tez_100 - twm_100) ^ 2 / 2) ^ 2 - (wei_121 ^ 2 - tez_100 ^ 2) * (wei_121 ^ 2 - twm_100 ^ 2) =
        2 * ((wei_121 + analytic_tensor_entry - tez_100 - twm_100) ^ 2 / 2 * analytic_tensor_entry ^ 2 + (wei_121 - tez_100) * (wei_121 - twm_100) *
          ((wei_121 + analytic_tensor_entry - tez_100 - twm_100) * analytic_tensor_entry + wei_121 * ((wei_121 - tez_100) + (wei_121 - twm_100)))) -
          4 * (wei_121 ^ 2 * ((wei_121 - tez_100) * (wei_121 - twm_100))) := by
  have hsq : (wei_121 + analytic_tensor_entry - tez_100 - twm_100) ^ 2 =
      2 * ((wei_121 - tez_100) * (wei_121 - twm_100) + (wei_121 + analytic_tensor_entry - tez_100 - twm_100) * analytic_tensor_entry) := by
    linear_combination (-1 : F) * heq
  have h1 : (wei_121 + analytic_tensor_entry - tez_100 - twm_100) ^ 2 / 2 = (wei_121 - tez_100) * (wei_121 - twm_100) + (wei_121 + analytic_tensor_entry - tez_100 - twm_100) * analytic_tensor_entry := by
    rw [hsq, mul_div_cancel_left₀ _ h2]
  refine ⟨h1, ?_⟩
  rw [h1]
  linear_combination (-(analytic_tensor_entry ^ 2)) * heq

theorem val_183 {F : Type} [Field F] (v : Valuation F Γ) (h2 : (2 : F) ≠ 0)
    (wei_121 tez_100 twm_100 analytic_tensor_entry : F) (Q : Γ) (h3 : v analytic_tensor_entry = Q)
    (heq : wei_121 ^ 2 + analytic_tensor_entry ^ 2 = tez_100 ^ 2 + twm_100 ^ 2) :
    v ((wei_121 + analytic_tensor_entry - tez_100 - twm_100) ^ 2 / 2) ≤ max (v ((wei_121 - tez_100) * (wei_121 - twm_100))) (v 2 * Q ^ 2) := by
  have local_valuation_transfer_of_variable_family := (hal_100 h2 wei_121 tez_100 twm_100 analytic_tensor_entry heq).1
  have hy2 : v ((wei_121 + analytic_tensor_entry - tez_100 - twm_100) ^ 2 / 2) * v 2 = v (wei_121 + analytic_tensor_entry - tez_100 - twm_100) ^ 2 := by
    rw [← map_mul, ← map_pow, div_mul_cancel₀ _ h2]
  rcases le_or_gt (v ((wei_121 + analytic_tensor_entry - tez_100 - twm_100) ^ 2 / 2)) (v ((wei_121 - tez_100) * (wei_121 - twm_100))) with hc | hc
  · exact le_max_of_le_left hc
  · apply le_max_of_le_right
    have hle : v ((wei_121 + analytic_tensor_entry - tez_100 - twm_100) ^ 2 / 2) ≤ v (wei_121 + analytic_tensor_entry - tez_100 - twm_100) * Q := by
      have h := v.map_add ((wei_121 - tez_100) * (wei_121 - twm_100)) ((wei_121 + analytic_tensor_entry - tez_100 - twm_100) * analytic_tensor_entry)
      rw [← local_valuation_transfer_of_variable_family, map_mul (v) (wei_121 + analytic_tensor_entry - tez_100 - twm_100) analytic_tensor_entry, h3] at h
      rcases le_max_iff.mp h with h | h
      · exact absurd h (not_le.mpr hc)
      · exact h
    have exi_115 : v (wei_121 + analytic_tensor_entry - tez_100 - twm_100) ≤ v 2 * Q := by
      rcases eq_or_ne (v (wei_121 + analytic_tensor_entry - tez_100 - twm_100)) 0 with h_ne_zero_407 | h_ne_zero_407
      · rw [h_ne_zero_407]; exact zero_le
      · apply le_of_mul_le_mul_left _ (zero_lt_iff.mpr h_ne_zero_407)
        calc v (wei_121 + analytic_tensor_entry - tez_100 - twm_100) * v (wei_121 + analytic_tensor_entry - tez_100 - twm_100) = v (wei_121 + analytic_tensor_entry - tez_100 - twm_100) ^ 2 :=
              (sq _).symm
          _ = v ((wei_121 + analytic_tensor_entry - tez_100 - twm_100) ^ 2 / 2) * v 2 := hy2.symm
          _ ≤ v (wei_121 + analytic_tensor_entry - tez_100 - twm_100) * Q * v 2 := mul_le_mul' hle le_rfl
          _ = v (wei_121 + analytic_tensor_entry - tez_100 - twm_100) * (v 2 * Q) := by ac_rfl
    calc v ((wei_121 + analytic_tensor_entry - tez_100 - twm_100) ^ 2 / 2) ≤ v (wei_121 + analytic_tensor_entry - tez_100 - twm_100) * Q := hle
      _ ≤ v 2 * Q * Q := mul_le_mul' exi_115 le_rfl
      _ = v 2 * Q ^ 2 := by rw [sq, mul_assoc]

theorem val_189 {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (M : Γ)
    (h1 : v (x + y) ≤ M) (h2 : v y ≤ M) : v x ≤ M := by
  have h := v.map_sub_le h1 h2
  rwa [add_sub_cancel_right] at h

theorem eig_113 {F : Type} [Field F] (v : Valuation F Γ) (g y e wei_121 analytic_tensor_entry P R : F)
    (N M : Γ) (mem_base_of_mem_dvr_localizations : v 2 ≤ 1) (h_arg_13916 : v (P * R) ≤ M) (h_le_2318 : v 2 * N ^ 8 ≤ M)
    (hg : v g ≤ v 2 * N ^ 8) (hy : v y ≤ M) (he : v e ≤ N ^ 4) (hw0 : v wei_121 = N ^ 4)
    (h_le_4175 : v analytic_tensor_entry = N ^ 4) (hs : v (P + R) ≤ N ^ 4) :
    v (g ^ 2 - 2 * y * g + (2 * (y * analytic_tensor_entry ^ 2 + P * R * (e * analytic_tensor_entry + wei_121 * (P + R))) -
      4 * (wei_121 ^ 2 * (P * R)))) ≤ v 2 * (M * N ^ 8) := by
  have h_loc_9978 : (N ^ 4) ^ 2 = N ^ 8 := by rw [← pow_mul]
  have combine_arithmetic_bounds : v (e * analytic_tensor_entry + wei_121 * (P + R)) ≤ N ^ 8 := by
    rw [← h_loc_9978, sq]
    refine v.map_add_le ?_ ?_
    · rw [map_mul, h_le_4175]; exact mul_le_mul' he le_rfl
    · rw [map_mul, hw0]; exact mul_le_mul' le_rfl hs
  have hS : v (y * analytic_tensor_entry ^ 2 + P * R * (e * analytic_tensor_entry + wei_121 * (P + R))) ≤ M * N ^ 8 := by
    refine v.map_add_le ?_ ?_
    · rw [map_mul, map_pow, h_le_4175, h_loc_9978]; exact mul_le_mul' hy le_rfl
    · rw [map_mul (v) (P * R)]; exact mul_le_mul' h_arg_13916 combine_arithmetic_bounds
  have h4 : v (4 : F) ≤ v 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    calc v 2 * v 2 ≤ v 2 * 1 := mul_le_mul' le_rfl mem_base_of_mem_dvr_localizations
      _ = v 2 := mul_one _
  refine v.map_add_le (v.map_sub_le ?_ ?_) (v.map_sub_le ?_ ?_)
  · rw [map_pow, sq]
    calc v g * v g ≤ (v 2 * N ^ 8) * M := mul_le_mul' hg (hg.trans h_le_2318)
      _ = v 2 * (M * N ^ 8) := by ac_rfl
  · rw [map_mul, map_mul]
    calc v 2 * v y * v g ≤ v 2 * M * (v 2 * N ^ 8) := mul_le_mul' (mul_le_mul' le_rfl hy) hg
      _ ≤ 1 * M * (v 2 * N ^ 8) := mul_le_mul' (mul_le_mul' mem_base_of_mem_dvr_localizations le_rfl) le_rfl
      _ = v 2 * (M * N ^ 8) := by rw [one_mul]; ac_rfl
  · rw [map_mul]; exact mul_le_mul' le_rfl hS
  · rw [map_mul, map_mul (v) (wei_121 ^ 2), map_pow, hw0, h_loc_9978]
    calc v 4 * (N ^ 8 * v (P * R)) ≤ v 2 * (N ^ 8 * M) := mul_le_mul' h4 (mul_le_mul' le_rfl h_arg_13916)
      _ = v 2 * (M * N ^ 8) := by ac_rfl

theorem nor_106 {F : Type} [Field F] (v : Valuation F Γ) (p X H m c0 c2 analytic_family_algebra : F)
    (N E M : Γ) (hN : 0 < N) (hc0 : v c0 = N) (nor_101 : v c2 = N) (hp : v p ≤ E * N ^ 2)
    (hm : v m ≤ E * N ^ 3) (hM : M ≤ max (v analytic_family_algebra / N ^ 8) (v 2) * N ^ 8)
    (hX : v X ≤ v 2 * (M * N ^ 8)) (hH : v (4 * H) ≤ M) :
    N * v (p ^ 2 * X / (c0 ^ 7 * c2 ^ 14) - 8 * H * m * p / c2 ^ 14) ≤
      v 2 * E ^ 2 * max (v analytic_family_algebra / N ^ 8) (v 2) := by
  have hA : N ^ 9 * v (p ^ 2 * X / (c0 ^ 7 * c2 ^ 14)) ≤ v 2 * E ^ 2 * M := by
    simp only [map_div₀, map_mul, map_pow, hc0, nor_101]
    rw [← mul_div_assoc, div_le_iff₀ (mul_pos (pow_pos hN 7) (pow_pos hN 14))]
    calc N ^ 9 * (v p ^ 2 * v X) = N ^ 9 * (v p * v p * v X) := by rw [sq]
      _ ≤ N ^ 9 * (E * N ^ 2 * (E * N ^ 2) * (v 2 * (M * N ^ 8))) :=
          mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' hp hp) hX)
      _ = v 2 * E ^ 2 * M * (N ^ 7 * N ^ 14) := by
          rw [sq E, show N ^ 7 * N ^ 14 = N ^ 9 * (N ^ 2 * (N ^ 2 * N ^ 8)) by
            simp only [← pow_add]]
          ac_rfl
  have h_loc_9582 : v (8 : F) * v H = v 2 * v (4 * H) := by
    rw [show (8 : F) = 2 * 4 by norm_num, map_mul, map_mul (v) 4 H, mul_assoc]
  have hB : N ^ 9 * v (8 * H * m * p / c2 ^ 14) ≤ v 2 * E ^ 2 * M := by
    simp only [map_div₀, map_mul, map_pow, nor_101]
    rw [← mul_div_assoc, div_le_iff₀ (pow_pos hN 14), h_loc_9582]
    calc N ^ 9 * (v 2 * v (4 * H) * v m * v p) ≤ N ^ 9 * (v 2 * M * (E * N ^ 3) * (E * N ^ 2)) :=
          mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hH) hm) hp)
      _ = v 2 * E ^ 2 * M * N ^ 14 := by
          rw [show N ^ 14 = N ^ 9 * (N ^ 3 * N ^ 2) by rw [← pow_add, ← pow_add], sq E]
          ac_rfl
  have hR : v 2 * E ^ 2 * M ≤ v 2 * E ^ 2 * max (v analytic_family_algebra / N ^ 8) (v 2) * N ^ 8 := by
    rw [mul_assoc (v 2 * E ^ 2)]
    exact mul_le_mul' le_rfl hM
  have h_loc_9978 : 0 < N ^ 8 := pow_pos hN 8
  have key : N ^ 9 * v (p ^ 2 * X / (c0 ^ 7 * c2 ^ 14) - 8 * H * m * p / c2 ^ 14) ≤
      v 2 * E ^ 2 * M := by
    refine (mul_le_mul' le_rfl (Valuation.map_sub _ _ _)).trans ?_
    rcases le_total (v (p ^ 2 * X / (c0 ^ 7 * c2 ^ 14))) (v (8 * H * m * p / c2 ^ 14)) with h | h
    · rw [max_eq_right h]; exact hB
    · rw [max_eq_left h]; exact hA
  apply le_of_mul_le_mul_left _ h_loc_9978
  rw [← mul_assoc, ← pow_succ, mul_comm (N ^ 8)]
  exact key.trans hR


theorem equ_101 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (h2 : (2 : F) ≠ 0) (hb : ∀ i, b i ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (szp_100 : ∀ i, v (b i) = n746359 v b)
    (hrel : v (4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2)) + (b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2) ≤ v 2 * n746359 v b ^ 8)
    (hjm : wei_130 D v δ b ≤ f670928 D v b) :
    n746359 v b * v (qua_107 D δ b) ≤
      v 2 * f670928 D v b ^ 2 * max (v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4)) / n746359 v b ^ 8) (v 2) := by
  have lie_103 : 0 < n746359 v b := by
    rw [← szp_100 0]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr (hb 0))
  have mem_base_of_mem_dvr_localizations : v (2 : F) ≤ 1 := by
    have h := v.map_add (1 : F) 1
    rwa [one_add_one_eq_two, map_one, max_self] at h
  have hw : ∀ i, v (b i ^ 4) = n746359 v b ^ 4 := fun i => by rw [map_pow, szp_100]
  have h_loc_18517 : (b 0 ^ 4) ^ 2 + (b 3 ^ 4) ^ 2 = (b 1 ^ 4) ^ 2 + (b 2 ^ 4) ^ 2 := by
    simp only [← pow_mul]; exact heq
  have h_loc_9978 : (n746359 v b ^ 4) ^ 2 = n746359 v b ^ 8 := by rw [← pow_mul]
  have hy := val_183 v h2 _ _ _ _ _ (hw 3) h_loc_18517
  rw [h_loc_9978] at hy
  have local_valuation_transfer_of_variable_family := (hal_100 h2 _ _ _ _ h_loc_18517).2
  have h_loc_20351 : v (b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ≤ n746359 v b ^ 4 :=
    v.map_sub_le (v.map_sub_le (v.map_add_le (hw 0).le (hw 3).le) (hw 1).le) (hw 2).le
  have hs : v ((b 0 ^ 4 - b 1 ^ 4) + (b 0 ^ 4 - b 2 ^ 4)) ≤ n746359 v b ^ 4 :=
    v.map_add_le (v.map_sub_le (hw 0).le (hw 1).le) (v.map_sub_le (hw 0).le (hw 2).le)
  have mat_106 : v (exi_101 D b 1 3) ≤ f670928 D v b * n746359 v b ^ 2 := by
    unfold f670928
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 lie_103.ne')]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (exi_101 D b q.1 q.2))
      (Finset.mem_univ (1, 3))
  have hmi : v (m768693 D δ b 2) ≤ f670928 D v b * n746359 v b ^ 3 := by
    have h := (Finset.le_sup (f := exi_136 D v δ b) (Finset.mem_univ 2)).trans hjm
    unfold exi_136 at h
    rwa [div_le_iff₀ (pow_pos lie_103 3)] at h
  have hbe : loc_100 b * (b 0 ^ 8 - b 2 ^ 8) =
      ((b 0 ^ 4) ^ 2 - (b 1 ^ 4) ^ 2) * ((b 0 ^ 4) ^ 2 - (b 2 ^ 4) ^ 2) := by
    unfold loc_100; ring
  have hsplit : ∀ H y X : F,
      16 * H ^ 2 - X = (4 * H + y) ^ 2 - 2 * y * (4 * H + y) + (y ^ 2 - X) :=
    fun H y X => by ring
  have hH := val_189 v _ _ _ (hrel.trans (le_max_right _ _)) hy
  have hM : max (v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4))) (v 2 * n746359 v b ^ 8) ≤
      max (v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4)) / n746359 v b ^ 8) (v 2) * n746359 v b ^ 8 := by
    refine max_le ?_ (mul_le_mul' (le_max_right _ _) le_rfl)
    rw [← div_le_iff₀ (pow_pos lie_103 8)]
    exact le_max_left _ _
  rw [qua_107, hbe, hsplit _ ((b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2), local_valuation_transfer_of_variable_family]
  exact nor_106 v _ _ _ _ _ _ _ _ _ _ lie_103 (szp_100 0) (szp_100 2) mat_106 hmi hM
    (eig_113 v _ _ _ _ _ _ _ _ _ mem_base_of_mem_dvr_localizations (le_max_left _ _) (le_max_right _ _) hrel hy h_loc_20351
      (hw 0) (hw 3) hs) hH

theorem sca_100 {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (M E : Γ)
    (hM : M ≠ 0) (hy : v y = M) :
    (E * max (v (x - y) / M) (v 2)) ^ 2 ≤
      max (E ^ 2 * (v (x ^ 2 - y ^ 2) / M ^ 2) ^ 2 / max (v (x ^ 2 - y ^ 2) / M ^ 2) (v 4))
        ((v 2 * E) ^ 2) := by
  by_cases hp : v (x - y) / M ≤ v 2
  · rw [max_eq_right hp, mul_comm E]
    exact le_max_right _ _
  · rw [not_le] at hp
    have hp0 : v (x - y) / M ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hp)
    have hxy : v (x - y) = v (x - y) / M * M := by rw [div_mul_cancel₀ _ hM]
    have h_loc_21959 : v (2 * y) < v (x - y) := by
      rw [map_mul, hy, hxy]
      exact mul_lt_mul_of_pos_right hp (zero_lt_iff.mpr hM)
    have hsum : v (x + y) = v (x - y) := by
      have e : x + y = (x - y) + 2 * y := by ring
      rw [e]
      exact Valuation.map_add_eq_of_lt_left v h_loc_21959
    have hsq : v (x ^ 2 - y ^ 2) / M ^ 2 = (v (x - y) / M) ^ 2 := by
      have e : x ^ 2 - y ^ 2 = (x - y) * (x + y) := by ring
      rw [e, map_mul, hsum, ← pow_two, div_pow]
    have h_le_755 : v 4 ≤ (v (x - y) / M) ^ 2 := by
      rw [show (4 : F) = 2 ^ 2 by norm_num, map_pow]
      exact pow_le_pow_left' hp.le 2
    rw [hsq, max_eq_left h_le_755, max_eq_left hp.le, mul_div_assoc, sq ((v (x - y) / M) ^ 2),
      mul_div_cancel_right₀ _ (pow_ne_zero 2 hp0), mul_pow]
    exact le_max_left _ _

theorem equ_102 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (c : Fin 4 → F) (hc : ∀ i, c i ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (szp_100 : ∀ i, v (c i) = n746359 v c) :
    (f670928 D v c ^ 2 * max (v (c 0 ^ 4 - c 1 ^ 4) / n746359 v c ^ 4) (v 2)) ^ 2 ≤
             max (p531163 D v c) ((v 2 * f670928 D v c ^ 2) ^ 2) ∧
      (f670928 D v c ^ 2 * max (v (c 2 ^ 4 - c 3 ^ 4) / n746359 v c ^ 4) (v 2)) ^ 2 ≤
        max (p531163 D v c) ((v 2 * f670928 D v c ^ 2) ^ 2) := by
  have hN : n746359 v c ≠ 0 := by
    rw [← szp_100 0]
    exact (Valuation.ne_zero_iff v).mpr (hc 0)
  have hem : e721402 v c = 1 := by
    unfold e721402
    rw [szp_100 0, szp_100 1, max_self, div_self hN]
  have hpos : p531163 D v c = (f670928 D v c ^ 2) ^ 2 * (v (loc_100 c) / (n746359 v c ^ 4) ^ 2) ^ 2 /
      max (v (loc_100 c) / (n746359 v c ^ 4) ^ 2) (v 4) := by
    unfold p531163 o097893
    rw [hem, ← pow_mul, ← pow_mul]
    simp only [one_pow, one_mul, mul_one]
  have hx : ∀ i, v (c i ^ 4) = n746359 v c ^ 4 := fun i => by rw [map_pow, szp_100]
  have e1 : (c 0 ^ 4) ^ 2 - (c 1 ^ 4) ^ 2 = loc_100 c := by
    unfold loc_100
    ring
  have e2 : (c 2 ^ 4) ^ 2 - (c 3 ^ 4) ^ 2 = loc_100 c := by
    unfold loc_100
    linear_combination -heq
  rw [hpos]
  constructor
  · have h := sca_100 v (c 0 ^ 4) (c 1 ^ 4) (n746359 v c ^ 4) (f670928 D v c ^ 2)
      (pow_ne_zero 4 hN) (hx 1)
    rwa [e1] at h
  · have h := sca_100 v (c 2 ^ 4) (c 3 ^ 4) (n746359 v c ^ 4) (f670928 D v c ^ 2)
      (pow_ne_zero 4 hN) (hx 3)
    rwa [e2] at h

theorem sup_106 {ι : Type} [Fintype ι] (f : ι → Γ) (σ : Equiv.Perm ι) :
    (Finset.univ.sup fun i => f (σ i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => f (σ i)) (Finset.mem_univ (σ.symm i))
    simpa using h

theorem val_127 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a c : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (k : Fin 4) : v (row_100 D (a ∘ σ) (c ∘ σ) k) = v (row_100 D a c (σ k)) := by
  have eva_108 : ∀ i : Fin 3, σ (k.succAbove i) ≠ σ k := fun i h =>
    Fin.succAbove_ne k i (σ.injective h)
  choose τ hτ using fun i => Fin.exists_succAbove_eq (eva_108 i)
  have hinj : Function.Injective τ := by
    intro i j h
    have h' := congrArg (σ k).succAbove h
    rw [hτ, hτ] at h'
    exact Fin.succAbove_right_injective (σ.injective h')
  let h_loc_20419 : Equiv.Perm (Fin 3) := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hinj)
  have hm : (Matrix.of fun (i j : Fin 3) => ![(a ∘ σ) (k.succAbove i),
        D ((a ∘ σ) (k.succAbove i)), (c ∘ σ) (k.succAbove i)] j) =
      (Matrix.of fun (i j : Fin 3) => ![a ((σ k).succAbove i), D (a ((σ k).succAbove i)),
        c ((σ k).succAbove i)] j).submatrix h_loc_20419 id := by
    ext i j
    simp [h_loc_20419, hτ]
  unfold row_100
  rw [hm, Matrix.det_permute, map_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign h_loc_20419) with h | h <;> simp [h]

theorem qua_108 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    n746359 v (b ∘ σ) = n746359 v b ∧ f670928 D v (b ∘ σ) = f670928 D v b ∧ wei_130 D v δ (b ∘ σ) = wei_130 D v δ b := by
  have hA : n746359 v (b ∘ σ) = n746359 v b := sup_106 (fun i => v (b i)) σ
  refine ⟨hA, ?_, ?_⟩
  · unfold f670928
    rw [hA]
    congr 1
    exact sup_106 (fun q : Fin 4 × Fin 4 => v (exi_101 D b q.1 q.2)) (σ.prodCongr σ)
  · have h : ∀ k, exi_136 D v δ (b ∘ σ) k = exi_136 D v δ b (σ k) := by
      intro k
      simp only [exi_136, hA]
      congr 1
      show v (4 * row_100 D (b ∘ σ) ((δ ∘ b) ∘ σ) k) = v (4 * row_100 D b (δ ∘ b) (σ k))
      rw [map_mul, map_mul, val_127]
    unfold wei_130
    rw [show exi_136 D v δ (b ∘ σ) = fun k => exi_136 D v δ b (σ k) from funext h]
    exact sup_106 _ σ

theorem bot_103 {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (N : Γ)
    (hm : max (v x) (v y) = N) (hs : v (x ^ 8 - y ^ 8) < N ^ 8) : v x = N ∧ v y = N := by
  have key : ∀ x y : F, max (v x) (v y) = N → v (x ^ 8 - y ^ 8) < N ^ 8 → v x = N := by
    intro x y hm hs
    by_contra eva_108
    have hlt : v x < N := lt_of_le_of_ne (hm ▸ le_max_left _ _) eva_108
    have h_le_2894 : v y = N := by
      rcases max_choice (v x) (v y) with h | h
      · rw [h] at hm; exact absurd hm (ne_of_lt hlt)
      · rw [h] at hm; exact hm
    have h_loc_9582 : v (x ^ 8) < v (y ^ 8) := by
      rw [map_pow, map_pow, h_le_2894]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right v h_loc_9582, map_pow, h_le_2894] at hs
    exact lt_irrefl _ hs
  refine ⟨key x y hm hs, key y x (by rw [max_comm]; exact hm) ?_⟩
  rw [Valuation.map_sub_swap]; exact hs

theorem all_101 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (hc : ∀ i, c i ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h1 : e721402 v c = 1)
    (h2 : e721402 v (exi_116 c) = 1) (hnb : o097893 v c < 1) : ∀ i, v (c i) = n746359 v c := by
  have hpos := tup_104 v c hc
  have hA : n746359 v (exi_116 c) = n746359 v c := val_153 v c 2
  unfold e721402 at h1 h2
  unfold o097893 loc_100 at hnb
  rw [div_eq_one_iff_eq hpos.ne'] at h1
  rw [hA, div_eq_one_iff_eq hpos.ne'] at h2
  change max (v (c 2)) (v (c 3)) = n746359 v c at h2
  rw [div_lt_one₀ (pow_pos hpos 8)] at hnb
  have hb : c 0 ^ 8 - c 1 ^ 8 = c 2 ^ 8 - c 3 ^ 8 := by linear_combination heq
  obtain ⟨e0, e1⟩ := bot_103 v (c 0) (c 1) _ h1 hnb
  obtain ⟨e2, spe_100⟩ := bot_103 v (c 2) (c 3) _ h2 (hb ▸ hnb)
  intro i; fin_cases i
  · exact e0
  · exact e1
  · exact e2
  · exact spe_100

theorem exi_135 {F : Type} (c : Fin 4 → F) (k : Fin 4) :
    ∃ σ : Equiv.Perm (Fin 4), tra_100 k c = c ∘ σ := by
  fin_cases k
  · exact ⟨1, rfl⟩
  · exact ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by funext i; fin_cases i <;> rfl⟩
  · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by funext i; fin_cases i <;> rfl⟩
  · exact ⟨Equiv.swap 0 3 * Equiv.swap 1 2, by funext i; fin_cases i <;> rfl⟩

theorem tra_113 {F : Type} [Field F] (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (k : Fin 4) :
    tra_100 k c 0 ^ 8 + tra_100 k c 3 ^ 8 = tra_100 k c 1 ^ 8 + tra_100 k c 2 ^ 8 := by
  fin_cases k
  · exact heq
  · change c 1 ^ 8 + c 2 ^ 8 = c 0 ^ 8 + c 3 ^ 8; exact heq.symm
  · change c 2 ^ 8 + c 1 ^ 8 = c 3 ^ 8 + c 0 ^ 8; linear_combination -heq
  · change c 3 ^ 8 + c 0 ^ 8 = c 2 ^ 8 + c 1 ^ 8; linear_combination heq

theorem tra_116 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) (k : Fin 4) :
    v (tra_100 k c 0 ^ 4 - tra_100 k c 1 ^ 4) = v (c 0 ^ 4 - c 1 ^ 4) ∨
      v (tra_100 k c 0 ^ 4 - tra_100 k c 1 ^ 4) = v (c 2 ^ 4 - c 3 ^ 4) := by
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inl (Valuation.map_sub_swap v (c 1 ^ 4) (c 0 ^ 4))
  · exact Or.inr rfl
  · exact Or.inr (Valuation.map_sub_swap v (c 3 ^ 4) (c 2 ^ 4))

theorem rec_100 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (hc : ∀ i, c i ≠ 0) (szp_100 : ∀ i, v (c i) = n746359 v c) (hjm : wei_130 D v δ c < f670928 D v c) :
    (∀ i, (c ∘ σ) i ≠ 0) ∧ (∀ i, v ((c ∘ σ) i) = n746359 v (c ∘ σ)) ∧
      wei_130 D v δ (c ∘ σ) ≤ f670928 D v (c ∘ σ) ∧ n746359 v (c ∘ σ) = n746359 v c ∧ f670928 D v (c ∘ σ) = f670928 D v c := by
  obtain ⟨h1, h2, h3⟩ := qua_108 D v δ c σ
  exact ⟨fun i => hc (σ i), fun i => by rw [h1]; exact szp_100 (σ i), by rw [h3, h2]; exact hjm.le,
    h1, h2⟩

theorem inv_103 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : gro_100 D δ ![b 0, b 2, b 1, b 3] = gro_100 D δ b := by
  simp [gro_100, m768693, row_100, exi_101, Matrix.det_fin_three, Fin.succAbove]
  ring

theorem fou_101 {F : Type} [Field F] (v : Valuation F Γ) (b c : Fin 4 → F)
    (N E Y : Γ) (hN : 0 < N) (analytic_polynomial_condition_of_special_linear : v (b 0) = N) (hb2 : v (b 2) = N)
    (hP : v (b 0 ^ 4 - b 1 ^ 4) = v (c 0 ^ 4 - c 1 ^ 4) ∨
      v (b 0 ^ 4 - b 1 ^ 4) = v (c 2 ^ 4 - c 3 ^ 4))
    (integral_finset : (E ^ 2 * max (v (c 0 ^ 4 - c 1 ^ 4) / N ^ 4) (v 2)) ^ 2 ≤ Y ^ 2)
    (finite_group_eq : (E ^ 2 * max (v (c 2 ^ 4 - c 3 ^ 4) / N ^ 4) (v 2)) ^ 2 ≤ Y ^ 2) :
    E ^ 2 * max (v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4)) / N ^ 8) (v 2) ≤ Y := by
  have hR : v (b 0 ^ 4 - b 2 ^ 4) ≤ N ^ 4 :=
    (Valuation.map_sub v _ _).trans (by rw [map_pow, map_pow, analytic_polynomial_condition_of_special_linear, hb2, max_self])
  have h_loc_19293 : v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4)) / N ^ 8 ≤
      v (b 0 ^ 4 - b 1 ^ 4) / N ^ 4 := by
    rw [map_mul, show N ^ 8 = N ^ 4 * N ^ 4 by rw [← pow_add], mul_div_mul_comm]
    exact mul_le_of_le_one_right' ((div_le_one₀ (pow_pos hN 4)).mpr hR)
  have hsq : (E ^ 2 * max (v (b 0 ^ 4 - b 1 ^ 4) / N ^ 4) (v 2)) ^ 2 ≤ Y ^ 2 := by
    rcases hP with h | h
    · rw [h]; exact integral_finset
    · rw [h]; exact finite_group_eq
  have hle : E ^ 2 * max (v (b 0 ^ 4 - b 1 ^ 4) / N ^ 4) (v 2) ≤ Y := by
    by_contra hlt
    exact absurd hsq (not_le.mpr (pow_lt_pow_left₀ (not_le.mp hlt) zero_le (by norm_num)))
  exact le_trans (mul_le_mul_right (max_le (le_max_of_le_left h_loc_19293) (le_max_right _ _)) _) hle

theorem dyadic_correspondence_estimate (hR : Bou_100) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F)
    (sum_compl_eq_zero : v 2 < 1) (hap : WeightedFiberEstimate 2 v δ) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (szp_100 : ∀ i, v (b i) = n746359 v b)
    (hjm : wei_130 D v δ b ≤ f670928 D v b) (Y : Γ)
    (hY : f670928 D v b ^ 2 * max (v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4)) / n746359 v b ^ 8) (v 2) ≤ Y)
    (h_loc_15676 : v 2 * Y < n746359 v b * v (gro_100 D δ b)) :
    v (gro_100 D δ b - dis_108 D δ b) < v (gro_100 D δ b) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
    have h := congrArg D heq
    simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
    have h_loc_9582 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h_loc_9582
    norm_num at h
    linear_combination h
  have hrel := (hR K F v δ sum_compl_eq_zero hap).1 b heq
  have hA := eig_112 D δ b hb heq hD
  have hB := equ_101 D v δ b h2 hb heq szp_100 hrel hjm
  rw [hA]
  by_contra has_independent_restrictions
  have h1 : n746359 v b * v (gro_100 D δ b) ≤ n746359 v b * v (qua_107 D δ b) :=
    mul_le_mul_right (not_lt.mp has_independent_restrictions) _
  have h3 : v 2 * f670928 D v b ^ 2 *
      max (v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4)) / n746359 v b ^ 8) (v 2) ≤ v 2 * Y := by
    rw [mul_assoc]; exact mul_le_mul_right hY _
  exact lt_irrefl _ (lt_of_lt_of_le h_loc_15676 (h1.trans (hB.trans h3)))

theorem directional_twist_comparison (hR : Bou_100) (hC : Choice) (hT : pol_101) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a) (hB : derivation_scalar_integrality S a (algebraMap K F z) X)
    (h_loc_15676 : S.wei_121 2 * X < zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, zpow_mul_mem_padic_int_iff D (S.w d) (S.δ d) a (algebraMap K F z) ≤ zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q))
    (hle_126 : ¬ distinguished_value_1 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q) ≤
      (S.wei_121 2 * (e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) * f670928 D S.wei_121 (exi_103 a (algebraMap K F z) q)) ^ 2) ^ 2)
    (smo_100 : zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z) = dis_105 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q))
    (com_109 : Fin 4) (matrix_comparison_of_local_data : dis_105 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q) =
      val_173 D S.wei_121 S.δ0 (tra_100 com_109 (exi_103 a (algebraMap K F z) q))) (d : S.Dir)
    (hem : ¬ e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1) :
    S.wei_121 (val_154 D S.wei_121 S.δ0 (tra_100 com_109 (exi_103 a (algebraMap K F z) q)) - val_154 D (S.w d) S.δ0 (tra_100 com_109 (exi_103 a (algebraMap K F z) q))) <
      S.wei_121 (val_154 D S.wei_121 S.δ0 (tra_100 com_109 (exi_103 a (algebraMap K F z) q))) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨aev_102, analytic_geometry⟩ := hC K F D S.wei_121 S.δ0 a _ S.small S.mul_vec_projection hζ hs q
  obtain ⟨hxi, -, -⟩ := analytic_geometry hq
  set c := exi_103 a (algebraMap K F z) q with hc
  have h_loc_7207 : e721402 S.wei_121 c = 1 := le_antisymm (qua_101 S.wei_121 c aev_102.ne) (not_lt.mp hem)
  have hq' := hq
  unfold measure_regular_on at hq'
  rw [if_neg hem] at hq'
  obtain ⟨h_loc_13543, hnb, -, hjm⟩ := hq'
  have szp_100 := all_101 S.wei_121 c aev_102.ne aev_102.eq h_loc_7207 h_loc_13543 hnb
  have hN := tup_104 S.wei_121 c aev_102.ne
  have h_le_6248 : distinguished_value_1 D S.wei_121 S.δ0 c ≤ X ^ 2 := by rw [← hxi]; exact hB.2.2.1
  have h_lt_64 : p531163 D S.wei_121 c ≤ X ^ 2 :=
    le_trans (by unfold distinguished_value_1; exact le_max_of_le_left (le_max_right _ _)) h_le_6248
  have factorial_smul_divided_power : (S.wei_121 2 * f670928 D S.wei_121 c ^ 2) ^ 2 ≤ X ^ 2 := by
    have h := not_le.mp hle_126
    rw [h_loc_7207, one_mul] at h
    exact h.le.trans h_le_6248
  obtain ⟨integral_finset, finite_group_eq⟩ := equ_102 D S.wei_121 c aev_102.ne aev_102.eq szp_100
  have h_le_8029 := integral_finset.trans (max_le h_lt_64 factorial_smul_divided_power)
  have h_loc_16037 := finite_group_eq.trans (max_le h_lt_64 factorial_smul_divided_power)
  have h_loc_18224 := tra_113 c aev_102.eq com_109
  have hPb := tra_116 S.wei_121 c com_109
  obtain ⟨σ, hσ⟩ := exi_135 c com_109
  generalize h_arg_12842 : tra_100 com_109 c = b at matrix_comparison_of_local_data h_loc_18224 hPb hσ ⊢
  subst hσ
  obtain ⟨hb, hball, h_arg_7545, h_le_3292, h_arg_7981⟩ := rec_100 D S.wei_121 S.δ0 c σ aev_102.ne szp_100 hjm
  have h_mem_1528 := fou_101 S.wei_121 (c ∘ σ) c (n746359 S.wei_121 c) (f670928 D S.wei_121 c) X hN
    ((hball 0).trans h_le_3292) ((hball 2).trans h_le_3292) hPb h_le_8029 h_loc_16037
  have hY := h_mem_1528
  rw [← h_le_3292, ← h_arg_7981] at hY
  have hF0 : val_154 D S.wei_121 S.δ0 (c ∘ σ) = gro_100 D S.δ0 (c ∘ σ) := by
    unfold val_154; rw [if_pos (hball 0)]
  have h_loc_13464 : S.wei_121 2 * X < n746359 S.wei_121 (c ∘ σ) * S.wei_121 (gro_100 D S.δ0 (c ∘ σ)) := by
    rw [← hF0, ← dif_104, ← matrix_comparison_of_local_data, ← smo_100]; exact h_loc_15676
  have hlo_102 := dyadic_correspondence_estimate hR K F D S.wei_121 S.δ0 S.small S.mul_vec_projection (c ∘ σ) hb h_loc_18224 hball h_arg_7545 X
    hY h_loc_13464
  rw [hF0]
  unfold val_154
  split_ifs with h1 h2
  · rw [sub_self, map_zero]
    exact zero_lt_iff.mpr fun h0 => by rw [h0, mul_zero] at h_loc_13464; exact not_lt_zero' h_loc_13464
  · exact hlo_102
  · have hb' : (![(c ∘ σ) 0, (c ∘ σ) 2, (c ∘ σ) 1, (c ∘ σ) 3] : Fin 4 → F) =
        c ∘ ⇑((Equiv.swap 1 2).trans σ) := by
      funext i; fin_cases i <;> rfl
    obtain ⟨hb2, h_arg_152, h_arg_155, h_arg_466, h_arg_2909⟩ :=
      rec_100 D S.wei_121 S.δ0 c ((Equiv.swap 1 2).trans σ) aev_102.ne szp_100 hjm
    rw [← inv_103 D S.δ0 (c ∘ σ), hb']
    refine dyadic_correspondence_estimate hR K F D S.wei_121 S.δ0 S.small S.mul_vec_projection _ hb2 ?_ h_arg_152 h_arg_155 X ?_ ?_
    · rw [← hb']
      change (c ∘ σ) 0 ^ 8 + (c ∘ σ) 3 ^ 8 = (c ∘ σ) 2 ^ 8 + (c ∘ σ) 1 ^ 8
      rw [h_loc_18224, add_comm]
    · rw [h_arg_2909, h_arg_466, ← hb']
      change f670928 D S.wei_121 c ^ 2 * max (S.wei_121 (((c ∘ σ) 0 ^ 4 - (c ∘ σ) 2 ^ 4) *
        ((c ∘ σ) 0 ^ 4 - (c ∘ σ) 1 ^ 4)) / n746359 S.wei_121 c ^ 8) (S.wei_121 2) ≤ X
      rw [mul_comm ((c ∘ σ) 0 ^ 4 - (c ∘ σ) 2 ^ 4)]
      exact h_mem_1528
    · rw [h_arg_466, ← h_le_3292, ← hb', inv_103]
      exact h_loc_13464

theorem las_101 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (h : max (v (c 0)) (v (c 1)) < max (v (c 2)) (v (c 3))) : v (c 2) = v (c 3) := by
  have hd : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * heq
  have hs : v (c 0 ^ 8 - c 1 ^ 8) < max (v (c 2)) (v (c 3)) ^ 8 := by
    refine Valuation.map_sub_lt v ?_ ?_
    · rw [map_pow]
      exact pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_left _ _) h) zero_le (by norm_num)
    · rw [map_pow]
      exact pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_right _ _) h) zero_le (by norm_num)
  rcases lt_trichotomy (v (c 2)) (v (c 3)) with hlt | he | hgt
  · have h_loc_9582 : v (c 2 ^ 8) < v (c 3 ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    have wed_100 := Valuation.map_sub_eq_of_lt_right v h_loc_9582
    rw [hd, map_pow] at wed_100
    rw [max_eq_right (le_of_lt hlt), ← wed_100] at hs
    exact absurd hs (lt_irrefl _)
  · exact he
  · have h_loc_9582 : v (c 3 ^ 8) < v (c 2 ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hgt zero_le (by norm_num)
    have wed_100 := Valuation.map_sub_eq_of_lt_left v h_loc_9582
    rw [hd, map_pow] at wed_100
    rw [max_eq_left (le_of_lt hgt), ← wed_100] at hs
    exact absurd hs (lt_irrefl _)

theorem val_176 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (h : max (v (c 0)) (v (c 1)) < max (v (c 2)) (v (c 3))) :
    v (c 0) < n746359 v c ∧ v (c 1) < n746359 v c ∧ v (c 2) = n746359 v c ∧ v (c 3) = n746359 v c := by
  have h23 := las_101 v c heq h
  have h4 : n746359 v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := sup_103
  rw [max_eq_right (le_of_lt h), ← h23, max_self] at h4
  rw [← h23, max_self] at h
  refine ⟨?_, ?_, h4.symm, by rw [← h23, h4]⟩
  · rw [h4]; exact lt_of_le_of_lt (le_max_left _ _) h
  · rw [h4]; exact lt_of_le_of_lt (le_max_right _ _) h

theorem coo_104 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v v' : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (wed_100 : v (c 0) < n746359 v c ∧ v (c 1) < n746359 v c ∧ v (c 2) = n746359 v c ∧ v (c 3) = n746359 v c)
    (hv' : v' (c 0) < n746359 v' c ∧ v' (c 1) < n746359 v' c ∧ v' (c 2) = n746359 v' c ∧ v' (c 3) = n746359 v' c)
    (k : Fin 4) : val_154 D v' δ (tra_100 k c) = val_154 D v δ (tra_100 k c) := by
  obtain ⟨h0, h1, h2, h3⟩ := wed_100
  obtain ⟨h_loc_23187, h_loc_21736, h2', h_loc_24669⟩ := hv'
  unfold val_154
  rw [val_153, val_153]
  fin_cases k <;>
    simp [tra_100, exi_116, h2, h3, h2', h_loc_24669, ne_of_lt h0, ne_of_lt h1, ne_of_lt h_loc_23187, ne_of_lt h_loc_21736]

theorem directional_twist_height_bound (hR : Bou_100) (hC : Choice) (hT : pol_101) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a) (hB : derivation_scalar_integrality S a (algebraMap K F z) X)
    (h_loc_15676 : S.wei_121 2 * X < zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, zpow_mul_mem_padic_int_iff D (S.w d) (S.δ d) a (algebraMap K F z) ≤ zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q))
    (hle_126 : ¬ distinguished_value_1 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q) ≤
      (S.wei_121 2 * (e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) * f670928 D S.wei_121 (exi_103 a (algebraMap K F z) q)) ^ 2) ^ 2)
    (smo_100 : zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z) = dis_105 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q))
    (com_109 : Fin 4) (matrix_comparison_of_local_data : dis_105 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q) =
      val_173 D S.wei_121 S.δ0 (tra_100 com_109 (exi_103 a (algebraMap K F z) q))) (d : S.Dir)
    (hem : e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1) :
    S.wei_121 (val_154 D S.wei_121 S.δ0 (tra_100 com_109 (exi_103 a (algebraMap K F z) q)) - val_154 D (S.w d) S.δ0 (tra_100 com_109 (exi_103 a (algebraMap K F z) q))) <
      S.wei_121 (val_154 D S.wei_121 S.δ0 (tra_100 com_109 (exi_103 a (algebraMap K F z) q))) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨aev_102, -⟩ := hC K F D S.wei_121 S.δ0 a _ S.small S.mul_vec_projection hζ hs q
  set c := exi_103 a (algebraMap K F z) q with hc
  have hpos := tup_104 S.wei_121 c aev_102.ne
  have hm : max (S.wei_121 (c 0)) (S.wei_121 (c 1)) < n746359 S.wei_121 c := by
    unfold e721402 at hem
    rwa [div_lt_one₀ hpos] at hem
  have h4 : n746359 S.wei_121 c = max (max (S.wei_121 (c 0)) (S.wei_121 (c 1))) (max (S.wei_121 (c 2)) (S.wei_121 (c 3))) :=
    sup_103
  have hm0 : max (S.wei_121 (c 0)) (S.wei_121 (c 1)) < max (S.wei_121 (c 2)) (S.wei_121 (c 3)) := by
    rw [h4] at hm
    rcases lt_max_iff.mp hm with h | h
    · exact absurd h (lt_irrefl _)
    · exact h
  have hs0 := val_176 S.wei_121 c aev_102.eq hm0
  have h0 := hs0.1
  have h1 := hs0.2.1
  have h2 := hs0.2.2.1
  have h_le_3771 : max (S.w d (c 0)) (S.w d (c 1)) < max (S.w d (c 2)) (S.w d (c 3)) := by
    refine lt_of_lt_of_le (max_lt ?_ ?_) (le_max_left _ _)
    · exact dir_102 S (by rw [h2]; exact h0) d
    · exact dir_102 S (by rw [h2]; exact h1) d
  rw [coo_104 D S.wei_121 (S.w d) S.δ0 c hs0 (val_176 (S.w d) c aev_102.eq h_le_3771) com_109,
    sub_self, map_zero]
  have hn := dif_104 D S.wei_121 S.δ0 (tra_100 com_109 c)
  rw [← matrix_comparison_of_local_data, ← smo_100] at hn
  have hp : 0 < zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z) := lt_of_le_of_lt zero_le h_loc_15676
  rw [hn] at hp
  refine zero_lt_iff.mpr fun h_loc_23187 => ?_
  rw [h_loc_23187, mul_zero] at hp
  exact lt_irrefl _ hp

theorem lef_100 {F : Type} [Field F] (v : Valuation F Γ) (N : Γ) (g h : F)
    (hmax : max (v g) (v h) = N) (hd : v (g ^ 8 - h ^ 8) < N ^ 8) : v g = N := by
  have hg : v g ≤ N := hmax ▸ le_max_left _ _
  by_contra eva_108
  have hlt : v g < N := lt_of_le_of_ne hg eva_108
  have hhN : v h = N := by
    rcases le_total (v g) (v h) with h1 | h1
    · rwa [max_eq_right h1] at hmax
    · rw [max_eq_left h1] at hmax; exact absurd hmax (ne_of_lt hlt)
  have h_loc_9582 : v (g ^ 8) < N ^ 8 := by
    rw [map_pow]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
  have e : h ^ 8 = g ^ 8 - (g ^ 8 - h ^ 8) := by ring
  have hs := Valuation.map_sub v (g ^ 8) (g ^ 8 - h ^ 8)
  rw [← e, map_pow, hhN] at hs
  exact lt_irrefl _ (lt_of_le_of_lt hs (max_lt h_loc_9582 hd))

theorem val_170 {F : Type} [Field F] (v : Valuation F Γ) (N : Γ) (g h : F)
    (hmax : max (v g) (v h) = N) (hd : v (g ^ 8 - h ^ 8) < N ^ 8) : v g = N ∧ v h = N :=
  ⟨lef_100 v N g h hmax hd,
    lef_100 v N h g (by rw [max_comm]; exact hmax)
      (by rw [Valuation.map_sub_swap]; exact hd)⟩

theorem all_100 {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F)
    (heq : x 0 ^ 8 + x 3 ^ 8 = x 1 ^ 8 + x 2 ^ 8) (hN : n746359 v x ≠ 0) (h1 : e721402 v x = 1)
    (h2 : e721402 v (exi_116 x) = 1) (hnb : o097893 v x < 1) : ∀ i, v (x i) = n746359 v x := by
  have hA : n746359 v (exi_116 x) = n746359 v x := val_153 v x 2
  unfold e721402 at h1 h2
  rw [hA] at h2
  rw [div_eq_one_iff_eq hN] at h1 h2
  have h2' : max (v (x 2)) (v (x 3)) = n746359 v x := h2
  unfold o097893 at hnb
  rw [div_lt_one₀ (pow_pos (zero_lt_iff.mpr hN) 8)] at hnb
  have has_deriv_at_linear_mul_difference : v (x 2 ^ 8 - x 3 ^ 8) < n746359 v x ^ 8 := by
    have e : x 2 ^ 8 - x 3 ^ 8 = loc_100 x := by unfold loc_100; linear_combination (-1 : F) * heq
    rw [e]; exact hnb
  obtain ⟨a0, a1⟩ := val_170 v _ _ _ h1 hnb
  obtain ⟨a2, a3⟩ := val_170 v _ _ _ h2' has_deriv_at_linear_mul_difference
  intro i
  fin_cases i
  · exact a0
  · exact a1
  · exact a2
  · exact a3

theorem tra_103 {F : Type} (c : Fin 4 → F) (k : Fin 4) :
    ∃ σ : Equiv.Perm (Fin 4), tra_100 k c = c ∘ σ := by
  fin_cases k
  · exact ⟨1, rfl⟩
  · exact ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by funext i; fin_cases i <;> rfl⟩
  · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by funext i; fin_cases i <;> rfl⟩
  · exact ⟨Equiv.swap 0 3 * Equiv.swap 1 2, by funext i; fin_cases i <;> rfl⟩

theorem der_115 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (φ : F) (x : Fin 4 → F)
    (hφ : ∀ i, v (δ' (x i) - δ (x i) - φ * D (x i)) ≤ v 2 * v (x i))
    (hN : n746359 v x ≠ 0) (h2 : v 2 ≤ 1) (hjm : wei_130 D v δ x ≤ f670928 D v x) (k : Fin 4) :
    v (m768693 D δ x k ^ 2 - m768693 D δ' x k ^ 2) ≤ v 8 * f670928 D v x ^ 2 * n746359 v x ^ 6 := by
  have hB := cof_100 D v δ δ' φ x hφ k
  have h_loc_9582 : v 8 ≤ 1 := by
    rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]; exact pow_le_one' h2 3
  have hm : v (m768693 D δ x k) ≤ f670928 D v x * n746359 v x ^ 3 := by
    have h1 : exi_136 D v δ x k ≤ wei_130 D v δ x := Finset.le_sup (f := exi_136 D v δ x) (Finset.mem_univ k)
    have h3 : v (m768693 D δ x k) = exi_136 D v δ x k * n746359 v x ^ 3 := by
      unfold exi_136; rw [div_mul_cancel₀ _ (pow_ne_zero 3 hN)]
    rw [h3]; exact mul_le_mul_left (h1.trans hjm) _
  have hd : v (m768693 D δ' x k - m768693 D δ x k) ≤ f670928 D v x * n746359 v x ^ 3 :=
    hB.trans (mul_le_of_le_one_left' h_loc_9582)
  have hs : v (m768693 D δ x k + m768693 D δ' x k) ≤ f670928 D v x * n746359 v x ^ 3 := by
    have e : m768693 D δ x k + m768693 D δ' x k = 2 * m768693 D δ x k + (m768693 D δ' x k - m768693 D δ x k) := by ring
    rw [e]
    refine (Valuation.map_add v _ _).trans (max_le ?_ hd)
    rw [map_mul]; exact (mul_le_of_le_one_left' h2).trans hm
  have e : m768693 D δ x k ^ 2 - m768693 D δ' x k ^ 2 =
      (m768693 D δ x k - m768693 D δ' x k) * (m768693 D δ x k + m768693 D δ' x k) := by ring
  rw [e, map_mul, Valuation.map_sub_swap]
  calc v (m768693 D δ' x k - m768693 D δ x k) * v (m768693 D δ x k + m768693 D δ' x k)
        ≤ (v 8 * (f670928 D v x * n746359 v x ^ 3)) * (f670928 D v x * n746359 v x ^ 3) := mul_le_mul' hB hs
    _ = v 8 * f670928 D v x ^ 2 * n746359 v x ^ 6 := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem normalized_sixth_power_lt (N E e M R : Γ) (hR : R * N ^ 7 = 1) (hM : M ≤ e * N ^ 6)
    (he : e < N * E) : M * R < E := by
  by_contra h
  replace h := not_lt.mp h
  have h1 : N * E ≤ N * (M * R) := mul_le_mul_right h N
  have h2 : N * (M * R) ≤ N * (e * N ^ 6 * R) := mul_le_mul_right (mul_le_mul_left hM R) N
  have h3 : N * (e * N ^ 6 * R) = e := by
    calc N * (e * N ^ 6 * R) = e * (R * (N ^ 6 * N)) := by ac_rfl
      _ = e := by rw [← pow_succ, hR, mul_one]
  exact lt_irrefl _ (he.trans_le (h1.trans (h2.trans h3.le)))

theorem val_190 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (x : Fin 4 → F) :
    v (gro_100 D δ x - gro_100 D δ' x) = v (m768693 D δ x 0 ^ 2 - m768693 D δ' x 0 ^ 2) * (v (x 0) ^ 7)⁻¹ := by
  have e : gro_100 D δ x - gro_100 D δ' x = (m768693 D δ x 0 ^ 2 - m768693 D δ' x 0 ^ 2) * (x 0 ^ 7)⁻¹ := by
    unfold gro_100; ring
  rw [e, map_mul, map_inv₀, map_pow]

theorem val_125 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (x : Fin 4 → F) :
    v (dis_108 D δ x - dis_108 D δ' x) =
      v (m768693 D δ x 2 ^ 2 - m768693 D δ' x 2 ^ 2) * (v (x 0) ^ 7 / v (x 2) ^ 14) := by
  have e : dis_108 D δ x - dis_108 D δ' x =
      (m768693 D δ x 2 ^ 2 - m768693 D δ' x 2 ^ 2) * (x 0 ^ 7 / x 2 ^ 14) := by
    unfold dis_108; ring
  rw [e, map_mul, map_div₀, map_pow, map_pow]

theorem directional_twist_minor_bound (hR : Bou_100) (hC : Choice) (hT : pol_101) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a) (hB : derivation_scalar_integrality S a (algebraMap K F z) X)
    (h_loc_15676 : S.wei_121 2 * X < zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, zpow_mul_mem_padic_int_iff D (S.w d) (S.δ d) a (algebraMap K F z) ≤ zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q))
    (hle_126 : ¬ distinguished_value_1 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q) ≤
      (S.wei_121 2 * (e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) * f670928 D S.wei_121 (exi_103 a (algebraMap K F z) q)) ^ 2) ^ 2)
    (smo_100 : zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z) = dis_105 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q))
    (com_109 : Fin 4) (matrix_comparison_of_local_data : dis_105 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q) =
      val_173 D S.wei_121 S.δ0 (tra_100 com_109 (exi_103 a (algebraMap K F z) q))) (d : S.Dir)
    (hem : ¬ e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1) :
    S.wei_121 (val_154 D (S.w d) S.δ0 (tra_100 com_109 (exi_103 a (algebraMap K F z) q)) - val_154 D (S.w d) (S.δ d) (tra_100 com_109 (exi_103 a (algebraMap K F z) q))) <
      S.wei_121 (val_154 D S.wei_121 S.δ0 (tra_100 com_109 (exi_103 a (algebraMap K F z) q))) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨aev_102, analytic_geometry⟩ := hC K F D S.wei_121 S.δ0 a _ S.small S.mul_vec_projection hζ hs q
  obtain ⟨hxi, -, -⟩ := analytic_geometry hq
  obtain ⟨φ, hφ⟩ := S.compat d
  set c := exi_103 a (algebraMap K F z) q with hc
  set b := tra_100 com_109 c with hb
  have h2 : S.wei_121 2 ≤ 1 := by
    have h := S.small; simp only [Nat.cast_ofNat] at h; exact h.le
  have hφ' : ∀ g, S.wei_121 (S.δ d g - S.δ0 g - φ * D g) ≤ S.wei_121 2 * S.wei_121 g := by
    intro g; have h := hφ g; simp only [Nat.cast_ofNat] at h; exact h
  have hN : n746359 S.wei_121 c ≠ 0 := ne_of_gt (tup_104 S.wei_121 c aev_102.ne)
  have hR := hq
  unfold measure_regular_on at hR
  rw [if_neg hem] at hR
  obtain ⟨h_loc_13543, hnb, -, hjm⟩ := hR
  have h_loc_7207 : e721402 S.wei_121 c = 1 := le_antisymm (qua_101 S.wei_121 c aev_102.ne) (not_lt.mp hem)
  have szp_100 := all_100 S.wei_121 c aev_102.eq hN h_loc_7207 h_loc_13543 hnb
  have hE : S.wei_121 8 * f670928 D S.wei_121 c ^ 2 < n746359 S.wei_121 c * S.wei_121 (val_154 D S.wei_121 S.δ0 b) := by
    have h_loc_11888 : zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z) = n746359 S.wei_121 c * S.wei_121 (val_154 D S.wei_121 S.δ0 b) := by
      rw [smo_100, matrix_comparison_of_local_data, dif_104, val_153]
    have hX : S.wei_121 2 * f670928 D S.wei_121 c ^ 2 < X := by
      apply lt_of_pow_lt_pow_left₀ 2 zero_le
      rw [h_loc_7207, one_mul] at hle_126
      refine lt_of_lt_of_le (not_le.mp hle_126) ?_
      rw [← hxi]; exact hB.2.2.1
    have h_loc_9582 : S.wei_121 8 * f670928 D S.wei_121 c ^ 2 = S.wei_121 2 * (S.wei_121 2 * (S.wei_121 2 * f670928 D S.wei_121 c ^ 2)) := by
      rw [show (8 : F) = 2 * 2 * 2 by norm_num, map_mul, map_mul]; simp only [mul_assoc]
    rw [h_loc_9582, ← h_loc_11888]
    refine lt_of_le_of_lt ?_ h_loc_15676
    exact mul_le_mul_right ((mul_le_of_le_one_left' h2).trans hX.le) _
  obtain ⟨σ, hσ⟩ := tra_103 c com_109
  rw [← hb] at hσ
  obtain ⟨h_le_3292, h_arg_7981, h_arg_7545⟩ := qua_108 D S.wei_121 S.δ0 c σ
  rw [← hσ] at h_le_3292 h_arg_7981 h_arg_7545
  have hball : ∀ i, S.wei_121 (b i) = n746359 S.wei_121 c := by
    intro i; rw [hσ]; exact szp_100 (σ i)
  have h_loc_10946 : n746359 S.wei_121 b ≠ 0 := by rw [h_le_3292]; exact hN
  have h_le_8823 : wei_130 D S.wei_121 S.δ0 b ≤ f670928 D S.wei_121 b := by rw [h_arg_7545, h_arg_7981]; exact hjm.le
  have h_loc_16135 : n746359 S.wei_121 c ^ 7 / n746359 S.wei_121 c ^ 14 * n746359 S.wei_121 c ^ 7 = 1 := by
    rw [div_mul_eq_mul_div, ← pow_add]; exact div_self (pow_ne_zero _ hN)
  generalize S.wei_121 (val_154 D S.wei_121 S.δ0 b) = G at hE ⊢
  unfold val_154
  split_ifs with hi1 norm_inv_two_mul_i_le_one
  · rw [val_190, hball 0]
    have hsq := der_115 D S.wei_121 S.δ0 (S.δ d) φ b (fun i => hφ' (b i)) h_loc_10946 h2 h_le_8823 0
    rw [h_arg_7981, h_le_3292] at hsq
    exact normalized_sixth_power_lt _ _ _ _ _ (inv_mul_cancel₀ (pow_ne_zero 7 hN)) hsq hE
  · rw [val_125, hball 0, hball 2]
    have hsq := der_115 D S.wei_121 S.δ0 (S.δ d) φ b (fun i => hφ' (b i)) h_loc_10946 h2 h_le_8823 2
    rw [h_arg_7981, h_le_3292] at hsq
    exact normalized_sixth_power_lt _ _ _ _ _ h_loc_16135 hsq hE
  · have hb' : ![b 0, b 2, b 1, b 3] = b ∘ Equiv.swap 1 2 := by
      funext i; fin_cases i <;> rfl
    obtain ⟨h_loc_6434, h_arg_11139, h_arg_5430⟩ := qua_108 D S.wei_121 S.δ0 b (Equiv.swap 1 2)
    rw [hb', val_125]
    have hx0 : S.wei_121 ((b ∘ Equiv.swap 1 2) 0) = n746359 S.wei_121 c := hball _
    have hx2 : S.wei_121 ((b ∘ Equiv.swap 1 2) 2) = n746359 S.wei_121 c := hball _
    rw [hx0, hx2]
    have hsq := der_115 D S.wei_121 S.δ0 (S.δ d) φ (b ∘ Equiv.swap 1 2)
      (fun i => hφ' _) (by rw [h_loc_6434]; exact h_loc_10946) h2 (by rw [h_arg_5430, h_arg_11139]; exact h_le_8823) 2
    rw [h_arg_11139, h_loc_6434, h_arg_7981, h_le_3292] at hsq
    exact normalized_sixth_power_lt _ _ _ _ _ h_loc_16135 hsq hE

theorem min_114 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ : F) (c : Fin 4 → F) :
    m768693 D δ' c 2 - m768693 D δ c 2 = 4 * ((δ' (c 0) - δ (c 0) - φ * D (c 0)) * exi_101 D c 1 3 -
      (δ' (c 1) - δ (c 1) - φ * D (c 1)) * exi_101 D c 0 3 +
      (δ' (c 3) - δ (c 3) - φ * D (c 3)) * exi_101 D c 0 1) := by
  have h0 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have h1 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have h2 : (2 : Fin 4).succAbove 2 = 3 := rfl
  simp [m768693, row_100, exi_101, Matrix.det_fin_three, h0, h1, h2]
  ring

theorem fir_109 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : m768693 D δ (exi_116 c) 0 = m768693 D δ c 2 := by
  have h0 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have h1 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have h2 : (2 : Fin 4).succAbove 2 = 3 := rfl
  unfold m768693
  congr 1
  simp [row_100, exi_116, Matrix.det_fin_three, h0, h1, h2]
  ring

theorem val_169 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (h : v (c 2 ^ 8 - c 3 ^ 8) < v (c 3 ^ 8)) : v (c 2) = v (c 3) := by
  have h_loc_9582 := Valuation.map_eq_of_sub_lt v h
  rw [map_pow, map_pow] at h_loc_9582
  exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp h_loc_9582

theorem max_103 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (h0 : v (c 0) < v (c 2)) (h1 : v (c 1) < v (c 2))
    (h23 : v (c 2 ^ 8 - c 3 ^ 8) < v (c 3 ^ 8)) :
    v (c 2) = v (c 3) ∧ n746359 v c = v (c 2) := by
  have e := val_169 v c h23
  refine ⟨e, ?_⟩
  have h4 : n746359 v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := sup_103
  rw [h4, ← e, max_self]
  exact max_eq_right (max_le h0.le h1.le)

theorem directional_twist_error_estimate (hR : Bou_100) (hC : Choice) (hT : pol_101) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a) (hB : derivation_scalar_integrality S a (algebraMap K F z) X)
    (h_loc_15676 : S.wei_121 2 * X < zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, zpow_mul_mem_padic_int_iff D (S.w d) (S.δ d) a (algebraMap K F z) ≤ zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q))
    (hle_126 : ¬ distinguished_value_1 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q) ≤
      (S.wei_121 2 * (e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) * f670928 D S.wei_121 (exi_103 a (algebraMap K F z) q)) ^ 2) ^ 2)
    (smo_100 : zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z) = dis_105 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q))
    (com_109 : Fin 4) (matrix_comparison_of_local_data : dis_105 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q) =
      val_173 D S.wei_121 S.δ0 (tra_100 com_109 (exi_103 a (algebraMap K F z) q))) (d : S.Dir)
    (hem : e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1) (hk : com_109 = 0 ∨ com_109 = 2) :
    S.wei_121 (val_154 D (S.w d) S.δ0 (tra_100 com_109 (exi_103 a (algebraMap K F z) q)) - val_154 D (S.w d) (S.δ d) (tra_100 com_109 (exi_103 a (algebraMap K F z) q))) <
      S.wei_121 (val_154 D S.wei_121 S.δ0 (tra_100 com_109 (exi_103 a (algebraMap K F z) q))) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨aev_102, analytic_geometry⟩ := hC K F D S.wei_121 S.δ0 a _ S.small S.mul_vec_projection hζ hs q
  have hxi := (analytic_geometry hq).1
  have hX2 := hB.2.2.1
  set c := exi_103 a (algebraMap K F z) q with hc
  have h_lt_933 : S.wei_121 2 < 1 := by exact_mod_cast S.small
  have h_le_4976 : S.wei_121 2 ≤ 1 := h_lt_933.le
  have h_le_1119 : 0 < n746359 S.wei_121 c := tup_104 S.wei_121 c aev_102.ne
  have lie_103 : n746359 S.wei_121 c ≠ 0 := h_le_1119.ne'
  have hle : ∀ i, S.wei_121 (c i) ≤ n746359 S.wei_121 c := fun i =>
    Finset.le_sup (f := fun i => S.wei_121 (c i)) (Finset.mem_univ i)
  have h_lt_1067 : max (S.wei_121 (c 0)) (S.wei_121 (c 1)) < n746359 S.wei_121 c := by
    have h := hem
    unfold e721402 at h
    rwa [div_lt_one₀ h_le_1119] at h
  have h0 : S.wei_121 (c 0) < n746359 S.wei_121 c := lt_of_le_of_lt (le_max_left _ _) h_lt_1067
  have h1 : S.wei_121 (c 1) < n746359 S.wei_121 c := lt_of_le_of_lt (le_max_right _ _) h_lt_1067
  have h4 : n746359 S.wei_121 c = max (max (S.wei_121 (c 0)) (S.wei_121 (c 1))) (max (S.wei_121 (c 2)) (S.wei_121 (c 3))) :=
    sup_103
  have h_lt_235 : n746359 S.wei_121 c ≤ max (S.wei_121 (c 2)) (S.wei_121 (c 3)) := by
    by_contra hcon
    have h5 := max_lt h_lt_1067 (not_le.mp hcon)
    rw [← h4] at h5
    exact lt_irrefl _ h5
  have h_le_7098 : S.wei_121 (c 2 ^ 8 - c 3 ^ 8) < n746359 S.wei_121 c ^ 8 := by
    have e : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * aev_102.eq
    rw [e]
    exact Valuation.map_sub_lt _ (by rw [map_pow]; exact pow_lt_pow_left₀ h0 zero_le (by norm_num))
      (by rw [map_pow]; exact pow_lt_pow_left₀ h1 zero_le (by norm_num))
  have h_lt_193 : S.wei_121 (c 2 ^ 8 - c 3 ^ 8) < S.wei_121 (c 3 ^ 8) := by
    rcases le_max_iff.mp h_lt_235 with h | h
    · have e2 : S.wei_121 (c 2 ^ 8) = n746359 S.wei_121 c ^ 8 := by rw [map_pow, le_antisymm (hle 2) h]
      have spe_100 : S.wei_121 (c 3 ^ 8) = S.wei_121 (c 2 ^ 8) := by
        have abv_100 := Valuation.map_sub_eq_of_lt_left S.wei_121    (x := c 2 ^ 8) (y := c 2 ^ 8 - c 3 ^ 8)
          (by rw [e2]; exact h_le_7098)
        rwa [sub_sub_cancel] at abv_100
      rw [spe_100, e2]
      exact h_le_7098
    · rw [map_pow, le_antisymm (hle 3) h]
      exact h_le_7098
  have h_mem_1088 := val_169 S.wei_121 c h_lt_193
  have nor_101 : S.wei_121 (c 2) = n746359 S.wei_121 c := by
    rw [← h_mem_1088, max_self] at h_lt_235
    exact le_antisymm (hle 2) h_lt_235
  have h_loc_23187 : S.wei_121 (c 0) < S.wei_121 (c 2) := by rw [nor_101]; exact h0
  have h_loc_21736 : S.wei_121 (c 1) < S.wei_121 (c 2) := by rw [nor_101]; exact h1
  obtain ⟨-, has_deriv_at_linear_mul_difference⟩ := max_103 (S.w d) c (dir_102 S h_loc_23187 d) (dir_102 S h_loc_21736 d) (dir_102 S h_lt_193 d)
  have has_matrix_derivative_at_ratio : S.w d (c 0) ≠ n746359 (S.w d) c := by rw [has_deriv_at_linear_mul_difference]; exact (dir_102 S h_loc_23187 d).ne
  have hR := hq
  unfold measure_regular_on at hR
  rw [if_pos hem] at hR
  obtain ⟨hpn, hmn⟩ := hR
  have first_period_eq : S.wei_121 (c 0) ≤ e721402 S.wei_121 c * n746359 S.wei_121 c := by
    unfold e721402; rw [div_mul_cancel₀ _ lie_103]; exact le_max_left _ _
  have hM1 : S.wei_121 (c 1) ≤ e721402 S.wei_121 c * n746359 S.wei_121 c := by
    unfold e721402; rw [div_mul_cancel₀ _ lie_103]; exact le_max_right _ _
  have mat_106 : ∀ i j, S.wei_121 (exi_101 D c i j) ≤ f670928 D S.wei_121 c * n746359 S.wei_121 c ^ 2 := fun i j => by
    unfold f670928
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 lie_103)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D c q.1 q.2))
      (Finset.mem_univ (i, j))
  have h_lt_370 : S.wei_121 (exi_101 D c 0 1) ≤ e721402 S.wei_121 c * f670928 D S.wei_121 c * n746359 S.wei_121 c ^ 2 := by
    unfold exists_factorial_unit_bound at hpn
    rw [← div_mul_cancel₀ (S.wei_121 (exi_101 D c 0 1)) (pow_ne_zero 2 lie_103)]
    exact mul_le_mul' hpn.le le_rfl
  have hm : S.wei_121 (m768693 D S.δ0 c 2) ≤ e721402 S.wei_121 c * f670928 D S.wei_121 c * n746359 S.wei_121 c ^ 3 := by
    unfold exi_136 at hmn
    rw [← div_mul_cancel₀ (S.wei_121 (m768693 D S.δ0 c 2)) (pow_ne_zero 3 lie_103)]
    exact mul_le_mul' hmn.le le_rfl
  obtain ⟨φ, hφ⟩ := S.compat d
  have hφ' : ∀ g, S.wei_121 (S.δ d g - S.δ0 g - φ * D g) ≤ S.wei_121 2 * S.wei_121 g := fun g => by
    exact_mod_cast hφ g
  have h3 : n746359 S.wei_121 c ^ 3 = n746359 S.wei_121 c * n746359 S.wei_121 c ^ 2 := pow_succ' _ 2
  have h_lt_695 : ∀ i j k, S.wei_121 (c i) ≤ e721402 S.wei_121 c * n746359 S.wei_121 c →
      S.wei_121 ((S.δ d (c i) - S.δ0 (c i) - φ * D (c i)) * exi_101 D c j k) ≤
        S.wei_121 2 * (e721402 S.wei_121 c * f670928 D S.wei_121 c * n746359 S.wei_121 c ^ 3) := by
    intro i j k hi
    rw [map_mul]
    calc _ ≤ (S.wei_121 2 * (e721402 S.wei_121 c * n746359 S.wei_121 c)) * (f670928 D S.wei_121 c * n746359 S.wei_121 c ^ 2) :=
          mul_le_mul' (le_trans (hφ' _) (mul_le_mul' le_rfl hi)) (mat_106 j k)
      _ = _ := by rw [h3]; ac_rfl
  have matrix_submodule_bound_combined : S.wei_121 ((S.δ d (c 3) - S.δ0 (c 3) - φ * D (c 3)) * exi_101 D c 0 1) ≤
      S.wei_121 2 * (e721402 S.wei_121 c * f670928 D S.wei_121 c * n746359 S.wei_121 c ^ 3) := by
    rw [map_mul]
    calc _ ≤ (S.wei_121 2 * n746359 S.wei_121 c) * (e721402 S.wei_121 c * f670928 D S.wei_121 c * n746359 S.wei_121 c ^ 2) :=
          mul_le_mul' (le_trans (hφ' _) (mul_le_mul' le_rfl (hle 3))) h_lt_370
      _ = _ := by rw [h3]; ac_rfl
  have h_loc_9582 : S.wei_121 8 = S.wei_121 4 * S.wei_121 2 := by rw [← map_mul]; norm_num
  have h_loc_2751 : S.wei_121 4 = S.wei_121 2 * S.wei_121 2 := by rw [← map_mul]; norm_num
  have h_le_2239 : S.wei_121 8 ≤ 1 := by
    rw [h_loc_9582, h_loc_2751]
    exact mul_le_one' (mul_le_one' h_le_4976 h_le_4976) h_le_4976
  have hdm : S.wei_121 (m768693 D (S.δ d) c 2 - m768693 D S.δ0 c 2) ≤
      S.wei_121 8 * (e721402 S.wei_121 c * f670928 D S.wei_121 c * n746359 S.wei_121 c ^ 3) := by
    rw [min_114 D S.δ0 (S.δ d) φ c, map_mul, h_loc_9582, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    exact Valuation.map_add_le _ (Valuation.map_sub_le _ (h_lt_695 0 1 3 first_period_eq) (h_lt_695 1 0 3 hM1)) matrix_submodule_bound_combined
  have hm' : S.wei_121 (m768693 D (S.δ d) c 2) ≤ e721402 S.wei_121 c * f670928 D S.wei_121 c * n746359 S.wei_121 c ^ 3 := by
    have e : m768693 D (S.δ d) c 2 = m768693 D S.δ0 c 2 + (m768693 D (S.δ d) c 2 - m768693 D S.δ0 c 2) := by ring
    rw [e]
    exact Valuation.map_add_le _ hm (le_trans hdm (mul_le_of_le_one_left' h_le_2239))
  have hsq : S.wei_121 (m768693 D S.δ0 c 2 ^ 2 - m768693 D (S.δ d) c 2 ^ 2) ≤
      S.wei_121 8 * (e721402 S.wei_121 c * f670928 D S.wei_121 c * n746359 S.wei_121 c ^ 3) *
        (e721402 S.wei_121 c * f670928 D S.wei_121 c * n746359 S.wei_121 c ^ 3) := by
    have e : m768693 D S.δ0 c 2 ^ 2 - m768693 D (S.δ d) c 2 ^ 2 =
        -(m768693 D (S.δ d) c 2 - m768693 D S.δ0 c 2) * (m768693 D S.δ0 c 2 + m768693 D (S.δ d) c 2) := by ring
    rw [e, map_mul, Valuation.map_neg]
    exact mul_le_mul' hdm (Valuation.map_add_le _ hm hm')
  have complex_function_pairing : zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z) =
      n746359 S.wei_121 c * S.wei_121 (val_154 D S.wei_121 S.δ0 (tra_100 com_109 c)) := by
    rw [smo_100, matrix_comparison_of_local_data, dif_104, val_153]
  have hXE : S.wei_121 2 * (e721402 S.wei_121 c * f670928 D S.wei_121 c) ^ 2 < X := by
    refine lt_of_pow_lt_pow_left₀ 2 zero_le (lt_of_lt_of_le (not_le.mp hle_126) ?_)
    rw [← hxi]
    exact hX2
  have h_lt_1249 : S.wei_121 8 * (e721402 S.wei_121 c * f670928 D S.wei_121 c) ^ 2 < zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z) := by
    refine lt_of_le_of_lt ?_ h_loc_15676
    rw [h_loc_9582, h_loc_2751, mul_assoc, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    exact le_trans (mul_le_of_le_one_left' h_le_4976) hXE.le
  have h_loc_9143 : S.wei_121 ((m768693 D S.δ0 c 2 ^ 2 - m768693 D (S.δ d) c 2 ^ 2) / c 2 ^ 7) <
      S.wei_121 (val_154 D S.wei_121 S.δ0 (tra_100 com_109 c)) := by
    rw [map_div₀, map_pow, nor_101, div_lt_iff₀ (pow_pos h_le_1119 7)]
    have abv_100 : n746359 S.wei_121 c ^ 6 = n746359 S.wei_121 c ^ 3 * n746359 S.wei_121 c ^ 3 := pow_add _ 3 3
    have h7 : n746359 S.wei_121 c ^ 7 = n746359 S.wei_121 c * n746359 S.wei_121 c ^ 6 := pow_succ' _ 6
    calc _ ≤ _ := hsq
      _ = S.wei_121 8 * (e721402 S.wei_121 c * f670928 D S.wei_121 c) ^ 2 * n746359 S.wei_121 c ^ 6 := by rw [abv_100, sq]; ac_rfl
      _ < zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z) * n746359 S.wei_121 c ^ 6 :=
          mul_lt_mul_of_pos_right h_lt_1249 (pow_pos h_le_1119 6)
      _ = _ := by rw [complex_function_pairing, h7]; ac_rfl
  rcases hk with rfl | rfl
  ·
    have h_le_331 : tra_100 0 c = c := rfl
    rw [h_le_331] at h_loc_9143 ⊢
    have h_le_8625 : S.w d (c 2) = n746359 (S.w d) c := has_deriv_at_linear_mul_difference.symm
    have f1 : ∀ δ, val_154 D (S.w d) δ c = dis_108 D δ c := fun δ => by
      unfold val_154
      rw [if_neg has_matrix_derivative_at_ratio, if_pos h_le_8625]
    rw [f1, f1]
    have e : dis_108 D S.δ0 c - dis_108 D (S.δ d) c =
        (c 0 / c 2) ^ 7 * ((m768693 D S.δ0 c 2 ^ 2 - m768693 D (S.δ d) c 2 ^ 2) / c 2 ^ 7) := by
      have h_le_6513 : c 2 ≠ 0 := aev_102.ne 2
      unfold dis_108
      field_simp
      ring
    rw [e, map_mul, map_pow]
    refine lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one₀ zero_le ?_)) h_loc_9143
    rw [map_div₀, div_le_one₀ (lt_of_le_of_lt zero_le h_loc_23187)]
    exact h_loc_23187.le
  ·
    have valuation_condition_of_analytic_hypotheses : tra_100 2 c = exi_116 c := rfl
    rw [valuation_condition_of_analytic_hypotheses] at h_loc_9143 ⊢
    have h_le_1245 : S.w d (exi_116 c 0) = n746359 (S.w d) (exi_116 c) := by
      have hA : n746359 (S.w d) (exi_116 c) = n746359 (S.w d) c := val_153 (S.w d) c 2
      rw [hA]
      exact has_deriv_at_linear_mul_difference.symm
    have f1 : ∀ δ, val_154 D (S.w d) δ (exi_116 c) = gro_100 D δ (exi_116 c) := fun δ => by
      unfold val_154
      rw [if_pos h_le_1245]
    rw [f1, f1]
    have e : gro_100 D S.δ0 (exi_116 c) - gro_100 D (S.δ d) (exi_116 c) =
        (m768693 D S.δ0 c 2 ^ 2 - m768693 D (S.δ d) c 2 ^ 2) / exi_116 c 0 ^ 7 := by
      unfold gro_100
      rw [fir_109, fir_109]
      ring
    rw [e]
    exact h_loc_9143

theorem mul_102 {x y c : Γ} (h : x < y) (hc : c ≠ 0) : x * c < y * c := by
  by_contra h'
  have h3 : y * c ≤ x * c := not_lt.mp h'
  have h2 : y * c * c⁻¹ ≤ x * c * c⁻¹ := by gcongr
  rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hc, mul_one, mul_one] at h2
  exact absurd h (not_lt.mpr h2)

theorem qua_117 {F : Type} [Field F] (v : Valuation F Γ) (A P B x y : F) (N M : Γ)
    (hB : B ≠ 0) (hY : M < v ((A * x ^ 2 + P) / B) * N)
    (h1 : v A * v (x - y) ^ 2 * N ≤ M * v B)
    (h2 : v A * v (x - y) ^ 2 * v P * N ^ 2 ≤ M ^ 2 * v B ^ 2) :
    v ((A * x ^ 2 + P) / B - (A * y ^ 2 + P) / B) < v ((A * x ^ 2 + P) / B) := by
  have h_loc_21411 : v B ≠ 0 := (Valuation.ne_zero_iff v).mpr hB
  have hd : (A * x ^ 2 + P) / B - (A * y ^ 2 + P) / B = A * ((x - y) * (x + y)) / B := by
    field_simp; ring
  have hY' : v ((A * x ^ 2 + P) / B) * v B = v (A * x ^ 2 + P) := by
    rw [map_div₀, div_mul_cancel₀ _ h_loc_21411]
  have hD' : v ((A * x ^ 2 + P) / B - (A * y ^ 2 + P) / B) * v B =
      v A * (v (x - y) * v (x + y)) := by
    rw [hd, map_div₀, div_mul_cancel₀ _ h_loc_21411, map_mul, map_mul]
  have hxy : v (x + y) ≤ max (v x) (v (x - y)) := by
    have e1 : x + y = x + (x - (x - y)) := by ring
    have e2 := Valuation.map_add v x (x - (x - y))
    have spe_100 := Valuation.map_sub v x (x - y)
    rw [← e1] at e2
    exact le_trans e2 (max_le (le_max_left _ _) spe_100)
  set Y := v ((A * x ^ 2 + P) / B)
  set Δ := v ((A * x ^ 2 + P) / B - (A * y ^ 2 + P) / B)
  set t := v (x - y)
  have key : ∀ Z : Γ, Z * v B * N ≤ M * v B → Z < Y := by
    intro Z int_109
    have h3 : M * v B < Y * N * v B := mul_102 hY h_loc_21411
    have h4 : Z * (v B * N) < Y * (v B * N) := by
      calc Z * (v B * N) = Z * v B * N := by rw [mul_assoc]
        _ ≤ M * v B := int_109
        _ < Y * N * v B := h3
        _ = Y * (v B * N) := by rw [mul_assoc, mul_comm N]
    exact lt_of_mul_lt_mul_right' h4
  rcases le_or_gt (v x) t with hx | hx
  · apply key
    have : v (x + y) ≤ t := le_trans hxy (max_le hx le_rfl)
    calc Δ * v B * N = v A * (t * v (x + y)) * N := by rw [hD']
      _ ≤ v A * (t * t) * N := by gcongr
      _ = v A * t ^ 2 * N := by simp only [sq]
      _ ≤ M * v B := h1
  · have hxy' : v (x + y) ≤ v x := le_trans hxy (max_le le_rfl hx.le)
    have hΔ : Δ * v B ≤ v A * t * v x := by
      rw [hD', ← mul_assoc]; gcongr
    rcases lt_or_ge (v P) (v (A * x ^ 2)) with hP | hP
    · have hsum : v (A * x ^ 2 + P) = v (A * x ^ 2) := Valuation.map_add_eq_of_lt_left v hP
      rw [map_mul, map_pow] at hsum hP
      have hA : v A * v x ≠ 0 := by
        intro h0
        rw [sq, ← mul_assoc, h0, zero_mul] at hP
        exact absurd hP (not_lt.mpr zero_le')
      have h5 : Δ * v B < Y * v B := by
        rw [hY', hsum]
        calc Δ * v B ≤ v A * t * v x := hΔ
          _ = t * (v A * v x) := by ac_rfl
          _ < v x * (v A * v x) := mul_102 hx hA
          _ = v A * v x ^ 2 := by simp only [sq]; ac_rfl
      exact lt_of_mul_lt_mul_right' h5
    · rw [map_mul, map_pow] at hP
      apply key
      have abv_100 : (Δ * v B * N) ^ 2 ≤ (M * v B) ^ 2 := by
        calc (Δ * v B * N) ^ 2 = (Δ * v B) ^ 2 * N ^ 2 := by rw [mul_pow]
          _ ≤ (v A * t * v x) ^ 2 * N ^ 2 := by gcongr
          _ = v A * t ^ 2 * (v A * v x ^ 2) * N ^ 2 := by
            simp only [sq]; ac_rfl
          _ ≤ v A * t ^ 2 * v P * N ^ 2 := by gcongr
          _ ≤ M ^ 2 * v B ^ 2 := h2
          _ = (M * v B) ^ 2 := by rw [mul_pow]
      by_contra h7
      have h_loc_9582 := pow_lt_pow_left₀ (not_le.mp h7) zero_le' (n := 2) (by norm_num)
      exact absurd abv_100 (not_le.mpr h_loc_9582)

theorem qua_110 {F : Type} [Field F] (v : Valuation F Γ) (P B x y : F) (N M : Γ)
    (hB : B ≠ 0) (hY : M < v ((x ^ 2 + P) / B) * N) (h1 : v (x - y) ^ 2 * N ≤ M * v B)
    (h2 : v (x - y) ^ 2 * v P * N ^ 2 ≤ M ^ 2 * v B ^ 2) :
    v ((x ^ 2 + P) / B - (y ^ 2 + P) / B) < v ((x ^ 2 + P) / B) := by
  have h := qua_117 v 1 P B x y N M hB (by rwa [one_mul])
    (by rwa [map_one, one_mul]) (by rwa [map_one, one_mul])
  simp only [one_mul] at h
  exact h

theorem cof_101 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) :
    m768693 D δ (tra_100 1 c) 2 =
        4 * (δ (c 1) * exi_101 D c 0 2 - δ (c 0) * exi_101 D c 1 2 + δ (c 2) * exi_101 D c 1 0) ∧
      m768693 D δ (tra_100 3 c) 0 =
        4 * (δ (c 1) * exi_101 D c 0 2 - δ (c 0) * exi_101 D c 1 2 + δ (c 2) * exi_101 D c 1 0) := by
  constructor <;>
  · unfold m768693 row_100
    simp only [Matrix.det_fin_three, Matrix.of_apply]
    simp [tra_100, exi_116, Fin.succAbove, exi_101, Fin.lt_def]
    left; ring

theorem min_107 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (φ : F) (c : Fin 4 → F) (T : Γ)
    (hφ : ∀ g, v (δ' g - δ g - φ * D g) ≤ v 2 * v g)
    (h0 : v (c 0) * v (exi_101 D c 1 2) ≤ T) (h1 : v (c 1) * v (exi_101 D c 0 2) ≤ T)
    (h2 : v (c 2) * v (exi_101 D c 1 0) ≤ T) :
    v (4 * (δ (c 1) * exi_101 D c 0 2 - δ (c 0) * exi_101 D c 1 2 + δ (c 2) * exi_101 D c 1 0) -
      4 * (δ' (c 1) * exi_101 D c 0 2 - δ' (c 0) * exi_101 D c 1 2 + δ' (c 2) * exi_101 D c 1 0)) ≤
      v 2 ^ 3 * T := by
  have local_valuation_transfer_of_variable_family : 4 * (δ (c 1) * exi_101 D c 0 2 - δ (c 0) * exi_101 D c 1 2 + δ (c 2) * exi_101 D c 1 0) -
      4 * (δ' (c 1) * exi_101 D c 0 2 - δ' (c 0) * exi_101 D c 1 2 + δ' (c 2) * exi_101 D c 1 0) =
      -(2 * 2) * ((δ' (c 1) - δ (c 1) - φ * D (c 1)) * exi_101 D c 0 2 -
        (δ' (c 0) - δ (c 0) - φ * D (c 0)) * exi_101 D c 1 2 +
        (δ' (c 2) - δ (c 2) - φ * D (c 2)) * exi_101 D c 1 0) := by
    simp only [exi_101]; ring
  have h_le_755 : v (-(2 * 2) : F) = v 2 ^ 2 := by rw [Valuation.map_neg, map_mul, sq]
  have hb : ∀ i j k, v (c i) * v (exi_101 D c j k) ≤ T →
      v ((δ' (c i) - δ (c i) - φ * D (c i)) * exi_101 D c j k) ≤ v 2 * T := by
    intro i j k h
    rw [map_mul]
    calc v (δ' (c i) - δ (c i) - φ * D (c i)) * v (exi_101 D c j k)
        ≤ v 2 * v (c i) * v (exi_101 D c j k) := by gcongr; exact hφ (c i)
      _ = v 2 * (v (c i) * v (exi_101 D c j k)) := mul_assoc _ _ _
      _ ≤ v 2 * T := by gcongr
  rw [local_valuation_transfer_of_variable_family, map_mul, h_le_755]
  have hs := le_trans (Valuation.map_add v _ _) (max_le (le_trans (Valuation.map_sub v _ _)
      (max_le (hb 1 0 2 h1) (hb 0 1 2 h0))) (hb 2 1 0 h2))
  calc v 2 ^ 2 * _ ≤ v 2 ^ 2 * (v 2 * T) := by gcongr
    _ = v 2 ^ 3 * T := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]

theorem las_100 {F : Type} [Field F] (u : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h0 : u (c 0) < n746359 u c)
    (h1 : u (c 1) < n746359 u c) : u (c 2) = n746359 u c ∧ u (c 3) = n746359 u c := by
  have hN : n746359 u c = max (max (u (c 0)) (u (c 1))) (max (u (c 2)) (u (c 3))) := by
    unfold n746359; exact sup_103
  have h23 : max (u (c 2)) (u (c 3)) = n746359 u c := by
    rcases le_total (max (u (c 0)) (u (c 1))) (max (u (c 2)) (u (c 3))) with h | h
    · rw [hN, max_eq_right h]
    · exfalso
      have := hN ▸ (max_eq_left h)
      rw [this] at h0 h1
      exact absurd (max_lt h0 h1) (lt_irrefl _)
  have eval2_smul_of_is_homogeneous : u (c 2 ^ 8 - c 3 ^ 8) < n746359 u c ^ 8 := by
    have e : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * heq
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_sub u _ _) (max_lt ?_ ?_) <;> rw [map_pow] <;>
      exact pow_lt_pow_left₀ (by assumption) zero_le' (by norm_num)
  have h_loc_19572 : u (c 2) = u (c 3) := by
    by_contra eva_108
    rcases lt_or_gt_of_ne eva_108 with h | h
    · have hm : max (u (c 2)) (u (c 3)) = u (c 3) := max_eq_right h.le
      have : u (c 2 ^ 8 - c 3 ^ 8) = u (c 3) ^ 8 := by
        rw [Valuation.map_sub_swap, ← map_pow, Valuation.map_sub_eq_of_lt_left]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
      rw [this, ← hm, h23] at eval2_smul_of_is_homogeneous; exact lt_irrefl _ eval2_smul_of_is_homogeneous
    · have hm : max (u (c 2)) (u (c 3)) = u (c 2) := max_eq_left h.le
      have : u (c 2 ^ 8 - c 3 ^ 8) = u (c 2) ^ 8 := by
        rw [← map_pow, Valuation.map_sub_eq_of_lt_left]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
      rw [this, ← hm, h23] at eval2_smul_of_is_homogeneous; exact lt_irrefl _ eval2_smul_of_is_homogeneous
  rw [← h_loc_19572, max_self] at h23
  exact ⟨h23, h_loc_19572 ▸ h23⟩

theorem weighted_seventh_square_le (twm_100 em f670928 N c1 t P : Γ) (hw : twm_100 ≤ 1) (hc1 : c1 ≤ em * N)
    (h_ne_91 : c1 ≤ N) (ht : t ≤ twm_100 ^ 3 * (em * f670928 * N ^ 3)) (hP : P ≤ f670928 * (em * f670928) * N ^ 13) :
    c1 ^ 7 * t ^ 2 * N ≤ twm_100 * (twm_100 * (em * f670928) ^ 2) * N ^ 14 ∧
      c1 ^ 7 * t ^ 2 * P * N ^ 2 ≤ (twm_100 * (twm_100 * (em * f670928) ^ 2)) ^ 2 * (N ^ 14) ^ 2 := by
  have h_ne_zero_401 : twm_100 ^ 4 ≤ 1 := pow_le_one₀ zero_le' hw
  have exists_norm_reduction : twm_100 ^ 2 ≤ 1 := pow_le_one₀ zero_le' hw
  constructor
  · calc c1 ^ 7 * t ^ 2 * N ≤ N ^ 7 * (twm_100 ^ 3 * (em * f670928 * N ^ 3)) ^ 2 * N := by gcongr
      _ = twm_100 * (twm_100 * (em * f670928) ^ 2) * N ^ 14 * twm_100 ^ 4 := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ twm_100 * (twm_100 * (em * f670928) ^ 2) * N ^ 14 * 1 := by gcongr
      _ = _ := mul_one _
  · have h_le_6282 : c1 ^ 7 ≤ em * N * N ^ 6 := by
      rw [pow_succ']; gcongr
    calc c1 ^ 7 * t ^ 2 * P * N ^ 2 ≤ em * N * N ^ 6 * (twm_100 ^ 3 * (em * f670928 * N ^ 3)) ^ 2 *
          (f670928 * (em * f670928) * N ^ 13) * N ^ 2 := by gcongr
      _ = (twm_100 * (twm_100 * (em * f670928) ^ 2)) ^ 2 * (N ^ 14) ^ 2 * twm_100 ^ 2 := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ (twm_100 * (twm_100 * (em * f670928) ^ 2)) ^ 2 * (N ^ 14) ^ 2 * 1 := by gcongr
      _ = _ := mul_one _

theorem paired_square_product_bounds (twm_100 em f670928 N t P : Γ) (hw : twm_100 ≤ 1)
    (ht : t ≤ twm_100 ^ 3 * (em * f670928 * N ^ 3)) (hP : P ≤ (em * f670928) ^ 2 * N ^ 6) :
    t ^ 2 * N ≤ twm_100 * (twm_100 * (em * f670928) ^ 2) * N ^ 7 ∧
      t ^ 2 * P * N ^ 2 ≤ (twm_100 * (twm_100 * (em * f670928) ^ 2)) ^ 2 * (N ^ 7) ^ 2 := by
  have h_ne_zero_401 : twm_100 ^ 4 ≤ 1 := pow_le_one₀ zero_le' hw
  have exists_norm_reduction : twm_100 ^ 2 ≤ 1 := pow_le_one₀ zero_le' hw
  constructor
  · calc t ^ 2 * N ≤ (twm_100 ^ 3 * (em * f670928 * N ^ 3)) ^ 2 * N := by gcongr
      _ = twm_100 * (twm_100 * (em * f670928) ^ 2) * N ^ 7 * twm_100 ^ 4 := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ twm_100 * (twm_100 * (em * f670928) ^ 2) * N ^ 7 * 1 := by gcongr
      _ = _ := mul_one _
  · calc t ^ 2 * P * N ^ 2
          ≤ (twm_100 ^ 3 * (em * f670928 * N ^ 3)) ^ 2 * ((em * f670928) ^ 2 * N ^ 6) * N ^ 2 := by gcongr
      _ = (twm_100 * (twm_100 * (em * f670928) ^ 2)) ^ 2 * (N ^ 7) ^ 2 * twm_100 ^ 2 := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ (twm_100 * (twm_100 * (em * f670928) ^ 2)) ^ 2 * (N ^ 7) ^ 2 * 1 := by gcongr
      _ = _ := mul_one _

theorem directional_twist_regularity (hR : Bou_100) (hC : Choice) (hT : pol_101) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a) (hB : derivation_scalar_integrality S a (algebraMap K F z) X)
    (h_loc_15676 : S.wei_121 2 * X < zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, zpow_mul_mem_padic_int_iff D (S.w d) (S.δ d) a (algebraMap K F z) ≤ zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q))
    (hle_126 : ¬ distinguished_value_1 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q) ≤
      (S.wei_121 2 * (e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) * f670928 D S.wei_121 (exi_103 a (algebraMap K F z) q)) ^ 2) ^ 2)
    (smo_100 : zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z) = dis_105 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q))
    (com_109 : Fin 4) (matrix_comparison_of_local_data : dis_105 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q) =
      val_173 D S.wei_121 S.δ0 (tra_100 com_109 (exi_103 a (algebraMap K F z) q))) (d : S.Dir)
    (hem : e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1) (hk : com_109 = 1 ∨ com_109 = 3) :
    S.wei_121 (val_154 D (S.w d) S.δ0 (tra_100 com_109 (exi_103 a (algebraMap K F z) q)) - val_154 D (S.w d) (S.δ d) (tra_100 com_109 (exi_103 a (algebraMap K F z) q))) <
      S.wei_121 (val_154 D S.wei_121 S.δ0 (tra_100 com_109 (exi_103 a (algebraMap K F z) q))) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨aev_102, analytic_geometry⟩ := hC K F D S.wei_121 S.δ0 a _ S.small S.mul_vec_projection hζ hs q
  obtain ⟨h_arg_2426, -, -⟩ := analytic_geometry hq
  set c := exi_103 a (algebraMap K F z) q with hc
  have eva_108 := aev_102.ne
  have hN : n746359 S.wei_121 c ≠ 0 := (tup_104 S.wei_121 c eva_108).ne'
  have exists_norm_reduction : S.wei_121 2 ≤ 1 := by
    have h := S.small.le
    rwa [Nat.cast_ofNat] at h
  have h_loc_8494 : e721402 S.wei_121 c * n746359 S.wei_121 c = max (S.wei_121 (c 0)) (S.wei_121 (c 1)) := by
    unfold e721402; exact div_mul_cancel₀ _ hN
  have hc0 : S.wei_121 (c 0) ≤ e721402 S.wei_121 c * n746359 S.wei_121 c := by rw [h_loc_8494]; exact le_max_left _ _
  have hc1 : S.wei_121 (c 1) ≤ e721402 S.wei_121 c * n746359 S.wei_121 c := by rw [h_loc_8494]; exact le_max_right _ _
  have h_lt_1142 : e721402 S.wei_121 c * n746359 S.wei_121 c < n746359 S.wei_121 c := by
    simpa using mul_102 hem hN
  have h_loc_6654 : S.wei_121 (c 0) < n746359 S.wei_121 c := lt_of_le_of_lt hc0 h_lt_1142
  have h_lt_299 : S.wei_121 (c 1) < n746359 S.wei_121 c := lt_of_le_of_lt hc1 h_lt_1142
  have hle_103 : ∀ i, S.wei_121 (c i) ≤ n746359 S.wei_121 c := fun i =>
    Finset.le_sup (f := fun i => S.wei_121 (c i)) (Finset.mem_univ i)
  have mat_106 : ∀ i j, S.wei_121 (exi_101 D c i j) ≤ f670928 D S.wei_121 c * n746359 S.wei_121 c ^ 2 := by
    intro i j
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D c q.1 q.2))
      (Finset.mem_univ (i, j))
    unfold f670928
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    exact h
  have h_loc_12389 := hq
  unfold measure_regular_on at h_loc_12389
  rw [if_pos hem] at h_loc_12389
  have h_le_7147 : S.wei_121 (exi_101 D c 1 0) ≤ e721402 S.wei_121 c * f670928 D S.wei_121 c * n746359 S.wei_121 c ^ 2 := by
    have h := h_loc_12389.1.le
    unfold exists_factorial_unit_bound at h
    have e : exi_101 D c 1 0 = -exi_101 D c 0 1 := by simp only [exi_101]; ring
    rw [e, Valuation.map_neg]
    calc S.wei_121 (exi_101 D c 0 1) = S.wei_121 (exi_101 D c 0 1) / n746359 S.wei_121 c ^ 2 * n746359 S.wei_121 c ^ 2 :=
          (div_mul_cancel₀ _ (pow_ne_zero 2 hN)).symm
      _ ≤ _ := by gcongr
  have h_ne_zero_8 := las_100 S.wei_121 c aev_102.eq h_loc_6654 h_lt_299
  have h_lt_486 : ∀ i, S.wei_121 (c i) < n746359 S.wei_121 c → S.w d (c i) < n746359 (S.w d) c := by
    intro i h
    by_contra h'
    have h2 := value_group_endomorphism_monotone (not_lt.mp h')
    rw [tup_100, pro_102, map_108] at h2
    exact absurd h (not_lt.mpr h2)
  have h_loc_713 := las_100 (S.w d) c aev_102.eq (h_lt_486 0 h_loc_6654) (h_lt_486 1 h_lt_299)
  have h_loc_19016 : ∀ (u : Valuation F Γ) (δ : F → F), u (c 1) < n746359 u c → u (c 3) = n746359 u c →
      val_154 D u δ (tra_100 1 c) = dis_108 D δ (tra_100 1 c) ∧
        val_154 D u δ (tra_100 3 c) = gro_100 D δ (tra_100 3 c) := by
    intro u δ h1 h3
    constructor
    · unfold val_154
      rw [if_neg (by rw [val_153, show tra_100 1 c 0 = c 1 by simp [tra_100]]; exact h1.ne),
        if_pos (by rw [val_153, show tra_100 1 c 2 = c 3 by simp [tra_100]]; exact h3)]
    · unfold val_154
      rw [if_pos (by rw [val_153, show tra_100 3 c 0 = c 3 by simp [tra_100]]; exact h3)]
  have h_lt_888 := fun δ => h_loc_19016 S.wei_121 δ h_lt_299 h_ne_zero_8.2
  have h_loc_14704 := fun δ => h_loc_19016 (S.w d) δ (h_lt_486 1 h_lt_299) h_loc_713.2
  have hY : S.wei_121 2 * (S.wei_121 2 * (e721402 S.wei_121 c * f670928 D S.wei_121 c) ^ 2) <
      S.wei_121 (val_154 D S.wei_121 S.δ0 (tra_100 com_109 c)) * n746359 S.wei_121 c := by
    have h1 := dif_104 D S.wei_121 S.δ0 (tra_100 com_109 c)
    rw [val_153] at h1
    rw [mul_comm (S.wei_121 (val_154 D S.wei_121 S.δ0 (tra_100 com_109 c))), ← h1, ← matrix_comparison_of_local_data, ← smo_100]
    refine lt_of_le_of_lt ?_ h_loc_15676
    gcongr
    by_contra hX
    apply hle_126
    rw [← h_arg_2426]
    exact le_trans hB.2.2.1 (pow_le_pow_left₀ zero_le' (not_le.mp hX).le 2)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hφ' : ∀ g, S.wei_121 (S.δ d g - S.δ0 g - φ * D g) ≤ S.wei_121 2 * S.wei_121 g := fun g => by
    have h := hφ g
    rwa [Nat.cast_ofNat] at h
  have homogeneous_component_mem_move := min_107 D S.wei_121 S.δ0 (S.δ d) φ c
    (e721402 S.wei_121 c * f670928 D S.wei_121 c * n746359 S.wei_121 c ^ 3) hφ'
    (by calc S.wei_121 (c 0) * S.wei_121 (exi_101 D c 1 2)
          ≤ e721402 S.wei_121 c * n746359 S.wei_121 c * (f670928 D S.wei_121 c * n746359 S.wei_121 c ^ 2) := by gcongr; exact mat_106 1 2
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
    (by calc S.wei_121 (c 1) * S.wei_121 (exi_101 D c 0 2)
          ≤ e721402 S.wei_121 c * n746359 S.wei_121 c * (f670928 D S.wei_121 c * n746359 S.wei_121 c ^ 2) := by gcongr; exact mat_106 0 2
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
    (by calc S.wei_121 (c 2) * S.wei_121 (exi_101 D c 1 0)
          ≤ n746359 S.wei_121 c * (e721402 S.wei_121 c * f670928 D S.wei_121 c * n746359 S.wei_121 c ^ 2) := by gcongr; exact hle_103 2
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
  rcases hk with rfl | rfl
  ·
    rw [(h_lt_888 S.δ0).1] at hY ⊢
    rw [(h_loc_14704 S.δ0).1, (h_loc_14704 (S.δ d)).1]
    unfold dis_108 at hY ⊢
    have analytic_polynomial_condition_of_special_linear : tra_100 1 c 0 = c 1 := by simp [tra_100]
    have hb2 : tra_100 1 c 2 = c 3 := by simp [tra_100]
    have hB0 : tra_100 1 c 2 ^ 14 ≠ 0 := pow_ne_zero _ (by rw [hb2]; exact eva_108 3)
    have hP : S.wei_121 (exi_101 D (tra_100 1 c) 1 3 * (tra_100 1 c 2 ^ 8 * tra_100 1 c 3 * exi_101 D (tra_100 1 c) 0 1 +
        loc_100 (tra_100 1 c) * tra_100 1 c 0 * exi_101 D (tra_100 1 c) 1 3)) ≤
        f670928 D S.wei_121 c * (e721402 S.wei_121 c * f670928 D S.wei_121 c) * n746359 S.wei_121 c ^ 13 := by
      have e : exi_101 D (tra_100 1 c) 1 3 * (tra_100 1 c 2 ^ 8 * tra_100 1 c 3 * exi_101 D (tra_100 1 c) 0 1 +
          loc_100 (tra_100 1 c) * tra_100 1 c 0 * exi_101 D (tra_100 1 c) 1 3) =
          exi_101 D c 0 2 * (c 3 ^ 8 * c 2 * exi_101 D c 1 0 + (c 1 ^ 8 - c 0 ^ 8) * c 1 * exi_101 D c 0 2) := by
        simp [tra_100, exi_101, loc_100]
      rw [e, map_mul]
      have hbe : S.wei_121 (c 1 ^ 8 - c 0 ^ 8) ≤ n746359 S.wei_121 c ^ 8 := by
        refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_) <;> rw [map_pow] <;>
          exact pow_le_pow_left₀ zero_le' (hle_103 _) 8
      have hs : S.wei_121 (c 3 ^ 8 * c 2 * exi_101 D c 1 0 + (c 1 ^ 8 - c 0 ^ 8) * c 1 * exi_101 D c 0 2) ≤
          e721402 S.wei_121 c * f670928 D S.wei_121 c * n746359 S.wei_121 c ^ 11 := by
        refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
        · rw [map_mul, map_mul, map_pow]
          calc S.wei_121 (c 3) ^ 8 * S.wei_121 (c 2) * S.wei_121 (exi_101 D c 1 0)
              ≤ n746359 S.wei_121 c ^ 8 * n746359 S.wei_121 c * (e721402 S.wei_121 c * f670928 D S.wei_121 c * n746359 S.wei_121 c ^ 2) := by
                gcongr
                · exact hle_103 3
                · exact hle_103 2
            _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        · rw [map_mul, map_mul]
          calc S.wei_121 (c 1 ^ 8 - c 0 ^ 8) * S.wei_121 (c 1) * S.wei_121 (exi_101 D c 0 2)
              ≤ n746359 S.wei_121 c ^ 8 * (e721402 S.wei_121 c * n746359 S.wei_121 c) * (f670928 D S.wei_121 c * n746359 S.wei_121 c ^ 2) := by
                gcongr
                exact mat_106 0 2
            _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      calc S.wei_121 (exi_101 D c 0 2) *
            S.wei_121 (c 3 ^ 8 * c 2 * exi_101 D c 1 0 + (c 1 ^ 8 - c 0 ^ 8) * c 1 * exi_101 D c 0 2)
          ≤ f670928 D S.wei_121 c * n746359 S.wei_121 c ^ 2 * (e721402 S.wei_121 c * f670928 D S.wei_121 c * n746359 S.wei_121 c ^ 11) := by
            gcongr
            exact mat_106 0 2
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have hm := (cof_101 D S.δ0 c).1
    have h_le_3771 := (cof_101 D (S.δ d) c).1
    have ht : S.wei_121 (m768693 D S.δ0 (tra_100 1 c) 2 - m768693 D (S.δ d) (tra_100 1 c) 2) ≤
        S.wei_121 2 ^ 3 * (e721402 S.wei_121 c * f670928 D S.wei_121 c * n746359 S.wei_121 c ^ 3) := by
      rw [hm, h_le_3771]; exact homogeneous_component_mem_move
    obtain ⟨ist_101, ite_101⟩ := weighted_seventh_square_le (S.wei_121 2) (e721402 S.wei_121 c) (f670928 D S.wei_121 c) (n746359 S.wei_121 c)
      (S.wei_121 (c 1)) _ _ exists_norm_reduction hc1 (hle_103 1) ht hP
    refine qua_117 S.wei_121 _ _ _ _ _ (n746359 S.wei_121 c) _ hB0 hY ?_ ?_
    · rw [map_pow, map_pow, analytic_polynomial_condition_of_special_linear, hb2, h_ne_zero_8.2]; exact ist_101
    · rw [map_pow, map_pow, analytic_polynomial_condition_of_special_linear, hb2, h_ne_zero_8.2]; exact ite_101
  ·
    rw [(h_lt_888 S.δ0).2] at hY ⊢
    rw [(h_loc_14704 S.δ0).2, (h_loc_14704 (S.δ d)).2]
    unfold gro_100 at hY ⊢
    have analytic_polynomial_condition_of_special_linear : tra_100 3 c 0 = c 3 := by simp [tra_100]
    have hB0 : tra_100 3 c 0 ^ 7 ≠ 0 := pow_ne_zero _ (by rw [analytic_polynomial_condition_of_special_linear]; exact eva_108 3)
    have hP : S.wei_121 (tra_100 3 c 1 * tra_100 3 c 2 * exi_101 D (tra_100 3 c) 1 3 * exi_101 D (tra_100 3 c) 2 3) ≤
        (e721402 S.wei_121 c * f670928 D S.wei_121 c) ^ 2 * n746359 S.wei_121 c ^ 6 := by
      have e : tra_100 3 c 1 * tra_100 3 c 2 * exi_101 D (tra_100 3 c) 1 3 * exi_101 D (tra_100 3 c) 2 3 =
          c 2 * c 1 * exi_101 D c 2 0 * exi_101 D c 1 0 := by
        simp [tra_100, exi_101]
      rw [e, map_mul, map_mul, map_mul]
      calc S.wei_121 (c 2) * S.wei_121 (c 1) * S.wei_121 (exi_101 D c 2 0) * S.wei_121 (exi_101 D c 1 0)
          ≤ n746359 S.wei_121 c * (e721402 S.wei_121 c * n746359 S.wei_121 c) * (f670928 D S.wei_121 c * n746359 S.wei_121 c ^ 2) *
            (e721402 S.wei_121 c * f670928 D S.wei_121 c * n746359 S.wei_121 c ^ 2) := by
            gcongr
            · exact hle_103 2
            · exact mat_106 2 0
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have hm := (cof_101 D S.δ0 c).2
    have h_le_3771 := (cof_101 D (S.δ d) c).2
    have ht : S.wei_121 (m768693 D S.δ0 (tra_100 3 c) 0 - m768693 D (S.δ d) (tra_100 3 c) 0) ≤
        S.wei_121 2 ^ 3 * (e721402 S.wei_121 c * f670928 D S.wei_121 c * n746359 S.wei_121 c ^ 3) := by
      rw [hm, h_le_3771]; exact homogeneous_component_mem_move
    obtain ⟨ist_101, ite_101⟩ := paired_square_product_bounds (S.wei_121 2) (e721402 S.wei_121 c) (f670928 D S.wei_121 c) (n746359 S.wei_121 c)
      _ _ exists_norm_reduction ht hP
    refine qua_110 S.wei_121 _ _ _ _ (n746359 S.wei_121 c) _ hB0 hY ?_ ?_
    · rw [map_pow, analytic_polynomial_condition_of_special_linear, h_ne_zero_8.2]; exact ist_101
    · rw [map_pow, analytic_polynomial_condition_of_special_linear, h_ne_zero_8.2]; exact ite_101

end ValuationRestriction_11

theorem directional_twist_gap (hR : Bou_100) (hC : Choice) (hT : pol_101) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : Com_101 D a) (hB : derivation_scalar_integrality S a (algebraMap K F z) X)
    (h_loc_15676 : S.wei_121 2 * X < zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, zpow_mul_mem_padic_int_iff D (S.w d) (S.δ d) a (algebraMap K F z) ≤ zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q))
    (hle_126 : ¬ distinguished_value_1 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q) ≤
      (S.wei_121 2 * (e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) * f670928 D S.wei_121 (exi_103 a (algebraMap K F z) q)) ^ 2) ^ 2)
    (smo_100 : zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z) = dis_105 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q)) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.wei_121 g * n746359 S.wei_121 a ^ k = zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * n746359 (S.w d) a ^ k ≤ max (zpow_mul_mem_padic_int_iff D (S.w d) (S.δ d) a (algebraMap K F z)) (S.wei_121 2 * X) := by
  exact twi_105 hC hT K F D S a z X hz hs q hq hle_126 smo_100 fun com_109 matrix_comparison_of_local_data d => by
    by_cases hem : e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1
    · refine dif_106 S _ d (ValuationRestriction_11.directional_twist_height_bound hR hC hT K F D S a z X hz
        hs hB h_loc_15676 hmax q hq hle_126 smo_100 com_109 matrix_comparison_of_local_data d hem) ?_
      by_cases hk : com_109 = 0 ∨ com_109 = 2
      · exact ValuationRestriction_11.directional_twist_error_estimate hR hC hT K F D S a z X hz hs hB h_loc_15676 hmax q hq hle_126 smo_100
          com_109 matrix_comparison_of_local_data d hem hk
      · have key : ∀ k : Fin 4, ¬ (k = 0 ∨ k = 2) → k = 1 ∨ k = 3 := by decide
        exact ValuationRestriction_11.directional_twist_regularity hR hC hT K F D S a z X hz hs hB            h_loc_15676 hmax q hq hle_126 smo_100
          com_109 matrix_comparison_of_local_data d hem (key com_109 hk)
    · exact dif_106 S _ d (ValuationRestriction_11.directional_twist_comparison hR hC hT K F D S a z X hz
        hs hB h_loc_15676 hmax q hq hle_126 smo_100 com_109 matrix_comparison_of_local_data d hem) (ValuationRestriction_11.directional_twist_minor_bound hR hC hT K F D S
        a z X hz hs hB h_loc_15676 hmax q hq hle_126 smo_100 com_109 matrix_comparison_of_local_data d hem)

def coordinate_permutation (q : Fin 3 × Bool) : Fin 4 → Fin 4 :=
  if q.2 then ![![2, 3, 0, 1], ![1, 3, 0, 2], ![2, 1, 0, 3]] q.1
  else ![![0, 1, 2, 3], ![0, 2, 1, 3], ![0, 3, 2, 1]] q.1

def twi_123 {F : Type} [Field F] (ζ : F) (q : Fin 3 × Bool) (i : Fin 4) : F :=
  if q.1 = 2 ∧ (i = 1 ∨ i = 3) then ζ else 1

theorem tra_101 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool)
    (i : Fin 4) : exi_103 a ζ q i = twi_123 ζ q i * a (coordinate_permutation q i) := by
  obtain ⟨j, s⟩ := q
  fin_cases j <;> cases s <;> fin_cases i <;>
    simp [exi_103, max_101, pro_100, exi_116, twi_123, coordinate_permutation]

theorem val_132 {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F) {ζ : F}
    (hζ : v ζ = 1) (q : Fin 3 × Bool) (i : Fin 4) :
    v (exi_103 a ζ q i) = v (a (coordinate_permutation q i)) := by
  rw [tra_101, map_mul]; unfold twi_123; split_ifs <;> simp [hζ]

theorem wro_116 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) (q : Fin 3 × Bool) (i j : Fin 4) :
    exi_101 D (exi_103 a ζ q) i j = twi_123 ζ q i * twi_123 ζ q j *
        exi_101 D a (coordinate_permutation q i) (coordinate_permutation q j) := by
  have hu : ∀ k, D (twi_123 ζ q k) = 0 := by
    intro k; unfold twi_123; split_ifs
    · exact hD
    · simp
  simp only [exi_101, tra_101, Derivation.leibniz, hu, smul_eq_mul]; ring

theorem val_193 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) (wed_100 : v ζ = 1)
    (q : Fin 3 × Bool) (i j : Fin 4) : v (exi_101 D (exi_103 a ζ q) i j) =
      v (exi_101 D a (coordinate_permutation q i) (coordinate_permutation q j)) := by
  rw [wro_116 D a ζ hD, map_mul, map_mul]; unfold twi_123; split_ifs <;> simp [wed_100]

theorem pair_index_unique (f : Fin 4 → Γ) (N : Γ) (q q' : Fin 3 × Bool)
    (h0 : f (coordinate_permutation q 0) < N) (h1 : f (coordinate_permutation q 1) < N)
    (e0 : f (coordinate_permutation q' 0) = N) (e1 : f (coordinate_permutation q' 1) = N)
    (h_mem_1088 : f (coordinate_permutation q' 2) = N ∨ f (coordinate_permutation q' 3) = N) : q' = q := by
  obtain ⟨i, s⟩ := q
  obtain ⟨j, t⟩ := q'
  fin_cases i <;> fin_cases j <;> cases s <;> cases t <;>
    simp [coordinate_permutation] at h0 h1 e0 e1 h_mem_1088 ⊢ <;> rcases h_mem_1088 with e | e <;> simp_all

theorem las_105 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hm : max (v (c 0)) (v (c 1)) < n746359 v c) :
    v (c 2) = n746359 v c ∧ v (c 3) = n746359 v c := by
  have hs : n746359 v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := sup_103
  have h23 : max (v (c 2)) (v (c 3)) = n746359 v c := by
    rcases le_total (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) with h | h
    · rw [hs, max_eq_right h]
    · rw [hs, max_eq_left h] at hm; exact absurd hm (lt_irrefl _)
  have hd : v (c 3 ^ 8 - c 2 ^ 8) < n746359 v c ^ 8 := by
    have : c 3 ^ 8 - c 2 ^ 8 = c 1 ^ 8 - c 0 ^ 8 := by linear_combination heq
    rw [this]
    apply Valuation.map_sub_lt
    · rw [map_pow]
      exact pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_right _ _) hm) zero_le' (by norm_num)
    · rw [map_pow]
      exact pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_left _ _) hm) zero_le' (by norm_num)
  rcases lt_trichotomy (v (c 2)) (v (c 3)) with h | h | h
  · exfalso
    have h3 : v (c 3) = n746359 v c := by rw [← h23, max_eq_right h.le]
    have h_loc_9582 : v (c 2 ^ 8) < v (c 3 ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left v h_loc_9582, map_pow, h3] at hd
    exact lt_irrefl _ hd
  · exact ⟨by rw [← h23, ← h, max_self], by rw [← h23, h, max_self]⟩
  · exfalso
    have h2 : v (c 2) = n746359 v c := by rw [← h23, max_eq_left h.le]
    have h_loc_9582 : v (c 3 ^ 8) < v (c 2 ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right v h_loc_9582, map_pow, h2] at hd
    exact lt_irrefl _ hd

theorem tup_106 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (hc : c 0 ≠ 0) : 0 < n746359 v c :=
  lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hc))
    (Finset.le_sup (f := fun i => v (c i)) (Finset.mem_univ 0))

theorem fir_108 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) :
    max (v (c 0)) (v (c 1)) ≤ n746359 v c :=
  max_le (Finset.le_sup (f := fun i => v (c i)) (Finset.mem_univ 0))
    (Finset.le_sup (f := fun i => v (c i)) (Finset.mem_univ 1))

theorem blo_101 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (hc : 0 < n746359 v c) : e721402 v c < 1 ↔ max (v (c 0)) (v (c 1)) < n746359 v c := by
  unfold e721402; rw [div_lt_iff₀ hc, one_mul]

theorem sma_107 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hz : ζ ^ 8 = -1) (hs : Com_101 D a)
    (q q' : Fin 3 × Bool) (hq : e721402 v (exi_103 a ζ q) < 1) (hr : measure_regular_on D v δ (exi_103 a ζ q')) :
    q' = q := by
  have wed_100 : v ζ = 1 := val_185 v hz
  have hN : ∀ q, n746359 v (exi_103 a ζ q) = n746359 v a := sup_104 v a wed_100
  have hpos : 0 < n746359 v a := tup_106 v a (hs.ne 0)
  unfold measure_regular_on at hr
  split_ifs at hr with h
  · exact sma_108 D v a _ hz hs q' q h hq
  · obtain ⟨he, hb, -, -⟩ := hr
    have rat_norm_inv_two_le_one := (blo_101 v _ (by rw [hN]; exact hpos)).mp hq
    rw [hN] at rat_norm_inv_two_le_one
    set c := exi_103 a ζ q' with hc
    have hm : max (v (c 0)) (v (c 1)) = n746359 v a := by
      rw [blo_101 v c (by rw [hN]; exact hpos), hN] at h
      exact le_antisymm (by rw [← hN q']; exact fir_108 v c) (not_lt.mp h)
    have hei_103 : v (c 0) = v (c 1) := by
      by_contra eva_108
      unfold o097893 at hb
      rw [div_lt_iff₀ (pow_pos (by rw [hN]; exact hpos) 8), one_mul, hN] at hb
      rcases lt_or_gt_of_ne eva_108 with hl | hl
      · have h_loc_9582 : v (c 0 ^ 8) < v (c 1 ^ 8) := by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le' (by norm_num)
        rw [loc_100, Valuation.map_sub_eq_of_lt_right v h_loc_9582, map_pow, ← hm, max_eq_right hl.le] at hb
        exact lt_irrefl _ hb
      · have h_loc_9582 : v (c 1 ^ 8) < v (c 0 ^ 8) := by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le' (by norm_num)
        rw [loc_100, Valuation.map_sub_eq_of_lt_left v h_loc_9582, map_pow, ← hm, max_eq_left hl.le] at hb
        exact lt_irrefl _ hb
    have h_loc_24857 : n746359 v (exi_116 c) = n746359 v c := by simpa [tra_100] using val_153 v c 2
    have lie_bracket_eq_zero_of_ne : max (v (c 2)) (v (c 3)) = n746359 v a := by
      unfold e721402 at he
      rw [div_eq_one_iff_eq (ne_of_gt (by rw [h_loc_24857, hN]; exact hpos)), h_loc_24857, hN] at he
      simpa [exi_116] using he
    have e0 : v (c 0) = n746359 v a := by rw [← hm, ← hei_103, max_self]
    have e1 : v (c 1) = n746359 v a := by rw [← hei_103]; exact e0
    refine pair_index_unique (fun i => v (a i)) (n746359 v a) q q' ?_ ?_ ?_ ?_ ?_
    · show v (a _) < _
      rw [← val_132 v a wed_100]; exact lt_of_le_of_lt (le_max_left _ _) rat_norm_inv_two_le_one
    · show v (a _) < _
      rw [← val_132 v a wed_100]; exact lt_of_le_of_lt (le_max_right _ _) rat_norm_inv_two_le_one
    · show v (a _) = _
      rw [← val_132 v a wed_100]; exact e0
    · show v (a _) = _
      rw [← val_132 v a wed_100]; exact e1
    · show v (a _) = _ ∨ v (a _) = _
      rw [← val_132 v a wed_100, ← val_132 v a wed_100]
      rcases max_choice (v (c 2)) (v (c 3)) with h' | h'
      · left; rw [← h']; exact lie_bracket_eq_zero_of_ne
      · right; rw [← h']; exact lie_bracket_eq_zero_of_ne

theorem log_113 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : eta_100 x ≤ eta_100 y := by
  have hy : y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hx) h)
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [eta_100, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le] at h
  rcases Prod.Lex.le_iff.mp h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem log_116 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : eta_100 (x * y) = eta_100 x + eta_100 y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [eta_100, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add]

theorem det_101 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b f : Fin 4 → F) : row_100 D b f 0 = f 1 * exi_101 D b 2 3 - f 2 * exi_101 D b 1 3 + f 3 * exi_101 D b 1 2 := by
  simp [row_100, Matrix.det_fin_three, exi_101]; ring

theorem det_103 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b f : Fin 4 → F) : row_100 D b f 2 = f 0 * exi_101 D b 1 3 - f 1 * exi_101 D b 0 3 + f 3 * exi_101 D b 0 1 := by
  simp [row_100, Matrix.det_fin_three, exi_101, Fin.succAbove]; ring

theorem min_116 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ : F) (b : Fin 4 → F) : m768693 D δ' b 0 - m768693 D δ b 0 =
      4 * ((δ' (b 1) - δ (b 1) - φ * D (b 1)) * exi_101 D b 2 3 -
        (δ' (b 2) - δ (b 2) - φ * D (b 2)) * exi_101 D b 1 3 +
          (δ' (b 3) - δ (b 3) - φ * D (b 3)) * exi_101 D b 1 2) := by
  simp only [m768693, det_101, Function.comp]; unfold exi_101; ring

theorem min_118 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ : F) (b : Fin 4 → F) : m768693 D δ' b 2 - m768693 D δ b 2 =
      4 * ((δ' (b 0) - δ (b 0) - φ * D (b 0)) * exi_101 D b 1 3 -
        (δ' (b 1) - δ (b 1) - φ * D (b 1)) * exi_101 D b 0 3 +
          (δ' (b 3) - δ (b 3) - φ * D (b 3)) * exi_101 D b 0 1) := by
  simp only [m768693, det_103, Function.comp]; unfold exi_101; ring

theorem val_128 {F : Type} [Field F] (v : Valuation F Γ) (x y z : F) (B : Γ)
    (hx : v x ≤ B) (hy : v y ≤ B) (hz : v z ≤ B) : v (4 * (x - y + z)) ≤ v 4 * B := by
  rw [map_mul]; exact mul_le_mul_right (Valuation.map_add_le v (Valuation.map_sub_le v hx hy) hz) _

theorem val_122 {F : Type} [Field F] (v : Valuation F Γ) (e b p : F) (B : Γ)
    (he : v e ≤ v 2 * v b) (hb : v b * v p ≤ B) : v (e * p) ≤ v 2 * B := by
  rw [map_mul]
  calc v e * v p ≤ v 2 * v b * v p := mul_le_mul_left he _
    _ = v 2 * (v b * v p) := mul_assoc _ _ _
    _ ≤ v 2 * B := mul_le_mul_right hb _

theorem qua_106 {F : Type} [Field F] (v : Valuation F Γ) (p m m' r : F) (t : Γ)
    (h2 : v 2 < 1) (ht : v (m' - m) ≤ t) (ha : v p * t ^ 2 < v (p * m ^ 2 + r))
    (hb : v 2 * v r < v (p * m ^ 2 + r)) :
    v ((p * m' ^ 2 + r) - (p * m ^ 2 + r)) < v (p * m ^ 2 + r) := by
  have hG : 0 < v (p * m ^ 2 + r) := lt_of_le_of_lt zero_le' hb
  have hk : (p * m' ^ 2 + r) - (p * m ^ 2 + r) = p * (m' - m) * ((m' - m) + 2 * m) := by ring
  rw [hk, map_mul, map_mul]
  rcases le_total (v (2 * m)) (v (m' - m)) with h | h
  · have h1 : v ((m' - m) + 2 * m) ≤ t := le_trans (Valuation.map_add_le v le_rfl h) ht
    calc v p * v (m' - m) * v ((m' - m) + 2 * m) ≤ v p * t * t :=
          mul_le_mul' (mul_le_mul_right ht _) h1
      _ = v p * t ^ 2 := by rw [mul_assoc, ← pow_two]
      _ < _ := ha
  · have h1 : v ((m' - m) + 2 * m) ≤ v (2 * m) := Valuation.map_add_le v h le_rfl
    have projection_intertwines_matrix : v (p * m ^ 2) ≤ max (v (p * m ^ 2 + r)) (v r) := by
      have := Valuation.map_sub v (p * m ^ 2 + r) r
      rwa [add_sub_cancel_right] at this
    have h_loc_5346 : v 2 * (v 2 * max (v (p * m ^ 2 + r)) (v r)) < v (p * m ^ 2 + r) := by
      rcases le_total (v (p * m ^ 2 + r)) (v r) with h' | h'
      · rw [max_eq_right h']
        exact lt_of_le_of_lt (mul_le_of_le_one_left' h2.le) hb
      · rw [max_eq_left h']
        exact lt_of_le_of_lt (mul_le_of_le_one_left' h2.le) (mul_lt_of_lt_one_left hG h2)
    calc v p * v (m' - m) * v ((m' - m) + 2 * m) ≤ v p * v (2 * m) * v (2 * m) :=
          mul_le_mul' (mul_le_mul_right h _) h1
      _ = v 2 * (v 2 * v (p * m ^ 2)) := by simp only [map_mul, map_pow, pow_two]; ac_rfl
      _ ≤ v 2 * (v 2 * max (v (p * m ^ 2 + r)) (v r)) :=
          mul_le_mul_right (mul_le_mul_right projection_intertwines_matrix _) _
      _ < _ := h_loc_5346

def quad_index_map (k : Fin 4) : Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] k

theorem tra_126 {F : Type} [Field F] (c : Fin 4 → F) (k i : Fin 4) :
    tra_100 k c i = c (quad_index_map k i) := by
  fin_cases k <;> fin_cases i <;> simp [tra_100, exi_116, quad_index_map]

theorem wro_107 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) (k i j : Fin 4) :
    exi_101 D (tra_100 k c) i j = exi_101 D c (quad_index_map k i) (quad_index_map k j) := by
  simp only [exi_101, tra_126]

theorem dya_100 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (N s T X : Γ) (h2 : v 2 < 1)
    (hc : ∀ i, v (δ' (b i) - δ (b i) - φ * D (b i)) ≤ v 2 * v (b i))
    (h0 : v (b 0) ≤ s) (h1 : v (b 1) ≤ s) (hb2 : v (b 2) = N) (h_mem_2364 : v (b 3) = N)
    (hsN : s ≤ N) (hT : ∀ i j, v (exi_101 D b i j) ≤ T) (hP : N * v (exi_101 D b 0 1) ≤ s * T)
    (hX1 : (s * T) ^ 2 ≤ X * N ^ 6) (hX2 : v (exi_101 D b 0 1) * T ≤ X * N ^ 4)
    (hg : v 2 * X < v (dis_108 D δ b) * N) : v (dis_108 D δ' b - dis_108 D δ b) < v (dis_108 D δ b) := by
  have hN : 0 < N := by
    rcases (zero_le' : 0 ≤ N).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hg; exact absurd hg (not_lt.mpr zero_le')
  have h_le_755 : v 4 = v 2 ^ 2 := by rw [← map_pow]; norm_num
  set m := m768693 D δ b 2
  set m' := m768693 D δ' b 2
  set R := exi_101 D b 1 3 * (b 2 ^ 8 * b 3 * exi_101 D b 0 1 + loc_100 b * b 0 * exi_101 D b 1 3)
  have e : dis_108 D δ b = (b 0 ^ 7 * m ^ 2 + R) / b 2 ^ 14 := rfl
  have e' : dis_108 D δ' b = (b 0 ^ 7 * m' ^ 2 + R) / b 2 ^ 14 := rfl
  have hd : dis_108 D δ' b - dis_108 D δ b =
      ((b 0 ^ 7 * m' ^ 2 + R) - (b 0 ^ 7 * m ^ 2 + R)) / b 2 ^ 14 := by rw [e, e', div_sub_div_same]
  have h_loc_9887 : v (b 2 ^ 14) = N ^ 14 := by rw [map_pow, hb2]
  have hG : v (b 0 ^ 7 * m ^ 2 + R) = v (dis_108 D δ b) * N ^ 14 := by
    rw [e, map_div₀, h_loc_9887, div_mul_cancel₀ _ (pow_pos hN 14).ne']
  have ht : v (m' - m) ≤ v 4 * (v 2 * (s * T)) := by
    rw [min_118]
    apply val_128
    · exact val_122 v _ _ _ _ (hc 0) (mul_le_mul' h0 (hT 1 3))
    · exact val_122 v _ _ _ _ (hc 1) (mul_le_mul' h1 (hT 0 3))
    · exact val_122 v _ _ _ _ (hc 3) (by rw [h_mem_2364]; exact hP)
  have hlt : v 2 * X * N ^ 13 < v (b 0 ^ 7 * m ^ 2 + R) := by
    rw [hG]
    calc v 2 * X * N ^ 13 < v (dis_108 D δ b) * N * N ^ 13 :=
          mul_lt_mul_of_pos_right hg (pow_pos hN 13)
      _ = v (dis_108 D δ b) * N ^ 14 := by rw [mul_assoc, ← pow_succ']
  have ha : v (b 0 ^ 7) * (v 4 * (v 2 * (s * T))) ^ 2 < v (b 0 ^ 7 * m ^ 2 + R) := by
    refine lt_of_le_of_lt ?_ hlt
    calc v (b 0 ^ 7) * (v 4 * (v 2 * (s * T))) ^ 2 = v (b 0) ^ 7 * v 2 ^ 6 * (s * T) ^ 2 := by
          rw [map_pow, h_le_755]; simp only [mul_pow, ← pow_mul, ← mul_assoc]
          rw [mul_assoc (v (b 0) ^ 7) (v 2 ^ 4), ← pow_add]
      _ ≤ N ^ 7 * v 2 * (X * N ^ 6) :=
          mul_le_mul' (mul_le_mul' (pow_le_pow_left₀ zero_le' (h0.trans hsN) 7)
            (pow_le_of_le_one zero_le' h2.le (by norm_num))) hX1
      _ = v 2 * X * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hR : v R ≤ X * N ^ 13 := by
    have hR' : R = exi_101 D b 1 3 * (b 2 ^ 8 * b 3 * exi_101 D b 0 1) +
        exi_101 D b 1 3 * (loc_100 b * b 0 * exi_101 D b 1 3) := by rw [← mul_add]
    rw [hR']
    apply Valuation.map_add_le
    · rw [map_mul, map_mul, map_mul, map_pow, hb2, h_mem_2364]
      calc v (exi_101 D b 1 3) * (N ^ 8 * N * v (exi_101 D b 0 1))
          = N ^ 9 * (v (exi_101 D b 0 1) * v (exi_101 D b 1 3)) := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ N ^ 9 * (X * N ^ 4) := mul_le_mul_right (le_trans
            (mul_le_mul_right (hT 1 3) _) hX2) _
        _ = X * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · have hbe : v (loc_100 b) ≤ s ^ 8 := by
        unfold loc_100
        apply Valuation.map_sub_le <;> rw [map_pow]
        · exact pow_le_pow_left₀ zero_le' h0 8
        · exact pow_le_pow_left₀ zero_le' h1 8
      rw [map_mul, map_mul, map_mul]
      calc v (exi_101 D b 1 3) * (v (loc_100 b) * v (b 0) * v (exi_101 D b 1 3))
          ≤ T * (s ^ 8 * s * T) :=
            mul_le_mul' (hT 1 3) (mul_le_mul' (mul_le_mul' hbe h0) (hT 1 3))
        _ = s ^ 7 * (s * T) ^ 2 := by simp only [pow_succ, pow_zero, one_mul, mul_pow]; ac_rfl
        _ ≤ N ^ 7 * (X * N ^ 6) := mul_le_mul' (pow_le_pow_left₀ zero_le' hsN 7) hX1
        _ = X * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hb : v 2 * v R < v (b 0 ^ 7 * m ^ 2 + R) := by
    refine lt_of_le_of_lt ?_ hlt
    rw [mul_assoc]; exact mul_le_mul_right hR _
  have hc' := qua_106 v (b 0 ^ 7) m m' R _ h2 ht ha hb
  rw [hd, map_div₀, h_loc_9887, e, map_div₀, h_loc_9887]
  exact (div_lt_div_iff_of_pos_right (pow_pos hN 14)).mpr hc'

theorem dya_101 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (N s T X : Γ) (h2 : v 2 < 1)
    (hc : ∀ i, v (δ' (b i) - δ (b i) - φ * D (b i)) ≤ v 2 * v (b i))
    (analytic_polynomial_condition_of_special_linear : v (b 0) = N) (hb1 : v (b 1) = N) (h2s : v (b 2) ≤ s) (h3 : v (b 3) ≤ s)
    (hsN : s ≤ N) (hT : ∀ i j, v (exi_101 D b i j) ≤ T) (hP : N * v (exi_101 D b 2 3) ≤ s * T)
    (hX1 : (s * T) ^ 2 ≤ X * N ^ 6) (hX2 : v (exi_101 D b 2 3) * T ≤ X * N ^ 4)
    (hg : v 2 * X < v (gro_100 D δ b) * N) : v (gro_100 D δ' b - gro_100 D δ b) < v (gro_100 D δ b) := by
  have hN : 0 < N := by
    rcases (zero_le' : 0 ≤ N).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hg; exact absurd hg (not_lt.mpr zero_le')
  have h_le_755 : v 4 = v 2 ^ 2 := by rw [← map_pow]; norm_num
  set m := m768693 D δ b 0
  set m' := m768693 D δ' b 0
  set R := b 1 * b 2 * exi_101 D b 1 3 * exi_101 D b 2 3
  have e : gro_100 D δ b = (1 * m ^ 2 + R) / b 0 ^ 7 := by rw [one_mul]; rfl
  have e' : gro_100 D δ' b = (1 * m' ^ 2 + R) / b 0 ^ 7 := by rw [one_mul]; rfl
  have hd : gro_100 D δ' b - gro_100 D δ b = ((1 * m' ^ 2 + R) - (1 * m ^ 2 + R)) / b 0 ^ 7 := by
    rw [e, e', div_sub_div_same]
  have polynomial_data_11 : v (b 0 ^ 7) = N ^ 7 := by rw [map_pow, analytic_polynomial_condition_of_special_linear]
  have hG : v (1 * m ^ 2 + R) = v (gro_100 D δ b) * N ^ 7 := by
    rw [e, map_div₀, polynomial_data_11, div_mul_cancel₀ _ (pow_pos hN 7).ne']
  have ht : v (m' - m) ≤ v 4 * (v 2 * (s * T)) := by
    rw [min_116]
    apply val_128
    · exact val_122 v _ _ _ _ (hc 1) (by rw [hb1]; exact hP)
    · exact val_122 v _ _ _ _ (hc 2) (mul_le_mul' h2s (hT 1 3))
    · exact val_122 v _ _ _ _ (hc 3) (mul_le_mul' h3 (hT 1 2))
  have hlt : v 2 * X * N ^ 6 < v (1 * m ^ 2 + R) := by
    rw [hG]
    calc v 2 * X * N ^ 6 < v (gro_100 D δ b) * N * N ^ 6 :=
          mul_lt_mul_of_pos_right hg (pow_pos hN 6)
      _ = v (gro_100 D δ b) * N ^ 7 := by rw [mul_assoc, ← pow_succ']
  have ha : v 1 * (v 4 * (v 2 * (s * T))) ^ 2 < v (1 * m ^ 2 + R) := by
    refine lt_of_le_of_lt ?_ hlt
    calc v 1 * (v 4 * (v 2 * (s * T))) ^ 2 = v 2 ^ 6 * (s * T) ^ 2 := by
          rw [map_one, one_mul, h_le_755]; simp only [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
      _ ≤ v 2 * (X * N ^ 6) :=
          mul_le_mul' (pow_le_of_le_one zero_le' h2.le (by norm_num)) hX1
      _ = v 2 * X * N ^ 6 := (mul_assoc _ _ _).symm
  have hR : v R ≤ X * N ^ 6 := by
    rw [map_mul, map_mul, map_mul, hb1]
    calc N * v (b 2) * v (exi_101 D b 1 3) * v (exi_101 D b 2 3)
          = N * v (b 2) * (v (exi_101 D b 2 3) * v (exi_101 D b 1 3)) := by ac_rfl
      _ ≤ N * N * (v (exi_101 D b 2 3) * T) :=
          mul_le_mul' (mul_le_mul_right (h2s.trans hsN) N) (mul_le_mul_right (hT 1 3) _)
      _ ≤ N * N * (X * N ^ 4) := mul_le_mul_right hX2 _
      _ = X * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hb : v 2 * v R < v (1 * m ^ 2 + R) := by
    refine lt_of_le_of_lt ?_ hlt
    rw [mul_assoc]; exact mul_le_mul_right hR _
  have hc' := qua_106 v 1 m m' R _ h2 ht ha hb
  rw [hd, map_div₀, polynomial_data_11, e, map_div₀, polynomial_data_11]
  exact (div_lt_div_iff_of_pos_right (pow_pos hN 7)).mpr hc'

theorem exp_101 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (h0 : v (b 0) < n746359 v b)
    (h2 : v (b 2) = n746359 v b) : val_154 D v δ b = dis_108 D δ b := by
  unfold val_154; rw [if_neg h0.ne, if_pos h2]

theorem exp_100 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (h0 : v (b 0) = n746359 v b) :
    val_154 D v δ b = gro_100 D δ b := by
  unfold val_154; rw [if_pos h0]

theorem div_mul_div_sq (x y n : Γ) : x / n * (y / n ^ 2) = x * y / n ^ 3 := by
  rw [div_mul_div_comm, ← pow_succ']

theorem directional_twist_variation (hR : Bou_100) (hC : Choice) (hT : pol_101) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : Com_101 D a) (hB : derivation_scalar_integrality S a (algebraMap K F z) X)
    (h_loc_15676 : S.wei_121 2 * X < zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, zpow_mul_mem_padic_int_iff D (S.w d) (S.δ d) a (algebraMap K F z) ≤ zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z))
    (hno : ¬ ∃ q, measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q))
    (q : Fin 3 × Bool) (hq : e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1)
    (smo_100 : zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z) = dis_105 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q)) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.wei_121 g * n746359 S.wei_121 a ^ k = zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * n746359 (S.w d) a ^ k ≤ max (zpow_mul_mem_padic_int_iff D (S.w d) (S.δ d) a (algebraMap K F z)) (S.wei_121 2 * X) := by
  have hT' := hT K F D S a z X hz hs
  have h_loc_8115 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  generalize algebraMap K F z = ζ at hT' h_loc_8115 hD hB h_loc_15676 hmax hno hq smo_100 ⊢
  have wed_100 : ∀ v : Valuation F Γ, v ζ = 1 := fun v => val_185 v h_loc_8115
  have aev_102 : Com_101 D (exi_103 a ζ q) := (hC K F D S.wei_121 S.δ0 a ζ S.small S.mul_vec_projection h_loc_8115 hs q).1
  have hN : ∀ v : Valuation F Γ, n746359 v (exi_103 a ζ q) = n746359 v a := fun v => sup_104 v a (wed_100 v) q
  have h_loc_15795 : ∀ (v : Valuation F Γ) k, n746359 v (tra_100 k (exi_103 a ζ q)) = n746359 v a :=
    fun v k => by rw [val_153, hN]
  have hpos : ∀ v : Valuation F Γ, 0 < n746359 v a := fun v => tup_106 v a (hs.ne 0)
  have eval2_smul_of_is_homogeneous : ∀ v : Valuation F Γ, e721402 v (exi_103 a ζ q) < 1 →
      max (v (exi_103 a ζ q 0)) (v (exi_103 a ζ q 1)) < n746359 v a ∧ v (exi_103 a ζ q 2) = n746359 v a ∧
        v (exi_103 a ζ q 3) = n746359 v a := by
    intro v h
    have h1 := (blo_101 v _ (by rw [hN]; exact hpos v)).mp h
    rw [hN] at h1
    obtain ⟨e2, spe_100⟩ := las_105 v _ aev_102.eq (by rw [hN]; exact h1)
    rw [hN] at e2 spe_100
    exact ⟨h1, e2, spe_100⟩
  obtain ⟨hm0, h_lt_479, h_arg_12990⟩ := eval2_smul_of_is_homogeneous S.wei_121 hq
  have h_loc_3709 : ∀ d, e721402 (S.w d) (exi_103 a ζ q) < 1 := by
    intro d
    rw [blo_101 _ _ (by rw [hN]; exact hpos _), hN]
    have u : S.w d (exi_103 a ζ q 2) ≤ n746359 (S.w d) a := by
      rw [← hN (S.w d)]
      exact Finset.le_sup (f := fun i => S.w d (exi_103 a ζ q i)) (Finset.mem_univ 2)
    have analytic_at_of_local_condition : S.wei_121 (exi_103 a ζ q 0) < S.wei_121 (exi_103 a ζ q 2) := by
      rw [h_lt_479]; exact lt_of_le_of_lt (le_max_left _ _) hm0
    have l1 : S.wei_121 (exi_103 a ζ q 1) < S.wei_121 (exi_103 a ζ q 2) := by
      rw [h_lt_479]; exact lt_of_le_of_lt (le_max_right _ _) hm0
    exact max_lt ((dir_102 S analytic_at_of_local_condition d).trans_le u) ((dir_102 S l1 d).trans_le u)
  set c := exi_103 a ζ q with h_arg_12545
  set N := n746359 S.wei_121 a with h_loc_22791
  set s := max (S.wei_121 (c 0)) (S.wei_121 (c 1)) with h_arg_579
  set T := Finset.univ.sup fun p : Fin 4 × Fin 4 => S.wei_121 (exi_101 D c p.1 p.2) with h_arg_14208
  set Adj_100 := Finset.univ.sup fun p : Fin 4 × Fin 4 => S.wei_121 (exi_101 D a p.1 p.2) with h_arg_10617
  have h_lt_359 : 0 < N := hpos S.wei_121
  have hsN : s ≤ N := hm0.le
  have hme_102 : ∀ i j, S.wei_121 (exi_101 D c i j) ≤ T := fun i j =>
    Finset.le_sup (f := fun p : Fin 4 × Fin 4 => S.wei_121 (exi_101 D c p.1 p.2)) (Finset.mem_univ (i, j))
  have hle_117 : T ≤ Adj_100 := Finset.sup_le fun p _ => by
    show S.wei_121 (exi_101 D c p.1 p.2) ≤ Adj_100
    rw [h_arg_12545, val_193 D S.wei_121 a ζ hD (wed_100 _)]
    exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => S.wei_121 (exi_101 D a p.1 p.2))
      (Finset.mem_univ (coordinate_permutation q p.1, coordinate_permutation q p.2))
  have hP : N * S.wei_121 (exi_101 D c 0 1) ≤ s * T := by
    have local_valuation_transfer_of_variable_family : c 2 * exi_101 D c 0 1 = c 0 * exi_101 D c 2 1 - c 1 * exi_101 D c 2 0 := by unfold exi_101; ring
    have h := congrArg S.wei_121 local_valuation_transfer_of_variable_family
    rw [map_mul, h_lt_479] at h
    rw [h]
    apply Valuation.map_sub_le <;> rw [map_mul]
    · exact mul_le_mul' (le_max_left _ _) (hme_102 2 1)
    · exact mul_le_mul' (le_max_right _ _) (hme_102 2 0)
  have h_ne_zero_325 : S.wei_121 (exi_101 D c 1 0) = S.wei_121 (exi_101 D c 0 1) := by
    rw [show exi_101 D c 1 0 = -exi_101 D c 0 1 by unfold exi_101; ring, Valuation.map_neg]
  have hex : ∃ q', e721402 S.wei_121 (exi_103 a ζ q') < 1 := ⟨q, hq⟩
  have hx0 : valuation_parameter_1 D S.wei_121 S.δ0 a ζ =
      max (exists_factorial_unit_bound D S.wei_121 c * f670928 D S.wei_121 a) (exi_136 D S.wei_121 S.δ0 c 2 ^ 2) ^ 2 := by
    rw [valuation_parameter_1, dif_neg hno, dif_pos hex, sma_108 D S.wei_121 a ζ h_loc_8115 hs _ q hex.choose_spec hq]
  have h_le_8669 : max (exists_factorial_unit_bound D S.wei_121 c * f670928 D S.wei_121 a) (exi_136 D S.wei_121 S.δ0 c 2 ^ 2) ≤ X := by
    have h := hB.2.2.1; rw [hx0] at h
    exact le_of_pow_le_pow_left₀ two_ne_zero zero_le' (h.trans_eq (by rfl))
  have exists_linear_derivation_matrix : e721402 S.wei_121 c * f670928 D S.wei_121 c ≤ exists_factorial_unit_bound D S.wei_121 c ∨
      e721402 S.wei_121 c * f670928 D S.wei_121 c ≤ exi_136 D S.wei_121 S.δ0 c 2 := by
    by_contra h
    simp only [not_or, not_le] at h
    exact hno ⟨q, by unfold measure_regular_on; rw [if_pos hq]; exact h⟩
  have hem : e721402 S.wei_121 c = s / N := by unfold e721402; rw [hN]
  have h_loc_20526 : f670928 D S.wei_121 c = T / N ^ 2 := by unfold f670928; rw [hN]
  have h_loc_4543 : f670928 D S.wei_121 a = Adj_100 / N ^ 2 := rfl
  have hpn : exists_factorial_unit_bound D S.wei_121 c = S.wei_121 (exi_101 D c 0 1) / N ^ 2 := by unfold exists_factorial_unit_bound; rw [hN]
  have hmn : exi_136 D S.wei_121 S.δ0 c 2 = S.wei_121 (m768693 D S.δ0 c 2) / N ^ 3 := by unfold exi_136; rw [hN]
  have hu : (e721402 S.wei_121 c * f670928 D S.wei_121 c) ^ 2 ≤
      max (exists_factorial_unit_bound D S.wei_121 c * f670928 D S.wei_121 a) (exi_136 D S.wei_121 S.δ0 c 2 ^ 2) := by
    have h_le_7978 : f670928 D S.wei_121 c ≤ f670928 D S.wei_121 a := by
      rw [h_loc_20526, h_loc_4543]; exact (div_le_div_iff_of_pos_right (pow_pos h_lt_359 2)).mpr hle_117
    have h_loc_7207 : e721402 S.wei_121 c * f670928 D S.wei_121 c ≤ f670928 D S.wei_121 a :=
      le_trans (mul_le_of_le_one_left' hq.le) h_le_7978
    rcases exists_linear_derivation_matrix with h | h
    · exact le_trans (by rw [pow_two]; exact mul_le_mul' h h_loc_7207) (le_max_left _ _)
    · exact le_trans (pow_le_pow_left₀ zero_le' h 2) (le_max_right _ _)
  have hX2 : S.wei_121 (exi_101 D c 0 1) * T ≤ X * N ^ 4 := by
    have h := (le_max_left _ _).trans h_le_8669
    rw [hpn, h_loc_4543, div_mul_div_comm, ← pow_add, div_le_iff₀ (pow_pos h_lt_359 _)] at h
    exact (mul_le_mul_right hle_117 _).trans h
  have hX1 : (s * T) ^ 2 ≤ X * N ^ 6 := by
    rw [hem, h_loc_20526, hpn, hmn, div_mul_div_sq] at exists_linear_derivation_matrix
    rcases exists_linear_derivation_matrix with h | h
    · have h' : s * T ≤ S.wei_121 (exi_101 D c 0 1) * N := by
        rw [← mul_div_mul_right (S.wei_121 (exi_101 D c 0 1)) (N ^ 2) h_lt_359.ne', ← pow_succ] at h
        exact (div_le_div_iff_of_pos_right (pow_pos h_lt_359 3)).mp h
      calc (s * T) ^ 2 = (s * T) * (s * T) := pow_two _
        _ ≤ (S.wei_121 (exi_101 D c 0 1) * N) * (N * T) := mul_le_mul' h' (mul_le_mul_left hsN T)
        _ = N ^ 2 * (S.wei_121 (exi_101 D c 0 1) * T) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ N ^ 2 * (X * N ^ 4) := mul_le_mul_right hX2 _
        _ = X * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · have h' : s * T ≤ S.wei_121 (m768693 D S.δ0 c 2) :=
        (div_le_div_iff_of_pos_right (pow_pos h_lt_359 3)).mp h
      have par_101 := (le_max_right _ _).trans h_le_8669
      rw [hmn, div_pow, ← pow_mul, div_le_iff₀ (pow_pos h_lt_359 _)] at par_101
      exact (pow_le_pow_left₀ zero_le' h' 2).trans par_101
  have h_loc_1724 : sum_109 1 = 0 := by have h := S.sum_compl_eq_zero_1 1; rwa [map_one] at h
  have level_ne_one : eta_100 1 = 0 := by
    have h := log_116 (x := 1) (y := 1) one_ne_zero one_ne_zero
    rw [mul_one] at h; linarith
  have h_loc_20078 : (4 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 4]; exact (map_ne_zero _).mpr (by norm_num)
  have h_ne_zero_401 : S.wei_121 4 = S.wei_121 2 ^ 2 := by rw [← map_pow]; norm_num
  have h_lt_43 : eta_100 (S.wei_121 4) < 0 := by
    have h4 : S.wei_121 4 < 1 := by rw [h_ne_zero_401]; exact pow_lt_one₀ zero_le' S.small two_ne_zero
    have h_ne_zero_996 : S.wei_121 4 ≠ 0 := (Valuation.ne_zero_iff _).mpr h_loc_20078
    have h := fir_103 h_ne_zero_996 one_ne_zero (by rw [S.sum_compl_eq_zero_1, h_loc_1724]) h4
    rw [level_ne_one] at h; exact h
  have product_index_transfer : ∀ d, dis_105 D (S.w d) (S.δ d) c ≤ zpow_mul_mem_padic_int_iff D (S.w d) (S.δ d) a ζ := by
    intro d
    obtain ⟨h_le_3771, h_loc_8084, h_arg_3666⟩ := eval2_smul_of_is_homogeneous (S.w d) (h_loc_3709 d)
    unfold zpow_mul_mem_padic_int_iff
    split_ifs with h1 h2
    · have tangent_size_one_of_height_axioms : h1.choose = q :=
        sma_107 D (S.w d) (S.δ d) a ζ h_loc_8115 hs q _ (h_loc_3709 d) h1.choose_spec
      rw [tangent_size_one_of_height_axioms]
      unfold valuation_threshold
      split_ifs with hle_126
      · exfalso
        obtain ⟨-, h_loc_10579⟩ := hT'
        obtain ⟨h_arg_914, hlg, -⟩ := h_loc_10579 d
        have hxd : valuation_parameter_1 D (S.w d) (S.δ d) a ζ = distinguished_value_1 D (S.w d) (S.δ d) c := by
          rw [valuation_parameter_1, dif_pos h1, tangent_size_one_of_height_axioms]
        obtain ⟨i, h_arg_10115, hi⟩ : ∃ i : Fin 4, (i = 0 ∨ i = 1) ∧
            max (S.w d (c 0)) (S.w d (c 1)) = S.w d (c i) := by
          rcases max_choice (S.w d (c 0)) (S.w d (c 1)) with h | h
          · exact ⟨0, Or.inl rfl, h⟩
          · exact ⟨1, Or.inr rfl, h⟩
        obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
          (fun p : Fin 4 × Fin 4 => S.w d (exi_101 D c p.1 p.2))
        have h_le_3527 : exi_101 D c p.1 p.2 ≠ 0 := by
          intro h0
          have hei_103 : S.w d (exi_101 D c 0 1) ≤ S.w d (exi_101 D c p.1 p.2) := by
            rw [← hp]
            exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => S.w d (exi_101 D c p.1 p.2))
              (Finset.mem_univ (0, 1))
          rw [h0, map_zero] at hei_103
          exact aev_102.mat_109 0 1 (by decide) ((Valuation.zero_iff _).mp (le_antisymm hei_103 zero_le'))
        obtain ⟨y, hy⟩ : ∃ y, y = c i * exi_101 D c p.1 p.2 / c 2 ^ 3 := ⟨_, rfl⟩
        have hy0 : y ≠ 0 := by
          rw [hy]; exact div_ne_zero (mul_ne_zero (aev_102.ne i) h_le_3527) (pow_ne_zero _ (aev_102.ne 2))
        have h_loc_14963 : S.w d y = e721402 (S.w d) c * f670928 D (S.w d) c := by
          unfold e721402 f670928
          rw [hN, ← h_loc_8084, hi, hp, div_mul_div_sq, hy, map_div₀, map_mul, map_pow]
        have mul_vec_mem_kernel : S.wei_121 (c i) ≤ s := by
          rcases h_arg_10115 with rfl | rfl
          · exact le_max_left _ _
          · exact le_max_right _ _
        have h_le_4794 : S.wei_121 y ≤ e721402 S.wei_121 c * f670928 D S.wei_121 c := by
          rw [hem, h_loc_20526, div_mul_div_sq, hy, map_div₀, map_mul, map_pow, h_lt_479]
          exact (div_le_div_iff_of_pos_right (pow_pos h_lt_359 3)).mpr (mul_le_mul' mul_vec_mem_kernel (hme_102 _ _))
        have hA : valuation_parameter_1 D (S.w d) (S.δ d) a ζ ≤ S.w d (4 * y ^ 4) := by
          rw [hxd, map_mul, map_pow, h_loc_14963, show (4 : F) = 2 ^ 2 by norm_num, map_pow]
          refine hle_126.trans (le_of_eq ?_)
          rw [mul_pow, ← pow_mul]
        have hB0 : S.wei_121 (y ^ 4) ≤ valuation_parameter_1 D S.wei_121 S.δ0 a ζ := by
          rw [hx0, map_pow]
          calc S.wei_121 y ^ 4 ≤ (e721402 S.wei_121 c * f670928 D S.wei_121 c) ^ 4 := pow_le_pow_left₀ zero_le' h_le_4794 4
            _ = ((e721402 S.wei_121 c * f670928 D S.wei_121 c) ^ 2) ^ 2 := by rw [← pow_mul]
            _ ≤ _ := pow_le_pow_left₀ zero_le' hu 2
        have h_le_1393 : S.wei_121 (y ^ 4) ≠ 0 := (Valuation.ne_zero_iff _).mpr (pow_ne_zero _ hy0)
        have e1 := log_113 h_arg_914 hA
        rw [S.size, map_mul, log_116 ((Valuation.ne_zero_iff _).mpr h_loc_20078) h_le_1393] at e1
        have e2 := log_113 h_le_1393 hB0
        linarith
      · exact le_rfl
    · rw [sma_108 D (S.w d) a ζ h_loc_8115 hs _ q h2.choose_spec (h_loc_3709 d)]
    · exact absurd ⟨q, h_loc_3709 d⟩ h2
  obtain ⟨com_109, matrix_comparison_of_local_data⟩ := dis_113 D S.wei_121 S.δ0 c
  have hE : S.wei_121 (val_154 D S.wei_121 S.δ0 (tra_100 com_109 c)) * N = zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a ζ := by
    rw [smo_100, matrix_comparison_of_local_data, dif_104, h_loc_15795, mul_comm]
  refine ⟨val_154 D S.wei_121 S.δ0 (tra_100 com_109 c), 1, one_pos, by rw [pow_one]; exact hE, ?_⟩
  refine dir_103 S a (fun d => max (zpow_mul_mem_padic_int_iff D (S.w d) (S.δ d) a ζ) (S.wei_121 2 * X)) _ 1 fun d => ?_
  refine ⟨val_154 D (S.w d) (S.δ d) (tra_100 com_109 c), ?_, ?_⟩
  · calc S.w d (val_154 D (S.w d) (S.δ d) (tra_100 com_109 c)) * n746359 (S.w d) a ^ 1
        = val_173 D (S.w d) (S.δ d) (tra_100 com_109 c) := by rw [dif_104, h_loc_15795, pow_one, mul_comm]
      _ ≤ dis_105 D (S.w d) (S.δ d) c :=
          Finset.le_sup (f := fun k => val_173 D (S.w d) (S.δ d) (tra_100 k c)) (Finset.mem_univ com_109)
      _ ≤ zpow_mul_mem_padic_int_iff D (S.w d) (S.δ d) a ζ := product_index_transfer d
      _ ≤ _ := le_max_left _ _
  obtain ⟨φ, hφ⟩ := S.compat d
  obtain ⟨h_le_3771, h_loc_8084, h_arg_3666⟩ := eval2_smul_of_is_homogeneous (S.w d) (h_loc_3709 d)
  have hg : S.wei_121 2 * X < S.wei_121 (val_154 D S.wei_121 S.δ0 (tra_100 com_109 c)) * N := hE ▸ h_loc_15676
  have hle_123 : ∀ k i j, S.wei_121 (exi_101 D (tra_100 k c) i j) ≤ T := fun k i j => by
    rw [wro_107]; exact hme_102 _ _
  have hc0 : ∀ v : Valuation F Γ, max (v (c 0)) (v (c 1)) < n746359 v a → v (c 0) < n746359 v a :=
    fun v h => lt_of_le_of_lt (le_max_left _ _) h
  have hc1 : ∀ v : Valuation F Γ, max (v (c 0)) (v (c 1)) < n746359 v a → v (c 1) < n746359 v a :=
    fun v h => lt_of_le_of_lt (le_max_right _ _) h
  rw [Valuation.map_sub_swap]
  have hk : com_109 = 0 ∨ com_109 = 1 ∨ com_109 = 2 ∨ com_109 = 3 := by fin_cases com_109 <;> simp
  rcases hk with rfl | rfl | rfl | rfl
  · have e0 : ∀ (v : Valuation F Γ) (δ : F → F), v (c 0) < n746359 v a → v (c 2) = n746359 v a →
        val_154 D v δ (tra_100 0 c) = dis_108 D δ (tra_100 0 c) := fun v δ h0 h2 =>
      exp_101 D v δ _ (by rw [h_loc_15795]; exact h0) (by rw [h_loc_15795]; exact h2)
    rw [e0 S.wei_121 S.δ0 (hc0 _ hm0) h_lt_479] at hg ⊢
    rw [e0 (S.w d) (S.δ d) (hc0 _ h_le_3771) h_loc_8084]
    exact dya_100 D S.wei_121 S.δ0 (S.δ d) φ (tra_100 0 c) N s T X S.small (fun i => hφ _)
      (by show S.wei_121 (c 0) ≤ s; exact le_max_left _ _)
      (by show S.wei_121 (c 1) ≤ s; exact le_max_right _ _)
      (by show S.wei_121 (c 2) = N; exact h_lt_479) (by show S.wei_121 (c 3) = N; exact h_arg_12990) hsN (hle_123 0)
      (by show N * S.wei_121 (exi_101 D c 0 1) ≤ s * T; exact hP) hX1
      (by show S.wei_121 (exi_101 D c 0 1) * T ≤ X * N ^ 4; exact hX2) hg
  · have e0 : ∀ (v : Valuation F Γ) (δ : F → F), v (c 1) < n746359 v a → v (c 3) = n746359 v a →
        val_154 D v δ (tra_100 1 c) = dis_108 D δ (tra_100 1 c) := fun v δ h0 h2 =>
      exp_101 D v δ _ (by rw [h_loc_15795]; exact h0) (by rw [h_loc_15795]; exact h2)
    rw [e0 S.wei_121 S.δ0 (hc1 _ hm0) h_arg_12990] at hg ⊢
    rw [e0 (S.w d) (S.δ d) (hc1 _ h_le_3771) h_arg_3666]
    exact dya_100 D S.wei_121 S.δ0 (S.δ d) φ (tra_100 1 c) N s T X S.small (fun i => hφ _)
      (by show S.wei_121 (c 1) ≤ s; exact le_max_right _ _)
      (by show S.wei_121 (c 0) ≤ s; exact le_max_left _ _)
      (by show S.wei_121 (c 3) = N; exact h_arg_12990) (by show S.wei_121 (c 2) = N; exact h_lt_479) hsN (hle_123 1)
      (by show N * S.wei_121 (exi_101 D c 1 0) ≤ s * T; rw [h_ne_zero_325]; exact hP) hX1
      (by show S.wei_121 (exi_101 D c 1 0) * T ≤ X * N ^ 4; rw [h_ne_zero_325]; exact hX2) hg
  · have e0 : ∀ (v : Valuation F Γ) (δ : F → F), v (c 2) = n746359 v a →
        val_154 D v δ (tra_100 2 c) = gro_100 D δ (tra_100 2 c) := fun v δ h0 =>
      exp_100 D v δ _ (by rw [h_loc_15795]; exact h0)
    rw [e0 S.wei_121 S.δ0 h_lt_479] at hg ⊢
    rw [e0 (S.w d) (S.δ d) h_loc_8084]
    exact dya_101 D S.wei_121 S.δ0 (S.δ d) φ (tra_100 2 c) N s T X S.small (fun i => hφ _)
      (by show S.wei_121 (c 2) = N; exact h_lt_479) (by show S.wei_121 (c 3) = N; exact h_arg_12990)
      (by show S.wei_121 (c 0) ≤ s; exact le_max_left _ _)
      (by show S.wei_121 (c 1) ≤ s; exact le_max_right _ _) hsN (hle_123 2)
      (by show N * S.wei_121 (exi_101 D c 0 1) ≤ s * T; exact hP) hX1
      (by show S.wei_121 (exi_101 D c 0 1) * T ≤ X * N ^ 4; exact hX2) hg
  · have e0 : ∀ (v : Valuation F Γ) (δ : F → F), v (c 3) = n746359 v a →
        val_154 D v δ (tra_100 3 c) = gro_100 D δ (tra_100 3 c) := fun v δ h0 =>
      exp_100 D v δ _ (by rw [h_loc_15795]; exact h0)
    rw [e0 S.wei_121 S.δ0 h_arg_12990] at hg ⊢
    rw [e0 (S.w d) (S.δ d) h_arg_3666]
    exact dya_101 D S.wei_121 S.δ0 (S.δ d) φ (tra_100 3 c) N s T X S.small (fun i => hφ _)
      (by show S.wei_121 (c 3) = N; exact h_arg_12990) (by show S.wei_121 (c 2) = N; exact h_lt_479)
      (by show S.wei_121 (c 1) ≤ s; exact le_max_right _ _)
      (by show S.wei_121 (c 0) ≤ s; exact le_max_left _ _) hsN (hle_123 3)
      (by show N * S.wei_121 (exi_101 D c 1 0) ≤ s * T; rw [h_ne_zero_325]; exact hP) hX1
      (by show S.wei_121 (exi_101 D c 1 0) * T ≤ X * N ^ 4; rw [h_ne_zero_325]; exact hX2) hg

theorem der_113 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    8 * (b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) - b 2 ^ 7 * D (b 2)) = 0 := by
  have h := congrArg D hE
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
  push_cast at h
  linear_combination h

def fou_106 {F : Type} [Field F] (δ : F → F) (b : Fin 4 → F) : F :=
  4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2))

def quadruple_expression {F : Type} [Field F] (b : Fin 4 → F) : F := b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4

def qua_112 {F : Type} [Field F] (b : Fin 4 → F) : F :=
  (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4) + quadruple_expression b * b 3 ^ 4

def qua_115 {F : Type} [Field F] (b : Fin 4 → F) : F :=
  (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4) * quadruple_expression b * b 3 ^ 4 + qua_112 b * b 3 ^ 8 -
    (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4) * ((b 0 ^ 4 - b 1 ^ 4) * b 2 ^ 4 +
      (b 0 ^ 4 - b 2 ^ 4) * b 1 ^ 4) -
    2 * (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4) * b 1 ^ 4 * b 2 ^ 4

theorem qua_109 {F : Type} [Field F] (b : Fin 4 → F)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    quadruple_expression b ^ 2 = 2 * qua_112 b := by
  unfold qua_112 quadruple_expression
  linear_combination (-1 : F) * hE

theorem qua_114 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h0 : b 0 ≠ 0)
    (h2 : b 2 ≠ 0) (h_loc_9582 : (8 : F) ≠ 0) :
    gro_100 D δ b - dis_108 D δ b = (exi_101 D b 1 3 ^ 2 * (fou_106 δ b ^ 2 - loc_100 b * (b 0 ^ 8 - b 2 ^ 8)) -
      2 * b 0 ^ 7 * fou_106 δ b * m768693 D δ b 2 * exi_101 D b 1 3) / (b 0 ^ 7 * b 2 ^ 14) := by
  have hD := der_113 D b hE
  have double_block_equiv_1 : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) - b 2 ^ 7 * D (b 2) = 0 := by
    rcases mul_eq_zero.mp hD with h | h
    · exact absurd h h_loc_9582
    · exact h
  have hI2 : b 0 ^ 7 * m768693 D δ b 2 + b 2 ^ 7 * m768693 D δ b 0 = fou_106 δ b * exi_101 D b 1 3 := by
    simp only [m768693, row_100, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, exi_101,
      fou_106]
    simp [Fin.succAbove, Fin.lt_def]
    linear_combination (4 * (D (b 1) * δ (b 3) - D (b 3) * δ (b 1))) * hE -
      (4 * (b 1 * δ (b 3) - b 3 * δ (b 1))) * double_block_equiv_1
  have hP : b 1 * b 2 ^ 7 * exi_101 D b 2 3 - b 0 ^ 7 * b 3 * exi_101 D b 0 1 = loc_100 b * exi_101 D b 1 3 := by
    simp only [exi_101, loc_100]
    linear_combination (-(b 1 * D (b 3))) * hE + (b 1 * b 3) * double_block_equiv_1
  have hA : gro_100 D δ b * b 0 ^ 7 = m768693 D δ b 0 ^ 2 + b 1 * b 2 * exi_101 D b 1 3 * exi_101 D b 2 3 :=
    div_mul_cancel₀ _ (pow_ne_zero _ h0)
  have hB : dis_108 D δ b * b 2 ^ 14 = b 0 ^ 7 * m768693 D δ b 2 ^ 2 +
      exi_101 D b 1 3 * (b 2 ^ 8 * b 3 * exi_101 D b 0 1 + loc_100 b * b 0 * exi_101 D b 1 3) :=
    div_mul_cancel₀ _ (pow_ne_zero _ h2)
  rw [eq_div_iff (by positivity)]
  linear_combination b 2 ^ 14 * hA - b 0 ^ 7 * hB + ((b 2 ^ 7 * m768693 D δ b 0 +
    fou_106 δ b * exi_101 D b 1 3 - b 0 ^ 7 * m768693 D δ b 2) * hI2 + exi_101 D b 1 3 * b 2 ^ 8 * hP)

theorem fou_102 {F : Type} [Field F] (δ : F → F) (b : Fin 4 → F)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    fou_106 δ b ^ 2 - loc_100 b * (b 0 ^ 8 - b 2 ^ 8) =
      (fou_106 δ b + qua_112 b) ^ 2 -
        2 * (fou_106 δ b + qua_112 b) * qua_112 b +
        2 * qua_115 b := by
  have h := qua_109 b hE
  unfold qua_115 loc_100
  unfold qua_112 at h ⊢
  linear_combination (b 3 ^ 8) * h

theorem coo_113 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (i : Fin 4) :
    w (b i) ≤ n746359 w b :=
  Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)

theorem val_143 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {n : Γ} {i j : ℕ}
    (hx : w x ≤ n ^ i) (hy : w y ≤ n ^ j) : w (x * y) ≤ n ^ (i + j) := by
  rw [map_mul, pow_add]; exact mul_le_mul' hx hy

theorem val_150 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (i : Fin 4)
    (k : ℕ) : w (b i ^ k) ≤ n746359 w b ^ k := by
  rw [map_pow]; exact pow_le_pow_left' (coo_113 w b i) k

theorem val_139 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (hn : n746359 w b ≠ 0) (i j : Fin 4) :
    w (exi_101 D b i j) ≤ f670928 D w b * n746359 w b ^ 2 := by
  unfold f670928
  rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2)) (Finset.mem_univ (i, j))

theorem der_104 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hn : n746359 w b ≠ 0) (k : Fin 4) :
    w (m768693 D δ b k) ≤ wei_130 D w δ b * n746359 w b ^ 3 := by
  have h : exi_136 D w δ b k ≤ wei_130 D w δ b := Finset.le_sup (f := exi_136 D w δ b) (Finset.mem_univ k)
  unfold exi_136 at h
  calc w (m768693 D δ b k) = w (m768693 D δ b k) / n746359 w b ^ 3 * n746359 w b ^ 3 :=
        (div_mul_cancel₀ _ (pow_ne_zero _ hn)).symm
    _ ≤ wei_130 D w δ b * n746359 w b ^ 3 := mul_le_mul' h le_rfl

theorem val_187 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (i j : Fin 4) :
    w (b i ^ 4 - b j ^ 4) ≤ n746359 w b ^ 4 :=
  Valuation.map_sub_le _ (val_150 w b i 4) (val_150 w b j 4)

theorem val_117 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (quadruple_expression b) ≤ n746359 w b ^ 4 :=
  Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_add_le _ (val_150 w b 0 4)
    (val_150 w b 3 4)) (val_150 w b 1 4)) (val_150 w b 2 4)

theorem oct_100 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (qua_112 b) ≤ n746359 w b ^ 8 :=
  Valuation.map_add_le _ (val_143 w (val_187 w b 0 1) (val_187 w b 0 2))
    (val_143 w (val_117 w b) (val_150 w b 3 4))

theorem val_157 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (h2 : w 2 ≤ 1) :
    w (qua_115 b) ≤ n746359 w b ^ 16 := by
  have hPR := val_143 w (val_187 w b 0 1) (val_187 w b 0 2)
  unfold qua_115
  refine Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
  · exact val_143 w (val_143 w hPR (val_117 w b)) (val_150 w b 3 4)
  · exact val_143 w (oct_100 w b) (val_150 w b 3 8)
  · exact val_143 w hPR (Valuation.map_add_le _
      (val_143 w (val_187 w b 0 1) (val_150 w b 2 4))
      (val_143 w (val_187 w b 0 2) (val_150 w b 1 4)))
  · have h := val_143 w (val_143 w hPR (val_150 w b 1 4))
      (val_150 w b 2 4)
    have e : 2 * (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4) * b 1 ^ 4 * b 2 ^ 4 =
        2 * ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4) * b 1 ^ 4 * b 2 ^ 4) := by ring
    rw [e, map_mul]
    calc _ ≤ 1 * n746359 w b ^ (4 + 4 + 4 + 4) := mul_le_mul' h2 h
      _ = n746359 w b ^ 16 := by rw [one_mul]

theorem nat_101 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] (m : ℕ)
    (hm : m ≠ 0) : (m : F) ≠ 0 := by
  have h : algebraMap K F (m : K) ≠ 0 := (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hm)
  simpa using h

theorem eig_114 (hR : Bou_100) (K : Type) {F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ)
    (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    w (fou_106 δ b + qua_112 b) ≤ w 2 * n746359 w b ^ 8 := by
  have h := (hR K F w δ hw hap).1 b hE
  have h2 : (2 : F) ≠ 0 := by exact_mod_cast nat_101 (K := K) (F := F) 2 (by norm_num)
  have hY : qua_112 b = quadruple_expression b ^ 2 / 2 := by
    rw [qua_109 b hE]; field_simp
  rw [hY]
  exact h

theorem eig_102 (hR : Bou_100) (K : Type) {F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ)
    (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    w (fou_106 δ b) ≤ n746359 w b ^ 8 := by
  have h := eig_114 hR K w δ hw hap b hE
  have e : fou_106 δ b = (fou_106 δ b + qua_112 b) - qua_112 b := by ring
  rw [e]
  exact Valuation.map_sub_le _ (le_trans h (mul_le_of_le_one_left' hw.le)) (oct_100 w b)

theorem eig_105 (hR : Bou_100) (K : Type) {F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ)
    (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    w (fou_106 δ b ^ 2 - loc_100 b * (b 0 ^ 8 - b 2 ^ 8)) ≤ w 2 * n746359 w b ^ 16 := by
  have he := eig_114 hR K w δ hw hap b hE
  have hY := oct_100 w b
  have int_109 := val_157 w b hw.le
  have h1 : w 2 ≤ 1 := hw.le
  rw [fou_102 δ b hE]
  refine Valuation.map_add_le _ (Valuation.map_sub_le _ ?_ ?_) ?_
  · rw [map_pow]
    calc w (fou_106 δ b + qua_112 b) ^ 2 ≤ (w 2 * n746359 w b ^ 8) ^ 2 := pow_le_pow_left' he 2
      _ = w 2 * (w 2 * n746359 w b ^ 16) := by rw [mul_pow, ← pow_mul, sq, mul_assoc]
      _ ≤ w 2 * n746359 w b ^ 16 := mul_le_mul' le_rfl (mul_le_of_le_one_left' h1)
  · rw [map_mul, map_mul]
    calc w 2 * w (fou_106 δ b + qua_112 b) * w (qua_112 b)
        ≤ w 2 * (w 2 * n746359 w b ^ 8) * n746359 w b ^ 8 := mul_le_mul' (mul_le_mul' le_rfl he) hY
      _ = w 2 * (w 2 * n746359 w b ^ 16) := by rw [mul_assoc, mul_assoc, ← pow_add]
      _ ≤ w 2 * n746359 w b ^ 16 := mul_le_mul' le_rfl (mul_le_of_le_one_left' h1)
  · rw [map_mul]; exact mul_le_mul' le_rfl int_109

theorem wei_120 (hR : Bou_100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hw : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (b : Fin 4 → F)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hn : n746359 w b ≠ 0) (h0 : w (b 0) = n746359 w b)
    (h2 : w (b 2) = n746359 w b) :
    w (gro_100 D δ b - dis_108 D δ b) * n746359 w b ≤ w 2 * max (f670928 D w b) (wei_130 D w δ b) ^ 2 := by
  set n := n746359 w b with h_arg_14238
  set T := max (f670928 D w b) (wei_130 D w δ b)
  have analytic_polynomial_condition_of_special_linear : b 0 ≠ 0 := fun h => hn (by rw [← h0, h, map_zero])
  have hb2 : b 2 ≠ 0 := fun h => hn (by rw [← h2, h, map_zero])
  have h_loc_9582 : (8 : F) ≠ 0 := by exact_mod_cast nat_101 (K := K) (F := F) 8 (by norm_num)
  have hp := val_139 D w b hn 1 3
  have hm := der_104 D w δ b hn 2
  have hH := eig_102 hR K w δ hw hap b hE
  have het := eig_105 hR K w δ hw hap b hE
  have hep : f670928 D w b ≤ T := le_max_left _ _
  have hjm : wei_130 D w δ b ≤ T := le_max_right _ _
  have hnum : w (exi_101 D b 1 3 ^ 2 * (fou_106 δ b ^ 2 - loc_100 b * (b 0 ^ 8 - b 2 ^ 8)) -
      2 * b 0 ^ 7 * fou_106 δ b * m768693 D δ b 2 * exi_101 D b 1 3) ≤ w 2 * T ^ 2 * n ^ 20 := by
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [map_mul, map_pow]
      calc w (exi_101 D b 1 3) ^ 2 * w (fou_106 δ b ^ 2 - loc_100 b * (b 0 ^ 8 - b 2 ^ 8))
          ≤ (T * n ^ 2) ^ 2 * (w 2 * n ^ 16) :=
            mul_le_mul' (pow_le_pow_left' (le_trans hp (mul_le_mul' hep le_rfl)) 2) het
        _ = w 2 * T ^ 2 * n ^ 20 := by
          rw [mul_pow, ← pow_mul, show n ^ 20 = n ^ (2 * 2) * n ^ 16 by rw [← pow_add]]
          simp only [mul_comm, mul_left_comm, mul_assoc]
    · rw [map_mul, map_mul, map_mul, map_mul, map_pow, h0]
      calc w 2 * n ^ 7 * w (fou_106 δ b) * w (m768693 D δ b 2) * w (exi_101 D b 1 3)
          ≤ w 2 * n ^ 7 * n ^ 8 * (T * n ^ 3) * (T * n ^ 2) :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hH) (le_trans hm (mul_le_mul' hjm le_rfl)))
              (le_trans hp (mul_le_mul' hep le_rfl))
        _ = w 2 * T ^ 2 * n ^ 20 := by
          rw [show n ^ 20 = n ^ 7 * n ^ 8 * n ^ 3 * n ^ 2 by simp only [← pow_add]]
          simp only [sq, mul_comm, mul_left_comm, mul_assoc]
  rw [qua_114 D δ b hE analytic_polynomial_condition_of_special_linear hb2 h_loc_9582, map_div₀, map_mul, map_pow, map_pow, h0, h2] at *
  have h_ne_zero_639 : n ^ 20 ≠ 0 := pow_ne_zero _ hn
  have key : w (exi_101 D b 1 3 ^ 2 * (fou_106 δ b ^ 2 - loc_100 b * (b 0 ^ 8 - b 2 ^ 8)) -
      2 * b 0 ^ 7 * fou_106 δ b * m768693 D δ b 2 * exi_101 D b 1 3) / (n ^ 7 * n ^ 14) * n =
      w (exi_101 D b 1 3 ^ 2 * (fou_106 δ b ^ 2 - loc_100 b * (b 0 ^ 8 - b 2 ^ 8)) -
      2 * b 0 ^ 7 * fou_106 δ b * m768693 D δ b 2 * exi_101 D b 1 3) / n ^ 20 := by
    rw [show n ^ 7 * n ^ 14 = n ^ 20 * n by rw [← pow_add, ← pow_succ], div_mul_eq_mul_div,
      mul_div_mul_right _ _ hn]
  rw [key, div_le_iff₀ (zero_lt_iff.mpr h_ne_zero_639)]
  exact hnum

theorem val_164 {F : Type} [Field F] (w : Valuation F Γ) (hw : w 2 ≤ 1) : w 8 ≤ w 2 := by
  have e : (8 : F) = 2 * 2 * 2 := by norm_num
  rw [e, map_mul, map_mul]
  exact mul_le_of_le_one_left' (mul_le_one' hw hw)

theorem der_118 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (hw : w 2 ≤ 1) (hn : n746359 w b ≠ 0)
    (h : ∀ i, w (δ' (b i) - δ (b i) - φ * D (b i)) ≤ w 2 * w (b i)) (k : Fin 4) :
    w (m768693 D δ' b k ^ 2 - m768693 D δ b k ^ 2) ≤
      w 8 * max (f670928 D w b) (wei_130 D w δ b) ^ 2 * n746359 w b ^ 6 := by
  set n := n746359 w b
  set T := max (f670928 D w b) (wei_130 D w δ b)
  have h_loc_9582 : w 8 ≤ 1 := le_trans (val_164 w hw) hw
  have hd := cof_100 D w δ δ' φ b h k
  have hd' : w (m768693 D δ' b k - m768693 D δ b k) ≤ w 8 * (T * n ^ 3) :=
    le_trans hd (mul_le_mul' le_rfl (mul_le_mul' (le_max_left _ _) le_rfl))
  have hm : w (m768693 D δ b k) ≤ T * n ^ 3 :=
    le_trans (der_104 D w δ b hn k) (mul_le_mul' (le_max_right _ _) le_rfl)
  have hs : w (m768693 D δ' b k + m768693 D δ b k) ≤ T * n ^ 3 := by
    have e : m768693 D δ' b k + m768693 D δ b k = (m768693 D δ' b k - m768693 D δ b k) + 2 * m768693 D δ b k := by ring
    rw [e]
    refine Valuation.map_add_le _ (le_trans hd' (mul_le_of_le_one_left' h_loc_9582)) ?_
    rw [map_mul]; exact le_trans (mul_le_of_le_one_left' hw) hm
  have e : m768693 D δ' b k ^ 2 - m768693 D δ b k ^ 2 =
      (m768693 D δ' b k - m768693 D δ b k) * (m768693 D δ' b k + m768693 D δ b k) := by ring
  rw [e, map_mul]
  calc _ ≤ w 8 * (T * n ^ 3) * (T * n ^ 3) := mul_le_mul' hd' hs
    _ = w 8 * T ^ 2 * n ^ 6 := by
      rw [show n ^ 6 = n ^ 3 * n ^ 3 by rw [← pow_add]]
      simp only [sq, mul_comm, mul_left_comm, mul_assoc]

theorem del_100 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (hw : w 2 ≤ 1) (hn : n746359 w b ≠ 0)
    (h : ∀ i, w (δ' (b i) - δ (b i) - φ * D (b i)) ≤ w 2 * w (b i)) (h0 : w (b 0) = n746359 w b) :
    w (gro_100 D δ' b - gro_100 D δ b) * n746359 w b ≤ w 8 * max (f670928 D w b) (wei_130 D w δ b) ^ 2 := by
  have hs := der_118 D w δ δ' φ b hw hn h 0
  have e : gro_100 D δ' b - gro_100 D δ b = (m768693 D δ' b 0 ^ 2 - m768693 D δ b 0 ^ 2) / b 0 ^ 7 := by
    unfold gro_100; rw [div_sub_div_same]; congr 1; ring
  rw [e, map_div₀, map_pow, h0, div_mul_eq_mul_div,
    show n746359 w b ^ 7 = n746359 w b ^ 6 * n746359 w b by rw [← pow_succ], mul_div_mul_right _ _ hn,
    div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  exact hs

theorem sca_103 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (hw : w 2 ≤ 1) (hn : n746359 w b ≠ 0)
    (h : ∀ i, w (δ' (b i) - δ (b i) - φ * D (b i)) ≤ w 2 * w (b i)) (h2 : w (b 2) = n746359 w b) :
    w (dis_108 D δ' b - dis_108 D δ b) * n746359 w b ≤ w 8 * max (f670928 D w b) (wei_130 D w δ b) ^ 2 := by
  have hs := der_118 D w δ δ' φ b hw hn h 2
  have e : dis_108 D δ' b - dis_108 D δ b = b 0 ^ 7 * (m768693 D δ' b 2 ^ 2 - m768693 D δ b 2 ^ 2) / b 2 ^ 14 := by
    unfold dis_108; rw [div_sub_div_same]; congr 1; ring
  have hb := val_150 w b 0 7
  rw [e, map_div₀, map_mul, map_pow w (b 2), h2, div_mul_eq_mul_div,
    div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  calc w (b 0 ^ 7) * w (m768693 D δ' b 2 ^ 2 - m768693 D δ b 2 ^ 2) * n746359 w b
      ≤ n746359 w b ^ 7 * (w 8 * max (f670928 D w b) (wei_130 D w δ b) ^ 2 * n746359 w b ^ 6) * n746359 w b :=
        mul_le_mul' (mul_le_mul' hb hs) le_rfl
    _ = w 8 * max (f670928 D w b) (wei_130 D w δ b) ^ 2 * n746359 w b ^ 14 := by
      rw [show n746359 w b ^ 14 = n746359 w b ^ 7 * n746359 w b ^ 6 * n746359 w b by rw [← pow_add, ← pow_succ]]
      simp only [mul_comm, mul_left_comm, mul_assoc]

def tra_131 {F : Type} (b : Fin 4 → F) : Fin 4 → F := ![b 0, b 2, b 1, b 3]

theorem mat_113 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : gro_100 D δ (tra_131 b) = gro_100 D δ b := by
  simp only [gro_100, m768693, row_100, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, exi_101,
    tra_131]
  simp [Fin.succAbove, Fin.lt_def]
  ring

theorem min_121 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : m768693 D δ (tra_131 b) 2 = m768693 D δ b 1 := by
  simp only [m768693, row_100, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, tra_131]
  simp [Fin.succAbove, Fin.lt_def]

theorem wei_108 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h_loc_9582 : (8 : F) ≠ 0) :
    b 1 ^ 7 * exi_101 D b 1 3 + b 2 ^ 7 * exi_101 D b 2 3 = b 0 ^ 7 * exi_101 D b 0 3 := by
  have hD := der_113 D b hE
  have double_block_equiv_1 : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) - b 2 ^ 7 * D (b 2) = 0 := by
    rcases mul_eq_zero.mp hD with h | h
    · exact absurd h h_loc_9582
    · exact h
  simp only [exi_101]
  linear_combination (-(D (b 3))) * hE + (b 3) * double_block_equiv_1

theorem eig_101 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h0 : b 0 ≠ 0)
    (h1 : b 1 ≠ 0) (h2 : b 2 ≠ 0) (h_loc_9582 : (8 : F) ≠ 0) :
    dis_108 D δ (tra_131 b) - dis_108 D δ b =
      (fou_106 δ b ^ 2 - loc_100 b * (b 0 ^ 8 - b 2 ^ 8)) * exi_101 D b 0 3 *
        (exi_101 D b 1 3 * b 1 ^ 7 - exi_101 D b 2 3 * b 2 ^ 7) / (b 1 ^ 14 * b 2 ^ 14) -
      2 * fou_106 δ b *
        (m768693 D δ b 2 * exi_101 D b 1 3 / b 2 ^ 14 - m768693 D δ b 1 * exi_101 D b 2 3 / b 1 ^ 14) := by
  have hle_121 : tra_131 b 0 ^ 8 + tra_131 b 3 ^ 8 =
      tra_131 b 1 ^ 8 + tra_131 b 2 ^ 8 := by
    simp only [tra_131]; simp; linear_combination hE
  have shifted_commutator_sandwich_eq_zero := qua_114 D δ b hE h0 h2 h_loc_9582
  have mul_106 := qua_114 D δ (tra_131 b) hle_121 (by simpa [tra_131] using h0)
    (by simpa [tra_131] using h1) h_loc_9582
  rw [mat_113, min_121] at mul_106
  have hH : fou_106 δ (tra_131 b) = fou_106 δ b := by
    unfold fou_106 tra_131
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  have mat_106 : exi_101 D (tra_131 b) 1 3 = exi_101 D b 2 3 := by simp [exi_101, tra_131]
  have hbe : loc_100 (tra_131 b) = b 0 ^ 8 - b 2 ^ 8 := by simp [loc_100, tra_131]
  have hb : tra_131 b 0 = b 0 ∧ tra_131 b 2 = b 1 := by simp [tra_131]
  rw [hH, mat_106, hbe, hb.1, hb.2] at mul_106
  have h_loc_4302 := wei_108 D b hE h_loc_9582
  have key : dis_108 D δ (tra_131 b) - dis_108 D δ b =
      (gro_100 D δ b - dis_108 D δ b) - (gro_100 D δ b - dis_108 D δ (tra_131 b)) := by ring
  rw [key, shifted_commutator_sandwich_eq_zero, mul_106, ← sub_eq_zero]
  have e : (exi_101 D b 1 3 ^ 2 * (fou_106 δ b ^ 2 - loc_100 b * (b 0 ^ 8 - b 2 ^ 8)) -
        2 * b 0 ^ 7 * fou_106 δ b * m768693 D δ b 2 * exi_101 D b 1 3) / (b 0 ^ 7 * b 2 ^ 14) -
      (exi_101 D b 2 3 ^ 2 * (fou_106 δ b ^ 2 - (b 0 ^ 8 - b 2 ^ 8) * (b 0 ^ 8 - b 1 ^ 8)) -
        2 * b 0 ^ 7 * fou_106 δ b * m768693 D δ b 1 * exi_101 D b 2 3) / (b 0 ^ 7 * b 1 ^ 14) -
      ((fou_106 δ b ^ 2 - loc_100 b * (b 0 ^ 8 - b 2 ^ 8)) * exi_101 D b 0 3 *
        (exi_101 D b 1 3 * b 1 ^ 7 - exi_101 D b 2 3 * b 2 ^ 7) / (b 1 ^ 14 * b 2 ^ 14) -
      2 * fou_106 δ b * (m768693 D δ b 2 * exi_101 D b 1 3 / b 2 ^ 14 -
        m768693 D δ b 1 * exi_101 D b 2 3 / b 1 ^ 14)) =
      (fou_106 δ b ^ 2 - loc_100 b * (b 0 ^ 8 - b 2 ^ 8)) *
        (exi_101 D b 1 3 * b 1 ^ 7 - exi_101 D b 2 3 * b 2 ^ 7) *
        (b 1 ^ 7 * exi_101 D b 1 3 + b 2 ^ 7 * exi_101 D b 2 3 - b 0 ^ 7 * exi_101 D b 0 3) /
        (b 0 ^ 7 * b 1 ^ 14 * b 2 ^ 14) := by
    unfold loc_100
    field_simp
    ring
  rw [e, h_loc_4302, sub_self, mul_zero, zero_div]

theorem val_147 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {n c : Γ} {j k : ℕ}
    (hn : n ≠ 0) (hy : w y = n ^ (j + k)) (hx : w x ≤ c * n ^ j) : w (x / y) * n ^ k ≤ c := by
  rw [map_div₀, hy, pow_add, div_mul_eq_mul_div, mul_div_mul_right _ _ (pow_ne_zero _ hn),
    div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  exact hx

theorem val_135 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {n c : Γ}
    (hx : w x * n ≤ c) (hy : w y * n ≤ c) : w (x - y) * n ≤ c := by
  rcases le_max_iff.mp (Valuation.map_sub w x y) with h | h
  · exact le_trans (mul_le_mul' h le_rfl) hx
  · exact le_trans (mul_le_mul' h le_rfl) hy

theorem cor_100 (hR : Bou_100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hw : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (b : Fin 4 → F)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hn : n746359 w b ≠ 0) (h0 : b 0 ≠ 0)
    (h1 : w (b 1) = n746359 w b) (h2 : w (b 2) = n746359 w b) :
    w (dis_108 D δ (tra_131 b) - dis_108 D δ b) * n746359 w b ≤
      w 2 * max (f670928 D w b) (wei_130 D w δ b) ^ 2 := by
  set n := n746359 w b with h_arg_14238
  set T := max (f670928 D w b) (wei_130 D w δ b)
  have hb1 : b 1 ≠ 0 := fun h => hn (by rw [← h1, h, map_zero])
  have hb2 : b 2 ≠ 0 := fun h => hn (by rw [← h2, h, map_zero])
  have h_loc_9582 : (8 : F) ≠ 0 := by exact_mod_cast nat_101 (K := K) (F := F) 8 (by norm_num)
  have mat_106 : ∀ i j, w (exi_101 D b i j) ≤ T * n ^ 2 := fun i j =>
    le_trans (val_139 D w b hn i j) (mul_le_mul' (le_max_left _ _) le_rfl)
  have hmi : ∀ k, w (m768693 D δ b k) ≤ T * n ^ 3 := fun k =>
    le_trans (der_104 D w δ b hn k) (mul_le_mul' (le_max_right _ _) le_rfl)
  have hH := eig_102 hR K w δ hw hap b hE
  have het := eig_105 hR K w δ hw hap b hE
  rw [eig_101 D δ b hE h0 hb1 hb2 h_loc_9582]
  refine val_135 w ?_ ?_
  · have e1 : w (b 1 ^ 14 * b 2 ^ 14) = n ^ (27 + 1) := by
      rw [map_mul, map_pow, map_pow, h1, h2, ← pow_add]
    have hx : w ((fou_106 δ b ^ 2 - loc_100 b * (b 0 ^ 8 - b 2 ^ 8)) * exi_101 D b 0 3 *
        (exi_101 D b 1 3 * b 1 ^ 7 - exi_101 D b 2 3 * b 2 ^ 7)) ≤ w 2 * T ^ 2 * n ^ 27 := by
      have hd : w (exi_101 D b 1 3 * b 1 ^ 7 - exi_101 D b 2 3 * b 2 ^ 7) ≤ T * n ^ 9 := by
        refine Valuation.map_sub_le _ ?_ ?_
        · rw [map_mul, map_pow, h1, show n ^ 9 = n ^ 2 * n ^ 7 by rw [← pow_add], ← mul_assoc]
          exact mul_le_mul' (mat_106 1 3) le_rfl
        · rw [map_mul, map_pow, h2, show n ^ 9 = n ^ 2 * n ^ 7 by rw [← pow_add], ← mul_assoc]
          exact mul_le_mul' (mat_106 2 3) le_rfl
      rw [map_mul, map_mul]
      calc _ ≤ w 2 * n ^ 16 * (T * n ^ 2) * (T * n ^ 9) :=
            mul_le_mul' (mul_le_mul' het (mat_106 0 3)) hd
        _ = w 2 * T ^ 2 * n ^ 27 := by
          rw [show n ^ 27 = n ^ 16 * n ^ 2 * n ^ 9 by simp only [← pow_add]]
          simp only [sq, mul_comm, mul_left_comm, mul_assoc]
    simpa using val_147 w (k := 1) hn e1 hx
  · have bracket_quadratic_form_le : w (m768693 D δ b 2 * exi_101 D b 1 3 / b 2 ^ 14) * n ^ 9 ≤ T ^ 2 := by
      refine val_147 w (j := 5) hn (by rw [map_pow, h2]) ?_
      rw [map_mul, show n ^ 5 = n ^ 3 * n ^ 2 by rw [← pow_add]]
      calc _ ≤ T * n ^ 3 * (T * n ^ 2) := mul_le_mul' (hmi 2) (mat_106 1 3)
        _ = T ^ 2 * (n ^ 3 * n ^ 2) := by simp only [sq, mul_comm, mul_left_comm, mul_assoc]
    have definable_formula_exists_arrays : w (m768693 D δ b 1 * exi_101 D b 2 3 / b 1 ^ 14) * n ^ 9 ≤ T ^ 2 := by
      refine val_147 w (j := 5) hn (by rw [map_pow, h1]) ?_
      rw [map_mul, show n ^ 5 = n ^ 3 * n ^ 2 by rw [← pow_add]]
      calc _ ≤ T * n ^ 3 * (T * n ^ 2) := mul_le_mul' (hmi 1) (mat_106 2 3)
        _ = T ^ 2 * (n ^ 3 * n ^ 2) := by simp only [sq, mul_comm, mul_left_comm, mul_assoc]
    have q : w (m768693 D δ b 2 * exi_101 D b 1 3 / b 2 ^ 14 - m768693 D δ b 1 * exi_101 D b 2 3 / b 1 ^ 14) * n ^ 9
        ≤ T ^ 2 := val_135 w bracket_quadratic_form_le definable_formula_exists_arrays
    rw [map_mul, map_mul]
    calc w 2 * w (fou_106 δ b) *
          w (m768693 D δ b 2 * exi_101 D b 1 3 / b 2 ^ 14 - m768693 D δ b 1 * exi_101 D b 2 3 / b 1 ^ 14) * n
        ≤ w 2 * n ^ 8 *
          w (m768693 D δ b 2 * exi_101 D b 1 3 / b 2 ^ 14 - m768693 D δ b 1 * exi_101 D b 2 3 / b 1 ^ 14) * n :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hH) le_rfl) le_rfl
      _ = w 2 * (w (m768693 D δ b 2 * exi_101 D b 1 3 / b 2 ^ 14 - m768693 D δ b 1 * exi_101 D b 2 3 / b 1 ^ 14) *
          n ^ 9) := by
          rw [show n ^ 9 = n ^ 8 * n by rw [← pow_succ]]
          simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ w 2 * T ^ 2 := mul_le_mul' le_rfl q

theorem exi_142 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (b : Fin 4 → F) (d : S.Dir) (i : Fin 4)
    (h : S.w d (b i) = n746359 (S.w d) b) : S.wei_121 (b i) = n746359 S.wei_121 b := by
  refine le_antisymm (coo_113 _ b i) (Finset.sup_le fun j _ => ?_)
  by_contra hlt
  have h' := dir_102 S (not_le.mp hlt) d
  rw [h] at h'
  exact absurd (coo_113 (S.w d) b j) (not_le.mpr h')

theorem twi_116 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (ζ : F) (X : Γ) (hB : derivation_scalar_integrality S a ζ X)
    (hno : ¬ ∃ q, measure_regular_on D S.wei_121 S.δ0 (exi_103 a ζ q)) (h_arg_5001 : ¬ ∃ q, e721402 S.wei_121 (exi_103 a ζ q) < 1) :
    max (f670928 D S.wei_121 a) (wei_130 D S.wei_121 S.δ0 a) ^ 2 ≤ X := by
  have h := hB.2.2.1
  rw [valuation_parameter_1, dif_neg hno, dif_neg h_arg_5001] at h
  rw [show max (f670928 D S.wei_121 a) (wei_130 D S.wei_121 S.δ0 a) ^ 4 =
    (max (f670928 D S.wei_121 a) (wei_130 D S.wei_121 S.δ0 a) ^ 2) ^ 2 by rw [← pow_mul]] at h
  exact (pow_le_pow_iff_left₀ zero_le' zero_le' (by norm_num)).mp h

def dif_100 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (u g : F) (n B : Γ) : Prop :=
  (w (c 0) = n746359 w c → w (gro_100 D δ c - u * g) * n ≤ B) ∧
  (w (c 2) = n746359 w c → w (dis_108 D δ c - u * g) * n ≤ B) ∧
  (w (c 1) = n746359 w c → w (dis_108 D δ (tra_131 c) - u * g) * n ≤ B)

theorem rea_108 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    eta_100 (x * y) = eta_100 x + eta_100 y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [eta_100, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul]
  rfl

theorem rea_102 {x : Γ} (hx : x ≠ 0) (n : ℕ) : eta_100 (x ^ n) = n * eta_100 x := by
  induction n with
  | zero =>
    have h := rea_108 (one_ne_zero (α := Γ)) (one_ne_zero (α := Γ))
    rw [one_mul] at h
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    linarith
  | succ n ih =>
    rw [pow_succ, rea_108 (pow_ne_zero _ hx) hx, ih]
    push_cast; ring

theorem log_120 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    eta_100 (x / y) = eta_100 x - eta_100 y := by
  have h := rea_108 (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ x hy] at h
  linarith

theorem log_115 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : eta_100 x ≤ eta_100 y := by
  by_contra hlt
  have hy : y ≠ 0 := fun h0 => hx (le_antisymm (h0 ▸ h) zero_le')
  exact absurd h (not_le.mpr (lto_106 hx (not_le.mp hlt) hy))

theorem dir_108 {K F ι : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} [Fintype ι] (S : DirectionalValuationData 2 K F D) (d : S.Dir) (g : ι → F) (i0 : ι)
    (h0 : g i0 ≠ 0) :
    eta_100 (Finset.univ.sup fun i => S.w d (g i)) = eta_100 (Finset.univ.sup fun i => S.wei_121 (g i)) := by
  have key : ∀ v v' : Valuation F Γ, (∀ x, eta_100 (v x) = eta_100 (v' x)) →
      eta_100 (Finset.univ.sup fun i => v (g i)) ≤ eta_100 (Finset.univ.sup fun i => v' (g i)) := by
    intro v v' wed_100
    have : Nonempty ι := ⟨i0⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => v (g i))
    have hi' : (Finset.univ.sup fun i => v (g i)) = v (g i) := hi
    rw [hi', wed_100]
    by_cases hgi : g i = 0
    · exfalso
      have h1 : v (g i0) ≤ Finset.univ.sup fun i => v (g i) :=
        Finset.le_sup (f := fun i => v (g i)) (Finset.mem_univ i0)
      rw [hi', hgi, map_zero] at h1
      exact (Valuation.ne_zero_iff v).mpr h0 (le_antisymm h1 zero_le')
    · exact log_115 ((Valuation.ne_zero_iff v').mpr hgi)
        (Finset.le_sup (f := fun i => v' (g i)) (Finset.mem_univ i))
  exact le_antisymm (key _ _ (S.size d)) (key _ _ fun x => (S.size d x).symm)

theorem exi_146 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    ∃ (σ : Fin 4 → Fin 4) (u : Fin 4 → F), (∀ i, u i = 1 ∨ u i = ζ) ∧
      exi_103 a ζ q = fun i => u i * a (σ i) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact ⟨![0, 1, 2, 3], fun _ => 1, fun _ => Or.inl rfl,
      by funext j; fin_cases j <;> simp [exi_103, max_101, pro_100, exi_116]⟩
  · exact ⟨![2, 3, 0, 1], fun _ => 1, fun _ => Or.inl rfl,
      by funext j; fin_cases j <;> simp [exi_103, max_101, pro_100, exi_116]⟩
  · exact ⟨![0, 2, 1, 3], fun _ => 1, fun _ => Or.inl rfl,
      by funext j; fin_cases j <;> simp [exi_103, max_101, pro_100, exi_116]⟩
  · exact ⟨![1, 3, 0, 2], fun _ => 1, fun _ => Or.inl rfl,
      by funext j; fin_cases j <;> simp [exi_103, max_101, pro_100, exi_116]⟩
  · exact ⟨![0, 3, 2, 1], ![1, ζ, 1, ζ], fun j => by fin_cases j <;> simp,
      by funext j; fin_cases j <;> simp [exi_103, max_101, pro_100, exi_116]⟩
  · exact ⟨![2, 1, 0, 3], ![1, ζ, 1, ζ], fun j => by fin_cases j <;> simp,
      by funext j; fin_cases j <;> simp [exi_103, max_101, pro_100, exi_116]⟩

theorem wro_114 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a : Fin 4 → F) (σ : Fin 4 → Fin 4) (u : Fin 4 → F) (hu : ∀ i, D (u i) = 0)
    (i j : Fin 4) :
    exi_101 D (fun k => u k * a (σ k)) i j = u i * u j * exi_101 D a (σ i) (σ j) := by
  simp only [exi_101, Derivation.leibniz, hu, smul_eq_mul]
  ring

theorem twi_100 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (q : Fin 3 × Bool) :
    f670928 D v (exi_103 a (algebraMap K F z) q) ≤ f670928 D v a := by
  have wed_100 : v (algebraMap K F z) = 1 := val_185 v (by rw [← map_pow, hz, map_neg, map_one])
  obtain ⟨σ, u, hu, hc⟩ := exi_146 a (algebraMap K F z) q
  have hD : ∀ i, D (u i) = 0 := fun i => by
    rcases hu i with h | h <;> rw [h] <;> simp
  have hvu : ∀ i, v (u i) = 1 := fun i => by
    rcases hu i with h | h <;> rw [h] <;> simp [wed_100]
  unfold f670928
  rw [sup_104 v a wed_100 q, div_eq_mul_inv, div_eq_mul_inv]
  refine mul_le_mul' (Finset.sup_le fun p _ => ?_) le_rfl
  rw [hc, wro_114 D a σ u hD p.1 p.2, map_mul, map_mul, hvu, hvu, one_mul, one_mul]
  exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => v (exi_101 D a p.1 p.2))
    (Finset.mem_univ (σ p.1, σ p.2))

theorem no_regular_twist_estimate (hT : pol_101) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K)
    (hz : z ^ 8 = -1) (hs : Com_101 D a)
    (hno : ¬ ∃ q, measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q))
    (h_arg_5001 : ¬ ∃ q, e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1) (d : S.Dir) (q : Fin 3 × Bool)
    (hx : valuation_parameter_1 D (S.w d) (S.δ d) a (algebraMap K F z) =
      distinguished_value_1 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q))
    (hle_126 : distinguished_value_1 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q) ≤
      (S.w d 2 * (e721402 (S.w d) (exi_103 a (algebraMap K F z) q) *
        f670928 D (S.w d) (exi_103 a (algebraMap K F z) q)) ^ 2) ^ 2) : False := by
  obtain ⟨h_ne_zero_587, hdir⟩ := hT K F D S a z 1 hz hs
  obtain ⟨h_ne_zero_1276, hlg, -⟩ := hdir d
  have hx0 : valuation_parameter_1 D S.wei_121 S.δ0 a (algebraMap K F z) =
      max (f670928 D S.wei_121 a) (wei_130 D S.wei_121 S.δ0 a) ^ 4 := by
    unfold valuation_parameter_1; rw [dif_neg hno, dif_neg h_arg_5001]
  have h_ne_zero_192 : max (f670928 D S.wei_121 a) (wei_130 D S.wei_121 S.δ0 a) ≠ 0 := by
    intro h0; apply h_ne_zero_587; rw [hx0, h0]; simp
  have int_109 : distinguished_value_1 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q) ≠ 0 := hx ▸ h_ne_zero_1276
  have hem : e721402 (S.w d) (exi_103 a (algebraMap K F z) q) ≤ 1 := by
    unfold e721402
    by_cases hN : n746359 (S.w d) (exi_103 a (algebraMap K F z) q) = 0
    · rw [hN, div_zero]; exact zero_le'
    · rw [div_le_iff₀ (zero_lt_iff.mpr hN), one_mul]
      exact max_le (coo_113 _ _ 0) (coo_113 _ _ 1)
  have hep := twi_100 D (S.w d) a z hz q
  have hR : distinguished_value_1 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q) ≤
      (S.w d 2 * f670928 D (S.w d) a ^ 2) ^ 2 := by
    refine le_trans hle_126 ?_
    have h1 : e721402 (S.w d) (exi_103 a (algebraMap K F z) q) * f670928 D (S.w d) (exi_103 a (algebraMap K F z) q)
        ≤ f670928 D (S.w d) a := by
      calc _ ≤ 1 * f670928 D (S.w d) a := mul_le_mul' hem hep
        _ = _ := one_mul _
    exact pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' h1 2)) 2
  have h_ne_zero_1222 : (S.w d 2 * f670928 D (S.w d) a ^ 2) ^ 2 ≠ 0 :=
    fun h0 => int_109 (le_antisymm (h0 ▸ hR) zero_le')
  have h_loc_13709 : S.w d 2 ≠ 0 := by intro h0; apply h_ne_zero_1222; simp [h0]
  have h_loc_24579 : f670928 D (S.w d) a ≠ 0 := by intro h0; apply h_ne_zero_1222; simp [h0]
  have l1 := log_115 int_109 hR
  rw [← hx, hlg, hx0, rea_102 h_ne_zero_192,
    rea_102 (mul_ne_zero h_loc_13709 (pow_ne_zero _ h_loc_24579)),
    rea_108 h_loc_13709 (pow_ne_zero _ h_loc_24579), rea_102 h_loc_24579] at l1
  have h2 : (2 : F) ≠ 0 := by exact_mod_cast nat_101 (K := K) (F := F) 2 (by norm_num)
  have hw0 : S.wei_121 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have h_loc_1724 : sum_109 (1 : Γ) = 0 := by simpa using S.sum_compl_eq_zero_1 1
  have eval2_smul_of_is_homogeneous : S.wei_121 2 < 1 := by simpa using S.small
  have h_loc_20566 : eta_100 (S.wei_121 2) < eta_100 1 :=
    fir_103 hw0 one_ne_zero (by rw [S.sum_compl_eq_zero_1, h_loc_1724]) eval2_smul_of_is_homogeneous
  have level_ne_one : eta_100 (1 : Γ) = 0 := by
    have h := rea_108 (one_ne_zero (α := Γ)) (one_ne_zero (α := Γ))
    rw [one_mul] at h; linarith
  have hN : ∀ v : Valuation F Γ, n746359 v a ≠ 0 := fun v h0 => by
    have h1 := coo_113 v a 0
    rw [h0] at h1
    exact (Valuation.ne_zero_iff v).mpr (hs.ne 0) (le_antisymm h1 zero_le')
  have hP : ∀ v : Valuation F Γ,
      (Finset.univ.sup fun p : Fin 4 × Fin 4 => v (exi_101 D a p.1 p.2)) ≠ 0 := fun v =>
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr
      (hs.mat_109 0 1 (by decide))))
      (Finset.le_sup (f := fun p : Fin 4 × Fin 4 => v (exi_101 D a p.1 p.2)) (Finset.mem_univ (0, 1))))
  have h_loc_19939 : eta_100 (f670928 D (S.w d) a) = eta_100 (f670928 D S.wei_121 a) := by
    unfold f670928
    rw [log_120 (hP _) (pow_ne_zero _ (hN _)),
      log_120 (hP _) (pow_ne_zero _ (hN _)),
      rea_102 (hN _), rea_102 (hN _),
      dir_108 S d (fun p : Fin 4 × Fin 4 => exi_101 D a p.1 p.2) (0, 1)
        (hs.mat_109 0 1 (by decide))]
    unfold n746359
    rw [dir_108 S d a 0 (hs.ne 0)]
  have h_lt_475 : eta_100 (f670928 D S.wei_121 a) ≤ eta_100 (max (f670928 D S.wei_121 a) (wei_130 D S.wei_121 S.δ0 a)) :=
    log_115 (div_ne_zero (hP _) (pow_ne_zero _ (hN _))) (le_max_left _ _)
  rw [S.size d 2] at l1
  push_cast at l1
  linarith

theorem no_regular_twist_reduction (hC : Choice) (hT : pol_101) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K)
    (hz : z ^ 8 = -1) (hs : Com_101 D a)
    (hno : ¬ ∃ q, measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q))
    (h_arg_5001 : ¬ ∃ q, e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1) (d : S.Dir) :
    ∃ q, zpow_mul_mem_padic_int_iff D (S.w d) (S.δ d) a (algebraMap K F z) = dis_105 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q) := by
  have h_loc_8115 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  unfold zpow_mul_mem_padic_int_iff
  by_cases h : ∃ q, measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q)
  · rw [dif_pos h]
    have hx : valuation_parameter_1 D (S.w d) (S.δ d) a (algebraMap K F z) =
        distinguished_value_1 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) h.choose) := by
      unfold valuation_parameter_1; rw [dif_pos h]
    unfold valuation_threshold
    split_ifs with hle_126
    · exact (no_regular_twist_estimate hT K F D S a z hz hs hno h_arg_5001 d h.choose hx hle_126).elim
    · exact ⟨h.choose, rfl⟩
  · rw [dif_neg h]
    split_ifs with h2
    · exact ⟨h2.choose, rfl⟩
    · exact ⟨(0, false), by simp [exi_103, max_101, pro_100]⟩

theorem fir_102 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (h : ¬ e721402 w c < 1) : max (w (c 0)) (w (c 1)) = n746359 w c := by
  have hle : max (w (c 0)) (w (c 1)) ≤ n746359 w c :=
    max_le (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0))
      (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 1))
  refine le_antisymm hle (not_lt.mp fun hlt => h ?_)
  have hN : 0 < n746359 w c := lt_of_le_of_lt zero_le' hlt
  unfold e721402
  exact (div_lt_iff₀ hN).mpr (by simpa using hlt)

theorem sma_102 {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (z : K) (hz : z ^ 8 = -1)
    (h_arg_5001 : ¬ ∃ q, e721402 w (exi_103 a (algebraMap K F z) q) < 1) (i j : Fin 4) (hij : i ≠ j) :
    max (w (a i)) (w (a j)) = n746359 w a := by
  have hζ : w (algebraMap K F z) = 1 := val_185 w (by rw [← map_pow, hz, map_neg, map_one])
  have P : ∀ q, max (w (exi_103 a (algebraMap K F z) q 0)) (w (exi_103 a (algebraMap K F z) q 1)) =
      n746359 w a := fun q => by
    rw [← sup_104 w a hζ q]
    exact fir_102 w _ fun h => h_arg_5001 ⟨q, h⟩
  have h_loc_11467 := P (0, false)
  have h_loc_13688 := P (0, true)
  have h_loc_10462 := P (1, false)
  have h_loc_9322 := P (1, true)
  have h_loc_7998 := P (2, false)
  have h_loc_13621 := P (2, true)
  simp only [exi_103, max_101, pro_100, exi_116, map_mul, hζ, one_mul, Bool.false_eq_true, ite_true, ite_false,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_three] at h_loc_11467 h_loc_13688 h_loc_10462 h_loc_9322 h_loc_7998 h_loc_13621
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
    first | assumption | rwa [max_comm]

theorem val_118 {F : Type} [Field F] (w : Valuation F Γ) (n : ℕ) :
    w (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    exact Valuation.map_add_le _ ih (by rw [map_one])

theorem val_119 {F : Type} [Field F] (w : Valuation F Γ) {a x c : F} (ha : w a ≤ 1)
    (hx : w x ≤ 1) (hc : w c ≤ 1) : w (a * x + c) ≤ 1 :=
  Valuation.map_add_le _ (by rw [map_mul]; exact mul_le_one' ha hx) hc

theorem eig_104 {F : Type} [Field F] (w : Valuation F Γ) (hw : w 2 < 1) {ζ : F}
    (hζ : ζ ^ 8 = -1) : w (ζ - 1) < 1 := by
  have h1 : w ζ = 1 := val_185 w hζ
  have hx : w (ζ - 1) ≤ 1 := Valuation.map_sub_le _ h1.le (by rw [map_one])
  have hn : ∀ n : ℕ, w ((OfNat.ofNat n : ℕ) : F) ≤ 1 := fun n => val_118 w _
  have integer_ring_criterion_of_saturation : w (4 : F) ≤ 1 := by simpa using hn 4
  have h_loc_23932 : w (14 : F) ≤ 1 := by simpa using hn 14
  have h_loc_23884 : w (28 : F) ≤ 1 := by simpa using hn 28
  have h_loc_19968 : w (35 : F) ≤ 1 := by simpa using hn 35
  have c1 : w (1 : F) ≤ 1 := by rw [map_one]
  set x := ζ - 1 with hxd
  have hP : w (((((((4 * x + 14) * x + 28) * x + 35) * x + 28) * x + 14) * x + 4) * x + 1) ≤ 1 :=
    val_119 w (val_119 w (val_119 w (val_119 w
      (val_119 w (val_119 w (val_119 w integer_ring_criterion_of_saturation hx h_loc_23932) hx h_loc_23884) hx h_loc_19968)
      hx h_loc_23884) hx h_loc_23932) hx integer_ring_criterion_of_saturation) hx c1
  have e : x ^ 8 =
      -2 * (((((((4 * x + 14) * x + 28) * x + 35) * x + 28) * x + 14) * x + 4) * x + 1) := by
    rw [hxd]; linear_combination hζ
  have h_loc_9582 : w x ^ 8 < 1 := by
    rw [← map_pow, e, map_mul, Valuation.map_neg]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hP) hw
  by_contra hc
  exact absurd h_loc_9582 (not_lt.mpr (one_le_pow₀ (not_lt.mp hc)))

theorem del_101 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : WeightedFiberEstimate 2 w δ) : w (δ (-2) + 2) ≤ w 2 * w 2 := by
  have log_height_add_le_of_finrank_le := hap.add
  have hmul := hap.mul
  have hpr := hap.prime
  simp only [Nat.cast_ofNat] at log_height_add_le_of_finrank_le hmul hpr
  have h0 : δ 0 = 0 := by
    have h := hmul 0 0
    simp only [mul_zero, zero_mul, map_zero, sub_zero] at h
    exact (Valuation.zero_iff w).mp (le_antisymm h zero_le')
  have exists_normalized_moment_derivative : w (δ 1) ≤ w 2 := by
    have h := hmul 1 1
    rw [one_mul, show δ 1 - 1 * δ 1 - 1 * δ 1 = -δ 1 by ring, Valuation.map_neg, map_one,
      mul_one, mul_one] at h
    exact h
  have hdm : w (δ (-1)) ≤ w 2 := by
    have h := log_height_add_le_of_finrank_le 1 (-1)
    rw [show (1 : F) + -1 = 0 by ring, h0, Valuation.map_neg, map_one, max_self, mul_one] at h
    rw [show δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 by ring]
    exact Valuation.map_sub_le _ (by rw [Valuation.map_neg]; exact h) exists_normalized_moment_derivative
  have h3 := hmul (-1) 2
  rw [show (-1 : F) * 2 = -2 by ring, Valuation.map_neg, map_one, one_mul] at h3
  rw [show δ (-2) + 2 = (δ (-2) - -1 * δ 2 - 2 * δ (-1)) - (δ 2 - 2) + 2 * δ (-1) by ring]
  refine Valuation.map_add_le _ (Valuation.map_sub_le _ h3 hpr) ?_
  rw [map_mul]
  exact mul_le_mul_of_nonneg_left hdm zero_le'

theorem del_103 (hR : Bou_100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (z : K)
    (hz : z ^ 8 = -1) : w (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) ≤ w 2 := by
  set ζ := algebraMap K F z with h_diff_4
  have hζ : ζ ^ 8 = -1 := by rw [h_diff_4, ← map_pow, hz, map_neg, map_one]
  have h1 : w ζ = 1 := val_185 w hζ
  have h2 : (2 : F) ≠ 0 := by exact_mod_cast nat_101 (K := K) (F := F) 2 (by norm_num)
  have h_ne_zero_1197 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr h2
  have h_le_389 := (hR K F w δ hw hap).2 ζ (eig_104 w hw hζ)
  rw [show ζ ^ 8 - 1 = -2 by rw [hζ]; ring] at h_le_389
  have hsq : w (ζ ^ 2 - 1) ≤ 1 :=
    Valuation.map_sub_le _ (by rw [map_pow, h1, one_pow]) (by rw [map_one])
  have hrhs : max (w (2 * (ζ ^ 2 - 1))) (max (w 4) (w (-2 : F))) ≤ w 2 := by
    refine max_le ?_ (max_le ?_ ?_)
    · rw [map_mul]; exact mul_le_of_le_one_right' hsq
    · rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_of_le_one_left' hw.le
    · rw [Valuation.map_neg]
  have hE := h_le_389.trans hrhs
  have h_loc_2946 : w (δ (-2) / 2 + 1) ≤ w 2 := by
    have e : w (δ (-2) / 2 + 1) = w (δ (-2) + 2) / w 2 := by
      rw [← map_div₀]; congr 1; field_simp
    rw [e, div_le_iff₀ (zero_lt_iff.mpr h_ne_zero_1197)]
    exact del_101 w δ hap
  have hmid : w (4 * ζ ^ 7 * δ ζ + ζ ^ 4) ≤ w 2 := by
    rw [show 4 * ζ ^ 7 * δ ζ + ζ ^ 4 =
      (δ (-2) / 2 + 1) - (δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) by ring]
    exact Valuation.map_sub_le _ h_loc_2946 hE
  rw [show 4 * δ ζ - ζ ^ 5 = -ζ * (4 * ζ ^ 7 * δ ζ + ζ ^ 4) by
      linear_combination (4 * δ ζ) * hζ,
    map_mul, Valuation.map_neg, h1, one_mul]
  exact hmid

theorem der_112 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (z : K) (x : F) : D (algebraMap K F z * x) = algebraMap K F z * D x := by
  rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]

def twi_110 {F : Type} [Field F] (δ : F → F) (ζ x : F) : F :=
  δ (ζ * x) - ζ * δ x - x * δ ζ

theorem uni_101 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : WeightedFiberEstimate 2 w δ) (ζ : F) (wed_100 : w ζ = 1) (x : F) :
    w (twi_110 δ ζ x) ≤ w 2 * w x := by
  have h := hap.mul ζ x
  simp only [Nat.cast_ofNat, wed_100, one_mul] at h
  exact h

def twi_113 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (b : Fin 4 → F) : F :=
  -(4 * ζ * (twi_110 δ ζ (b 3) * exi_101 D b 1 2 + twi_110 δ ζ (b 1) * exi_101 D b 2 3))

def der_102 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (b : Fin 4 → F) : F :=
  4 * ζ * (twi_110 δ ζ (b 1) * exi_101 D b 0 3 - twi_110 δ ζ (b 3) * exi_101 D b 0 1)

theorem twi_121 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (hD : ∀ x, D (ζ * x) = ζ * D x) (b : Fin 4 → F) :
    m768693 D δ (pro_100 ζ 2 b) 0 = -(ζ ^ 2 * m768693 D δ b 0) - ζ * (4 * δ ζ) * (b 2 * exi_101 D b 1 3) +
      twi_113 D δ ζ b := by
  simp only [m768693, row_100, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, exi_101,
    twi_113, twi_110, pro_100]
  simp [Fin.succAbove, hD]
  ring

theorem twi_112 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (hD : ∀ x, D (ζ * x) = ζ * D x) (b : Fin 4 → F) :
    m768693 D δ (pro_100 ζ 2 b) 2 = -(ζ ^ 2 * m768693 D δ b 2) + ζ * (4 * δ ζ) * (b 0 * exi_101 D b 1 3) +
      der_102 D δ ζ b := by
  simp only [m768693, row_100, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, exi_101,
    der_102, twi_110, pro_100]
  simp [Fin.succAbove, Fin.lt_def, hD]
  ring

theorem twi_107 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : ∀ x, D (ζ * x) = ζ * D x) (b : Fin 4 → F)
    (h0 : b 0 ≠ 0) :
    gro_100 D δ (pro_100 ζ 2 b) - ζ ^ 4 * gro_100 D δ b =
      (b 2 * exi_101 D b 1 3 * (2 * ζ ^ 3 * (4 * δ ζ - ζ ^ 5) * m768693 D δ b 0 - 2 * m768693 D δ b 0 +
          ζ ^ 2 * (4 * δ ζ - ζ ^ 5) ^ 2 * (b 2 * exi_101 D b 1 3) +
          2 * ζ ^ 7 * (4 * δ ζ - ζ ^ 5) * (b 2 * exi_101 D b 1 3) - 2 * ζ ^ 4 * (b 1 * exi_101 D b 2 3)) +
        2 * (-(ζ ^ 2 * m768693 D δ b 0) - ζ * (4 * δ ζ) * (b 2 * exi_101 D b 1 3)) *
          twi_113 D δ ζ b + twi_113 D δ ζ b ^ 2) / b 0 ^ 7 := by
  have hM := twi_121 D δ ζ hD b
  have hc : gro_100 D δ (pro_100 ζ 2 b) * b 0 ^ 7 = m768693 D δ (pro_100 ζ 2 b) 0 ^ 2 +
      ζ ^ 4 * b 2 * b 3 * exi_101 D b 1 3 * exi_101 D b 1 2 := by
    have e : gro_100 D δ (pro_100 ζ 2 b) = (m768693 D δ (pro_100 ζ 2 b) 0 ^ 2 +
        ζ ^ 4 * b 2 * b 3 * exi_101 D b 1 3 * exi_101 D b 1 2) / b 0 ^ 7 := by
      unfold gro_100
      congr 1
      simp [pro_100, exi_101, hD]
      ring
    rw [e]
    exact div_mul_cancel₀ _ (pow_ne_zero _ h0)
  have hb : gro_100 D δ b * b 0 ^ 7 = m768693 D δ b 0 ^ 2 + b 1 * b 2 * exi_101 D b 1 3 * exi_101 D b 2 3 :=
    div_mul_cancel₀ _ (pow_ne_zero _ h0)
  rw [hM] at hc
  rw [eq_div_iff (pow_ne_zero _ h0)]
  unfold twi_113 exi_101 at *
  linear_combination hc - ζ ^ 4 * hb + (b 2 * (b 1 * D (b 3) - b 3 * D (b 1)) *
    (ζ ^ 4 * b 2 * (b 1 * D (b 3) - b 3 * D (b 1)) + 2 * m768693 D δ b 0)) * hζ

theorem twi_114 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : ∀ x, D (ζ * x) = ζ * D x) (b : Fin 4 → F)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h2 : b 2 ≠ 0) :
    dis_108 D δ (pro_100 ζ 2 b) - ζ ^ 4 * dis_108 D δ b =
      (exi_101 D b 1 3 * (2 * m768693 D δ b 2 * b 0 ^ 8 -
               2 * ζ ^ 3 * (4 * δ ζ - ζ ^ 5) * m768693 D δ b 2 * b 0 ^ 8 +
               (ζ ^ 2 * (4 * δ ζ - ζ ^ 5) ^ 2 + 2 * ζ ^ 7 * (4 * δ ζ - ζ ^ 5)) * (b 0 ^ 9 * exi_101 D b 1 3) +
               2 * ζ ^ 4 * (exi_101 D b 1 3 * b 0 * (b 3 ^ 8 - b 2 ^ 8)) -
               2 * ζ ^ 4 * (b 2 ^ 8 * b 3 * exi_101 D b 0 1)) +
        b 0 ^ 7 * (2 * (-(ζ ^ 2 * m768693 D δ b 2) + ζ * (4 * δ ζ) * (b 0 * exi_101 D b 1 3)) *
          der_102 D δ ζ b + der_102 D δ ζ b ^ 2)) / b 2 ^ 14 := by
  have hM := twi_112 D δ ζ hD b
  have hc : dis_108 D δ (pro_100 ζ 2 b) * b 2 ^ 14 = b 0 ^ 7 * m768693 D δ (pro_100 ζ 2 b) 2 ^ 2 +
      ζ ^ 2 * exi_101 D b 3 1 * (b 2 ^ 8 * (ζ * b 1) * (ζ * exi_101 D b 0 3) +
        (b 0 ^ 8 - (ζ * b 3) ^ 8) * b 0 * (ζ ^ 2 * exi_101 D b 3 1)) := by
    have e : dis_108 D δ (pro_100 ζ 2 b) = (b 0 ^ 7 * m768693 D δ (pro_100 ζ 2 b) 2 ^ 2 +
        ζ ^ 2 * exi_101 D b 3 1 * (b 2 ^ 8 * (ζ * b 1) * (ζ * exi_101 D b 0 3) +
          (b 0 ^ 8 - (ζ * b 3) ^ 8) * b 0 * (ζ ^ 2 * exi_101 D b 3 1))) / b 2 ^ 14 := by
      unfold dis_108
      congr 1
      simp [pro_100, exi_101, hD, loc_100]
      ring
    rw [e]
    exact div_mul_cancel₀ _ (pow_ne_zero _ h2)
  have hb : dis_108 D δ b * b 2 ^ 14 = b 0 ^ 7 * m768693 D δ b 2 ^ 2 +
      exi_101 D b 1 3 * (b 2 ^ 8 * b 3 * exi_101 D b 0 1 + loc_100 b * b 0 * exi_101 D b 1 3) :=
    div_mul_cancel₀ _ (pow_ne_zero _ h2)
  rw [hM] at hc
  rw [eq_div_iff (pow_ne_zero _ h2)]
  unfold der_102 exi_101 loc_100 at *
  linear_combination hc - ζ ^ 4 * hb + (b 0 * (b 1 * D (b 3) - b 3 * D (b 1)) *
    (ζ ^ 4 * b 0 ^ 8 * (b 1 * D (b 3) - b 3 * D (b 1)) - 2 * b 0 ^ 7 * m768693 D δ b 2 -
      ζ ^ 4 * b 3 ^ 8 * (b 1 * D (b 3) - b 3 * D (b 1)))) * hζ -
    (b 0 * ζ ^ 4 * (b 1 * D (b 3) - b 3 * D (b 1)) ^ 2) * hE

theorem val_145 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {p q : Γ}
    (hx : w x ≤ p) (hy : w y ≤ q) : w (x * y) ≤ p * q := by
  rw [map_mul]; exact mul_le_mul' hx hy

theorem val_178 {F : Type} [Field F] (w : Valuation F Γ) {N d : F} {n c : Γ} {k : ℕ}
    (hn : n ≠ 0) (hd : w d = n ^ (k + 1)) (hN : w N ≤ c * n ^ k) : w (N / d) * n ≤ c := by
  rw [map_div₀, hd, pow_succ, div_mul_eq_mul_div, mul_div_mul_right _ _ hn,
    div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  exact hN

theorem eig_116 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (ζ : F)
    (hζ : ζ ^ 8 = -1) (hk : w (4 * δ ζ - ζ ^ 5) ≤ w 2) (b : Fin 4 → F) (hn : n746359 w b ≠ 0) :
    (∀ k : ℕ, w (ζ ^ k) = 1) ∧ w ζ = 1 ∧ w (4 * δ ζ - ζ ^ 5) ≤ 1 ∧
      w ((4 * δ ζ - ζ ^ 5) ^ 2) ≤ w 2 ∧ w (4 * δ ζ) ≤ 1 ∧ w (4 : F) ≤ 1 ∧
      (∀ i j, w (exi_101 D b i j) ≤ max (f670928 D w b) (wei_130 D w δ b) * n746359 w b ^ 2) ∧
      (∀ k, w (m768693 D δ b k) ≤ max (f670928 D w b) (wei_130 D w δ b) * n746359 w b ^ 3) ∧
      (∀ i j k, w (b i * exi_101 D b j k) ≤ max (f670928 D w b) (wei_130 D w δ b) * n746359 w b ^ 3) ∧
      ∀ i j k, w (twi_110 δ ζ (b i) * exi_101 D b j k) ≤
        w 2 * (max (f670928 D w b) (wei_130 D w δ b) * n746359 w b ^ 3) := by
  have wed_100 : w ζ = 1 := val_185 w hζ
  have hz : ∀ k : ℕ, w (ζ ^ k) = 1 := fun k => by rw [map_pow, wed_100, one_pow]
  have h1 : w 2 ≤ 1 := hw.le
  have hs1 : w (4 * δ ζ - ζ ^ 5) ≤ 1 := hk.trans h1
  have mat_106 : ∀ i j, w (exi_101 D b i j) ≤ max (f670928 D w b) (wei_130 D w δ b) * n746359 w b ^ 2 := fun i j =>
    (val_139 D w b hn i j).trans (mul_le_mul' (le_max_left _ _) le_rfl)
  refine ⟨hz, wed_100, hs1, ?_, ?_, ?_, mat_106, fun k =>
    (der_104 D w δ b hn k).trans (mul_le_mul' (le_max_right _ _) le_rfl), ?_, ?_⟩
  · rw [map_pow, sq]
    exact (mul_le_mul' hk hs1).trans (le_of_eq (mul_one _))
  · have e : 4 * δ ζ = (4 * δ ζ - ζ ^ 5) + ζ ^ 5 := by ring
    rw [e]; exact Valuation.map_add_le _ hs1 (hz 5).le
  · rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h1 h1
  · intro i j k
    refine (val_145 w (coo_113 w b i) (mat_106 j k)).trans (le_of_eq ?_)
    simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm]
  · intro i j k
    refine (val_145 w ((uni_101 w δ hap ζ wed_100 (b i)).trans
      (mul_le_mul' le_rfl (coo_113 w b i))) (mat_106 j k)).trans (le_of_eq ?_)
    simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]

theorem roo_107 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (ζ : F)
    (hζ : ζ ^ 8 = -1) (hD : ∀ x, D (ζ * x) = ζ * D x) (hk : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (b : Fin 4 → F) (hn : n746359 w b ≠ 0) (h0 : w (b 0) = n746359 w b) :
    w (gro_100 D δ (pro_100 ζ 2 b) - ζ ^ 4 * gro_100 D δ b) * n746359 w b ≤
      w 2 * max (f670928 D w b) (wei_130 D w δ b) ^ 2 := by
  have analytic_polynomial_condition_of_special_linear : b 0 ≠ 0 := fun h => hn (by rw [← h0, h, map_zero])
  obtain ⟨hz, wed_100, hs1, det_eq_weight_two_minor, h4, h_le_2643, -, hmi, polynomial_estimate_of_embedding_weights, hE⟩ :=
    eig_116 D w δ hw hap ζ hζ hk b hn
  rw [twi_107 D δ ζ hζ hD b analytic_polynomial_condition_of_special_linear]
  set n := n746359 w b
  set T := max (f670928 D w b) (wei_130 D w δ b)
  have h1 : w 2 ≤ 1 := hw.le
  have hR : w (twi_113 D δ ζ b) ≤ w 2 * (T * n ^ 3) := by
    unfold twi_113
    rw [Valuation.map_neg]
    exact (val_145 w (val_145 w h_le_2643 wed_100.le)
      (Valuation.map_add_le _ (hE 3 1 2) (hE 1 2 3))).trans (le_of_eq (by rw [mul_one, one_mul]))
  have hG : w (-(ζ ^ 2 * m768693 D δ b 0) - ζ * (4 * δ ζ) * (b 2 * exi_101 D b 1 3)) ≤ T * n ^ 3 := by
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [Valuation.map_neg]
      exact (val_145 w (hz 2).le (hmi 0)).trans (le_of_eq (one_mul _))
    · exact (val_145 w (val_145 w wed_100.le h4) (polynomial_estimate_of_embedding_weights 2 1 3)).trans
        (le_of_eq (by rw [mul_one, one_mul]))
  have hQ : w (2 * ζ ^ 3 * (4 * δ ζ - ζ ^ 5) * m768693 D δ b 0 - 2 * m768693 D δ b 0 +
      ζ ^ 2 * (4 * δ ζ - ζ ^ 5) ^ 2 * (b 2 * exi_101 D b 1 3) +
      2 * ζ ^ 7 * (4 * δ ζ - ζ ^ 5) * (b 2 * exi_101 D b 1 3) - 2 * ζ ^ 4 * (b 1 * exi_101 D b 2 3)) ≤
      w 2 * (T * n ^ 3) := by
    refine Valuation.map_sub_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
      (Valuation.map_sub_le _ ?_ ?_) ?_) ?_) ?_
    · exact (val_145 w (val_145 w (val_145 w le_rfl (hz 3).le) hs1)
        (hmi 0)).trans (le_of_eq (by rw [mul_one, mul_one]))
    · exact val_145 w le_rfl (hmi 0)
    · exact (val_145 w (val_145 w (hz 2).le det_eq_weight_two_minor) (polynomial_estimate_of_embedding_weights 2 1 3)).trans
        (le_of_eq (by rw [one_mul]))
    · exact (val_145 w (val_145 w (val_145 w le_rfl (hz 7).le) hs1)
        (polynomial_estimate_of_embedding_weights 2 1 3)).trans (le_of_eq (by rw [mul_one, mul_one]))
    · exact (val_145 w (val_145 w le_rfl (hz 4).le) (polynomial_estimate_of_embedding_weights 1 2 3)).trans
        (le_of_eq (by rw [mul_one]))
  refine val_178 w (k := 6) hn (by rw [map_pow, h0]) ?_
  refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_
  · exact (val_145 w (polynomial_estimate_of_embedding_weights 2 1 3) hQ).trans (le_of_eq (by
      simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]))
  · calc _ ≤ w 2 * (T * n ^ 3) * (w 2 * (T * n ^ 3)) :=
          val_145 w (val_145 w le_rfl hG) hR
      _ ≤ 1 * (T * n ^ 3) * (w 2 * (T * n ^ 3)) := mul_le_mul' (mul_le_mul' h1 le_rfl) le_rfl
      _ = w 2 * T ^ 2 * n ^ 6 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
  · rw [map_pow]
    calc _ ≤ (w 2 * (T * n ^ 3)) ^ 2 := pow_le_pow_left' hR 2
      _ ≤ (1 * (T * n ^ 3)) * (w 2 * (T * n ^ 3)) := by
          rw [sq]; exact mul_le_mul' (mul_le_mul' h1 le_rfl) le_rfl
      _ = w 2 * T ^ 2 * n ^ 6 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]

theorem roo_102 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (ζ : F)
    (hζ : ζ ^ 8 = -1) (hD : ∀ x, D (ζ * x) = ζ * D x) (hk : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (b : Fin 4 → F) (h_loc_24171 : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hn : n746359 w b ≠ 0)
    (h2 : w (b 2) = n746359 w b) :
    w (dis_108 D δ (pro_100 ζ 2 b) - ζ ^ 4 * dis_108 D δ b) * n746359 w b ≤
      w 2 * max (f670928 D w b) (wei_130 D w δ b) ^ 2 := by
  have hb2 : b 2 ≠ 0 := fun h => hn (by rw [← h2, h, map_zero])
  obtain ⟨hz, wed_100, hs1, det_eq_weight_two_minor, h4, h_le_2643, mat_106, hmi, polynomial_estimate_of_embedding_weights, hE⟩ :=
    eig_116 D w δ hw hap ζ hζ hk b hn
  rw [twi_114 D δ ζ hζ hD b h_loc_24171 hb2]
  have hlo_148 := val_150 w b
  have hle := coo_113 w b
  set n := n746359 w b
  set T := max (f670928 D w b) (wei_130 D w δ b)
  have h1 : w 2 ≤ 1 := hw.le
  have hR : w (der_102 D δ ζ b) ≤ w 2 * (T * n ^ 3) := by
    unfold der_102
    exact (val_145 w (val_145 w h_le_2643 wed_100.le)
      (Valuation.map_sub_le _ (hE 1 0 3) (hE 3 0 1))).trans (le_of_eq (by rw [mul_one, one_mul]))
  have hG : w (-(ζ ^ 2 * m768693 D δ b 2) + ζ * (4 * δ ζ) * (b 0 * exi_101 D b 1 3)) ≤ T * n ^ 3 := by
    refine Valuation.map_add_le _ ?_ ?_
    · rw [Valuation.map_neg]
      exact (val_145 w (hz 2).le (hmi 2)).trans (le_of_eq (one_mul _))
    · exact (val_145 w (val_145 w wed_100.le h4) (polynomial_estimate_of_embedding_weights 0 1 3)).trans
        (le_of_eq (by rw [mul_one, one_mul]))
  have h_loc_24413 : w (2 * (-(ζ ^ 2 * m768693 D δ b 2) + ζ * (4 * δ ζ) * (b 0 * exi_101 D b 1 3)) *
      der_102 D δ ζ b + der_102 D δ ζ b ^ 2) ≤ w 2 * T ^ 2 * n ^ 6 := by
    refine Valuation.map_add_le _ ?_ ?_
    · calc _ ≤ w 2 * (T * n ^ 3) * (w 2 * (T * n ^ 3)) :=
            val_145 w (val_145 w le_rfl hG) hR
        _ ≤ 1 * (T * n ^ 3) * (w 2 * (T * n ^ 3)) := mul_le_mul' (mul_le_mul' h1 le_rfl) le_rfl
        _ = w 2 * T ^ 2 * n ^ 6 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
    · rw [map_pow]
      calc _ ≤ (w 2 * (T * n ^ 3)) ^ 2 := pow_le_pow_left' hR 2
        _ ≤ (1 * (T * n ^ 3)) * (w 2 * (T * n ^ 3)) := by
            rw [sq]; exact mul_le_mul' (mul_le_mul' h1 le_rfl) le_rfl
        _ = w 2 * T ^ 2 * n ^ 6 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
  have h_le_8507 : w (b 3 ^ 8 - b 2 ^ 8) ≤ n ^ 8 := Valuation.map_sub_le _ (hlo_148 3 8) (hlo_148 2 8)
  have hQ : w (2 * m768693 D δ b 2 * b 0 ^ 8 -
      2 * ζ ^ 3 * (4 * δ ζ - ζ ^ 5) * m768693 D δ b 2 * b 0 ^ 8 +
      (ζ ^ 2 * (4 * δ ζ - ζ ^ 5) ^ 2 + 2 * ζ ^ 7 * (4 * δ ζ - ζ ^ 5)) * (b 0 ^ 9 * exi_101 D b 1 3) +
      2 * ζ ^ 4 * (exi_101 D b 1 3 * b 0 * (b 3 ^ 8 - b 2 ^ 8)) -
      2 * ζ ^ 4 * (b 2 ^ 8 * b 3 * exi_101 D b 0 1)) ≤ w 2 * (T * n ^ 11) := by
    refine Valuation.map_sub_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
      (Valuation.map_sub_le _ ?_ ?_) ?_) ?_) ?_
    · exact (val_145 w (val_145 w le_rfl (hmi 2)) (hlo_148 0 8)).trans
        (le_of_eq (by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]))
    · exact (val_145 w (val_145 w (val_145 w
        (val_145 w le_rfl (hz 3).le) hs1) (hmi 2)) (hlo_148 0 8)).trans
        (le_of_eq (by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc,
          mul_left_comm]))
    · have hf : w (ζ ^ 2 * (4 * δ ζ - ζ ^ 5) ^ 2 + 2 * ζ ^ 7 * (4 * δ ζ - ζ ^ 5)) ≤ w 2 :=
        Valuation.map_add_le _ ((val_145 w (hz 2).le det_eq_weight_two_minor).trans (le_of_eq (one_mul _)))
          ((val_145 w (val_145 w le_rfl (hz 7).le) hs1).trans
            (le_of_eq (by rw [mul_one, mul_one])))
      exact (val_145 w hf (val_145 w (hlo_148 0 9) (mat_106 1 3))).trans
        (le_of_eq (by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]))
    · exact (val_145 w (val_145 w le_rfl (hz 4).le) (val_145 w
        (val_145 w (mat_106 1 3) (hle 0)) h_le_8507)).trans
        (le_of_eq (by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc,
          mul_left_comm]))
    · exact (val_145 w (val_145 w le_rfl (hz 4).le) (val_145 w
        (val_145 w (hlo_148 2 8) (hle 3)) (mat_106 0 1))).trans
        (le_of_eq (by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc,
          mul_left_comm]))
  refine val_178 w (k := 13) hn (by rw [map_pow, h2]) ?_
  refine Valuation.map_add_le _ ?_ ?_
  · exact (val_145 w (mat_106 1 3) hQ).trans (le_of_eq (by
      simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]))
  · exact (val_145 w (hlo_148 0 7) h_loc_24413).trans (le_of_eq (by
      rw [mul_comm (n ^ 7), mul_assoc (w 2 * T ^ 2), ← pow_add]))

theorem alg_110 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (z : K) (hz : z ^ 8 = -1)
    (hk : w (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) ≤ w 2) (b : Fin 4 → F) (hn : n746359 w b ≠ 0) :
    (w (b 0) = n746359 w b → w (gro_100 D δ (pro_100 (algebraMap K F z) 2 b) - algebraMap K F z ^ 4 * gro_100 D δ b) * n746359 w b ≤
      w 2 * max (f670928 D w b) (wei_130 D w δ b) ^ 2) ∧
    (b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 → w (b 2) = n746359 w b →
      w (dis_108 D δ (pro_100 (algebraMap K F z) 2 b) - algebraMap K F z ^ 4 * dis_108 D δ b) * n746359 w b ≤
        w 2 * max (f670928 D w b) (wei_130 D w δ b) ^ 2) := by
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  exact ⟨fun h0 => roo_107 D w δ hw hap _ hζ (der_112 D z) hk b hn h0,
    fun hE h2 => roo_102 D w δ hw hap _ hζ (der_112 D z) hk b hE hn h2⟩

theorem der_105 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (z : K) (x : F) : D (algebraMap K F z * x) = algebraMap K F z * D x := by
  rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]

theorem alg_107 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (z : K) (b : Fin 4 → F) :
    m768693 D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] 0 =
      -algebraMap K F z * m768693 D δ b 0 +
        algebraMap K F z ^ 5 * b 2 * (b 1 * D (b 3) - b 3 * D (b 1)) +
        (b 2 * (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) +
          4 * (δ (algebraMap K F z * b 2) - algebraMap K F z * δ (b 2) -
            b 2 * δ (algebraMap K F z))) * (b 1 * D (b 3) - b 3 * D (b 1)) := by
  simp only [m768693, row_100, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply]
  simp [Fin.succAbove]
  ring

theorem alg_105 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (z : K) (b : Fin 4 → F) :
    m768693 D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] 2 =
      -algebraMap K F z *
          (m768693 D δ b 2 + algebraMap K F z ^ 4 * b 0 * (b 1 * D (b 3) - b 3 * D (b 1))) +
        -((b 0 * (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) +
          4 * (δ (algebraMap K F z * b 0) - algebraMap K F z * δ (b 0) -
            b 0 * δ (algebraMap K F z))) * (b 1 * D (b 3) - b 3 * D (b 1))) := by
  simp only [m768693, row_100, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply]
  simp [Fin.succAbove]
  ring

theorem twi_119 {F : Type} [Field F] (z evr_100 blm_100 def_100 d1 d2 d3 m0 eps e : F)
    (hz : z ^ 8 = -1) :
    (-z * m0 + z ^ 5 * blm_100 * (evr_100 * d3 - def_100 * d1) + (blm_100 * eps + 4 * e) * (evr_100 * d3 - def_100 * d1)) ^ 2
    + def_100 * (z * blm_100) * (def_100 * d1 - evr_100 * d3) * (z * blm_100 * d1 - evr_100 * (z * d2)) =
      z ^ 7 * (z ^ 11 * (
        m0 ^ 2 + evr_100 * blm_100 * (evr_100 * d3 - def_100 * d1) * (blm_100 * d3 - def_100 * d2)) +
        2 * (z ^ 11 * (-(z ^ 4 * blm_100 * (evr_100 * d3 - def_100 * d1) * m0) - evr_100 * blm_100 * (evr_100 * d3 -
        def_100 * d1) * (blm_100 * d3 - def_100 * d2))) - z * (((blm_100 * eps + 4 * e) * (evr_100 * d3 -
        def_100 * d1)) * (2 * (-z * m0 + z ^ 5 * blm_100 * (evr_100 * d3 - def_100 * d1)) + (blm_100 * eps +
        4 * e) * (evr_100 * d3 - def_100 * d1)))) := by
  linear_combination (
    evr_100 ^ 2*blm_100 ^ 2*d3 ^ 2*eps ^ 2 + 2*evr_100 ^ 2*blm_100 ^ 2*d3 ^ 2*eps*z ^ 5 +
    evr_100 ^ 2*blm_100 ^ 2*d3 ^ 2*z ^ 10 - evr_100 ^ 2*blm_100*def_100*d2*d3*z ^ 10 + evr_100 ^ 2*blm_100*def_100*d2*d3*z ^ 2 +
    8*evr_100 ^ 2*blm_100*d3 ^ 2*e*eps + 8*evr_100 ^ 2*blm_100*d3 ^ 2*e*z ^ 5 + 16*evr_100 ^ 2*d3 ^ 2*e ^ 2 -
    2*evr_100*blm_100 ^ 2*def_100*d1*d3*eps ^ 2 - 4*evr_100*blm_100 ^ 2*def_100*d1*d3*eps*z ^ 5 - evr_100*blm_100 ^ 2*def_100*d1*d3*z ^ 10 -
    evr_100*blm_100 ^ 2*def_100*d1*d3*z ^ 2 + evr_100*blm_100*def_100 ^ 2*d1*d2*z ^ 10 - evr_100*blm_100*def_100 ^ 2*d1*d2*z ^ 2 -
    16*evr_100*blm_100*def_100*d1*d3*e*eps - 16*evr_100*blm_100*def_100*d1*d3*e*z ^ 5 - 2*evr_100*blm_100*d3*eps*m0*z +
    2*evr_100*blm_100*d3*m0*z ^ 14 - 2*evr_100*blm_100*d3*m0*z ^ 6 - 32*evr_100*def_100*d1*d3*e ^ 2 - 8*evr_100*d3*e*m0*z +
    blm_100 ^ 2*def_100 ^ 2*d1 ^ 2*eps ^ 2 + 2*blm_100 ^ 2*def_100 ^ 2*d1 ^ 2*eps*z ^ 5 + blm_100 ^ 2*def_100 ^ 2*d1 ^ 2*z ^ 2
    + 8*blm_100*def_100 ^ 2*d1 ^ 2*e*eps + 8*blm_100*def_100 ^ 2*d1 ^ 2*e*z ^ 5 + 2*blm_100*def_100*d1*eps*m0*z -
    2*blm_100*def_100*d1*m0*z ^ 14 + 2*blm_100*def_100*d1*m0*z ^ 6 + 16*def_100 ^ 2*d1 ^ 2*e ^ 2 + 8*def_100*d1*e*m0*z -
    m0 ^ 2*z ^ 10 + m0 ^ 2*z ^ 2) * hz

theorem twi_111 {F : Type} [Field F] (z exi_122 evr_100 blm_100 def_100 d0 d1 d3 dot_product_singleton_words eps e : F)
    (hz : z ^ 8 = -1) (hE : exi_122 ^ 8 + def_100 ^ 8 = evr_100 ^ 8 + blm_100 ^ 8) :
    (z * exi_122) ^ 7 * (-z * (dot_product_singleton_words + z ^ 4 * exi_122 * (evr_100 * d3 - def_100 * d1)) + -((exi_122 * eps +
    4 * e) * (evr_100 * d3 - def_100 * d1))) ^ 2 + (def_100 * d1 - evr_100 * d3) * ((z * blm_100) ^ 8 * evr_100 * (z * exi_122 * d3
    - def_100 * (z * d0)) + ((z * exi_122) ^ 8 - def_100 ^ 8) * (z * exi_122) * (def_100 * d1 - evr_100 * d3)) =
      z ^ 14 * (z ^ 11 * (
        exi_122 ^ 7 * dot_product_singleton_words ^ 2 + (evr_100 * d3 - def_100 * d1) * (blm_100 ^ 8 * def_100 * (exi_122 * d1 - evr_100 * d0) + (exi_122 ^ 8 -
        evr_100 ^ 8) * exi_122 * (evr_100 * d3 - def_100 * d1))) +
        2 * (z ^ 11 * (z ^ 4 * exi_122 ^ 8 * (evr_100 * d3 - def_100 * d1) * dot_product_singleton_words - (exi_122 ^ 8 -
        evr_100 ^ 8) * exi_122 * (evr_100 * d3 - def_100 * d1) ^ 2 - blm_100 ^ 8 * def_100 * (exi_122 * d1 - evr_100 * d0) * (evr_100 * d3 -
        def_100 * d1))) - z * exi_122 ^ 7 * (-((exi_122 * eps + 4 * e) * (evr_100 * d3 - def_100 * d1)) * (2 * (-z * (dot_product_singleton_words
        + z ^ 4 * exi_122 * (evr_100 * d3 - def_100 * d1))) + -((exi_122 * eps + 4 * e) * (evr_100 * d3 - def_100 * d1))))) := by
  linear_combination (
    -z*(-exi_122 ^ 9*evr_100 ^ 2*d3 ^ 2*eps ^ 2*z ^ 6 - 2*exi_122 ^ 9*evr_100 ^ 2*d3 ^ 2*eps*z ^ 11 -
    exi_122 ^ 9*evr_100 ^ 2*d3 ^ 2*z ^ 16 - exi_122 ^ 9*evr_100 ^ 2*d3 ^ 2 + 2*exi_122 ^ 9*evr_100*def_100*d1*d3*eps ^ 2*z ^ 6 +
    4*exi_122 ^ 9*evr_100*def_100*d1*d3*eps*z ^ 11 + 2*exi_122 ^ 9*evr_100*def_100*d1*d3*z ^ 16 + 2*exi_122 ^ 9*evr_100*def_100*d1*d3 -
    exi_122 ^ 9*def_100 ^ 2*d1 ^ 2*eps ^ 2*z ^ 6 - 2*exi_122 ^ 9*def_100 ^ 2*d1 ^ 2*eps*z ^ 11 -
    exi_122 ^ 9*def_100 ^ 2*d1 ^ 2*z ^ 16 - exi_122 ^ 9*def_100 ^ 2*d1 ^ 2 - 8*exi_122 ^ 8*evr_100 ^ 2*d3 ^ 2*e*eps*z ^ 6 -
    8*exi_122 ^ 8*evr_100 ^ 2*d3 ^ 2*e*z ^ 11 + 16*exi_122 ^ 8*evr_100*def_100*d1*d3*e*eps*z ^ 6 +
    16*exi_122 ^ 8*evr_100*def_100*d1*d3*e*z ^ 11 - 2*exi_122 ^ 8*evr_100*d3*eps*dot_product_singleton_words*z ^ 7 + 2*exi_122 ^ 8*evr_100*d3*dot_product_singleton_words*z ^ 20 -
    2*exi_122 ^ 8*evr_100*d3*dot_product_singleton_words*z ^ 12 - 8*exi_122 ^ 8*def_100 ^ 2*d1 ^ 2*e*eps*z ^ 6 -
    8*exi_122 ^ 8*def_100 ^ 2*d1 ^ 2*e*z ^ 11 + 2*exi_122 ^ 8*def_100*d1*eps*dot_product_singleton_words*z ^ 7 - 2*exi_122 ^ 8*def_100*d1*dot_product_singleton_words*z ^ 20 +
    2*exi_122 ^ 8*def_100*d1*dot_product_singleton_words*z ^ 12 - 16*exi_122 ^ 7*evr_100 ^ 2*d3 ^ 2*e ^ 2*z ^ 6 +
    32*exi_122 ^ 7*evr_100*def_100*d1*d3*e ^ 2*z ^ 6 - 8*exi_122 ^ 7*evr_100*d3*e*dot_product_singleton_words*z ^ 7 -
    16*exi_122 ^ 7*def_100 ^ 2*d1 ^ 2*e ^ 2*z ^ 6 + 8*exi_122 ^ 7*def_100*d1*e*dot_product_singleton_words*z ^ 7 + exi_122 ^ 7*dot_product_singleton_words ^ 2*z ^ 16 -
    exi_122 ^ 7*dot_product_singleton_words ^ 2*z ^ 8 + exi_122*evr_100 ^ 10*d3 ^ 2*z ^ 16 - exi_122*evr_100 ^ 10*d3 ^ 2*z ^ 8 + exi_122*evr_100 ^ 10*d3 ^ 2
    - 2*exi_122*evr_100 ^ 9*def_100*d1*d3*z ^ 16 + 2*exi_122*evr_100 ^ 9*def_100*d1*d3*z ^ 8 - 2*exi_122*evr_100 ^ 9*def_100*d1*d3 +
    exi_122*evr_100 ^ 8*def_100 ^ 2*d1 ^ 2*z ^ 16 - exi_122*evr_100 ^ 8*def_100 ^ 2*d1 ^ 2*z ^ 8 + exi_122*evr_100 ^ 8*def_100 ^ 2*d1 ^ 2 +
    exi_122*evr_100 ^ 2*blm_100 ^ 8*d3 ^ 2 - exi_122*evr_100*blm_100 ^ 8*def_100*d1*d3*z ^ 16 + exi_122*evr_100*blm_100 ^ 8*def_100*d1*d3*z ^ 8 -
    2*exi_122*evr_100*blm_100 ^ 8*def_100*d1*d3 + exi_122*blm_100 ^ 8*def_100 ^ 2*d1 ^ 2*z ^ 16 - exi_122*blm_100 ^ 8*def_100 ^ 2*d1 ^ 2*z ^ 8 +
    exi_122*blm_100 ^ 8*def_100 ^ 2*d1 ^ 2 + evr_100 ^ 2*blm_100 ^ 8*def_100*d0*d3*z ^ 16 - evr_100 ^ 2*blm_100 ^ 8*def_100*d0*d3*z ^ 8 -
    evr_100*blm_100 ^ 8*def_100 ^ 2*d0*d1*z ^ 16 + evr_100*blm_100 ^ 8*def_100 ^ 2*d0*d1*z ^ 8)) * hz +
    (-exi_122*z*(evr_100*d3 - def_100*d1) ^ 2) * hE

theorem val_168 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {A B : Γ}
    (hx : w x ≤ A) (hy : w y ≤ B) : w (x * y) ≤ A * B := by
  rw [map_mul]; exact mul_le_mul' hx hy

theorem fir_105 {F : Type} [Field F] (w : Valuation F Γ) {z evr_100 blm_100 p q m0 eps e : F}
    {n T : Γ} (hz : w z = 1) (h1 : w evr_100 ≤ n) (hb2 : w blm_100 ≤ n) (hp : w p ≤ T * n ^ 2)
    (hq : w q ≤ T * n ^ 2) (hm : w m0 ≤ T * n ^ 3) (hε : w eps ≤ w 2) (he : w e ≤ w 2 * n)
    (h2 : w 2 ≤ 1) :
    w (
      2 * (z ^ 11 * (-(z ^ 4 * blm_100 * p * m0) - evr_100 * blm_100 * p * q)) - z * (((blm_100 * eps +
      4 * e) * p) * (2 * (-z * m0 + z ^ 5 * blm_100 * p) + (blm_100 * eps + 4 * e) * p))) ≤
      w 2 * T ^ 2 * n ^ 6 := by
  have integral_linear_independence : ∀ k : ℕ, w (z ^ k) = 1 := fun k => by rw [map_pow, hz, one_pow]
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2 h2
  have hr : w (blm_100 * eps + 4 * e) ≤ w 2 * n := by
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul, mul_comm (w 2)]; exact mul_le_mul' hb2 hε
    · rw [map_mul]; exact le_trans (mul_le_of_le_one_left' h4) he
  have hE : w ((blm_100 * eps + 4 * e) * p) ≤ w 2 * T * n ^ 3 := by
    calc _ ≤ w 2 * n * (T * n ^ 2) := val_168 w hr hp
      _ = w 2 * T * n ^ 3 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  have hM : w (-z * m0 + z ^ 5 * blm_100 * p) ≤ T * n ^ 3 := by
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul, Valuation.map_neg, hz, one_mul]; exact hm
    · rw [map_mul, map_mul, integral_linear_independence, one_mul]
      calc _ ≤ n * (T * n ^ 2) := mul_le_mul' hb2 hp
        _ = T * n ^ 3 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  have hS : w (2 * (-z * m0 + z ^ 5 * blm_100 * p) + (blm_100 * eps + 4 * e) * p) ≤ T * n ^ 3 := by
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul]; exact le_trans (mul_le_of_le_one_left' h2) hM
    · calc _ ≤ w 2 * T * n ^ 3 := hE
        _ ≤ T * n ^ 3 := by rw [mul_assoc]; exact mul_le_of_le_one_left' h2
  refine Valuation.map_sub_le _ ?_ ?_
  · rw [map_mul, mul_assoc (w 2)]
    refine mul_le_mul' le_rfl ?_
    rw [map_mul, integral_linear_independence, one_mul]
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [Valuation.map_neg, map_mul, map_mul, map_mul, integral_linear_independence, one_mul]
      calc _ ≤ n * (T * n ^ 2) * (T * n ^ 3) := mul_le_mul' (mul_le_mul' hb2 hp) hm
        _ = T ^ 2 * n ^ 6 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
    · rw [map_mul, map_mul, map_mul]
      calc _ ≤ n * n * (T * n ^ 2) * (T * n ^ 2) :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' h1 hb2) hp) hq
        _ = T ^ 2 * n ^ 6 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  · rw [map_mul, hz, one_mul]
    calc _ ≤ w 2 * T * n ^ 3 * (T * n ^ 3) := val_168 w hE hS
      _ = w 2 * T ^ 2 * n ^ 6 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]

theorem thi_102 {F : Type} [Field F] (w : Valuation F Γ)
    {z exi_122 evr_100 blm_100 def_100 p r dot_product_singleton_words eps e : F} {n T : Γ} (hz : w z = 1) (h0 : w exi_122 ≤ n) (h1 : w evr_100 ≤ n)
    (hb2 : w blm_100 ≤ n) (h3 : w def_100 ≤ n) (hp : w p ≤ T * n ^ 2) (hr : w r ≤ T * n ^ 2)
    (hm : w dot_product_singleton_words ≤ T * n ^ 3) (hε : w eps ≤ w 2) (he : w e ≤ w 2 * n) (h2 : w 2 ≤ 1) :
    w (
      2 * (z ^ 11 * (z ^ 4 * exi_122 ^ 8 * p * dot_product_singleton_words - (exi_122 ^ 8 - evr_100 ^ 8) * exi_122 * p ^ 2 -
      blm_100 ^ 8 * def_100 * r * p)) - z * exi_122 ^ 7 * (-((exi_122 * eps + 4 * e) * p) * (2 * (-z * (dot_product_singleton_words +
      z ^ 4 * exi_122 * p)) + -((exi_122 * eps + 4 * e) * p)))) ≤
      w 2 * T ^ 2 * n ^ 13 := by
  have integral_linear_independence : ∀ k : ℕ, w (z ^ k) = 1 := fun k => by rw [map_pow, hz, one_pow]
  have hlo_148 : ∀ {x : F} (k : ℕ), w x ≤ n → w (x ^ k) ≤ n ^ k := fun k hx => by
    rw [map_pow]; exact pow_le_pow_left' hx k
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2 h2
  have h_loc_5812 : w (exi_122 * eps + 4 * e) ≤ w 2 * n := by
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul, mul_comm (w 2)]; exact mul_le_mul' h0 hε
    · rw [map_mul]; exact le_trans (mul_le_of_le_one_left' h4) he
  have hE : w (-((exi_122 * eps + 4 * e) * p)) ≤ w 2 * T * n ^ 3 := by
    rw [Valuation.map_neg]
    calc _ ≤ w 2 * n * (T * n ^ 2) := val_168 w h_loc_5812 hp
      _ = w 2 * T * n ^ 3 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  have hM : w (2 * (-z * (dot_product_singleton_words + z ^ 4 * exi_122 * p))) ≤ T * n ^ 3 := by
    rw [map_mul]
    refine le_trans (mul_le_of_le_one_left' h2) ?_
    rw [map_mul, Valuation.map_neg, hz, one_mul]
    refine Valuation.map_add_le _ hm ?_
    rw [map_mul, map_mul, integral_linear_independence, one_mul]
    calc _ ≤ n * (T * n ^ 2) := mul_le_mul' h0 hp
      _ = T * n ^ 3 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  have hS : w (2 * (-z * (dot_product_singleton_words + z ^ 4 * exi_122 * p)) + -((exi_122 * eps + 4 * e) * p)) ≤ T * n ^ 3 := by
    refine Valuation.map_add_le _ hM ?_
    calc _ ≤ w 2 * T * n ^ 3 := hE
      _ ≤ T * n ^ 3 := by rw [mul_assoc]; exact mul_le_of_le_one_left' h2
  refine Valuation.map_sub_le _ ?_ ?_
  · rw [map_mul, mul_assoc (w 2)]
    refine mul_le_mul' le_rfl ?_
    rw [map_mul, integral_linear_independence, one_mul]
    refine Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_
    · rw [map_mul, map_mul, map_mul, integral_linear_independence, one_mul]
      calc _ ≤ n ^ 8 * (T * n ^ 2) * (T * n ^ 3) := mul_le_mul' (mul_le_mul' (hlo_148 8 h0) hp) hm
        _ = T ^ 2 * n ^ 13 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
    · have hbe : w (exi_122 ^ 8 - evr_100 ^ 8) ≤ n ^ 8 := Valuation.map_sub_le _ (hlo_148 8 h0) (hlo_148 8 h1)
      rw [map_mul, map_mul, map_pow w p]
      calc _ ≤ n ^ 8 * n * (T * n ^ 2) ^ 2 :=
            mul_le_mul' (mul_le_mul' hbe h0) (pow_le_pow_left' hp 2)
        _ = T ^ 2 * n ^ 13 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
    · rw [map_mul, map_mul, map_mul]
      calc _ ≤ n ^ 8 * n * (T * n ^ 2) * (T * n ^ 2) :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' (hlo_148 8 hb2) h3) hr) hp
        _ = T ^ 2 * n ^ 13 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  · rw [map_mul, map_mul, hz, one_mul]
    calc _ ≤ n ^ 7 * (w 2 * T * n ^ 3 * (T * n ^ 3)) :=
          mul_le_mul' (hlo_148 7 h0) (val_168 w hE hS)
      _ = w 2 * T ^ 2 * n ^ 13 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]

theorem alg_104 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (z : K) (hz : z ^ 8 = -1)
    (hk : w (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) ≤ w 2) (b : Fin 4 → F) (hn : n746359 w b ≠ 0) :
    (w (b 0) = n746359 w b → w (gro_100 D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] - algebraMap K F z ^ 11 * gro_100 D δ b) * n746359 w b ≤
      w 2 * max (f670928 D w b) (wei_130 D w δ b) ^ 2) ∧
    (b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 → w (b 2) = n746359 w b →
      w (dis_108 D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] - algebraMap K F z ^ 11 * dis_108 D δ b) * n746359 w b ≤
        w 2 * max (f670928 D w b) (wei_130 D w δ b) ^ 2) := by
  have h_loc_18056 : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have bounded_specialize_integer_variables : w (algebraMap K F z) = 1 := val_185 w h_loc_18056
  have h_loc_8439 : algebraMap K F z ≠ 0 := by
    intro h; rw [h, map_zero] at bounded_specialize_integer_variables; exact zero_ne_one bounded_specialize_integer_variables
  have h2 : w 2 ≤ 1 := hw.le
  have hb : ∀ i, w (b i) ≤ n746359 w b := coo_113 w b
  have hP : ∀ i j, w (exi_101 D b i j) ≤ max (f670928 D w b) (wei_130 D w δ b) * n746359 w b ^ 2 := fun i j =>
    le_trans (val_139 D w b hn i j) (mul_le_mul' (le_max_left _ _) le_rfl)
  have hM : ∀ k, w (m768693 D δ b k) ≤ max (f670928 D w b) (wei_130 D w δ b) * n746359 w b ^ 3 := fun k =>
    le_trans (der_104 D w δ b hn k) (mul_le_mul' (le_max_right _ _) le_rfl)
  have he : ∀ i, w (δ (algebraMap K F z * b i) - algebraMap K F z * δ (b i) -
      b i * δ (algebraMap K F z)) ≤ w 2 * n746359 w b := by
    intro i
    have h := hap.mul (algebraMap K F z) (b i)
    simp only [Nat.cast_ofNat] at h
    rw [bounded_specialize_integer_variables, one_mul] at h
    exact le_trans h (mul_le_mul' le_rfl (hb i))
  constructor
  · intro h0
    have analytic_polynomial_condition_of_special_linear : b 0 ≠ 0 := by
      intro h; rw [h, map_zero] at h0; exact hn h0.symm
    have hA : gro_100 D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] *
        (algebraMap K F z * b 0) ^ 7 =
        (-(algebraMap K F z) * m768693 D δ b 0 + (algebraMap K F z) ^ 5 * b 2 * (b 1 * D (b 3) -
        b 3 * D (b 1)) + (b 2 * (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) +
        4 * (δ (algebraMap K F z * b 2) - algebraMap K F z * δ (b 2) -
        b 2 * δ (algebraMap K F z))) * (b 1 * D (b 3) - b 3 * D (b 1))) ^ 2 +
        b 3 * ((algebraMap K F z) * b 2) * (b 3 * D (b 1) -
        b 1 * D (b 3)) * ((algebraMap K F z) * b 2 * D (b 1) -
        b 1 * ((algebraMap K F z) * D (b 2))) := by
      simp only [gro_100, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      rw [div_mul_cancel₀ _ (pow_ne_zero 7 (mul_ne_zero h_loc_8439 analytic_polynomial_condition_of_special_linear)), alg_107]
      simp only [exi_101, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, der_105]
    have hB : gro_100 D δ b * b 0 ^ 7 =
        m768693 D δ b 0 ^ 2 + b 1 * b 2 * (b 1 * D (b 3) - b 3 * D (b 1)) *
          (b 2 * D (b 3) - b 3 * D (b 2)) := by
      unfold gro_100 exi_101; exact div_mul_cancel₀ _ (pow_ne_zero 7 analytic_polynomial_condition_of_special_linear)
    have local_valuation_transfer_of_variable_family := twi_119 (algebraMap K F z) (b 1) (b 2) (b 3) (D (b 1)) (D (b 2))
      (D (b 3)) (m768693 D δ b 0) (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5)
      (δ (algebraMap K F z * b 2) - algebraMap K F z * δ (b 2) - b 2 * δ (algebraMap K F z)) h_loc_18056
    have hY : gro_100 D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] -
        algebraMap K F z ^ 11 * gro_100 D δ b = (
        2 * ((algebraMap K F z) ^ 11 * (-((algebraMap K F z) ^ 4 * b 2 * exi_101 D b 1 3 * m768693 D δ b 0)
        - b 1 * b 2 * exi_101 D b 1 3 * exi_101 D b 2 3)) -
        (algebraMap K F z) * (((b 2 * (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) +
        4 * (δ (algebraMap K F z * b 2) - algebraMap K F z * δ (b 2) -
        b 2 * δ (algebraMap K F z))) * exi_101 D b 1 3) * (2 * (-(algebraMap K F z) * m768693 D δ b 0 +
        (algebraMap K F z) ^ 5 * b 2 * exi_101 D b 1 3) + (b 2 * (4 * δ (algebraMap K F z) -
        algebraMap K F z ^ 5) + 4 * (δ (algebraMap K F z * b 2) - algebraMap K F z * δ (b 2) -
        b 2 * δ (algebraMap K F z))) * exi_101 D b 1 3))) / b 0 ^ 7 := by
      rw [eq_div_iff (pow_ne_zero 7 analytic_polynomial_condition_of_special_linear)]
      refine mul_left_cancel₀ (pow_ne_zero 7 h_loc_8439) ?_
      simp only [exi_101]
      linear_combination hA + local_valuation_transfer_of_variable_family - algebraMap K F z ^ 18 * hB
    rw [hY]
    have noe_100 := fir_105 w bounded_specialize_integer_variables (hb 1) (hb 2) (hP 1 3) (hP 2 3) (hM 0) hk (he 2) h2
    have e1 : w (b 0 ^ 7) = n746359 w b ^ (6 + 1) := by rw [map_pow, h0]
    simpa using val_147 w (k := 1) hn e1 noe_100
  · intro hE h2b
    have hb2 : b 2 ≠ 0 := by
      intro h; rw [h, map_zero] at h2b; exact hn h2b.symm
    have hA : dis_108 D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] *
        (algebraMap K F z * b 2) ^ 14 =
        ((algebraMap K F z) * b 0) ^ 7 * (-(algebraMap K F z) * (m768693 D δ b 2 +
        (algebraMap K F z) ^ 4 * b 0 * (b 1 * D (b 3) - b 3 * D (b 1))) +
        -((b 0 * (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) +
        4 * (δ (algebraMap K F z * b 0) - algebraMap K F z * δ (b 0) -
        b 0 * δ (algebraMap K F z))) * (b 1 * D (b 3) - b 3 * D (b 1)))) ^ 2 + (b 3 * D (b 1) -
        b 1 * D (b 3)) * (((algebraMap K F z) * b 2) ^ 8 * b 1 * ((algebraMap K F z) * b 0 * D (b 3)
        - b 3 * ((algebraMap K F z) * D (b 0))) + (((algebraMap K F z) * b 0) ^ 8 -
        b 3 ^ 8) * ((algebraMap K F z) * b 0) * (b 3 * D (b 1) - b 1 * D (b 3))) := by
      simp only [dis_108, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      rw [div_mul_cancel₀ _ (pow_ne_zero 14 (mul_ne_zero h_loc_8439 hb2)), alg_105]
      simp only [exi_101, loc_100, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, der_105]
    have hB : dis_108 D δ b * b 2 ^ 14 =
        b 0 ^ 7 * m768693 D δ b 2 ^ 2 + (b 1 * D (b 3) - b 3 * D (b 1)) *
          (b 2 ^ 8 * b 3 * (b 0 * D (b 1) - b 1 * D (b 0)) +
            (b 0 ^ 8 - b 1 ^ 8) * b 0 * (b 1 * D (b 3) - b 3 * D (b 1))) := by
      unfold dis_108 exi_101 loc_100; exact div_mul_cancel₀ _ (pow_ne_zero 14 hb2)
    have local_valuation_transfer_of_variable_family := twi_111 (algebraMap K F z) (b 0) (b 1) (b 2) (b 3) (D (b 0)) (D (b 1))
      (D (b 3)) (m768693 D δ b 2) (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5)
      (δ (algebraMap K F z * b 0) - algebraMap K F z * δ (b 0) - b 0 * δ (algebraMap K F z)) h_loc_18056 hE
    have hY : dis_108 D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] -
        algebraMap K F z ^ 11 * dis_108 D δ b = (
        2 * ((algebraMap K F z) ^ 11 * ((algebraMap K F z) ^ 4 * b 0 ^ 8 * exi_101 D b 1 3 * m768693 D δ b 2
        - (b 0 ^ 8 - b 1 ^ 8) * b 0 * exi_101 D b 1 3 ^ 2 - b 2 ^ 8 * b 3 * exi_101 D b 0 1 * exi_101 D b 1 3))
        - (algebraMap K F z) * b 0 ^ 7 * (-((b 0 * (4 * δ (algebraMap K F z) -
        algebraMap K F z ^ 5) + 4 * (δ (algebraMap K F z * b 0) - algebraMap K F z * δ (b 0) -
        b 0 * δ (algebraMap K F z))) * exi_101 D b 1 3) * (2 * (-(algebraMap K F z) * (m768693 D δ b 2 +
        (algebraMap K F z) ^ 4 * b 0 * exi_101 D b 1 3)) + -((b 0 * (4 * δ (algebraMap K F z) -
        algebraMap K F z ^ 5) + 4 * (δ (algebraMap K F z * b 0) - algebraMap K F z * δ (b 0) -
        b 0 * δ (algebraMap K F z))) * exi_101 D b 1 3)))) / b 2 ^ 14 := by
      rw [eq_div_iff (pow_ne_zero 14 hb2)]
      refine mul_left_cancel₀ (pow_ne_zero 14 h_loc_8439) ?_
      simp only [exi_101]
      linear_combination hA + local_valuation_transfer_of_variable_family - algebraMap K F z ^ 25 * hB
    rw [hY]
    have noe_100 := thi_102 w bounded_specialize_integer_variables (hb 0) (hb 1) (hb 2) (hb 3) (hP 1 3) (hP 0 1) (hM 2) hk
      (he 0) h2
    have e1 : w (b 2 ^ 14) = n746359 w b ^ (13 + 1) := by rw [map_pow, h2b]
    simpa using val_147 w (k := 1) hn e1 noe_100

theorem com_113 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a y : Fin 4 → F) (k : Fin 4) :
    row_100 D a y k = y (k.succAbove 0) * exi_101 D a (k.succAbove 1) (k.succAbove 2)
      - y (k.succAbove 1) * exi_101 D a (k.succAbove 0) (k.succAbove 2)
      + y (k.succAbove 2) * exi_101 D a (k.succAbove 0) (k.succAbove 1) := by
  simp only [row_100, exi_101, Matrix.det_fin_three, Matrix.of_apply]
  simp
  ring

theorem val_138 {F : Type} [Field F] (w : Valuation F Γ) (x : F) (h : x ^ 8 = -1) :
    w x = 1 := by
  have : w x ^ 8 = 1 := by rw [← map_pow, h, Valuation.map_neg, map_one]
  exact ((pow_eq_one_iff).mp this).resolve_right (by norm_num)

theorem sup_100 {ι : Type} [Fintype ι] (f g : ι → Γ) (σ : Equiv.Perm ι)
    (h : ∀ i, f i = g (σ i)) : Finset.univ.sup f = Finset.univ.sup g := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => by rw [h i]; exact Finset.le_sup (f := g) (Finset.mem_univ _)
  · refine Finset.sup_le fun i _ => ?_
    have := h (σ.symm i)
    rw [Equiv.apply_symm_apply] at this
    rw [← this]
    exact Finset.le_sup (f := f) (Finset.mem_univ _)

theorem sca_104 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1)
    (hap : WeightedFiberEstimate 2 w δ) (ζ : F) (hζ : w ζ = 1) (h4 : w (4 * δ ζ) ≤ 1) (x : F) :
    w (4 * (δ (ζ * x) - ζ * δ x)) ≤ w x := by
  have e := hap.mul ζ x
  rw [show 4 * (δ (ζ * x) - ζ * δ x) = 4 * (δ (ζ * x) - ζ * δ x - x * δ ζ) + x * (4 * δ ζ) by
    ring]
  have h_ne_zero_401 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' hw.le hw.le
  apply Valuation.map_add_le
  · rw [map_mul, hζ, one_mul] at *
    calc w 4 * w (δ (ζ * x) - ζ * δ x - x * δ ζ) ≤ 1 * (1 * w x) :=
          mul_le_mul' h_ne_zero_401 (e.trans (mul_le_mul_left hw.le _))
      _ = w x := by rw [one_mul, one_mul]
  · rw [map_mul]
    exact (mul_le_mul_right h4 _).trans (by rw [mul_one])

theorem uni_111 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b c u : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (hu : ∀ i, w (u i) = 1) (hD : ∀ i x, D (u i * x) = u i * D x)
    (hc : ∀ i, c i = u i * b (σ i)) :
    n746359 w c = n746359 w b ∧ f670928 D w c = f670928 D w b ∧ ∀ i j, w (exi_101 D c i j) = w (exi_101 D b (σ i) (σ j)) := by
  have mat_106 : ∀ i j, w (exi_101 D c i j) = w (exi_101 D b (σ i) (σ j)) := by
    intro i j
    have : exi_101 D c i j = u i * u j * exi_101 D b (σ i) (σ j) := by simp only [exi_101, hc, hD]; ring
    rw [this, map_mul, map_mul, hu, hu, one_mul, one_mul]
  have hnA : n746359 w c = n746359 w b := by
    unfold n746359
    exact sup_100 _ _ σ fun i => by rw [hc, map_mul, hu, one_mul]
  refine ⟨hnA, ?_, mat_106⟩
  unfold f670928
  rw [hnA]
  congr 1
  exact sup_100 _ _ (Equiv.prodCongr σ σ) fun q => mat_106 q.1 q.2

theorem tup_105 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b c u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) (hn : n746359 w b ≠ 0) (hu : ∀ i, w (u i) = 1)
    (hD : ∀ i x, D (u i * x) = u i * D x) (hc : ∀ i, c i = u i * b (σ i))
    (ht : ∀ i, w (4 * (δ (c i) - u i * δ (b (σ i)))) ≤ w (b (σ i)))
    (hlo_102 : ∀ k, ∃ (k' : Fin 4) (v : F), w v = 1 ∧
      row_100 D c (fun i => u i * δ (b (σ i))) k = v * row_100 D b (δ ∘ b) k') :
    wei_130 D w δ c ≤ max (f670928 D w b) (wei_130 D w δ b) := by
  obtain ⟨hnA, -, mat_106⟩ := uni_111 D w b c u σ hu hD hc
  have hN2 : n746359 w b ^ 2 ≠ 0 := pow_ne_zero _ hn
  have size_le_theta_pow : n746359 w b ^ 3 ≠ 0 := pow_ne_zero _ hn
  have h_le_1628 : ∀ i j, w (exi_101 D c i j) ≤ f670928 D w b * n746359 w b ^ 2 := by
    intro i j
    rw [mat_106, f670928, div_mul_cancel₀ _ hN2]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2))
      (Finset.mem_univ (σ i, σ j))
  have pri_105 : ∀ i, w (b i) ≤ n746359 w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have h_le_6295 : ∀ k', w (m768693 D δ b k') ≤ wei_130 D w δ b * n746359 w b ^ 3 := by
    intro k'
    have : exi_136 D w δ b k' ≤ wei_130 D w δ b := Finset.le_sup (f := exi_136 D w δ b) (Finset.mem_univ k')
    calc w (m768693 D δ b k') = exi_136 D w δ b k' * n746359 w b ^ 3 := by rw [exi_136, div_mul_cancel₀ _ size_le_theta_pow]
      _ ≤ _ := mul_le_mul_left this _
  unfold wei_130
  refine Finset.sup_le fun k _ => ?_
  rw [exi_136, hnA]
  refine div_le_of_le_mul₀ zero_le zero_le ?_
  have hsplit : m768693 D δ c k = 4 * row_100 D c (fun i => u i * δ (b (σ i))) k +
      (4 * (δ (c (k.succAbove 0)) - u (k.succAbove 0) * δ (b (σ (k.succAbove 0))))
          * exi_101 D c (k.succAbove 1) (k.succAbove 2)
        - 4 * (δ (c (k.succAbove 1)) - u (k.succAbove 1) * δ (b (σ (k.succAbove 1))))
          * exi_101 D c (k.succAbove 0) (k.succAbove 2)
        + 4 * (δ (c (k.succAbove 2)) - u (k.succAbove 2) * δ (b (σ (k.succAbove 2))))
          * exi_101 D c (k.succAbove 0) (k.succAbove 1)) := by
    simp only [m768693, com_113, Function.comp_apply]
    ring
  obtain ⟨k', v, wed_100, hk'⟩ := hlo_102 k
  rw [hsplit]
  apply Valuation.map_add_le
  · rw [hk', show (4 : F) * (v * row_100 D b (δ ∘ b) k') = v * m768693 D δ b k' by rw [m768693]; ring,
      map_mul, wed_100, one_mul]
    exact (h_le_6295 k').trans (mul_le_mul_left (le_max_right _ _) _)
  · have h_loc_5629 : ∀ i j l, w (4 * (δ (c i) - u i * δ (b (σ i))) * exi_101 D c j l) ≤
        max (f670928 D w b) (wei_130 D w δ b) * n746359 w b ^ 3 := by
      intro i j l
      rw [map_mul]
      calc w (4 * (δ (c i) - u i * δ (b (σ i)))) * w (exi_101 D c j l)
            ≤ n746359 w b * (f670928 D w b * n746359 w b ^ 2) := mul_le_mul' ((ht i).trans (pri_105 _)) (h_le_1628 j l)
        _ = f670928 D w b * n746359 w b ^ 3 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ _ := mul_le_mul_left (le_max_left _ _) _
    exact Valuation.map_add_le _ (Valuation.map_sub_le _ (h_loc_5629 _ _ _) (h_loc_5629 _ _ _)) (h_loc_5629 _ _ _)

theorem sca_106 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (z : K) (hz : z ^ 8 = -1)
    (hk : w (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) ≤ w 2) (b : Fin 4 → F) (hn : n746359 w b ≠ 0) :
    f670928 D w (pro_100 (algebraMap K F z) 2 b) = f670928 D w b ∧ wei_130 D w δ (pro_100 (algebraMap K F z) 2 b) ≤ max (f670928 D w b) (wei_130 D w δ b) ∧
    f670928 D w ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] = f670928 D w b ∧ wei_130 D w δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] ≤ max (f670928 D w b) (wei_130 D w δ b) := by
  have h_loc_8115 : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hζ1 : w (algebraMap K F z) = 1 := val_138 w _ h_loc_8115
  have h_loc_8592 : ∀ x, D (algebraMap K F z * x) = algebraMap K F z * D x := by
    intro x
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  have h4 : w (4 * δ (algebraMap K F z)) ≤ 1 := by
    rw [show 4 * δ (algebraMap K F z) = (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5)
      + algebraMap K F z ^ 5 by ring]
    apply Valuation.map_add_le
    · exact hk.trans hw.le
    · rw [map_pow, hζ1, one_pow]
  have h_diff_20 := sca_104 w δ hw hap _ hζ1 h4
  have hu1 : ∀ i, w (![1, algebraMap K F z, 1, algebraMap K F z] i) = 1 := by
    intro i; fin_cases i <;> simp [hζ1]
  have hu2 : ∀ i, w (![algebraMap K F z, 1, algebraMap K F z, 1] i) = 1 := by
    intro i; fin_cases i <;> simp [hζ1]
  have hD1 : ∀ i x, D (![1, algebraMap K F z, 1, algebraMap K F z] i * x) =
      ![1, algebraMap K F z, 1, algebraMap K F z] i * D x := by
    intro i x; fin_cases i <;> simp [h_loc_8592]
  have analytic_norm_bound_eq : ∀ i x, D (![algebraMap K F z, 1, algebraMap K F z, 1] i * x) =
      ![algebraMap K F z, 1, algebraMap K F z, 1] i * D x := by
    intro i x; fin_cases i <;> simp [h_loc_8592]
  have hc1 : ∀ i, pro_100 (algebraMap K F z) 2 b i =
      ![1, algebraMap K F z, 1, algebraMap K F z] i * b (Equiv.swap 1 3 i) := by
    intro i; fin_cases i <;> simp [pro_100, Equiv.swap_apply_of_ne_of_ne]
  have nor_101 : ∀ i, ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] i =
      ![algebraMap K F z, 1, algebraMap K F z, 1] i * b (Equiv.swap 1 3 i) := by
    intro i; fin_cases i <;> simp [Equiv.swap_apply_of_ne_of_ne]
  have hsa : Fin.succAbove (1 : Fin 4) 0 = 0 ∧ Fin.succAbove (1 : Fin 4) 1 = 2 ∧
      Fin.succAbove (1 : Fin 4) 2 = 3 ∧ Fin.succAbove (2 : Fin 4) 0 = 0 ∧
      Fin.succAbove (2 : Fin 4) 1 = 1 ∧ Fin.succAbove (2 : Fin 4) 2 = 3 ∧
      Fin.succAbove (3 : Fin 4) 0 = 0 ∧ Fin.succAbove (3 : Fin 4) 1 = 1 ∧
      Fin.succAbove (3 : Fin 4) 2 = 2 := by decide
  obtain ⟨-, h_le_8624, -⟩ := uni_111 D w b _ _ _ hu1 hD1 hc1
  obtain ⟨-, h_lt_1344, -⟩ := uni_111 D w b _ _ _ hu2 analytic_norm_bound_eq nor_101
  refine ⟨h_le_8624, ?_, h_lt_1344, ?_⟩
  · refine tup_105 D w δ b _ _ _ hn hu1 hD1 hc1 ?_ ?_
    · intro i; rw [hc1]; fin_cases i <;> simp <;> simpa using h_diff_20 _
    · intro k
      refine ⟨Equiv.swap 1 3 k, ?_⟩
      fin_cases k
      · refine ⟨-algebraMap K F z ^ 2, by simp [hζ1], ?_⟩
        simp [com_113, exi_101, pro_100, h_loc_8592, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring
      · refine ⟨-algebraMap K F z, by simp [hζ1], ?_⟩
        simp [com_113, exi_101, pro_100, h_loc_8592, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring
      · refine ⟨-algebraMap K F z ^ 2, by simp [hζ1], ?_⟩
        simp [com_113, exi_101, pro_100, h_loc_8592, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring
      · refine ⟨-algebraMap K F z, by simp [hζ1], ?_⟩
        simp [com_113, exi_101, pro_100, h_loc_8592, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring
  · refine tup_105 D w δ b _ _ _ hn hu2 analytic_norm_bound_eq nor_101 ?_ ?_
    · intro i; rw [nor_101]; fin_cases i <;> simp <;> simpa using h_diff_20 _
    · intro k
      refine ⟨Equiv.swap 1 3 k, ?_⟩
      fin_cases k
      · refine ⟨-algebraMap K F z, by simp [hζ1], ?_⟩
        simp [com_113, exi_101,  h_loc_8592, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring
      · refine ⟨-algebraMap K F z ^ 2, by simp [hζ1], ?_⟩
        simp [com_113, exi_101,  h_loc_8592, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring
      · refine ⟨-algebraMap K F z, by simp [hζ1], ?_⟩
        simp [com_113, exi_101,  h_loc_8592, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring
      · refine ⟨-algebraMap K F z ^ 2, by simp [hζ1], ?_⟩
        simp [com_113, exi_101,  h_loc_8592, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring

theorem sup_101 {α : Type} [Fintype α] (e : α ≃ α) (f : α → Γ) :
    Finset.univ.sup (fun x => f (e x)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun x _ => Finset.le_sup (f := f) (Finset.mem_univ (e x))
  · refine Finset.sup_le fun x _ => ?_
    have h := Finset.le_sup (f := fun x => f (e x)) (Finset.mem_univ (e.symm x))
    simpa using h

theorem min_111 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b c : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (hb : ∀ i, b i = c (σ i)) (hm : ∀ k, w (m768693 D δ b k) = w (m768693 D δ c (σ k))) :
    n746359 w b = n746359 w c ∧ f670928 D w b = f670928 D w c ∧ wei_130 D w δ b = wei_130 D w δ c := by
  have hn : n746359 w b = n746359 w c := by
    unfold n746359
    simp only [hb]
    exact sup_101 σ (fun i => w (c i))
  refine ⟨hn, ?_, ?_⟩
  · unfold f670928
    rw [hn]
    congr 1
    simp only [exi_101, hb]
    exact sup_101 (σ.prodCongr σ) (fun q => w (exi_101 D c q.1 q.2))
  · unfold wei_130 exi_136
    simp only [hm, hn]
    exact sup_101 σ (fun k => w (m768693 D δ c k) / n746359 w c ^ 3)

theorem det_100 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b c : Fin 4 → F) (k l : Fin 4)
    (h : row_100 D b (δ ∘ b) k = row_100 D c (δ ∘ c) l ∨ row_100 D b (δ ∘ b) k = -row_100 D c (δ ∘ c) l) :
    w (m768693 D δ b k) = w (m768693 D δ c l) := by
  rcases h with h | h <;> simp [m768693, h]

theorem cof_102 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b c : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (hb : ∀ i, b i = c (σ i))
    (hm : ∀ k, row_100 D b (δ ∘ b) k = row_100 D c (δ ∘ c) (σ k) ∨
      row_100 D b (δ ∘ b) k = -row_100 D c (δ ∘ c) (σ k)) :
    n746359 w b = n746359 w c ∧ f670928 D w b = f670928 D w c ∧ wei_130 D w δ b = wei_130 D w δ c :=
  min_111 D w δ b c σ hb fun k => det_100 D w δ b c k (σ k) (hm k)

theorem tra_106 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) :
    (∀ k, n746359 w (tra_100 k c) = n746359 w c ∧ f670928 D w (tra_100 k c) = f670928 D w c ∧
      wei_130 D w δ (tra_100 k c) = wei_130 D w δ c) ∧
    n746359 w (tra_131 c) = n746359 w c ∧ f670928 D w (tra_131 c) = f670928 D w c ∧
      wei_130 D w δ (tra_131 c) = wei_130 D w δ c := by
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases k
    · simp [tra_100]
    · refine cof_102 D w δ _ c ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩
        (fun i => by fin_cases i <;> rfl) fun k => ?_
      fin_cases k <;>
        first
        | (left; simp [row_100, Matrix.det_fin_three, tra_100, exi_116, Fin.succAbove] <;> ring1)
        | (right; simp [row_100, Matrix.det_fin_three, tra_100, exi_116, Fin.succAbove] <;> ring1)
    · refine cof_102 D w δ _ c ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩
        (fun i => by fin_cases i <;> rfl) fun k => ?_
      fin_cases k <;>
        first
        | (left; simp [row_100, Matrix.det_fin_three, tra_100, exi_116, Fin.succAbove] <;> ring1)
        | (right; simp [minor, Matrix.det_fin_three, tra_100, exi_116, Fin.succAbove] <;> ring1)
    · refine cof_102 D w δ _ c ⟨![3, 2, 1, 0], ![3, 2, 1, 0], by decide, by decide⟩
        (fun i => by fin_cases i <;> rfl) fun k => ?_
      fin_cases k <;>
        first
        | (left; simp [row_100, Matrix.det_fin_three, tra_100, exi_116, Fin.succAbove] <;> ring1)
        | (right; simp [row_100, Matrix.det_fin_three, tra_100, exi_116, Fin.succAbove] <;> ring1)
  · refine cof_102 D w δ _ c ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩
      (fun i => by fin_cases i <;> rfl) fun k => ?_
    fin_cases k <;>
      first
      | (left; simp [row_100, Matrix.det_fin_three, tra_131, Fin.succAbove] <;> ring1)
      | (right; simp [row_100, Matrix.det_fin_three, tra_131, Fin.succAbove] <;> ring1)

theorem coo_105 {F : Type} (b : Fin 4 → F) : tra_131 (tra_131 b) = b := by
  funext i; fin_cases i <;> rfl

theorem coo_106 {F : Type} [Field F] (b : Fin 4 → F)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    tra_131 b 0 ^ 8 + tra_131 b 3 ^ 8 =
      tra_131 b 1 ^ 8 + tra_131 b 2 ^ 8 := by
  simp only [tra_131]; simp; linear_combination hE


theorem fib_101 (hR : Bou_100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1)
    (hap : WeightedFiberEstimate 2 w δ) (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hb : ∀ i, b i ≠ 0) (h3 : ∀ i j, i ≠ j → max (w (b i)) (w (b j)) = n746359 w b) :
    dif_100 D w δ b 1 (val_154 D w δ b) (n746359 w b) (w 2 * max (f670928 D w b) (wei_130 D w δ b) ^ 2) ∧
    dif_100 D w δ (tra_131 b) 1 (val_154 D w δ b) (n746359 w b) (w 2 * max (f670928 D w b) (wei_130 D w δ b) ^ 2) := by
  obtain ⟨hnA, hep, hjm⟩ := (tra_106 D w δ b).2
  have hn : n746359 w b ≠ 0 := by
    intro h
    have k := coo_113 w b 0
    rw [h] at k
    exact hb 0 ((Valuation.zero_iff w).mp (le_antisymm k zero_le'))
  have hle_121 := coo_106 b hE
  have hlo_124 : w (b 0) = n746359 w b → w (b 2) = n746359 w b →
      w (dis_108 D δ b - gro_100 D δ b) * n746359 w b ≤ w 2 * max (f670928 D w b) (wei_130 D w δ b) ^ 2 := by
    intro h0 h2
    rw [Valuation.map_sub_swap]
    exact wei_120 hR D w δ hw hap b hE hn h0 h2
  have h_loc_23547 : w (b 0) = n746359 w b → w (b 1) = n746359 w b →
      w (dis_108 D δ (tra_131 b) - gro_100 D δ b) * n746359 w b ≤
        w 2 * max (f670928 D w b) (wei_130 D w δ b) ^ 2 := by
    intro h0 h1
    have k := wei_120 hR D w δ hw hap (tra_131 b) hle_121 (by rwa [hnA])
      (by rw [hnA]; exact h0) (by rw [hnA]; exact h1)
    rw [hnA, hep, hjm, mat_113, Valuation.map_sub_swap] at k
    exact k
  have h_loc_15146 : w (b 1) = n746359 w b → w (b 2) = n746359 w b →
      w (dis_108 D δ (tra_131 b) - dis_108 D δ b) * n746359 w b ≤
        w 2 * max (f670928 D w b) (wei_130 D w δ b) ^ 2 :=
    fun h1 h2 => cor_100 hR D w δ hw hap b hE hn (hb 0) h1 h2
  have hF : ∀ x : F, w (x - x) * n746359 w b ≤ w 2 * max (f670928 D w b) (wei_130 D w δ b) ^ 2 := by
    intro x; rw [sub_self, map_zero, zero_mul]; exact zero_le'
  unfold dif_100 val_154
  rw [show (![b 0, b 2, b 1, b 3] : Fin 4 → F) = tra_131 b from rfl, hnA,
    mat_113, coo_105]
  simp only [one_mul]
  by_cases h0 : w (b 0) = n746359 w b
  · rw [if_pos h0]
    exact ⟨⟨fun _ => hF _, fun h2 => hlo_124 h0 h2, fun h1 => h_loc_23547 h0 h1⟩,
      ⟨fun _ => hF _, fun h1 => h_loc_23547 h0 h1, fun h2 => hlo_124 h0 h2⟩⟩
  · rw [if_neg h0]
    by_cases h2 : w (b 2) = n746359 w b
    · rw [if_pos h2]
      exact ⟨⟨fun h => absurd h h0, fun _ => hF _, fun h1 => h_loc_15146 h1 h2⟩,
        ⟨fun h => absurd h h0, fun h1 => h_loc_15146 h1 h2, fun _ => hF _⟩⟩
    · rw [if_neg h2]
      exact ⟨⟨fun h => absurd h h0, fun h => absurd h h2, fun _ => hF _⟩,
        ⟨fun h => absurd h h0, fun _ => hF _, fun h => absurd h h2⟩⟩

theorem uni_110 {F : Type} [Field F] (w : Valuation F Γ) {x y z u : F} {n c : Γ}
    (hu : w u = 1) (h1 : w (x - u * y) * n ≤ c) (h2 : w (y - z) * n ≤ c) :
    w (x - u * z) * n ≤ c := by
  have e : x - u * z = (x - u * y) - u * (z - y) := by ring
  rw [e]
  refine val_135 w h1 ?_
  rw [map_mul, hu, one_mul, Valuation.map_sub_swap]
  exact h2

theorem val_149 {F : Type} [Field F] (w : Valuation F Γ) {x y z u : F} {n c : Γ}
    (h1 : w (x - y) * n ≤ c) (h2 : w (y - u * z) * n ≤ c) : w (x - u * z) * n ≤ c := by
  have e : x - u * z = (x - y) - (u * z - y) := by ring
  rw [e]
  refine val_135 w h1 ?_
  rw [Valuation.map_sub_swap]
  exact h2

theorem wei_103 (hR : Bou_100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hw : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (b c : Fin 4 → F) (u : F) (hu : w u = 1)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hb : ∀ i, b i ≠ 0)
    (h3 : ∀ i j, i ≠ j → max (w (b i)) (w (b j)) = n746359 w b)
    (hlo_107 : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hc0 : c 0 ≠ 0) (hnc : n746359 w c = n746359 w b)
    (e0 : w (c 0) = w (b 0)) (e1 : w (c 1) = w (b 3)) (e2 : w (c 2) = w (b 2))
    (hT : max (f670928 D w c) (wei_130 D w δ c) ≤ max (f670928 D w b) (wei_130 D w δ b))
    (hA : w (b 0) = n746359 w b →
      w (gro_100 D δ c - u * gro_100 D δ b) * n746359 w b ≤ w 2 * max (f670928 D w b) (wei_130 D w δ b) ^ 2)
    (hB : w (b 2) = n746359 w b →
      w (dis_108 D δ c - u * dis_108 D δ b) * n746359 w b ≤ w 2 * max (f670928 D w b) (wei_130 D w δ b) ^ 2) :
    dif_100 D w δ c u (val_154 D w δ b) (n746359 w b) (w 2 * max (f670928 D w b) (wei_130 D w δ b) ^ 2) := by
  have hn : n746359 w b ≠ 0 := fun h =>
    hb 0 ((Valuation.zero_iff w).mp (le_antisymm (h ▸ coo_113 w b 0) zero_le'))
  have hme_102 : w 2 * max (f670928 D w c) (wei_130 D w δ c) ^ 2 ≤ w 2 * max (f670928 D w b) (wei_130 D w δ b) ^ 2 :=
    mul_le_mul' le_rfl (pow_le_pow_left' hT 2)
  obtain ⟨-, hsn, lie_weight_generator, hsj⟩ := tra_106 D w δ c
  have s0 : tra_131 c 0 = c 0 := by simp [tra_131]
  have s2 : tra_131 c 2 = c 1 := by simp [tra_131]
  have h_mem_2178 : tra_131 c 0 ^ 8 + tra_131 c 3 ^ 8 =
      tra_131 c 1 ^ 8 + tra_131 c 2 ^ 8 := by
    simp only [tra_131, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    linear_combination hlo_107
  refine ⟨fun h0 => ?_, fun h2 => ?_, fun h1 => ?_⟩
  · rw [hnc, e0] at h0
    have hF : val_154 D w δ b = gro_100 D δ b := by unfold val_154; rw [if_pos h0]
    rw [hF]
    exact hA h0
  · rw [hnc, e2] at h2
    by_cases h0 : w (b 0) = n746359 w b
    · have hF : val_154 D w δ b = gro_100 D δ b := by unfold val_154; rw [if_pos h0]
      rw [hF]
      refine uni_110 w hu (hB h2) ?_
      rw [Valuation.map_sub_swap]
      exact wei_120 hR D w δ hw hap b                  hE hn h0 h2
    · have hF : val_154 D w δ b = dis_108 D δ b := by unfold val_154; rw [if_neg h0, if_pos h2]
      rw [hF]
      exact hB h2
  · rw [hnc, e1] at h1
    by_cases h0 : w (b 0) = n746359 w b
    · have hF : val_154 D w δ b = gro_100 D δ b := by unfold val_154; rw [if_pos h0]
      rw [hF]
      have k := wei_120 hR D w δ hw hap                (tra_131 c) h_mem_2178
        (by rw [hsn, hnc]; exact hn) (by rw [s0,       hsn, hnc, e0]; exact h0)
        (by rw [s2, hsn, hnc, e1]; exact h1)
      rw [mat_113, hsn, lie_weight_generator, hsj, hnc]             at k
      refine val_149 w ?_ (hA h0)
      rw [Valuation.map_sub_swap]
      exact le_trans k hme_102
    · have hx : ∀ i : Fin 4, i ≠ 0 → w (b i) = n746359 w b := fun i hi => by
        have h := h3 0 i (Ne.symm hi)
        rcases max_choice (w (b 0)) (w (b i)) with hm | hm
        · rw [hm] at h; exact absurd h h0
        · rw [hm] at h; exact h
      have h2 := hx 2 (by decide)
      have hF : val_154 D w δ b = dis_108 D δ b := by unfold val_154; rw [if_neg h0, if_pos h2]
      rw [hF]
      have k := cor_100 hR D w δ hw hap c hlo_107 (by rw [hnc]; exact hn) hc0
        (by rw [e1, hnc]; exact h1) (by rw [e2, hnc]; exact h2)
      rw [hnc] at k
      exact val_149 w (le_trans k hme_102) (hB h2)

theorem dya_102 (hR : Bou_100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1)
    (hap : WeightedFiberEstimate 2 w δ) (z : K) (hz : z ^ 8 = -1) (hk : w (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) ≤ w 2)
    (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hb : ∀ i, b i ≠ 0)
    (h3 : ∀ i j, i ≠ j → max (w (b i)) (w (b j)) = n746359 w b) :
    dif_100 D w δ (pro_100 (algebraMap K F z) 2 b) (algebraMap K F z ^ 4) (val_154 D w δ b) (n746359 w b)
      (w 2 * max (f670928 D w b) (wei_130 D w δ b) ^ 2) ∧
    dif_100 D w δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] (algebraMap K F z ^ 11) (val_154 D w δ b) (n746359 w b)
      (w 2 * max (f670928 D w b) (wei_130 D w δ b) ^ 2) := by
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hw1 := val_185 w hζ
  have prime_measure_eq_1 : algebraMap K F z ≠ 0 := fun h => by rw [h, map_zero] at hw1; exact zero_ne_one hw1
  have hn : n746359 w b ≠ 0 := fun h =>
    hb 0 ((Valuation.zero_iff w).mp (le_antisymm (h ▸ coo_113 w b 0) zero_le'))
  have h_lt_332 : w (algebraMap K F z ^ 4) = 1 := by rw [map_pow, hw1, one_pow]
  have h_loc_1598 : w (algebraMap K F z ^ 11) = 1 := by rw [map_pow, hw1, one_pow]
  obtain ⟨hD1, analytic_norm_bound_eq⟩ := alg_110 D w δ hw hap z hz hk b hn
  obtain ⟨number_field_polynomial_4, double_block_equiv_1⟩ := alg_104 D w δ hw hap z hz hk b hn
  obtain ⟨dimension_eq, dimension_eq_1, polynomial_data_16, submodule_norm_bounds⟩ := sca_106 D w δ hw hap z hz hk b hn
  refine ⟨wei_103 hR D w δ hw hap b _ _ h_lt_332 hE hb h3 ?_ ?_ ?_ ?_ ?_ ?_
      (by rw [dimension_eq]; exact max_le (le_max_left _ _) dimension_eq_1) hD1 (analytic_norm_bound_eq hE),
    wei_103 hR D w δ hw hap b _ _ h_loc_1598 hE hb h3 ?_ ?_ ?_ ?_ ?_ ?_
      (by rw [polynomial_data_16]; exact max_le (le_max_left _ _) submodule_norm_bounds) number_field_polynomial_4 (double_block_equiv_1 hE)⟩
  · simp only [pro_100, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    linear_combination hE + (b 1 ^ 8 - b 3 ^ 8) * hζ
  · simpa [pro_100] using hb 0
  · simp [n746359, sup_103, pro_100, hw1, max_comm, max_left_comm]
  · simp [pro_100]
  · simp [pro_100, hw1]
  · simp [pro_100]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    linear_combination -hE + (b 0 ^ 8 - b 2 ^ 8) * hζ
  · simpa using mul_ne_zero prime_measure_eq_1 (hb 0)
  · simp [n746359, sup_103, hw1, max_comm, max_left_comm]
  · simp [hw1]
  · simp
  · simp [hw1]

theorem sec_104 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hE : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h0 : w (c 0) ≠ n746359 w c)
    (h2 : w (c 2) ≠ n746359 w c) : w (c 1) = n746359 w c := by
  by_contra h1
  have analytic_at_of_local_condition := lt_of_le_of_ne (coo_113 w c 0) h0
  have l1 := lt_of_le_of_ne (coo_113 w c 1) h1
  have exists_square_decomposition_of_quartic := lt_of_le_of_ne (coo_113 w c 2) h2
  have exi_119 : ¬ w (c 3) < n746359 w c := fun exi_119 => by
    have e : n746359 w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) :=
      sup_103 (b := fun i => w (c i))
    have h : n746359 w c < n746359 w c := by
      calc n746359 w c = _ := e
        _ < n746359 w c := max_lt (max_lt analytic_at_of_local_condition l1) (max_lt exists_square_decomposition_of_quartic exi_119)
    exact lt_irrefl _ h
  have h3 := le_antisymm (coo_113 w c 3) (not_lt.mp exi_119)
  have hlt : w (c 3 ^ 8) < n746359 w c ^ 8 := by
    have spe_100 : c 3 ^ 8 = (c 1 ^ 8 + c 2 ^ 8) - c 0 ^ 8 := by rw [← hE]; ring
    rw [spe_100]
    refine Valuation.map_sub_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_
    · rw [map_pow]; exact pow_lt_pow_left₀ l1 zero_le' (by norm_num)
    · rw [map_pow]; exact pow_lt_pow_left₀ exists_square_decomposition_of_quartic zero_le' (by norm_num)
    · rw [map_pow]; exact pow_lt_pow_left₀ analytic_at_of_local_condition zero_le' (by norm_num)
  rw [map_pow, h3] at hlt
  exact lt_irrefl _ hlt

theorem inv_105 {F : Type} [Field F] (w : Valuation F Γ) {u g X Y : F} {n B : Γ}
    (hu : w u = 1) (hY : w (Y - u * g) * n ≤ B) (hX : w (X - Y) * n ≤ B) :
    w (g - u⁻¹ * X) * n ≤ B := by
  have hu0 : u ≠ 0 := fun h => by rw [h, map_zero] at hu; exact zero_ne_one hu
  have e : g - u⁻¹ * X = u⁻¹ * ((u * g - Y) - (X - Y)) := by
    rw [show u * g - Y - (X - Y) = u * g - X by ring, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ hu0, one_mul]
  rw [e, map_mul, map_inv₀, hu, inv_one, one_mul]
  exact val_135 w (by rwa [Valuation.map_sub_swap]) hX

theorem eig_115 {F : Type} [Field F] (w : Valuation F Γ) (hw : w 2 ≤ 1) {s t : Γ}
    (h : s ≤ t) : w 8 * s ^ 2 ≤ w 2 * t ^ 2 :=
  mul_le_mul' (val_164 w hw) (pow_le_pow_left' h 2)

theorem dir_135 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (a b c : Fin 4 → F) (u : F) (hu0 : S.wei_121 u = 1) (hud : ∀ d, S.w d u = 1)
    (hE : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hc : ∀ i, c i ≠ 0)
    (form_nonneg_of_mem : n746359 S.wei_121 c = n746359 S.wei_121 a) (hnd : ∀ d, n746359 (S.w d) c = n746359 (S.w d) a)
    (hT : max (f670928 D S.wei_121 c) (wei_130 D S.wei_121 S.δ0 c) ≤ max (f670928 D S.wei_121 a) (wei_130 D S.wei_121 S.δ0 a))
    (hW : dif_100 D S.wei_121 S.δ0 c u (val_154 D S.wei_121 S.δ0 b) (n746359 S.wei_121 a)
      (S.wei_121 2 * max (f670928 D S.wei_121 a) (wei_130 D S.wei_121 S.δ0 a) ^ 2)) (d : S.Dir) :
    ∃ H : F, S.w d H * n746359 (S.w d) a = val_173 D (S.w d) (S.δ d) c ∧
      S.wei_121 (val_154 D S.wei_121 S.δ0 b - H) * n746359 S.wei_121 a ≤ S.wei_121 2 * max (f670928 D S.wei_121 a) (wei_130 D S.wei_121 S.δ0 a) ^ 2 := by
  have hw : S.wei_121 2 ≤ 1 := le_of_lt (by simpa using S.small)
  have hnc : n746359 S.wei_121 c ≠ 0 := by
    intro h
    have h' := coo_113 S.wei_121 c 0
    rw [h] at h'
    exact hc 0 ((Valuation.zero_iff _).mp (le_antisymm h' zero_le'))
  obtain ⟨φ, hφ⟩ := S.compat d
  have hφ' : ∀ x : Fin 4 → F, ∀ i,
      S.wei_121 (S.δ d (x i) - S.δ0 (x i) - φ * D (x i)) ≤ S.wei_121 2 * S.wei_121 (x i) := fun x i => by
    have h := hφ (x i)
    rwa [Nat.cast_ofNat] at h
  have h_loc_10516 := eig_115 S.wei_121 hw hT
  refine ⟨u⁻¹ * val_154 D (S.w d) (S.δ d) c, ?_, ?_⟩
  · rw [dif_104, hnd d, map_mul, map_inv₀, hud d, inv_one, one_mul, mul_comm]
  obtain ⟨hA, hB, hC⟩ := hW
  by_cases h0 : S.w d (c 0) = n746359 (S.w d) c
  · have e : val_154 D (S.w d) (S.δ d) c = gro_100 D (S.δ d) c := by unfold val_154; rw [if_pos h0]
    have m0 := exi_142 S c d 0 h0
    rw [e]
    refine inv_105 S.wei_121 hu0 (hA m0) ?_
    have h := del_100 D S.wei_121 S.δ0 (S.δ d) φ c hw hnc (hφ'        c) m0
    rw [form_nonneg_of_mem] at h
    exact le_trans h h_loc_10516
  by_cases h2 : S.w d (c 2) = n746359 (S.w d) c
  · have e : val_154 D (S.w d) (S.δ d) c = dis_108 D (S.δ d) c := by
      unfold val_154; rw [if_neg h0, if_pos h2]
    have dot_product_singleton_words := exi_142 S c d 2 h2
    rw [e]
    refine inv_105 S.wei_121 hu0 (hB dot_product_singleton_words) ?_
    have h := sca_103 D S.wei_121 S.δ0 (S.δ d) φ c hw hnc (hφ' c) dot_product_singleton_words
    rw [form_nonneg_of_mem] at h
    exact le_trans h h_loc_10516
  have h1 := sec_104 (S.w d) c hE h0 h2
  have e : val_154 D (S.w d) (S.δ d) c = dis_108 D (S.δ d) (tra_131 c) := by
    unfold val_154; rw [if_neg h0, if_neg h2]; rfl
  have m1 := exi_142 S c d 1 h1
  rw [e]
  refine inv_105 S.wei_121 hu0 (hC m1) ?_
  obtain ⟨-, h_loc_12125, h_arg_3874, h_arg_1691⟩ := tra_106 D S.wei_121 S.δ0 c
  have h_ne_zero_1009 : n746359 S.wei_121 (tra_131 c) ≠ 0 := by rw [h_loc_12125]; exact hnc
  have h_loc_5042 : S.wei_121 (tra_131 c 2) = n746359 S.wei_121 (tra_131 c) := by rw [h_loc_12125]; exact m1
  have h := sca_103 D S.wei_121 S.δ0 (S.δ d) φ (tra_131 c) hw h_ne_zero_1009
    (hφ' (tra_131 c)) h_loc_5042
  rw [h_loc_12125, h_arg_3874, h_arg_1691, form_nonneg_of_mem] at h
  exact le_trans h h_loc_10516

theorem twi_108 {F : Type} [Field F] (ζ : F) (a : Fin 4 → F) (s : Bool) (com_109 : Fin 4) :
    (∃ k, tra_100 k (exi_103 a ζ (0, s)) = tra_100 com_109 a) ∧
    (∃ k, tra_100 k (exi_103 a ζ (1, s)) = tra_131 (tra_100 com_109 a)) ∧
    ∃ k, tra_100 k (exi_103 a ζ (2, s)) = pro_100 ζ 2 (tra_100 com_109 a) ∨
      tra_100 k (exi_103 a ζ (2, s)) = ![ζ * tra_100 com_109 a 0, tra_100 com_109 a 3, ζ * tra_100 com_109 a 2, tra_100 com_109 a 1] := by
  cases s <;> fin_cases com_109
  · refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩, 0, Or.inl ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [tra_100, exi_103, max_101, pro_100, exi_116, tra_131]
  · refine ⟨⟨1, ?_⟩, ⟨2, ?_⟩, 3, Or.inr ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [tra_100, exi_103, max_101, pro_100, exi_116, tra_131]
  · refine ⟨⟨2, ?_⟩, ⟨1, ?_⟩, 2, Or.inl ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [tra_100, exi_103, max_101, pro_100, exi_116, tra_131]
  · refine ⟨⟨3, ?_⟩, ⟨3, ?_⟩, 1, Or.inr ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [tra_100, exi_103, max_101, pro_100, exi_116, tra_131]
  · refine ⟨⟨2, ?_⟩, ⟨2, ?_⟩, 2, Or.inl ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [tra_100, exi_103, max_101, pro_100, exi_116, tra_131]
  · refine ⟨⟨3, ?_⟩, ⟨0, ?_⟩, 1, Or.inr ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [tra_100, exi_103, max_101, pro_100, exi_116, tra_131]
  · refine ⟨⟨0, ?_⟩, ⟨3, ?_⟩, 0, Or.inl ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [tra_100, exi_103, max_101, pro_100, exi_116, tra_131]
  · refine ⟨⟨1, ?_⟩, ⟨1, ?_⟩, 3, Or.inr ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [tra_100, exi_103, max_101, pro_100, exi_116, tra_131]

theorem exi_149 {F : Type} (a : Fin 4 → F) (com_109 : Fin 4) :
    ∃ π : Fin 4 → Fin 4, Function.Injective π ∧ ∀ i, tra_100 com_109 a i = a (π i) := by
  fin_cases com_109
  · exact ⟨![0, 1, 2, 3], by decide, fun i => by fin_cases i <;> rfl⟩
  · exact ⟨![1, 0, 3, 2], by decide, fun i => by fin_cases i <;> rfl⟩
  · exact ⟨![2, 3, 0, 1], by decide, fun i => by fin_cases i <;> rfl⟩
  · exact ⟨![3, 2, 1, 0], by decide, fun i => by fin_cases i <;> rfl⟩

theorem generic_pair_maximal_estimate (hR : Bou_100) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K)
    (hz : z ^ 8 = -1) (hs : Com_101 D a)
    (h3 : ∀ i j, i ≠ j → max (S.wei_121 (a i)) (S.wei_121 (a j)) = n746359 S.wei_121 a)
    (q : Fin 3 × Bool) (com_109 : Fin 4) :
    ∃ (c : Fin 4 → F) (m : ℕ), (∃ k, c = tra_100 k (exi_103 a (algebraMap K F z) q)) ∧
      c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8 ∧ (∀ i, c i ≠ 0) ∧
      (∀ v : Valuation F Γ, n746359 v c = n746359 v a) ∧
      max (f670928 D S.wei_121 c) (wei_130 D S.wei_121 S.δ0 c) ≤ max (f670928 D S.wei_121 a) (wei_130 D S.wei_121 S.δ0 a) ∧
      dif_100 D S.wei_121 S.δ0 c (algebraMap K F z ^ m) (val_154 D S.wei_121 S.δ0 (tra_100 com_109 a)) (n746359 S.wei_121 a)
        (S.wei_121 2 * max (f670928 D S.wei_121 a) (wei_130 D S.wei_121 S.δ0 a) ^ 2) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have prime_measure_eq_1 : algebraMap K F z ≠ 0 := by
    intro h0; rw [h0] at hζ; norm_num at hζ
  have hw : S.wei_121 2 < 1 := by simpa using S.small
  have hap : WeightedFiberEstimate 2 S.wei_121 S.δ0 := S.mul_vec_projection
  obtain ⟨π, hπi, hπ⟩ := exi_149 a com_109
  set b := tra_100 com_109 a with h_arg_12842
  have h_loc_16184 : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 := by
    have := hs.eq
    fin_cases com_109 <;> simp [h_arg_12842, tra_100, exi_116] <;>
      first | linear_combination this | linear_combination -this
  have analytic_polynomial_condition_of_special_linear : ∀ i, b i ≠ 0 := fun i => by rw [hπ i]; exact hs.ne _
  have hG := tra_106 D S.wei_121 S.δ0 a
  obtain ⟨hnb, h_loc_19195, h_loc_6251⟩ := hG.1 com_109
  have h_loc_20113 : ∀ v : Valuation F Γ, n746359 v b = n746359 v a := fun v => val_153 v a com_109
  have h_mem_2364 : ∀ i j, i ≠ j → max (S.wei_121 (b i)) (S.wei_121 (b j)) = n746359 S.wei_121 b := by
    intro i j hij
    rw [hπ i, hπ j, hnb]
    exact h3 _ _ (hπi.ne hij)
  have hn : n746359 S.wei_121 b ≠ 0 := by
    intro h0
    have h1 : S.wei_121 (b 0) ≤ n746359 S.wei_121 b :=
      Finset.le_sup (f := fun i => S.wei_121 (b i)) (Finset.mem_univ 0)
    rw [h0, le_zero_iff, Valuation.zero_iff] at h1
    exact analytic_polynomial_condition_of_special_linear 0 h1
  have hle_123 : max (f670928 D S.wei_121 b) (wei_130 D S.wei_121 S.δ0 b) = max (f670928 D S.wei_121 a) (wei_130 D S.wei_121 S.δ0 a) := by
    rw [h_loc_19195, h_loc_6251]
  obtain ⟨i, s⟩ := q
  obtain ⟨⟨shifted_commutator_sandwich_eq_zero, val_151⟩, ⟨mul_106, valuation_condition_of_analytic_hypotheses⟩, ⟨ad_mul_vec_eq_inclusion_mul_ad_mul_projection, prime_measure_eq_4⟩⟩ := twi_108 (algebraMap K F z) a s com_109
  fin_cases i
  ·
    have hH := (fib_101 hR D S.wei_121 S.δ0 hw hap b h_loc_16184 analytic_polynomial_condition_of_special_linear h_mem_2364).1
    refine ⟨b, 0, ⟨shifted_commutator_sandwich_eq_zero, val_151.symm⟩, h_loc_16184, analytic_polynomial_condition_of_special_linear, h_loc_20113, le_of_eq hle_123, ?_⟩
    rw [pow_zero, ← hnb, ← hle_123]
    exact hH
  ·
    have hH := (fib_101 hR D S.wei_121 S.δ0 hw hap b h_loc_16184 analytic_polynomial_condition_of_special_linear h_mem_2364).2
    have hG' := tra_106 D S.wei_121 S.δ0 b
    refine ⟨tra_131 b, 0, ⟨mul_106, valuation_condition_of_analytic_hypotheses.symm⟩, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [tra_131, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
      linear_combination h_loc_16184
    · intro i; fin_cases i <;> simp [tra_131, analytic_polynomial_condition_of_special_linear]
    · intro v; rw [(tra_106 D v S.δ0 b).2.1, h_loc_20113]
    · rw [hG'.2.2.1, hG'.2.2.2, hle_123]
    · rw [pow_zero, ← hnb, ← hle_123]
      exact hH
  ·
    have hk := del_103 hR S.wei_121 S.δ0 hw hap z hz
    have hI := dya_102 hR D S.wei_121 S.δ0 hw hap z hz hk b h_loc_16184 analytic_polynomial_condition_of_special_linear h_mem_2364
    have hF := sca_106 D S.wei_121 S.δ0 hw hap z hz hk b hn
    rcases prime_measure_eq_4 with prime_measure_eq_4 | prime_measure_eq_4
    · refine ⟨pro_100 (algebraMap K F z) 2 b, 4, ⟨ad_mul_vec_eq_inclusion_mul_ad_mul_projection, prime_measure_eq_4.symm⟩, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [pro_100, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
        linear_combination (b 1 ^ 8 - b 3 ^ 8) * hζ + h_loc_16184
      · intro i; fin_cases i <;> simp [pro_100, analytic_polynomial_condition_of_special_linear, prime_measure_eq_1]
      · intro v
        rw [← h_loc_20113 v]
        simp [pro_100, n746359, sup_103, val_185 v hζ, max_comm, max_left_comm]
      · rw [hF.1, ← hle_123]; exact max_le (le_max_left _ _) hF.2.1
      · rw [← hnb, ← hle_123]; exact hI.1
    · refine ⟨![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1], 11, ⟨ad_mul_vec_eq_inclusion_mul_ad_mul_projection, prime_measure_eq_4.symm⟩,
        ?_, ?_, ?_, ?_, ?_⟩
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
        linear_combination (b 0 ^ 8 - b 2 ^ 8) * hζ - h_loc_16184
      · intro i; fin_cases i <;> simp [analytic_polynomial_condition_of_special_linear, prime_measure_eq_1]
      · intro v
        rw [← h_loc_20113 v]
        simp [n746359, sup_103, val_185 v hζ, max_comm, max_left_comm]
      · rw [hF.2.2.1, ← hle_123]; exact max_le (le_max_left _ _) hF.2.2.2
      · rw [← hnb, ← hle_123]; exact hI.2

theorem directional_twist_conclusion (hR : Bou_100) (hC : Choice) (hT : pol_101) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : Com_101 D a) (hB : derivation_scalar_integrality S a (algebraMap K F z) X)
    (h_loc_15676 : S.wei_121 2 * X < zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, zpow_mul_mem_padic_int_iff D (S.w d) (S.δ d) a (algebraMap K F z) ≤ zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z))
    (hno : ¬ ∃ q, measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q))
    (h_arg_5001 : ¬ ∃ q, e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1)
    (smo_100 : zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z) = dis_105 D S.wei_121 S.δ0 a) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.wei_121 g * n746359 S.wei_121 a ^ k = zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * n746359 (S.w d) a ^ k ≤ max (zpow_mul_mem_padic_int_iff D (S.w d) (S.δ d) a (algebraMap K F z)) (S.wei_121 2 * X) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h3 := sma_102 S.wei_121 a hs.ne z hz h_arg_5001
  obtain ⟨com_109, matrix_comparison_of_local_data⟩ := dis_113 D S.wei_121 S.δ0 a
  have hg0 : S.wei_121 (val_154 D S.wei_121 S.δ0 (tra_100 com_109 a)) * n746359 S.wei_121 a = zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z) := by
    rw [smo_100, matrix_comparison_of_local_data, dif_104, val_153, mul_comm]
  refine ⟨val_154 D S.wei_121 S.δ0 (tra_100 com_109 a), 1, one_pos, by rw [pow_one]; exact hg0, ?_⟩
  have h_le_169 := twi_116 S a _ X hB hno h_arg_5001
  refine dir_103 S a (fun d => max (zpow_mul_mem_padic_int_iff D (S.w d) (S.δ d) a (algebraMap K F z)) (S.wei_121 2 * X)) _ 1 ?_
  intro d
  obtain ⟨q, hq⟩ := no_regular_twist_reduction hC hT K F D S a z hz hs hno h_arg_5001 d
  obtain ⟨c, m, ⟨k, rfl⟩, hE, hc, h_loc_21909, hT', hW⟩ := generic_pair_maximal_estimate hR K F D S a z hz hs h3 q com_109
  have hu : ∀ v : Valuation F Γ, v (algebraMap K F z ^ m) = 1 := fun v => by
    rw [map_pow, val_185 v hζ, one_pow]
  obtain ⟨H, hle_101, hle_122⟩ := dir_135 S a (tra_100 com_109 a) _ _ (hu _) (fun _ => hu _) hE hc (h_loc_21909 _)
    (fun _ => h_loc_21909 _) hT' hW d
  refine ⟨H, ?_, ?_⟩
  · rw [pow_one, hle_101, hq]
    refine le_trans ?_ (le_max_left _ _)
    unfold dis_105
    exact Finset.le_sup (f := fun k => val_173 D (S.w d) (S.δ d) (tra_100 k (exi_103 a (algebraMap K F z) q)))
      (Finset.mem_univ k)
  · have h1 : S.wei_121 (val_154 D S.wei_121 S.δ0 (tra_100 com_109 a) - H) * n746359 S.wei_121 a <
        S.wei_121 (val_154 D S.wei_121 S.δ0 (tra_100 com_109 a)) * n746359 S.wei_121 a :=
      calc _ ≤ _ := hle_122
        _ ≤ S.wei_121 2 * X := mul_le_mul' le_rfl h_le_169
        _ < _ := by rw [hg0]; exact h_loc_15676
    exact lt_of_mul_lt_mul_right' h1

theorem gram_form_eq_quadratic_of_sum : Bou_100 → Choice → pol_101 → ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ),
    z ^ 8 = -1 → Com_101 D a → derivation_scalar_integrality S a (algebraMap K F z) X →
    S.wei_121 2 * X < zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z) →
    (∀ d, zpow_mul_mem_padic_int_iff D (S.w d) (S.δ d) a (algebraMap K F z) ≤ zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z)) →
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.wei_121 g * n746359 S.wei_121 a ^ k = zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * n746359 (S.w d) a ^ k ≤ max (zpow_mul_mem_padic_int_iff D (S.w d) (S.δ d) a (algebraMap K F z)) (S.wei_121 2 * X) := by
  intro hR hC hT K F _ _ _ _ _ D S a z X hz hs hB h_loc_15676 hmax
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  by_cases hlo_118 : ∃ q, measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q)
  · obtain ⟨q, hq⟩ := hlo_118
    have smo_100 := ((hC K F D S.wei_121 S.δ0 a _ S.small S.mul_vec_projection hζ hs q).2 hq).2.1
    by_cases hle_126 : distinguished_value_1 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q) ≤
      (S.wei_121 2 * (e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) * f670928 D S.wei_121 (exi_103 a (algebraMap K F z) q)) ^ 2) ^ 2
    · rw [valuation_threshold, if_pos hle_126] at smo_100
      exact directional_twist_reduction hR hC hT K F D S a z X hz hs hB h_loc_15676 hmax q hq hle_126 smo_100
    · rw [valuation_threshold, if_neg hle_126] at smo_100
      exact directional_twist_gap hR hC hT K F D S a z X hz hs hB h_loc_15676 hmax q hq hle_126 smo_100
  · by_cases h2 : ∃ q, e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1
    · have smo_100 : zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z) = dis_105 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) h2.choose) := by
        rw [zpow_mul_mem_padic_int_iff, dif_neg hlo_118, dif_pos h2]
      exact directional_twist_variation hR hC hT K F D S a z X hz hs hB h_loc_15676 hmax hlo_118 h2.choose h2.choose_spec smo_100
    · have smo_100 : zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z) = dis_105 D S.wei_121 S.δ0 a := by
        rw [zpow_mul_mem_padic_int_iff, dif_neg hlo_118, dif_neg h2]
      exact directional_twist_conclusion hR hC hT K F D S a z X hz hs hB h_loc_15676 hmax hlo_118 h2 smo_100

end ValuedVacuum

theorem ValuedVacuum : FermionicVacuumRelations box_directional_base_agreement := by
  intro hR hC hT K F _ _ _ _ _ D S a z X hz hs hB h_loc_15676 hmax
  obtain ⟨g, k, hk, hg, hd⟩ := ValuedVacuum.gram_form_eq_quadratic_of_sum hR hC hT K F D S a z X hz hs hB h_loc_15676 hmax
  have finite_criterion_of_specialization : sum_109 (S.wei_121 2 * X) = 0 := by
    have h2 : sum_109 (S.wei_121 2) = 0 := S.sum_compl_eq_zero_1 2
    have hX : sum_109 X = 0 := hB.2.1
    by_cases h : S.wei_121 2 = 0
    · simp [h, sum_109]
    · have hm : S.wei_121 2 * X ≠ 0 := mul_ne_zero h hB.1
      unfold sum_109 at h2 hX ⊢
      rw [dif_neg h] at h2
      rw [dif_neg hB.1] at hX
      rw [dif_neg hm]
      have : WithZero.unzero hm = WithZero.unzero h * WithZero.unzero hB.1 := by
        apply WithZero.coe_injective; simp
      rw [this, toAdd_mul]
      simp only [ofLex_add, Prod.snd_add, neg_add] at *
      omega
  rw [← hg] at h_loc_15676 hmax ⊢
  exact ValuedVacuum.dir_105 S a hs.ne _ _ g k hk finite_criterion_of_specialization h_loc_15676 hmax hd

end w_arith.ExtValProp
