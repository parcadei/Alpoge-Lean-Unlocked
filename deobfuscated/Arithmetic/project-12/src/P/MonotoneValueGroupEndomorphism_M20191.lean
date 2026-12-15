import P.ValuationRelationReduction_M04114

noncomputable section

namespace w_arith.ExtValProp

open w_arith.BaseValGeom
open Classical w_arith.PolyValuations

namespace PolynomialValuation_10

theorem val_110 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : eta_100 γ = eta_100 γ')
    (ho : sum_109 γ = sum_109 γ') : γ = γ' := by
  rw [← WithZero.coe_unzero h, ← WithZero.coe_unzero h']
  congr 1
  unfold eta_100 at hl
  unfold sum_109 at ho
  simp only [h, h', ↓reduceDIte] at hl ho
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl (neg_inj.mp ho)

theorem dir_107 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) : S.w d 2 = S.wei_121 2 := by
  by_cases h2 : (2 : F) = 0
  · rw [h2, map_zero, map_zero]
  · apply val_110 ((Valuation.ne_zero_iff _).mpr h2) ((Valuation.ne_zero_iff _).mpr h2)
    · exact S.size d 2
    · rw [S.sum_compl_eq_zero_1]
      have h := S.const d 2
      rwa [map_ofNat] at h

theorem dir_115 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) : sum_109 (S.w d 2) = 0 := by
  rw [dir_107, S.sum_compl_eq_zero_1]

theorem mem_100 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (δ : F → F) (a : Fin 4 → F) (ζ : F) : (2 : F) ∈ valuation_monomial_lt_comparison D δ a ζ := by
  have h0 : 0 < (exists_finite_bihomogeneous_relations D δ a ζ).length := by simp [exists_finite_bihomogeneous_relations]
  refine ⟨fun i => if i = ⟨0, h0⟩ then 1 else 0, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs <;> simp
  · rw [Fintype.prod_eq_single ⟨0, h0⟩ (fun i hi => by simp [hi])]
    simp [exists_finite_bihomogeneous_relations]

theorem edg_100 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (a : Fin 4 → F) (ζ : F) (B : Set F) (C : Complex 2 K F D B fun δ => valuation_monomial_lt_comparison D δ a ζ)
    {e e' : Σ x, (C.S x).Dir} (he : C.Edge e e') : (C.S e'.1).wei_121 2 = (C.S e.1).wei_121 2 := by
  obtain ⟨-, len, -, hg⟩ := C.edge e e' he
  obtain ⟨-, hlg, -⟩ := hg 2 (mem_100 _ a ζ)
  rw [← dir_107 (C.S e'.1) e'.2, ← dir_107 (C.S e.1) e.2]
  by_cases h2 : (2 : F) = 0
  · rw [h2, map_zero, map_zero]
  · apply val_110 ((Valuation.ne_zero_iff _).mpr h2) ((Valuation.ne_zero_iff _).mpr h2)
    · rw [hlg, dir_115, Int.cast_zero, mul_zero, sub_zero]
    · rw [dir_115, dir_115]

theorem val_103 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (a : Fin 4 → F) (ζ : F) (B : Set F) (C : Complex 2 K F D B fun δ => valuation_monomial_lt_comparison D δ a ζ) (x : C.V) :
    (C.S x).wei_121 2 = (C.S C.root).wei_121 2 := by
  induction C.conn x with
  | refl => rfl
  | tail _ hyz ih =>
    obtain ⟨d, d', he⟩ := hyz
    rw [← ih]
    exact edg_100 a ζ B C he

theorem order_coe_lex_1 (m : Multiplicative (ℝ ×ₗ ℤ)) :
    sum_109 (m : Γ) = -(ofLex (Multiplicative.toAdd m)).2 := by
  simp [sum_109]

theorem order_mul_eq_zero_1 (x y : Γ) (hx : sum_109 x = 0) (hy : sum_109 y = 0) : sum_109 (x * y) = 0 := by
  induction x using WithZero.recZeroCoe with
  | zero => simp [sum_109]
  | coe m =>
    induction y using WithZero.recZeroCoe with
    | zero => simp [sum_109]
    | coe n =>
      rw [← WithZero.coe_mul, order_coe_lex_1]
      rw [order_coe_lex_1] at hx hy
      simp only [toAdd_mul, ofLex_add, Prod.snd_add]
      omega

theorem order_inv_eq_zero_1 (x : Γ) (hx : sum_109 x = 0) : sum_109 x⁻¹ = 0 := by
  induction x using WithZero.recZeroCoe with
  | zero => simp [sum_109]
  | coe m =>
    rw [← WithZero.coe_inv, order_coe_lex_1]
    rw [order_coe_lex_1] at hx
    simp only [toAdd_inv, ofLex_neg, Prod.snd_neg]
    omega

theorem pai_104 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ j, sum_109 (w (b j)) = 0) : sum_109 (e721402 w b) = 0 := by
  unfold e721402 n746359
  rw [div_eq_mul_inv]
  apply order_mul_eq_zero_1
  · rcases max_choice (w (b 0)) (w (b 1)) with h | h <;> rw [h] <;> exact hb _
  · apply order_inv_eq_zero_1
    obtain ⟨i, -, hi⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (b i)
    rw [hi]
    exact hb i

theorem tra_129 {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (a : Fin 4 → F) (z : K) (hz : sum_109 (w (algebraMap K F z)) = 0) (ha : ∀ j, sum_109 (w (a j)) = 0)
    (q : Fin 3 × Bool) (j : Fin 4) : sum_109 (w (exi_103 a (algebraMap K F z) q j)) = 0 := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> fin_cases j <;>
    simp [exi_103, max_101, pro_100, exi_116, map_mul] <;>
    first | exact ha _ | exact order_mul_eq_zero_1 _ _ hz (ha _)

theorem com_119 (hF : pol_109) (hE : pol_112) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) (z : K) (B : Set F)
    (C : Complex 2 K F D B fun δ => valuation_monomial_lt_comparison D δ a (algebraMap K F z)) (hz : z ^ 8 = -1) (ha : Com_101 D a)
    (hm : quartic_coordinate_condition K a) (hB : exists_valuation_adapted_coordinates D a ⊆ B) (x : C.V) (q : Fin 3 × Bool) (d : (C.S x).Dir)
    (hd : sum_109 (e721402 ((C.S x).w d) (exi_103 a (algebraMap K F z) q)) ≠ 0) :
    ∃ e', C.Edge ⟨x, d⟩ e' := by
  rcases C.kinds x d with h | h | ⟨n, hn, h⟩
  · exact h
  · exfalso
    apply hd
    have h0 := (hF K F D (C.S x) a z 0 hz ha d B hB h).2.2
    apply pai_104
    apply tra_129
    · exact (C.S x).const d z
    · intro j
      exact h0 (a j) ⟨j, j, Or.inl rfl⟩
  · exfalso
    apply hd
    exact ((hE K F D (C.S x) a z 0 hz ha hm d n hn h).2.2.2 q).1

theorem val_107 {F : Type} [Field F] (v : Valuation F Γ) (x : F) (hx : x ^ 8 = -1) :
    v x = 1 := by
  have h : v x ^ 8 = 1 := by rw [← map_pow, hx, Valuation.map_neg, map_one]
  exact (pow_eq_one_iff_of_nonneg zero_le (by norm_num)).mp h

theorem coo_109 {F : Type} [Field F] (v : Valuation F Γ) (a b : Fin 4 → F)
    (π : Equiv.Perm (Fin 4)) (hb : ∀ k, v (b k) = v (a (π k))) : n746359 v b = n746359 v a := by
  unfold n746359
  rw [show (fun i => v (b i)) = (fun i => v (a i)) ∘ π from funext hb]
  conv_rhs => rw [← Finset.map_univ_equiv π, Finset.sup_map]
  rfl

theorem uni_102 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (a b : Fin 4 → F) (π : Equiv.Perm (Fin 4)) (u : Fin 4 → K)
    (hu : ∀ k, S.wei_121 (algebraMap K F (u k)) = 1) (hb : ∀ k, b k = algebraMap K F (u k) * a (π k))
    (h_cont_63 : TranslatedFrame S a) : TranslatedFrame S b := by
  have wed_100 : ∀ k, S.wei_121 (b k) = S.wei_121 (a (π k)) := fun k => by rw [hb, map_mul, hu, one_mul]
  have hu0 : ∀ k, algebraMap K F (u k) ≠ 0 := fun k h => by
    have := hu k
    rw [h, map_zero] at this
    exact zero_ne_one this
  obtain ⟨i, j, hi, hj⟩ := h_cont_63
  refine ⟨π.symm i, π.symm j, ?_, ?_⟩
  · rw [wed_100, Equiv.apply_symm_apply, hi, coo_109 _ _ _ π wed_100]
  intro c hc
  apply hj (c * u (π.symm i) / u (π.symm j))
  have key : a j / a i - algebraMap K F (c * u (π.symm i) / u (π.symm j)) =
      algebraMap K F (u (π.symm i) / u (π.symm j)) *
        (b (π.symm j) / b (π.symm i) - algebraMap K F c) := by
    rw [hb (π.symm j), hb (π.symm i), Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      mul_div_mul_comm]
    have h1 := hu0 (π.symm i)
    have h2 := hu0 (π.symm j)
    generalize a j / a i = r
    simp only [map_div₀, map_mul]
    field_simp
  rw [key, Valuation.map_mul, map_div₀, Valuation.map_div, hu, hu, div_one, one_mul]
  exact hc

theorem dis_111 {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (ha : Com_101 D a) (h_cont_63 : TranslatedFrame S a)
    (k l : Fin 4) (exists_compatible_local_transform : k ≠ l) : max (S.wei_121 (a k)) (S.wei_121 (a l)) = n746359 S.wei_121 a := by
  set w := S.wei_121 with hw
  have hle : ∀ m, w (a m) ≤ n746359 w a := fun m =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ m)
  have lie_103 : n746359 w a ≠ 0 := by
    intro h
    have := hle 0
    rw [h, le_zero_iff, Valuation.zero_iff] at this
    exact ha.ne 0 this
  obtain ⟨i, j, hi, hj⟩ := h_cont_63
  have hai : a i ≠ 0 := fun h => by rw [h, Valuation.map_zero] at hi; exact lie_103 hi.symm
  have hwi : 0 < w (a i) := by rw [hi]; exact zero_lt_iff.mpr lie_103
  have hj0 : w (a j) = n746359 w a := by
    by_contra h
    apply hj 0
    rw [map_zero, sub_zero, Valuation.map_div, div_lt_one₀ hwi, hi]
    exact lt_of_le_of_ne (hle j) h
  have hij : i ≠ j := by
    rintro rfl
    apply hj 1
    rw [div_self hai, map_one, sub_self, Valuation.map_zero]
    exact zero_lt_one
  by_contra eva_108
  have hlt : max (w (a k)) (w (a l)) < n746359 w a := lt_of_le_of_ne (max_le (hle k) (hle l)) eva_108
  have hk : w (a k) < n746359 w a := lt_of_le_of_lt (le_max_left _ _) hlt
  have hl : w (a l) < n746359 w a := lt_of_le_of_lt (le_max_right _ _) hlt
  have hki : k ≠ i := fun h => by rw [h, hi] at hk; exact lt_irrefl _ hk
  have hkj : k ≠ j := fun h => by rw [h, hj0] at hk; exact lt_irrefl _ hk
  have hli : l ≠ i := fun h => by rw [h, hi] at hl; exact lt_irrefl _ hl
  have hlj : l ≠ j := fun h => by rw [h, hj0] at hl; exact lt_irrefl _ hl
  have h_mem_588 : ∀ m, m ≠ i → m ≠ j → w (a m) < n746359 w a := by
    intro m hmi h_le_2117
    have h4 : ∀ i j k l m : Fin 4, k ≠ l → i ≠ j → k ≠ i → k ≠ j → l ≠ i → l ≠ j → m ≠ i →
        m ≠ j → m = k ∨ m = l := by decide
    have : m = k ∨ m = l := h4 i j k l m exists_compatible_local_transform hij hki hkj hli hlj hmi h_le_2117
    rcases this with rfl | rfl
    · exact hk
    · exact hl
  let s : Fin 4 → K := ![1, -1, -1, 1]
  have hss : ∀ m, s m * s m = 1 := by intro m; fin_cases m <;> simp [s]
  have intermediate_field_valuation_condition_holds_3 : ∀ m, w (algebraMap K F (s m)) = 1 := by
    intro m; fin_cases m <;> simp [s]
  let f : Fin 4 → F := fun m => algebraMap K F (s m) * (a m / a i) ^ 8
  have hsum : ∑ m, f m = 0 := by
    have h0 : ∑ m, algebraMap K F (s m) * a m ^ 8 = 0 := by
      simp only [Fin.sum_univ_four, s]
      simp
      linear_combination ha.eq
    have : ∑ m, f m = (∑ m, algebraMap K F (s m) * a m ^ 8) / a i ^ 8 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [f]
      rw [div_pow, mul_div_assoc]
    rw [this, h0, zero_div]
  have h_loc_18716 : w (∑ m ∈ (Finset.univ.erase i).erase j, f m) < 1 := by
    apply Valuation.map_sum_lt _ one_ne_zero
    intro m hm
    have h_le_2117 := Finset.ne_of_mem_erase hm
    have hmi := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
    simp only [f]
    rw [Valuation.map_mul, intermediate_field_valuation_condition_holds_3, one_mul, Valuation.map_pow, Valuation.map_div]
    apply pow_lt_one₀ zero_le _ (by norm_num)
    rw [div_lt_one₀ hwi, hi]
    exact h_mem_588 m hmi h_le_2117
  have hsplit : f i + (f j + ∑ m ∈ (Finset.univ.erase i).erase j, f m) = 0 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    exact hsum
  set r := a j / a i with hr
  have hfi : f i = algebraMap K F (s i) := by simp only [f]; rw [div_self hai, one_pow, mul_one]
  have htop : w (r ^ 8 + algebraMap K F (s i * s j)) < 1 := by
    have e : r ^ 8 + algebraMap K F (s i * s j) =
        -(algebraMap K F (s j) * ∑ m ∈ (Finset.univ.erase i).erase j, f m) := by
      have hj2 : algebraMap K F (s j) * algebraMap K F (s j) = 1 := by
        rw [← map_mul, hss, map_one]
      rw [hfi] at hsplit
      simp only [f] at hsplit
      rw [map_mul]
      linear_combination (algebraMap K F (s j)) * hsplit - r ^ 8 * hj2
    rw [e, Valuation.map_neg, Valuation.map_mul, intermediate_field_valuation_condition_holds_3, one_mul]
    exact h_loc_18716
  let P : Polynomial K := Polynomial.X ^ 8 + Polynomial.C (s i * s j)
  have hP : P.Monic := Polynomial.monic_X_pow_add_C _ (by norm_num)
  have hPs : P = (P.roots.map fun x => Polynomial.X - Polynomial.C x).prod :=
    (IsAlgClosed.splits P).eq_prod_roots_of_monic hP
  have exi_115 : Polynomial.aeval r P = ((P.roots.map fun x => r - algebraMap K F x)).prod := by
    conv_lhs => rw [hPs]
    rw [map_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun x _ => ?_
    simp
  have h_loc_17698 : Polynomial.aeval r P = r ^ 8 + algebraMap K F (s i * s j) := by simp [P]
  have has_independent_restrictions : 1 ≤ w (Polynomial.aeval r P) := by
    rw [exi_115, map_multiset_prod, Multiset.map_map]
    apply Multiset.one_le_prod_map
    intro x _
    exact not_lt.mp (hj x)
  rw [h_loc_17698] at has_independent_restrictions
  exact absurd htop (not_lt.mpr has_independent_restrictions)

theorem tra_112 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (ha : Com_101 D a)
    (q : Fin 3 × Bool) (h_cont_63 : TranslatedFrame S a) :
    TranslatedFrame S (exi_103 a (algebraMap K F z) q) ∧ scaled_from_cols_weight_le S.wei_121 (exi_103 a (algebraMap K F z) q) = 1 := by
  have hζ : S.wei_121 (algebraMap K F z) = 1 :=
    val_107 _ _ (by rw [← map_pow, hz, map_neg, map_one])
  obtain ⟨π, u, hu, hb⟩ : ∃ (π : Equiv.Perm (Fin 4)) (u : Fin 4 → K),
      (∀ k, S.wei_121 (algebraMap K F (u k)) = 1) ∧
        ∀ k, exi_103 a (algebraMap K F z) q k = algebraMap K F (u k) * a (π k) := by
    obtain ⟨i, s⟩ := q
    fin_cases i <;> cases s
    · exact ⟨1, 1, fun k => by simp, fun k => by simp [exi_103, max_101, pro_100]⟩
    · exact ⟨⟨![2, 3, 0, 1], ![2, 3, 0, 1], (by decide : ∀ x : Fin 4, _),
        (by decide : ∀ x : Fin 4, _)⟩, 1, fun k => by simp,
        fun k => by fin_cases k <;> simp [exi_103, max_101, pro_100, exi_116]⟩
    · exact ⟨⟨![0, 2, 1, 3], ![0, 2, 1, 3], (by decide : ∀ x : Fin 4, _),
        (by decide : ∀ x : Fin 4, _)⟩, 1, fun k => by simp,
        fun k => by fin_cases k <;> simp [exi_103, max_101, pro_100]⟩
    · exact ⟨⟨![1, 3, 0, 2], ![2, 0, 3, 1], (by decide : ∀ x : Fin 4, _),
        (by decide : ∀ x : Fin 4, _)⟩, 1, fun k => by simp,
        fun k => by fin_cases k <;> simp [exi_103, max_101, pro_100, exi_116]⟩
    · exact ⟨⟨![0, 3, 2, 1], ![0, 3, 2, 1], (by decide : ∀ x : Fin 4, _),
        (by decide : ∀ x : Fin 4, _)⟩, ![1, z, 1, z], fun k => by fin_cases k <;> simp [hζ],
        fun k => by fin_cases k <;> simp [exi_103, max_101, pro_100]⟩
    · exact ⟨⟨![2, 1, 0, 3], ![2, 1, 0, 3], (by decide : ∀ x : Fin 4, _),
        (by decide : ∀ x : Fin 4, _)⟩, ![1, z, 1, z], fun k => by fin_cases k <;> simp [hζ],
        fun k => by fin_cases k <;> simp [exi_103, max_101, pro_100, exi_116]⟩
  refine ⟨uni_102 S a _ π u hu hb h_cont_63, ?_⟩
  have wed_100 : ∀ k, S.wei_121 (exi_103 a (algebraMap K F z) q k) = S.wei_121 (a (π k)) := fun k => by
    rw [hb, map_mul, hu, one_mul]
  have hN : n746359 S.wei_121 a ≠ 0 := by
    intro h
    have := Finset.le_sup (f := fun i => S.wei_121 (a i)) (Finset.mem_univ 0)
    change S.wei_121 (a 0) ≤ n746359 S.wei_121 a at this
    rw [h, le_zero_iff, Valuation.zero_iff] at this
    exact ha.ne 0 this
  unfold scaled_from_cols_weight_le
  simp only [wed_100]
  rw [coo_109 _ _ _ π wed_100,
    dis_111 S a ha h_cont_63 _ _ (π.injective.ne (by decide)),
    dis_111 S a ha h_cont_63 _ _ (π.injective.ne (by decide)), min_self, div_self hN]

theorem coo_102 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) :
    n746359 w a = max (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _)

theorem val_158 {F : Type} [Field F] (w : Valuation F Γ) (g h : F) (M : Γ)
    (hM : max (w g) (w h) = M) (hlt : w (g ^ 8 - h ^ 8) < M ^ 8) : w g = w h := by
  by_contra eva_108
  rcases lt_or_gt_of_ne eva_108 with h1 | h1
  · have h_loc_9582 : w (g ^ 8) < w (h ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h1 zero_le (by norm_num)
    rw [w.map_sub_eq_of_lt_right h_loc_9582, map_pow, ← hM, max_eq_right h1.le] at hlt
    exact lt_irrefl _ hlt
  · have h_loc_9582 : w (h ^ 8) < w (g ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h1 zero_le (by norm_num)
    rw [w.map_sub_eq_of_lt_left h_loc_9582, map_pow, ← hM, max_eq_left h1.le] at hlt
    exact lt_irrefl _ hlt

theorem sma_100 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (b : Fin 4 → F) (X L : Γ) (hb : Com_101 D b) (hF : Flat S b X) (hS : analytic_local_section_condition_1 S b L)
    (hem : e721402 S.wei_121 b < 1) (hN : ¬ SquareCornerBounds S.wei_121 b) (hX : X = S.wei_121 2 * e721402 S.wei_121 b ^ 4 * L ^ 2) :
    S.wei_121 (b 0) = S.wei_121 (b 1) ∧ S.wei_121 (b 2) = n746359 S.wei_121 b ∧ S.wei_121 (b 3) = n746359 S.wei_121 b ∧
      S.wei_121 (exi_101 D b 0 1) ≤ S.wei_121 4 * e721402 S.wei_121 b ^ 2 * f670928 D S.wei_121 b * n746359 S.wei_121 b ^ 2 := by
  have hA := coo_102 S.wei_121 b
  have eva_108 : ∀ i, S.wei_121 (b i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (hb.ne i)
  have h_ne_zero_861 : 0 < n746359 S.wei_121 b :=
    lt_of_lt_of_le (zero_lt_iff.2 (eva_108 0)) (by rw [hA]; exact le_max_of_le_left (le_max_left _ _))
  have first_period_eq : 0 < max (S.wei_121 (b 0)) (S.wei_121 (b 1)) :=
    lt_of_lt_of_le (zero_lt_iff.2 (eva_108 0)) (le_max_left _ _)
  have hlo_164 : e721402 S.wei_121 b = max (S.wei_121 (b 0)) (S.wei_121 (b 1)) / n746359 S.wei_121 b := rfl
  have h_mem_252 : max (S.wei_121 (b 0)) (S.wei_121 (b 1)) < n746359 S.wei_121 b := by
    have h := hem
    rwa [hlo_164, div_lt_iff₀ h_ne_zero_861, one_mul] at h
  have h_le_4343 : max (S.wei_121 (b 2)) (S.wei_121 (b 3)) = n746359 S.wei_121 b := by
    rcases le_max_iff.1 (le_of_eq hA) with h | h
    · exact absurd h (not_le.2 h_mem_252)
    · exact le_antisymm (by rw [hA]; exact le_max_right _ _) h
  have aev_102 : scaled_from_cols_weight_le S.wei_121 b = e721402 S.wei_121 b := by
    unfold scaled_from_cols_weight_le
    rw [h_le_4343, min_eq_left h_mem_252.le, hlo_164]
  have he0 : e721402 S.wei_121 b ≠ 0 := div_ne_zero first_period_eq.ne' h_ne_zero_861.ne'
  have h_le_3527 : S.wei_121 (exi_101 D b 0 1) ≠ 0 := (Valuation.ne_zero_iff _).2 (hb.mat_109 0 1 (by decide))
  have h_lt_475 : f670928 D S.wei_121 b ≠ 0 := by
    unfold f670928
    refine div_ne_zero (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 h_le_3527) ?_)) (pow_ne_zero _ h_ne_zero_861.ne')
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D b q.1 q.2))
      (Finset.mem_univ (0, 1))
  have hp : f670928 D S.wei_121 b = L * e721402 S.wei_121 b := by
    have h := hS.1
    unfold derivation_embedding_entry at h
    rw [aev_102] at h
    exact (div_eq_iff he0).1 h
  have hXe : X = S.wei_121 2 * (e721402 S.wei_121 b * f670928 D S.wei_121 b) ^ 2 := by
    rw [hX, hp]
    simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
  have h4 : S.wei_121 4 = S.wei_121 2 * S.wei_121 2 := by
    rw [← map_mul]
    norm_num
  have exists_norm_reduction : S.wei_121 2 < 1 := by simpa using S.small
  obtain ⟨-, -, ⟨⟨s, h_loc_12389, hz2, h_le_7404⟩, -⟩, -⟩ := hF
  cases s with
  | true =>
    exfalso
    have hac : exi_116 (exi_116 b) = b := by
      funext i
      fin_cases i <;> rfl
    have h_loc_12809 : e721402 S.wei_121 (exi_116 b) = 1 := by
      unfold e721402
      have h_loc_21723 : n746359 S.wei_121 (exi_116 b) = n746359 S.wei_121 b := by
        rw [coo_102, hA]
        simp [exi_116, max_comm]
      rw [h_loc_21723]
      simp only [exi_116]
      simp [h_le_4343, h_ne_zero_861.ne']
    unfold max_101 measure_regular_on at h_loc_12389
    simp only [ite_true, h_loc_12809, lt_irrefl, ite_false] at h_loc_12389
    rw [hac] at h_loc_12389
    exact absurd h_loc_12389.1 (ne_of_lt hem)
  | false =>
    have qua_113 : max_101 false b = b := rfl
    rw [qua_113] at h_loc_12389 hz2 h_le_7404
    have hbe : S.wei_121 (loc_100 b) ≤ max (S.wei_121 (b 0)) (S.wei_121 (b 1)) ^ 8 := by
      unfold loc_100
      refine Valuation.map_sub_le _ ?_ ?_ <;> rw [map_pow] <;>
        exact pow_le_pow_left₀ zero_le (by simp) 8
    have hQ : 0 < f670928 D S.wei_121 b ^ 4 * e721402 S.wei_121 b ^ 4 :=
      zero_lt_iff.2 (mul_ne_zero (pow_ne_zero _ h_lt_475) (pow_ne_zero _ he0))
    have hnb : o097893 S.wei_121 b ≠ e721402 S.wei_121 b ^ 8 := by
      intro h
      have hmax : max (o097893 S.wei_121 b) (S.wei_121 4 * e721402 S.wei_121 b ^ 8) = e721402 S.wei_121 b ^ 8 := by
        rw [h]
        refine max_eq_left (mul_le_of_le_one_left zero_le ?_)
        rw [h4]
        exact mul_le_one' exists_norm_reduction.le exists_norm_reduction.le
      have hpos : p531163 D S.wei_121 b = f670928 D S.wei_121 b ^ 4 * e721402 S.wei_121 b ^ 4 := by
        unfold p531163
        rw [hmax, h, div_eq_iff (mul_ne_zero (pow_ne_zero _ he0) (pow_ne_zero _ he0))]
        simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
      have hle : p531163 D S.wei_121 b ≤ X ^ 2 := by
        rw [← hz2]
        unfold distinguished_value_1
        exact le_max_of_le_left (le_max_right _ _)
      have hX2 : X ^ 2 = S.wei_121 2 * (S.wei_121 2 * (f670928 D S.wei_121 b ^ 4 * e721402 S.wei_121 b ^ 4)) := by
        rw [hXe]
        simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
      rw [hpos, hX2] at hle
      have h1 := mul_lt_of_lt_one_left hQ exists_norm_reduction
      have h2 := mul_le_of_le_one_left (zero_le (a := S.wei_121 2 * (f670928 D S.wei_121 b ^ 4 * e721402 S.wei_121 b ^ 4)))
        exists_norm_reduction.le
      exact absurd (hle.trans h2) (not_le.2 h1)
    have hlt : S.wei_121 (loc_100 b) < max (S.wei_121 (b 0)) (S.wei_121 (b 1)) ^ 8 := by
      refine lt_of_le_of_ne hbe fun h => hnb ?_
      unfold o097893
      rw [h, hlo_164, div_pow]
    have hei_103 : S.wei_121 (b 0) = S.wei_121 (b 1) := val_158 S.wei_121 (b 0) (b 1) _ rfl hlt
    have h_loc_637 : loc_100 b = b 2 ^ 8 - b 3 ^ 8 := by
      unfold loc_100
      linear_combination hb.eq
    have h_lt_1117 : S.wei_121 (b 2 ^ 8 - b 3 ^ 8) < n746359 S.wei_121 b ^ 8 := by
      rw [← h_loc_637]
      exact hlt.trans (pow_lt_pow_left₀ h_mem_252 zero_le (by norm_num))
    have h23 : S.wei_121 (b 2) = S.wei_121 (b 3) := val_158 S.wei_121 (b 2) (b 3) _ h_le_4343 h_lt_1117
    have h2 : S.wei_121 (b 2) = n746359 S.wei_121 b := by rw [← h_le_4343, ← h23, max_self]
    refine ⟨hei_103, h2, h23 ▸ h2, ?_⟩
    have h_le_5753 : o153732 D S.wei_121 b * f670928 D S.wei_121 b ≤ S.wei_121 2 * X := by
      unfold valuation_threshold at h_le_7404
      split_ifs at h_le_7404 with hc
      · exact h_le_7404
      · exact absurd (by rw [hz2, hXe]) hc
    have hnn : o153732 D S.wei_121 b ≤ S.wei_121 4 * e721402 S.wei_121 b ^ 2 * f670928 D S.wei_121 b := by
      refine le_of_mul_le_mul_right (h_le_5753.trans (le_of_eq ?_)) (zero_lt_iff.2 h_lt_475)
      rw [hXe, h4]
      simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
    have hA2 : 0 < n746359 S.wei_121 b ^ 2 := pow_pos h_ne_zero_861 2
    have mat_106 : S.wei_121 (exi_101 D b 0 1) ≤ o153732 D S.wei_121 b * n746359 S.wei_121 b ^ 2 := by
      rw [← div_le_iff₀ hA2]
      exact div_le_div_of_nonneg_right (le_max_left _ _) zero_le
    exact mat_106.trans (mul_le_mul_of_nonneg_right hnn zero_le)

theorem val_115 {F : Type} [Field F] (w : Valuation F Γ) {c x y : F} {B : Γ}
    (hc : c ≠ 0) (hxy : c * x = y) (hy : w y ≤ w c * B) : w x ≤ B := by
  have hc0 : 0 < w c := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hc)
  rw [← hxy, map_mul] at hy
  exact (mul_le_mul_iff_right₀ hc0).1 hy

theorem eig_106 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (8 : F) ≠ 0 := by
  have := (algebraMap K F).injective.ne (show (8 : K) ≠ 0 by norm_num)
  rwa [map_ofNat, map_zero] at this

theorem eig_119 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : Com_101 D b) :
    b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
  have h := congrArg D hb.eq
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
  norm_num at h
  apply mul_left_cancel₀ (eig_106 (K := K) (F := F))
  linear_combination h

theorem nor_104 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : Com_101 D b) (κ : K) :
    D (loc_100 b / b 3 ^ 8) / (loc_100 b / b 3 ^ 8) - algebraMap K F (8 * κ) =
      8 * (lam D b - algebraMap K F κ) - 8 * (b 0 ^ 7 * exi_101 D b 0 1 / (b 1 * loc_100 b)) := by
  have eva_108 := hb.ne
  have hbe : loc_100 b ≠ 0 := sub_ne_zero.2 hb.off.1
  have hD : D (loc_100 b) = 8 * b 0 ^ 7 * D (b 0) - 8 * b 1 ^ 7 * D (b 1) := by
    simp only [loc_100, map_sub, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
    norm_num
    ring
  have matrix_geometry_eq : D (b 3 ^ 8) = 8 * b 3 ^ 7 * D (b 3) := by
    simp only [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
    norm_num
    ring
  have h0 := eva_108 0
  have h1 := eva_108 1
  have h3 := eva_108 3
  rw [Derivation.leibniz_div, hD, matrix_geometry_eq, map_mul, map_ofNat]
  simp only [smul_eq_mul, lam, exi_101]
  field_simp
  unfold loc_100
  ring

theorem sma_106 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (b : Fin 4 → F) (L : Γ) (hb : Com_101 D b) (hS : analytic_local_section_condition_1 S b L) (hem : e721402 S.wei_121 b < 1)
    (hN : ¬ SquareCornerBounds S.wei_121 b) (hei_103 : S.wei_121 (b 0) = S.wei_121 (b 1)) (h2 : S.wei_121 (b 2) = n746359 S.wei_121 b)
    (h3 : S.wei_121 (b 3) = n746359 S.wei_121 b)
    (hp : S.wei_121 (exi_101 D b 0 1) ≤ S.wei_121 4 * e721402 S.wei_121 b ^ 2 * f670928 D S.wei_121 b * n746359 S.wei_121 b ^ 2) :
    ∃ κ : K, S.wei_121 (lam D b - algebraMap K F κ) < S.wei_121 (algebraMap K F κ) ∧
      S.wei_121 (D (loc_100 b / b 3 ^ 8) / (loc_100 b / b 3 ^ 8) - algebraMap K F (8 * κ)) <
        S.wei_121 (algebraMap K F (8 * κ)) := by
  obtain ⟨κ, hκ⟩ := hS.2.2 hei_103 (h2.trans h3.symm)
  refine ⟨κ, hκ, ?_⟩
  have eva_108 := hb.ne
  have hbe : loc_100 b ≠ 0 := sub_ne_zero.2 hb.off.1
  have hpos : ∀ i, 0 < S.wei_121 (b i) := fun i => zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (eva_108 i))
  have hlk : S.wei_121 (lam D b) = S.wei_121 (algebraMap K F κ) := Valuation.map_eq_of_sub_lt _ hκ
  have h_lt_659 : 0 < S.wei_121 (algebraMap K F κ) := lt_of_le_of_lt zero_le hκ
  set w := S.wei_121 with hw
  set N := n746359 w b with h_loc_22791
  set m := w (b 0) with h_arg_5314
  set E := f670928 D w b with h_loc_18443
  set T := max (w (lam D b)) E with h_arg_14208
  have lie_103 : 0 < N := h2 ▸ hpos 2
  have hm0 : 0 < m := hpos 0
  have h_loc_18902 : e721402 w b = m / N := by
    unfold e721402
    rw [← hei_103, max_self]
  have hmN : m < N := by
    have := hem
    rwa [h_loc_18902, div_lt_one₀ lie_103] at this
  have h_loc_16460 : m ≤ N := hmN.le
  have aev_102 : scaled_from_cols_weight_le w b = m / N := by
    unfold scaled_from_cols_weight_le
    rw [← hei_103, max_self, h2, h3, max_self, min_eq_left h_loc_16460]
  have hnb : w 4 * m ^ 8 ≤ w (loc_100 b) := by
    simp only [SquareCornerBounds, o097893, not_lt] at hN
    rw [aev_102, div_pow, le_div_iff₀ (pow_pos lie_103 8), mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero 8 lie_103.ne')] at hN
    exact hN
  have h_loc_21415 : w (exi_101 D b 0 1) ≤ w 4 * m ^ 2 * E := by
    refine hp.trans (le_of_eq ?_)
    rw [h_loc_18902, div_pow, div_eq_mul_inv]
    calc w 4 * (m ^ 2 * (N ^ 2)⁻¹) * E * N ^ 2 = w 4 * m ^ 2 * E * ((N ^ 2)⁻¹ * N ^ 2) := by
          ac_rfl
      _ = w 4 * m ^ 2 * E := by rw [inv_mul_cancel₀ (pow_ne_zero 2 lie_103.ne'), mul_one]
  have h_ne_zero_401 : w 4 ≤ 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]
    exact mul_le_one' S.small.le S.small.le
  have h_loc_4601 : w (lam D b) ≤ T := le_max_left _ _
  have h_le_4120 : E ≤ T := le_max_right _ _
  have h_le_7640 : w (loc_100 b) ≤ m ^ 8 := by
    unfold loc_100
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [map_pow]
    · rw [map_pow, ← hei_103]
  have h_le_1856 : w (exi_101 D b 0 1) ≤ m * N * T := by
    refine h_loc_21415.trans ?_
    calc w 4 * m ^ 2 * E ≤ 1 * (m * N) * T := by
          rw [sq]
          gcongr
      _ = m * N * T := by rw [one_mul]
  have h_le_5773 : N * w (exi_101 D b 0 1) ≤ m * (m * N * T) := by
    calc N * w (exi_101 D b 0 1) ≤ N * (w 4 * m ^ 2 * E) := mul_le_mul_right h_loc_21415 _
      _ = w 4 * (m * (m * N * E)) := by
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ ≤ 1 * (m * (m * N * T)) := by gcongr
      _ = m * (m * N * T) := one_mul _
  have h_le_3892 : w (exi_101 D b 3 1) ≤ m * N * T := by
    have e : exi_101 D b 3 1 = lam D b * (b 1 * b 3) := by
      unfold lam
      field_simp [eva_108 1, eva_108 3]
    rw [e, map_mul, map_mul, ← hei_103, h3]
    exact (mul_comm _ _).trans_le (mul_le_mul_right h_loc_4601 _)
  have h_le_4766 : w (exi_101 D b 3 0) ≤ m * N * T := by
    refine val_115 w (eva_108 1)
      (show b 1 * exi_101 D b 3 0 = b 0 * exi_101 D b 3 1 - b 3 * exi_101 D b 0 1 by unfold exi_101; ring) ?_
    rw [← hei_103]
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [map_mul]
      exact mul_le_mul_right h_le_3892 _
    · rw [map_mul, h3]
      exact h_le_5773
  have h_le_5370 : w (exi_101 D b 2 3) ≤ m * N * T := by
    have hd := eig_119 D b hb
    refine val_115 w (c := b 0 * b 1 * b 2 ^ 8)
      (by simp [eva_108 0, eva_108 1, eva_108 2])
      (show b 0 * b 1 * b 2 ^ 8 * exi_101 D b 2 3 =
        b 0 ^ 8 * b 2 * b 3 * exi_101 D b 0 1 - loc_100 b * b 0 * b 2 * exi_101 D b 3 1 by
        unfold exi_101 loc_100
        linear_combination (b 0 * b 1 * b 2 * b 3) * hd - (b 0 * b 1 * b 2 * D (b 3)) * hb.eq) ?_
    have hc : w (b 0 * b 1 * b 2 ^ 8) = m * m * N ^ 8 := by
      rw [map_mul, map_mul, map_pow, ← hei_103, h2]
    rw [hc]
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [map_mul, map_mul, map_mul, map_pow, h2, h3]
      calc m ^ 8 * N * N * w (exi_101 D b 0 1) ≤ m ^ 8 * N * N * (w 4 * m ^ 2 * E) :=
            mul_le_mul_right h_loc_21415 _
        _ = w 4 * ((m ^ 3 * N ^ 2 * E) * m ^ 7) := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
        _ ≤ 1 * ((m ^ 3 * N ^ 2 * T) * N ^ 7) := by gcongr
        _ = m * m * N ^ 8 * (m * N * T) := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
    · rw [map_mul, map_mul, map_mul, h2]
      calc w (loc_100 b) * m * N * w (exi_101 D b 3 1) ≤ m ^ 8 * m * N * (m * N * T) := by gcongr
        _ = (m ^ 3 * N ^ 2 * T) * m ^ 7 := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
        _ ≤ (m ^ 3 * N ^ 2 * T) * N ^ 7 := by gcongr
        _ = m * m * N ^ 8 * (m * N * T) := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
  have h_le_642 : w (exi_101 D b 2 1) ≤ m * N * T := by
    refine val_115 w (eva_108 3)
      (show b 3 * exi_101 D b 2 1 = b 2 * exi_101 D b 3 1 + b 1 * exi_101 D b 2 3 by unfold exi_101; ring) ?_
    rw [h3]
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul, h2]
      exact mul_le_mul_right h_le_3892 _
    · rw [map_mul, ← hei_103]
      exact mul_le_mul' h_loc_16460 h_le_5370
  have h_le_8725 : w (exi_101 D b 2 0) ≤ m * N * T := by
    refine val_115 w (eva_108 1)
      (show b 1 * exi_101 D b 2 0 = b 0 * exi_101 D b 2 1 - b 2 * exi_101 D b 0 1 by unfold exi_101; ring) ?_
    rw [← hei_103]
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [map_mul]
      exact mul_le_mul_right h_le_642 _
    · rw [map_mul, h2]
      exact h_le_5773
  have hsym : ∀ i j, w (exi_101 D b i j) = w (exi_101 D b j i) := by
    intro i j
    rw [show exi_101 D b i j = -exi_101 D b j i by unfold exi_101; ring, Valuation.map_neg]
  have szp_100 : ∀ i j, w (exi_101 D b i j) ≤ m * N * T := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      first
      | exact h_le_1856 | exact h_le_3892 | exact h_le_4766 | exact h_le_5370 | exact h_le_642 | exact h_le_8725
      | exact (hsym _ _).trans_le h_le_1856 | exact (hsym _ _).trans_le h_le_3892
      | exact (hsym _ _).trans_le h_le_4766 | exact (hsym _ _).trans_le h_le_5370
      | exact (hsym _ _).trans_le h_le_642 | exact (hsym _ _).trans_le h_le_8725
      | simp [exi_101]
  have h_loc_1938 : E < w (lam D b) := by
    have hs : E * N ^ 2 ≤ m * N * T := by
      rw [h_loc_18443]
      unfold f670928
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 lie_103.ne')]
      exact Finset.sup_le fun q _ => szp_100 q.1 q.2
    by_contra hc
    push Not at hc
    have h_loc_1940 : 0 < E := lt_of_lt_of_le (hlk ▸ h_lt_659) hc
    rw [h_arg_14208, max_eq_right hc] at hs
    have h' : (E * N) * N ≤ (E * N) * m := by
      calc (E * N) * N = E * N ^ 2 := by rw [sq, mul_assoc]
        _ ≤ m * N * E := hs
        _ = (E * N) * m := by ac_rfl
    exact absurd ((mul_le_mul_iff_right₀ (mul_pos h_loc_1940 lie_103)).1 h') (not_le.2 hmN)
  have hX : w (b 0 ^ 7 * exi_101 D b 0 1 / (b 1 * loc_100 b)) ≤ E := by
    refine val_115 w (mul_ne_zero (eva_108 1) hbe)
      (show b 1 * loc_100 b * (b 0 ^ 7 * exi_101 D b 0 1 / (b 1 * loc_100 b)) = b 0 ^ 7 * exi_101 D b 0 1 by
        field_simp [eva_108 1, hbe]) ?_
    rw [map_mul, map_mul, map_pow, ← hei_103]
    calc m ^ 7 * w (exi_101 D b 0 1) ≤ m ^ 7 * (w 4 * m ^ 2 * E) := mul_le_mul_right h_loc_21415 _
      _ = m * (w 4 * m ^ 8) * E := by
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ ≤ m * w (loc_100 b) * E := by gcongr
  have h_loc_14296 : 0 < w 8 := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (eig_106 (K := K)))
  rw [nor_104 D b hb κ, map_mul, map_ofNat]
  refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
  · rw [map_mul, map_mul]
    exact mul_lt_mul_of_pos_left hκ h_loc_14296
  · rw [map_mul, map_mul]
    exact mul_lt_mul_of_pos_left (hX.trans_lt (h_loc_1938.trans_eq hlk)) h_loc_14296

theorem secondary_value_eq_neg_snd (x : Multiplicative (ℝ ×ₗ ℤ)) :
    sum_109 (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  simp [sum_109]

theorem real_coord_coe_lex (x : Multiplicative (ℝ ×ₗ ℤ)) :
    eta_100 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [eta_100]

theorem ord_100 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    sum_109 (γ * γ') = sum_109 γ + sum_109 γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul, secondary_value_eq_neg_snd, secondary_value_eq_neg_snd, secondary_value_eq_neg_snd,
    toAdd_mul, ofLex_add, Prod.snd_add]
  ring

theorem order_inv_6 (γ : Γ) : sum_109 γ⁻¹ = -sum_109 γ := by
  rcases eq_or_ne γ 0 with rfl | h
  · simp [sum_109]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  rw [← WithZero.coe_inv, secondary_value_eq_neg_snd, secondary_value_eq_neg_snd, toAdd_inv, ofLex_neg,
    Prod.snd_neg]

theorem ord_104 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    sum_109 (γ / γ') = sum_109 γ - sum_109 γ' := by
  rw [div_eq_mul_inv, ord_100 h (inv_ne_zero h'), order_inv_6,
    sub_eq_add_neg]

theorem ord_108 {γ : Γ} (h : γ ≠ 0) (n : ℕ) : sum_109 (γ ^ n) = n * sum_109 γ := by
  induction n with
  | zero => rw [pow_zero, ← WithZero.coe_one, secondary_value_eq_neg_snd]; simp
  | succ n ih =>
    rw [pow_succ, ord_100 (pow_ne_zero _ h) h, ih]
    push_cast
    ring

theorem lto_101 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : eta_100 γ < eta_100 γ') :
    γ < γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [real_coord_coe_lex, real_coord_coe_lex] at hl
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt]
  exact (Prod.Lex.toLex_lt_toLex (x := ofLex (Multiplicative.toAdd x))
    (y := ofLex (Multiplicative.toAdd y))).mpr (Or.inl hl)

theorem wei_122 {γ γ' : Γ} (h : γ ≠ 0) (hlt : γ < γ') (ho : sum_109 γ = sum_109 γ') :
    eta_100 γ < eta_100 γ' := by
  have h' : γ' ≠ 0 := (lt_of_le_of_lt zero_le hlt).ne'
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [secondary_value_eq_neg_snd, secondary_value_eq_neg_snd, neg_inj] at ho
  rw [real_coord_coe_lex, real_coord_coe_lex]
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt] at hlt
  rcases (Prod.Lex.toLex_lt_toLex (x := ofLex (Multiplicative.toAdd x))
    (y := ofLex (Multiplicative.toAdd y))).mp hlt with hlt | ⟨-, hlt⟩
  · exact hlt
  · exact absurd ho hlt.ne

theorem dir_101 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) {g h : F} (hgh : S.wei_121 g < S.wei_121 h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    rw [map_zero] at hgh
    exact not_lt_zero hgh
  have h_loc_7383 : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  rcases eq_or_ne g 0 with rfl | hg
  · rw [map_zero]
    exact zero_lt_iff.mpr h_loc_7383
  have h_loc_7995 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  apply lto_101 h_loc_7995 h_loc_7383
  rw [S.size, S.size]
  exact wei_122 ((Valuation.ne_zero_iff _).mpr hg) hgh (by rw [S.sum_compl_eq_zero_1, S.sum_compl_eq_zero_1])


theorem blo_105 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (b : Fin 4 → F) (X : Γ) (d : S.Dir) (κ : K) (hb : Com_101 D b) (hX : sum_109 X = 0)
    (hem : e721402 S.wei_121 b < 1) (h23 : S.wei_121 (b 2) = S.wei_121 (b 3))
    (hl : S.wei_121 (lam D b - algebraMap K F κ) < S.wei_121 (algebraMap K F κ))
    (hg : S.wei_121 (D (loc_100 b / b 3 ^ 8) / (loc_100 b / b 3 ^ 8) - algebraMap K F (8 * κ)) <
      S.wei_121 (algebraMap K F (8 * κ)))
    (hres : BasedComparisonFamily S d) (hd : S.w d (generic_fiber_trdeg_formula D b) = X ∨ sum_109 (o097893 (S.w d) b) = 0) : False := by
  have hcz : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have eva_108 := hb.ne
  obtain ⟨c, -, hc⟩ := hres
  have hlo_118 : b 1 / b 3 ≠ 0 := div_ne_zero (eva_108 1) (eva_108 3)
  have h_loc_7519 : loc_100 b ≠ 0 := sub_ne_zero.mpr hb.off.1
  have hne_106 : loc_100 b / b 3 ^ 8 ≠ 0 := div_ne_zero h_loc_7519 (pow_ne_zero _ (eva_108 3))
  have h_loc_22361 : D (b 1 / b 3) / (b 1 / b 3) = lam D b := by
    simp only [lam, exi_101, Derivation.leibniz_div, smul_eq_mul]
    field_simp
  have hκ : S.wei_121 (algebraMap K F κ) ≠ 0 := (lt_of_le_of_lt zero_le hl).ne'
  have h_loc_9582 : S.wei_121 (algebraMap K F (8 * κ)) = S.wei_121 4 * S.wei_121 2 * S.wei_121 (algebraMap K F κ) := by
    rw [map_mul, map_ofNat, show (8 : F) = 4 * 2 by norm_num, Valuation.map_mul,
      Valuation.map_mul]
  have h4 : S.wei_121 4 ≠ 0 := (Valuation.ne_zero_iff _).mpr (by norm_num)
  have h_ne_zero_520 : S.wei_121 (algebraMap K F (8 * κ)) ≠ 0 := by
    rw [h_loc_9582]
    exact mul_ne_zero (mul_ne_zero h4 ((Valuation.ne_zero_iff _).mpr two_ne_zero)) hκ
  have hm := (hc (b 1 / b 3) hlo_118).2 κ (by rw [h_loc_22361]; exact hl)
  have hG := (hc (loc_100 b / b 3 ^ 8) hne_106).2 (8 * κ) hg
  rcases hd with hd | hd
  · have h_diff_61 := dir_101 S d hl
    have homogeneous_pred : S.w d (lam D b) = S.w d (algebraMap K F κ) := by
      have e := Valuation.map_add_eq_of_lt_left (S.w d) h_diff_61
      rwa [add_sub_cancel] at e
    have h_le_6593 : lam D b ≠ 0 := by
      intro h0
      rw [h0, zero_sub, Valuation.map_neg] at hl
      exact lt_irrefl _ hl
    have h_loc_17390 : sum_109 (S.w d 2) = 0 := by
      have e := S.const d 2
      rwa [map_ofNat] at e
    have fde_100 : generic_fiber_trdeg_formula D b = lam D b ^ 2 * (loc_100 b / b 3 ^ 8) / (2 * (b 1 / b 3) ^ 4) := by
      have := eva_108 1
      have := eva_108 3
      unfold generic_fiber_trdeg_formula
      field_simp
    have nz : ∀ g : F, g ≠ 0 → S.w d g ≠ 0 := fun g hg => (Valuation.ne_zero_iff _).mpr hg
    have finite_criterion_of_specialization : sum_109 (S.w d (generic_fiber_trdeg_formula D b)) = 2 * sum_109 (S.w d (lam D b)) + sum_109 (S.w d (loc_100 b / b 3 ^ 8)) -
        (sum_109 (S.w d 2) + 4 * sum_109 (S.w d (b 1 / b 3))) := by
      rw [fde_100, map_div₀, map_mul, map_mul, map_pow, map_pow,
        ord_104 (mul_ne_zero (pow_ne_zero _ (nz _ h_le_6593)) (nz _ hne_106))
          (mul_ne_zero (nz _ two_ne_zero) (pow_ne_zero _ (nz _ hlo_118))),
        ord_100 (pow_ne_zero _ (nz _ h_le_6593)) (nz _ hne_106),
        ord_100 (nz _ two_ne_zero) (pow_ne_zero _ (nz _ hlo_118)),
        ord_108 (nz _ h_le_6593), ord_108 (nz _ hlo_118)]
      push_cast
      ring
    rw [hd, hX, homogeneous_pred, S.const d κ, h_loc_17390] at finite_criterion_of_specialization
    have h_le_351 : sum_109 (S.w d (loc_100 b / b 3 ^ 8)) = 4 * sum_109 (S.w d (b 1 / b 3)) := by linarith
    rw [h_le_351, h_loc_9582] at hG
    push_cast at hG
    rw [mul_assoc, Valuation.map_mul, hm] at hG
    rw [mul_right_comm (S.wei_121 4)] at hG
    have h2 : S.wei_121 2 = 1 :=
      mul_left_cancel₀ (mul_ne_zero h4 hκ) (hG.symm.trans (mul_one _).symm)
    have hs := S.small
    rw [Nat.cast_ofNat, h2] at hs
    exact lt_irrefl _ hs
  · have hpos : 0 < n746359 S.wei_121 b := lt_of_lt_of_le
      (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (eva_108 3)))
      (Finset.le_sup (f := fun i => S.wei_121 (b i)) (Finset.mem_univ 3))
    have h_loc_3235 : max (S.wei_121 (b 0)) (S.wei_121 (b 1)) < n746359 S.wei_121 b := by
      have e := hem
      unfold e721402 at e
      rwa [div_lt_one₀ hpos] at e
    have h_ne_zero_558 : n746359 S.wei_121 b = S.wei_121 (b 3) := by
      obtain ⟨i, -, hi⟩ :=
        Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => S.wei_121 (b i)
      have hi' : n746359 S.wei_121 b = S.wei_121 (b i) := hi
      fin_cases i
      · exact absurd hi' (ne_of_gt (lt_of_le_of_lt (le_max_left _ _) h_loc_3235))
      · exact absurd hi' (ne_of_gt (lt_of_le_of_lt (le_max_right _ _) h_loc_3235))
      · exact hi'.trans h23
      · exact hi'
    rw [h_ne_zero_558] at h_loc_3235
    have h0 : S.wei_121 (b 0) < S.wei_121 (b 3) := lt_of_le_of_lt (le_max_left _ _) h_loc_3235
    have h1 : S.wei_121 (b 1) < S.wei_121 (b 3) := lt_of_le_of_lt (le_max_right _ _) h_loc_3235
    have hbe : S.wei_121 (loc_100 b) < S.wei_121 (b 3 ^ 8) := by
      unfold loc_100
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
      · rw [map_pow, map_pow]
        exact pow_lt_pow_left₀ h0 zero_le (by norm_num)
      · rw [map_pow, map_pow]
        exact pow_lt_pow_left₀ h1 zero_le (by norm_num)
    have h_loc_14683 := dir_101 S d hbe
    have h_loc_17252 : S.w d (b 2) ≤ S.w d (b 3) := by
      have e : b 2 ^ 8 = b 3 ^ 8 + loc_100 b := by
        unfold loc_100
        linear_combination -hb.eq
      have differential_control_of_integrality : S.w d (b 2) ^ 8 = S.w d (b 3) ^ 8 := by
        rw [← map_pow, ← map_pow, e, Valuation.map_add_eq_of_lt_left _ h_loc_14683]
      by_contra hlt
      replace hlt := lt_of_not_ge hlt
      exact (pow_lt_pow_left₀ hlt zero_le (by norm_num : (8 : ℕ) ≠ 0)).ne' differential_control_of_integrality
    have h_loc_9285 : n746359 (S.w d) b = S.w d (b 3) := by
      refine le_antisymm (Finset.sup_le fun i _ => ?_)
        (Finset.le_sup (f := fun i => S.w d (b i)) (Finset.mem_univ 3))
      fin_cases i
      · exact (dir_101 S d h0).le
      · exact (dir_101 S d h1).le
      · exact h_loc_17252
      · exact le_rfl
    have hnb : o097893 (S.w d) b = S.w d (loc_100 b / b 3 ^ 8) := by
      unfold o097893
      rw [h_loc_9285, map_div₀, map_pow]
    rw [hnb] at hd
    rw [hd, Int.cast_zero, zero_mul, map_zero] at hG
    exact h_ne_zero_520 hG.symm

theorem lex_101 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    γ < γ' ↔ eta_100 γ < eta_100 γ' ∨ (eta_100 γ = eta_100 γ' ∧ sum_109 γ' < sum_109 γ) := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨u', rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, WithZero.coe_lt_coe]
  rw [← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, by omega⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, by omega⟩

theorem coo_103 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    eta_100 (γ * γ') = eta_100 γ + eta_100 γ' ∧ sum_109 (γ * γ') = sum_109 γ + sum_109 γ' := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨u', rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul]
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul]
  constructor
  · rfl
  · show -((ofLex (Multiplicative.toAdd u)).2 + (ofLex (Multiplicative.toAdd u')).2) = _
    ring

theorem eqo_103 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (h1 : eta_100 γ = eta_100 γ')
    (h2 : sum_109 γ = sum_109 γ') : γ = γ' := by
  rcases lt_trichotomy γ γ' with h3 | h3 | h3
  · rcases (lex_101 h h').mp h3 with h4 | ⟨-, h4⟩ <;> [linarith; omega]
  · exact h3
  · rcases (lex_101 h' h).mp h3 with h4 | ⟨-, h4⟩ <;> [linarith; omega]

def val_114 : Γ →*₀ Γ :=
  WithZero.map'
    { toFun := fun x => Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd x)).1, (0 : ℤ)))
      map_one' := rfl
      map_mul' := fun x y => by
        show Multiplicative.ofAdd (toLex (_, (0 : ℤ))) =
          Multiplicative.ofAdd (toLex (_ + _, 0 + 0))
        simp <;> rfl }

theorem value_projection_coe (x : Multiplicative (ℝ ×ₗ ℤ)) :
    val_114 (x : Γ) =
      ((Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd x)).1, (0 : ℤ))) :
        Multiplicative (ℝ ×ₗ ℤ)) : Γ) :=
  rfl

theorem monotone_value_group_endomorphism : Monotone val_114 := by
  intro γ γ' h
  rcases eq_or_ne γ 0 with rfl | h0
  · simp
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨u', rfl⟩ := WithZero.ne_zero_iff_exists.mp (ne_bot_of_le_ne_bot h0 h)
  rw [value_projection_coe, value_projection_coe, WithZero.coe_le_coe]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  rw [← Multiplicative.toAdd_le, toAdd_ofAdd, toAdd_ofAdd, Prod.Lex.le_iff]
  simp only [ofLex_toLex]
  rcases h with h | ⟨h, -⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, le_rfl⟩

theorem log_value_endomorphism (γ : Γ) :
    eta_100 (val_114 γ) = eta_100 γ ∧ sum_109 (val_114 γ) = 0 := by
  rcases eq_or_ne γ 0 with rfl | h0
  · simp [eta_100, sum_109]
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  rw [value_projection_coe]
  simp [eta_100, sum_109]

theorem end_100 {γ : Γ} (h : γ ≠ 0) :
    (γ < val_114 γ ↔ 0 < sum_109 γ) ∧ (val_114 γ < γ ↔ sum_109 γ < 0) ∧
      (val_114 γ = γ ↔ sum_109 γ = 0) := by
  have h' : val_114 γ ≠ 0 := by
    obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
    rw [value_projection_coe]; exact WithZero.coe_ne_zero
  obtain ⟨h1, h2⟩ := log_value_endomorphism γ
  refine ⟨?_, ?_, ?_⟩
  · rw [lex_101 h h', h1, h2]; constructor
    · rintro (h | ⟨-, h⟩) <;> [exact absurd h (lt_irrefl _); exact h]
    · intro h; exact Or.inr ⟨rfl, h⟩
  · rw [lex_101 h' h, h1, h2]; constructor
    · rintro (h | ⟨-, h⟩) <;> [exact absurd h (lt_irrefl _); exact h]
    · intro h; exact Or.inr ⟨rfl, h⟩
  · constructor
    · intro e; rw [← e, h2]
    · intro e; exact eqo_103 h' h h1 (h2.trans e.symm)


theorem val_134 {γ : Γ} (h : γ ≠ 0) : val_114 γ ≠ 0 := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  rw [value_projection_coe]; exact WithZero.coe_ne_zero

theorem map_110 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    val_114 (n746359 w b) = n746359 (w.map val_114 monotone_value_group_endomorphism) b := by
  unfold n746359
  rw [Finset.comp_sup_eq_sup_comp_of_is_total _ monotone_value_group_endomorphism (by simp)]
  rfl

theorem val_188 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    val_114 (e721402 w b) = e721402 (w.map val_114 monotone_value_group_endomorphism) b ∧
    val_114 (scaled_from_cols_weight_le w b) = scaled_from_cols_weight_le (w.map val_114 monotone_value_group_endomorphism) b ∧
    val_114 (o097893 w b) = o097893 (w.map val_114 monotone_value_group_endomorphism) b := by
  refine ⟨?_, ?_, ?_⟩
  · unfold e721402
    rw [map_div₀, map_110, Monotone.map_max monotone_value_group_endomorphism]
    rfl
  · unfold scaled_from_cols_weight_le
    rw [map_div₀, map_110, Monotone.map_min monotone_value_group_endomorphism,
      Monotone.map_max monotone_value_group_endomorphism, Monotone.map_max monotone_value_group_endomorphism]
    rfl
  · unfold o097893
    rw [map_div₀, map_pow, map_110]
    rfl

theorem dir_123 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) :
    S.wei_121.map val_114 monotone_value_group_endomorphism = S.wei_121 ∧
      (S.w d).map val_114 monotone_value_group_endomorphism = S.wei_121 := by
  have h0 : ∀ g, val_114 (S.wei_121 g) = S.wei_121 g := by
    intro g
    rcases eq_or_ne g 0 with rfl | hg
    · simp
    exact (end_100 ((Valuation.ne_zero_iff _).mpr hg)).2.2.mpr (S.sum_compl_eq_zero_1 g)
  refine ⟨Valuation.ext fun g => h0 g, Valuation.ext fun g => ?_⟩
  rw [Valuation.map_apply, ← h0 g]
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  have ha := (Valuation.ne_zero_iff (S.w d)).mpr hg
  have hb := (Valuation.ne_zero_iff S.wei_121).mpr hg
  exact eqo_103 (val_134 ha) (val_134 hb)
    (by rw [(log_value_endomorphism _).1, (log_value_endomorphism _).1, S.size])
    (by rw [(log_value_endomorphism _).2, (log_value_endomorphism _).2])

theorem blo_103 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    e721402 w b ≤ 1 := by
  unfold e721402
  rcases eq_or_ne (n746359 w b) 0 with h | h
  · rw [h, div_zero]; exact zero_le_one
  rw [div_le_one₀ (zero_lt_iff.mpr h)]
  exact max_le (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))
    (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1))

theorem exi_141 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (g : F) (X : Γ) (hX : X ≠ 0) (finite_criterion_of_specialization : sum_109 X = 0) (d : S.Dir) (h : S.w d g = X) :
    S.wei_121 g = X := by
  have hg : g ≠ 0 := by rintro rfl; simp at h; exact hX h.symm
  exact eqo_103 ((Valuation.ne_zero_iff _).mpr hg) hX (by rw [← h, S.size])
    (by rw [S.sum_compl_eq_zero_1, finite_criterion_of_specialization])

theorem squ_100 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (b : Fin 4 → F) (hb : ∀ k, b k ≠ 0) (h : SquareCornerBounds S.wei_121 b) (d : S.Dir) :
    SquareCornerBounds (S.w d) b := by
  unfold SquareCornerBounds at *
  by_contra hc
  have h1 := monotone_value_group_endomorphism (not_lt.mp hc)
  rw [map_mul, map_pow, (val_188 _ _).2.1, (val_188 _ _).2.2,
    ← Valuation.map_apply val_114 monotone_value_group_endomorphism (S.w d),
    (dir_123 S d).2] at h1
  exact absurd h (not_lt.mpr h1)


theorem tup_102 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    n746359 w b = max (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) := by
  unfold n746359
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
  simp [Finset.sup_insert, max_assoc]

theorem blo_107 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (h : scaled_from_cols_weight_le w b = 1) : e721402 w b = 1 := by
  refine le_antisymm (blo_103 w b) ?_
  rw [← h]
  unfold scaled_from_cols_weight_le e721402
  rw [div_eq_mul_inv, div_eq_mul_inv]
  first | (gcongr; exact min_le_left _ _) | gcongr

theorem not_103 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : b 0 ≠ 0) (h1 : e721402 w b < 1) (h2 : e721402 w (exi_116 b) < 1) : False := by
  have hN : n746359 w (exi_116 b) = n746359 w b := by
    rw [tup_102, tup_102]
    simp only [exi_116, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three]
    exact max_comm _ _
  unfold e721402 at h1 h2
  rw [hN] at h2
  have h : n746359 w b ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hb))
    (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)))
  rw [div_lt_one₀ (zero_lt_iff.mpr h)] at h1 h2
  have h3 := tup_102 w b
  simp only [exi_116, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three] at h2
  rcases max_choice (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) with h4 | h4
  · rw [h4] at h3; exact absurd h3 h1.ne'
  · rw [h4] at h3; exact absurd h3 h2.ne'

theorem dir_111 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (b : Fin 4 → F) (d : S.Dir) (h1 : e721402 S.wei_121 b = 1) (h : e721402 (S.w d) b < 1) :
    0 < sum_109 (e721402 (S.w d) b) := by
  have hr : val_114 (e721402 (S.w d) b) = 1 := by
    rw [(val_188 _ _).1, (dir_123 S d).2, h1]
  have h0 : e721402 (S.w d) b ≠ 0 := by
    intro h0; rw [h0, map_zero] at hr; exact zero_ne_one hr
  exact (end_100 h0).1.mp (hr ▸ h)

theorem pai_107 (hI : sub_100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K)
    (hz : z ^ 8 = -1) (i : Fin 3) (X L : Γ)
    (hme_100 : ∀ s, Com_101 D (max_101 s (pro_100 (algebraMap K F z) i a)))
    (h_mem_2241 : ∀ s, Flat S (max_101 s (pro_100 (algebraMap K F z) i a)) X ∧
      analytic_local_section_condition_1 S (max_101 s (pro_100 (algebraMap K F z) i a)) L)
    (hlt : X < S.wei_121 2 * L ^ 2)
    (h_cont_63 : ∀ s, TranslatedFrame S (max_101 s (pro_100 (algebraMap K F z) i a)) ∧
      scaled_from_cols_weight_le S.wei_121 (max_101 s (pro_100 (algebraMap K F z) i a)) = 1) :
    ∃ d1 d2 : S.Dir, d1 ≠ d2 ∧ 0 < sum_109 (e721402 (S.w d1) (max_101 false (pro_100 (algebraMap K F z) i a))) ∧
      0 < sum_109 (e721402 (S.w d2) (max_101 true (pro_100 (algebraMap K F z) i a))) ∧
      ∀ s, SquareCornerBounds S.wei_121 (max_101 s (pro_100 (algebraMap K F z) i a)) := by
  have hIn := fun s => (hI K F D S _ z X hz (hme_100 s) L (h_mem_2241 s).1 (h_mem_2241 s).2).2 hlt (h_cont_63 s).2
  obtain ⟨-, ⟨d1, h1⟩, ⟨d2, h2⟩⟩ := (hIn false).2 (h_cont_63 false).1
  have he : exi_116 (max_101 false (pro_100 (algebraMap K F z) i a)) =
      max_101 true (pro_100 (algebraMap K F z) i a) := by simp [max_101]
  rw [he] at h2
  refine ⟨d1, d2, ?_, dir_111 S _ d1 (blo_107 _ _ (h_cont_63 false).2) h1,
    dir_111 S _ d2 (blo_107 _ _ (h_cont_63 true).2) h2, fun s => (hIn s).1⟩
  intro h_diff_20
  rw [h_diff_20] at h1
  rw [← he] at h2
  exact not_103 _ _ ((hme_100 false).ne 0) h1 h2


theorem pro_101 {F : Type} [Field F] (L : List F) {n : ℕ} (x : Fin n → F)
    (hx : ∀ j, x j ∈ L) (eva_108 : ∀ j, x j ≠ 0) (k : Fin n → ℤ) (N : ℕ) (hN : ∑ j, |k j| ≤ N) :
    ∏ j, x j ^ k j ∈ bounded_multi_indices N L := by
  choose idx hidx using fun j => List.mem_iff_get.mp (hx j)
  have key : ∀ (c : F) (s : Finset (Fin n)), (∀ j ∈ s, x j = c) →
      ∏ j ∈ s, x j ^ k j = c ^ ∑ j ∈ s, k j := by
    intro c s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      intro h
      have hjc := h j (Finset.mem_insert_self j s)
      rw [Finset.prod_insert hj, Finset.sum_insert hj,
        ih (fun j' hj' => h j' (Finset.mem_insert_of_mem hj')), hjc, zpow_add₀ (hjc ▸ eva_108 j)]
  refine ⟨fun i => ∑ j with idx j = i, k j, fun i => ?_, ?_⟩
  · calc |∑ j with idx j = i, k j| ≤ ∑ j with idx j = i, |k j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |k j| := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => abs_nonneg _)
      _ ≤ N := hN
  · rw [← Finset.prod_fiberwise Finset.univ idx (fun j => x j ^ k j)]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hc : ∀ j ∈ Finset.univ.filter (fun j => idx j = i), x j = L.get i := by
      intro j hj
      rw [← hidx j, (Finset.mem_filter.mp hj).2]
    exact key _ _ hc


theorem val_116 {F : Type} [Field F] (v : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) :
    v ζ = 1 := by
  have h_loc_9582 : v ζ ^ 8 = 1 := by rw [← Valuation.map_pow, hζ, Valuation.map_neg, Valuation.map_one]
  rcases lt_trichotomy (v ζ) 1 with h | h | h
  · exact absurd h_loc_9582 (pow_lt_one₀ zero_le h (by norm_num)).ne
  · exact h
  · exact absurd h_loc_9582 (one_lt_pow₀ h (by norm_num)).ne'

theorem gen_109 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (h_loc_8592 : D ζ = 0)
    (ha : Com_101 D a) (δ : F → F) (q : Fin 3 × Bool) (hq : Com_101 D (exi_103 a ζ q)) :
    ∃ g ∈ valuation_monomial_lt_comparison D δ a ζ, ∀ v : Valuation F Γ, v (generic_fiber_trdeg_formula D (exi_103 a ζ q)) = v g := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have wed_100 := fun v => val_116 v ζ hζ
  have prime_measure_eq_1 : ζ ≠ 0 := by rintro rfl; norm_num at hζ
  obtain ⟨m, n, p, r, c, c1, curve_point_vanishing_of_fiber_hypotheses, hmn, mat_106, h1, h3, hc⟩ : ∃ (m n p r : Fin 4) (c c1 curve_point_vanishing_of_fiber_hypotheses : F), m ≠ n ∧
      exi_101 D (exi_103 a ζ q) 3 1 = c * exi_101 D a m n ∧ exi_103 a ζ q 1 = c1 * a p ∧ exi_103 a ζ q 3 = curve_point_vanishing_of_fiber_hypotheses * a r ∧
      ∀ v : Valuation F Γ, v c = 1 ∧ v c1 = 1 ∧ v curve_point_vanishing_of_fiber_hypotheses = 1 := by
    obtain ⟨i, s⟩ := q
    fin_cases i <;> cases s
    · exact ⟨3, 1, 1, 3, 1, 1, 1, by decide, by simp [exi_103, max_101, pro_100], by simp [exi_103, max_101, pro_100],
        by simp [exi_103, max_101, pro_100], fun v => by simp⟩
    · exact ⟨1, 3, 3, 1, 1, 1, 1, by decide, by simp [exi_103, max_101, pro_100, exi_116, exi_101],
        by simp [exi_103, max_101, pro_100, exi_116], by simp [exi_103, max_101, pro_100, exi_116], fun v => by simp⟩
    · exact ⟨3, 2, 2, 3, 1, 1, 1, by decide, by simp [exi_103, max_101, pro_100, exi_101],
        by simp [exi_103, max_101, pro_100], by simp [exi_103, max_101, pro_100], fun v => by simp⟩
    · exact ⟨2, 3, 3, 2, 1, 1, 1, by decide, by simp [exi_103, max_101, pro_100, exi_116, exi_101],
        by simp [exi_103, max_101, pro_100, exi_116], by simp [exi_103, max_101, pro_100, exi_116], fun v => by simp⟩
    · refine ⟨1, 3, 3, 1, ζ ^ 2, ζ, ζ, by decide, ?_, by simp [exi_103, max_101, pro_100],
        by simp [exi_103, max_101, pro_100], fun v => by simp [wed_100 v]⟩
      simp [exi_103, max_101, pro_100, exi_101, Derivation.leibniz, h_loc_8592]
      ring
    · refine ⟨3, 1, 1, 3, ζ ^ 2, ζ, ζ, by decide, ?_, by simp [exi_103, max_101, pro_100, exi_116],
        by simp [exi_103, max_101, pro_100, exi_116], fun v => by simp [wed_100 v]⟩
      simp [exi_103, max_101, pro_100, exi_116, exi_101, Derivation.leibniz, h_loc_8592]
      ring
  have hbe : loc_100 (exi_103 a ζ q) ≠ 0 := sub_ne_zero.mpr hq.off.1
  have hmem : ∀ j, ![2, a p, a r, exi_101 D a m n, loc_100 (exi_103 a ζ q)] j ∈ exists_finite_bihomogeneous_relations D δ a ζ := by
    intro j
    fin_cases j
    · simp [exists_finite_bihomogeneous_relations]
    · simp [exists_finite_bihomogeneous_relations]
      fin_cases p <;> simp
    · simp [exists_finite_bihomogeneous_relations]
      fin_cases r <;> simp
    · simp only [exists_finite_bihomogeneous_relations, List.mem_cons, List.mem_append, List.mem_ofFn, List.mem_flatMap,
        List.mem_finRange, true_and]
      simp
    · obtain ⟨i, s⟩ := q
      simp [exists_finite_bihomogeneous_relations]
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, if s then 2 else 0, Or.inl ?_⟩)))))
      cases s <;> simp [exi_103, max_101, tra_100]
  have eva_108 : ∀ j, ![2, a p, a r, exi_101 D a m n, loc_100 (exi_103 a ζ q)] j ≠ 0 := by
    intro j
    fin_cases j <;> simp [ha.ne, ha.mat_109 m n hmn, hbe]
  refine ⟨∏ j, ![2, a p, a r, exi_101 D a m n, loc_100 (exi_103 a ζ q)] j ^ ![(-1 : ℤ), -6, -6, 2, 1] j,
    pro_101 _ _ hmem eva_108 _ 200 (by simp [Fin.sum_univ_five]), fun v => ?_⟩
  obtain ⟨hc0, hc1, hc3⟩ := hc v
  have hn1 : c1 ≠ 0 := by rintro rfl; rw [map_zero] at hc1; exact zero_ne_one hc1
  have hn3 : curve_point_vanishing_of_fiber_hypotheses ≠ 0 := by rintro rfl; rw [map_zero] at hc3; exact zero_ne_one hc3
  have local_valuation_transfer_of_variable_family : generic_fiber_trdeg_formula D (exi_103 a ζ q) = c ^ 2 / (c1 ^ 6 * curve_point_vanishing_of_fiber_hypotheses ^ 6) *
      ∏ j, ![2, a p, a r, exi_101 D a m n, loc_100 (exi_103 a ζ q)] j ^ ![(-1 : ℤ), -6, -6, 2, 1] j := by
    unfold generic_fiber_trdeg_formula lam
    rw [mat_106, h1, h3]
    have := ha.ne p
    have := ha.ne r
    simp [Fin.prod_univ_five, zpow_neg]
    field_simp
    try ring
  rw [local_valuation_transfer_of_variable_family, map_mul, map_div₀, map_mul, map_pow, map_pow, map_pow, hc0, hc1, hc3]
  simp


theorem blo_102 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ k, b k ≠ 0) : e721402 w b ≠ 0 := by
  unfold e721402
  have h0 := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hb 0))
  have hm : max (w (b 0)) (w (b 1)) ≠ 0 := ne_of_gt (lt_of_lt_of_le h0 (le_max_left _ _))
  have hn : n746359 w b ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le h0 (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)))
  exact div_ne_zero hm hn

theorem com_112 {K F : Type} [Field K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1)
    (h_loc_8592 : D ζ = 0) (ha : Com_101 D a) (B : Set F) (C : Complex 2 K F D B fun δ => valuation_monomial_lt_comparison D δ a ζ)
    (X : Γ) (hX : X ≠ 0) (finite_criterion_of_specialization : sum_109 X = 0) (q : Fin 3 × Bool) (hq : Com_101 D (exi_103 a ζ q)) {x y : C.V}
    {d : (C.S x).Dir} {d' : (C.S y).Dir} (he : C.Edge ⟨x, d⟩ ⟨y, d'⟩)
    (h : (C.S x).w d (generic_fiber_trdeg_formula D (exi_103 a ζ q)) = X) : (C.S y).w d' (generic_fiber_trdeg_formula D (exi_103 a ζ q)) = X := by
  obtain ⟨-, len, -, hE⟩ := C.edge _ _ he
  obtain ⟨g, hg, wed_100⟩ := gen_109 D a ζ hζ h_loc_8592 ha ((C.S x).δ d) q hq
  obtain ⟨ho, hl, -⟩ := hE g hg
  rw [wed_100] at h ⊢
  have hg0 : g ≠ 0 := by rintro rfl; rw [map_zero] at h; exact hX h.symm
  have h_loc_7076 : sum_109 ((C.S y).w d' g) = 0 := by rw [ho, h, finite_criterion_of_specialization, neg_zero]
  exact eqo_103 ((Valuation.ne_zero_iff _).mpr hg0) hX (by rw [hl, h, finite_criterion_of_specialization]; simp)
    (by rw [h_loc_7076, finite_criterion_of_specialization])

theorem com_111 (hM : com_104) {K F : Type} [Field K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1)
    (ha : Com_101 D a) (B : Set F) (C : Complex 2 K F D B fun δ => valuation_monomial_lt_comparison D δ a ζ) (X : Γ)
    (hX : X ≠ 0) (finite_criterion_of_specialization : sum_109 X = 0) (h_loc_8592 : D ζ = 0) (q : Fin 3 × Bool) (hq : Com_101 D (exi_103 a ζ q))
    {x y : C.V}
    {d : (C.S x).Dir} {d' : (C.S y).Dir} (he : C.Edge ⟨x, d⟩ ⟨y, d'⟩) :
    sum_109 (e721402 ((C.S y).w d') (exi_103 a ζ q)) = -sum_109 (e721402 ((C.S x).w d) (exi_103 a ζ q)) ∧
      (0 < sum_109 (e721402 ((C.S x).w d) (exi_103 a ζ q)) →
        e721402 (C.S y).wei_121 (exi_103 a ζ q) < e721402 (C.S x).wei_121 (exi_103 a ζ q)) ∧
      (sum_109 (e721402 ((C.S x).w d) (exi_103 a ζ q)) < 0 →
        e721402 (C.S x).wei_121 (exi_103 a ζ q) < e721402 (C.S y).wei_121 (exi_103 a ζ q)) ∧
      (SquareCornerBounds ((C.S x).w d) (exi_103 a ζ q) → SquareCornerBounds ((C.S y).w d') (exi_103 a ζ q)) ∧
      ((C.S x).w d (generic_fiber_trdeg_formula D (exi_103 a ζ q)) = X → (C.S y).w d' (generic_fiber_trdeg_formula D (exi_103 a ζ q)) = X) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨-, len, hlen, hE⟩ := C.edge _ _ he
  have hT : ∀ g ∈ valuation_monomial_lt_comparison D ((C.S x).δ d) a ζ, ((C.S x).w d g ≤ 1 ↔ (C.S y).w d' g ≤ 1) :=
    fun g hg => (hE g hg).2.2
  obtain ⟨-, hq'⟩ := hM K F D ((C.S x).w d) ((C.S y).w d') ((C.S x).δ d) a ζ hζ ha hT
  obtain ⟨-, log_size_le, hf⟩ := hq' q
  obtain ⟨g, hg, h1, h2⟩ := hf _ (Set.mem_insert _ _)
  beta_reduce at h1 h2
  have h_loc_1514 : g ∈ valuation_monomial_lt_comparison D ((C.S x).δ d) a ζ := by
    obtain ⟨e, lie_bracket_eq_zero_of_ne, rfl⟩ := hg
    exact ⟨e, fun k => (lie_bracket_eq_zero_of_ne k).trans (by norm_num), rfl⟩
  obtain ⟨ho, hl, -⟩ := hE g h_loc_1514
  have complex_of_rooted_direction_system : e721402 (C.S x).wei_121 (exi_103 a ζ q) = val_114 (e721402 ((C.S x).w d) (exi_103 a ζ q)) := by
    rw [(val_188 _ _).1, (dir_123 _ d).2]
  have exists_residue_unit_generator : e721402 (C.S y).wei_121 (exi_103 a ζ q) = val_114 (e721402 ((C.S y).w d') (exi_103 a ζ q)) := by
    rw [(val_188 _ _).1, (dir_123 _ d').2]
  have mem_succ_of_bounded_iteration := val_134 (blo_102 ((C.S x).w d) _ hq.ne)
  have ny := val_134 (blo_102 ((C.S y).w d') _ hq.ne)
  have hlg : eta_100 (val_114 (e721402 ((C.S y).w d') (exi_103 a ζ q))) =
      eta_100 (val_114 (e721402 ((C.S x).w d) (exi_103 a ζ q))) -
        len * sum_109 (e721402 ((C.S x).w d) (exi_103 a ζ q)) := by
    rw [(log_value_endomorphism _).1, (log_value_endomorphism _).1, h1, h2, hl]
  refine ⟨by rw [h1, h2, ho], fun hp => ?_, fun hn => ?_, log_size_le.mp,
    com_112 D a ζ hζ h_loc_8592 ha B C X hX finite_criterion_of_specialization q hq he⟩
  · rw [complex_of_rooted_direction_system, exists_residue_unit_generator, lex_101 ny mem_succ_of_bounded_iteration]
    left
    rw [hlg]
    have : (0 : ℝ) < len * sum_109 (e721402 ((C.S x).w d) (exi_103 a ζ q)) := mul_pos hlen (by exact_mod_cast hp)
    linarith
  · rw [complex_of_rooted_direction_system, exists_residue_unit_generator, lex_101 mem_succ_of_bounded_iteration ny]
    left
    rw [hlg]
    have : len * sum_109 (e721402 ((C.S x).w d) (exi_103 a ζ q)) < 0 :=
      mul_neg_of_pos_of_neg hlen (by exact_mod_cast hn)
    linarith


theorem pai_108 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hb : ∀ k, b k ≠ 0) (h4 : w 4 ≤ 1)
    (hN : SquareCornerBounds w b) (hem : e721402 w b < 1) : e721402 w b = w (b 0 / b 3) := by
  have h0 := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hb 0))
  have hA := tup_102 w b
  have hn : n746359 w b ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le h0 (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)))
  have hlt : max (w (b 0)) (w (b 1)) < n746359 w b := by
    unfold e721402 at hem; rwa [div_lt_one₀ (zero_lt_iff.mpr hn)] at hem
  have h23 : n746359 w b = max (w (b 2)) (w (b 3)) := by
    rcases max_choice (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) with h | h
    · rw [h] at hA; exact absurd hA hlt.ne'
    · rw [h] at hA; exact hA
  have aev_102 : scaled_from_cols_weight_le w b = e721402 w b := by
    unfold scaled_from_cols_weight_le e721402; rw [min_eq_left (h23 ▸ hlt.le)]
  have hbe : w (loc_100 b) < max (w (b 0)) (w (b 1)) ^ 8 := by
    unfold SquareCornerBounds o097893 at hN
    rw [aev_102] at hN; unfold e721402 at hN
    rw [div_lt_iff₀ (zero_lt_iff.mpr (pow_ne_zero 8 hn)), div_pow, mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero 8 hn)] at hN
    exact lt_of_lt_of_le hN (mul_le_of_le_one_left zero_le h4)
  have hei_103 : w (b 0) = w (b 1) := by
    by_contra eva_108
    rcases lt_or_gt_of_ne eva_108 with h | h
    · have h_loc_9582 : w (b 0 ^ 8) < w (b 1 ^ 8) := by
        rw [Valuation.map_pow, Valuation.map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      have := Valuation.map_sub_eq_of_lt_right w h_loc_9582
      unfold loc_100 at hbe; rw [this, Valuation.map_pow, max_eq_right h.le] at hbe
      exact lt_irrefl _ hbe
    · have h_loc_9582 : w (b 1 ^ 8) < w (b 0 ^ 8) := by
        rw [Valuation.map_pow, Valuation.map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      have := Valuation.map_sub_eq_of_lt_left w h_loc_9582
      unfold loc_100 at hbe; rw [this, Valuation.map_pow, max_eq_left h.le] at hbe
      exact lt_irrefl _ hbe
  have h_loc_18397 : loc_100 b = b 2 ^ 8 - b 3 ^ 8 := by unfold loc_100; linear_combination heq
  have hm : max (w (b 0)) (w (b 1)) ^ 8 < n746359 w b ^ 8 := pow_lt_pow_left₀ hlt zero_le (by norm_num)
  have h_loc_18508 : w (b 2) = w (b 3) := by
    by_contra eva_108
    rw [h_loc_18397] at hbe
    rcases lt_or_gt_of_ne eva_108 with h | h
    · have h_loc_9582 : w (b 2 ^ 8) < w (b 3 ^ 8) := by
        rw [Valuation.map_pow, Valuation.map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [Valuation.map_sub_eq_of_lt_right w h_loc_9582, Valuation.map_pow] at hbe
      rw [h23, max_eq_right h.le] at hm
      exact lt_asymm hbe hm
    · have h_loc_9582 : w (b 3 ^ 8) < w (b 2 ^ 8) := by
        rw [Valuation.map_pow, Valuation.map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [Valuation.map_sub_eq_of_lt_left w h_loc_9582, Valuation.map_pow] at hbe
      rw [h23, max_eq_left h.le] at hm
      exact lt_asymm hbe hm
  unfold e721402
  rw [h23, hei_103, h_loc_18508, max_self, max_self, ← hei_103, Valuation.map_div]

theorem cor_109 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (b : Fin 4 → F) (hb : Com_101 D b) (hN : SquareCornerBounds S.wei_121 b) (hem : e721402 S.wei_121 b < 1)
    (d : S.Dir) (hd : sum_109 (e721402 (S.w d) b) ≠ 0) :
    ∃ d', sum_109 (e721402 (S.w d') b) * sum_109 (e721402 (S.w d) b) < 0 := by
  have key : ∀ e, e721402 (S.w e) b = S.w e (b 0 / b 3) := by
    intro e
    have hN' := squ_100 S b hb.ne hN e
    have hr : val_114 (e721402 (S.w e) b) = e721402 S.wei_121 b := by
      rw [(val_188 _ _).1, (dir_123 S e).2]
    have h_loc_3235 : e721402 (S.w e) b < 1 := by
      by_contra hc
      have := monotone_value_group_endomorphism (not_lt.mp hc)
      rw [map_one, hr] at this
      exact absurd hem (not_lt.mpr this)
    have h2 : S.w e 2 < 1 := by
      by_contra hc
      have := monotone_value_group_endomorphism (not_lt.mp hc)
      rw [map_one, ← Valuation.map_apply val_114 monotone_value_group_endomorphism (S.w e),
        (dir_123 S e).2] at this
      exact absurd (by simpa using S.small) (not_lt.mpr this)
    have h4 : S.w e 4 ≤ 1 := by
      have : (4 : F) = 2 * 2 := by norm_num
      rw [this, map_mul]; exact mul_le_one' h2.le h2.le
    exact pai_108 (S.w e) b hb.eq hb.ne h4 hN' h_loc_3235
  have hs := S.sum (b 0 / b 3)
  have hf : Function.HasFiniteSupport fun e => sum_109 (S.w e (b 0 / b 3)) := S.fin _
  simp only [key] at hd ⊢
  by_contra hc
  push Not at hc
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · have szp_100 : ∀ e, 0 ≤ -sum_109 (S.w e (b 0 / b 3)) := fun e => by nlinarith [hc e]
    have hf' : Function.HasFiniteSupport fun e => -sum_109 (S.w e (b 0   / b 3)) := by
      simpa [Function.HasFiniteSupport] using hf
    have := finsum_pos szp_100 ⟨d, by linarith⟩ hf'
    rw [finsum_neg_distrib, hs] at this
    simp at this
  · have szp_100 : ∀ e, 0 ≤ sum_109 (S.w e (b 0 / b 3)) := fun e => by nlinarith [hc e]
    have := finsum_pos szp_100 ⟨d, hpos⟩ hf
    rw [hs] at this
    exact lt_irrefl _ this


theorem max_104 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (b : Fin 4 → F) (hb : ∀ k, b k ≠ 0) (j : Fin 4) (hj : j = 0 ∨ j = 1)
    (hjm : S.wei_121 (b j) = n746359 S.wei_121 b)
    (hr : ∀ k, ∃ c : K, S.wei_121 (b k / b j - algebraMap K F c) < 1) (e : S.Dir) :
    e721402 (S.w e) b = 1 := by
  have hlo_150 : ∀ g, val_114 (S.w e g) = S.wei_121 g := fun g => by
    rw [← Valuation.map_apply val_114 monotone_value_group_endomorphism (S.w e),
      (dir_123 S e).2]
  have h_le_7686 : S.w e (b j) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hb j)
  have hle : ∀ k, S.w e (b k) ≤ S.w e (b j) := by
    intro k
    obtain ⟨c, hc⟩ := hr k
    have hr' : S.w e (b k / b j - algebraMap K F c) < 1 := by
      by_contra h
      have := monotone_value_group_endomorphism (not_lt.mp h)
      rw [map_one, hlo_150] at this
      exact absurd hc (not_lt.mpr this)
    have hkj : S.wei_121 (b k / b j) ≤ 1 := by
      rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hb j))),
        hjm]
      exact Finset.le_sup (f := fun i => S.wei_121 (b i)) (Finset.mem_univ k)
    have hc1 : S.wei_121 (algebraMap K F c) ≤ 1 := by
      by_contra h
      have h' := lt_trans hc (not_le.mp h)
      have : b k / b j = algebraMap K F c + (b k / b j - algebraMap K F c) := by ring
      rw [this, Valuation.map_add_eq_of_lt_left _ h'] at hkj
      exact absurd hkj h
    have hce : S.w e (algebraMap K F c) ≤ 1 := by
      rcases eq_or_ne c 0 with rfl | hc0
      · simp
      have eva_108 : S.w e (algebraMap K F c) ≠ 0 :=
        (Valuation.ne_zero_iff _).mpr ((map_ne_zero _).mpr hc0)
      rw [← (end_100 eva_108).2.2.mpr (S.const e c), hlo_150]
      exact hc1
    have hq : S.w e (b k / b j) ≤ 1 := by
      have : b k / b j = algebraMap K F c + (b k / b j - algebraMap K F c) := by ring
      rw [this]
      exact le_trans (Valuation.map_add _ _ _) (max_le hce hr'.le)
    rwa [Valuation.map_div, div_le_one₀ (zero_lt_iff.mpr h_le_7686)] at hq
  have hn : n746359 (S.w e) b = S.w e (b j) :=
    le_antisymm (Finset.sup_le fun k _ => hle k)
      (Finset.le_sup (f := fun i => S.w e (b i)) (Finset.mem_univ j))
  have hm : max (S.w e (b 0)) (S.w e (b 1)) = S.w e (b j) := by
    refine le_antisymm (max_le (hle 0) (hle 1)) ?_
    rcases hj with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  unfold e721402
  rw [hm, hn, div_self h_le_7686]

theorem non_100 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (a b : Fin 4 → F) (ha : ∀ k, a k ≠ 0) (h_cont_63 : ¬ TranslatedFrame S a) (π : Fin 4 → Fin 4)
    (hπ : Function.Surjective π) (u : Fin 4 → K) (hu : ∀ k, S.wei_121 (algebraMap K F (u k)) = 1)
    (hb : ∀ k, b k = algebraMap K F (u k) * a (π k)) (j : Fin 4) (hj : S.wei_121 (b j) = n746359 S.wei_121 b) :
    ∀ k, ∃ c : K, S.wei_121 (b k / b j - algebraMap K F c) < 1 := by
  have hwb : ∀ k, S.wei_121 (b k) = S.wei_121 (a (π k)) := fun k => by rw [hb, map_mul, hu, one_mul]
  have hn : n746359 S.wei_121 b = n746359 S.wei_121 a := by
    unfold n746359
    refine le_antisymm (Finset.sup_le fun k _ => ?_) (Finset.sup_le fun k _ => ?_)
    · rw [hwb]; exact Finset.le_sup (f := fun i => S.wei_121 (a i)) (Finset.mem_univ _)
    · obtain ⟨k', rfl⟩ := hπ k
      rw [← hwb]; exact Finset.le_sup (f := fun i => S.wei_121 (b i)) (Finset.mem_univ _)
  have hj' : S.wei_121 (a (π j)) = n746359 S.wei_121 a := by rw [← hwb, hj, hn]
  intro k
  unfold TranslatedFrame at h_cont_63
  push Not at h_cont_63
  obtain ⟨c, hc⟩ := h_cont_63 (π j) (π k) hj'
  have h_loc_14599 : algebraMap K F (u j) ≠ 0 := by
    intro h; have := hu j; rw [h, map_zero] at this; exact zero_ne_one this
  have h_ne_zero_456 : u j ≠ 0 := fun h => h_loc_14599 (by rw [h, map_zero])
  refine ⟨u k / u j * c, ?_⟩
  have : b k / b j - algebraMap K F (u k / u j * c) =
      algebraMap K F (u k) / algebraMap K F (u j) * (a (π k) / a (π j) - algebraMap K F c) := by
    rw [hb, hb, map_mul, map_div₀]
    field_simp [ha (π j)]
  rw [this, map_mul, map_div₀, hu, hu, div_one, one_mul]
  exact hc

theorem non_103 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (ha : Com_101 D a) (i : Fin 3)
    (s : Bool) (h_cont_63 : ¬ TranslatedFrame S a) (h1 : e721402 S.wei_121 (max_101 s (pro_100 (algebraMap K F z) i a)) = 1)
    (d : S.Dir) : sum_109 (e721402 (S.w d) (max_101 s (pro_100 (algebraMap K F z) i a))) = 0 := by
  have coordinate_height_bound_one : S.wei_121 (algebraMap K F z) = 1 := by
    have h_loc_9582 : S.wei_121 (algebraMap K F z) ^ 8 = 1 := by
      rw [← Valuation.map_pow, ← map_pow, hz, map_neg, map_one, Valuation.map_neg,
        Valuation.map_one]
    rcases lt_trichotomy (S.wei_121 (algebraMap K F z)) 1 with h | h | h
    · exact absurd h_loc_9582 (pow_lt_one₀ zero_le h (by norm_num)).ne
    · exact h
    · exact absurd h_loc_9582 (one_lt_pow₀ h (by norm_num)).ne'
  set b := max_101 s (pro_100 (algebraMap K F z) i a) with h_arg_12842
  have key : ∃ (π : Fin 4 → Fin 4) (u : Fin 4 → K), Function.Surjective π ∧
      (∀ k, S.wei_121 (algebraMap K F (u k)) = 1) ∧ ∀ k, b k = algebraMap K F (u k) * a (π k) := by
    fin_cases i <;> cases s
    · exact ⟨![0, 1, 2, 3], ![1, 1, 1, 1], by decide, fun k => by fin_cases k <;> simp,
        fun k => by fin_cases k <;> simp [h_arg_12842, max_101, pro_100]⟩
    · exact ⟨![2, 3, 0, 1], ![1, 1, 1, 1], by decide, fun k => by fin_cases k <;> simp,
        fun k => by fin_cases k <;> simp [h_arg_12842, max_101, pro_100, exi_116]⟩
    · exact ⟨![0, 2, 1, 3], ![1, 1, 1, 1], by decide, fun k => by fin_cases k <;> simp,
        fun k => by fin_cases k <;> simp [h_arg_12842, max_101, pro_100]⟩
    · exact ⟨![1, 3, 0, 2], ![1, 1, 1, 1], by decide, fun k => by fin_cases k <;> simp,
        fun k => by fin_cases k <;> simp [h_arg_12842, max_101, pro_100, exi_116]⟩
    · exact ⟨![0, 3, 2, 1], ![1, z, 1, z], by decide, fun k => by fin_cases k <;> simp [coordinate_height_bound_one],
        fun k => by fin_cases k <;> simp [h_arg_12842, max_101, pro_100]⟩
    · exact ⟨![2, 1, 0, 3], ![1, z, 1, z], by decide, fun k => by fin_cases k <;> simp [coordinate_height_bound_one],
        fun k => by fin_cases k <;> simp [h_arg_12842, max_101, pro_100, exi_116]⟩
  obtain ⟨π, u, hπ, hu, hb⟩ := key
  have hne_101 : ∀ k, b k ≠ 0 := by
    intro k h
    rw [hb] at h
    rcases mul_eq_zero.mp h with h | h
    · have := hu k; rw [h, map_zero] at this; exact zero_ne_one this
    · exact ha.ne _ h
  have hmax : ∃ j : Fin 4, (j = 0 ∨ j = 1) ∧ S.wei_121 (b j) = n746359 S.wei_121 b := by
    have hn : n746359 S.wei_121 b ≠ 0 := ne_of_gt (lt_of_lt_of_le
      (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hne_101 0)))
      (Finset.le_sup (f := fun i => S.wei_121 (b i)) (Finset.mem_univ 0)))
    have he : max (S.wei_121 (b 0)) (S.wei_121 (b 1)) = n746359 S.wei_121 b := by
      unfold e721402 at h1; rwa [div_eq_one_iff_eq hn] at h1
    rcases max_choice (S.wei_121 (b 0)) (S.wei_121 (b 1)) with h | h
    · exact ⟨0, Or.inl rfl, h ▸ he⟩
    · exact ⟨1, Or.inr rfl, h ▸ he⟩
  obtain ⟨j, hj, hjm⟩ := hmax
  have hem := max_104 S b hne_101 j hj hjm
    (non_100 S a b ha.ne h_cont_63 π hπ u hu hb j hjm) d
  rw [hem]
  first | (simp [sum_109]; rfl) | simp [sum_109]

theorem lto_103 {X c e e' L : Γ} (hX : X ≠ 0) (h : X = c * e ^ 4 * L ^ 2)
    (he : e < e') :
    X < c * e' ^ 4 * L ^ 2 := by
  have hc : c ≠ 0 := by rintro rfl; simp at h; exact hX h
  have hL : L ≠ 0 := by rintro rfl; simp at h; exact hX h
  rw [h]
  have h4 : e ^ 4 < e' ^ 4 := pow_lt_pow_left₀ he zero_le (by norm_num)
  have hc' : 0 < c := zero_lt_iff.mpr hc
  have hL' : 0 < L ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hL)
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h4 hc') hL'

theorem lto_100 {X c e e' L : Γ} (h : X < c * e ^ 4 * L ^ 2) (he : e ≤ e') :
    X < c * e' ^ 4 * L ^ 2 := lt_of_lt_of_le h (by gcongr)

theorem fin_101 {V : Type} [Finite V] {β : Type} [LinearOrder β] (f : V → β)
    (P : V → Prop) (h : ∀ x, (∀ y, f y < f x → P y) → P x) : ∀ x, P x := by
  have wf : WellFounded (fun y x : V => f y < f x) := by
    have : IsTrans V (fun y x : V => f y < f x) := ⟨fun _ _ _ h1 h2 => h1.trans h2⟩
    have : Std.Irrefl (fun y x : V => f y < f x) := ⟨fun _ h => lt_irrefl _ h⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  intro x
  exact wf.induction x h


theorem cor_101 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {B : Set F} {T : (F → F) → Set F} (C : Complex 2 K F D B T) (H : Core C) (a : Fin 4 → F)
    (b : Bool → Fin 4 → F)
    (X L : Γ) (hX : X ≠ 0) (h2 : ∀ x y, (C.S x).wei_121 2 = (C.S y).wei_121 2)
    (exists_square_parameter_configuration : ∀ s x y (d : (C.S x).Dir) (d' : (C.S y).Dir), C.Edge ⟨x, d⟩ ⟨y, d'⟩ →
      sum_109 (e721402 ((C.S y).w d') (b s)) = -sum_109 (e721402 ((C.S x).w d) (b s)) ∧
      (0 < sum_109 (e721402 ((C.S x).w d) (b s)) → e721402 (C.S y).wei_121 (b s) < e721402 (C.S x).wei_121 (b s)) ∧
      (sum_109 (e721402 ((C.S x).w d) (b s)) < 0 → e721402 (C.S x).wei_121 (b s) < e721402 (C.S y).wei_121 (b s)) ∧
      (SquareCornerBounds ((C.S x).w d) (b s) → SquareCornerBounds ((C.S y).w d') (b s)) ∧
      ((C.S x).w d (generic_fiber_trdeg_formula D (b s)) = X → (C.S y).w d' (generic_fiber_trdeg_formula D (b s)) = X))
    (h_loc_19363 : ∀ s x (d : (C.S x).Dir), 0 < sum_109 (e721402 ((C.S x).w d) (b s)) → ∃ e', C.Edge ⟨x, d⟩ e')
    (h_le_937 : ∀ s x (d : (C.S x).Dir), SquareCornerBounds ((C.S x).w d) (b s) → sum_109 (e721402 ((C.S x).w d) (b s)) < 0 →
      ∃ e', C.Edge ⟨x, d⟩ e')
    (h_loc_19040 : ∀ s x, SquareCornerBounds (C.S x).wei_121 (b s) → ∀ d, SquareCornerBounds ((C.S x).w d) (b s))
    (h_loc_12630 : ∀ s x, SquareCornerBounds (C.S x).wei_121 (b s) → e721402 (C.S x).wei_121 (b s) < 1 → ∀ d,
      sum_109 (e721402 ((C.S x).w d) (b s)) ≠ 0 →
        ∃ d', sum_109 (e721402 ((C.S x).w d') (b s)) * sum_109 (e721402 ((C.S x).w d) (b s)) < 0)
    (h_arg_13443 : ∀ s x, ¬ TranslatedFrame (C.S x) a → e721402 (C.S x).wei_121 (b s) = 1 →
      ∀ d, sum_109 (e721402 ((C.S x).w d) (b s)) = 0)
    (hle : ∀ s x, e721402 (C.S x).wei_121 (b s) ≤ 1)
    (h_loc_16435 : ∀ s x d0, e721402 (C.S x).wei_121 (b s) < 1 → ¬ SquareCornerBounds (C.S x).wei_121 (b s) →
      SquareCornerBounds ((C.S x).w d0) (b s) →
      X = (C.S x).wei_121 2 * e721402 (C.S x).wei_121 (b s) ^ 4 * L ^ 2 ∧
      ((∃ d, (SquareCornerBounds ((C.S x).w d) (b s) ∧ sum_109 (e721402 ((C.S x).w d) (b s)) < 0) ∧
          (C.S x).w d (generic_fiber_trdeg_formula D (b s)) = X) ∨
        ∃ d d', d ≠ d' ∧ (SquareCornerBounds ((C.S x).w d) (b s) ∧ sum_109 (e721402 ((C.S x).w d) (b s)) < 0) ∧
          (SquareCornerBounds ((C.S x).w d') (b s) ∧ sum_109 (e721402 ((C.S x).w d') (b s)) < 0)))
    (h_arg_1044 : ∀ s x, SquareCornerBounds (C.S x).wei_121 (b s) →
      (C.S x).wei_121 (generic_fiber_trdeg_formula D (b s)) < X ∨ ∀ d, (C.S x).w d (generic_fiber_trdeg_formula D (b s)) = X)
    (h_le_1708 : ∀ s x, TranslatedFrame (C.S x) a → (C.S x).wei_121 (generic_fiber_trdeg_formula D (b s)) < X)
    (hw0 : ∀ s x d, (C.S x).w d (generic_fiber_trdeg_formula D (b s)) = X → (C.S x).wei_121 (generic_fiber_trdeg_formula D (b s)) = X)
    (hsplit : ∀ x, TranslatedFrame (C.S x) a → ∃ d1 d2 : (C.S x).Dir, d1 ≠ d2 ∧
      0 < sum_109 (e721402 ((C.S x).w d1) (b false)) ∧
      0 < sum_109 (e721402 ((C.S x).w d2) (b true)) ∧ ∀ s, SquareCornerBounds (C.S x).wei_121 (b s))
    (h_loc_3923 : ∃ x, TranslatedFrame (C.S x) a) :
    ∃ x s, ∃ d0 : (C.S x).Dir, e721402 (C.S x).wei_121 (b s) < 1 ∧ ¬ SquareCornerBounds (C.S x).wei_121 (b s) ∧
      SquareCornerBounds ((C.S x).w d0) (b s) ∧ ∀ d, admissible_direction (C.S x) (b s) d → BasedComparisonFamily (C.S x) d := by
  have hfin : Finite C.V := C.finite
  have fde_100 : ∀ s x, (∃ d, 0 < sum_109 (e721402 ((C.S x).w d) (b s)) ∧ SquareCornerBounds ((C.S x).w d) (b s) ∧
      (C.S x).w d (generic_fiber_trdeg_formula D (b s)) = X) →
      X < (C.S x).wei_121 2 * e721402 (C.S x).wei_121 (b s) ^ 4 * L ^ 2 → False := by
    intro s
    refine fin_101 (fun x => OrderDual.toDual (e721402 (C.S x).wei_121 (b s))) _ ?_
    rintro x IH ⟨d, hd, hN, h_mem_1673⟩ hlt
    have hw := hw0 s x d h_mem_1673
    rcases (hle s x).lt_or_eq with hem | hem
    · by_cases lie_103 : SquareCornerBounds (C.S x).wei_121 (b s)
      · rcases h_arg_1044 s x lie_103 with h | h
        · exact absurd hw h.ne
        · obtain ⟨d', hd'⟩ := h_loc_12630 s x lie_103 hem d hd.ne'
          have hneg : sum_109 (e721402 ((C.S x).w d') (b s)) < 0 := by
            by_contra hc; have := not_lt.mp hc; nlinarith
          obtain ⟨e', lie_bracket_eq_zero_of_ne⟩ := h_le_937 s x d' (h_loc_19040 s x lie_103 d') hneg
          obtain ⟨finite_criterion_of_specialization, -, height_linear_forms_le, hNe, hXe⟩ := exists_square_parameter_configuration s x e'.1 d' e'.2 lie_bracket_eq_zero_of_ne
          exact IH e'.1 (OrderDual.toDual_lt_toDual.mpr (height_linear_forms_le hneg))
            ⟨e'.2, by rw [finite_criterion_of_specialization]; omega, hNe (h_loc_19040 s x lie_103 d'), hXe (h d')⟩
            (lto_100 (h2 e'.1 x ▸ hlt) (height_linear_forms_le hneg).le)
      · have := (h_loc_16435 s x d hem lie_103 hN).1
        exact lt_irrefl _ (this ▸ hlt)
    · by_cases h_cont_63 : TranslatedFrame (C.S x) a
      · exact absurd hw (h_le_1708 s x h_cont_63).ne
      · have := h_arg_13443 s x h_cont_63 hem d
        omega
  have transformed_vector_eigenvalue : ∀ s y, ¬ H.core y → e721402 (C.S y).wei_121 (b s) < 1 → sum_109 (e721402 ((C.S y).w (H.up y)) (b s)) < 0 →
      SquareCornerBounds ((C.S y).w (H.up y)) (b s) → ∃ r, ¬ H.core r ∧ H.height r ≤ H.height y ∧
      e721402 (C.S r).wei_121 (b s) < 1 ∧ ¬ SquareCornerBounds (C.S r).wei_121 (b s) ∧ ∃ d0, SquareCornerBounds ((C.S r).w d0) (b s) := by
    intro s
    refine fin_101 H.height _ ?_
    intro y IH hc hem hu h_le_634
    by_cases lie_103 : SquareCornerBounds (C.S y).wei_121 (b s)
    · obtain ⟨d, hd⟩ := h_loc_12630 s y lie_103 hem (H.up y) hu.ne
      have hpos : 0 < sum_109 (e721402 ((C.S y).w d) (b s)) := by
        by_contra h; have := not_lt.mp h; nlinarith
      obtain ⟨e', lie_bracket_eq_zero_of_ne⟩ := h_loc_19363 s y d hpos
      rcases H.side _ _ lie_bracket_eq_zero_of_ne with ⟨hc', hu', hh⟩ | ⟨-, hdu⟩ | ⟨h_mem_2362, -⟩
      · obtain ⟨finite_criterion_of_specialization, hdn, -, hNe, -⟩ := exists_square_parameter_configuration s y e'.1 d e'.2 lie_bracket_eq_zero_of_ne
        rw [hu'] at finite_criterion_of_specialization hNe
        obtain ⟨r, hr1, rea_104, hlo_128⟩ := IH e'.1 hh hc' ((hdn hpos).trans hem) (by rw [finite_criterion_of_specialization]; omega)
          (hNe (h_loc_19040 s y lie_103 d))
        exact ⟨r, hr1, rea_104.trans hh.le, hlo_128⟩
      · have h_loc_10788 : d = H.up y := hdu
        rw [h_loc_10788] at hpos; omega
      · exact absurd h_mem_2362 hc
    · exact ⟨y, hc, le_rfl, hem, lie_103, _, h_le_634⟩
  have con_105 : ∀ s y, ¬ H.core y → 0 < sum_109 (e721402 ((C.S y).w (H.up y)) (b s)) →
      SquareCornerBounds ((C.S y).w (H.up y)) (b s) →
      X < (C.S y).wei_121 2 * e721402 (C.S y).wei_121 (b s) ^ 4 * L ^ 2 →
      ∃ m, ¬ H.core m ∧ H.height m ≤ H.height y ∧ TranslatedFrame (C.S m) a := by
    intro s
    refine fin_101 H.height _ ?_
    intro y IH hc hu h_le_634 hlt
    rcases (hle s y).lt_or_eq with hem | hem
    · by_cases lie_103 : SquareCornerBounds (C.S y).wei_121 (b s)
      · obtain ⟨d, hd⟩ := h_loc_12630 s y lie_103 hem (H.up y) hu.ne'
        have hneg : sum_109 (e721402 ((C.S y).w d) (b s)) < 0 := by
          by_contra h; have := not_lt.mp h; nlinarith
        obtain ⟨e', lie_bracket_eq_zero_of_ne⟩ := h_le_937 s y d (h_loc_19040 s y lie_103 d) hneg
        rcases H.side _ _ lie_bracket_eq_zero_of_ne with ⟨hc', hu', hh⟩ | ⟨-, hdu⟩ | ⟨h_mem_2362, -⟩
        · obtain ⟨finite_criterion_of_specialization, -, height_linear_forms_le, hNe, -⟩ := exists_square_parameter_configuration s y e'.1 d e'.2 lie_bracket_eq_zero_of_ne
          rw [hu'] at finite_criterion_of_specialization hNe
          obtain ⟨m, hm1, par_101, thr_100⟩ := IH e'.1 hh hc' (by rw [finite_criterion_of_specialization]; omega) (hNe (h_loc_19040 s y lie_103 d))
            (lto_100 (h2 e'.1 y ▸ hlt) (height_linear_forms_le hneg).le)
          exact ⟨m, hm1, par_101.trans hh.le, thr_100⟩
        · have h_loc_10788 : d = H.up y := hdu
          rw [h_loc_10788] at hneg; omega
        · exact absurd h_mem_2362 hc
      · have := (h_loc_16435 s y _ hem lie_103 h_le_634).1
        exact absurd (this ▸ hlt) (lt_irrefl _)
    · by_cases h_cont_63 : TranslatedFrame (C.S y) a
      · exact ⟨y, hc, le_rfl, h_cont_63⟩
      · have := h_arg_13443 s y h_cont_63 hem (H.up y)
        omega
  have h_lt_270 : ∀ s r d0, e721402 (C.S r).wei_121 (b s) < 1 → ¬ SquareCornerBounds (C.S r).wei_121 (b s) →
      SquareCornerBounds ((C.S r).w d0) (b s) →
      X = (C.S r).wei_121 2 * e721402 (C.S r).wei_121 (b s) ^ 4 * L ^ 2 ∧
      ∃ d d', d ≠ d' ∧ (SquareCornerBounds ((C.S r).w d) (b s) ∧ sum_109 (e721402 ((C.S r).w d) (b s)) < 0) ∧
        (SquareCornerBounds ((C.S r).w d') (b s) ∧ sum_109 (e721402 ((C.S r).w d') (b s)) < 0) := by
    intro s r d0 hem lie_103 hN
    obtain ⟨hXe, h | h⟩ := h_loc_16435 s r d0 hem lie_103 hN
    · obtain ⟨d, ⟨h_loc_1758, hneg⟩, h_mem_1673⟩ := h
      obtain ⟨e', lie_bracket_eq_zero_of_ne⟩ := h_le_937 s r d h_loc_1758 hneg
      obtain ⟨finite_criterion_of_specialization, -, height_linear_forms_le, hNe, h_arg_2210⟩ := exists_square_parameter_configuration s r e'.1 d e'.2 lie_bracket_eq_zero_of_ne
      exact (fde_100 s e'.1 ⟨e'.2, by rw [finite_criterion_of_specialization]; omega, hNe h_loc_1758, h_arg_2210 h_mem_1673⟩
        (h2 e'.1 r ▸ lto_103 hX hXe (height_linear_forms_le hneg))).elim
    · exact ⟨hXe, h⟩
  have h_le_7551 : ∀ s r (d : (C.S r).Dir) (e' : Σ x, (C.S x).Dir),
      X = (C.S r).wei_121 2 * e721402 (C.S r).wei_121 (b s) ^ 4 * L ^ 2 → SquareCornerBounds ((C.S r).w d) (b s) →
      sum_109 (e721402 ((C.S r).w d) (b s)) < 0 → C.Edge ⟨r, d⟩ e' → ¬ H.core e'.1 → e'.2 = H.up e'.1 →
      ∃ m, ¬ H.core m ∧ H.height m ≤ H.height e'.1 ∧ TranslatedFrame (C.S m) a := by
    intro s r d e' hXe h_loc_1758 hneg lie_bracket_eq_zero_of_ne hc' hu'
    obtain ⟨finite_criterion_of_specialization, -, height_linear_forms_le, hNe, -⟩ := exists_square_parameter_configuration s r e'.1 d e'.2 lie_bracket_eq_zero_of_ne
    rw [hu'] at finite_criterion_of_specialization hNe
    exact con_105 s e'.1 hc' (by rw [finite_criterion_of_specialization]; omega) (hNe h_loc_1758)
      (h2 e'.1 r ▸ lto_103 hX hXe (height_linear_forms_le hneg))
  have hrd : ∀ s r d0, ¬ H.core r → e721402 (C.S r).wei_121 (b s) < 1 → ¬ SquareCornerBounds (C.S r).wei_121 (b s) →
      SquareCornerBounds ((C.S r).w d0) (b s) → ∃ m, ¬ H.core m ∧ H.height m < H.height r ∧ TranslatedFrame (C.S m) a := by
    intro s r d0 hc hem lie_103 hN
    obtain ⟨hXe, d, d', h_diff_20, ⟨h_loc_1758, hd⟩, ⟨hlo_126, hd'⟩⟩ := h_lt_270 s r d0 hem lie_103 hN
    have key : ∀ exists_continuous_polynomial_divided_difference : (C.S r).Dir, exists_continuous_polynomial_divided_difference ≠ H.up r → SquareCornerBounds ((C.S r).w exists_continuous_polynomial_divided_difference) (b s) →
        sum_109 (e721402 ((C.S r).w exists_continuous_polynomial_divided_difference) (b s)) < 0 →
        ∃ m, ¬ H.core m ∧ H.height m < H.height r ∧ TranslatedFrame (C.S m) a := by
      intro exists_continuous_polynomial_divided_difference eva_108 h_le_7275 hn
      obtain ⟨e', lie_bracket_eq_zero_of_ne⟩ := h_le_937 s r exists_continuous_polynomial_divided_difference h_le_7275 hn
      rcases H.side _ _ lie_bracket_eq_zero_of_ne with ⟨hc', hu', hh⟩ | ⟨-, hdu⟩ | ⟨h_mem_2362, -⟩
      · obtain ⟨m, hm1, par_101, thr_100⟩ := h_le_7551 s r exists_continuous_polynomial_divided_difference e' hXe h_le_7275 hn lie_bracket_eq_zero_of_ne hc' hu'
        exact ⟨m, hm1, lt_of_le_of_lt par_101 hh, thr_100⟩
      · exact absurd hdu eva_108
      · exact absurd h_mem_2362 hc
    by_cases h : d = H.up r
    · exact key d' (fun h' => h_diff_20 (h.trans h'.symm)) hlo_126 hd'
    · exact key d h h_loc_1758 hd
  have hno : ∀ x, ¬ H.core x → ¬ TranslatedFrame (C.S x) a := by
    refine fin_101 H.height _ ?_
    intro x IH hc h_cont_63
    obtain ⟨d1, d2, h_diff_20, hp1, hp2, hN⟩ := hsplit x h_cont_63
    have key : ∀ s (d : (C.S x).Dir), d ≠ H.up x → 0 < sum_109 (e721402 ((C.S x).w d) (b s)) → False := by
      intro s d eva_108 hpos
      obtain ⟨e', lie_bracket_eq_zero_of_ne⟩ := h_loc_19363 s x d hpos
      rcases H.side _ _ lie_bracket_eq_zero_of_ne with ⟨hc', hu', hh⟩ | ⟨-, hdu⟩ | ⟨h_mem_2362, -⟩
      · obtain ⟨finite_criterion_of_specialization, hdn, -, hNe, -⟩ := exists_square_parameter_configuration s x e'.1 d e'.2 lie_bracket_eq_zero_of_ne
        rw [hu'] at finite_criterion_of_specialization hNe
        obtain ⟨r, hr1, rea_104, hlo_128, h_loc_20398, d0, h_loc_14692⟩ :=
          transformed_vector_eigenvalue s e'.1 hc' (lt_of_lt_of_le (hdn hpos) (hle s x))
          (by rw [finite_criterion_of_specialization]; omega) (hNe (h_loc_19040 s x (hN s) d))
        obtain ⟨m, hm1, par_101, thr_100⟩ := hrd s r d0 hr1 hlo_128 h_loc_20398 h_loc_14692
        exact IH m ((lt_of_lt_of_le par_101 rea_104).trans hh) hm1 thr_100
      · exact eva_108 hdu
      · exact hc h_mem_2362
    by_cases h : d1 = H.up x
    · exact key true d2 (fun h' => h_diff_20 (h.trans h'.symm)) hp2
    · exact key false d1 h hp1
  have hrc : ∀ s r d0, e721402 (C.S r).wei_121 (b s) < 1 → ¬ SquareCornerBounds (C.S r).wei_121 (b s) →
      SquareCornerBounds ((C.S r).w d0) (b s) →
      H.core r := by
    intro s r d0 hem lie_103 hN
    by_contra hc
    obtain ⟨m, hm1, -, thr_100⟩ := hrd s r d0 hc hem lie_103 hN
    exact hno m hm1 thr_100
  have pairing_sub_left : ∀ s x (d : (C.S x).Dir), H.core x → 0 < sum_109 (e721402 ((C.S x).w d) (b s)) →
      SquareCornerBounds ((C.S x).w d) (b s) → e721402 (C.S x).wei_121 (b s) ≤ 1 → ∃ y, H.core y ∧
      e721402 (C.S y).wei_121 (b s) < e721402 (C.S x).wei_121 (b s) ∧ ∃ d', sum_109 (e721402 ((C.S y).w d') (b s)) < 0 ∧
      SquareCornerBounds ((C.S y).w d') (b s) := by
    intro s x d hcx hpos h_loc_1758 h_le_3549
    obtain ⟨e', lie_bracket_eq_zero_of_ne⟩ := h_loc_19363 s x d hpos
    obtain ⟨finite_criterion_of_specialization, hdn, -, hNe, -⟩ := exists_square_parameter_configuration s x e'.1 d e'.2 lie_bracket_eq_zero_of_ne
    rcases H.side _ _ lie_bracket_eq_zero_of_ne with ⟨hc', hu', hh⟩ | ⟨h_loc_22048, -⟩ | ⟨-, h_mem_2362, -⟩
    · rw [hu'] at finite_criterion_of_specialization hNe
      obtain ⟨r, hr1, -, hlo_128, h_loc_20398, d0, h_loc_14692⟩ := transformed_vector_eigenvalue s e'.1 hc' (lt_of_lt_of_le (hdn hpos) h_le_3549)
        (by rw [finite_criterion_of_specialization]; omega) (hNe h_loc_1758)
      exact absurd (hrc s r d0 hlo_128 h_loc_20398 h_loc_14692) hr1
    · exact absurd hcx h_loc_22048
    · exact ⟨e'.1, h_mem_2362, hdn hpos, e'.2, by rw [finite_criterion_of_specialization]; omega, hNe h_loc_1758⟩
  have hcf : ∀ s x, H.core x → e721402 (C.S x).wei_121 (b s) < 1 → (∃ d', sum_109 (e721402 ((C.S x).w d') (b s)) < 0 ∧
      SquareCornerBounds ((C.S x).w d') (b s)) → ∃ y, ∃ d0 : (C.S y).Dir, e721402 (C.S y).wei_121 (b s) < 1 ∧
      ¬ SquareCornerBounds (C.S y).wei_121 (b s) ∧ SquareCornerBounds ((C.S y).w d0) (b s) ∧
      ∀ d, admissible_direction (C.S y) (b s) d → BasedComparisonFamily (C.S y) d := by
    intro s
    refine fin_101 (fun x => e721402 (C.S x).wei_121 (b s)) _ ?_
    rintro x IH hcx hem ⟨d', hd', hlo_126⟩
    by_cases lie_103 : SquareCornerBounds (C.S x).wei_121 (b s)
    · obtain ⟨d, hd⟩ := h_loc_12630 s x lie_103 hem d' hd'.ne
      have hpos : 0 < sum_109 (e721402 ((C.S x).w d) (b s)) := by
        by_contra h; have := not_lt.mp h; nlinarith
      obtain ⟨y, h_mem_2362, hlt, hy⟩ := pairing_sub_left s x d hcx hpos (h_loc_19040 s x lie_103 d) hem.le
      exact IH y hlt h_mem_2362 (hlt.trans hem) hy
    · refine ⟨x, d', hem, lie_103, hlo_126, fun d hg => ?_⟩
      have hg' : SquareCornerBounds ((C.S x).w d) (b s) ∧ sum_109 (e721402 ((C.S x).w d) (b s)) < 0 := hg
      obtain ⟨hXe, -⟩ := h_lt_270 s x d' hem lie_103 hlo_126
      obtain ⟨e', lie_bracket_eq_zero_of_ne⟩ := h_le_937 s x d hg'.1 hg'.2
      rcases H.side _ _ lie_bracket_eq_zero_of_ne with ⟨hc', hu', -⟩ | ⟨h_loc_22048, -⟩ | ⟨-, -, hres, -⟩
      · obtain ⟨m, hm1, -, thr_100⟩ := h_le_7551 s x d e' hXe hg'.1 hg'.2 lie_bracket_eq_zero_of_ne hc' hu'
        exact absurd thr_100 (hno m hm1)
      · exact absurd hcx h_loc_22048
      · exact hres
  obtain ⟨x0, hx0⟩ := h_loc_3923
  have hc0 : H.core x0 := by_contra fun h => hno x0 h hx0
  obtain ⟨d1, -, -, hp1, -, hN⟩ := hsplit x0 hx0
  obtain ⟨y, h_mem_2362, hlt, hy⟩ := pairing_sub_left false x0 d1 hc0 hp1 (h_loc_19040 false x0 (hN false) d1) (hle false x0)
  obtain ⟨r, hr⟩ := hcf false y h_mem_2362 (lt_of_lt_of_le hlt (hle false x0)) hy
  exact ⟨r, false, hr⟩

theorem global_frame_estimate (hC : Choice) (hF : pol_109) (hE : pol_112) (hM : com_104) (hL : exists_translated_frame_and_top_parameter)
    (hI : sub_100) (hS : monomial_parameter_condition) (hR : valuative_field_condition_1) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) (z : K) (B : Set F)
    (C : Complex 2 K F D B fun δ => valuation_monomial_lt_comparison D δ a (algebraMap K F z)) (hz : z ^ 8 = -1) (ha : Com_101 D a)
    (hm : quartic_coordinate_condition K a) (hB : exists_valuation_adapted_coordinates D a ⊆ B) (H : Core C) (X L : Γ) (i : Fin 3)
    (h_mem_2241 : ∀ x s, Flat (C.S x) (max_101 s (pro_100 (algebraMap K F z) i a)) X ∧
      analytic_local_section_condition_1 (C.S x) (max_101 s (pro_100 (algebraMap K F z) i a)) L)
    (hlt : ∀ x, X < (C.S x).wei_121 2 * L ^ 2)
    (h_le_937 : ∀ x s (d : (C.S x).Dir), admissible_direction (C.S x) (max_101 s (pro_100 (algebraMap K F z) i a)) d →
      ∃ e', C.Edge ⟨x, d⟩ e')
    (h_cont_63 : ∀ x s, TranslatedFrame (C.S x) a → TranslatedFrame (C.S x) (max_101 s (pro_100 (algebraMap K F z) i a)) ∧
      scaled_from_cols_weight_le (C.S x).wei_121 (max_101 s (pro_100 (algebraMap K F z) i a)) = 1) :
    ∃ x s, ∃ d0 : (C.S x).Dir, e721402 (C.S x).wei_121 (max_101 s (pro_100 (algebraMap K F z) i a)) < 1 ∧
      ¬ SquareCornerBounds (C.S x).wei_121 (max_101 s (pro_100 (algebraMap K F z) i a)) ∧
      SquareCornerBounds ((C.S x).w d0) (max_101 s (pro_100 (algebraMap K F z) i a)) ∧
      ∀ d, admissible_direction (C.S x) (max_101 s (pro_100 (algebraMap K F z) i a)) d → BasedComparisonFamily (C.S x) d := by
  have h_loc_18056 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hme_100 : ∀ s, Com_101 D (max_101 s (pro_100 (algebraMap K F z) i a)) := fun s =>
    ((hC K F D (C.S C.root).wei_121 (C.S C.root).δ0 a (algebraMap K F z)
      (by simpa using (C.S C.root).small) (C.S C.root).mul_vec_projection h_loc_18056 ha) (i, s)).1
  have hX : X ≠ 0 := (h_mem_2241 C.root false).1.1
  have finite_criterion_of_specialization : sum_109 X = 0 := (h_mem_2241 C.root false).1.2.1
  have hIn := fun x s => hI K F D (C.S x) _ z X hz (hme_100 s) L (h_mem_2241 x s).1 (h_mem_2241 x s).2
  obtain ⟨h_loc_3923, -⟩ := hL K F D a z B C hz ha hm hB H
  refine cor_101 C H a (fun s => max_101 s (pro_100 (algebraMap K F z) i a)) X L hX
    (fun x y => (val_103 a _ B C x).trans (val_103 a _ B C y).symm)
    (fun s x y d d' he => com_111 hM D a _ h_loc_18056 ha B C X hX finite_criterion_of_specialization
      (D.map_algebraMap z) (i, s) (hme_100 s) he)
    (fun s x d hd => com_119 hF hE D a z B C hz ha hm hB x (i, s) d hd.ne')
    (fun s x d h1 h2 => h_le_937 x s d ⟨h1, h2⟩)
    (fun s x h d => squ_100 (C.S x) _ (hme_100 s).ne h d)
    (fun s x hN hem d hd => cor_109 (C.S x) _ (hme_100 s) hN hem d hd)
    (fun s x h_cont_63 h1 d => non_103 (C.S x) a z hz ha i s h_cont_63 h1 d)
    (fun s x => blo_103 _ _) ?_
    (fun s x hN => (hIn x s).1 hN)
    (fun s x h => (((hIn x s).2 (hlt x) (h_cont_63 x s h).2).2 (h_cont_63 x s h).1).1)
    (fun s x d h => exi_141 (C.S x) _ X hX finite_criterion_of_specialization d h)
    (fun x h => pai_107 hI (C.S x) a z hz i X L hme_100 (h_mem_2241 x) (hlt x)
      (fun s => h_cont_63 x s h)) h_loc_3923
  intro s x d0 hem hN lie_103
  obtain ⟨h1, h2 | ⟨h3, -⟩⟩ := hR K F D (C.S x) _ z X hz (hme_100 s) L d0 (h_mem_2241 x s).1 (h_mem_2241 x s).2 hem
    hN lie_103
  · exact ⟨h1, Or.inl h2⟩
  · exact ⟨h1, Or.inr h3⟩

end PolynomialValuation_10

open PolynomialValuation_10 in
theorem core_assertion_1 : arithmetic_core_condition_3 := by
  intro hC hF hE hM hL hI hS hR K F _ _ _ _ _ D a z B C hz ha hm hB H X i L h_mem_2241 x
  have h_loc_18056 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hme_100 : ∀ s, Com_101 D (max_101 s (pro_100 (algebraMap K F z) i a)) := fun s =>
    ((hC K F D (C.S C.root).wei_121 (C.S C.root).δ0 a (algebraMap K F z)
      (by simpa using (C.S C.root).small) (C.S C.root).mul_vec_projection h_loc_18056 ha) (i, s)).1
  have h_loc_24471 : ∀ y s, Flat (C.S y) (max_101 s (pro_100 (algebraMap K F z) i a)) X ∧
      analytic_local_section_condition_1 (C.S y) (max_101 s (pro_100 (algebraMap K F z) i a)) L := by
    intro y s
    cases s
    · simpa [max_101] using h_mem_2241 y
    · have h0 : Com_101 D (pro_100 (algebraMap K F z) i a) := by simpa [max_101] using hme_100 false
      simpa [max_101] using hS K F D (C.S y) (pro_100 (algebraMap K F z) i a) z X hz h0 L (h_mem_2241 y).1 (h_mem_2241 y).2
  by_contra hx
  have hlt : ∀ y, X < (C.S y).wei_121 2 * L ^ 2 := by
    intro y
    rw [val_103 a _ B C y, ← val_103 a _ B C x]
    exact not_le.mp hx
  obtain ⟨y, s, d0, hem, hN, lie_103, hres⟩ := global_frame_estimate hC hF hE hM hL hI hS hR D a z B C hz ha hm
    hB H X L i h_loc_24471 hlt (fun y s d hd => com_119 hF hE D a z B C hz ha hm hB y (i, s) d hd.2.ne)
    (fun y s h_cont_63 => tra_112 (C.S y) a z hz ha (i, s) h_cont_63)
  obtain ⟨h_loc_16121, h_loc_19016⟩ := hR K F D (C.S y) _ z X hz (hme_100 s) L d0 (h_loc_24471 y s).1 (h_loc_24471 y s).2 hem hN lie_103
  obtain ⟨hei_103, h2, h3, hp⟩ := sma_100 (C.S y) _ X L (hme_100 s) (h_loc_24471 y s).1 (h_loc_24471 y s).2 hem hN h_loc_16121
  obtain ⟨κ, hl, hg⟩ := sma_106 (C.S y) _ L (hme_100 s) (h_loc_24471 y s).2 hem hN hei_103 h2 h3 hp
  have finite_criterion_of_specialization : sum_109 X = 0 := (h_loc_24471 y s).1.2.1
  rcases h_loc_19016 with ⟨d, hgd, hd⟩ | ⟨⟨d, -, -, hgd, -⟩, hnb⟩
  · exact blo_105 (C.S y) _ X d κ (hme_100 s) finite_criterion_of_specialization hem (h2.trans h3.symm) hl hg (hres d hgd) (Or.inl hd)
  · exact blo_105 (C.S y) _ X d κ (hme_100 s) finite_criterion_of_specialization hem (h2.trans h3.symm) hl hg (hres d hgd)
      (Or.inr (hnb d))

end w_arith.ExtValProp
