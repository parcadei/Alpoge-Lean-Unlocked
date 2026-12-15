import P.FieldValuedPoint_M60787

noncomputable section

namespace w_arith.ExtValProp

open Classical w_arith.PolyValuations w_arith.BaseValGeom IntermediateField

namespace intermediate_valuation_relation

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

theorem eqo_102 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : eta_100 x = eta_100 y)
    (ho : sum_109 x = sum_109 y) : x = y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  have h : ofLex (Multiplicative.toAdd x') = ofLex (Multiplicative.toAdd y') :=
    Prod.ext hl (by omega)
  rw [ofLex_inj] at h
  rw [Multiplicative.toAdd.injective h]

theorem ratio_multiplier_mono {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : eta_100 x ≤ eta_100 y := by
  have hy : y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hx) h)
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [eta_100, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le] at h
  rcases Prod.Lex.le_iff.mp h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem mul_103 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : sum_109 (x * y) = sum_109 x + sum_109 y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add]
  ring

theorem order_mul_eq_zero {x y : Γ} (hx : sum_109 x = 0) (hy : sum_109 y = 0) : sum_109 (x * y) = 0 := by
  by_cases h0 : x = 0
  · rw [h0, zero_mul]; simp [sum_109]
  by_cases h1 : y = 0
  · rw [h1, mul_zero]; simp [sum_109]
  rw [mul_103 h0 h1, hx, hy, add_zero]

theorem sum_compl_coordinates_max_eq_zero_1 {x y : Γ} (hx : sum_109 x = 0) (hy : sum_109 y = 0) : sum_109 (max x y) = 0 := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

theorem char_zero_of_field_extension_2 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    CharZero F :=
  charZero_of_injective_algebraMap (algebraMap K F).injective

theorem twm_100 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) : S.w d 2 = S.wei_121 2 := by
  have := char_zero_of_field_extension_2 (K := K) (F := F)
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  apply eqo_102 ((Valuation.ne_zero_iff _).mpr h2)
    ((Valuation.ne_zero_iff _).mpr h2) (S.size d 2)
  rw [S.sum_compl_eq_zero_1, e, S.const]

theorem one_coordinates_1 : eta_100 (1 : Γ) = 0 ∧ sum_109 (1 : Γ) = 0 := by
  constructor <;> simp [eta_100, sum_109] <;> rfl

theorem lt_one_of_log_value_neg {γ : Γ} (h : eta_100 γ < 0) : γ < 1 := by
  by_cases h0 : γ = 0
  · rw [h0]; exact zero_lt_one
  · exact lto_106 one_ne_zero (by rw [one_coordinates_1.1]; exact h) h0

theorem le_one_of_log_nonpos_order_zero {γ : Γ} (hl : eta_100 γ ≤ 0) (ho : sum_109 γ = 0) : γ ≤ 1 := by
  rcases hl.lt_or_eq with h | h
  · exact (lt_one_of_log_value_neg h).le
  · by_cases h0 : γ = 0
    · rw [h0]; exact zero_le
    · exact (eqo_102 h0 one_ne_zero (h.trans one_coordinates_1.1.symm)
        (ho.trans one_coordinates_1.2.symm)).le

theorem log_value_nonpos_of_le_one {γ : Γ} (h0 : γ ≠ 0) (h : γ ≤ 1) : eta_100 γ ≤ 0 :=
  (ratio_multiplier_mono h0 h).trans one_coordinates_1.1.le

theorem direction_lt_one_of_center_lt {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) {g : F} (h : S.wei_121 g < 1) :
    S.w d g < 1 := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero]; exact zero_lt_one
  have h0 : S.wei_121 g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  apply lt_one_of_log_value_neg
  rw [S.size]
  exact (fir_103 h0 one_ne_zero ((S.sum_compl_eq_zero_1 g).trans one_coordinates_1.2.symm) h).trans_eq
    one_coordinates_1.1

theorem center_le_one_of_direction_le {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) {g : F} (h : S.w d g ≤ 1) :
    S.wei_121 g ≤ 1 := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero]; exact zero_le
  apply le_one_of_log_nonpos_order_zero _ (S.sum_compl_eq_zero_1 g)
  rw [← S.size d]
  exact log_value_nonpos_of_le_one ((Valuation.ne_zero_iff _).mpr hg) h

theorem direction_const_le_one {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) (c : K)
    (h : S.wei_121 (algebraMap K F c) ≤ 1) : S.w d (algebraMap K F c) ≤ 1 := by
  by_cases hg : algebraMap K F c = 0
  · rw [hg, Valuation.map_zero]; exact zero_le
  apply le_one_of_log_nonpos_order_zero _ (S.const d c)
  rw [S.size d]
  exact log_value_nonpos_of_le_one ((Valuation.ne_zero_iff _).mpr hg) h

theorem direction_le_one_of_close_const {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) {g : F} (hg : S.wei_121 g ≤ 1) (c : K)
    (hc : S.wei_121 (g - algebraMap K F c) < 1) (d : S.Dir) : S.w d g ≤ 1 := by
  have h1 : S.wei_121 (algebraMap K F c) ≤ 1 := by
    have := Valuation.map_sub S.wei_121 g (g - algebraMap K F c)
    rw [sub_sub_cancel] at this
    exact this.trans (max_le hg hc.le)
  have h2 := Valuation.map_add (S.w d) (algebraMap K F c) (g - algebraMap K F c)
  rw [add_sub_cancel] at h2
  exact h2.trans (max_le (direction_const_le_one S d c h1) (direction_lt_one_of_center_lt S d hc).le)

theorem valuation_div_le_one_iff_1 {F : Type} [Field F] (v : Valuation F Γ) {x y : F} (hy : y ≠ 0) :
    v (x / y) ≤ 1 ↔ v x ≤ v y := by
  have wed_100 : v y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  rw [Valuation.map_div]
  exact div_le_one₀ (zero_lt_iff.mpr wed_100)

theorem get_div_get_mem_bounded {F : Type} [Field F] {L : List F} (p q : Fin L.length) (hpq : p ≠ q) :
    L.get p / L.get q ∈ bounded_multi_indices 200 L := by
  refine ⟨fun m => if m = p then 1 else if m = q then -1 else 0, fun m => ?_, ?_⟩
  · dsimp only
    split_ifs <;> norm_num
  · rw [Finset.prod_eq_mul p q hpq]
    · simp [hpq.symm, div_eq_mul_inv]
    · intro c _ hc
      simp [hc.1, hc.2]
    · simp
    · simp

theorem relation_list_get_succ {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (k : Fin 4) :
    ∃ h : k.val + 1 < (ExtValProp.exists_finite_bihomogeneous_relations D δ a ζ).length,
      (ExtValProp.exists_finite_bihomogeneous_relations D δ a ζ).get ⟨k.val + 1, h⟩ = a k := by
  have hl : 5 ≤ (ExtValProp.exists_finite_bihomogeneous_relations D δ a ζ).length := by
    simp [ExtValProp.exists_finite_bihomogeneous_relations]
  refine ⟨by omega, ?_⟩
  fin_cases k <;> simp [ExtValProp.exists_finite_bihomogeneous_relations]

theorem coordinate_ratio_mem_test {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) {k i : Fin 4} (h : k ≠ i) :
    a k / a i ∈ ExtValProp.valuation_monomial_lt_comparison D δ a ζ := by
  obtain ⟨hk, prime_bound_of_valuation_reduction⟩ := relation_list_get_succ D δ a ζ k
  obtain ⟨hi, embed_doubled_index⟩ := relation_list_get_succ D δ a ζ i
  rw [← prime_bound_of_valuation_reduction, ← embed_doubled_index]
  exact get_div_get_mem_bounded _ _ fun e => h (Fin.ext (by have := Fin.mk.inj_iff.mp e; omega))

theorem deriv_ratio_ne_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {a : Fin 4 → F} (ha : ExtValProp.Com_101 D a) {i j : Fin 4} (hij : i ≠ j) :
    D (a i / a j) ≠ 0 := by
  intro h0
  apply ha.mat_109 i j hij
  have e : a i = a i / a j * a j := (div_mul_cancel₀ _ (ha.ne j)).symm
  have hD : D (a i) = a i / a j * D (a j) := by
    conv_lhs => rw [e]
    rw [Derivation.leibniz, h0, smul_zero, add_zero, smul_eq_mul]
  rw [exi_101, hD, show a j * (a i / a j * D (a j)) = a i * D (a j) by
    field_simp [ha.ne j], sub_self]

theorem directional_bound_of_maximal_coordinate {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (eva_108 : ∀ k, a k ≠ 0)
    (hS : ¬ TranslatedFrame S a) {i : Fin 4} (hi : S.wei_121 (a i) = n746359 S.wei_121 a) (d : S.Dir) (k : Fin 4) :
    S.w d (a k / a i) ≤ 1 := by
  simp only [TranslatedFrame, not_exists, not_and, not_forall, not_not] at hS
  obtain ⟨c, hc⟩ := hS i k hi
  refine direction_le_one_of_close_const S ?_ c hc d
  rw [valuation_div_le_one_iff_1 _ (eva_108 i), hi]
  exact Finset.le_sup (f := fun i => S.wei_121 (a i)) (Finset.mem_univ k)

theorem edge_coordinate_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (a : Fin 4 → F) (ζ : F) {B : Set F}
    (C : Complex 2 K F D B fun δ => ExtValProp.valuation_monomial_lt_comparison D δ a ζ) (eva_108 : ∀ k, a k ≠ 0) (x y : C.V)
    (d : (C.S x).Dir) (d' : (C.S y).Dir) (he : C.Edge ⟨x, d⟩ ⟨y, d'⟩) (hx : ¬ TranslatedFrame (C.S x) a)
    {i : Fin 4} (hi : (C.S x).wei_121 (a i) = n746359 (C.S x).wei_121 a) :
    (C.S y).wei_121 (a i) = n746359 (C.S y).wei_121 a := by
  obtain ⟨-, len, -, hg⟩ := C.edge _ _ he
  have hk : ∀ k, (C.S y).wei_121 (a k) ≤ (C.S y).wei_121 (a i) := by
    intro k
    rw [← valuation_div_le_one_iff_1 _ (eva_108 i)]
    by_cases hki : k = i
    · rw [hki, div_self (eva_108 i), Valuation.map_one]
    apply center_le_one_of_direction_le (C.S y) d'
    exact ((hg _ (coordinate_ratio_mem_test D _ a ζ hki)).2.2).mp
      (directional_bound_of_maximal_coordinate (C.S x) a eva_108 hx hi d k)
  apply le_antisymm (Finset.le_sup (f := fun k => (C.S y).wei_121 (a k)) (Finset.mem_univ i))
  exact Finset.sup_le fun k _ => hk k

theorem exists_adapted_vertex {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (a : Fin 4 → F) (ζ : F) {B : Set F} (C : Complex 2 K F D B fun δ => valuation_monomial_lt_comparison D δ a ζ)
    (hC : Core C) (ha : Com_101 D a) (hB : exists_valuation_adapted_coordinates D a ⊆ B) : ∃ x, TranslatedFrame (C.S x) a := by
  by_contra hno
  simp only [not_exists] at hno
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty fun k => (C.S C.root).wei_121 (a k)
  have hP : ∀ x, (C.S x).wei_121 (a i) = n746359 (C.S x).wei_121 a := by
    intro x
    have hcx := C.conn x
    induction hcx with
    | refl => exact hi.symm
    | tail _ hbc ih =>
      obtain ⟨d, d', he⟩ := hbc
      exact edge_coordinate_comparison a ζ C ha.ne _ _ d d' he (hno _) ih
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨x, d, hlt⟩ := hC.full (a i) (hB ⟨i, i, Or.inl rfl⟩) (a j) (hB ⟨j, j, Or.inl rfl⟩)
    (deriv_ratio_ne_zero ha hj.symm)
  have hle := directional_bound_of_maximal_coordinate (C.S x) a ha.ne (hno x) (hP x) d j
  rw [valuation_div_le_one_iff_1 _ (ha.ne i)] at hle
  exact absurd hlt (not_lt.mpr hle)

theorem order_inv_9 {x : Γ} (hx : x ≠ 0) : sum_109 x⁻¹ = -sum_109 x := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [← WithZero.coe_inv]
  simp only [sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_inv, ofLex_neg,
    Prod.snd_neg]

theorem order_div_zero_1 {x y : Γ} (hx : sum_109 x = 0) (hy : sum_109 y = 0) : sum_109 (x / y) = 0 := by
  rw [div_eq_mul_inv]
  refine order_mul_eq_zero hx ?_
  by_cases h1 : y = 0
  · rw [h1, inv_zero]; simp [sum_109]
  rw [order_inv_9 h1, hy, neg_zero]

theorem sum_compl_coordinates_pow_eq_zero_1 {x : Γ} (hx : sum_109 x = 0) (n : ℕ) : sum_109 (x ^ n) = 0 := by
  induction n with
  | zero =>
    rw [pow_zero, ← WithZero.coe_one]
    simp [sum_109]
    rfl
  | succ n ih => rw [pow_succ]; exact order_mul_eq_zero ih hx

theorem order_finset_sup_eq_zero {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → Γ)
    (h : ∀ i, sum_109 (f i) = 0) : sum_109 (s.sup f) = 0 := by
  induction s using Finset.induction_on with
  | empty => show sum_109 ⊥ = 0; rw [show (⊥ : Γ) = 0 from rfl]; simp [sum_109]
  | insert b s hb ih => rw [Finset.sup_insert]; exact sum_compl_coordinates_max_eq_zero_1 (h b) ih

theorem threshold_components_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hw : ∀ g, sum_109 (w g) = 0)
    (a : Fin 4 → F) :
    sum_109 (distinguished_value_1 D w δ a) = 0 ∧ sum_109 (valuation_threshold D w δ a) = 0 ∧ sum_109 (dis_105 D w δ a) = 0 ∧
      sum_109 (exists_factorial_unit_bound D w a) = 0 ∧ sum_109 (f670928 D w a) = 0 ∧ sum_109 (exi_136 D w δ a 2) = 0 ∧
      sum_109 (wei_130 D w δ a) = 0 := by
  have hA : ∀ b : Fin 4 → F, sum_109 (n746359 w b) = 0 := fun b =>
    order_finset_sup_eq_zero _ _ fun i => hw _
  have hep : ∀ b : Fin 4 → F, sum_109 (f670928 D w b) = 0 := fun b =>
    order_div_zero_1 (order_finset_sup_eq_zero _ _ fun q => hw _) (sum_compl_coordinates_pow_eq_zero_1 (hA b) _)
  have hnn : sum_109 (o153732 D w a) = 0 :=
    order_div_zero_1 (sum_compl_coordinates_max_eq_zero_1 (hw _) (hw _)) (sum_compl_coordinates_pow_eq_zero_1 (hA a) _)
  have hem : sum_109 (e721402 w a) = 0 := order_div_zero_1 (sum_compl_coordinates_max_eq_zero_1 (hw _) (hw _)) (hA a)
  have hnb : sum_109 (o097893 w a) = 0 := order_div_zero_1 (hw _) (sum_compl_coordinates_pow_eq_zero_1 (hA a) _)
  have hmn : ∀ k, sum_109 (exi_136 D w δ a k) = 0 := fun k =>
    order_div_zero_1 (hw _) (sum_compl_coordinates_pow_eq_zero_1 (hA a) _)
  have hjm : sum_109 (wei_130 D w δ a) = 0 := order_finset_sup_eq_zero _ _ hmn
  have hpos : sum_109 (p531163 D w a) = 0 := by
    unfold p531163
    refine order_div_zero_1 (order_mul_eq_zero (sum_compl_coordinates_pow_eq_zero_1 (hep a) _)
      (sum_compl_coordinates_pow_eq_zero_1 hnb _)) (order_mul_eq_zero (sum_compl_coordinates_pow_eq_zero_1 hem _) (sum_compl_coordinates_max_eq_zero_1 hnb ?_))
    exact order_mul_eq_zero (hw _) (sum_compl_coordinates_pow_eq_zero_1 hem _)
  have hz2 : sum_109 (distinguished_value_1 D w δ a) = 0 := by
    unfold distinguished_value_1
    refine sum_compl_coordinates_max_eq_zero_1 (sum_compl_coordinates_max_eq_zero_1 (sum_compl_coordinates_pow_eq_zero_1 (order_mul_eq_zero hnn (hep a)) _) hpos) ?_
    split_ifs
    · exact sum_compl_coordinates_pow_eq_zero_1 (hw _) _
    · simp [sum_109]
  have h_loc_6260 : ∀ b : Fin 4 → F, sum_109 (val_173 D w δ b) = 0 := fun b => by
    unfold val_173
    refine order_mul_eq_zero (hA b) ?_
    split_ifs <;> exact hw _
  have hle_114 : sum_109 (dis_105 D w δ a) = 0 := order_finset_sup_eq_zero _ _ fun k => h_loc_6260 _
  refine ⟨hz2, ?_, hle_114, order_div_zero_1 (hw _) (sum_compl_coordinates_pow_eq_zero_1 (hA a) _), hep a,
    hmn 2, hjm⟩
  unfold valuation_threshold
  split_ifs
  · exact order_mul_eq_zero hnn (hep a)
  · exact hle_114

theorem parameter_order_decomposition {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hw : ∀ g, sum_109 (w g) = 0) :
    sum_109 (valuation_parameter_1 D w δ a ζ) = 0 ∧ sum_109 (zpow_mul_mem_padic_int_iff D w δ a ζ) = 0 := by
  have P := threshold_components_zero D w δ hw
  constructor
  · unfold valuation_parameter_1
    split_ifs with h1 h2
    · exact (P _).1
    · exact sum_compl_coordinates_pow_eq_zero_1 (sum_compl_coordinates_max_eq_zero_1 (order_mul_eq_zero (P _).2.2.2.1 (P a).2.2.2.2.1)
        (sum_compl_coordinates_pow_eq_zero_1 (P _).2.2.2.2.2.1 _)) _
    · exact sum_compl_coordinates_pow_eq_zero_1 (sum_compl_coordinates_max_eq_zero_1 (P a).2.2.2.2.1 (P a).2.2.2.2.2.2) _
  · unfold zpow_mul_mem_padic_int_iff
    split_ifs with h1 h2
    · exact (P _).2.1
    · exact (P _).2.2.1
    · exact (P a).2.2.1

theorem le_of_order_ge {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : eta_100 x = eta_100 y)
    (ho : sum_109 y ≤ sum_109 x) : x ≤ y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le]
  exact Prod.Lex.le_iff.mpr (Or.inr ⟨hl, by omega⟩)

theorem exists_nonzero_order_witness {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {B : Set F} {T : (F → F) → Set F} (C : Complex 2 K F D B T) (pair_eq_code_of_equality : C.V → Γ)
    (fd : ∀ x, (C.S x).Dir → Γ) (h0 : ∀ x, pair_eq_code_of_equality x ≠ 0 ∧ sum_109 (pair_eq_code_of_equality x) = 0)
    (hd : ∀ x d, fd x d ≠ 0 ∧ eta_100 (fd x d) = eta_100 (pair_eq_code_of_equality x))
    (he : ∀ e e' : (Σ x, (C.S x).Dir), C.Edge e e' → sum_109 (fd e.1 e.2) < 0 →
      eta_100 (fd e.1 e.2) < eta_100 (fd e'.1 e'.2))
    (hn : ∀ x d, (∀ e', ¬ C.Edge ⟨x, d⟩ e') → 0 ≤ sum_109 (fd x d)) :
    ∃ x₀, ∀ x, pair_eq_code_of_equality x ≤ pair_eq_code_of_equality x₀ ∧ ∀ d, fd x d ≤ pair_eq_code_of_equality x₀ := by
  have := C.finite
  have : Nonempty C.V := ⟨C.root⟩
  obtain ⟨x₀, hx₀⟩ := Finite.exists_max (fun x => eta_100 (pair_eq_code_of_equality x))
  have eq_zero_of_rat_mul_integral : ∀ x, pair_eq_code_of_equality x ≤ pair_eq_code_of_equality x₀ := by
    intro x
    rcases (hx₀ x).lt_or_eq with h | h
    · exact (lto_106 (h0 x₀).1 h (h0 x).1).le
    · exact (eqo_102 (h0 x).1 (h0 x₀).1 h (by rw [(h0 x).2, (h0 x₀).2])).le
  refine ⟨x₀, fun x => ⟨eq_zero_of_rat_mul_integral x, fun d => ?_⟩⟩
  have hle : eta_100 (fd x d) ≤ eta_100 (pair_eq_code_of_equality x₀) := by rw [(hd x d).2]; exact hx₀ x
  rcases hle.lt_or_eq with h | h
  · exact (lto_106 (h0 x₀).1 h (hd x d).1).le
  · have finite_criterion_of_specialization : 0 ≤ sum_109 (fd x d) := by
      by_cases hE : ∃ e', C.Edge ⟨x, d⟩ e'
      · obtain ⟨e', lie_bracket_eq_zero_of_ne⟩ := hE
        by_contra hneg
        have h1 : eta_100 (fd x d) < eta_100 (fd e'.1 e'.2) := he ⟨x, d⟩ e' lie_bracket_eq_zero_of_ne (not_le.mp hneg)
        have h2 : eta_100 (fd e'.1 e'.2) ≤ eta_100 (pair_eq_code_of_equality x₀) := by rw [(hd e'.1 e'.2).2]; exact hx₀ e'.1
        linarith
      · exact hn x d fun e' lie_bracket_eq_zero_of_ne => hE ⟨e', lie_bracket_eq_zero_of_ne⟩
    exact le_of_order_ge (hd x d).1 (h0 x₀).1 h (by rw [(h0 x₀).2]; exact finite_criterion_of_specialization)

theorem zero_iff_of_log_transport {F : Type} [Field F] {w w' : Valuation F Γ} {g : F} {x x' : Γ}
    {len : ℝ} (hx : x = w g) (hx' : x' = w' g) (ho : sum_109 (w' g) = -sum_109 (w g))
    (hl : eta_100 (w' g) = eta_100 (w g) - len * sum_109 (w g)) :
    (x' = 0 ↔ x = 0) ∧ sum_109 x' = -sum_109 x ∧ eta_100 x' = eta_100 x - len * sum_109 x := by
  subst hx hx'
  exact ⟨by simp only [Valuation.zero_iff], ho, hl⟩

theorem eighth_root_fiber_estimate (hM : com_104) {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (a : Fin 4 → F) (ζ : F) {B : Set F}
    (C : Complex 2 K F D B fun δ => valuation_monomial_lt_comparison D δ a ζ) (hz : ζ ^ 8 = -1) (ha : Com_101 D a)
    (e e' : Σ x, (C.S x).Dir) (h : C.Edge e e') : ∃ len : ℝ, 0 < len ∧
    ((valuation_parameter_1 D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a ζ = 0 ↔
        valuation_parameter_1 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ = 0) ∧
      sum_109 (valuation_parameter_1 D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a ζ) =
        -sum_109 (valuation_parameter_1 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ) ∧
      eta_100 (valuation_parameter_1 D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a ζ) =
        eta_100 (valuation_parameter_1 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ) -
          len * sum_109 (valuation_parameter_1 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ)) ∧
    ((zpow_mul_mem_padic_int_iff D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a ζ = 0 ↔
        zpow_mul_mem_padic_int_iff D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ = 0) ∧
      sum_109 (zpow_mul_mem_padic_int_iff D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a ζ) =
        -sum_109 (zpow_mul_mem_padic_int_iff D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ) ∧
      eta_100 (zpow_mul_mem_padic_int_iff D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a ζ) =
        eta_100 (zpow_mul_mem_padic_int_iff D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ) -
          len * sum_109 (zpow_mul_mem_padic_int_iff D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a ζ)) := by
  have : CharZero F := char_zero_of_field_extension_2 (K := K) (F := F)
  obtain ⟨hδ, len, hlen, hg⟩ := C.edge e e' h
  rw [← hδ]
  obtain ⟨hf, -⟩ := hM K F D ((C.S e.1).w e.2) ((C.S e'.1).w e'.2) ((C.S e.1).δ e.2) a ζ hz ha
    (fun g hg' => (hg g hg').2.2)
  obtain ⟨g1, hg1, h1, h_loc_21736⟩ := hf _ (Set.mem_insert _ _)
  obtain ⟨g2, hg2, h2, h2'⟩ := hf _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  exact ⟨len, hlen, zero_iff_of_log_transport h1 h_loc_21736 (hg g1 hg1).1 (hg g1 hg1).2.1,
    zero_iff_of_log_transport h2 h2' (hg g2 hg2).1 (hg g2 hg2).2.1⟩

theorem valuation_complex_of_fiber_conditions (hF : pol_109) (hE : pol_112) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (a : Fin 4 → F) (z : K)
    {B : Set F} (C : Complex 2 K F D B fun δ => valuation_monomial_lt_comparison D δ a (algebraMap K F z))
    (hz : z ^ 8 = -1) (ha : Com_101 D a) (hm : quartic_coordinate_condition K a) (hB : exists_valuation_adapted_coordinates D a ⊆ B) (x : C.V)
    (d : (C.S x).Dir) (hd : ∀ e', ¬ C.Edge ⟨x, d⟩ e') :
    0 ≤ sum_109 (valuation_parameter_1 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) ∧
      0 ≤ sum_109 (zpow_mul_mem_padic_int_iff D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) := by
  rcases C.kinds x d with h | h | ⟨n, hn, h⟩
  · exact absurd h fun ⟨e', lie_bracket_eq_zero_of_ne⟩ => hd e' lie_bracket_eq_zero_of_ne
  · obtain ⟨h1, h2, -⟩ := hF K F D (C.S x) a z 1 hz ha d B hB h
    exact ⟨h1, h2⟩
  · obtain ⟨h1, h2, -⟩ := hE K F D (C.S x) a z 1 hz ha hm d n hn h
    exact ⟨h1, h2⟩

theorem two_mem_test {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) :
    (2 : F) ∈ valuation_monomial_lt_comparison D δ a ζ := by
  have hlen : 0 < (exists_finite_bihomogeneous_relations D δ a ζ).length := by simp [exists_finite_bihomogeneous_relations]
  refine ⟨Pi.single ⟨0, hlen⟩ 1, fun i => ?_, ?_⟩
  · by_cases h : i = ⟨0, hlen⟩
    · subst h; simp
    · simp [h]
  · rw [Finset.prod_eq_single ⟨0, hlen⟩]
    · rw [Pi.single_eq_same, zpow_one]; simp [exists_finite_bihomogeneous_relations]
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem root_two_eq {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (a : Fin 4 → F) (ζ : F) {B : Set F}
    (C : Complex 2 K F D B fun δ => valuation_monomial_lt_comparison D δ a ζ) (x : C.V) :
    (C.S x).wei_121 2 = (C.S C.root).wei_121 2 := by
  have := char_zero_of_field_extension_2 (K := K) (F := F)
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have e2 : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have hc := C.conn x
  induction hc with
  | refl => rfl
  | @tail b c _ hbc ih =>
    obtain ⟨d, d', he⟩ := hbc
    rw [← ih, ← twm_100 (C.S c) d', ← twm_100 (C.S b) d]
    obtain ⟨-, len, -, H⟩ := C.edge ⟨b, d⟩ ⟨c, d'⟩ he
    obtain ⟨-, hl, -⟩ := H 2 (two_mem_test D _ a ζ)
    have ho : ∀ (y : C.V) (d : (C.S y).Dir), sum_109 ((C.S y).w d 2) = 0 := fun y d => by
      rw [e2, (C.S y).const]
    apply eqo_102 ((Valuation.ne_zero_iff _).mpr h2) ((Valuation.ne_zero_iff _).mpr h2)
    · simp only at hl
      rw [hl, ho b d]; simp
    · rw [ho c d', ho b d]

theorem exists_square_root_order_zero {γ : Γ} (h0 : γ ≠ 0) (finite_criterion_of_specialization : sum_109 γ = 0) :
    ∃ X : Γ, X ≠ 0 ∧ sum_109 X = 0 ∧ X ^ 2 = γ := by
  obtain ⟨g, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have h2 : (ofLex (Multiplicative.toAdd g)).2 = 0 := by
    simp only [sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at finite_criterion_of_specialization
    omega
  refine ⟨((Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd g)).1 / 2, (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ), WithZero.coe_ne_zero, ?_, ?_⟩
  · simp only [sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_ofAdd,
      ofLex_toLex, neg_zero]
  · rw [sq, ← WithZero.coe_mul, WithZero.coe_inj]
    apply Multiplicative.toAdd.injective
    apply ofLex_inj.mp
    rw [toAdd_mul, ofLex_add, toAdd_ofAdd, ofLex_toLex]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add]
      ring
    · simp only [Prod.snd_add, h2, add_zero]

theorem rooted_family_induction {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {B : Set F} {T : (F → F) → Set F} (C : Complex 2 K F D B T) (P : C.V → Prop) (x₁ : C.V)
    (h1 : P x₁) (exists_square_parameter_configuration : ∀ x d y d', P x → C.Edge ⟨x, d⟩ ⟨y, d'⟩ → P y) : ∀ x, P x := by
  have hiff : ∀ y z,
      Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) y z →
      (P y ↔ P z) := by
    intro y z h
    induction h with
    | refl => exact Iff.rfl
    | tail _ hbc ih =>
      obtain ⟨d, d', he⟩ := hbc
      exact ih.trans ⟨fun hb => exists_square_parameter_configuration _ d _ d' hb he,
        fun hc => exists_square_parameter_configuration _ d' _ d hc (C.symm _ _ he)⟩
  have scaled_root_bound : P C.root := (hiff _ _ (C.conn x₁)).mpr h1
  intro x
  exact (hiff _ _ (C.conn x)).mp scaled_root_bound


theorem holomorphic_family_compact_estimate : valued_field_of_valuation_hypotheses := by
  intro h_arg_9446 h_arg_11355 h_arg_13274 h_loc_18598 h_arg_12345 h_loc_13884 K F _ _ _ _ _ D a z B C hz ha h_loc_19713 hB h_loc_9143
  have hCF : CharZero F := char_zero_of_field_extension_2 (K := K) (F := F)
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨x₀, hx₀⟩ := exists_nonzero_order_witness C
    (fun x => valuation_parameter_1 D (C.S x).wei_121 (C.S x).δ0 a (algebraMap K F z))
    (fun x d => valuation_parameter_1 D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z))
    (fun x => ⟨(h_arg_9446 K F D (C.S x) a z 1 hz ha).1,
      (parameter_order_decomposition D (C.S x).wei_121 (C.S x).δ0 a _ (C.S x).sum_compl_eq_zero_1).1⟩)
    (fun x d => ⟨((h_arg_9446 K F D (C.S x) a z 1 hz ha).2 d).1,
      ((h_arg_9446 K F D (C.S x) a z 1 hz ha).2 d).2.1⟩)
    (fun e e' h hneg => by
      obtain ⟨len, hlen, ⟨-, -, hl⟩, -⟩ := eighth_root_fiber_estimate h_loc_13884 a _ C hz' ha e e' h
      have h_gt_3 : ((sum_109 (valuation_parameter_1 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a (algebraMap K F z)) : ℤ) : ℝ)
          < 0 := by exact_mod_cast hneg
      rw [hl]
      have := mul_neg_of_pos_of_neg hlen h_gt_3
      linarith)
    (fun x d h => (valuation_complex_of_fiber_conditions h_loc_18598 h_arg_12345 a z C hz ha h_loc_19713 hB x d h).1)
  obtain ⟨X, h_loc_24386, h_arg_6566, hX2⟩ := exists_square_root_order_zero (h_arg_9446 K F D (C.S x₀) a z 1 hz ha).1
    (parameter_order_decomposition D (C.S x₀).wei_121 (C.S x₀).δ0 a _ (C.S x₀).sum_compl_eq_zero_1).1
  have h_le_2249 : ∀ x, derivation_scalar_integrality (C.S x) a (algebraMap K F z) X := fun x =>
    ⟨h_loc_24386, h_arg_6566, by rw [hX2]; exact (hx₀ x).1, fun d => by rw [hX2]; exact (hx₀ x).2 d⟩
  obtain ⟨summand_witt_lift, hxm⟩ := exists_adapted_vertex a (algebraMap K F z) C h_loc_9143 ha hB
  obtain ⟨T, h_arg_14208⟩ : ∃ T, T = (C.S C.root).wei_121 2 * X := ⟨_, rfl⟩
  have h_loc_9568 : (C.S C.root).wei_121 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have adj_101 : T ≠ 0 := by rw [h_arg_14208]; exact mul_ne_zero h_loc_9568 h_loc_24386
  have h_lt_438 : sum_109 T = 0 := by rw [h_arg_14208]; exact order_mul_eq_zero ((C.S C.root).sum_compl_eq_zero_1 2) h_arg_6566
  have h_loc_8028 : ∀ x, (C.S x).wei_121 2 * X = T := fun x => by rw [h_arg_14208, root_two_eq a _ C x]
  have h_loc_10579 : ∀ x d, (C.S x).w d 2 * X = T := fun x d => by rw [twm_100 (C.S x) d, h_loc_8028]
  have h_loc_21720 : ∀ x, sum_109 (zpow_mul_mem_padic_int_iff D (C.S x).wei_121 (C.S x).δ0 a (algebraMap K F z)) = 0 := fun x =>
    (parameter_order_decomposition D (C.S x).wei_121 (C.S x).δ0 a _ (C.S x).sum_compl_eq_zero_1).2
  have hN : ∀ x d, eta_100 (max (zpow_mul_mem_padic_int_iff D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) T) =
      eta_100 (max (zpow_mul_mem_padic_int_iff D (C.S x).wei_121 (C.S x).δ0 a (algebraMap K F z)) T) := fun x d => by
    have := h_arg_11355 K F D (C.S x) a z X hz ha (h_le_2249 x) d
    rw [h_loc_8028 x] at this
    exact this
  have h_le_6525 : ∀ x, max (zpow_mul_mem_padic_int_iff D (C.S x).wei_121 (C.S x).δ0 a (algebraMap K F z)) T ≠ 0 := fun x =>
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr adj_101) (le_max_right _ _))
  have h_ne_zero_1204 : ∀ x d, max (zpow_mul_mem_padic_int_iff D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) T ≠ 0 :=
    fun x d => ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr adj_101) (le_max_right _ _))
  obtain ⟨x₁, hx₁⟩ := exists_nonzero_order_witness C
    (fun x => max (zpow_mul_mem_padic_int_iff D (C.S x).wei_121 (C.S x).δ0 a (algebraMap K F z)) T)
    (fun x d => max (zpow_mul_mem_padic_int_iff D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) T)
    (fun x => ⟨h_le_6525 x, sum_compl_coordinates_max_eq_zero_1 (h_loc_21720 x) h_lt_438⟩)
    (fun x d => ⟨h_ne_zero_1204 x d, hN x d⟩)
    (fun e e' h hneg => by
      obtain ⟨len, hlen, -, h_loc_8439, -, hl⟩ := eighth_root_fiber_estimate h_loc_13884 a _ C hz' ha e e' h
      rcases max_choice (zpow_mul_mem_padic_int_iff D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a (algebraMap K F z)) T
        with hm | hm
      · rw [hm] at hneg ⊢
        have eva_108 : zpow_mul_mem_padic_int_iff D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a (algebraMap K F z) ≠ 0 := by
          intro h0; rw [h0] at hneg; simp [sum_109] at hneg
        have hne' : zpow_mul_mem_padic_int_iff D ((C.S e'.1).w e'.2) ((C.S e'.1).δ e'.2) a (algebraMap K F z) ≠ 0 :=
          fun h0 => eva_108 (h_loc_8439.mp h0)
        have h_gt_3 : ((sum_109 (zpow_mul_mem_padic_int_iff D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) a (algebraMap K F z)) : ℤ) : ℝ)
            < 0 := by exact_mod_cast hneg
        have := mul_neg_of_pos_of_neg hlen h_gt_3
        refine lt_of_lt_of_le ?_ (ratio_multiplier_mono hne' (le_max_left _ T))
        rw [hl]
        linarith
      · rw [hm, h_lt_438] at hneg
        exact absurd hneg (lt_irrefl 0))
    (fun x d h => by
      rcases max_choice (zpow_mul_mem_padic_int_iff D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) T with hm | hm
      · rw [hm]; exact (valuation_complex_of_fiber_conditions h_loc_18598 h_arg_12345 a z C hz ha h_loc_19713 hB x d h).2
      · rw [hm, h_lt_438])
  have hTop : ∀ x, zpow_mul_mem_padic_int_iff D (C.S x).wei_121 (C.S x).δ0 a (algebraMap K F z) ≤ T ∧
      ∀ d, zpow_mul_mem_padic_int_iff D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z) ≤ T := by
    by_cases hle : zpow_mul_mem_padic_int_iff D (C.S x₁).wei_121 (C.S x₁).δ0 a (algebraMap K F z) ≤ T
    · have hg : max (zpow_mul_mem_padic_int_iff D (C.S x₁).wei_121 (C.S x₁).δ0 a (algebraMap K F z)) T = T :=
        max_eq_right hle
      intro x
      refine ⟨le_trans (le_max_left _ T) (le_of_le_of_eq (hx₁ x).1 hg),
        fun d => le_trans (le_max_left _ T) (le_of_le_of_eq ((hx₁ x).2 d) hg)⟩
    · exfalso
      replace hle := not_le.mp hle
      have h_loc_5548 : ∀ x, T < zpow_mul_mem_padic_int_iff D (C.S x).wei_121 (C.S x).δ0 a (algebraMap K F z) →
          max (zpow_mul_mem_padic_int_iff D (C.S x).wei_121 (C.S x).δ0 a (algebraMap K F z)) T =
            max (zpow_mul_mem_padic_int_iff D (C.S x₁).wei_121 (C.S x₁).δ0 a (algebraMap K F z)) T →
          ¬ TranslatedFrame (C.S x) a ∧ ∀ d, zpow_mul_mem_padic_int_iff D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z) =
            zpow_mul_mem_padic_int_iff D (C.S x).wei_121 (C.S x).δ0 a (algebraMap K F z) := by
        intro x hlt heq
        have hg : max (zpow_mul_mem_padic_int_iff D (C.S x).wei_121 (C.S x).δ0 a (algebraMap K F z)) T =
            zpow_mul_mem_padic_int_iff D (C.S x).wei_121 (C.S x).δ0 a (algebraMap K F z) := max_eq_left hlt.le
        refine h_arg_13274 K F D (C.S x) a z X hz ha (h_le_2249 x) (by rw [h_loc_8028 x]; exact hlt) (fun d => ?_)
        calc zpow_mul_mem_padic_int_iff D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)
            ≤ max (zpow_mul_mem_padic_int_iff D ((C.S x).w d) ((C.S x).δ d) a (algebraMap K F z)) T := le_max_left _ _
          _ ≤ max (zpow_mul_mem_padic_int_iff D (C.S x₁).wei_121 (C.S x₁).δ0 a (algebraMap K F z)) T := (hx₁ x).2 d
          _ = zpow_mul_mem_padic_int_iff D (C.S x).wei_121 (C.S x).δ0 a (algebraMap K F z) := by rw [← heq, hg]
      have szp_100 := rooted_family_induction C
        (fun x => T < zpow_mul_mem_padic_int_iff D (C.S x).wei_121 (C.S x).δ0 a (algebraMap K F z) ∧
          max (zpow_mul_mem_padic_int_iff D (C.S x).wei_121 (C.S x).δ0 a (algebraMap K F z)) T =
            max (zpow_mul_mem_padic_int_iff D (C.S x₁).wei_121 (C.S x₁).δ0 a (algebraMap K F z)) T)
        x₁ ⟨hle, rfl⟩ (fun x d y d' hP h => by
          obtain ⟨-, szp_100⟩ := h_loc_5548 x hP.1 hP.2
          obtain ⟨len, hlen, -, h_loc_8439, finite_criterion_of_specialization, hl⟩ :=
            eighth_root_fiber_estimate h_loc_13884 a _ C hz' ha ⟨x, d⟩ ⟨y, d'⟩ h
          dsimp only at h_loc_8439 finite_criterion_of_specialization hl
          have hed := szp_100 d
          have h_ne_zero_713 : zpow_mul_mem_padic_int_iff D (C.S x).wei_121 (C.S x).δ0 a (algebraMap K F z) ≠ 0 :=
            ne_of_gt (lt_of_le_of_lt zero_le hP.1)
          have h_loc_7076 : sum_109 (zpow_mul_mem_padic_int_iff D ((C.S y).w d') ((C.S y).δ d') a (algebraMap K F z)) = 0 := by
            rw [finite_criterion_of_specialization, hed, h_loc_21720 x, neg_zero]
          have hl' : eta_100 (zpow_mul_mem_padic_int_iff D ((C.S y).w d') ((C.S y).δ d') a (algebraMap K F z)) =
              eta_100 (zpow_mul_mem_padic_int_iff D (C.S x).wei_121 (C.S x).δ0 a (algebraMap K F z)) := by
            rw [hl, hed, h_loc_21720 x]; simp
          have hne' : zpow_mul_mem_padic_int_iff D ((C.S y).w d') ((C.S y).δ d') a (algebraMap K F z) ≠ 0 := by
            intro h0; exact h_ne_zero_713 (hed ▸ h_loc_8439.mp h0)
          have hlt' : T < zpow_mul_mem_padic_int_iff D ((C.S y).w d') ((C.S y).δ d') a (algebraMap K F z) :=
            lto_106 hne' (by
              rw [hl']; exact fir_103 adj_101 h_ne_zero_713 (by rw [h_lt_438, h_loc_21720 x]) hP.1) adj_101
          have h_loc_21878 : eta_100 (max (zpow_mul_mem_padic_int_iff D (C.S y).wei_121 (C.S y).δ0 a (algebraMap K F z)) T) =
              eta_100 (zpow_mul_mem_padic_int_iff D (C.S x).wei_121 (C.S x).δ0 a (algebraMap K F z)) := by
            rw [← hN y d', max_eq_left hlt'.le, hl']
          have h_loc_22313 : max (zpow_mul_mem_padic_int_iff D (C.S y).wei_121 (C.S y).δ0 a (algebraMap K F z)) T =
              max (zpow_mul_mem_padic_int_iff D (C.S x).wei_121 (C.S x).δ0 a (algebraMap K F z)) T :=
            eqo_102 (h_le_6525 y) (h_le_6525 x) (by rw [h_loc_21878, max_eq_left hP.1.le])
              (by rw [sum_compl_coordinates_max_eq_zero_1 (h_loc_21720 y) h_lt_438, sum_compl_coordinates_max_eq_zero_1 (h_loc_21720 x) h_lt_438])
          refine ⟨?_, h_loc_22313.trans hP.2⟩
          by_contra hn
          replace hn := not_lt.mp hn
          rw [max_eq_right hn, max_eq_left hP.1.le] at h_loc_22313
          exact absurd h_loc_22313 (ne_of_lt hP.1))
      exact (h_loc_5548 summand_witt_lift (szp_100 summand_witt_lift).1 (szp_100 summand_witt_lift).2).1 hxm
  refine ⟨⟨summand_witt_lift, hxm⟩, X, ⟨x₀, ?_⟩, fun x hx => ?_⟩
  · exact ⟨h_le_2249 x₀, hX2.symm, by rw [h_loc_8028 x₀]; exact (hTop x₀).1,
      fun d => by rw [h_loc_10579 x₀ d]; exact (hTop x₀).2 d⟩
  · exact ⟨h_le_2249 x, hx, by rw [h_loc_8028 x]; exact (hTop x).1, fun d => by rw [h_loc_10579 x d]; exact (hTop x).2 d⟩

end intermediate_valuation_relation

theorem intermediate_valuation_relation : valued_field_of_valuation_hypotheses := by
  exact intermediate_valuation_relation.holomorphic_family_compact_estimate

end w_arith.ExtValProp
