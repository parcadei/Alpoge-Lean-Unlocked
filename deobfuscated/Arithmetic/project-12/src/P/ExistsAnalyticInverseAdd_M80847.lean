import P.FieldValuedPoint_M60787

noncomputable section

namespace w_arith.ExtValProp

open Classical w_arith.PolyValuations w_arith.BaseValGeom IntermediateField

namespace fermionic_vacuum_relations_2

theorem real_coordinate_coe_2 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    eta_100 (u : Γ) = (ofLex (Multiplicative.toAdd u)).1 := by
  rw [eta_100, dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem order_coe_eq_neg_snd (u : Multiplicative (ℝ ×ₗ ℤ)) :
    sum_109 (u : Γ) = -(ofLex (Multiplicative.toAdd u)).2 := by
  rw [sum_109, dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem val_131 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : eta_100 (x * y) = eta_100 x + eta_100 y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul, real_coordinate_coe_2, real_coordinate_coe_2, real_coordinate_coe_2, toAdd_mul]
  rfl

theorem val_102 {x : Γ} (hx : x ≠ 0) : eta_100 x⁻¹ = -eta_100 x := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [← WithZero.coe_inv, real_coordinate_coe_2, real_coordinate_coe_2, toAdd_inv]
  rfl

theorem lto_106 {x y : Γ} (hy : y ≠ 0) (h : eta_100 x < eta_100 y) : x < y := by
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  by_cases hx : x = 0
  · rw [hx]; exact WithZero.zero_lt_coe v
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [real_coordinate_coe_2, real_coordinate_coe_2] at h
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, ← toLex_ofLex (Multiplicative.toAdd u),
    ← toLex_ofLex (Multiplicative.toAdd v), Prod.Lex.toLex_lt_toLex]
  exact Or.inl h

theorem fin_104 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : eta_100 x ≤ eta_100 y := by
  have hy : y ≠ 0 := fun e => hx (le_antisymm (e ▸ h) zero_le)
  by_contra c
  exact absurd h (not_le.mpr (lto_106 hx (not_le.mp c)))

theorem mul_104 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : eta_100 (max x y) = max (eta_100 x) (eta_100 y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (fin_104 hx h)]
  · rw [max_eq_left h, max_eq_left (fin_104 hy h)]

theorem max_100 {x y : Γ} : max x y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    exact ⟨le_antisymm (h ▸ le_max_left x y) zero_le, le_antisymm (h ▸ le_max_right x y) zero_le⟩
  · rintro ⟨rfl, rfl⟩; exact max_self 0

def con_103 (x y : Γ) : Prop := (x = 0 ↔ y = 0) ∧ eta_100 x = eta_100 y

theorem con_103.exists_root_reflection_matrix (x : Γ) : con_103 x x := ⟨Iff.rfl, rfl⟩

theorem con_103.symm {x y : Γ} (h : con_103 x y) : con_103 y x := ⟨h.1.symm, h.2.symm⟩

theorem con_103.trans {x y z : Γ} (h : con_103 x y) (h' : con_103 y z) : con_103 x z :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

theorem con_103.mul {x y x' y' : Γ} (h : con_103 x x') (h' : con_103 y y') : con_103 (x * y) (x' * y') := by
  refine ⟨by simp only [mul_eq_zero, h.1, h'.1], ?_⟩
  by_cases hx : x = 0
  · rw [hx, h.1.mp hx, zero_mul, zero_mul]
  by_cases hy : y = 0
  · rw [hy, h'.1.mp hy, mul_zero, mul_zero]
  rw [val_131 hx hy, val_131 (mt h.1.mpr hx) (mt h'.1.mpr hy), h.2, h'.2]

theorem con_103.exi_104 {x x' : Γ} (h : con_103 x x') : con_103 x⁻¹ x'⁻¹ := by
  refine ⟨by simp only [inv_eq_zero, h.1], ?_⟩
  by_cases hx : x = 0
  · rw [hx, h.1.mp hx, inv_zero]
  rw [val_102 hx, val_102 (mt h.1.mpr hx), h.2]

theorem con_103.hol_100 {x y x' y' : Γ} (h : con_103 x x') (h' : con_103 y y') : con_103 (x / y) (x' / y') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact h.mul h'.exi_104

theorem con_103.pow {x x' : Γ} (h : con_103 x x') (n : ℕ) : con_103 (x ^ n) (x' ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact con_103.exists_root_reflection_matrix 1
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem con_103.max {x y x' y' : Γ} (h : con_103 x x') (h' : con_103 y y') : con_103 (max x y) (max x' y') := by
  refine ⟨?_, ?_⟩
  · rw [max_100, max_100, h.1, h'.1]
  by_cases hx : x = 0
  · rw [hx, h.1.mp hx, max_eq_right zero_le, max_eq_right zero_le]; exact h'.2
  by_cases hy : y = 0
  · rw [hy, h'.1.mp hy, max_eq_left zero_le, max_eq_left zero_le]; exact h.2
  rw [mul_104 hx hy, mul_104 (mt h.1.mpr hx) (mt h'.1.mpr hy), h.2, h'.2]

theorem con_103.ana_100 {ι : Type*} (s : Finset ι) {f g : ι → Γ} (h : ∀ i ∈ s, con_103 (f i) (g i)) :
    con_103 (s.sup f) (s.sup g) := by
  induction s using Finset.cons_induction with
  | empty => exact con_103.exists_root_reflection_matrix _
  | cons i s hi ih =>
    rw [Finset.sup_cons, Finset.sup_cons]
    exact (h i (Finset.mem_cons_self i s)).max (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

theorem lex_100 {x y c : Γ} (h : con_103 x y) : eta_100 (max x c) = eta_100 (max y c) := by
  have := (h.max (con_103.exists_root_reflection_matrix c)).2
  exact this

theorem dir_106 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) (g : F) : con_103 (S.w d g) (S.wei_121 g) :=
  ⟨by simp only [map_eq_zero], S.size d g⟩

theorem eqo_102 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h1 : eta_100 x = eta_100 y) (h2 : sum_109 x = sum_109 y) :
    x = y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [real_coordinate_coe_2, real_coordinate_coe_2] at h1
  rw [order_coe_eq_neg_snd, order_coe_eq_neg_snd, neg_inj] at h2
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext h1 h2

theorem dir_112 {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) : S.w d 2 = S.wei_121 2 := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  refine eqo_102 (by simp [h2]) (by simp [h2]) (S.size d 2) ?_
  rw [S.sum_compl_eq_zero_1]
  have := S.const d 2
  rwa [map_ofNat] at this

end fermionic_vacuum_relations_2

namespace fermionic_vacuum_relations_2

theorem mul_103 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : sum_109 (x * y) = sum_109 x + sum_109 y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul, order_coe_eq_neg_snd, order_coe_eq_neg_snd, order_coe_eq_neg_snd, toAdd_mul]
  show -((ofLex (Multiplicative.toAdd u)).2 + (ofLex (Multiplicative.toAdd v)).2) = _
  ring

theorem sum_104 {x : Γ} (hx : x ≠ 0) : sum_109 x⁻¹ = -sum_109 x := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [← WithZero.coe_inv, order_coe_eq_neg_snd, order_coe_eq_neg_snd, toAdd_inv]
  rfl

theorem fir_103 {x y : Γ} (hx : x ≠ 0) (h0x : sum_109 x = 0) (h_ne_zero_346 : sum_109 y = 0) (h : x < y) :
    eta_100 x < eta_100 y := by
  have hy : y ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  rcases lt_or_eq_of_le (fin_104 hx h.le) with h' | h'
  · exact h'
  · exact absurd (eqo_102 hx hy h' (h0x.trans h_ne_zero_346.symm)) h.ne

theorem lto_105 {x y x' y' : Γ} (hx : con_103 x x') (hy : con_103 y y') (hy0 : y ≠ 0)
    (h : eta_100 x < eta_100 y) : x' < y' :=
  lto_106 (mt hy.1.mpr hy0) (hx.2 ▸ hy.2 ▸ h)

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
  {w w' : Valuation F Γ} (hw : ∀ g, con_103 (w g) (w' g)) (δ : F → F) (a : Fin 4 → F)
include hw

theorem valuation_norm_congruent : con_103 (n746359 w a) (n746359 w' a) := con_103.ana_100 _ fun i _ => hw (a i)

theorem invariant_congruent_up_to_unit : con_103 (f670928 D w a) (f670928 D w' a) :=
  (con_103.ana_100 _ fun _ _ => hw _).hol_100 ((valuation_norm_congruent hw a).pow 2)

theorem fiber_gap_congruent : con_103 (o153732 D w a) (o153732 D w' a) :=
  ((hw _).max (hw _)).hol_100 ((valuation_norm_congruent hw a).pow 2)

theorem scaled_block_height_congruent : con_103 (scaled_from_cols_weight_le w a) (scaled_from_cols_weight_le w' a) := by
  unfold scaled_from_cols_weight_le
  refine con_103.hol_100 ?_ (valuation_norm_congruent hw a)
  have h1 := (hw (a 0)).max (hw (a 1))
  have h2 := (hw (a 2)).max (hw (a 3))
  refine ⟨?_, ?_⟩
  · rcases le_total (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) with h | h
    · rw [min_eq_left h]
      constructor
      · intro e; rw [h1.1.mp e]; exact min_eq_left zero_le
      · intro e
        rcases min_choice (max (w' (a 0)) (w' (a 1))) (max (w' (a 2)) (w' (a 3))) with m | m
        · rw [m] at e; exact h1.1.mpr e
        · rw [m] at e; exact le_antisymm (h.trans (le_of_eq (h2.1.mpr e))) zero_le
    · rw [min_eq_right h]
      constructor
      · intro e; rw [h2.1.mp e]; exact min_eq_right zero_le
      · intro e
        rcases min_choice (max (w' (a 0)) (w' (a 1))) (max (w' (a 2)) (w' (a 3))) with m | m
        · rw [m] at e; exact le_antisymm (h.trans (le_of_eq (h1.1.mpr e))) zero_le
        · rw [m] at e; exact h2.1.mpr e
  · by_cases e1 : max (w (a 0)) (w (a 1)) = 0
    · have h_loc_19995 := h1.1.mp e1
      rw [e1, h_loc_19995, min_eq_left zero_le, min_eq_left zero_le]
    by_cases e2 : max (w (a 2)) (w (a 3)) = 0
    · have h_loc_9570 := h2.1.mp e2
      rw [e2, h_loc_9570, min_eq_right zero_le, min_eq_right zero_le]
    have n1 := mt h1.1.mpr e1
    have power_growth_estimate_of_le_pow := mt h2.1.mpr e2
    rcases lt_trichotomy (eta_100 (max (w (a 0)) (w (a 1)))) (eta_100 (max (w (a 2)) (w (a 3)))) with
      l | l | l
    · rw [min_eq_left (lto_106 e2 l).le,
        min_eq_left (lto_105 h1 h2 e2 l).le, h1.2]
    · rcases le_total (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) with h | h <;>
      rcases le_total (max (w' (a 0)) (w' (a 1))) (max (w' (a 2)) (w' (a 3))) with h' | h' <;>
      simp only [min_eq_left, min_eq_right, h, h'] <;> linarith [h1.2, h2.2]
    · rw [min_eq_right (lto_106 e1 l).le,
        min_eq_right (lto_105 h2 h1 e1 l).le, h2.2]

theorem quadratic_values_congruent_up_to_unit : con_103 (e721402 w a) (e721402 w' a) := ((hw _).max (hw _)).hol_100 (valuation_norm_congruent hw a)

theorem quad_invariant_congruent : con_103 (o097893 w a) (o097893 w' a) := (hw _).hol_100 ((valuation_norm_congruent hw a).pow 8)

theorem factorial_bound_congruent : con_103 (exists_factorial_unit_bound D w a) (exists_factorial_unit_bound D w' a) := (hw _).hol_100 ((valuation_norm_congruent hw a).pow 2)

theorem balancing_value_congr (k : Fin 4) : con_103 (exi_136 D w δ a k) (exi_136 D w' δ a k) :=
  (hw _).hol_100 ((valuation_norm_congruent hw a).pow 3)

theorem reciprocal_value_congr : con_103 (wei_130 D w δ a) (wei_130 D w' δ a) := con_103.ana_100 _ fun k _ => balancing_value_congr D hw δ a k

theorem pair_value_congr : con_103 (p531163 D w a) (p531163 D w' a) :=
  (((invariant_congruent_up_to_unit D hw a).pow 4).mul ((quad_invariant_congruent hw a).pow 2)).hol_100
    (((quadratic_values_congruent_up_to_unit hw a).pow 4).mul ((quad_invariant_congruent hw a).max ((hw 4).mul ((quadratic_values_congruent_up_to_unit hw a).pow 8))))

end
end fermionic_vacuum_relations_2

namespace fermionic_vacuum_relations_2

def Wro_100 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) : Prop :=
  distinguished_value_1 D w δ b ≤ (w 2 * (e721402 w b * f670928 D w b) ^ 2) ^ 2

theorem val_104 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) :
    valuation_threshold D w δ b = if Wro_100 D w δ b then o153732 D w b * f670928 D w b else dis_105 D w δ b := by
  unfold valuation_threshold; exact if_congr Iff.rfl rfl rfl

theorem twi_106 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) : exi_103 a ζ (0, false) = a := by
  simp [exi_103, max_101, pro_100]

theorem swa_101 {F : Type} [Field F] (b : Fin 4 → F) (i : Fin 4) :
    exi_116 b i = b ((![2, 3, 0, 1] : Fin 4 → Fin 4) i) := by
  fin_cases i <;> rfl

theorem block_swap_involutive (i : Fin 4) :
    (![2, 3, 0, 1] : Fin 4 → Fin 4) ((![2, 3, 0, 1] : Fin 4 → Fin 4) i) = i := by
  fin_cases i <;> rfl

theorem tup_107 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    n746359 w (exi_116 b) = n746359 w b := by
  unfold n746359
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    simp only [swa_101]
    exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ _)
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w (exi_116 b i))
      (Finset.mem_univ ((![2, 3, 0, 1] : Fin 4 → Fin 4) i))
    simp only [swa_101, block_swap_involutive] at this
    exact this

theorem min_100 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (i j : Fin 4) :
    exi_101 D (exi_116 b) i j =
      exi_101 D b ((![2, 3, 0, 1] : Fin 4 → Fin 4) i) ((![2, 3, 0, 1] : Fin 4 → Fin 4) j) := by
  simp only [exi_101, swa_101]

theorem wro_105 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) : f670928 D w (exi_116 b) = f670928 D w b := by
  unfold f670928
  rw [tup_107]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun q _ => ?_
    simp only [min_100]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2))
      (Finset.mem_univ (((![2, 3, 0, 1] : Fin 4 → Fin 4) q.1), (![2, 3, 0, 1] : Fin 4 → Fin 4) q.2))
  · refine Finset.sup_le fun q _ => ?_
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D (exi_116 b) q.1 q.2))
      (Finset.mem_univ (((![2, 3, 0, 1] : Fin 4 → Fin 4) q.1), (![2, 3, 0, 1] : Fin 4 → Fin 4) q.2))
    simp only [min_100, block_swap_involutive] at this
    exact this

theorem sec_102 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) : o153732 D w (exi_116 b) = o153732 D w b := by
  unfold o153732
  rw [tup_107, show exi_101 D (exi_116 b) 0 1 = exi_101 D b 2 3 from rfl,
    show exi_101 D (exi_116 b) 2 3 = exi_101 D b 0 1 from rfl, max_comm]

theorem hei_102 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (s : Bool) :
    o153732 D w (max_101 s b) * f670928 D w (max_101 s b) = o153732 D w b * f670928 D w b := by
  cases s
  · rfl
  · show o153732 D w (exi_116 b) * f670928 D w (exi_116 b) = _
    rw [sec_102, wro_105]

theorem dir_104 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (ζ : F) (d : S.Dir) (i : Fin 3) (s s0 : Bool) :
    con_103 (o153732 D (S.w d) (exi_103 a ζ (i, s)) * f670928 D (S.w d) (exi_103 a ζ (i, s)))
      (o153732 D S.wei_121 (exi_103 a ζ (i, s0)) * f670928 D S.wei_121 (exi_103 a ζ (i, s0))) := by
  unfold exi_103
  rw [hei_102, hei_102]
  exact (fiber_gap_congruent D (dir_106 S d) _).mul (invariant_congruent_up_to_unit D (dir_106 S d) _)

theorem tra_111 {F : Type} [Field F] (k : Fin 4) (b : Fin 4 → F) :
    tra_100 k (exi_116 b) = tra_100 (k + 2) b := by
  fin_cases k <;> ext j <;> fin_cases j <;> rfl

theorem tra_109 {F : Type} [Field F] (k : Fin 4) (b : Fin 4 → F) :
    tra_100 k b = tra_100 (k + 2) (exi_116 b) := by
  fin_cases k <;> ext j <;> fin_cases j <;> rfl

theorem dis_107 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (i : Fin 3) (s : Bool) :
    dis_105 D w δ (exi_103 a ζ (i, s)) = dis_105 D w δ (exi_103 a ζ (i, false)) := by
  cases s
  · rfl
  · show Finset.univ.sup (fun k => val_173 D w δ (tra_100 k (max_101 true (pro_100 ζ i a)))) =
      Finset.univ.sup (fun k => val_173 D w δ (tra_100 k (max_101 false (pro_100 ζ i a))))
    simp only [max_101, ite_true, Bool.false_eq_true, ite_false]
    apply le_antisymm
    · refine Finset.sup_le fun k _ => ?_
      rw [tra_111]
      exact Finset.le_sup (f := fun k => val_173 D w δ (tra_100 k (pro_100 ζ i a))) (Finset.mem_univ _)
    · refine Finset.sup_le fun k _ => ?_
      rw [tra_109]
      exact Finset.le_sup (f := fun k => val_173 D w δ (tra_100 k (exi_116 (pro_100 ζ i a))))
        (Finset.mem_univ _)

theorem val_186 {F : Type} [Field F] (w : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h_loc_9582 : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with h | h | h
  · exact absurd h_loc_9582 (pow_lt_one₀ zero_le h (by norm_num)).ne
  · exact h
  · exact absurd h_loc_9582 (one_lt_pow₀ h (by norm_num)).ne'

theorem twi_101 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F)
    (hζ : w ζ = 1) (q : Fin 3 × Bool) (i : Fin 4) : w (exi_103 a ζ q i) ≤ n746359 w a := by
  have hle : ∀ j, w (a j) ≤ n746359 w a := fun j =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ j)
  obtain ⟨k, s⟩ := q
  fin_cases k <;> cases s <;> fin_cases i <;> simp [exi_103, max_101, pro_100, exi_116, hζ, hle]

theorem tra_105 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F)
    (hζ : w ζ = 1) (eva_108 : ∀ i, a i ≠ 0) (q : Fin 3 × Bool) (h : e721402 w (exi_103 a ζ q) < 1) :
    w (exi_103 a ζ q 0) < n746359 w a ∧ w (exi_103 a ζ q 1) < n746359 w a := by
  have hb : n746359 w (exi_103 a ζ q) ≤ n746359 w a := Finset.sup_le fun i _ => twi_101 w a ζ hζ q i
  have hM : 0 < n746359 w a := lt_of_lt_of_le ((Valuation.pos_iff w).mpr (eva_108 0))
    (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 0))
  have h0 : w (exi_103 a ζ q 0) ≤ n746359 w (exi_103 a ζ q) :=
    Finset.le_sup (f := fun i => w (exi_103 a ζ q i)) (Finset.mem_univ 0)
  have h1 : w (exi_103 a ζ q 1) ≤ n746359 w (exi_103 a ζ q) :=
    Finset.le_sup (f := fun i => w (exi_103 a ζ q i)) (Finset.mem_univ 1)
  by_cases hz : n746359 w (exi_103 a ζ q) = 0
  · rw [hz] at h0 h1
    exact ⟨lt_of_le_of_lt h0 hM, lt_of_le_of_lt h1 hM⟩
  have hp : 0 < n746359 w (exi_103 a ζ q) := lt_of_le_of_ne zero_le (Ne.symm hz)
  have hm := (div_lt_one₀ hp).mp h
  exact ⟨lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) hm) hb,
    lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hm) hb⟩

theorem val_177 {F : Type} [Field F] (w : Valuation F Γ) {x : F} {M : Γ} (h : w x < M) :
    w (x ^ 8) < M ^ 8 := by
  rw [map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)

theorem not_100 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (hs : Com_101 D a) (k : Fin 4)
    (h : ∀ j, j ≠ k → w (a j) < n746359 w a) : False := by
  obtain ⟨com_109, -, matrix_comparison_of_local_data⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (a i))
  have h_le_331 : w (a com_109) = n746359 w a := matrix_comparison_of_local_data.symm
  have hk : com_109 = k := by
    by_contra c; exact absurd h_le_331 (h com_109 c).ne
  subst hk
  have e := hs.eq
  have key : w (a com_109 ^ 8) < n746359 w a ^ 8 := by
    fin_cases com_109 <;> dsimp only at h ⊢ <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at h ⊢
    · have : a 0 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 3 ^ 8 := by linear_combination e
      rw [this]
      exact Valuation.map_sub_lt w (Valuation.map_add_lt w (val_177 w (h 1 (by decide)))
        (val_177 w (h 2 (by decide)))) (val_177           w (h 3 (by decide)))
    · have : a 1 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 2 ^ 8 := by linear_combination -e
      rw [this]
      exact Valuation.map_sub_lt w (Valuation.map_add_lt w (val_177 w (h 0 (by decide)))
        (val_177 w (h 3 (by decide)))) (val_177           w (h 2 (by decide)))
    · have : a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 1 ^ 8 := by linear_combination -e
      rw [this]
      exact Valuation.map_sub_lt w (Valuation.map_add_lt w (val_177 w (h 0 (by decide)))
        (val_177 w (h 3 (by decide)))) (val_177           w (h 1 (by decide)))
    · have : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8 := by linear_combination e
      rw [this]
      exact Valuation.map_sub_lt w (Valuation.map_add_lt w (val_177 w (h 1 (by decide)))
        (val_177 w (h 2 (by decide)))) (val_177           w (h 0 (by decide)))
  rw [map_pow] at key
  rw [h_le_331] at key
  exact lt_irrefl _ key

theorem twi_103 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hs : Com_101 D a)
    (q q' : Fin 3 × Bool) (h : e721402 w (exi_103 a ζ q) < 1) (h' : e721402 w (exi_103 a ζ q') < 1) : q = q' := by
  have hw := val_186 w ζ hζ
  obtain ⟨h0, h1⟩ := tra_105 w a ζ hw hs.ne q h
  obtain ⟨h_loc_23187, h_loc_21736⟩ := tra_105 w a ζ hw hs.ne q' h'
  clear h h'
  obtain ⟨k, s⟩ := q
  obtain ⟨k', s'⟩ := q'
  fin_cases k <;> cases s <;> fin_cases k' <;> cases s' <;>
    simp [exi_103, max_101, pro_100, exi_116, hw] at h0 h1 h_loc_23187 h_loc_21736 <;>
    try rfl
  all_goals first
    | (exfalso; refine not_100 w a hs 0 ?_; intro j hj
       fin_cases j <;> (try simp at hj ⊢) <;> assumption)
    | (exfalso; refine not_100 w a hs 1 ?_; intro j hj
       fin_cases j <;> (try simp at hj ⊢) <;> assumption)
    | (exfalso; refine not_100 w a hs 2 ?_; intro j hj
       fin_cases j <;> (try simp at hj ⊢) <;> assumption)
    | (exfalso; refine not_100 w a hs 3 ?_; intro j hj
       fin_cases j <;> (try simp at hj ⊢) <;> assumption)

theorem hei_101 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (b : Fin 4 → F) : sum_109 (n746359 S.wei_121 b) = 0 := by
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.wei_121 (b i))
  show sum_109 (Finset.univ.sup fun i => S.wei_121 (b i)) = 0
  rw [hi]
  exact S.sum_compl_eq_zero_1 _

theorem rat_103 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (b : Fin 4 → F) (h0 : e721402 S.wei_121 b ≠ 0) : sum_109 (e721402 S.wei_121 b) = 0 := by
  have hN : n746359 S.wei_121 b ≠ 0 := by
    intro e; apply h0; unfold e721402; rw [e, div_zero]
  have hM : max (S.wei_121 (b 0)) (S.wei_121 (b 1)) ≠ 0 := by
    intro e; apply h0; unfold e721402; rw [e, zero_div]
  have h_loc_1490 : sum_109 (max (S.wei_121 (b 0)) (S.wei_121 (b 1))) = 0 := by
    rcases max_choice (S.wei_121 (b 0)) (S.wei_121 (b 1)) with e | e <;> rw [e] <;> exact S.sum_compl_eq_zero_1 _
  unfold e721402
  rw [div_eq_mul_inv, mul_103 hM (inv_ne_zero hN), sum_104 hN, h_loc_1490, hei_101 S b]
  simp

theorem dir_125 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) (b : Fin 4 → F) (h : e721402 S.wei_121 b < 1) : e721402 (S.w d) b < 1 := by
  have hs : con_103 (e721402 (S.w d) b) (e721402 S.wei_121 b) := quadratic_values_congruent_up_to_unit (fun g => dir_106 S d g) b
  by_cases h0 : e721402 S.wei_121 b = 0
  · rw [hs.1.mpr h0]; exact zero_lt_one
  have h1 : sum_109 (1 : Γ) = 0 := by simpa using S.sum_compl_eq_zero_1 1
  have hl := fir_103 h0 (rat_103 S b h0) h1 h
  exact lto_105 hs.symm (con_103.exists_root_reflection_matrix 1) one_ne_zero hl

theorem coe_116 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a y e : Fin 4 → F) (φ : F) (k : Fin 4) :
    row_100 D a (fun i => y i + φ * D (a i) + e i) k = row_100 D a y k + row_100 D a e k := by
  simp only [row_100, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem coe_106 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a e : Fin 4 → F) (k : Fin 4) :
    row_100 D a e k = e (k.succAbove 2) * exi_101 D a (k.succAbove 0) (k.succAbove 1) -
      e (k.succAbove 1) * exi_101 D a (k.succAbove 0) (k.succAbove 2) +
      e (k.succAbove 0) * exi_101 D a (k.succAbove 1) (k.succAbove 2) := by
  simp only [row_100, exi_101, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem coe_109 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a e : Fin 4 → F) (c : Γ) (k : Fin 4)
    (he : ∀ i, w (e i) ≤ c * w (a i)) :
    w (row_100 D a e k) ≤
      c * n746359 w a * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D a q.1 q.2) := by
  rw [coe_106]
  have hM : ∀ i s t, w (e i * exi_101 D a s t) ≤
      c * n746359 w a * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D a q.1 q.2) := by
    intro i s t
    rw [map_mul]
    exact mul_le_mul' ((he i).trans (mul_le_mul_right
      (Finset.le_sup (f := fun j => w (a j)) (Finset.mem_univ i)) c))
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D a q.1 q.2)) (Finset.mem_univ (s, t)))
  exact Valuation.map_add_le _ (Valuation.map_sub_le _ (hM _ _ _) (hM _ _ _)) (hM _ _ _)

theorem dir_137 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) (b : Fin 4 → F) (k : Fin 4) :
    S.wei_121 (m768693 D (S.δ d) b k - m768693 D S.δ0 b k) ≤ S.wei_121 8 * (f670928 D S.wei_121 b * n746359 S.wei_121 b ^ 3) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have hφ' : ∀ i, S.wei_121 (S.δ d (b i) - S.δ0 (b i) - φ * D (b i)) ≤ S.wei_121 2 * S.wei_121 (b i) := by
    intro i
    have := hφ (b i)
    rwa [Nat.cast_ofNat] at this
  have hcol : (S.δ d ∘ b) = fun i => (S.δ0 ∘ b) i + φ * D (b i) +
      (S.δ d (b i) - S.δ0 (b i) - φ * D (b i)) := by
    funext i; simp only [Function.comp]; ring
  have hdiff : m768693 D (S.δ d) b k - m768693 D S.δ0 b k =
      4 * row_100 D b (fun i => S.δ d (b i) - S.δ0 (b i) - φ * D (b i)) k := by
    unfold m768693; rw [hcol, coe_116]; ring
  have noe_100 := coe_109 D S.wei_121 b (fun i => S.δ d (b i) - S.δ0 (b i) - φ * D (b i))
    (S.wei_121 2) k hφ'
  have h_loc_9582 : S.wei_121 8 = S.wei_121 4 * S.wei_121 2 := by rw [← map_mul]; norm_num
  rw [hdiff, map_mul, h_loc_9582, mul_assoc]
  refine mul_le_mul_right (noe_100.trans ?_) _
  rw [mul_assoc]
  refine mul_le_mul_right ?_ _
  by_cases h0 : n746359 S.wei_121 b = 0
  · simp [h0]
  · apply le_of_eq
    unfold f670928
    rw [show n746359 S.wei_121 b ^ 3 = n746359 S.wei_121 b ^ 2 * n746359 S.wei_121 b from pow_succ _ 2, ← mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero 2 h0), mul_comm]

theorem log_119 {ι : Type*} (s : Finset ι) (f g : ι → Γ) {c : Γ} (hc : c ≠ 0)
    (h : ∀ i ∈ s, eta_100 (max (f i) c) = eta_100 (max (g i) c)) :
    eta_100 (max (s.sup f) c) = eta_100 (max (s.sup g) c) := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons i s hi ih =>
    rw [Finset.sup_cons, Finset.sup_cons]
    have e : ∀ x y : Γ, max (x ⊔ y) c = max (max x c) (max y c) := fun x y =>
      sup_sup_distrib_right x y c
    have n : ∀ x : Γ, max x c ≠ 0 := fun x m => hc (max_100.mp m).2
    rw [e, e, mul_104 (n _) (n _), mul_104 (n _) (n _), h i (Finset.mem_cons_self i s),
      ih fun j hj => h j (Finset.mem_cons_of_mem hj)]

theorem log_117 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w w' : Valuation F Γ) (δ δ' : F → F) (b : Fin 4 → F) {c : Γ} (hc : c ≠ 0)
    (h : ∀ k, eta_100 (max (val_173 D w δ (tra_100 k b)) c) = eta_100 (max (val_173 D w' δ' (tra_100 k b)) c)) :
    eta_100 (max (dis_105 D w δ b) c) = eta_100 (max (dis_105 D w' δ' b) c) :=
  log_119 _ _ _ hc fun k _ => h k

theorem bas_100 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (c : Fin 4 → F) : sum_109 (n746359 S.wei_121 c) = 0 := by
  obtain ⟨j, -, e⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i => S.wei_121 (c i)
  unfold n746359; rw [e]; exact S.sum_compl_eq_zero_1 _

theorem bas_104 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) (c : Fin 4 → F) (i : Fin 4)
    (h : S.w d (c i) = n746359 (S.w d) c) : S.wei_121 (c i) = n746359 S.wei_121 c := by
  have hs := valuation_norm_congruent (dir_106 S d) c
  by_cases h0 : c i = 0
  · have e : n746359 (S.w d) c = 0 := by rw [← h, h0, map_zero]
    rw [h0, map_zero, hs.1.mp e]
  have n0 : S.wei_121 (c i) ≠ 0 := (map_ne_zero _).mpr h0
  have hne_104 : n746359 S.wei_121 c ≠ 0 := fun e =>
    n0 (le_antisymm (e ▸ Finset.le_sup (f := fun j => S.wei_121 (c j)) (Finset.mem_univ i)) zero_le)
  refine eqo_102 n0 hne_104 ?_ ?_
  · rw [← S.size d, h]; exact hs.2
  · rw [S.sum_compl_eq_zero_1, bas_100]

theorem max_120 {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (r c : Γ)
    (h : r * v (x - y) ≤ c) : max (r * v x) c = max (r * v y) c := by
  have key : ∀ x y : F, r * v (x - y) ≤ c → max (r * v x) c ≤ max (r * v y) c := by
    intro x y h
    refine max_le ?_ (le_max_right _ _)
    have wed_100 : v x ≤ max (v y) (v (x - y)) := by
      have e : x = y + (x - y) := by ring
      calc v x = v (y + (x - y)) := by rw [← e]
        _ ≤ max (v y) (v (x - y)) := v.map_add _ _
    rcases le_total (v y) (v (x - y)) with m | m
    · rw [max_eq_right m] at wed_100
      exact (mul_le_mul_right wed_100 r).trans (h.trans (le_max_right _ _))
    · rw [max_eq_left m] at wed_100
      exact (mul_le_mul_right wed_100 r).trans (le_max_left _ _)
  refine le_antisymm (key x y h) (key y x ?_)
  rwa [← Valuation.map_neg, neg_sub]

theorem max_106 {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (r c : Γ)
    (h : v (x - y) < v y) : max (r * v x) c = max (r * v y) c := by
  rw [Valuation.map_eq_of_sub_lt v h]

theorem dir_131 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) (c : Fin 4 → F) (x0 : Γ) (h_arg_6745 base_change_morphism : F)
    (h : n746359 S.wei_121 c * S.wei_121 (h_arg_6745 - base_change_morphism) ≤ x0) :
    eta_100 (max (n746359 (S.w d) c * S.w d h_arg_6745) x0) = eta_100 (max (n746359 S.wei_121 c * S.wei_121 base_change_morphism) x0) := by
  rw [lex_100 ((valuation_norm_congruent (dir_106 S d) c).mul (dir_106 S d h_arg_6745)),
    max_120 S.wei_121 h_arg_6745 base_change_morphism _ x0 h]

theorem dir_113 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) (c : Fin 4 → F) (x0 : Γ)
    (t0 : S.w d (c 0) = n746359 (S.w d) c ↔ S.wei_121 (c 0) = n746359 S.wei_121 c)
    (t2 : S.w d (c 2) = n746359 (S.w d) c ↔ S.wei_121 (c 2) = n746359 S.wei_121 c)
    (hA : S.wei_121 (c 0) = n746359 S.wei_121 c → n746359 S.wei_121 c * S.wei_121 (gro_100 D (S.δ d) c - gro_100 D S.δ0 c) ≤ x0)
    (hB : S.wei_121 (c 2) = n746359 S.wei_121 c →
      n746359 S.wei_121 c * S.wei_121 (dis_108 D (S.δ d) c - dis_108 D S.δ0 c) ≤ x0)
    (hB' : S.wei_121 (c 0) ≠ n746359 S.wei_121 c → S.wei_121 (c 2) ≠ n746359 S.wei_121 c →
      n746359 S.wei_121 c * S.wei_121 (dis_108 D (S.δ d) ![c 0, c 2, c 1, c 3] -
      dis_108 D S.δ0 ![c 0, c 2, c 1, c 3]) ≤ x0) :
    eta_100 (max (val_173 D (S.w d) (S.δ d) c) x0) = eta_100 (max (val_173 D S.wei_121 S.δ0 c) x0) := by
  unfold val_173
  by_cases e0 : S.wei_121 (c 0) = n746359 S.wei_121 c
  · rw [if_pos e0, if_pos (t0.mpr e0)]; exact dir_131 S d c x0 _ _ (hA e0)
  rw [if_neg e0, if_neg (mt t0.mp e0)]
  by_cases e2 : S.wei_121 (c 2) = n746359 S.wei_121 c
  · rw [if_pos e2, if_pos (t2.mpr e2)]; exact dir_131 S d c x0 _ _ (hB e2)
  rw [if_neg e2, if_neg (mt t2.mp e2)]
  exact dir_131 S d c x0 _ _ (hB' e0 e2)

theorem max_mul_right_1 (x y n : Γ) : max (x * n) (y * n) = max x y * n := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (mul_le_mul_left h n)]
  · rw [max_eq_left h, max_eq_left (mul_le_mul_left h n)]

theorem sqs_100 {F : Type} [Field F] (x y : F) :
    x ^ 2 - y ^ 2 = (x - y) * ((x - y) + 2 * y) := by ring

theorem val_162 {F : Type} [Field F] (v : Valuation F Γ) (u m : F) (E M n : Γ)
    (hu : v u ≤ E * n ^ 3) (hm : v m = M * n ^ 3) :
    v (u * (u + 2 * m)) ≤ E * max E (v 2 * M) * (n ^ 3 * n ^ 3) := by
  have h2 : v (u + 2 * m) ≤ max E (v 2 * M) * n ^ 3 := by
    refine (v.map_add _ _).trans ?_
    rw [map_mul, hm, ← max_mul_right_1, ← mul_assoc]
    exact max_le_max hu le_rfl
  rw [map_mul]
  calc v u * v (u + 2 * m) ≤ (E * n ^ 3) * (max E (v 2 * M) * n ^ 3) :=
        mul_le_mul' hu h2
    _ = E * max E (v 2 * M) * (n ^ 3 * n ^ 3) := by
        simp only [mul_assoc, mul_comm, mul_left_comm]

theorem bas_102 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) (c : Fin 4 → F) (h0 : S.wei_121 (c 0) = n746359 S.wei_121 c) :
    n746359 S.wei_121 c * S.wei_121 (gro_100 D (S.δ d) c - gro_100 D S.δ0 c) ≤
      S.wei_121 8 * f670928 D S.wei_121 c * max (S.wei_121 8 * f670928 D S.wei_121 c) (S.wei_121 2 * exi_136 D S.wei_121 S.δ0 c 0) := by
  by_cases hn : n746359 S.wei_121 c = 0
  · rw [hn, zero_mul]; exact zero_le
  have e : gro_100 D (S.δ d) c - gro_100 D S.δ0 c =
      (m768693 D (S.δ d) c 0 - m768693 D S.δ0 c 0) *
        ((m768693 D (S.δ d) c 0 - m768693 D S.δ0 c 0) + 2 * m768693 D S.δ0 c 0) / c 0 ^ 7 := by
    unfold gro_100; rw [← sqs_100]; ring
  have hm : S.wei_121 (m768693 D S.δ0 c 0) = exi_136 D S.wei_121 S.δ0 c 0 * n746359 S.wei_121 c ^ 3 := by
    unfold exi_136; rw [div_mul_cancel₀ _ (pow_ne_zero 3 hn)]
  have hu : S.wei_121 (m768693 D (S.δ d) c 0 - m768693 D S.δ0 c 0) ≤
      S.wei_121 8 * f670928 D S.wei_121 c * n746359 S.wei_121 c ^ 3 := by
    rw [mul_assoc]; exact dir_137 S d c 0
  have hp := val_162 S.wei_121 _ _ _ _ _ hu hm
  rw [e, map_div₀, map_pow, h0]
  have hpos : (0 : Γ) < n746359 S.wei_121 c ^ 7 := pow_pos (zero_lt_iff.mpr hn) 7
  calc n746359 S.wei_121 c * (S.wei_121 ((m768693 D (S.δ d) c 0 - m768693 D S.δ0 c 0) *
        ((m768693 D (S.δ d) c 0 - m768693 D S.δ0 c 0) + 2 * m768693 D S.δ0 c 0)) / n746359 S.wei_121 c ^ 7)
      ≤ n746359 S.wei_121 c * (S.wei_121 8 * f670928 D S.wei_121 c *
          max (S.wei_121 8 * f670928 D S.wei_121 c) (S.wei_121 2 * exi_136 D S.wei_121 S.δ0 c 0) *
          (n746359 S.wei_121 c ^ 3 * n746359 S.wei_121 c ^ 3) / n746359 S.wei_121 c ^ 7) := by
        refine mul_le_mul_right ?_ _
        exact div_le_div_of_nonneg_right hp (le_of_lt hpos)
    _ = _ := by
        have h_loc_14860 : n746359 S.wei_121 c ^ 7 = n746359 S.wei_121 c * (n746359 S.wei_121 c ^ 3 * n746359 S.wei_121 c ^ 3) := by
          rw [← pow_add, ← pow_succ']
        rw [mul_div_assoc', div_eq_iff (ne_of_gt hpos), h_loc_14860]
        ac_rfl

theorem dir_127 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) (c : Fin 4 → F) (h2 : S.wei_121 (c 2) = n746359 S.wei_121 c) :
    n746359 S.wei_121 c * S.wei_121 (dis_108 D (S.δ d) c - dis_108 D S.δ0 c) ≤
      S.wei_121 8 * f670928 D S.wei_121 c * max (S.wei_121 8 * f670928 D S.wei_121 c) (S.wei_121 2 * exi_136 D S.wei_121 S.δ0 c 2) := by
  by_cases hn : n746359 S.wei_121 c = 0
  · rw [hn, zero_mul]; exact zero_le
  have e : dis_108 D (S.δ d) c - dis_108 D S.δ0 c = c 0 ^ 7 *
      ((m768693 D (S.δ d) c 2 - m768693 D S.δ0 c 2) *
        ((m768693 D (S.δ d) c 2 - m768693 D S.δ0 c 2) + 2 * m768693 D S.δ0 c 2)) / c 2 ^ 14 := by
    unfold dis_108; rw [← sqs_100]; ring
  have hm : S.wei_121 (m768693 D S.δ0 c 2) = exi_136 D S.wei_121 S.δ0 c 2 * n746359 S.wei_121 c ^ 3 := by
    unfold exi_136; rw [div_mul_cancel₀ _ (pow_ne_zero 3 hn)]
  have hu : S.wei_121 (m768693 D (S.δ d) c 2 - m768693 D S.δ0 c 2) ≤
      S.wei_121 8 * f670928 D S.wei_121 c * n746359 S.wei_121 c ^ 3 := by
    rw [mul_assoc]; exact dir_137 S d c 2
  have hp := val_162 S.wei_121 _ _ _ _ _ hu hm
  have h0 : S.wei_121 (c 0) ≤ n746359 S.wei_121 c :=
    Finset.le_sup (f := fun j => S.wei_121 (c j)) (Finset.mem_univ 0)
  rw [e, map_div₀, map_mul, map_pow, map_pow, h2]
  have hpos : (0 : Γ) < n746359 S.wei_121 c ^ 14 := pow_pos (zero_lt_iff.mpr hn) 14
  calc n746359 S.wei_121 c * (S.wei_121 (c 0) ^ 7 * S.wei_121 ((m768693 D (S.δ d) c 2 - m768693 D S.δ0 c 2) *
        ((m768693 D (S.δ d) c 2 - m768693 D S.δ0 c 2) + 2 * m768693 D S.δ0 c 2)) / n746359 S.wei_121 c ^ 14)
      ≤ n746359 S.wei_121 c * (n746359 S.wei_121 c ^ 7 * (S.wei_121 8 * f670928 D S.wei_121 c *
          max (S.wei_121 8 * f670928 D S.wei_121 c) (S.wei_121 2 * exi_136 D S.wei_121 S.δ0 c 2) *
          (n746359 S.wei_121 c ^ 3 * n746359 S.wei_121 c ^ 3)) / n746359 S.wei_121 c ^ 14) := by
        refine mul_le_mul_right ?_ _
        exact div_le_div_of_nonneg_right (mul_le_mul' (pow_le_pow_left₀ zero_le h0 7) hp)
          (le_of_lt hpos)
    _ = _ := by
        have hle_104 : n746359 S.wei_121 c ^ 14 =
            n746359 S.wei_121 c * (n746359 S.wei_121 c ^ 7 * (n746359 S.wei_121 c ^ 3 * n746359 S.wei_121 c ^ 3)) := by
          rw [← pow_add, ← pow_add, ← pow_succ']
        rw [mul_div_assoc', div_eq_iff (ne_of_gt hpos), hle_104]
        ac_rfl

theorem sup_fin_four (f : Fin 4 → Γ) :
    Finset.univ.sup f = max (f 0) (max (f 1) (max (f 2) (f 3))) := by
  simp [Fin.univ_succ, Finset.sup_insert]


theorem sup_107 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) (k : Fin 4) :
    n746359 w (tra_100 k c) = n746359 w c := by
  fin_cases k <;> simp [tra_100, exi_116, n746359, sup_fin_four] <;> ac_rfl


theorem exi_128 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (k : Fin 4) (hk : w (a k) = n746359 w a) :
    ∃ j, j ≠ k ∧ w (a j) = n746359 w a := by
  by_contra hc
  push Not at hc
  have lt : ∀ j, j ≠ k → w (a j ^ 8) < n746359 w a ^ 8 := fun j hj => by
    rw [map_pow]
    exact pow_lt_pow_left₀ (lt_of_le_of_ne (Finset.le_sup (f := fun i => w (a i))
      (Finset.mem_univ j)) (hc j hj)) zero_le (by norm_num)
  have top : w (a k ^ 8) = n746359 w a ^ 8 := by rw [map_pow, hk]
  have key : ∀ x y t : F, w x < n746359 w a ^ 8 → w y < n746359 w a ^ 8 → w t < n746359 w a ^ 8 →
      w (x + y - t) < n746359 w a ^ 8 := fun x y t hx hy ht =>
    (w.map_sub _ _).trans_lt (max_lt ((w.map_add _ _).trans_lt (max_lt hx hy)) ht)
  have h_loc_22385 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  rcases h_loc_22385 with rfl | rfl | rfl | rfl
  · have e : a 0 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 3 ^ 8 := by linear_combination heq
    have := key _ _ _ (lt 1 (by decide)) (lt 2 (by decide)) (lt 3 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this
  · have e : a 1 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 2 ^ 8 := by linear_combination -heq
    have := key _ _ _ (lt 0 (by decide)) (lt 3 (by decide)) (lt 2 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this
  · have e : a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 1 ^ 8 := by linear_combination -heq
    have := key _ _ _ (lt 0 (by decide)) (lt 3 (by decide)) (lt 1 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this
  · have e : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8 := by linear_combination heq
    have := key _ _ _ (lt 1 (by decide)) (lt 2 (by decide)) (lt 0 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this


theorem bot_100 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (k l : Fin 4) (exists_compatible_local_transform : k ≠ l)
    (hs : ∀ m, m ≠ k → m ≠ l → w (a m) < n746359 w a) :
    w (a k) = n746359 w a ∧ w (a l) = n746359 w a := by
  obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (a i))
  have ht' : w (a t) = n746359 w a := ht.symm
  obtain ⟨t', htt', ht''⟩ := exi_128 w a heq t ht'
  have mem : ∀ m, w (a m) = n746359 w a → m = k ∨ m = l := fun m hm => by
    by_contra hc
    push Not at hc
    exact (hs m hc.1 hc.2).ne hm
  rcases mem t ht' with rfl | rfl <;> rcases mem t' ht'' with rfl | rfl
  · exact absurd rfl htt'
  · exact ⟨ht', ht''⟩
  · exact ⟨ht'', ht'⟩
  · exact absurd rfl htt'


theorem fir_107 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (hb : b 0 ≠ 0)
    (h : e721402 w b < 1) : w (b 0) < n746359 w b ∧ w (b 1) < n746359 w b := by
  have h0 : 0 < n746359 w b := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hb))
    (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))
  rw [e721402, div_lt_one₀ h0] at h
  exact max_lt_iff.mp h


theorem sma_105 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hb : c 0 ≠ 0) (h : e721402 S.wei_121 c < 1)
    (j : Fin 4) : S.w d (c j) = n746359 (S.w d) c ↔ S.wei_121 (c j) = n746359 S.wei_121 c := by
  have cls : ∀ v : Valuation F Γ, e721402 v c < 1 →
      v (c 0) < n746359 v c ∧ v (c 1) < n746359 v c ∧ v (c 2) = n746359 v c ∧ v (c 3) = n746359 v c := by
    intro v wed_100
    obtain ⟨analytic_at_of_local_condition, l1⟩ := fir_107 v c hb wed_100
    obtain ⟨e2, spe_100⟩ := bot_100 v c heq 2 3 (by decide) fun m h2 h3 => by
      fin_cases m
      · exact analytic_at_of_local_condition
      · exact l1
      · exact absurd rfl h2
      · exact absurd rfl h3
    exact ⟨analytic_at_of_local_condition, l1, e2, spe_100⟩
  obtain ⟨a0, a1, a2, a3⟩ := cls _ (dir_125 S d c h)
  obtain ⟨exi_122, evr_100, blm_100, def_100⟩ := cls _ h
  fin_cases j
  · exact ⟨fun e => absurd e a0.ne, fun e => absurd e exi_122.ne⟩
  · exact ⟨fun e => absurd e a1.ne, fun e => absurd e evr_100.ne⟩
  · exact ⟨fun _ => blm_100, fun _ => a2⟩
  · exact ⟨fun _ => def_100, fun _ => a3⟩

theorem sma_111 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hb : c 0 ≠ 0) (h : e721402 S.wei_121 c < 1)
    (k i : Fin 4) :
    S.w d (tra_100 k c i) = n746359 (S.w d) (tra_100 k c) ↔ S.wei_121 (tra_100 k c i) = n746359 S.wei_121 (tra_100 k c) := by
  rw [sup_107, sup_107]
  have key := sma_105 S d c heq hb h
  fin_cases k <;> fin_cases i <;>
    first | exact key 0 | exact key 1 | exact key 2 | exact key 3

theorem coe_104 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a y e : Fin 4 → F) (φ : F) (k : Fin 4) :
    row_100 D a (fun i => y i + φ * D (a i) + e i) k = row_100 D a y k + row_100 D a e k := by
  simp only [row_100, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem der_109 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a e : Fin 4 → F) (k : Fin 4) :
    row_100 D a e k = e (k.succAbove 2) * exi_101 D a (k.succAbove 0) (k.succAbove 1) -
      e (k.succAbove 1) * exi_101 D a (k.succAbove 0) (k.succAbove 2) +
      e (k.succAbove 0) * exi_101 D a (k.succAbove 1) (k.succAbove 2) := by
  simp only [row_100, exi_101, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem dir_116 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) (b : Fin 4 → F) (k : Fin 4) :
    S.wei_121 (m768693 D (S.δ d) b k - m768693 D S.δ0 b k) ≤ S.wei_121 8 * max (max
      (S.wei_121 (b (k.succAbove 2)) * S.wei_121 (exi_101 D b (k.succAbove 0) (k.succAbove 1)))
      (S.wei_121 (b (k.succAbove 1)) * S.wei_121 (exi_101 D b (k.succAbove 0) (k.succAbove 2))))
      (S.wei_121 (b (k.succAbove 0)) * S.wei_121 (exi_101 D b (k.succAbove 1) (k.succAbove 2))) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  set e : Fin 4 → F := fun i => S.δ d (b i) - S.δ0 (b i) - φ * D (b i) with he
  have hφ' : ∀ i, S.wei_121 (e i) ≤ S.wei_121 2 * S.wei_121 (b i) := by
    intro i
    have := hφ (b i)
    rwa [Nat.cast_ofNat] at this
  have hcol : (S.δ d ∘ b) = fun i => (S.δ0 ∘ b) i + φ * D (b i) + e i := by
    funext i; simp only [Function.comp, he]; ring
  have hdiff : m768693 D (S.δ d) b k - m768693 D S.δ0 b k = 4 * row_100 D b e k := by
    unfold m768693; rw [hcol, coe_104]; ring
  have term : ∀ i s t, S.wei_121 (e i * exi_101 D b s t) ≤
      S.wei_121 2 * (S.wei_121 (b i) * S.wei_121 (exi_101 D b s t)) := by
    intro i s t
    rw [map_mul, ← mul_assoc]
    exact mul_le_mul_left (hφ' i) _
  rw [hdiff, map_mul, der_109]
  have h_loc_9582 : S.wei_121 8 = S.wei_121 4 * S.wei_121 2 := by rw [← map_mul]; norm_num
  rw [h_loc_9582, mul_assoc]
  refine mul_le_mul_right ?_ _
  refine Valuation.map_add_le _ (Valuation.map_sub_le _ ?_ ?_) ?_
  · exact (term _ _ _).trans (mul_le_mul_right ((le_max_left _ _).trans (le_max_left _ _)) _)
  · exact (term _ _ _).trans (mul_le_mul_right ((le_max_right _ _).trans (le_max_left _ _)) _)
  · exact (term _ _ _).trans (mul_le_mul_right (le_max_right _ _) _)

namespace ValuationExtensions_1

theorem cor_104 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) (c : Fin 4 → F) (x0 : Γ)
    (h_arg_6745 base_change_morphism : F) (h : n746359 S.wei_121 c * S.wei_121 (h_arg_6745 - base_change_morphism) ≤ x0 ∨ S.wei_121 (h_arg_6745 - base_change_morphism) < S.wei_121 base_change_morphism) :
    eta_100 (max (n746359 (S.w d) c * S.w d h_arg_6745) x0) = eta_100 (max (n746359 S.wei_121 c * S.wei_121 base_change_morphism) x0) := by
  rw [lex_100 ((valuation_norm_congruent (dir_106 S d) c).mul (dir_106 S d h_arg_6745))]
  rcases h with h | h
  · rw [max_120 S.wei_121 h_arg_6745 base_change_morphism _ x0 h]
  · rw [max_106 S.wei_121 h_arg_6745 base_change_morphism _ x0 h]

theorem bas_103 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (x0 : Γ)
    (hA : S.wei_121 (c 0) = n746359 S.wei_121 c →
      n746359 S.wei_121 c * S.wei_121 (gro_100 D (S.δ d) c - gro_100 D S.δ0 c) ≤ x0 ∨
        S.wei_121 (gro_100 D (S.δ d) c - gro_100 D S.δ0 c) < S.wei_121 (gro_100 D S.δ0 c))
    (hB : S.wei_121 (c 2) = n746359 S.wei_121 c →
      n746359 S.wei_121 c * S.wei_121 (dis_108 D (S.δ d) c - dis_108 D S.δ0 c) ≤ x0 ∨
        S.wei_121 (dis_108 D (S.δ d) c - dis_108 D S.δ0 c) < S.wei_121 (dis_108 D S.δ0 c))
    (hB' : S.wei_121 (c 1) = n746359 S.wei_121 c → S.wei_121 (c 3) = n746359 S.wei_121 c →
      n746359 S.wei_121 c * S.wei_121 (dis_108 D (S.δ d) ![c 0, c 2, c 1, c 3] -
          dis_108 D S.δ0 ![c 0, c 2, c 1, c 3]) ≤ x0 ∨
        S.wei_121 (dis_108 D (S.δ d) ![c 0, c 2, c 1, c 3] - dis_108 D S.δ0 ![c 0, c 2, c 1, c 3]) <
          S.wei_121 (dis_108 D S.δ0 ![c 0, c 2, c 1, c 3]))
    (h_loc_13591 : S.wei_121 (c 0) = n746359 S.wei_121 c → S.wei_121 (c 2) = n746359 S.wei_121 c →
      n746359 S.wei_121 c * S.wei_121 (gro_100 D S.δ0 c - dis_108 D S.δ0 c) ≤ x0)
    (h_arg_7725 : S.wei_121 (c 0) = n746359 S.wei_121 c → S.wei_121 (c 1) = n746359 S.wei_121 c → S.wei_121 (c 3) = n746359 S.wei_121 c →
      n746359 S.wei_121 c * S.wei_121 (gro_100 D S.δ0 c - dis_108 D S.δ0 ![c 0, c 2, c 1, c 3]) ≤ x0)
    (h_arg_11268 : S.wei_121 (c 0) < n746359 S.wei_121 c → S.wei_121 (c 1) = n746359 S.wei_121 c → S.wei_121 (c 2) = n746359 S.wei_121 c →
      S.wei_121 (c 3) = n746359 S.wei_121 c →
      n746359 S.wei_121 c * S.wei_121 (dis_108 D S.δ0 c - dis_108 D S.δ0 ![c 0, c 2, c 1, c 3]) ≤ x0) :
    eta_100 (max (val_173 D (S.w d) (S.δ d) c) x0) = eta_100 (max (val_173 D S.wei_121 S.δ0 c) x0) := by
  have mem_102 : ∀ v : Valuation F Γ, ∀ i, v (c i) ≤ n746359 v c := fun v i =>
    Finset.le_sup (f := fun j => v (c j)) (Finset.mem_univ i)
  unfold val_173
  by_cases d0 : S.w d (c 0) = n746359 (S.w d) c
  · have a0 := bas_104 S d c 0 d0
    rw [if_pos d0, if_pos a0]
    exact cor_104 S d c x0 _ _ (hA a0)
  rw [if_neg d0]
  by_cases d2 : S.w d (c 2) = n746359 (S.w d) c
  · have a2 := bas_104 S d c 2 d2
    rw [if_pos d2, cor_104 S d c x0 _ _ (hB a2)]
    by_cases a0 : S.wei_121 (c 0) = n746359 S.wei_121 c
    · rw [if_pos a0, max_120 S.wei_121 _ _ _ x0 (h_loc_13591 a0 a2)]
    · rw [if_neg a0, if_pos a2]
  rw [if_neg d2]
  obtain ⟨d1, d3⟩ := bot_100 (S.w d) c heq 1 3 (by decide) fun m h1 h3 => by
    fin_cases m
    · exact lt_of_le_of_ne (mem_102 _ 0) d0
    · exact absurd rfl h1
    · exact lt_of_le_of_ne (mem_102 _ 2) d2
    · exact absurd rfl h3
  have a1 := bas_104 S d c 1 d1
  have a3 := bas_104 S d c 3 d3
  rw [cor_104 S d c x0 _ _ (hB' a1 a3)]
  by_cases a0 : S.wei_121 (c 0) = n746359 S.wei_121 c
  · rw [if_pos a0, max_120 S.wei_121 _ _ _ x0 (h_arg_7725 a0 a1 a3)]
  rw [if_neg a0]
  by_cases a2 : S.wei_121 (c 2) = n746359 S.wei_121 c
  · rw [if_pos a2,
      max_120 S.wei_121 _ _ _ x0 (h_arg_11268 (lt_of_le_of_ne (mem_102 _ 0) a0) a1 a2 a3)]
  rw [if_neg a2]

theorem sup_108 {ι : Type*} [Fintype ι] (σ : ι → ι) (hσ : Function.Surjective σ)
    (f : ι → Γ) : Finset.univ.sup (fun i => f (σ i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun j _ => ?_
    obtain ⟨i, rfl⟩ := hσ j
    exact Finset.le_sup (f := fun i => f (σ i)) (Finset.mem_univ i)

theorem qua_111 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (σ : Fin 4 → Fin 4)
    (hσ : Function.Surjective σ) :
    n746359 w (c ∘ σ) = n746359 w c ∧ f670928 D w (c ∘ σ) = f670928 D w c := by
  have h1 : n746359 w (c ∘ σ) = n746359 w c :=
    sup_108 σ hσ (fun i => w (c i))
  refine ⟨h1, ?_⟩
  unfold f670928
  rw [h1]
  congr 1
  have hs : Function.Surjective (fun q : Fin 4 × Fin 4 => (σ q.1, σ q.2)) := by
    intro q
    obtain ⟨i, hi⟩ := hσ q.1
    obtain ⟨j, hj⟩ := hσ q.2
    exact ⟨(i, j), by simp [hi, hj]⟩
  exact sup_108 _ hs (fun q => w (exi_101 D c q.1 q.2))

theorem min_103 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (σ : Fin 4 → Fin 4) (hσ : Function.Surjective σ)
    (hm : ∀ k, w (m768693 D δ (c ∘ σ) k) = w (m768693 D δ c (σ k))) :
    wei_130 D w δ (c ∘ σ) = wei_130 D w δ c := by
  unfold wei_130
  have h1 := (qua_111 D w c σ hσ).1
  have : exi_136 D w δ (c ∘ σ) = fun k => exi_136 D w δ c (σ k) := by
    funext k
    simp only [exi_136, h1, hm]
  rw [this]
  exact sup_108 σ hσ (exi_136 D w δ c)

theorem val_141 {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (h : x = y ∨ x = -y) : w x = w y := by
  rcases h with h | h
  · rw [h]
  · rw [h, Valuation.map_neg]

theorem adm_101 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (σ : Fin 4 → Fin 4)
    (hσ : σ = ![1, 0, 3, 2] ∨ σ = ![2, 3, 0, 1] ∨ σ = ![3, 2, 1, 0] ∨ σ = ![0, 2, 1, 3])
    (k : Fin 4) : w (m768693 D δ (c ∘ σ) k) = w (m768693 D δ c (σ k)) := by
  apply val_141
  apply mul_self_eq_mul_self_iff.1
  rcases hσ with rfl | rfl | rfl | rfl <;> fin_cases k <;>
    simp [m768693, row_100, Matrix.det_fin_three, Fin.succAbove, Function.comp,
      -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;>
    ring1

theorem min_125 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    m768693 D δ ![c 0, c 2, c 1, c 3] 0 = -m768693 D δ c 0 := by
  simp [m768693, row_100, Matrix.det_fin_three, Fin.succAbove, Function.comp]
  ring
theorem tra_102 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) :
    (∀ k, n746359 w (tra_100 k c) = n746359 w c ∧ f670928 D w (tra_100 k c) = f670928 D w c ∧
      wei_130 D w δ (tra_100 k c) = wei_130 D w δ c) ∧
    n746359 w ![c 0, c 2, c 1, c 3] = n746359 w c ∧ f670928 D w ![c 0, c 2, c 1, c 3] = f670928 D w c ∧
      wei_130 D w δ ![c 0, c 2, c 1, c 3] = wei_130 D w δ c ∧ gro_100 D δ ![c 0, c 2, c 1, c 3] = gro_100 D δ c := by
  have hK : ∀ k : Fin 4, ∃ σ : Fin 4 → Fin 4, tra_100 k c = c ∘ σ ∧
      (σ = ![1, 0, 3, 2] ∨ σ = ![2, 3, 0, 1] ∨ σ = ![3, 2, 1, 0] ∨ σ = ![0, 2, 1, 3]) ∨
      tra_100 k c = c := by
    intro k
    fin_cases k
    · exact ⟨id, Or.inr rfl⟩
    · exact ⟨![1, 0, 3, 2], Or.inl ⟨by funext i; fin_cases i <;> rfl, Or.inl rfl⟩⟩
    · exact ⟨![2, 3, 0, 1], Or.inl ⟨by funext i; fin_cases i <;> rfl, Or.inr (Or.inl rfl)⟩⟩
    · exact ⟨![3, 2, 1, 0], Or.inl ⟨by funext i; fin_cases i <;> rfl,
        Or.inr (Or.inr (Or.inl rfl))⟩⟩
  have hsurj : ∀ σ : Fin 4 → Fin 4,
      (σ = ![1, 0, 3, 2] ∨ σ = ![2, 3, 0, 1] ∨ σ = ![3, 2, 1, 0] ∨ σ = ![0, 2, 1, 3]) →
      Function.Surjective σ := by
    intro σ hσ
    rcases hσ with rfl | rfl | rfl | rfl <;> decide
  have szp_100 : ∀ σ : Fin 4 → Fin 4,
      (σ = ![1, 0, 3, 2] ∨ σ = ![2, 3, 0, 1] ∨ σ = ![3, 2, 1, 0] ∨ σ = ![0, 2, 1, 3]) →
      n746359 w (c ∘ σ) = n746359 w c ∧ f670928 D w (c ∘ σ) = f670928 D w c ∧ wei_130 D w δ (c ∘ σ) = wei_130 D w δ c :=
    fun σ hσ => ⟨(qua_111 D w c σ (hsurj σ hσ)).1,
      (qua_111 D w c σ (hsurj σ hσ)).2,
      min_103 D w δ c σ (hsurj σ hσ) (adm_101 D w δ c σ hσ)⟩
  have hlo_119 : (![c 0, c 2, c 1, c 3] : Fin 4 → F) = c ∘ ![0, 2, 1, 3] := by
    funext i; fin_cases i <;> rfl
  have hS := szp_100 ![0, 2, 1, 3] (Or.inr (Or.inr (Or.inr rfl)))
  rw [← hlo_119] at hS
  refine ⟨fun k => ?_, hS.1, hS.2.1, hS.2.2, ?_⟩
  · obtain ⟨σ, ⟨h, hσ⟩ | h⟩ := hK k
    · rw [h]; exact szp_100 σ hσ
    · rw [h]; exact ⟨rfl, rfl, rfl⟩
  · unfold gro_100
    rw [min_125]
    simp only [exi_101, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring

theorem dir_110 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (c : Fin 4 → F) (k : Fin 4) (x0 : Γ)
    (h : S.wei_121 8 * f670928 D S.wei_121 c * max (S.wei_121 8 * f670928 D S.wei_121 c) (S.wei_121 2 * wei_130 D S.wei_121 S.δ0 c) ≤ x0) :
    S.wei_121 8 * f670928 D S.wei_121 c * max (S.wei_121 8 * f670928 D S.wei_121 c) (S.wei_121 2 * exi_136 D S.wei_121 S.δ0 c k) ≤ x0 := by
  refine le_trans ?_ h
  have hk : exi_136 D S.wei_121 S.δ0 c k ≤ wei_130 D S.wei_121 S.δ0 c :=
    Finset.le_sup (f := exi_136 D S.wei_121 S.δ0 c) (Finset.mem_univ k)
  gcongr


theorem dir_120 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) (c : Fin 4 → F) (x0 : Γ)
    (h : S.wei_121 8 * f670928 D S.wei_121 c * max (S.wei_121 8 * f670928 D S.wei_121 c) (S.wei_121 2 * wei_130 D S.wei_121 S.δ0 c) ≤ x0) :
    (S.wei_121 (c 0) = n746359 S.wei_121 c → n746359 S.wei_121 c * S.wei_121 (gro_100 D (S.δ d) c - gro_100 D S.δ0 c) ≤ x0) ∧
    (S.wei_121 (c 2) = n746359 S.wei_121 c → n746359 S.wei_121 c * S.wei_121 (dis_108 D (S.δ d) c - dis_108 D S.δ0 c) ≤ x0) ∧
    (S.wei_121 (c 1) = n746359 S.wei_121 c → n746359 S.wei_121 c * S.wei_121 (dis_108 D (S.δ d) ![c 0, c 2, c 1, c 3] -
      dis_108 D S.δ0 ![c 0, c 2, c 1, c 3]) ≤ x0) := by
  refine ⟨fun h0 => (bas_102 S d c h0).trans (dir_110 S c 0 x0 h),
    fun h2 => (dir_127 S d c h2).trans (dir_110 S c 2 x0 h), fun h1 => ?_⟩
  obtain ⟨-, hnA, hep, hjm, -⟩ := tra_102 D S.wei_121 S.δ0 c
  have h2' : S.wei_121 (![c 0, c 2, c 1, c 3] 2) = n746359 S.wei_121 ![c 0, c 2, c 1, c 3] := by
    rw [hnA]; exact h1
  have hb := dir_127 S d ![c 0, c 2, c 1, c 3] h2'
  rw [hnA, hep] at hb
  refine hb.trans (le_trans ?_ h)
  have hk : exi_136 D S.wei_121 S.δ0 ![c 0, c 2, c 1, c 3] 2 ≤ wei_130 D S.wei_121 S.δ0 c := by
    rw [← hjm]; exact Finset.le_sup (f := exi_136 D S.wei_121 S.δ0 _) (Finset.mem_univ 2)
  gcongr

theorem eig_103 {F : Type} [Field F] [CharZero F]
    (a0 a1 a2 a3 d0 d1 d2 d3 e0 e1 e2 spe_100 : F)
    (h0 : a0 ^ 8 + a3 ^ 8 = a1 ^ 8 + a2 ^ 8)
    (h1 : a0 ^ 7 * d0 + a3 ^ 7 * d3 = a1 ^ 7 * d1 + a2 ^ 7 * d2)
    {prime_value_eq_inv translated_term_eq_add_sub inf_preserves_matrix_invariants h_loc_5370 h_le_8510 m0 dot_product_singleton_words H y K G : F}
    (h_lt_370 : prime_value_eq_inv = a0 * d1 - a1 * d0) (h_arg_1908 : translated_term_eq_add_sub = a0 * d3 - a3 * d0)
    (h_loc_21295 : inf_preserves_matrix_invariants = a1 * d2 - a2 * d1) (h_le_6195 : h_loc_5370 = a1 * d3 - a3 * d1)
    (h_loc_6044 : h_le_8510 = a2 * d3 - a3 * d2)
    (hm0 : m0 = 4 * (spe_100 * inf_preserves_matrix_invariants - e2 * h_loc_5370 + e1 * h_le_8510))
    (par_101 : dot_product_singleton_words = 4 * (spe_100 * prime_value_eq_inv - e1 * translated_term_eq_add_sub + e0 * h_loc_5370))
    (hH : H = 4 * (a0 ^ 7 * e0 + a3 ^ 7 * spe_100 - a1 ^ 7 * e1 - a2 ^ 7 * e2) +
      (a0 ^ 4 + a3 ^ 4 - a1 ^ 4 - a2 ^ 4) ^ 2 / 2)
    (hy : y = (a0 ^ 4 - a1 ^ 4) * (a0 ^ 4 - a2 ^ 4) +
      (a0 ^ 4 + a3 ^ 4 - a1 ^ 4 - a2 ^ 4) * a3 ^ 4)
    (hK : K = (a0 ^ 8 - a1 ^ 8) * (a0 ^ 8 - a2 ^ 8))
    (hG : G = (a0 ^ 4 - a1 ^ 4) * (a0 ^ 4 - a2 ^ 4) *
      ((a0 ^ 4 + a3 ^ 4 - a1 ^ 4 - a2 ^ 4) * a3 ^ 4 - a0 ^ 4 * (a1 ^ 4 + a2 ^ 4)) + a3 ^ 8 * y) :
    (m0 ^ 2 + a1 * a2 * h_loc_5370 * h_le_8510) * a2 ^ 14 -
        a0 ^ 7 * (a0 ^ 7 * dot_product_singleton_words ^ 2 + h_loc_5370 * (a2 ^ 8 * a3 * prime_value_eq_inv + (a0 ^ 8 - a1 ^ 8) * a0 * h_loc_5370)) =
      2 * (a2 ^ 7 * m0 * (H - y) * h_loc_5370 + H * y * h_loc_5370 ^ 2 - (K + G) * h_loc_5370 ^ 2) -
        H ^ 2 * h_loc_5370 ^ 2 := by
  have r1 : a2 ^ 7 * m0 + a0 ^ 7 * dot_product_singleton_words = (H - y) * h_loc_5370 := by
    subst h_lt_370 h_arg_1908 h_loc_21295 h_le_6195 h_loc_6044 hm0 par_101 hH hy
    linear_combination (a1 * d3 / 2 - a3 * d1 / 2 + 4 * d1 * spe_100 - 4 * d3 * e1) * h0 +
      (-4 * a1 * spe_100 + 4 * a3 * e1) * h1
  have r2 : a1 * a2 ^ 15 * h_le_8510 - a0 ^ 7 * a2 ^ 8 * a3 * prime_value_eq_inv -
      a0 ^ 8 * (a0 ^ 8 - a1 ^ 8) * h_loc_5370 = -K * h_loc_5370 := by
    subst h_lt_370 h_le_6195 h_loc_6044 hK
    linear_combination (-a1 * a2 ^ 8 * d3) * h0 + (a1 * a2 ^ 8 * a3) * h1
  have add_le_mul_add_div : y ^ 2 = K + 2 * G := by
    subst hG hK hy
    linear_combination (-a3 ^ 8) * h0
  linear_combination (a2 ^ 7 * m0 - a0 ^ 7 * dot_product_singleton_words - (H - y) * h_loc_5370) * r1 + h_loc_5370 * r2 +
    (-h_loc_5370 ^ 2) * add_le_mul_add_div

theorem eig_109 (hR : Bou_100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : WeightedFiberEstimate 2 w δ) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (eva_108 : ∀ j, c j ≠ 0) (h0 : w (c 0) = n746359 w c) (h2' : w (c 2) = n746359 w c) :
    n746359 w c * w (gro_100 D δ c - dis_108 D δ c) ≤ w 2 * max (f670928 D w c) (wei_130 D w δ c) ^ 2 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have lie_103 : n746359 w c ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).mpr (eva_108 0)
  have h_le_1119 : (0 : Γ) < n746359 w c := zero_lt_iff.mpr lie_103
  have h21 : w 2 ≤ 1 := h2.le
  have hc : ∀ i, w (c i) ≤ n746359 w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hp : ∀ i j, w (exi_101 D c i j) ≤ max (f670928 D w c) (wei_130 D w δ c) * n746359 w c ^ 2 := by
    intro i j
    have e : f670928 D w c * n746359 w c ^ 2 =
        Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2) := by
      unfold f670928; rw [div_mul_cancel₀ _ (pow_ne_zero 2 lie_103)]
    have h1 : w (exi_101 D c i j) ≤ f670928 D w c * n746359 w c ^ 2 := by
      rw [e]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2))
        (Finset.mem_univ (i, j))
    exact h1.trans (mul_le_mul' (le_max_left _ _) le_rfl)
  have hm : ∀ k, w (m768693 D δ c k) ≤ max (f670928 D w c) (wei_130 D w δ c) * n746359 w c ^ 3 := by
    intro k
    have h1 : exi_136 D w δ c k ≤ wei_130 D w δ c := Finset.le_sup (f := exi_136 D w δ c) (Finset.mem_univ k)
    have e : w (m768693 D δ c k) = exi_136 D w δ c k * n746359 w c ^ 3 := by
      unfold exi_136; rw [div_mul_cancel₀ _ (pow_ne_zero 3 lie_103)]
    rw [e]; exact mul_le_mul' (h1.trans (le_max_right _ _)) le_rfl
  have hD : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
    have e := congrArg D heq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat,
      Nat.reduceSub] at e
    linear_combination e / 8
  have hm0 : m768693 D δ c 0 = 4 * (δ (c 3) * exi_101 D c 1 2 - δ (c 2) * exi_101 D c 1 3 +
      δ (c 1) * exi_101 D c 2 3) := by
    unfold m768693; rw [der_109]; rfl
  have par_101 : m768693 D δ c 2 = 4 * (δ (c 3) * exi_101 D c 0 1 - δ (c 1) * exi_101 D c 0 3 +
      δ (c 0) * exi_101 D c 1 3) := by
    unfold m768693; rw [der_109]; rfl
  obtain ⟨H, h_loc_20960⟩ : ∃ H : F, H = 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) -
      c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2 :=
    ⟨_, rfl⟩
  obtain ⟨y, h_loc_14963⟩ : ∃ y : F, y = (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
      (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4 := ⟨_, rfl⟩
  obtain ⟨K', h_loc_6184⟩ : ∃ K' : F, K' = (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8) := ⟨_, rfl⟩
  obtain ⟨G, h_loc_19712⟩ : ∃ G : F, G = (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) *
      ((c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4 - c 0 ^ 4 * (c 1 ^ 4 + c 2 ^ 4)) +
      c 3 ^ 8 * y := ⟨_, rfl⟩
  have key := eig_103 (c 0) (c 1) (c 2) (c 3) (D (c 0)) (D (c 1)) (D (c 2))
    (D (c 3)) (δ (c 0)) (δ (c 1)) (δ (c 2)) (δ (c 3)) heq hD (prime_value_eq_inv := exi_101 D c 0 1)
    (translated_term_eq_add_sub := exi_101 D c 0 3) (inf_preserves_matrix_invariants := exi_101 D c 1 2) (h_loc_5370 := exi_101 D c 1 3) (h_le_8510 := exi_101 D c 2 3)
    rfl rfl rfl rfl rfl hm0 par_101 h_loc_20960 h_loc_14963 h_loc_6184 h_loc_19712
  have h_loc_24104 : w H ≤ w 2 * n746359 w c ^ 8 := by rw [h_loc_20960]; exact (hR K F w δ h2 hap).1 c heq
  have par_102 : ∀ i, w (c i ^ 4) ≤ n746359 w c ^ 4 := fun i => by
    rw [map_pow]; exact pow_le_pow_left' (hc i) 4
  have hlo_149 : ∀ i, w (c i ^ 8) ≤ n746359 w c ^ 8 := fun i => by
    rw [map_pow]; exact pow_le_pow_left' (hc i) 8
  have differential_control_of_integrality : n746359 w c ^ 8 = n746359 w c ^ 4 * n746359 w c ^ 4 := by rw [← pow_add]
  have h_loc_7607 : n746359 w c ^ 16 = n746359 w c ^ 8 * n746359 w c ^ 8 := by rw [← pow_add]
  have hS : w (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ≤ n746359 w c ^ 4 :=
    w.map_sub_le (w.map_sub_le (w.map_add_le (par_102 0) (par_102 3)) (par_102 1)) (par_102 2)
  have hP : w (c 0 ^ 4 - c 1 ^ 4) ≤ n746359 w c ^ 4 := w.map_sub_le (par_102 0) (par_102 1)
  have hQ : w (c 0 ^ 4 - c 2 ^ 4) ≤ n746359 w c ^ 4 := w.map_sub_le (par_102 0) (par_102 2)
  have hPQ : w ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4)) ≤ n746359 w c ^ 8 := by
    rw [map_mul, differential_control_of_integrality]; exact mul_le_mul' hP hQ
  have hyb : w y ≤ n746359 w c ^ 8 := by
    rw [h_loc_14963]
    refine w.map_add_le hPQ ?_
    rw [map_mul, differential_control_of_integrality]; exact mul_le_mul' hS (par_102 3)
  have h_le_5319 : w K' ≤ n746359 w c ^ 16 := by
    rw [h_loc_6184, map_mul, h_loc_7607]
    exact mul_le_mul' (w.map_sub_le (hlo_149 0) (hlo_149 1)) (w.map_sub_le (hlo_149 0) (hlo_149 2))
  have h_loc_1919 : w G ≤ n746359 w c ^ 16 := by
    rw [h_loc_19712]
    refine w.map_add_le ?_ ?_
    · rw [map_mul, h_loc_7607]
      refine mul_le_mul' hPQ ?_
      refine w.map_sub_le ?_ ?_
      · rw [map_mul, differential_control_of_integrality]; exact mul_le_mul' hS (par_102 3)
      · rw [map_mul, differential_control_of_integrality]; exact mul_le_mul' (par_102 0) (w.map_add_le (par_102 1) (par_102 2))
    · rw [map_mul, h_loc_7607]; exact mul_le_mul' (hlo_149 3) hyb
  have h_le_121 : w H ≤ n746359 w c ^ 8 := h_loc_24104.trans (mul_le_of_le_one_left' h21)
  have h_mem_1209 : w (H - y) ≤ n746359 w c ^ 8 := w.map_sub_le h_le_121 hyb
  have hKG : w (K' + G) ≤ n746359 w c ^ 16 := w.map_add_le h_le_5319 h_loc_1919
  have hU : w (c 2 ^ 7 * m768693 D δ c 0) ≤
      n746359 w c ^ 7 * (max (f670928 D w c) (wei_130 D w δ c) * n746359 w c ^ 3) := by
    rw [map_mul, map_pow]; exact mul_le_mul' (pow_le_pow_left' (hc 2) 7) (hm 0)
  have hp2 : w (exi_101 D c 1 3 ^ 2) ≤ (max (f670928 D w c) (wei_130 D w δ c) * n746359 w c ^ 2) ^ 2 := by
    rw [map_pow]; exact pow_le_pow_left' (hp 1 3) 2
  have hX : w (c 2 ^ 7 * m768693 D δ c 0 * (H - y) * exi_101 D c 1 3 + H * y * exi_101 D c 1 3 ^ 2 -
      (K' + G) * exi_101 D c 1 3 ^ 2) ≤ max (f670928 D w c) (wei_130 D w δ c) ^ 2 * n746359 w c ^ 20 := by
    refine w.map_sub_le (w.map_add_le ?_ ?_) ?_
    · rw [map_mul, map_mul]
      refine (mul_le_mul' (mul_le_mul' hU h_mem_1209) (hp 1 3)).trans (le_of_eq ?_)
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · rw [map_mul, map_mul]
      refine (mul_le_mul' (mul_le_mul' h_le_121 hyb) hp2).trans (le_of_eq ?_)
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · rw [map_mul]
      refine (mul_le_mul' hKG hp2).trans (le_of_eq ?_)
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hT : w (2 * (c 2 ^ 7 * m768693 D δ c 0 * (H - y) * exi_101 D c 1 3 + H * y * exi_101 D c 1 3 ^ 2 -
      (K' + G) * exi_101 D c 1 3 ^ 2) - H ^ 2 * exi_101 D c 1 3 ^ 2) ≤
      w 2 * (max (f670928 D w c) (wei_130 D w δ c) ^ 2 * n746359 w c ^ 20) := by
    refine w.map_sub_le ?_ ?_
    · rw [map_mul]; exact mul_le_mul' le_rfl hX
    · rw [map_mul, map_pow]
      calc w H ^ 2 * w (exi_101 D c 1 3 ^ 2)
          ≤ (w 2 * n746359 w c ^ 8) ^ 2 * (max (f670928 D w c) (wei_130 D w δ c) * n746359 w c ^ 2) ^ 2 :=
            mul_le_mul' (pow_le_pow_left' h_loc_24104 2) hp2
        _ = w 2 * (w 2 * (max (f670928 D w c) (wei_130 D w δ c) ^ 2 * n746359 w c ^ 20)) := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ w 2 * (max (f670928 D w c) (wei_130 D w δ c) ^ 2 * n746359 w c ^ 20) :=
            mul_le_mul' le_rfl (mul_le_of_le_one_left' h21)
  have e1 : gro_100 D δ c - dis_108 D δ c = (2 * (c 2 ^ 7 * m768693 D δ c 0 * (H - y) * exi_101 D c 1 3 +
      H * y * exi_101 D c 1 3 ^ 2 - (K' + G) * exi_101 D c 1 3 ^ 2) - H ^ 2 * exi_101 D c 1 3 ^ 2) /
      (c 0 ^ 7 * c 2 ^ 14) := by
    unfold gro_100 dis_108 loc_100
    rw [div_sub_div _ _ (pow_ne_zero 7 (eva_108 0)) (pow_ne_zero 14 (eva_108 2)), key]
  rw [e1, map_div₀, map_mul, map_pow, map_pow, h0, h2', mul_div_assoc',
    div_le_iff₀ (mul_pos (pow_pos h_le_1119 7) (pow_pos h_le_1119 14))]
  calc n746359 w c * w (2 * (c 2 ^ 7 * m768693 D δ c 0 * (H - y) * exi_101 D c 1 3 +
        H * y * exi_101 D c 1 3 ^ 2 - (K' + G) * exi_101 D c 1 3 ^ 2) - H ^ 2 * exi_101 D c 1 3 ^ 2)
      ≤ n746359 w c * (w 2 * (max (f670928 D w c) (wei_130 D w δ c) ^ 2 * n746359 w c ^ 20)) :=
        mul_le_mul' le_rfl hT
    _ = w 2 * max (f670928 D w c) (wei_130 D w δ c) ^ 2 * (n746359 w c ^ 7 * n746359 w c ^ 14) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem tan_104 {F : Type} [Field F] (x0 x1 deformed_anticommutator cubic_parameter_bound m1 dot_product_singleton_words H prime_value_eq_inv h_le_2707 translated_term_eq_add_sub h_loc_5370 h_le_8510 : F)
    (h0 : x0 ≠ 0) (h1 : x1 ≠ 0) (h2 : deformed_anticommutator ≠ 0) (h3 : cubic_parameter_bound ≠ 0)
    (hlo_118 : x0 ^ 7 * translated_term_eq_add_sub = x1 ^ 7 * h_loc_5370 + deformed_anticommutator ^ 7 * h_le_8510)
    (h_loc_3705 : x0 ^ 7 * cubic_parameter_bound * prime_value_eq_inv = x1 * deformed_anticommutator ^ 7 * h_le_8510 - (x0 ^ 8 - x1 ^ 8) * h_loc_5370)
    (h_le_3344 : x0 ^ 7 * cubic_parameter_bound * h_le_2707 = deformed_anticommutator * x1 ^ 7 * h_loc_5370 - (x0 ^ 8 - deformed_anticommutator ^ 8) * h_le_8510)
    (hM : x1 ^ 7 * dot_product_singleton_words + deformed_anticommutator ^ 7 * m1 = H * translated_term_eq_add_sub) :
    (x0 ^ 7 * dot_product_singleton_words ^ 2 + h_loc_5370 * (deformed_anticommutator ^ 8 * cubic_parameter_bound * prime_value_eq_inv + (x0 ^ 8 - x1 ^ 8) * x0 * h_loc_5370)) / deformed_anticommutator ^ 14 -
      (x0 ^ 7 * m1 ^ 2 + h_le_8510 * (x1 ^ 8 * cubic_parameter_bound * h_le_2707 + (x0 ^ 8 - deformed_anticommutator ^ 8) * x0 * h_le_8510)) / x1 ^ 14 =
      ((H ^ 2 - (x0 ^ 8 - x1 ^ 8) * (x0 ^ 8 - deformed_anticommutator ^ 8)) * translated_term_eq_add_sub * (deformed_anticommutator ^ 7 * h_le_8510 - x1 ^ 7 * h_loc_5370) +
        2 * H * (dot_product_singleton_words * h_loc_5370 * x1 ^ 14 - m1 * h_le_8510 * deformed_anticommutator ^ 14)) / (x1 ^ 14 * deformed_anticommutator ^ 14) := by
  have e1 : m1 = (H * translated_term_eq_add_sub - x1 ^ 7 * dot_product_singleton_words) / deformed_anticommutator ^ 7 := by
    field_simp
    linear_combination hM
  have h_loc_24590 : translated_term_eq_add_sub = (x1 ^ 7 * h_loc_5370 + deformed_anticommutator ^ 7 * h_le_8510) / x0 ^ 7 := by
    field_simp
    linear_combination hlo_118
  have h_loc_17818 : prime_value_eq_inv = (x1 * deformed_anticommutator ^ 7 * h_le_8510 - (x0 ^ 8 - x1 ^ 8) * h_loc_5370) / (x0 ^ 7 * cubic_parameter_bound) := by
    field_simp
    linear_combination h_loc_3705
  have h_loc_7068 : h_le_2707 = (deformed_anticommutator * x1 ^ 7 * h_loc_5370 - (x0 ^ 8 - deformed_anticommutator ^ 8) * h_le_8510) / (x0 ^ 7 * cubic_parameter_bound) := by
    field_simp
    linear_combination h_le_3344
  subst e1
  subst h_loc_24590
  subst h_loc_17818
  subst h_loc_7068
  field_simp
  ring

theorem val_113 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {a b : Γ}
    (hx : w x ≤ a) (hy : w y ≤ b) : w (x * y) ≤ a * b := by
  rw [map_mul]
  exact mul_le_mul' hx hy

theorem val_108 {F : Type} [Field F] (w : Valuation F Γ) {x : F} {a : Γ}
    (hx : w x ≤ a) (n : ℕ) : w (x ^ n) ≤ a ^ n := by
  rw [map_pow]
  exact pow_le_pow_left' hx n

theorem wei_105 (hR : Bou_100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : WeightedFiberEstimate 2 w δ) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (eva_108 : ∀ j, c j ≠ 0) (h0 : w (c 0) < n746359 w c) (h1 : w (c 1) = n746359 w c)
    (h2' : w (c 2) = n746359 w c) :
    n746359 w c * w (dis_108 D δ c - dis_108 D δ ![c 0, c 2, c 1, c 3]) ≤
      w 2 * max (f670928 D w c) (wei_130 D w δ c) ^ 2 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hN : n746359 w c ≠ 0 := by rw [← h1]; exact (map_ne_zero w).mpr (eva_108 1)
  have h_le_4976 : w 2 ≤ 1 := h2.le
  have hci : ∀ i, w (c i) ≤ n746359 w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hlo_110 : ∀ i, w (c i ^ 4) ≤ n746359 w c ^ 4 := fun i => val_108 w (hci i) 4
  have mat_106 : ∀ i j, w (exi_101 D c i j) ≤ max (f670928 D w c) (wei_130 D w δ c) * n746359 w c ^ 2 := by
    intro i j
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2))
      (Finset.mem_univ (i, j))
    have e : f670928 D w c * n746359 w c ^ 2 =
        Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2) := by
      simp only [f670928]
      exact div_mul_cancel₀ _ (pow_ne_zero 2 hN)
    calc w (exi_101 D c i j) ≤ f670928 D w c * n746359 w c ^ 2 := by rw [e]; exact h
      _ ≤ _ := mul_le_mul' (le_max_left _ _) le_rfl
  have hmi : ∀ k, w (m768693 D δ c k) ≤ max (f670928 D w c) (wei_130 D w δ c) * n746359 w c ^ 3 := by
    intro k
    have h : exi_136 D w δ c k ≤ wei_130 D w δ c := Finset.le_sup (f := exi_136 D w δ c) (Finset.mem_univ k)
    have e : exi_136 D w δ c k * n746359 w c ^ 3 = w (m768693 D δ c k) := by
      simp only [exi_136]
      exact div_mul_cancel₀ _ (pow_ne_zero 3 hN)
    rw [← e]
    exact mul_le_mul' (h.trans (le_max_right _ _)) le_rfl
  have h_le_7831 : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
    have h := congrArg D heq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    have h_loc_9582 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h_loc_9582
    norm_num at h
    linear_combination h
  have hlo_118 : c 0 ^ 7 * exi_101 D c 0 3 = c 1 ^ 7 * exi_101 D c 1 3 + c 2 ^ 7 * exi_101 D c 2 3 := by
    simp only [exi_101]
    linear_combination D (c 3) * heq - c 3 * h_le_7831
  have h_loc_3705 : c 0 ^ 7 * c 3 * exi_101 D c 0 1 =
      c 1 * c 2 ^ 7 * exi_101 D c 2 3 - (c 0 ^ 8 - c 1 ^ 8) * exi_101 D c 1 3 := by
    simp only [exi_101]
    linear_combination (c 1 * D (c 3)) * heq - (c 1 * c 3) * h_le_7831
  have h_le_3344 : c 0 ^ 7 * c 3 * exi_101 D c 0 2 =
      c 2 * c 1 ^ 7 * exi_101 D c 1 3 - (c 0 ^ 8 - c 2 ^ 8) * exi_101 D c 2 3 := by
    simp only [exi_101]
    linear_combination (c 2 * D (c 3)) * heq - (c 2 * c 3) * h_le_7831
  have hM : c 1 ^ 7 * m768693 D δ c 2 + c 2 ^ 7 * m768693 D δ c 1 =
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) *
        exi_101 D c 0 3 := by
    simp only [m768693, row_100, exi_101, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply]
    simp [Fin.succAbove, Fin.lt_def]
    linear_combination (4 * (D (c 0) * δ (c 3) - D (c 3) * δ (c 0))) * heq -
      (4 * (c 0 * δ (c 3) - c 3 * δ (c 0))) * h_le_7831
  obtain ⟨H, hH⟩ : ∃ H : F, H =
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) :=
    ⟨_, rfl⟩
  rw [← hH] at hM
  have lattice_period_condition_holds := (hR K F w δ h2 hap).1 c heq
  rw [← hH] at lattice_period_condition_holds
  have key : dis_108 D δ c - dis_108 D δ ![c 0, c 2, c 1, c 3] =
      ((H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) * exi_101 D c 0 3 *
          (c 2 ^ 7 * exi_101 D c 2 3 - c 1 ^ 7 * exi_101 D c 1 3) +
        2 * H * (m768693 D δ c 2 * exi_101 D c 1 3 * c 1 ^ 14 - m768693 D δ c 1 * exi_101 D c 2 3 * c 2 ^ 14)) /
        (c 1 ^ 14 * c 2 ^ 14) := by
    have e1 : dis_108 D δ ![c 0, c 2, c 1, c 3] = (c 0 ^ 7 * m768693 D δ c 1 ^ 2 + exi_101 D c 2 3 *
        (c 1 ^ 8 * c 3 * exi_101 D c 0 2 + (c 0 ^ 8 - c 2 ^ 8) * c 0 * exi_101 D c 2 3)) / c 1 ^ 14 := rfl
    have e2 : dis_108 D δ c = (c 0 ^ 7 * m768693 D δ c 2 ^ 2 + exi_101 D c 1 3 *
        (c 2 ^ 8 * c 3 * exi_101 D c 0 1 + (c 0 ^ 8 - c 1 ^ 8) * c 0 * exi_101 D c 1 3)) / c 2 ^ 14 := rfl
    rw [e1, e2]
    exact tan_104 (c 0) (c 1) (c 2) (c 3) (m768693 D δ c 1) (m768693 D δ c 2) H (exi_101 D c 0 1)
      (exi_101 D c 0 2) (exi_101 D c 0 3) (exi_101 D c 1 3) (exi_101 D c 2 3) (eva_108 0) (eva_108 1) (eva_108 2) (eva_108 3)
      hlo_118 h_loc_3705 h_le_3344 hM
  rw [key, map_div₀, map_mul, map_pow, map_pow, h1, h2']
  have hY : (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2 = (c 0 ^ 4 - c 1 ^ 4) *
      (c 0 ^ 4 - c 2 ^ 4) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4 := by
    rw [div_eq_iff two_ne_zero]
    linear_combination (-1 : F) * heq
  rw [hY] at lattice_period_condition_holds
  have het : H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8) =
      (H + ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
        (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4)) ^ 2 -
      2 * (H + ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
        (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4)) *
        ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
          (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4) +
      2 * ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) * (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) *
          c 3 ^ 4 + ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
          (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4) * (c 3 ^ 4) ^ 2 -
        (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) *
          (c 1 ^ 4 * (c 0 ^ 4 - c 2 ^ 4) + c 2 ^ 4 * (c 0 ^ 4 - c 1 ^ 4)) -
        2 * (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) * c 1 ^ 4 * c 2 ^ 4) := by
    linear_combination (-(c 3 ^ 4) ^ 2) * heq
  generalize h_loc_1758 : n746359 w c = N at *
  generalize h_loc_10579 : max (f670928 D w c) (wei_130 D w δ c) = T at *
  generalize h_loc_13041 : c 0 ^ 4 - c 1 ^ 4 = P at *
  generalize h_loc_7783 : c 0 ^ 4 - c 2 ^ 4 = Q at *
  generalize h_loc_19712 : c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4 = G at *
  have hP : w P ≤ N ^ 4 := h_loc_13041 ▸ w.map_sub_le (hlo_110 0) (hlo_110 1)
  have hQ : w Q ≤ N ^ 4 := h_loc_7783 ▸ w.map_sub_le (hlo_110 0) (hlo_110 2)
  have hG : w G ≤ N ^ 4 :=
    h_loc_19712 ▸ w.map_sub_le (w.map_sub_le (w.map_add_le (hlo_110 0) (hlo_110 3)) (hlo_110 1)) (hlo_110 2)
  have h_le_854 : w (P * Q + G * c 3 ^ 4) ≤ N ^ 8 :=
    w.map_add_le ((val_113 w hP hQ).trans_eq (by rw [← pow_add]))
      ((val_113 w hG (hlo_110 3)).trans_eq (by rw [← pow_add]))
  generalize h_le_8416 : P * Q + G * c 3 ^ 4 = Y at *
  have hr : w (H + Y) ≤ w 2 * N ^ 8 := lattice_period_condition_holds
  have h_loc_24104 : w H ≤ N ^ 8 := by
    have e : H = (H + Y) - Y := by ring
    rw [e]
    exact w.map_sub_le (hr.trans (mul_le_of_le_one_left' h_le_4976)) h_le_854
  have int_109 : w (P * Q * G * c 3 ^ 4 + Y * (c 3 ^ 4) ^ 2 - P * Q * (c 1 ^ 4 * Q + c 2 ^ 4 * P) -
      2 * P * Q * c 1 ^ 4 * c 2 ^ 4) ≤ N ^ 16 := by
    have a1 : w (P * Q * G * c 3 ^ 4) ≤ N ^ 16 :=
      (val_113 w (val_113 w (val_113 w hP hQ) hG) (hlo_110 3)).trans_eq
        (by simp only [← pow_add])
    have a2 : w (Y * (c 3 ^ 4) ^ 2) ≤ N ^ 16 :=
      (val_113 w h_le_854 (val_108 w (hlo_110 3) 2)).trans_eq
        (by simp only [← pow_add, ← pow_mul])
    have a3 : w (P * Q * (c 1 ^ 4 * Q + c 2 ^ 4 * P)) ≤ N ^ 16 :=
      (val_113 w (val_113 w hP hQ)
        (w.map_add_le (val_113 w (hlo_110 1) hQ) (val_113 w (hlo_110 2) hP))).trans_eq
        (by simp only [← pow_add])
    have le_one_sub_inv_mul : w (2 * P * Q * c 1 ^ 4 * c 2 ^ 4) ≤ N ^ 16 :=
      (val_113 w (val_113 w (val_113 w
        (val_113 w h_le_4976 hP) hQ) (hlo_110 1)) (hlo_110 2)).trans_eq
        (by simp only [one_mul, ← pow_add])
    exact w.map_sub_le (w.map_sub_le (w.map_add_le a1 a2) a3) le_one_sub_inv_mul
  have h_le_8553 : w (H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) ≤ w 2 * N ^ 16 := by
    rw [het]
    refine w.map_add_le (w.map_sub_le ?_ ?_) ?_
    · calc w ((H + Y) ^ 2) ≤ (w 2 * N ^ 8) ^ 2 := val_108 w hr 2
        _ = w 2 * (w 2 * N ^ 16) := by rw [mul_pow, pow_two (w 2), ← pow_mul, mul_assoc]
        _ ≤ w 2 * N ^ 16 := mul_le_mul' le_rfl (mul_le_of_le_one_left' h_le_4976)
    · calc w (2 * (H + Y) * Y) ≤ w 2 * (w 2 * N ^ 8) * N ^ 8 :=
            val_113 w (val_113 w le_rfl hr) h_le_854
        _ = w 2 * (w 2 * N ^ 16) := by rw [mul_assoc, mul_assoc, ← pow_add]
        _ ≤ w 2 * N ^ 16 := mul_le_mul' le_rfl (mul_le_of_le_one_left' h_le_4976)
    · exact val_113 w le_rfl int_109
  have hD : w ((H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) * exi_101 D c 0 3 *
          (c 2 ^ 7 * exi_101 D c 2 3 - c 1 ^ 7 * exi_101 D c 1 3) +
        2 * H * (m768693 D δ c 2 * exi_101 D c 1 3 * c 1 ^ 14 - m768693 D δ c 1 * exi_101 D c 2 3 * c 2 ^ 14)) ≤
      w 2 * T ^ 2 * N ^ 27 := by
    refine w.map_add_le ?_ ?_
    · refine (val_113 w (val_113 w h_le_8553 (mat_106 0 3))
        (w.map_sub_le (val_113 w (val_108 w (hci 2) 7) (mat_106 2 3))
          (val_113 w (val_108 w (hci 1) 7) (mat_106 1 3)))).trans_eq ?_
      rw [show (27 : ℕ) = 16 + 2 + 7 + 2 from rfl, pow_add, pow_add, pow_add, pow_two T]
      simp only [mul_assoc, mul_comm, mul_left_comm]
    · refine (val_113 w (val_113 w le_rfl h_loc_24104)
        (w.map_sub_le
          (val_113 w (val_113 w (hmi 2) (mat_106 1 3))
            (val_108 w (hci 1) 14))
          (val_113 w (val_113 w (hmi 1) (mat_106 2 3))
            (val_108 w (hci 2) 14)))).trans_eq ?_
      rw [show (27 : ℕ) = 8 + 3 + 2 + 14 from rfl, pow_add, pow_add, pow_add, pow_two T]
      simp only [mul_assoc, mul_comm, mul_left_comm]
  calc N * (w ((H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) * exi_101 D c 0 3 *
          (c 2 ^ 7 * exi_101 D c 2 3 - c 1 ^ 7 * exi_101 D c 1 3) +
        2 * H * (m768693 D δ c 2 * exi_101 D c 1 3 * c 1 ^ 14 - m768693 D δ c 1 * exi_101 D c 2 3 * c 2 ^ 14)) /
        (N ^ 14 * N ^ 14)) ≤ N * (w 2 * T ^ 2 * N ^ 27 / (N ^ 14 * N ^ 14)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul' le_rfl (mul_le_mul' hD le_rfl)
    _ = w 2 * T ^ 2 * (N ^ 27 * (N ^ 27)⁻¹) * (N * N⁻¹) := by
        rw [← pow_add, show 14 + 14 = 27 + 1 from rfl, pow_succ N 27, div_eq_mul_inv, mul_inv]
        simp only [mul_assoc, mul_comm, mul_left_comm]
    _ = w 2 * T ^ 2 := by
        rw [mul_inv_cancel₀ (pow_ne_zero _ hN), mul_inv_cancel₀ hN, mul_one, mul_one]

theorem sum_107 {F : Type} [Field F] [CharZero F] (a b s ρ p eventually_zero_of_wronskian_eq_zero singleton_height_bound_iff polynomial_differentiation_condition_1 is_adjoint_weight_basis : F)
    (hab : a + b = s * p) (hs : s = ρ - (eventually_zero_of_wronskian_eq_zero + is_adjoint_weight_basis - singleton_height_bound_iff - polynomial_differentiation_condition_1) ^ 2 / 2)
    (h1 : eventually_zero_of_wronskian_eq_zero ^ 2 + is_adjoint_weight_basis ^ 2 = singleton_height_bound_iff ^ 2 + polynomial_differentiation_condition_1 ^ 2) :
    a ^ 2 - b ^ 2 + p * (p * (eventually_zero_of_wronskian_eq_zero ^ 2 - singleton_height_bound_iff ^ 2) * (polynomial_differentiation_condition_1 ^ 2 - eventually_zero_of_wronskian_eq_zero ^ 2)) =
      2 * (a * p * ρ - a * p * ((eventually_zero_of_wronskian_eq_zero - singleton_height_bound_iff) * (eventually_zero_of_wronskian_eq_zero - polynomial_differentiation_condition_1) + (eventually_zero_of_wronskian_eq_zero + is_adjoint_weight_basis - singleton_height_bound_iff - polynomial_differentiation_condition_1) * is_adjoint_weight_basis) +
        p ^ 2 * ρ * ((eventually_zero_of_wronskian_eq_zero - singleton_height_bound_iff) * (eventually_zero_of_wronskian_eq_zero - polynomial_differentiation_condition_1) + (eventually_zero_of_wronskian_eq_zero + is_adjoint_weight_basis - singleton_height_bound_iff - polynomial_differentiation_condition_1) * is_adjoint_weight_basis) -
        p ^ 2 * ((eventually_zero_of_wronskian_eq_zero - singleton_height_bound_iff) ^ 2 * (eventually_zero_of_wronskian_eq_zero - polynomial_differentiation_condition_1) ^ 2 + (eventually_zero_of_wronskian_eq_zero - singleton_height_bound_iff) * (eventually_zero_of_wronskian_eq_zero - polynomial_differentiation_condition_1) * (eventually_zero_of_wronskian_eq_zero + is_adjoint_weight_basis - singleton_height_bound_iff - polynomial_differentiation_condition_1) * is_adjoint_weight_basis +
          ((eventually_zero_of_wronskian_eq_zero - singleton_height_bound_iff) * (eventually_zero_of_wronskian_eq_zero - polynomial_differentiation_condition_1) + (eventually_zero_of_wronskian_eq_zero + is_adjoint_weight_basis - singleton_height_bound_iff - polynomial_differentiation_condition_1) * is_adjoint_weight_basis) * is_adjoint_weight_basis ^ 2 +
          (eventually_zero_of_wronskian_eq_zero - singleton_height_bound_iff) * (eventually_zero_of_wronskian_eq_zero - polynomial_differentiation_condition_1) * ((eventually_zero_of_wronskian_eq_zero - singleton_height_bound_iff) * polynomial_differentiation_condition_1 + (eventually_zero_of_wronskian_eq_zero - polynomial_differentiation_condition_1) * singleton_height_bound_iff) +
          2 * (eventually_zero_of_wronskian_eq_zero - singleton_height_bound_iff) * (eventually_zero_of_wronskian_eq_zero - polynomial_differentiation_condition_1) * singleton_height_bound_iff * polynomial_differentiation_condition_1)) -
      p ^ 2 * ρ ^ 2 := by
  subst hs
  linear_combination (a - b - (ρ - (eventually_zero_of_wronskian_eq_zero + is_adjoint_weight_basis - singleton_height_bound_iff - polynomial_differentiation_condition_1) ^ 2 / 2) * p) * hab +
    (p * (4 * a - 4 * p * ρ + 3 * p * eventually_zero_of_wronskian_eq_zero ^ 2 - 4 * p * eventually_zero_of_wronskian_eq_zero * singleton_height_bound_iff - 4 * p * eventually_zero_of_wronskian_eq_zero * polynomial_differentiation_condition_1 +
      4 * p * eventually_zero_of_wronskian_eq_zero * is_adjoint_weight_basis + p * singleton_height_bound_iff ^ 2 + 4 * p * singleton_height_bound_iff * polynomial_differentiation_condition_1 - 4 * p * singleton_height_bound_iff * is_adjoint_weight_basis + p * polynomial_differentiation_condition_1 ^ 2 -
      4 * p * polynomial_differentiation_condition_1 * is_adjoint_weight_basis + 7 * p * is_adjoint_weight_basis ^ 2) / 4) * h1

theorem sev_100 {F : Type} [Field F] [CharZero F]
    (x0 x1 deformed_anticommutator cubic_parameter_bound d0 d1 d2 d3 symmetric_shear_conjugation g1 g2 lift_compatibility_of_intertwining m0 dot_product_singleton_words ρ : F)
    (h1 : x0 ^ 8 + cubic_parameter_bound ^ 8 = x1 ^ 8 + deformed_anticommutator ^ 8)
    (h2 : x0 ^ 7 * d0 + cubic_parameter_bound ^ 7 * d3 = x1 ^ 7 * d1 + deformed_anticommutator ^ 7 * d2)
    (hm0 : m0 = 4 * (lift_compatibility_of_intertwining * (x1 * d2 - deformed_anticommutator * d1) - g2 * (x1 * d3 - cubic_parameter_bound * d1) +
      g1 * (deformed_anticommutator * d3 - cubic_parameter_bound * d2)))
    (par_101 : dot_product_singleton_words = 4 * (lift_compatibility_of_intertwining * (x0 * d1 - x1 * d0) - g1 * (x0 * d3 - cubic_parameter_bound * d0) +
      symmetric_shear_conjugation * (x1 * d3 - cubic_parameter_bound * d1)))
    (hρ : ρ = 4 * (x0 ^ 7 * symmetric_shear_conjugation + cubic_parameter_bound ^ 7 * lift_compatibility_of_intertwining - x1 ^ 7 * g1 - deformed_anticommutator ^ 7 * g2) +
      (x0 ^ 4 + cubic_parameter_bound ^ 4 - x1 ^ 4 - deformed_anticommutator ^ 4) ^ 2 / 2) :
    deformed_anticommutator ^ 14 * (m0 ^ 2 + x1 * deformed_anticommutator * (x1 * d3 - cubic_parameter_bound * d1) * (deformed_anticommutator * d3 - cubic_parameter_bound * d2)) -
      x0 ^ 7 * (x0 ^ 7 * dot_product_singleton_words ^ 2 + (x1 * d3 - cubic_parameter_bound * d1) * (deformed_anticommutator ^ 8 * cubic_parameter_bound * (x0 * d1 - x1 * d0) +
        (x0 ^ 8 - x1 ^ 8) * x0 * (x1 * d3 - cubic_parameter_bound * d1))) =
      2 * ((deformed_anticommutator ^ 7 * m0) * (x1 * d3 - cubic_parameter_bound * d1) * ρ - (deformed_anticommutator ^ 7 * m0) * (x1 * d3 -
          cubic_parameter_bound * d1) * (((x0 ^ 4) - (x1 ^ 4)) * ((x0 ^ 4) - (deformed_anticommutator ^ 4)) + ((x0 ^ 4) + (cubic_parameter_bound ^ 4) -
          (x1 ^ 4) - (deformed_anticommutator ^ 4)) * (cubic_parameter_bound ^ 4)) +
        (x1 * d3 - cubic_parameter_bound * d1) ^ 2 * ρ * (((x0 ^ 4) - (x1 ^ 4)) * ((x0 ^ 4) - (deformed_anticommutator ^ 4)) + ((x0 ^ 4) +
            (cubic_parameter_bound ^ 4) - (x1 ^ 4) - (deformed_anticommutator ^ 4)) * (cubic_parameter_bound ^ 4)) -
        (x1 * d3 - cubic_parameter_bound * d1) ^ 2 * (((x0 ^ 4) - (x1 ^ 4)) ^ 2 * ((x0 ^ 4) - (deformed_anticommutator ^ 4)) ^ 2 +
            ((x0 ^ 4) - (x1 ^ 4)) * ((x0 ^ 4) - (deformed_anticommutator ^ 4)) * ((x0 ^ 4) + (cubic_parameter_bound ^ 4) - (x1 ^ 4) -
            (deformed_anticommutator ^ 4)) * (cubic_parameter_bound ^ 4) +
          (((x0 ^ 4) - (x1 ^ 4)) * ((x0 ^ 4) - (deformed_anticommutator ^ 4)) + ((x0 ^ 4) + (cubic_parameter_bound ^ 4) - (x1 ^ 4) -
              (deformed_anticommutator ^ 4)) * (cubic_parameter_bound ^ 4)) * (cubic_parameter_bound ^ 4) ^ 2 +
          ((x0 ^ 4) - (x1 ^ 4)) * ((x0 ^ 4) - (deformed_anticommutator ^ 4)) * (((x0 ^ 4) - (x1 ^ 4)) * (deformed_anticommutator ^ 4) +
              ((x0 ^ 4) - (deformed_anticommutator ^ 4)) * (x1 ^ 4)) +
          2 * ((x0 ^ 4) - (x1 ^ 4)) * ((x0 ^ 4) - (deformed_anticommutator ^ 4)) * (x1 ^ 4) * (deformed_anticommutator ^ 4))) -
      (x1 * d3 - cubic_parameter_bound * d1) ^ 2 * ρ ^ 2 := by
  have hab : deformed_anticommutator ^ 7 * m0 + x0 ^ 7 * dot_product_singleton_words =
      4 * (x0 ^ 7 * symmetric_shear_conjugation + cubic_parameter_bound ^ 7 * lift_compatibility_of_intertwining - x1 ^ 7 * g1 - deformed_anticommutator ^ 7 * g2) * (x1 * d3 - cubic_parameter_bound * d1) := by
    subst hm0 par_101
    linear_combination 4 * (g1 * cubic_parameter_bound - lift_compatibility_of_intertwining * x1) * h2 + 4 * (d1 * lift_compatibility_of_intertwining - d3 * g1) * h1
  have hq : x1 * deformed_anticommutator ^ 15 * (deformed_anticommutator * d3 - cubic_parameter_bound * d2) - x0 ^ 7 * deformed_anticommutator ^ 8 * cubic_parameter_bound * (x0 * d1 - x1 * d0) -
      x0 ^ 8 * (x0 ^ 8 - x1 ^ 8) * (x1 * d3 - cubic_parameter_bound * d1) =
      (x1 * d3 - cubic_parameter_bound * d1) * (x0 ^ 8 - x1 ^ 8) * (deformed_anticommutator ^ 8 - x0 ^ 8) := by
    linear_combination (x1 * deformed_anticommutator ^ 8 * cubic_parameter_bound) * h2 - (d3 * x1 * deformed_anticommutator ^ 8) * h1
  have h_loc_21736 : (x0 ^ 4) ^ 2 + (cubic_parameter_bound ^ 4) ^ 2 = (x1 ^ 4) ^ 2 + (deformed_anticommutator ^ 4) ^ 2 := by
    linear_combination h1
  have hs : 4 * (x0 ^ 7 * symmetric_shear_conjugation + cubic_parameter_bound ^ 7 * lift_compatibility_of_intertwining - x1 ^ 7 * g1 - deformed_anticommutator ^ 7 * g2) =
      ρ - (x0 ^ 4 + cubic_parameter_bound ^ 4 - x1 ^ 4 - deformed_anticommutator ^ 4) ^ 2 / 2 := by
    rw [hρ]; ring
  rw [← sum_107 _ _ _ ρ _ _ _ _ _ hab hs h_loc_21736]
  linear_combination (x1 * d3 - cubic_parameter_bound * d1) * hq

theorem val_195 {F : Type} [Field F] (w : Valuation F Γ) (eventually_zero_of_wronskian_eq_zero singleton_height_bound_iff polynomial_differentiation_condition_1 is_adjoint_weight_basis : F)
    (h : eventually_zero_of_wronskian_eq_zero ^ 2 + is_adjoint_weight_basis ^ 2 = singleton_height_bound_iff ^ 2 + polynomial_differentiation_condition_1 ^ 2) (h0 : w eventually_zero_of_wronskian_eq_zero ≤ 1) (h2 : w polynomial_differentiation_condition_1 ≤ 1) (h3 : w is_adjoint_weight_basis ≤ 1) :
    w (eventually_zero_of_wronskian_eq_zero + is_adjoint_weight_basis - singleton_height_bound_iff - polynomial_differentiation_condition_1) ≤ max (w (eventually_zero_of_wronskian_eq_zero - singleton_height_bound_iff)) (w 2) := by
  have key : (eventually_zero_of_wronskian_eq_zero + is_adjoint_weight_basis - singleton_height_bound_iff - polynomial_differentiation_condition_1) ^ 2 =
      2 * ((eventually_zero_of_wronskian_eq_zero - singleton_height_bound_iff) * (eventually_zero_of_wronskian_eq_zero - polynomial_differentiation_condition_1) + (eventually_zero_of_wronskian_eq_zero + is_adjoint_weight_basis - singleton_height_bound_iff - polynomial_differentiation_condition_1) * is_adjoint_weight_basis) := by
    linear_combination (-1 : F) * h
  by_contra hc
  push Not at hc
  have hpos : 0 < w (eventually_zero_of_wronskian_eq_zero + is_adjoint_weight_basis - singleton_height_bound_iff - polynomial_differentiation_condition_1) := lt_of_le_of_lt zero_le hc
  have hP : w (eventually_zero_of_wronskian_eq_zero - singleton_height_bound_iff) < w (eventually_zero_of_wronskian_eq_zero + is_adjoint_weight_basis - singleton_height_bound_iff - polynomial_differentiation_condition_1) := lt_of_le_of_lt (le_max_left _ _) hc
  have hR : w (eventually_zero_of_wronskian_eq_zero - polynomial_differentiation_condition_1) ≤ 1 := (w.map_sub _ _).trans (max_le h0 h2)
  have hS : w ((eventually_zero_of_wronskian_eq_zero - singleton_height_bound_iff) * (eventually_zero_of_wronskian_eq_zero - polynomial_differentiation_condition_1) + (eventually_zero_of_wronskian_eq_zero + is_adjoint_weight_basis - singleton_height_bound_iff - polynomial_differentiation_condition_1) * is_adjoint_weight_basis) ≤
      w (eventually_zero_of_wronskian_eq_zero + is_adjoint_weight_basis - singleton_height_bound_iff - polynomial_differentiation_condition_1) := by
    refine (w.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact (mul_le_mul' hP.le hR).trans (le_of_eq (mul_one _))
    · rw [map_mul]
      exact (mul_le_mul' le_rfl h3).trans (le_of_eq (mul_one _))
  have hm : w (eventually_zero_of_wronskian_eq_zero + is_adjoint_weight_basis - singleton_height_bound_iff - polynomial_differentiation_condition_1) * w (eventually_zero_of_wronskian_eq_zero + is_adjoint_weight_basis - singleton_height_bound_iff - polynomial_differentiation_condition_1) ≤
      w 2 * w (eventually_zero_of_wronskian_eq_zero + is_adjoint_weight_basis - singleton_height_bound_iff - polynomial_differentiation_condition_1) := by
    rw [← map_mul, ← pow_two, key, map_mul]
    exact mul_le_mul' le_rfl hS
  have h_loc_809 : w (eventually_zero_of_wronskian_eq_zero + is_adjoint_weight_basis - singleton_height_bound_iff - polynomial_differentiation_condition_1) ≤ w 2 := le_of_mul_le_mul_right hm hpos
  exact absurd (lt_of_le_of_lt (le_max_right _ _) hc) (not_lt.mpr h_loc_809)

theorem val_172 {F : Type} [Field F] (w : Valuation F Γ) (u v : F) (n : Γ)
    (hm : max (w u) (w v) = n) (hl : w (u ^ 8 - v ^ 8) < n ^ 8) : w u = n ∧ w v = n := by
  rcases lt_trichotomy (w u) (w v) with h | h | h
  · exfalso
    have wed_100 : w v = n := by rw [← hm, max_eq_right h.le]
    have e : w (u ^ 8 - v ^ 8) = n ^ 8 := by
      rw [Valuation.map_sub_eq_of_lt_right w (by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)), map_pow, wed_100]
    exact hl.ne e
  · have hu : w u = n := by rw [← hm, h, max_self]
    exact ⟨hu, h ▸ hu⟩
  · exfalso
    have hu : w u = n := by rw [← hm, max_eq_left h.le]
    have e : w (u ^ 8 - v ^ 8) = n ^ 8 := by
      rw [Valuation.map_sub_eq_of_lt_left w (by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)), map_pow, hu]
    exact hl.ne e

theorem val_148 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {M : Γ}
    (hx : w x ≤ M) (hy : w y ≤ 1) : w (x * y) ≤ M := by
  rw [map_mul]; exact (mul_le_mul' hx hy).trans (le_of_eq (mul_one M))

theorem val_167 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {M : Γ}
    (hx : w x ≤ 1) (hy : w y ≤ M) : w (x * y) ≤ M := by
  rw [mul_comm]; exact val_148 w hy hx

theorem uni_107 {F : Type} [Field F] (w : Valuation F Γ) (a p ρ eventually_zero_of_wronskian_eq_zero singleton_height_bound_iff polynomial_differentiation_condition_1 is_adjoint_weight_basis : F)
    (T M : Γ) (ha : w a ≤ T) (hp : w p ≤ T) (hρ : w ρ ≤ w 2) (h0 : w eventually_zero_of_wronskian_eq_zero ≤ 1) (h1 : w singleton_height_bound_iff ≤ 1)
    (h2 : w polynomial_differentiation_condition_1 ≤ 1) (h3 : w is_adjoint_weight_basis ≤ 1) (hP : w (eventually_zero_of_wronskian_eq_zero - singleton_height_bound_iff) ≤ M) (he : w (eventually_zero_of_wronskian_eq_zero + is_adjoint_weight_basis - singleton_height_bound_iff - polynomial_differentiation_condition_1) ≤ M)
    (h_ne_209 : w 2 ≤ M) (hM : M ≤ 1) :
    w (2 * (a * p * ρ - a * p * ((eventually_zero_of_wronskian_eq_zero - singleton_height_bound_iff) * (eventually_zero_of_wronskian_eq_zero - polynomial_differentiation_condition_1) + (eventually_zero_of_wronskian_eq_zero + is_adjoint_weight_basis - singleton_height_bound_iff - polynomial_differentiation_condition_1) * is_adjoint_weight_basis) +
          p ^ 2 * ρ * ((eventually_zero_of_wronskian_eq_zero - singleton_height_bound_iff) * (eventually_zero_of_wronskian_eq_zero - polynomial_differentiation_condition_1) + (eventually_zero_of_wronskian_eq_zero + is_adjoint_weight_basis - singleton_height_bound_iff - polynomial_differentiation_condition_1) * is_adjoint_weight_basis) -
          p ^ 2 * ((eventually_zero_of_wronskian_eq_zero - singleton_height_bound_iff) ^ 2 * (eventually_zero_of_wronskian_eq_zero - polynomial_differentiation_condition_1) ^ 2 + (eventually_zero_of_wronskian_eq_zero - singleton_height_bound_iff) * (eventually_zero_of_wronskian_eq_zero - polynomial_differentiation_condition_1) * (eventually_zero_of_wronskian_eq_zero + is_adjoint_weight_basis - singleton_height_bound_iff -
              polynomial_differentiation_condition_1) * is_adjoint_weight_basis +
            ((eventually_zero_of_wronskian_eq_zero - singleton_height_bound_iff) * (eventually_zero_of_wronskian_eq_zero - polynomial_differentiation_condition_1) + (eventually_zero_of_wronskian_eq_zero + is_adjoint_weight_basis - singleton_height_bound_iff - polynomial_differentiation_condition_1) * is_adjoint_weight_basis) * is_adjoint_weight_basis ^ 2 +
            (eventually_zero_of_wronskian_eq_zero - singleton_height_bound_iff) * (eventually_zero_of_wronskian_eq_zero - polynomial_differentiation_condition_1) * ((eventually_zero_of_wronskian_eq_zero - singleton_height_bound_iff) * polynomial_differentiation_condition_1 + (eventually_zero_of_wronskian_eq_zero - polynomial_differentiation_condition_1) * singleton_height_bound_iff) +
            2 * (eventually_zero_of_wronskian_eq_zero - singleton_height_bound_iff) * (eventually_zero_of_wronskian_eq_zero - polynomial_differentiation_condition_1) * singleton_height_bound_iff * polynomial_differentiation_condition_1)) -
        p ^ 2 * ρ ^ 2) ≤
      w 2 * T ^ 2 * M := by
  have h21 : w 2 ≤ 1 := h_ne_209.trans hM
  have hP1 : w (eventually_zero_of_wronskian_eq_zero - singleton_height_bound_iff) ≤ 1 := hP.trans hM
  have hR : w (eventually_zero_of_wronskian_eq_zero - polynomial_differentiation_condition_1) ≤ 1 := (w.map_sub _ _).trans (max_le h0 h2)
  have he1 : w (eventually_zero_of_wronskian_eq_zero + is_adjoint_weight_basis - singleton_height_bound_iff - polynomial_differentiation_condition_1) ≤ 1 := he.trans hM
  have hPR : w ((eventually_zero_of_wronskian_eq_zero - singleton_height_bound_iff) * (eventually_zero_of_wronskian_eq_zero - polynomial_differentiation_condition_1)) ≤ M := val_148 w hP hR
  have hS : w ((eventually_zero_of_wronskian_eq_zero - singleton_height_bound_iff) * (eventually_zero_of_wronskian_eq_zero - polynomial_differentiation_condition_1) + (eventually_zero_of_wronskian_eq_zero + is_adjoint_weight_basis - singleton_height_bound_iff - polynomial_differentiation_condition_1) * is_adjoint_weight_basis) ≤ M :=
    (w.map_add _ _).trans (max_le hPR (val_148 w he h3))
  have hS1 : w ((eventually_zero_of_wronskian_eq_zero - singleton_height_bound_iff) * (eventually_zero_of_wronskian_eq_zero - polynomial_differentiation_condition_1) + (eventually_zero_of_wronskian_eq_zero + is_adjoint_weight_basis - singleton_height_bound_iff - polynomial_differentiation_condition_1) * is_adjoint_weight_basis) ≤ 1 := hS.trans hM
  have hsq : ∀ x : F, w x ≤ 1 → w (x ^ 2) ≤ 1 := fun x hx => by
    rw [map_pow]; exact pow_le_one₀ zero_le hx
  have hQ : w ((eventually_zero_of_wronskian_eq_zero - singleton_height_bound_iff) ^ 2 * (eventually_zero_of_wronskian_eq_zero - polynomial_differentiation_condition_1) ^ 2 + (eventually_zero_of_wronskian_eq_zero - singleton_height_bound_iff) * (eventually_zero_of_wronskian_eq_zero - polynomial_differentiation_condition_1) * (eventually_zero_of_wronskian_eq_zero + is_adjoint_weight_basis - singleton_height_bound_iff - polynomial_differentiation_condition_1) * is_adjoint_weight_basis +
      ((eventually_zero_of_wronskian_eq_zero - singleton_height_bound_iff) * (eventually_zero_of_wronskian_eq_zero - polynomial_differentiation_condition_1) + (eventually_zero_of_wronskian_eq_zero + is_adjoint_weight_basis - singleton_height_bound_iff - polynomial_differentiation_condition_1) * is_adjoint_weight_basis) * is_adjoint_weight_basis ^ 2 +
      (eventually_zero_of_wronskian_eq_zero - singleton_height_bound_iff) * (eventually_zero_of_wronskian_eq_zero - polynomial_differentiation_condition_1) * ((eventually_zero_of_wronskian_eq_zero - singleton_height_bound_iff) * polynomial_differentiation_condition_1 + (eventually_zero_of_wronskian_eq_zero - polynomial_differentiation_condition_1) * singleton_height_bound_iff) + 2 * (eventually_zero_of_wronskian_eq_zero - singleton_height_bound_iff) * (eventually_zero_of_wronskian_eq_zero -
               polynomial_differentiation_condition_1) * singleton_height_bound_iff * polynomial_differentiation_condition_1) ≤ M := by
    refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le
      ((w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le ?_ ?_)) ?_)) ?_)) ?_)
    · refine val_148 w ?_ (hsq _ hR)
      rw [pow_two]; exact val_148 w hP hP1
    · exact val_148 w (val_148 w hPR he1) h3
    · exact val_148 w hS (hsq _ h3)
    · refine val_148 w hPR ((w.map_add _ _).trans (max_le ?_ ?_))
      · rw [map_mul]; exact (mul_le_mul' hP1 h2).trans (le_of_eq (mul_one 1))
      · rw [map_mul]; exact (mul_le_mul' hR h1).trans (le_of_eq (mul_one 1))
    · refine val_148 w (val_148 w ?_ h1) h2
      rw [mul_assoc]; exact val_167 w h21 hPR
  have hp2 : w (p ^ 2) ≤ T ^ 2 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le hp 2
  have hap : w (a * p) ≤ T ^ 2 := by rw [map_mul, pow_two]; exact mul_le_mul' ha hp
  have h_loc_19016 : w (a * p * ρ - a * p * ((eventually_zero_of_wronskian_eq_zero - singleton_height_bound_iff) * (eventually_zero_of_wronskian_eq_zero - polynomial_differentiation_condition_1) + (eventually_zero_of_wronskian_eq_zero + is_adjoint_weight_basis - singleton_height_bound_iff - polynomial_differentiation_condition_1) * is_adjoint_weight_basis) +
      p ^ 2 * ρ * ((eventually_zero_of_wronskian_eq_zero - singleton_height_bound_iff) * (eventually_zero_of_wronskian_eq_zero - polynomial_differentiation_condition_1) + (eventually_zero_of_wronskian_eq_zero + is_adjoint_weight_basis - singleton_height_bound_iff - polynomial_differentiation_condition_1) * is_adjoint_weight_basis) - p ^ 2 * ((eventually_zero_of_wronskian_eq_zero -
      singleton_height_bound_iff) ^ 2 * (eventually_zero_of_wronskian_eq_zero - polynomial_differentiation_condition_1) ^ 2 +
      (eventually_zero_of_wronskian_eq_zero - singleton_height_bound_iff) * (eventually_zero_of_wronskian_eq_zero - polynomial_differentiation_condition_1) * (eventually_zero_of_wronskian_eq_zero + is_adjoint_weight_basis - singleton_height_bound_iff - polynomial_differentiation_condition_1) * is_adjoint_weight_basis + ((eventually_zero_of_wronskian_eq_zero - singleton_height_bound_iff) * (eventually_zero_of_wronskian_eq_zero - polynomial_differentiation_condition_1) + (eventually_zero_of_wronskian_eq_zero + is_adjoint_weight_basis - singleton_height_bound_iff -
               polynomial_differentiation_condition_1) * is_adjoint_weight_basis) * is_adjoint_weight_basis ^ 2 + (eventually_zero_of_wronskian_eq_zero - singleton_height_bound_iff) * (eventually_zero_of_wronskian_eq_zero - polynomial_differentiation_condition_1) * ((eventually_zero_of_wronskian_eq_zero - singleton_height_bound_iff) * polynomial_differentiation_condition_1 + (eventually_zero_of_wronskian_eq_zero - polynomial_differentiation_condition_1) * singleton_height_bound_iff) +
      2 * (eventually_zero_of_wronskian_eq_zero - singleton_height_bound_iff) * (eventually_zero_of_wronskian_eq_zero - polynomial_differentiation_condition_1) * singleton_height_bound_iff * polynomial_differentiation_condition_1)) ≤ T ^ 2 * M := by
    refine (w.map_sub _ _).trans (max_le ((w.map_add _ _).trans (max_le
      ((w.map_sub _ _).trans (max_le ?_ ?_)) ?_)) ?_)
    · rw [map_mul]; exact mul_le_mul' hap (hρ.trans h_ne_209)
    · rw [map_mul]; exact mul_le_mul' hap hS
    · rw [map_mul, map_mul]
      calc w (p ^ 2) * w ρ * w ((eventually_zero_of_wronskian_eq_zero - singleton_height_bound_iff) * (eventually_zero_of_wronskian_eq_zero - polynomial_differentiation_condition_1) + (eventually_zero_of_wronskian_eq_zero + is_adjoint_weight_basis - singleton_height_bound_iff -
          polynomial_differentiation_condition_1) * is_adjoint_weight_basis) ≤ T ^ 2 * 1 * M := mul_le_mul' (mul_le_mul' hp2 (hρ.trans h21)) hS
        _ = T ^ 2 * M := by rw [mul_one]
    · rw [map_mul]; exact mul_le_mul' hp2 hQ
  refine (w.map_sub _ _).trans (max_le ?_ ?_)
  · rw [map_mul]
    calc w 2 * w _ ≤ w 2 * (T ^ 2 * M) := mul_le_mul' le_rfl h_loc_19016
      _ = w 2 * T ^ 2 * M := (mul_assoc _ _ _).symm
  · rw [map_mul, map_pow w ρ]
    calc w (p ^ 2) * w ρ ^ 2 ≤ T ^ 2 * (w 2 * M) := by
          refine mul_le_mul' hp2 ?_
          rw [pow_two]; exact mul_le_mul' hρ (hρ.trans h_ne_209)
      _ = w 2 * T ^ 2 * M := by rw [mul_left_comm, mul_assoc]

theorem qua_105 {F : Type} [Field F] (u a p ρ eventually_zero_of_wronskian_eq_zero singleton_height_bound_iff polynomial_differentiation_condition_1 is_adjoint_weight_basis : F) (hu : u ≠ 0) :
    2 * (a * p * ρ - a * p * ((eventually_zero_of_wronskian_eq_zero - singleton_height_bound_iff) * (eventually_zero_of_wronskian_eq_zero - polynomial_differentiation_condition_1) + (eventually_zero_of_wronskian_eq_zero + is_adjoint_weight_basis - singleton_height_bound_iff - polynomial_differentiation_condition_1) * is_adjoint_weight_basis) +
        p ^ 2 * ρ * ((eventually_zero_of_wronskian_eq_zero - singleton_height_bound_iff) * (eventually_zero_of_wronskian_eq_zero - polynomial_differentiation_condition_1) + (eventually_zero_of_wronskian_eq_zero + is_adjoint_weight_basis - singleton_height_bound_iff - polynomial_differentiation_condition_1) * is_adjoint_weight_basis) -
        p ^ 2 * ((eventually_zero_of_wronskian_eq_zero - singleton_height_bound_iff) ^ 2 * (eventually_zero_of_wronskian_eq_zero - polynomial_differentiation_condition_1) ^ 2 + (eventually_zero_of_wronskian_eq_zero - singleton_height_bound_iff) * (eventually_zero_of_wronskian_eq_zero - polynomial_differentiation_condition_1) * (eventually_zero_of_wronskian_eq_zero + is_adjoint_weight_basis - singleton_height_bound_iff - polynomial_differentiation_condition_1) * is_adjoint_weight_basis +
          ((eventually_zero_of_wronskian_eq_zero - singleton_height_bound_iff) * (eventually_zero_of_wronskian_eq_zero - polynomial_differentiation_condition_1) + (eventually_zero_of_wronskian_eq_zero + is_adjoint_weight_basis - singleton_height_bound_iff - polynomial_differentiation_condition_1) * is_adjoint_weight_basis) * is_adjoint_weight_basis ^ 2 +
          (eventually_zero_of_wronskian_eq_zero - singleton_height_bound_iff) * (eventually_zero_of_wronskian_eq_zero - polynomial_differentiation_condition_1) * ((eventually_zero_of_wronskian_eq_zero - singleton_height_bound_iff) * polynomial_differentiation_condition_1 + (eventually_zero_of_wronskian_eq_zero - polynomial_differentiation_condition_1) * singleton_height_bound_iff) +
          2 * (eventually_zero_of_wronskian_eq_zero - singleton_height_bound_iff) * (eventually_zero_of_wronskian_eq_zero - polynomial_differentiation_condition_1) * singleton_height_bound_iff * polynomial_differentiation_condition_1)) -
      p ^ 2 * ρ ^ 2 =
      u ^ 20 * (2 * ((a / u ^ 10) * (p / u ^ 2) * (ρ / u ^ 8) -
          (a / u ^ 10) * (p / u ^ 2) * (((eventually_zero_of_wronskian_eq_zero / u ^ 4) - (singleton_height_bound_iff / u ^ 4)) * ((eventually_zero_of_wronskian_eq_zero / u ^ 4) -
          (polynomial_differentiation_condition_1 / u ^ 4)) + ((eventually_zero_of_wronskian_eq_zero / u ^ 4) + (is_adjoint_weight_basis / u ^ 4) - (singleton_height_bound_iff / u ^ 4) -
          (polynomial_differentiation_condition_1 / u ^ 4)) * (is_adjoint_weight_basis / u ^ 4)) +
          (p / u ^ 2) ^ 2 * (ρ / u ^ 8) * (((eventually_zero_of_wronskian_eq_zero / u ^ 4) - (singleton_height_bound_iff / u ^ 4)) * ((eventually_zero_of_wronskian_eq_zero / u ^ 4) -
              (polynomial_differentiation_condition_1 / u ^ 4)) + ((eventually_zero_of_wronskian_eq_zero / u ^ 4) + (is_adjoint_weight_basis / u ^ 4) - (singleton_height_bound_iff / u ^ 4) -
              (polynomial_differentiation_condition_1 / u ^ 4)) * (is_adjoint_weight_basis / u ^ 4)) -
          (p / u ^ 2) ^ 2 * (((eventually_zero_of_wronskian_eq_zero / u ^ 4) - (singleton_height_bound_iff / u ^ 4)) ^ 2 * ((eventually_zero_of_wronskian_eq_zero / u ^ 4) - (polynomial_differentiation_condition_1 / u ^ 4)) ^ 2 +
              ((eventually_zero_of_wronskian_eq_zero / u ^ 4) - (singleton_height_bound_iff / u ^ 4)) * ((eventually_zero_of_wronskian_eq_zero / u ^ 4) - (polynomial_differentiation_condition_1 / u ^ 4)) * ((eventually_zero_of_wronskian_eq_zero / u ^ 4) +
              (is_adjoint_weight_basis / u ^ 4) - (singleton_height_bound_iff / u ^ 4) - (polynomial_differentiation_condition_1 / u ^ 4)) * (is_adjoint_weight_basis / u ^ 4) +
            (((eventually_zero_of_wronskian_eq_zero / u ^ 4) - (singleton_height_bound_iff / u ^ 4)) * ((eventually_zero_of_wronskian_eq_zero / u ^ 4) - (polynomial_differentiation_condition_1 / u ^ 4)) + ((eventually_zero_of_wronskian_eq_zero / u ^ 4) +
                (is_adjoint_weight_basis / u ^ 4) - (singleton_height_bound_iff / u ^ 4) - (polynomial_differentiation_condition_1 / u ^ 4)) * (is_adjoint_weight_basis / u ^ 4)) * (is_adjoint_weight_basis / u ^ 4) ^ 2 +
            ((eventually_zero_of_wronskian_eq_zero / u ^ 4) - (singleton_height_bound_iff / u ^ 4)) * ((eventually_zero_of_wronskian_eq_zero / u ^ 4) - (polynomial_differentiation_condition_1 / u ^ 4)) * (((eventually_zero_of_wronskian_eq_zero / u ^ 4) -
                (singleton_height_bound_iff / u ^ 4)) * (polynomial_differentiation_condition_1 / u ^ 4) + ((eventually_zero_of_wronskian_eq_zero / u ^ 4) - (polynomial_differentiation_condition_1 / u ^ 4)) * (singleton_height_bound_iff / u ^ 4)) +
            2 * ((eventually_zero_of_wronskian_eq_zero / u ^ 4) - (singleton_height_bound_iff / u ^ 4)) * ((eventually_zero_of_wronskian_eq_zero / u ^ 4) -
                (polynomial_differentiation_condition_1 / u ^ 4)) * (singleton_height_bound_iff / u ^ 4) * (polynomial_differentiation_condition_1 / u ^ 4))) -
        (p / u ^ 2) ^ 2 * (ρ / u ^ 8) ^ 2) := by
  field_simp

theorem gen_101 (hR : Bou_100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : WeightedFiberEstimate 2 w δ) (c : Fin 4 → F) (hs : Com_101 D c) (hr : measure_regular_on D w δ c) (he : ¬ e721402 w c < 1) :
    (n746359 w c * w (gro_100 D δ c - dis_108 D δ c)) ^ 2 ≤
      w 2 ^ 2 * max (p531163 D w c) ((w 2 * f670928 D w c ^ 2) ^ 2) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨heq, eva_108, -, -⟩ := hs
  have int_109 : e721402 w (exi_116 c) = 1 ∧ o097893 w c < 1 ∧ o153732 D w c < f670928 D w c ∧ wei_130 D w δ c < f670928 D w c := by
    have h := hr
    unfold measure_regular_on at h
    rwa [if_neg he] at h
  obtain ⟨hac, hnb, -, hjm⟩ := int_109
  have hle : ∀ i, w (c i) ≤ n746359 w c := fun i =>
    Finset.le_sup (f := fun j => w (c j)) (Finset.mem_univ i)
  have form_nonneg_of_mem : 0 < n746359 w c :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((map_ne_zero w).mpr (eva_108 0))) (hle 0)
  have hnz : n746359 w c ≠ 0 := form_nonneg_of_mem.ne'
  have h_lt_1247 : max (w (c 0)) (w (c 1)) = n746359 w c := by
    refine le_antisymm (max_le (hle 0) (hle 1)) ?_
    by_contra h
    push Not at h
    exact he (by rw [e721402, div_lt_one₀ form_nonneg_of_mem]; exact h)
  have h_le_6046 : max (w (c 2)) (w (c 3)) = n746359 w c := by
    have hA : n746359 w (exi_116 c) = n746359 w c := sup_107 w c 2
    have e1 : e721402 w (exi_116 c) = max (w (c 2)) (w (c 3)) / n746359 w c := by
      rw [e721402, hA]; rfl
    rw [e1, div_eq_one_iff_eq hnz] at hac
    exact hac
  have hbe : w (c 0 ^ 8 - c 1 ^ 8) < n746359 w c ^ 8 := by
    have h := hnb
    unfold o097893 loc_100 at h
    rwa [div_lt_one₀ (pow_pos form_nonneg_of_mem 8)] at h
  obtain ⟨h0, h1⟩ := val_172 w _ _ _ h_lt_1247 hbe
  have h_loc_18397 : w (c 2 ^ 8 - c 3 ^ 8) < n746359 w c ^ 8 := by
    have e : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * heq
    rwa [e]
  obtain ⟨h2', -⟩ := val_172 w _ _ _ h_le_6046 h_loc_18397
  have hd : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
    have h_loc_9582 := congrArg D heq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat,
      show 8 - 1 = 7 from rfl] at h_loc_9582
    linear_combination (1 / 8 : F) * h_loc_9582
  have hm0 : m768693 D δ c 0 = 4 * (δ (c 3) * (c 1 * D (c 2) - c 2 * D (c 1)) -
      δ (c 2) * (c 1 * D (c 3) - c 3 * D (c 1)) + δ (c 1) * (c 2 * D (c 3) - c 3 * D (c 2))) := by
    rw [m768693, der_109]; rfl
  have par_101 : m768693 D δ c 2 = 4 * (δ (c 3) * (c 0 * D (c 1) - c 1 * D (c 0)) -
      δ (c 1) * (c 0 * D (c 3) - c 3 * D (c 0)) + δ (c 0) * (c 1 * D (c 3) - c 3 * D (c 1))) := by
    rw [m768693, der_109]; rfl
  obtain ⟨ρ, h_loc_11599⟩ : ∃ ρ : F, ρ = 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
      c 2 ^ 7 * δ (c 2)) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2 := ⟨_, rfl⟩
  have hρ : w ρ ≤ w 2 * n746359 w c ^ 8 := by rw [h_loc_11599]; exact (hR K F w δ h2 hap).1 c heq
  have hE := sev_100 (c 0) (c 1) (c 2) (c 3) (D (c 0)) (D (c 1)) (D (c 2)) (D (c 3))
    (δ (c 0)) (δ (c 1)) (δ (c 2)) (δ (c 3)) (m768693 D δ c 0) (m768693 D δ c 2) ρ heq hd hm0 par_101 h_loc_11599
  have c0 : c 0 ≠ 0 := eva_108 0
  have c2 : c 2 ≠ 0 := eva_108 2
  have hdiff : gro_100 D δ c - dis_108 D δ c = (c 2 ^ 14 * (m768693 D δ c 0 ^ 2 + c 1 * c 2 *
      (c 1 * D (c 3) - c 3 * D (c 1)) * (c 2 * D (c 3) - c 3 * D (c 2))) -
      c 0 ^ 7 * (c 0 ^ 7 * m768693 D δ c 2 ^ 2 + (c 1 * D (c 3) - c 3 * D (c 1)) *
        (c 2 ^ 8 * c 3 * (c 0 * D (c 1) - c 1 * D (c 0)) +
          (c 0 ^ 8 - c 1 ^ 8) * c 0 * (c 1 * D (c 3) - c 3 * D (c 1))))) /
      (c 0 ^ 7 * c 2 ^ 14) := by
    unfold gro_100 dis_108 loc_100 exi_101
    field_simp
  rw [hE, qua_105 (c 0) _ _ _ _ _ _ _ c0] at hdiff
  have hX : n746359 w c * w (gro_100 D δ c - dis_108 D δ c) =
      w (2 * ((c 2 ^ 7 * m768693 D δ c 0 / c 0 ^ 10) * ((c 1 * D (c 3) -
          c 3 * D (c 1)) / c 0 ^ 2) * (ρ / c 0 ^ 8) -
          (c 2 ^ 7 * m768693 D δ c 0 / c 0 ^ 10) * ((c 1 * D (c 3) -
          c 3 * D (c 1)) / c 0 ^ 2) * ((((c 0 ^ 4) / c 0 ^ 4) -
          ((c 1 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) - ((c 2 ^ 4) / c 0 ^ 4)) +
          (((c 0 ^ 4) / c 0 ^ 4) + ((c 3 ^ 4) / c 0 ^ 4) - ((c 1 ^ 4) / c 0 ^ 4) -
          ((c 2 ^ 4) / c 0 ^ 4)) * ((c 3 ^ 4) / c 0 ^ 4)) +
          ((c 1 * D (c 3) -
              c 3 * D (c 1)) / c 0 ^ 2) ^ 2 * (ρ / c 0 ^ 8) * ((((c 0 ^ 4) / c 0 ^ 4) -
              ((c 1 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) - ((c 2 ^ 4) / c 0 ^ 4)) +
              (((c 0 ^ 4) / c 0 ^ 4) + ((c 3 ^ 4) / c 0 ^ 4) - ((c 1 ^ 4) / c 0 ^ 4) -
              ((c 2 ^ 4) / c 0 ^ 4)) * ((c 3 ^ 4) / c 0 ^ 4)) -
          ((c 1 * D (c 3) - c 3 * D (c 1)) / c 0 ^ 2) ^ 2 * ((((c 0 ^ 4) / c 0 ^ 4) -
              ((c 1 ^ 4) / c 0 ^ 4)) ^ 2 * (((c 0 ^ 4) / c 0 ^ 4) - ((c 2 ^ 4) / c 0 ^ 4)) ^ 2 +
              (((c 0 ^ 4) / c 0 ^ 4) - ((c 1 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) -
              ((c 2 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) + ((c 3 ^ 4) / c 0 ^ 4) -
              ((c 1 ^ 4) / c 0 ^ 4) - ((c 2 ^ 4) / c 0 ^ 4)) * ((c 3 ^ 4) / c 0 ^ 4) +
            ((((c 0 ^ 4) / c 0 ^ 4) - ((c 1 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) -
                ((c 2 ^ 4) / c 0 ^ 4)) + (((c 0 ^ 4) / c 0 ^ 4) + ((c 3 ^ 4) / c 0 ^ 4) -
                ((c 1 ^ 4) / c 0 ^ 4) -
                ((c 2 ^ 4) / c 0 ^ 4)) * ((c 3 ^ 4) / c 0 ^ 4)) * ((c 3 ^ 4) / c 0 ^ 4) ^ 2 +
            (((c 0 ^ 4) / c 0 ^ 4) - ((c 1 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) -
                ((c 2 ^ 4) / c 0 ^ 4)) * ((((c 0 ^ 4) / c 0 ^ 4) -
                ((c 1 ^ 4) / c 0 ^ 4)) * ((c 2 ^ 4) / c 0 ^ 4) + (((c 0 ^ 4) / c 0 ^ 4) -
                ((c 2 ^ 4) / c 0 ^ 4)) * ((c 1 ^ 4) / c 0 ^ 4)) +
            2 * (((c 0 ^ 4) / c 0 ^ 4) - ((c 1 ^ 4) / c 0 ^ 4)) * (((c 0 ^ 4) / c 0 ^ 4) -
                ((c 2 ^ 4) / c 0 ^ 4)) * ((c 1 ^ 4) / c 0 ^ 4) * ((c 2 ^ 4) / c 0 ^ 4))) -
        ((c 1 * D (c 3) - c 3 * D (c 1)) / c 0 ^ 2) ^ 2 * (ρ / c 0 ^ 8) ^ 2) := by
    rw [hdiff, map_div₀, map_mul, map_mul, map_pow, map_pow, map_pow, h0, h2']
    have e1 : n746359 w c ^ 7 * n746359 w c ^ 14 = n746359 w c * n746359 w c ^ 20 := by
      rw [← pow_add, ← pow_succ']
    rw [e1, mul_div_assoc', ← mul_assoc, mul_comm (n746359 w c * n746359 w c ^ 20), mul_div_assoc,
      div_self (mul_ne_zero hnz (pow_ne_zero _ hnz)), mul_one]
  have h_le_6195 : w (c 1 * D (c 3) - c 3 * D (c 1)) ≤ f670928 D w c * n746359 w c ^ 2 := by
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2))
      (Finset.mem_univ (1, 3))
    rw [f670928, div_mul_cancel₀ _ (pow_ne_zero 2 hnz)]
    exact h
  have hmi : w (m768693 D δ c 0) ≤ f670928 D w c * n746359 w c ^ 3 := by
    have hmn : exi_136 D w δ c 0 ≤ wei_130 D w δ c := Finset.le_sup (f := exi_136 D w δ c) (Finset.mem_univ 0)
    have e : w (m768693 D δ c 0) = exi_136 D w δ c 0 * n746359 w c ^ 3 := by
      unfold exi_136; rw [div_mul_cancel₀ _ (pow_ne_zero 3 hnz)]
    rw [e]
    exact mul_le_mul' (hmn.trans hjm.le) le_rfl
  have ha' : w (c 2 ^ 7 * m768693 D δ c 0 / c 0 ^ 10) ≤ f670928 D w c := by
    rw [map_div₀, map_mul, map_pow, map_pow, h2', h0, div_le_iff₀ (pow_pos form_nonneg_of_mem 10)]
    calc n746359 w c ^ 7 * w (m768693 D δ c 0) ≤ n746359 w c ^ 7 * (f670928 D w c * n746359 w c ^ 3) :=
          mul_le_mul' le_rfl hmi
      _ = f670928 D w c * n746359 w c ^ 10 := by rw [mul_left_comm, ← pow_add]
  have hp' : w ((c 1 * D (c 3) - c 3 * D (c 1)) / c 0 ^ 2) ≤ f670928 D w c := by
    rw [map_div₀, map_pow, h0, div_le_iff₀ (pow_pos form_nonneg_of_mem 2)]; exact h_le_6195
  have h_loc_17569 : w (ρ / c 0 ^ 8) ≤ w 2 := by
    rw [map_div₀, map_pow, h0, div_le_iff₀ (pow_pos form_nonneg_of_mem 8)]; exact hρ
  have hW : ∀ i, w (c i ^ 4 / c 0 ^ 4) ≤ 1 := by
    intro i
    rw [map_div₀, map_pow, map_pow, h0, div_le_one₀ (pow_pos form_nonneg_of_mem 4)]
    exact pow_le_pow_left₀ zero_le (hle i) 4
  have polynomial_condition_6 : w (c 1 ^ 4 / c 0 ^ 4) = 1 := by
    rw [map_div₀, map_pow, map_pow, h0, h1, div_self (pow_ne_zero 4 hnz)]
  have hsum : (c 0 ^ 4 / c 0 ^ 4) ^ 2 + (c 3 ^ 4 / c 0 ^ 4) ^ 2 =
      (c 1 ^ 4 / c 0 ^ 4) ^ 2 + (c 2 ^ 4 / c 0 ^ 4) ^ 2 := by
    have key : ∀ x : F, (x ^ 4 / c 0 ^ 4) ^ 2 = x ^ 8 / (c 0 ^ 4) ^ 2 := fun x => by
      rw [div_pow, ← pow_mul]
    rw [key, key, key, key, ← add_div, ← add_div, heq]
  have lie_bracket_eq_zero_of_ne := val_195 w _ _ _ _ hsum (hW 0) (hW 2) (hW 3)
  have hB := uni_107 w _ _ _ _ _ _ _ (f670928 D w c) (max (w (c 0 ^ 4 / c 0 ^ 4 -
      c 1 ^ 4 / c 0 ^ 4)) (w 2)) ha' hp' h_loc_17569
    (hW 0) (hW 1) (hW 2) (hW 3) (le_max_left _ _) lie_bracket_eq_zero_of_ne (le_max_right _ _)
    (max_le ((w.map_sub _ _).trans (max_le (hW 0) (hW 1))) h2.le)
  rw [hX]
  have hem : e721402 w c = 1 := by rw [e721402, h_lt_1247, div_self hnz]
  rcases le_or_gt (w (c 0 ^ 4 / c 0 ^ 4 - c 1 ^ 4 / c 0 ^ 4)) (w 2) with hc | hc
  · rw [max_eq_right hc] at hB
    refine (pow_le_pow_left₀ zero_le hB 2).trans ?_
    rw [mul_pow, mul_comm]
    exact mul_le_mul' le_rfl (le_max_right _ _)
  · rw [max_eq_left hc.le] at hB
    have hP0 : w (c 0 ^ 4 / c 0 ^ 4 - c 1 ^ 4 / c 0 ^ 4) ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hc)
    have hQ : w (c 0 ^ 4 / c 0 ^ 4 + c 1 ^ 4 / c 0 ^ 4) = w (c 0 ^ 4 / c 0 ^ 4 -
        c 1 ^ 4 / c 0 ^ 4) := by
      have e : c 0 ^ 4 / c 0 ^ 4 + c 1 ^ 4 / c 0 ^ 4 =
          (c 0 ^ 4 / c 0 ^ 4 - c 1 ^ 4 / c 0 ^ 4) + 2 * (c 1 ^ 4 / c 0 ^ 4) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left]
      rw [map_mul, polynomial_condition_6, mul_one]; exact hc
    have h_loc_12982 : o097893 w c = (w (c 0 ^ 4 / c 0 ^ 4 - c 1 ^ 4 / c 0 ^ 4)) ^ 2 := by
      unfold o097893 loc_100
      have e : c 0 ^ 8 - c 1 ^ 8 = c 0 ^ 8 *
          ((c 0 ^ 4 / c 0 ^ 4 - c 1 ^ 4 / c 0 ^ 4) * (c 0 ^ 4 / c 0 ^ 4 + c 1 ^ 4 / c 0 ^ 4)) := by
        field_simp
        ring
      rw [e, map_mul, map_mul, hQ, map_pow, h0, mul_div_cancel_left₀ _ (pow_ne_zero 8 hnz),
        pow_two]
    have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
    have h_lt_64 : p531163 D w c = f670928 D w c ^ 4 * (w (c 0 ^ 4 / c 0 ^ 4 - c 1 ^ 4 / c 0 ^ 4)) ^ 2 := by
      unfold p531163
      rw [hem, h_loc_12982, one_pow, one_pow, one_mul, mul_one, h4,
        max_eq_left (pow_le_pow_left₀ zero_le hc.le 2), pow_two ((w (c 0 ^ 4 / c 0 ^ 4 -
            c 1 ^ 4 / c 0 ^ 4)) ^ 2), ← mul_assoc,
        mul_div_assoc, div_self (pow_ne_zero 2 hP0), mul_one]
    refine (pow_le_pow_left₀ zero_le hB 2).trans ?_
    rw [h_lt_64, mul_pow, mul_pow, ← pow_mul, mul_assoc]
    exact mul_le_mul' le_rfl (le_max_left _ _)

theorem tan_102 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hd : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2)) :
    c 0 ^ 7 * m768693 D δ c 1 = c 1 ^ 7 * m768693 D δ c 0 + 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) -
      c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) * exi_101 D c 2 3 := by
  have frame_sub_ne_zero : (1 : Fin 4).succAbove 0 = 0 := rfl
  have h_loc_8636 : (1 : Fin 4).succAbove 1 = 2 := rfl
  have h_loc_20796 : (1 : Fin 4).succAbove 2 = 3 := rfl
  have symplectic_entry_eq_dot_product : (0 : Fin 4).succAbove 0 = 1 := rfl
  have h_loc_17818 : (0 : Fin 4).succAbove 1 = 2 := rfl
  have h_loc_7068 : (0 : Fin 4).succAbove 2 = 3 := rfl
  simp only [m768693, row_100, exi_101, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Function.comp,
    frame_sub_ne_zero, h_loc_8636, h_loc_20796, symplectic_entry_eq_dot_product, h_loc_17818, h_loc_7068]
  linear_combination (4 * (D (c 2) * δ (c 3) - D (c 3) * δ (c 2))) * heq +
    (4 * (c 3 * δ (c 2) - c 2 * δ (c 3))) * hd

theorem wro_104 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) :
    dis_108 D δ ![c 0, c 2, c 1, c 3] = (c 0 ^ 7 * m768693 D δ c 1 ^ 2 + exi_101 D c 2 3 *
      (c 1 ^ 8 * c 3 * exi_101 D c 0 2 + (c 0 ^ 8 - c 2 ^ 8) * c 0 * exi_101 D c 2 3)) / c 1 ^ 14 := by
  have frame_endpoint_sub_ne_zero : (2 : Fin 4).succAbove 0 = 0 := rfl
  have frame_difference_ne_zero : (2 : Fin 4).succAbove 1 = 1 := rfl
  have h_loc_20452 : (2 : Fin 4).succAbove 2 = 3 := rfl
  have frame_sub_ne_zero : (1 : Fin 4).succAbove 0 = 0 := rfl
  have h_loc_8636 : (1 : Fin 4).succAbove 1 = 2 := rfl
  have h_loc_20796 : (1 : Fin 4).succAbove 2 = 3 := rfl
  simp only [dis_108, loc_100, m768693, row_100, exi_101, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, Function.comp, frame_endpoint_sub_ne_zero, frame_difference_ne_zero, h_loc_20452, frame_sub_ne_zero, h_loc_8636, h_loc_20796]

theorem tan_103 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hd : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2))
    (h0 : c 0 ≠ 0) (h1 : c 1 ≠ 0) :
    c 0 ^ 7 * c 1 ^ 14 * (gro_100 D δ c - dis_108 D δ ![c 0, c 2, c 1, c 3]) =
      -(exi_101 D c 2 3 * (2 * c 1 ^ 7 * (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) -
        c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))) * m768693 D δ c 0 + exi_101 D c 2 3 *
        ((4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))) ^ 2 +
          (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)))) := by
  have hm := tan_102 D δ c heq hd
  rw [wro_104, gro_100]
  set H := 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))
  set m0 := m768693 D δ c 0
  set m1 := m768693 D δ c 1
  have hc : c 0 ^ 7 * c 1 ^ 14 * ((m0 ^ 2 + c 1 * c 2 * exi_101 D c 1 3 * exi_101 D c 2 3) / c 0 ^ 7 -
      (c 0 ^ 7 * m1 ^ 2 + exi_101 D c 2 3 * (c 1 ^ 8 * c 3 * exi_101 D c 0 2 +
        (c 0 ^ 8 - c 2 ^ 8) * c 0 * exi_101 D c 2 3)) / c 1 ^ 14) =
      c 1 ^ 14 * (m0 ^ 2 + c 1 * c 2 * exi_101 D c 1 3 * exi_101 D c 2 3) - c 0 ^ 7 *
      (c 0 ^ 7 * m1 ^ 2 + exi_101 D c 2 3 * (c 1 ^ 8 * c 3 * exi_101 D c 0 2 +
        (c 0 ^ 8 - c 2 ^ 8) * c 0 * exi_101 D c 2 3)) := by
    field_simp
  rw [hc]
  simp only [exi_101] at hm ⊢
  linear_combination (-(c 0 ^ 7 * m1 + c 1 ^ 7 * m0 + H * (c 2 * D (c 3) - c 3 * D (c 2)))) * hm +
    (c 2 * D (c 3) - c 3 * D (c 2)) * c 1 ^ 8 * c 2 * c 3 * hd -
    (c 2 * D (c 3) - c 3 * D (c 2)) * c 1 ^ 8 * c 2 * D (c 3) * heq

theorem der_107 {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    (D : Derivation K F F) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
  have h := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
  norm_num at h
  have h_loc_9582 : (8 : F) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h_loc_9582
  linear_combination h

theorem val_171 {F : Type} [Field F] [CharZero F] (w : Valuation F Γ) (a b e d H : F)
    (heq : a ^ 2 + d ^ 2 = b ^ 2 + e ^ 2) (u Q : Γ) (ha : w a ≤ u) (hb : w b ≤ u) (he : w e ≤ u)
    (hd : w d ≤ u) (h2 : w 2 ≤ 1) (hPQ : w (a - b) ≤ Q) (h_le_2327 : w 2 * u ≤ Q) (h_loc_16678 : Q ≤ u)
    (hrel : w (H + (a + d - b - e) ^ 2 / 2) ≤ w 2 * (u * u)) :
    w H ≤ Q * u ∧ w (H ^ 2 + (a ^ 2 - b ^ 2) * (a ^ 2 - e ^ 2)) ≤ w 2 * (Q * u * u * u) := by
  have hG : (a + d - b - e) ^ 2 / 2 = (a - b) * (a - e) + (a + d - b - e) * d := by
    linear_combination (-1 / 2 : F) * heq
  have double_block_equiv_1 : (a + d - b - e) ^ 2 = 2 * ((a + d - b - e) ^ 2 / 2) := by ring
  generalize (a + d - b - e) ^ 2 / 2 = G at hG double_block_equiv_1 hrel
  have h_loc_14659 : w (a - b) ≤ u := Valuation.map_sub_le _ ha hb
  have h_loc_7275 : w (a - e) ≤ u := Valuation.map_sub_le _ ha he
  have h_loc_22855 : w (a + d - b - e) ≤ u :=
    Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_add_le _ ha hd) hb) he
  have h_le_784 : w (a + d - b - e) ≤ Q := by
    by_contra hlt
    push Not at hlt
    have hEpos : 0 < w (a + d - b - e) := lt_of_le_of_lt zero_le hlt
    have hGE : w G ≤ w (a + d - b - e) * u := by
      rw [hG]
      refine Valuation.map_add_le _ ?_ ?_
      · rw [map_mul]; exact mul_le_mul' (hPQ.trans hlt.le) h_loc_7275
      · rw [map_mul]; exact mul_le_mul_right hd _
    have hsq : w (a + d - b - e) * w (a + d - b - e) ≤ w (a + d - b - e) * (w 2 * u) := by
      calc w (a + d - b - e) * w (a + d - b - e) = w 2 * w G := by
            rw [← map_mul, ← map_mul, ← sq, double_block_equiv_1]
        _ ≤ w 2 * (w (a + d - b - e) * u) := mul_le_mul_right hGE _
        _ = w (a + d - b - e) * (w 2 * u) := mul_left_comm _ _ _
    exact absurd ((le_of_mul_le_mul_left hsq hEpos).trans h_le_2327) (not_le.mpr hlt)
  have h_loc_5163 : w G ≤ Q * u := by
    rw [hG]
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul]; exact mul_le_mul' hPQ h_loc_7275
    · rw [map_mul]; exact mul_le_mul' h_le_784 hd
  have h_le_4230 : w 2 * (u * u) ≤ Q * u := by
    rw [← mul_assoc]; exact mul_le_mul_left h_le_2327 u
  have hH : w H ≤ Q * u := by
    have h' : H = (H + G) - G := by ring
    rw [h']; exact Valuation.map_sub_le _ (hrel.trans h_le_4230) h_loc_5163
  refine ⟨hH, ?_⟩
  have hK : H ^ 2 + (a ^ 2 - b ^ 2) * (a ^ 2 - e ^ 2) = (H + G) * (H + G - 2 * G) +
      2 * ((a - b) * (a - b) * (a - e) * (a - e) + (a - b) * (a - e) * (a + d - b - e) * d +
        G * d * d + (a - b) * a * a * (a - e) * 2 -
          (a - b) * a * (a - e) * ((a - b) + (a - e))) := by
    linear_combination (G + (a - b) * (a - e) + (a + d - b - e) * d) * hG + d * d * double_block_equiv_1
  rw [hK]
  have h_le_1022 : w (2 * G) ≤ w 2 * (u * u) := by
    rw [map_mul]; exact mul_le_mul_right (h_loc_5163.trans (mul_le_mul_left h_loc_16678 u)) _
  have height_bound_prod : w ((H + G) * (H + G - 2 * G)) ≤ w 2 * (Q * u * u * u) := by
    rw [map_mul]
    calc w (H + G) * w (H + G - 2 * G) ≤ (w 2 * (u * u)) * (w 2 * (u * u)) :=
          mul_le_mul' hrel (Valuation.map_sub_le _ hrel h_le_1022)
      _ = w 2 * (w 2 * u * u * u * u) := by ac_rfl
      _ ≤ w 2 * (Q * u * u * u) :=
          mul_le_mul_right (mul_le_mul_left (mul_le_mul_left (mul_le_mul_left h_le_2327 u) u) u) _
  have h_le_5319 : w ((a - b) * (a - b) * (a - e) * (a - e) + (a - b) * (a - e) * (a + d - b - e) * d +
        G * d * d + (a - b) * a * a * (a - e) * 2 - (a - b) * a * (a - e) * ((a - b) + (a - e)))
      ≤ Q * u * u * u := by
    refine Valuation.map_sub_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
      (Valuation.map_add_le _ ?_ ?_) ?_) ?_) ?_
    · simp only [map_mul]; exact mul_le_mul' (mul_le_mul' (mul_le_mul' hPQ h_loc_14659) h_loc_7275) h_loc_7275
    · simp only [map_mul]; exact mul_le_mul' (mul_le_mul' (mul_le_mul' hPQ h_loc_7275) h_loc_22855) hd
    · simp only [map_mul]; exact mul_le_mul' (mul_le_mul' h_loc_5163 hd) hd
    · simp only [map_mul]
      calc w (a - b) * w a * w a * w (a - e) * w 2 ≤ Q * u * u * u * 1 :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' hPQ ha) ha) h_loc_7275) h2
        _ = Q * u * u * u := mul_one _
    · simp only [map_mul]
      exact mul_le_mul' (mul_le_mul' (mul_le_mul' hPQ ha) h_loc_7275) (Valuation.map_add_le _ h_loc_14659 h_loc_7275)
  refine Valuation.map_add_le _ height_bound_prod ?_
  rw [map_mul]; exact mul_le_mul_right h_le_5319 _

theorem collect_seventh_fourth_cubic (a t q n : Γ) :
    a * n ^ 7 * (q * n ^ 4) * (t * n ^ 3) = a * t * q * n ^ 14 := by
  simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]

theorem collect_three_fourth_powers (a t q n : Γ) :
    t * n ^ 2 * (a * (q * n ^ 4 * n ^ 4 * n ^ 4)) = a * t * q * n ^ 14 := by
  simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]

theorem reassociate_sixteenth_power (n x : Γ) : n ^ 16 * (n * x * n ^ 4) = n ^ 7 * n ^ 14 * x := by
  simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]

theorem collect_sixteenth_power (a t q n : Γ) :
    t * n ^ 2 * (a * t * q * n ^ 14) = n ^ 16 * (a * t * t * q) := by
  simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]

theorem square_scaled_fourth_power (a t n : Γ) :
    (a * t * t * (a * n ^ 4)) ^ 2 = a ^ 2 * (a * t ^ 2) ^ 2 * n ^ 8 := by
  simp only [pow_succ, pow_zero, one_mul, mul_pow, mul_assoc, mul_comm, mul_left_comm]

theorem square_scaled_of_product_eq (a t p b n : Γ) (h : b * n ^ 8 = p * p) :
    (a * t * t * p) ^ 2 = a ^ 2 * (t ^ 4 * b) * n ^ 8 := by
  rw [show a ^ 2 * (t ^ 4 * b) * n ^ 8 = a ^ 2 * t ^ 4 * (b * n ^ 8) by simp only [mul_assoc], h]
  simp only [pow_succ, pow_zero, one_mul, mul_pow, mul_assoc, mul_comm, mul_left_comm]

theorem square_fourth_power_eq (a n : Γ) : a * a * n ^ 8 = a * n ^ 4 * (a * n ^ 4) := by
  simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]

theorem gen_103 (hR : Bou_100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : WeightedFiberEstimate 2 w δ) (c : Fin 4 → F) (hs : Com_101 D c) (hr : measure_regular_on D w δ c) (he : ¬ e721402 w c < 1) :
    (n746359 w c * w (gro_100 D δ c - dis_108 D δ ![c 0, c 2, c 1, c 3])) ^ 2 ≤
      w 2 ^ 2 * max (p531163 D w c) ((w 2 * f670928 D w c ^ 2) ^ 2) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have eva_108 := hs.ne
  have heq := hs.eq
  have hd := der_107 D c heq
  have hk := tan_103 D δ c heq hd (eva_108 0) (eva_108 1)
  have hrel := (hR K F w δ h2 hap).1 c heq
  rw [measure_regular_on, if_neg he] at hr
  obtain ⟨-, hnb, -, hjm⟩ := hr
  have hle : ∀ i, w (c i) ≤ n746359 w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hpos : ∀ i, 0 < w (c i) := fun i => by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr (eva_108 i)
  have form_nonneg_of_mem : 0 < n746359 w c := (hpos 0).trans_le (hle 0)
  have hnk : ∀ k : ℕ, 0 < n746359 w c ^ k := fun k => zero_lt_iff.mpr (pow_ne_zero k form_nonneg_of_mem.ne')
  have h_loc_7207 : e721402 w c = 1 :=
    le_antisymm ((div_le_one₀ form_nonneg_of_mem).mpr (max_le (hle 0) (hle 1))) (not_lt.mp he)
  have hmax : max (w (c 0)) (w (c 1)) = n746359 w c := (div_eq_one_iff_eq form_nonneg_of_mem.ne').mp h_loc_7207
  have hbe : w (c 0 ^ 8 - c 1 ^ 8) < n746359 w c ^ 8 := by
    have h := hnb
    rwa [o097893, loc_100, div_lt_one₀ (hnk 8)] at h
  have h_loc_18405 : w (c 0) = n746359 w c := by
    by_contra h
    have hlt : w (c 0) < n746359 w c := lt_of_le_of_ne (hle 0) h
    have h1 : w (c 1) = n746359 w c := by
      rcases max_choice (w (c 0)) (w (c 1)) with h' | h' <;> rw [h'] at hmax
      · exact absurd hmax h
      · exact hmax
    have h_loc_9582 : w (c 0 ^ 8 - c 1 ^ 8) = n746359 w c ^ 8 := by
      rw [Valuation.map_sub_eq_of_lt_right, Valuation.map_pow, h1]
      rw [Valuation.map_pow, Valuation.map_pow, h1]
      exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    exact absurd h_loc_9582 hbe.ne
  have h_loc_17953 : w (c 1) = n746359 w c := by
    by_contra h
    have hlt : w (c 1) < n746359 w c := lt_of_le_of_ne (hle 1) h
    have h_loc_9582 : w (c 0 ^ 8 - c 1 ^ 8) = n746359 w c ^ 8 := by
      rw [Valuation.map_sub_eq_of_lt_left, Valuation.map_pow, h_loc_18405]
      rw [Valuation.map_pow, Valuation.map_pow, h_loc_18405]
      exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    exact absurd h_loc_9582 hbe.ne
  have mat_106 : ∀ i j, w (exi_101 D c i j) ≤ f670928 D w c * n746359 w c ^ 2 := by
    intro i j
    rw [f670928, div_mul_cancel₀ _ (hnk 2).ne']
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hm0 : w (m768693 D δ c 0) ≤ f670928 D w c * n746359 w c ^ 3 := by
    have h : exi_136 D w δ c 0 ≤ f670928 D w c :=
      (Finset.le_sup (f := exi_136 D w δ c) (Finset.mem_univ 0)).trans hjm.le
    rwa [exi_136, div_le_iff₀ (hnk 3)] at h
  have h_le_4976 : w 2 ≤ 1 := h2.le
  have hlo_110 : ∀ i, w (c i ^ 4) ≤ n746359 w c ^ 4 := fun i => by
    rw [Valuation.map_pow]; exact pow_le_pow_left' (hle i) 4
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = max (w (c 0 ^ 4 - c 1 ^ 4)) (w 2 * n746359 w c ^ 4) := ⟨_, rfl⟩
  have hPQ : w (c 0 ^ 4 - c 1 ^ 4) ≤ Q := hQ ▸ le_max_left _ _
  have h_le_2327 : w 2 * n746359 w c ^ 4 ≤ Q := hQ ▸ le_max_right _ _
  have h_loc_16678 : Q ≤ n746359 w c ^ 4 := by
    rw [hQ]
    refine max_le (Valuation.map_sub_le _ (hlo_110 0) (hlo_110 1)) ?_
    calc w 2 * n746359 w c ^ 4 ≤ 1 * n746359 w c ^ 4 := mul_le_mul_left h_le_4976 _
      _ = n746359 w c ^ 4 := one_mul _
  have h_loc_22248 : w (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
      c 2 ^ 7 * δ (c 2)) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2) ≤
      w 2 * (n746359 w c ^ 4 * n746359 w c ^ 4) := by
    rw [← pow_add]; exact hrel
  obtain ⟨hH, hX⟩ := val_171 w (c 0 ^ 4) (c 1 ^ 4) (c 2 ^ 4) (c 3 ^ 4) _
    (by linear_combination heq) _ _ (hlo_110 0) (hlo_110 1) (hlo_110 2) (hlo_110 3) h_le_4976 hPQ h_le_2327 h_loc_16678 h_loc_22248
  have h_ne_zero_1195 : (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8) =
      ((c 0 ^ 4) ^ 2 - (c 1 ^ 4) ^ 2) * ((c 0 ^ 4) ^ 2 - (c 2 ^ 4) ^ 2) := by ring
  rw [h_ne_zero_1195] at hk
  generalize 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
    c 2 ^ 7 * δ (c 2)) = H at hk hH hX
  obtain ⟨T, hT⟩ : ∃ T, T = f670928 D w c := ⟨_, rfl⟩
  rw [← hT] at mat_106 hm0
  have hA : w (2 * c 1 ^ 7 * H * m768693 D δ c 0) ≤ w 2 * T * Q * n746359 w c ^ 14 := by
    rw [map_mul, map_mul, map_mul, Valuation.map_pow, h_loc_17953]
    calc w 2 * n746359 w c ^ 7 * w H * w (m768693 D δ c 0) ≤
          w 2 * n746359 w c ^ 7 * (Q * n746359 w c ^ 4) * (T * n746359 w c ^ 3) :=
          mul_le_mul' (mul_le_mul_right hH _) hm0
      _ = w 2 * T * Q * n746359 w c ^ 14 := collect_seventh_fourth_cubic _ _ _ _
  have hB : w (exi_101 D c 2 3 * (H ^ 2 + ((c 0 ^ 4) ^ 2 - (c 1 ^ 4) ^ 2) *
      ((c 0 ^ 4) ^ 2 - (c 2 ^ 4) ^ 2))) ≤ w 2 * T * Q * n746359 w c ^ 14 := by
    rw [map_mul]
    calc _ ≤ T * n746359 w c ^ 2 * (w 2 * (Q * n746359 w c ^ 4 * n746359 w c ^ 4 * n746359 w c ^ 4)) :=
          mul_le_mul' (mat_106 2 3) hX
      _ = w 2 * T * Q * n746359 w c ^ 14 := collect_three_fourth_powers _ _ _ _
  have hY : w (c 0 ^ 7 * c 1 ^ 14 * (gro_100 D δ c - dis_108 D δ ![c 0, c 2, c 1, c 3])) ≤
      T * n746359 w c ^ 2 * (w 2 * T * Q * n746359 w c ^ 14) := by
    rw [hk, Valuation.map_neg, map_mul]
    exact mul_le_mul' (mat_106 2 3) (Valuation.map_add_le _ hA hB)
  rw [map_mul, map_mul, Valuation.map_pow, Valuation.map_pow, h_loc_18405, h_loc_17953] at hY
  obtain ⟨x, hx⟩ : ∃ x, x = w (gro_100 D δ c - dis_108 D δ ![c 0, c 2, c 1, c 3]) := ⟨_, rfl⟩
  rw [← hx] at hY ⊢
  have hfin : n746359 w c * x * n746359 w c ^ 4 ≤ w 2 * T * T * Q := by
    refine le_of_mul_le_mul_left ?_ (hnk 16)
    calc n746359 w c ^ 16 * (n746359 w c * x * n746359 w c ^ 4) = n746359 w c ^ 7 * n746359 w c ^ 14 * x :=
          reassociate_sixteenth_power _ _
      _ ≤ T * n746359 w c ^ 2 * (w 2 * T * Q * n746359 w c ^ 14) := hY
      _ = n746359 w c ^ 16 * (w 2 * T * T * Q) := collect_sixteenth_power _ _ _ _
  have hsq : (n746359 w c * x) ^ 2 * n746359 w c ^ 8 ≤ (w 2 * T * T * Q) ^ 2 := by
    calc (n746359 w c * x) ^ 2 * n746359 w c ^ 8 = (n746359 w c * x * n746359 w c ^ 4) ^ 2 := by
          rw [mul_pow _ (n746359 w c ^ 4), ← pow_mul]
      _ ≤ _ := pow_le_pow_left' hfin 2
  refine le_of_mul_le_mul_right (hsq.trans ?_) (hnk 8)
  rw [← hT]
  rcases le_or_gt (w (c 0 ^ 4 - c 1 ^ 4)) (w 2 * n746359 w c ^ 4) with hc | hc
  · rw [hQ.trans (max_eq_right hc), square_scaled_fourth_power]
    exact mul_le_mul_left (mul_le_mul_right (le_max_right _ _) _) _
  · rw [hQ.trans (max_eq_left hc.le)]
    have h_lt_1297 : w (2 * c 1 ^ 4) < w (c 0 ^ 4 - c 1 ^ 4) := by
      rw [map_mul, Valuation.map_pow, h_loc_17953]; exact hc
    have h_loc_3933 : w (c 0 ^ 8 - c 1 ^ 8) = w (c 0 ^ 4 - c 1 ^ 4) * w (c 0 ^ 4 - c 1 ^ 4) := by
      rw [show c 0 ^ 8 - c 1 ^ 8 = (c 0 ^ 4 - c 1 ^ 4) * ((c 0 ^ 4 - c 1 ^ 4) + 2 * c 1 ^ 4) by
        ring, map_mul, w.map_add_eq_of_lt_left h_lt_1297]
    have h_loc_11086 : o097893 w c * n746359 w c ^ 8 = w (c 0 ^ 4 - c 1 ^ 4) * w (c 0 ^ 4 - c 1 ^ 4) := by
      rw [o097893, loc_100, div_mul_cancel₀ _ (hnk 8).ne', h_loc_3933]
    have hP0 : w (c 0 ^ 4 - c 1 ^ 4) ≠ 0 := (lt_of_le_of_lt zero_le hc).ne'
    have h_ne_zero_1225 : o097893 w c ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at h_loc_11086
      exact mul_ne_zero hP0 hP0 h_loc_11086.symm
    have h4 : w (4 : F) = w 2 * w 2 := by rw [← map_mul]; norm_num
    have h_le_8632 : w 4 ≤ o097893 w c := by
      rw [o097893, loc_100, le_div_iff₀ (hnk 8), h4, h_loc_3933, square_fourth_power_eq]
      exact mul_le_mul' hc.le hc.le
    have h_lt_64 : p531163 D w c = T ^ 4 * o097893 w c := by
      rw [p531163, h_loc_7207, ← hT]
      simp only [one_pow, one_mul, mul_one]
      rw [max_eq_left h_le_8632, pow_two, ← mul_assoc, mul_div_cancel_right₀ _ h_ne_zero_1225]
    rw [square_scaled_of_product_eq _ _ _ _ _ h_loc_11086, ← h_lt_64]
    exact mul_le_mul_left (mul_le_mul_right (le_max_left _ _) _) _

theorem cor_110 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) : m768693 D δ (exi_116 c) 0 = m768693 D δ c 2 := by
  unfold m768693
  congr 1
  simp [row_100, exi_116, Matrix.det_fin_three, Fin.succAbove]
  ring

theorem tup_103 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hb : c 0 ≠ 0) : n746359 w c ≠ 0 :=
  (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hb))
    (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0))).ne'

theorem dir_130 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hb : c 0 ≠ 0) :
    S.wei_121 (m768693 D (S.δ d) c 2 - m768693 D S.δ0 c 2) ≤
      S.wei_121 8 * max (exists_factorial_unit_bound D S.wei_121 c) (e721402 S.wei_121 c * f670928 D S.wei_121 c) * n746359 S.wei_121 c ^ 3 := by
  have hn := tup_103 S.wei_121 c hb
  have hle : ∀ i, S.wei_121 (c i) ≤ n746359 S.wei_121 c := fun i =>
    Finset.le_sup (f := fun i => S.wei_121 (c i)) (Finset.mem_univ i)
  have mat_106 : ∀ i j, S.wei_121 (exi_101 D c i j) ≤ f670928 D S.wei_121 c * n746359 S.wei_121 c ^ 2 := by
    intro i j
    unfold f670928; rw [div_mul_cancel₀ _ (pow_ne_zero 2 hn)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D c q.1 q.2))
      (Finset.mem_univ (i, j))
  have hpn : S.wei_121 (exi_101 D c 0 1) = exists_factorial_unit_bound D S.wei_121 c * n746359 S.wei_121 c ^ 2 := by
    unfold exists_factorial_unit_bound; rw [div_mul_cancel₀ _ (pow_ne_zero 2 hn)]
  have hem : max (S.wei_121 (c 0)) (S.wei_121 (c 1)) = e721402 S.wei_121 c * n746359 S.wei_121 c := by
    unfold e721402; rw [div_mul_cancel₀ _ hn]
  have spe_100 : n746359 S.wei_121 c ^ 3 = n746359 S.wei_121 c * n746359 S.wei_121 c ^ 2 := pow_succ' (n746359 S.wei_121 c) 2
  have small : ∀ i, i = 0 ∨ i = 1 → ∀ j l, S.wei_121 (c i) * S.wei_121 (exi_101 D c j l) ≤
      max (exists_factorial_unit_bound D S.wei_121 c) (e721402 S.wei_121 c * f670928 D S.wei_121 c) * n746359 S.wei_121 c ^ 3 := by
    intro i hi j l
    have hc : S.wei_121 (c i) ≤ e721402 S.wei_121 c * n746359 S.wei_121 c := by
      rw [← hem]
      rcases hi with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    calc S.wei_121 (c i) * S.wei_121 (exi_101 D c j l)
        ≤ (e721402 S.wei_121 c * n746359 S.wei_121 c) * (f670928 D S.wei_121 c * n746359 S.wei_121 c ^ 2) := mul_le_mul' hc (mat_106 j l)
      _ = e721402 S.wei_121 c * f670928 D S.wei_121 c * n746359 S.wei_121 c ^ 3 := by rw [spe_100]; ac_rfl
      _ ≤ _ := mul_le_mul_left (le_max_right _ _) _
  have exi_138 : S.wei_121 (c 3) * S.wei_121 (exi_101 D c 0 1) ≤
      max (exists_factorial_unit_bound D S.wei_121 c) (e721402 S.wei_121 c * f670928 D S.wei_121 c) * n746359 S.wei_121 c ^ 3 := by
    calc S.wei_121 (c 3) * S.wei_121 (exi_101 D c 0 1) ≤ n746359 S.wei_121 c * (exists_factorial_unit_bound D S.wei_121 c * n746359 S.wei_121 c ^ 2) := by
          rw [hpn]; exact mul_le_mul_left (hle 3) _
      _ = exists_factorial_unit_bound D S.wei_121 c * n746359 S.wei_121 c ^ 3 := by rw [spe_100]; ac_rfl
      _ ≤ _ := mul_le_mul_left (le_max_left _ _) _
  have h := dir_116 S d c 2
  have s0 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have s1 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have s2 : (2 : Fin 4).succAbove 2 = 3 := rfl
  rw [s0, s1, s2] at h
  refine h.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_right
    (max_le (max_le exi_138 (small 1 (Or.inr rfl) 0 3)) (small 0 (Or.inl rfl) 1 3)) _

theorem fir_106 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) (c : Fin 4 → F) (E M : Γ) (h0 : S.wei_121 (c 0) = n746359 S.wei_121 c)
    (hu : S.wei_121 (m768693 D (S.δ d) c 0 - m768693 D S.δ0 c 0) ≤ S.wei_121 8 * E * n746359 S.wei_121 c ^ 3)
    (hm : S.wei_121 (m768693 D S.δ0 c 0) = M * n746359 S.wei_121 c ^ 3) :
    n746359 S.wei_121 c * S.wei_121 (gro_100 D (S.δ d) c - gro_100 D S.δ0 c) ≤
      S.wei_121 8 * E * max (S.wei_121 8 * E) (S.wei_121 2 * M) := by
  by_cases hn : n746359 S.wei_121 c = 0
  · rw [hn, zero_mul]; exact zero_le
  have e : gro_100 D (S.δ d) c - gro_100 D S.δ0 c =
      (m768693 D (S.δ d) c 0 - m768693 D S.δ0 c 0) *
        ((m768693 D (S.δ d) c 0 - m768693 D S.δ0 c 0) + 2 * m768693 D S.δ0 c 0) / c 0 ^ 7 := by
    unfold gro_100; rw [← sqs_100]; ring
  have hp := val_162 S.wei_121 _ _ _ _ _ hu hm
  rw [e, map_div₀, map_pow, h0]
  have hpos : (0 : Γ) < n746359 S.wei_121 c ^ 7 := pow_pos (zero_lt_iff.mpr hn) 7
  calc n746359 S.wei_121 c * (S.wei_121 ((m768693 D (S.δ d) c 0 - m768693 D S.δ0 c 0) *
        ((m768693 D (S.δ d) c 0 - m768693 D S.δ0 c 0) + 2 * m768693 D S.δ0 c 0)) / n746359 S.wei_121 c ^ 7)
      ≤ n746359 S.wei_121 c * (S.wei_121 8 * E * max (S.wei_121 8 * E) (S.wei_121 2 * M) *
          (n746359 S.wei_121 c ^ 3 * n746359 S.wei_121 c ^ 3) / n746359 S.wei_121 c ^ 7) := by
        refine mul_le_mul_right ?_ _
        exact div_le_div_of_nonneg_right hp (le_of_lt hpos)
    _ = _ := by
        have h_loc_14860 : n746359 S.wei_121 c ^ 7 = n746359 S.wei_121 c * (n746359 S.wei_121 c ^ 3 * n746359 S.wei_121 c ^ 3) := by
          rw [← pow_add, ← pow_succ']
        rw [mul_div_assoc', div_eq_iff (ne_of_gt hpos), h_loc_14860]
        ac_rfl

theorem las_104 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) (c : Fin 4 → F) (E : Γ) (h2 : S.wei_121 (c 2) = n746359 S.wei_121 c)
    (hu : S.wei_121 (m768693 D (S.δ d) c 2 - m768693 D S.δ0 c 2) ≤ S.wei_121 8 * E * n746359 S.wei_121 c ^ 3) :
    n746359 S.wei_121 c * S.wei_121 (dis_108 D (S.δ d) c - dis_108 D S.δ0 c) ≤
      S.wei_121 8 * E * max (S.wei_121 8 * E) (S.wei_121 2 * exi_136 D S.wei_121 S.δ0 c 2) := by
  by_cases hn : n746359 S.wei_121 c = 0
  · rw [hn, zero_mul]; exact zero_le
  have e : dis_108 D (S.δ d) c - dis_108 D S.δ0 c = c 0 ^ 7 *
      ((m768693 D (S.δ d) c 2 - m768693 D S.δ0 c 2) *
        ((m768693 D (S.δ d) c 2 - m768693 D S.δ0 c 2) + 2 * m768693 D S.δ0 c 2)) / c 2 ^ 14 := by
    unfold dis_108; rw [← sqs_100]; ring
  have hm : S.wei_121 (m768693 D S.δ0 c 2) = exi_136 D S.wei_121 S.δ0 c 2 * n746359 S.wei_121 c ^ 3 := by
    unfold exi_136; rw [div_mul_cancel₀ _ (pow_ne_zero 3 hn)]
  have hp := val_162 S.wei_121 _ _ _ _ _ hu hm
  have h0 : S.wei_121 (c 0) ≤ n746359 S.wei_121 c :=
    Finset.le_sup (f := fun j => S.wei_121 (c j)) (Finset.mem_univ 0)
  rw [e, map_div₀, map_mul, map_pow, map_pow, h2]
  have hpos : (0 : Γ) < n746359 S.wei_121 c ^ 14 := pow_pos (zero_lt_iff.mpr hn) 14
  calc n746359 S.wei_121 c * (S.wei_121 (c 0) ^ 7 * S.wei_121 ((m768693 D (S.δ d) c 2 - m768693 D S.δ0 c 2) *
        ((m768693 D (S.δ d) c 2 - m768693 D S.δ0 c 2) + 2 * m768693 D S.δ0 c 2)) / n746359 S.wei_121 c ^ 14)
      ≤ n746359 S.wei_121 c * (n746359 S.wei_121 c ^ 7 * (S.wei_121 8 * E *
          max (S.wei_121 8 * E) (S.wei_121 2 * exi_136 D S.wei_121 S.δ0 c 2) *
          (n746359 S.wei_121 c ^ 3 * n746359 S.wei_121 c ^ 3)) / n746359 S.wei_121 c ^ 14) := by
        refine mul_le_mul_right ?_ _
        exact div_le_div_of_nonneg_right (mul_le_mul' (pow_le_pow_left₀ zero_le h0 7) hp)
          (le_of_lt hpos)
    _ = _ := by
        have hle_104 : n746359 S.wei_121 c ^ 14 =
            n746359 S.wei_121 c * (n746359 S.wei_121 c ^ 7 * (n746359 S.wei_121 c ^ 3 * n746359 S.wei_121 c ^ 3)) := by
          rw [← pow_add, ← pow_add, ← pow_succ']
        rw [mul_div_assoc', div_eq_iff (ne_of_gt hpos), hle_104]
        ac_rfl

theorem dir_133 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hs : Com_101 D c) (he : e721402 S.wei_121 c < 1) (x0 : Γ)
    (h1 : S.wei_121 64 * max (exists_factorial_unit_bound D S.wei_121 c) (e721402 S.wei_121 c * f670928 D S.wei_121 c) ^ 2 ≤ x0)
    (h2 : S.wei_121 16 * max (exists_factorial_unit_bound D S.wei_121 c) (e721402 S.wei_121 c * f670928 D S.wei_121 c) * exi_136 D S.wei_121 S.δ0 c 2 ≤ x0)
    (k : Fin 4) (hk : k = 0 ∨ k = 2) :
    eta_100 (max (val_173 D (S.w d) (S.δ d) (tra_100 k c)) x0) =
      eta_100 (max (val_173 D S.wei_121 S.δ0 (tra_100 k c)) x0) := by
  have hb := hs.ne 0
  have hn := tup_103 S.wei_121 c hb
  obtain ⟨analytic_at_of_local_condition, l1⟩ := fir_107 S.wei_121 c hb he
  obtain ⟨e2, spe_100⟩ := bot_100 S.wei_121 c hs.eq 2 3 (by decide) fun m h2 h3 => by
    fin_cases m
    · exact analytic_at_of_local_condition
    · exact l1
    · exact absurd rfl h2
    · exact absurd rfl h3
  have hu := dir_130 S d c hb
  have t := sma_111 S d c hs.eq hb he
  set E := max (exists_factorial_unit_bound D S.wei_121 c) (e721402 S.wei_121 c * f670928 D S.wei_121 c) with hE
  have hfin : S.wei_121 8 * E * max (S.wei_121 8 * E) (S.wei_121 2 * exi_136 D S.wei_121 S.δ0 c 2) ≤ x0 := by
    have h_le_83 : S.wei_121 64 = S.wei_121 8 * S.wei_121 8 := by rw [← map_mul]; norm_num
    have h_lt_382 : S.wei_121 16 = S.wei_121 8 * S.wei_121 2 := by rw [← map_mul]; norm_num
    rcases le_total (S.wei_121 8 * E) (S.wei_121 2 * exi_136 D S.wei_121 S.δ0 c 2) with m | m
    · rw [max_eq_right m]; refine le_trans (le_of_eq ?_) h2; rw [h_lt_382]; ac_rfl
    · rw [max_eq_left m]; refine le_trans (le_of_eq ?_) h1; rw [h_le_83, pow_two]; ac_rfl
  rcases hk with rfl | rfl
  · have com_109 : tra_100 0 c = c := rfl
    have t0 := t 0 0
    have t2 := t 0 2
    rw [com_109] at t0 t2 ⊢
    refine dir_113 S d c x0 t0 t2 (fun h => absurd h analytic_at_of_local_condition.ne)
      (fun _ => (las_104 S d c E e2 hu).trans hfin) (fun _ h => absurd e2 h)
  · have mul_106 : tra_100 2 c = exi_116 c := rfl
    have t0 := t 2 0
    have t2 := t 2 2
    rw [mul_106] at t0 t2 ⊢
    have nb : n746359 S.wei_121 (exi_116 c) = n746359 S.wei_121 c := sup_107 S.wei_121 c 2
    have h_loc_23187 : S.wei_121 (exi_116 c 0) = n746359 S.wei_121 (exi_116 c) := by rw [nb]; exact e2
    have hu' : S.wei_121 (m768693 D (S.δ d) (exi_116 c) 0 - m768693 D S.δ0 (exi_116 c) 0) ≤
        S.wei_121 8 * E * n746359 S.wei_121 (exi_116 c) ^ 3 := by
      rw [cor_110, cor_110, nb]; exact hu
    have hm' : S.wei_121 (m768693 D S.δ0 (exi_116 c) 0) =
        exi_136 D S.wei_121 S.δ0 c 2 * n746359 S.wei_121 (exi_116 c) ^ 3 := by
      rw [cor_110, nb]; unfold exi_136; rw [div_mul_cancel₀ _ (pow_ne_zero 3 hn)]
    refine dir_113 S d (exi_116 c) x0 t0 t2
      (fun _ => (fir_106 S d (exi_116 c) E _ h_loc_23187 hu' hm').trans hfin)
      (fun h => absurd (h.trans nb) analytic_at_of_local_condition.ne) (fun h _ => absurd h_loc_23187 h)

theorem cube_eq_mul_sq (n : Γ) : n ^ 3 = n * n ^ 2 := by rw [← pow_succ']

theorem mul_112 {x y A B X n : Γ} (hx : x ≤ A * n) (hy : y ≤ B * n ^ 2)
    (h : A * B ≤ X) : x * y ≤ X * n ^ 3 :=
  calc x * y ≤ A * n * (B * n ^ 2) := mul_le_mul' hx hy
    _ = A * B * n ^ 3 := by rw [cube_eq_mul_sq]; ac_rfl
    _ ≤ X * n ^ 3 := mul_le_mul' h le_rfl

theorem mul_113 {a b : Γ} (h : a < b) : a * a < b * b :=
  lt_of_le_of_lt (mul_le_mul' le_rfl h.le)
    (mul_lt_mul_of_pos_right h (lt_of_le_of_lt zero_le h))

theorem lto_102 {a E M x0 : Γ} (h3 : a * a * E ^ 4 ≤ x0 ^ 2) (h : x0 < a * E * M) :
    E < M := by
  by_contra hc
  push Not at hc
  have h' : x0 < a * E * E := h.trans_le (mul_le_mul' le_rfl hc)
  have hx := pow_lt_pow_left₀ h' zero_le two_ne_zero
  have e : (a * E * E) ^ 2 = a * a * E ^ 4 := by
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  rw [e] at hx
  exact lt_irrefl _ (h3.trans_lt hx)

theorem mul_109 {a E M x0 mu r B : Γ} (h_loc_24055 : mu ≤ r)
    (h4 : a * a * r * B * E ^ 3 ≤ x0 ^ 2) (h : x0 < mu * (a * E * M)) : B * E < mu * M ^ 2 := by
  by_contra hc
  push Not at hc
  have hx := pow_lt_pow_left₀ h zero_le two_ne_zero
  have e : (mu * (a * E * M)) ^ 2 = a * a * E * E * mu * (mu * M ^ 2) := by
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have le : a * a * E * E * mu * (mu * M ^ 2) ≤ a * a * r * B * E ^ 3 :=
    calc a * a * E * E * mu * (mu * M ^ 2) ≤ a * a * E * E * mu * (B * E) :=
          mul_le_mul' le_rfl hc
      _ ≤ a * a * E * E * r * (B * E) := mul_le_mul' (mul_le_mul' le_rfl h_loc_24055) le_rfl
      _ = a * a * r * B * E ^ 3 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  rw [e] at hx
  exact lt_irrefl _ ((hx.trans_le le).trans_le h4)

theorem sca_111 {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 ≤ 1)
    (q u m O t : F) (n E mu M x0 : Γ) (j : ℕ) (hn : n ≠ 0) (hq : v q = mu * n ^ j)
    (ht : v t = n ^ (j + 7)) (h_loc_24055 : mu ≤ 1) (hu : v u ≤ v 8 * E * n ^ 3)
    (hm : v m = M * n ^ 3) (h1 : v 64 * E ^ 2 ≤ x0)
    (hO : x0 < mu * (v 16 * E * M) → v O < v q * v m ^ 2) :
    n * v (q * (u * (u + 2 * m)) / t) ≤ x0 ∨
      v (q * (u * (u + 2 * m)) / t) < v ((q * m ^ 2 + O) / t) := by
  have hn3 : (0 : Γ) < n ^ 3 := pow_pos (zero_lt_iff.mpr hn) 3
  have htp : (0 : Γ) < v t := by rw [ht]; exact pow_pos (zero_lt_iff.mpr hn) _
  have h_loc_12181 : v 64 = v 8 * v 8 := by rw [← map_mul]; norm_num
  have h_loc_7607 : v 16 = v 8 * v 2 := by rw [← map_mul]; norm_num
  have differential_control_of_integrality : v 8 = v 2 * v 4 := by rw [← map_mul]; norm_num
  by_cases hA : mu * (v 16 * E * M) ≤ x0
  · left
    have hp := val_162 v u m (v 8 * E) M n hu hm
    have hmax : mu * (v 8 * E * max (v 8 * E) (v 2 * M)) ≤ x0 := by
      rcases le_total (v 8 * E) (v 2 * M) with hl | hl
      · rw [max_eq_right hl]
        calc mu * (v 8 * E * (v 2 * M)) = mu * (v 16 * E * M) := by rw [h_loc_7607]; ac_rfl
          _ ≤ x0 := hA
      · rw [max_eq_left hl]
        calc mu * (v 8 * E * (v 8 * E)) ≤ v 8 * E * (v 8 * E) :=
              mul_le_of_le_one_left zero_le h_loc_24055
          _ = v 64 * E ^ 2 := by rw [h_loc_12181, pow_two]; ac_rfl
          _ ≤ x0 := h1
    refine le_trans ?_ hmax
    rw [map_div₀, map_mul, hq, ht]
    have h_loc_14860 : n ^ (j + 7) = n ^ j * (n * (n ^ 3 * n ^ 3)) := by
      rw [pow_add]; congr 1; rw [← pow_add, ← pow_succ']
    calc n * (mu * n ^ j * v (u * (u + 2 * m)) / n ^ (j + 7))
        ≤ n * (mu * n ^ j * (v 8 * E * max (v 8 * E) (v 2 * M) * (n ^ 3 * n ^ 3)) /
            n ^ (j + 7)) :=
          mul_le_mul' le_rfl ((div_le_div_iff_of_pos_right (ht ▸ htp)).mpr
            (mul_le_mul' le_rfl hp))
      _ = mu * (v 8 * E * max (v 8 * E) (v 2 * M)) := by
          rw [mul_div_assoc', div_eq_iff (ne_of_gt (ht ▸ htp)), h_loc_14860]
          ac_rfl
  · right
    push Not at hA
    have h_loc_12522 := hO hA
    have tan_101 : v q ≠ 0 := fun e => by
      rw [e, zero_mul] at h_loc_12522
      exact absurd h_loc_12522 (not_lt_of_ge zero_le)
    have hlt_100 : v 4 * E < M := by
      have h_loc_14143 : mu * (v 16 * E * M) ≤ v 16 * E * M := mul_le_of_le_one_left zero_le h_loc_24055
      have : v 16 * E * (v 4 * E) < v 16 * E * M := by
        calc v 16 * E * (v 4 * E) = v 64 * E ^ 2 := by
              rw [show v 64 = v 16 * v 4 by rw [← map_mul]; norm_num, pow_two]; ac_rfl
          _ ≤ x0 := h1
          _ < v 16 * E * M := hA.trans_le h_loc_14143
      exact lt_of_mul_lt_mul_left' this
    have hum : v u < v m := by
      calc v u ≤ v 8 * E * n ^ 3 := hu
        _ ≤ v 4 * E * n ^ 3 := by
            rw [differential_control_of_integrality, mul_assoc (v 2)]
            exact mul_le_mul' (mul_le_of_le_one_left zero_le h2) le_rfl
        _ < M * n ^ 3 := mul_lt_mul_of_pos_right hlt_100 hn3
        _ = v m := hm.symm
    have hmp : (0 : Γ) < v m := lt_of_le_of_lt zero_le hum
    have h_loc_6888 : v (u + 2 * m) ≤ v m := by
      refine (v.map_add _ _).trans (max_le hum.le ?_)
      rw [map_mul]; exact mul_le_of_le_one_left zero_le h2
    have h_iff_7 : v O < v (q * m ^ 2) := by rw [map_mul, map_pow]; exact h_loc_12522
    have hlt : v (q * (u * (u + 2 * m))) < v (q * m ^ 2 + O) := by
      rw [v.map_add_eq_of_lt_left h_iff_7, map_mul, map_mul, map_mul, map_pow, pow_two]
      refine mul_lt_mul_of_pos_left ?_ (zero_lt_iff.mpr tan_101)
      exact lt_of_le_of_lt (mul_le_mul' le_rfl h_loc_6888) (mul_lt_mul_of_pos_right hum hmp)
    rw [map_div₀, map_div₀]
    exact (div_lt_div_iff_of_pos_right htp).mpr hlt

theorem dir_114 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) (c : Fin 4 → F) (x0 : Γ) (h_arg_6745 base_change_morphism : F)
    (h : n746359 S.wei_121 c * S.wei_121 (h_arg_6745 - base_change_morphism) ≤ x0 ∨ S.wei_121 (h_arg_6745 - base_change_morphism) < S.wei_121 base_change_morphism) :
    eta_100 (max (n746359 (S.w d) c * S.w d h_arg_6745) x0) = eta_100 (max (n746359 S.wei_121 c * S.wei_121 base_change_morphism) x0) := by
  rcases h with h | h
  · exact dir_131 S d c x0 _ _ h
  · rw [lex_100 ((valuation_norm_congruent (dir_106 S d) c).mul (dir_106 S d h_arg_6745)),
      Valuation.map_eq_of_sub_lt S.wei_121 h]

theorem pai_101 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (c : Fin 4 → F) (hs : Com_101 D c) (he : e721402 w c < 1) :
    w (c 0) < n746359 w c ∧ w (c 1) < n746359 w c ∧ w (c 2) = n746359 w c ∧ w (c 3) = n746359 w c := by
  obtain ⟨analytic_at_of_local_condition, l1⟩ := fir_107 w c (hs.ne 0) he
  obtain ⟨e2, spe_100⟩ := bot_100 w c hs.eq 2 3 (by decide) fun m h2 h3 => by
    fin_cases m
    · exact analytic_at_of_local_condition
    · exact l1
    · exact absurd rfl h2
    · exact absurd rfl h3
  exact ⟨analytic_at_of_local_condition, l1, e2, spe_100⟩

theorem coo_112 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (hn : n746359 w c ≠ 0) :
    (∀ i, w (c i) ≤ 1 * n746359 w c) ∧ w (c 0) ≤ e721402 w c * n746359 w c ∧ w (c 1) ≤ e721402 w c * n746359 w c ∧
    (∀ i j, w (exi_101 D c i j) ≤ f670928 D w c * n746359 w c ^ 2) ∧
    w (exi_101 D c 1 0) ≤ exists_factorial_unit_bound D w c * n746359 w c ^ 2 := by
  have hm : max (w (c 0)) (w (c 1)) = e721402 w c * n746359 w c := by
    unfold e721402; rw [div_mul_cancel₀ _ hn]
  refine ⟨fun i => ?_, (le_max_left _ _).trans hm.le, (le_max_right _ _).trans hm.le,
    fun i j => ?_, ?_⟩
  · rw [one_mul]; exact Finset.le_sup (f := fun j => w (c j)) (Finset.mem_univ i)
  · unfold f670928; rw [div_mul_cancel₀ _ (pow_ne_zero 2 hn)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2))
      (Finset.mem_univ (i, j))
  · have e : exi_101 D c 1 0 = -exi_101 D c 0 1 := by unfold exi_101; ring
    unfold exists_factorial_unit_bound; rw [div_mul_cancel₀ _ (pow_ne_zero 2 hn), e, Valuation.map_neg]

theorem dir_109 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hs : Com_101 D c) (he : e721402 S.wei_121 c < 1) (x0 : Γ)
    (h2 : S.wei_121 2 < 1)
    (h1 : S.wei_121 64 * max (exists_factorial_unit_bound D S.wei_121 c) (e721402 S.wei_121 c * f670928 D S.wei_121 c) ^ 2 ≤ x0)
    (h4 : S.wei_121 256 * e721402 S.wei_121 c ^ 7 * f670928 D S.wei_121 c *
      max (exists_factorial_unit_bound D S.wei_121 c) (e721402 S.wei_121 c * f670928 D S.wei_121 c) ^ 3 ≤ x0 ^ 2) :
    n746359 S.wei_121 (tra_100 1 c) * S.wei_121 (dis_108 D (S.δ d) (tra_100 1 c) - dis_108 D S.δ0 (tra_100 1 c)) ≤ x0 ∨
      S.wei_121 (dis_108 D (S.δ d) (tra_100 1 c) - dis_108 D S.δ0 (tra_100 1 c)) <
        S.wei_121 (dis_108 D S.δ0 (tra_100 1 c)) := by
  obtain ⟨analytic_at_of_local_condition, -, -, spe_100⟩ := pai_101 S.wei_121 c hs he
  have hn : n746359 S.wei_121 c ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le analytic_at_of_local_condition)
  obtain ⟨eval_eq_zero_of_aeval_eq_zero_of_indep, exi_122, evr_100, bp, h_arg_3525⟩ := coo_112 D S.wei_121 c hn
  rw [sup_107]
  obtain ⟨b, hb⟩ : ∃ b, b = tra_100 1 c := ⟨_, rfl⟩
  rw [← hb]
  have com_109 : b 0 = c 1 := by rw [hb]; rfl
  have shifted_commutator_sandwich_eq_zero : b 1 = c 0 := by rw [hb]; rfl
  have mul_106 : b 2 = c 3 := by rw [hb]; rfl
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : b 3 = c 2 := by rw [hb]; rfl
  have prime_value_eq_inv : exi_101 D b 0 1 = exi_101 D c 1 0 := by rw [hb]; rfl
  have translated_term_eq_add_sub : exi_101 D b 0 3 = exi_101 D c 1 2 := by rw [hb]; rfl
  have h_loc_5370 : exi_101 D b 1 3 = exi_101 D c 0 2 := by rw [hb]; rfl
  set n := n746359 S.wei_121 c with hnd
  set E := max (exists_factorial_unit_bound D S.wei_121 c) (e721402 S.wei_121 c * f670928 D S.wei_121 c) with hE
  have T1 : S.wei_121 (c 2) * S.wei_121 (exi_101 D c 1 0) ≤ E * n ^ 3 :=
    mul_112 (eval_eq_zero_of_aeval_eq_zero_of_indep 2) h_arg_3525 (by rw [one_mul]; exact le_max_left _ _)
  have adjoint_translation_formula : S.wei_121 (c 0) * S.wei_121 (exi_101 D c 1 2) ≤ E * n ^ 3 :=
    mul_112 exi_122 (bp 1 2) (le_max_right _ _)
  have AdjointGeneratingTriple : S.wei_121 (c 1) * S.wei_121 (exi_101 D c 0 2) ≤ E * n ^ 3 :=
    mul_112 evr_100 (bp 0 2) (le_max_right _ _)
  have hdm := dir_116 S d b 2
  have s0 : (2 : Fin 4).succAbove 0 = 0 := by decide
  have s1 : (2 : Fin 4).succAbove 1 = 1 := by decide
  have s2 : (2 : Fin 4).succAbove 2 = 3 := by decide
  rw [s0, s1, s2, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, prime_value_eq_inv, shifted_commutator_sandwich_eq_zero, translated_term_eq_add_sub, com_109, h_loc_5370] at hdm
  have hu : S.wei_121 (m768693 D (S.δ d) b 2 - m768693 D S.δ0 b 2) ≤ S.wei_121 8 * E * n ^ 3 := by
    rw [mul_assoc]
    exact hdm.trans (mul_le_mul' le_rfl (max_le (max_le T1 adjoint_translation_formula) AdjointGeneratingTriple))
  have h_loc_3120 : dis_108 D (S.δ d) b - dis_108 D S.δ0 b = b 0 ^ 7 *
      ((m768693 D (S.δ d) b 2 - m768693 D S.δ0 b 2) *
        ((m768693 D (S.δ d) b 2 - m768693 D S.δ0 b 2) + 2 * m768693 D S.δ0 b 2)) / b 2 ^ 14 := by
    unfold dis_108; ring
  have eval_eq_zero_iff_of_equiv : dis_108 D S.δ0 b = (b 0 ^ 7 * m768693 D S.δ0 b 2 ^ 2 +
      exi_101 D b 1 3 * (b 2 ^ 8 * b 3 * exi_101 D b 0 1 + loc_100 b * b 0 * exi_101 D b 1 3)) / b 2 ^ 14 := rfl
  rw [h_loc_3120, eval_eq_zero_iff_of_equiv]
  have hn3 : (0 : Γ) < n ^ 3 := pow_pos (zero_lt_iff.mpr hn) 3
  have h_loc_7207 : e721402 S.wei_121 c ≤ 1 := he.le
  have h_le_8101 : (S.wei_121 (c 1) / n) ^ 7 ≤ e721402 S.wei_121 c ^ 7 :=
    pow_le_pow_left₀ zero_le ((div_le_iff₀ (zero_lt_iff.mpr hn)).mpr evr_100) 7
  have hq : S.wei_121 (b 0 ^ 7) = (S.wei_121 (c 1) / n) ^ 7 * n ^ 7 := by
    rw [map_pow, com_109, div_pow, div_mul_cancel₀ _ (pow_ne_zero 7 hn)]
  have ht : S.wei_121 (b 2 ^ 14) = n ^ (7 + 7) := by
    show _ = n ^ 14
    rw [map_pow, mul_106, spe_100]
  have hm : S.wei_121 (m768693 D S.δ0 b 2) = S.wei_121 (m768693 D S.δ0 b 2) / n ^ 3 * n ^ 3 :=
    (div_mul_cancel₀ _ (pow_ne_zero 3 hn)).symm
  refine sca_111 S.wei_121 h2.le _ _ _ _ _ n E _ _ x0 7 hn hq ht
    (h_le_8101.trans (pow_le_one₀ zero_le h_loc_7207)) hu hm h1 fun hx => ?_
  have h_loc_23973 : S.wei_121 16 * S.wei_121 16 = S.wei_121 256 := by rw [← map_mul]; norm_num
  have h_loc_2751 : S.wei_121 16 * S.wei_121 16 * e721402 S.wei_121 c ^ 7 * f670928 D S.wei_121 c * E ^ 3 ≤ x0 ^ 2 := by
    rw [h_loc_23973]; exact h4
  have hlt := mul_109 h_le_8101 h_loc_2751 hx
  have hbe : S.wei_121 (loc_100 b) ≤ n ^ 8 := by
    unfold loc_100
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · rw [map_pow, com_109]; exact pow_le_pow_left₀ zero_le ((eval_eq_zero_of_aeval_eq_zero_of_indep _).trans (one_mul n).le) 8
    · rw [map_pow, shifted_commutator_sandwich_eq_zero]; exact pow_le_pow_left₀ zero_le ((eval_eq_zero_of_aeval_eq_zero_of_indep _).trans (one_mul n).le) 8
  have hsum : S.wei_121 (b 2 ^ 8 * b 3 * exi_101 D b 0 1 + loc_100 b * b 0 * exi_101 D b 1 3) ≤
      n ^ 8 * (E * n ^ 3) := by
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul, map_mul, map_pow, mul_106, spe_100, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, prime_value_eq_inv, mul_assoc]
      exact mul_le_mul' le_rfl T1
    · rw [map_mul, map_mul, com_109, h_loc_5370, mul_assoc]
      exact mul_le_mul' hbe AdjointGeneratingTriple
  have hP : S.wei_121 (exi_101 D b 1 3 * (b 2 ^ 8 * b 3 * exi_101 D b 0 1 + loc_100 b * b 0 * exi_101 D b 1 3)) ≤
      f670928 D S.wei_121 c * E * n ^ 13 := by
    rw [map_mul]
    calc S.wei_121 (exi_101 D b 1 3) * S.wei_121 (b 2 ^ 8 * b 3 * exi_101 D b 0 1 + loc_100 b * b 0 * exi_101 D b 1 3)
        ≤ f670928 D S.wei_121 c * n ^ 2 * (n ^ 8 * (E * n ^ 3)) :=
          mul_le_mul' (by rw [h_loc_5370]; exact bp 0 2) hsum
      _ = f670928 D S.wei_121 c * E * n ^ 13 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  refine lt_of_le_of_lt hP ?_
  have e : S.wei_121 (b 0 ^ 7) * S.wei_121 (m768693 D S.δ0 b 2) ^ 2 =
      (S.wei_121 (c 1) / n) ^ 7 * (S.wei_121 (m768693 D S.δ0 b 2) / n ^ 3) ^ 2 * n ^ 13 := by
    rw [hq]
    conv_lhs => rw [hm]
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  rw [e]
  exact mul_lt_mul_of_pos_right hlt (pow_pos (zero_lt_iff.mpr hn) 13)

theorem dir_100 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hs : Com_101 D c)
    (he : e721402 S.wei_121 c < 1) (x0 : Γ) (h2 : S.wei_121 2 < 1)
    (h1 : S.wei_121 64 * max (exists_factorial_unit_bound D S.wei_121 c) (e721402 S.wei_121 c * f670928 D S.wei_121 c) ^ 2 ≤ x0)
    (h3 : S.wei_121 256 * max (exists_factorial_unit_bound D S.wei_121 c) (e721402 S.wei_121 c * f670928 D S.wei_121 c) ^ 4 ≤ x0 ^ 2) :
    n746359 S.wei_121 (tra_100 3 c) * S.wei_121 (gro_100 D (S.δ d) (tra_100 3 c) - gro_100 D S.δ0 (tra_100 3 c)) ≤ x0 ∨
      S.wei_121 (gro_100 D (S.δ d) (tra_100 3 c) - gro_100 D S.δ0 (tra_100 3 c)) <
        S.wei_121 (gro_100 D S.δ0 (tra_100 3 c)) := by
  obtain ⟨analytic_at_of_local_condition, -, -, spe_100⟩ := pai_101 S.wei_121 c hs he
  have hn : n746359 S.wei_121 c ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le analytic_at_of_local_condition)
  obtain ⟨eval_eq_zero_of_aeval_eq_zero_of_indep, exi_122, evr_100, bp, h_arg_3525⟩ := coo_112 D S.wei_121 c hn
  rw [sup_107]
  obtain ⟨b, hb⟩ : ∃ b, b = tra_100 3 c := ⟨_, rfl⟩
  rw [← hb]
  have com_109 : b 0 = c 3 := by rw [hb]; rfl
  have shifted_commutator_sandwich_eq_zero : b 1 = c 2 := by rw [hb]; rfl
  have mul_106 : b 2 = c 1 := by rw [hb]; rfl
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : b 3 = c 0 := by rw [hb]; rfl
  have inf_preserves_matrix_invariants : exi_101 D b 1 2 = exi_101 D c 2 1 := by rw [hb]; rfl
  have h_loc_5370 : exi_101 D b 1 3 = exi_101 D c 2 0 := by rw [hb]; rfl
  have h_le_8510 : exi_101 D b 2 3 = exi_101 D c 1 0 := by rw [hb]; rfl
  set n := n746359 S.wei_121 c with hnd
  set E := max (exists_factorial_unit_bound D S.wei_121 c) (e721402 S.wei_121 c * f670928 D S.wei_121 c) with hE
  have T1 : S.wei_121 (c 2) * S.wei_121 (exi_101 D c 1 0) ≤ E * n ^ 3 :=
    mul_112 (eval_eq_zero_of_aeval_eq_zero_of_indep 2) h_arg_3525 (by rw [one_mul]; exact le_max_left _ _)
  have adjoint_translation_formula : S.wei_121 (c 0) * S.wei_121 (exi_101 D c 2 1) ≤ E * n ^ 3 :=
    mul_112 exi_122 (bp 2 1) (le_max_right _ _)
  have AdjointGeneratingTriple : S.wei_121 (c 1) * S.wei_121 (exi_101 D c 2 0) ≤ E * n ^ 3 :=
    mul_112 evr_100 (bp 2 0) (le_max_right _ _)
  have hdm := dir_116 S d b 0
  have s0 : (0 : Fin 4).succAbove 0 = 1 := by decide
  have s1 : (0 : Fin 4).succAbove 1 = 2 := by decide
  have s2 : (0 : Fin 4).succAbove 2 = 3 := by decide
  rw [s0, s1, s2, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, inf_preserves_matrix_invariants, mul_106, h_loc_5370, shifted_commutator_sandwich_eq_zero, h_le_8510] at hdm
  have hu : S.wei_121 (m768693 D (S.δ d) b 0 - m768693 D S.δ0 b 0) ≤ S.wei_121 8 * E * n ^ 3 := by
    rw [mul_assoc]
    exact hdm.trans (mul_le_mul' le_rfl (max_le (max_le adjoint_translation_formula AdjointGeneratingTriple) T1))
  have h_loc_3120 : gro_100 D (S.δ d) b - gro_100 D S.δ0 b = 1 *
      ((m768693 D (S.δ d) b 0 - m768693 D S.δ0 b 0) *
        ((m768693 D (S.δ d) b 0 - m768693 D S.δ0 b 0) + 2 * m768693 D S.δ0 b 0)) / b 0 ^ 7 := by
    unfold gro_100; ring
  have eval_eq_zero_iff_of_equiv : gro_100 D S.δ0 b = (1 * m768693 D S.δ0 b 0 ^ 2 +
      b 1 * b 2 * exi_101 D b 1 3 * exi_101 D b 2 3) / b 0 ^ 7 := by
    unfold gro_100; ring
  rw [h_loc_3120, eval_eq_zero_iff_of_equiv]
  have hn3 : (0 : Γ) < n ^ 3 := pow_pos (zero_lt_iff.mpr hn) 3
  have hq : S.wei_121 (1 : F) = 1 * n ^ 0 := by rw [map_one, pow_zero, one_mul]
  have ht : S.wei_121 (b 0 ^ 7) = n ^ (0 + 7) := by
    show _ = n ^ 7
    rw [map_pow, com_109, spe_100]
  have hm : S.wei_121 (m768693 D S.δ0 b 0) = S.wei_121 (m768693 D S.δ0 b 0) / n ^ 3 * n ^ 3 :=
    (div_mul_cancel₀ _ (pow_ne_zero 3 hn)).symm
  refine sca_111 S.wei_121 h2.le _ _ _ _ _ n E 1 _ x0 0 hn hq ht le_rfl hu hm h1
    fun hx => ?_
  have h_loc_23973 : S.wei_121 16 * S.wei_121 16 = S.wei_121 256 := by rw [← map_mul]; norm_num
  have h_loc_24669 : S.wei_121 16 * S.wei_121 16 * E ^ 4 ≤ x0 ^ 2 := by rw [h_loc_23973]; exact h3
  have h_le_7173 := lto_102 h_loc_24669 (by rwa [one_mul] at hx)
  have h_loc_1323 : E * n ^ 3 < S.wei_121 (m768693 D S.δ0 b 0) / n ^ 3 * n ^ 3 :=
    mul_lt_mul_of_pos_right h_le_7173 hn3
  rw [← hm] at h_loc_1323
  rw [map_one, one_mul, pow_two, map_mul, map_mul, map_mul, shifted_commutator_sandwich_eq_zero, mul_106, h_loc_5370, h_le_8510]
  calc S.wei_121 (c 2) * S.wei_121 (c 1) * S.wei_121 (exi_101 D c 2 0) * S.wei_121 (exi_101 D c 1 0)
      = (S.wei_121 (c 2) * S.wei_121 (exi_101 D c 1 0)) * (S.wei_121 (c 1) * S.wei_121 (exi_101 D c 2 0)) := by ac_rfl
    _ ≤ (E * n ^ 3) * (E * n ^ 3) := mul_le_mul' T1 AdjointGeneratingTriple
    _ < S.wei_121 (m768693 D S.δ0 b 0) * S.wei_121 (m768693 D S.δ0 b 0) := mul_113 h_loc_1323

theorem dir_136 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hs : Com_101 D c) (he : e721402 S.wei_121 c < 1) (x0 : Γ)
    (h1 : S.wei_121 64 * max (exists_factorial_unit_bound D S.wei_121 c) (e721402 S.wei_121 c * f670928 D S.wei_121 c) ^ 2 ≤ x0)
    (h3 : S.wei_121 256 * max (exists_factorial_unit_bound D S.wei_121 c) (e721402 S.wei_121 c * f670928 D S.wei_121 c) ^ 4 ≤ x0 ^ 2)
    (h4 : S.wei_121 256 * e721402 S.wei_121 c ^ 7 * f670928 D S.wei_121 c *
      max (exists_factorial_unit_bound D S.wei_121 c) (e721402 S.wei_121 c * f670928 D S.wei_121 c) ^ 3 ≤ x0 ^ 2)
    (k : Fin 4) (hk : k = 1 ∨ k = 3) :
    eta_100 (max (val_173 D (S.w d) (S.δ d) (tra_100 k c)) x0) =
      eta_100 (max (val_173 D S.wei_121 S.δ0 (tra_100 k c)) x0) := by
  have h2 : S.wei_121 2 < 1 := by
    have := S.small
    rwa [Nat.cast_ofNat] at this
  obtain ⟨-, l1, -, spe_100⟩ := pai_101 S.wei_121 c hs he
  rcases hk with rfl | rfl
  · have t0 := sma_111 S d c hs.eq (hs.ne 0) he 1 0
    have t2 := sma_111 S d c hs.eq (hs.ne 0) he 1 2
    have n0 : ¬ S.wei_121 (tra_100 1 c 0) = n746359 S.wei_121 (tra_100 1 c) := by
      rw [sup_107]; exact l1.ne
    have y2 : S.wei_121 (tra_100 1 c 2) = n746359 S.wei_121 (tra_100 1 c) := by
      rw [sup_107]; exact spe_100
    unfold val_173
    rw [if_neg n0, if_neg (mt t0.mp n0), if_pos y2, if_pos (t2.mpr y2)]
    exact dir_114 S d _ x0 _ _ (dir_109 S d c hs he x0 h2 h1 h4)
  · have t0 := sma_111 S d c hs.eq (hs.ne 0) he 3 0
    have frame_residual : S.wei_121 (tra_100 3 c 0) = n746359 S.wei_121 (tra_100 3 c) := by
      rw [sup_107]; exact spe_100
    unfold val_173
    rw [if_pos frame_residual, if_pos (t0.mpr frame_residual)]
    exact dir_114 S d _ x0 _ _ (dir_100 S d c hs he x0 h2 h1 h3)

theorem bot_101 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hm : max (w x) (w y) = N) (hb : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  rcases lt_trichotomy (w x) (w y) with h | h | h
  · have hy : w y = N := by rw [← hm, max_eq_right h.le]
    have h_loc_9582 : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right w h_loc_9582, map_pow, hy] at hb
    exact absurd hb (lt_irrefl _)
  · have hx : w x = N := by rw [← hm, h, max_self]
    exact ⟨hx, h ▸ hx⟩
  · have hx : w x = N := by rw [← hm, max_eq_left h.le]
    have h_loc_9582 : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left w h_loc_9582, map_pow, hx] at hb
    exact absurd hb (lt_irrefl _)

theorem le_of_sq_le_sq_gamma (x y : Γ) (h : x ^ 2 ≤ y ^ 2) : x ≤ y :=
  not_lt.mp fun hlt => absurd h (not_le.mpr (pow_lt_pow_left₀ hlt zero_le two_ne_zero))

theorem wro_112 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) : w (exi_101 D a j i) = w (exi_101 D a i j) := by
  rw [show exi_101 D a j i = -exi_101 D a i j by unfold exi_101; ring, Valuation.map_neg]

theorem gen_102 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (c : Fin 4 → F) (hs : Com_101 D c) (k : Fin 4) : Com_101 D (tra_100 k c) := by
  obtain ⟨heq, eva_108, ⟨def_101, ist_100, matrix_criterion_of_valuation_reduction⟩, hm⟩ := hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · fin_cases k <;> simp [tra_100, exi_116] <;>
      first | linear_combination heq | linear_combination -heq
  · intro i; fin_cases k <;> fin_cases i <;> simp [tra_100, exi_116, eva_108]
  · fin_cases k
    · exact ⟨def_101, ist_100, matrix_criterion_of_valuation_reduction⟩
    · show c 1 ^ 8 ≠ c 0 ^ 8 ∧ c 1 ^ 8 ≠ c 3 ^ 8 ∧ c 1 ^ 8 + c 2 ^ 8 ≠ 0
      exact ⟨fun h => def_101 h.symm, fun h => ist_100 (by linear_combination heq + h),
        fun h => matrix_criterion_of_valuation_reduction (by linear_combination heq + h)⟩
    · show c 2 ^ 8 ≠ c 3 ^ 8 ∧ c 2 ^ 8 ≠ c 0 ^ 8 ∧ c 2 ^ 8 + c 1 ^ 8 ≠ 0
      exact ⟨fun h => def_101 (by linear_combination heq + h), fun h => ist_100 h.symm,
        fun h => matrix_criterion_of_valuation_reduction (by linear_combination heq + h)⟩
    · show c 3 ^ 8 ≠ c 2 ^ 8 ∧ c 3 ^ 8 ≠ c 1 ^ 8 ∧ c 3 ^ 8 + c 0 ^ 8 ≠ 0
      exact ⟨fun h => def_101 (by linear_combination heq - h),
        fun h => ist_100 (by linear_combination heq - h),
        fun h => matrix_criterion_of_valuation_reduction (by linear_combination h)⟩
  · intro i j hij
    fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [tra_100, exi_116] at hij ⊢ <;>
      exact hm _ _ (by decide)

theorem loc_101 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (k : Fin 4) :
    w (loc_100 (tra_100 k c)) = w (loc_100 c) := by
  fin_cases k
  · rfl
  · show w (c 1 ^ 8 - c 0 ^ 8) = w (c 0 ^ 8 - c 1 ^ 8)
    rw [show c 1 ^ 8 - c 0 ^ 8 = -(c 0 ^ 8 - c 1 ^ 8) by ring, Valuation.map_neg]
  · show w (c 2 ^ 8 - c 3 ^ 8) = w (c 0 ^ 8 - c 1 ^ 8)
    rw [show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 by linear_combination -heq]
  · show w (c 3 ^ 8 - c 2 ^ 8) = w (c 0 ^ 8 - c 1 ^ 8)
    rw [show c 3 ^ 8 - c 2 ^ 8 = -(c 0 ^ 8 - c 1 ^ 8) by linear_combination heq,
      Valuation.map_neg]

theorem sec_101 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (k : Fin 4) : o153732 D w (tra_100 k c) = o153732 D w c := by
  unfold o153732
  rw [sup_107]
  congr 1
  fin_cases k
  · rfl
  · show max (w (exi_101 D c 1 0)) (w (exi_101 D c 3 2)) = max (w (exi_101 D c 0 1)) (w (exi_101 D c 2 3))
    rw [wro_112 D w c 0 1, wro_112 D w c 2 3]
  · show max (w (exi_101 D c 2 3)) (w (exi_101 D c 0 1)) = max (w (exi_101 D c 0 1)) (w (exi_101 D c 2 3))
    exact max_comm _ _
  · show max (w (exi_101 D c 3 2)) (w (exi_101 D c 1 0)) = max (w (exi_101 D c 0 1)) (w (exi_101 D c 2 3))
    rw [wro_112 D w c 2 3, wro_112 D w c 0 1, max_comm]

theorem reg_100 (hR : Bou_100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) (c : Fin 4 → F)
    (hs : Com_101 D c) (hr : measure_regular_on D S.wei_121 S.δ0 c) (he : ¬ e721402 S.wei_121 c < 1)
    (hnd : ¬ Wro_100 D S.wei_121 S.δ0 c) (X : Γ) (hX : distinguished_value_1 D S.wei_121 S.δ0 c ≤ X ^ 2) (k : Fin 4) :
    eta_100 (max (val_173 D (S.w d) (S.δ d) (tra_100 k c)) (S.wei_121 2 * X)) =
      eta_100 (max (val_173 D S.wei_121 S.δ0 (tra_100 k c)) (S.wei_121 2 * X)) := by
  have h2 : S.wei_121 2 < 1 := S.small
  have heq := hs.eq
  have hc0 : c 0 ≠ 0 := hs.ne 0
  have hle : ∀ i, S.wei_121 (c i) ≤ n746359 S.wei_121 c := fun i =>
    Finset.le_sup (f := fun i => S.wei_121 (c i)) (Finset.mem_univ i)
  have hnpos : 0 < n746359 S.wei_121 c :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hc0)) (hle 0)
  have hn : n746359 S.wei_121 c ≠ 0 := hnpos.ne'
  have hr' := hr
  unfold measure_regular_on at hr'
  rw [if_neg he] at hr'
  obtain ⟨h_loc_13543, hnb, hnn, hjm⟩ := hr'
  have h_lt_1247 : max (S.wei_121 (c 0)) (S.wei_121 (c 1)) = n746359 S.wei_121 c := by
    refine le_antisymm (max_le (hle 0) (hle 1)) (not_lt.mp fun hlt => he ?_)
    unfold e721402; rw [div_lt_one₀ hnpos]; exact hlt
  have h_lt_995 : n746359 S.wei_121 (exi_116 c) = n746359 S.wei_121 c := sup_107 S.wei_121 c 2
  have h_le_6046 : max (S.wei_121 (c 2)) (S.wei_121 (c 3)) = n746359 S.wei_121 c := by
    unfold e721402 at h_loc_13543
    rw [h_lt_995] at h_loc_13543
    exact (div_eq_one_iff_eq hn).mp h_loc_13543
  have h_lt_1298 : S.wei_121 (c 0 ^ 8 - c 1 ^ 8) < n746359 S.wei_121 c ^ 8 := by
    unfold o097893 at hnb
    rw [div_lt_one₀ (pow_pos hnpos 8)] at hnb
    exact hnb
  obtain ⟨e0, e1⟩ := bot_101 S.wei_121 _ _ _ h_lt_1247 h_lt_1298
  have h_lt_449 : S.wei_121 (c 2 ^ 8 - c 3 ^ 8) < n746359 S.wei_121 c ^ 8 := by
    rwa [show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 by linear_combination -heq]
  obtain ⟨e2, spe_100⟩ := bot_101 S.wei_121 _ _ _ h_le_6046 h_lt_449
  have szp_100 : ∀ i, S.wei_121 (c i) = n746359 S.wei_121 c := by
    intro i; fin_cases i
    · exact e0
    · exact e1
    · exact e2
    · exact spe_100
  have hem : e721402 S.wei_121 c = 1 := by unfold e721402; rw [h_lt_1247, div_self hn]
  have hle_126 : (S.wei_121 2 * f670928 D S.wei_121 c ^ 2) ^ 2 < X ^ 2 := by
    unfold Wro_100 at hnd
    rw [hem, one_mul] at hnd
    exact (not_le.mp hnd).trans_le hX
  have h_loc_11287 : S.wei_121 2 * f670928 D S.wei_121 c ^ 2 ≤ X := le_of_sq_le_sq_gamma _ _ hle_126.le
  have h_lt_64 : p531163 D S.wei_121 c ≤ X ^ 2 := by
    refine le_trans ?_ hX
    unfold distinguished_value_1
    exact (le_max_right _ _).trans (le_max_left _ _)
  have h_le_1548 : S.wei_121 8 ≤ S.wei_121 2 := by
    have e : S.wei_121 8 = S.wei_121 2 * (S.wei_121 2 * S.wei_121 2) := by
      rw [← map_mul, ← map_mul]; norm_num
    rw [e]
    exact mul_le_one' le_rfl (mul_le_one' h2.le h2.le)
  obtain ⟨h_loc_12761, h_loc_3246, h_lt_1301⟩ := (tra_102 D S.wei_121 S.δ0 c).1 k
  have h_ne_zero_1225 : n746359 S.wei_121 (tra_100 k c) ≠ 0 := by rw [h_loc_12761]; exact hn
  have h_loc_7680 : ∀ i, S.wei_121 (tra_100 k c i) = n746359 S.wei_121 (tra_100 k c) := by
    intro i
    rw [h_loc_12761]
    fin_cases k <;> fin_cases i <;> exact szp_100 _
  have emb : e721402 S.wei_121 (tra_100 k c) = 1 := by
    unfold e721402; rw [h_loc_7680 0, h_loc_7680 1, max_self, div_self h_ne_zero_1225]
  have h_loc_19195 : ¬ e721402 S.wei_121 (tra_100 k c) < 1 := by rw [emb]; exact lt_irrefl 1
  have h_loc_11229 : e721402 S.wei_121 (exi_116 (tra_100 k c)) = 1 := by
    have hA : n746359 S.wei_121 (exi_116 (tra_100 k c)) = n746359 S.wei_121 (tra_100 k c) :=
      sup_107 S.wei_121 (tra_100 k c) 2
    have hM : max (S.wei_121 (exi_116 (tra_100 k c) 0)) (S.wei_121 (exi_116 (tra_100 k c) 1)) =
        n746359 S.wei_121 (tra_100 k c) := by
      show max (S.wei_121 (tra_100 k c 2)) (S.wei_121 (tra_100 k c 3)) = _
      rw [h_loc_7680 2, h_loc_7680 3, max_self]
    unfold e721402
    rw [hA, hM, div_self h_ne_zero_1225]
  have h_loc_2667 : o097893 S.wei_121 (tra_100 k c) = o097893 S.wei_121 c := by
    unfold o097893; rw [loc_101 S.wei_121 c heq k, h_loc_12761]
  have computability_principle_3 : measure_regular_on D S.wei_121 S.δ0 (tra_100 k c) := by
    unfold measure_regular_on
    rw [if_neg h_loc_19195]
    refine ⟨h_loc_11229, h_loc_2667 ▸ hnb, ?_, ?_⟩
    · rw [sec_101, h_loc_3246]; exact hnn
    · rw [h_lt_1301, h_loc_3246]; exact hjm
  have posb : p531163 D S.wei_121 (tra_100 k c) = p531163 D S.wei_121 c := by
    unfold p531163; rw [h_loc_3246, h_loc_2667, emb, hem]
  have qua_113 := gen_102 c hs k
  have h_loc_3918 : S.wei_121 8 * f670928 D S.wei_121 (tra_100 k c) *
      max (S.wei_121 8 * f670928 D S.wei_121 (tra_100 k c)) (S.wei_121 2 * wei_130 D S.wei_121 S.δ0 (tra_100 k c)) ≤
      S.wei_121 2 * X := by
    rw [h_loc_3246, h_lt_1301]
    calc S.wei_121 8 * f670928 D S.wei_121 c * max (S.wei_121 8 * f670928 D S.wei_121 c) (S.wei_121 2 * wei_130 D S.wei_121 S.δ0 c)
        ≤ S.wei_121 8 * f670928 D S.wei_121 c * (S.wei_121 2 * f670928 D S.wei_121 c) :=
          mul_le_mul' le_rfl (max_le (mul_le_mul' h_le_1548 le_rfl) (mul_le_mul' le_rfl hjm.le))
      _ = S.wei_121 8 * (S.wei_121 2 * f670928 D S.wei_121 c ^ 2) := by rw [sq]; ac_rfl
      _ ≤ S.wei_121 2 * X := mul_le_mul' h_le_1548 h_loc_11287
  obtain ⟨isa_101, coordinate_transform, h_loc_4777⟩ := dir_120 S d (tra_100 k c) (S.wei_121 2 * X) h_loc_3918
  have h_le_8387 : max (p531163 D S.wei_121 (tra_100 k c)) ((S.wei_121 2 * f670928 D S.wei_121 (tra_100 k c) ^ 2) ^ 2) ≤
      X ^ 2 := by
    rw [posb, h_loc_3246]; exact max_le h_lt_64 hle_126.le
  have transform_complex_function : n746359 S.wei_121 (tra_100 k c) *
      S.wei_121 (gro_100 D S.δ0 (tra_100 k c) - dis_108 D S.δ0 (tra_100 k c)) ≤ S.wei_121 2 * X := by
    refine le_of_sq_le_sq_gamma _ _ ((gen_101 hR D S.wei_121 S.δ0 h2 S.mul_vec_projection _ qua_113 computability_principle_3 h_loc_19195).trans ?_)
    rw [mul_pow (S.wei_121 2) X]; exact mul_le_mul' le_rfl h_le_8387
  have polynomial_atlas_data : n746359 S.wei_121 (tra_100 k c) * S.wei_121 (gro_100 D S.δ0 (tra_100 k c) -
      dis_108 D S.δ0 ![tra_100 k c 0, tra_100 k c 2, tra_100 k c 1, tra_100 k c 3]) ≤ S.wei_121 2 * X := by
    refine le_of_sq_le_sq_gamma _ _ ((gen_103 hR D S.wei_121 S.δ0 h2 S.mul_vec_projection _ qua_113 computability_principle_3 h_loc_19195).trans ?_)
    rw [mul_pow (S.wei_121 2) X]; exact mul_le_mul' le_rfl h_le_8387
  exact bas_103 S d (tra_100 k c) qua_113.eq (S.wei_121 2 * X) (fun h => Or.inl (isa_101 h))
    (fun h => Or.inl (coordinate_transform h)) (fun h _ => Or.inl (h_loc_4777 h)) (fun _ _ => transform_complex_function) (fun _ _ _ => polynomial_atlas_data)
    (fun h => absurd (h_loc_7680 0) h.ne)

theorem sql_100 {M X : Γ} (h : M ^ 4 ≤ X ^ 2) : M ^ 2 ≤ X := by
  refine le_of_pow_le_pow_left₀ two_ne_zero zero_le ?_
  rw [← pow_mul]
  exact h

theorem tra_125 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {c : Fin 4 → F} (hs : Com_101 D c) (k : Fin 4) :
    (tra_100 k c 0 ^ 8 + tra_100 k c 3 ^ 8 = tra_100 k c 1 ^ 8 + tra_100 k c 2 ^ 8) ∧
      ∀ j, tra_100 k c j ≠ 0 := by
  have e := hs.eq
  have n := hs.ne
  refine ⟨?_, fun j => ?_⟩
  · fin_cases k <;> simp [tra_100, exi_116] <;>
    first | linear_combination e | linear_combination (-1 : F) * e
  · fin_cases k <;> fin_cases j <;> simp [tra_100, exi_116, n]

theorem gen_107 (hR : Bou_100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) (c : Fin 4 → F)
    (hs : Com_101 D c) (X : Γ) (hX : max (f670928 D S.wei_121 c) (wei_130 D S.wei_121 S.δ0 c) ^ 4 ≤ X ^ 2) (k : Fin 4) :
    eta_100 (max (val_173 D (S.w d) (S.δ d) (tra_100 k c)) (S.wei_121 2 * X)) =
      eta_100 (max (val_173 D S.wei_121 S.δ0 (tra_100 k c)) (S.wei_121 2 * X)) := by
  obtain ⟨heq, eva_108⟩ := tra_125 hs k
  set c' := tra_100 k c with hc'
  have hM := sql_100 hX
  obtain ⟨hnA, hep, hjm⟩ := (tra_102 D S.wei_121 S.δ0 c).1 k
  obtain ⟨-, h_arg_14832, sep, h_arg_12456, h_arg_13850⟩ := tra_102 D S.wei_121 S.δ0 c'
  rw [← hc'] at hnA hep hjm
  have h21 : S.wei_121 2 ≤ 1 := by
    have := S.small
    rw [Nat.cast_ofNat] at this
    exact this.le
  have h_le_1548 : S.wei_121 8 ≤ S.wei_121 2 := by
    have differential_control_of_integrality : (8 : F) = 2 * (2 * 2) := by norm_num
    rw [differential_control_of_integrality, map_mul, map_mul]
    exact mul_le_of_le_one_right' (mul_le_one' h21 h21)
  have eval2_smul_of_is_homogeneous : S.wei_121 2 < 1 := by
    have := S.small
    rwa [Nat.cast_ofNat] at this
  set M := max (f670928 D S.wei_121 c) (wei_130 D S.wei_121 S.δ0 c) with h_arg_5284
  have hbound : ∀ y : Γ, y ≤ S.wei_121 2 * max (f670928 D S.wei_121 c') (wei_130 D S.wei_121 S.δ0 c') ^ 2 →
      y ≤ S.wei_121 2 * X := by
    intro y hy
    rw [hep, hjm] at hy
    exact hy.trans (mul_le_mul_right hM _)
  have hC : S.wei_121 8 * f670928 D S.wei_121 c' * max (S.wei_121 8 * f670928 D S.wei_121 c') (S.wei_121 2 * wei_130 D S.wei_121 S.δ0 c') ≤
      S.wei_121 2 * X := by
    rw [hep, hjm]
    have a1 : S.wei_121 8 * f670928 D S.wei_121 c ≤ M :=
      (mul_le_of_le_one_left' (h_le_1548.trans h21)).trans (le_max_left _ _)
    have a2 : max (S.wei_121 8 * f670928 D S.wei_121 c) (S.wei_121 2 * wei_130 D S.wei_121 S.δ0 c) ≤ S.wei_121 2 * M :=
      max_le ((mul_le_mul_left h_le_1548 _).trans (mul_le_mul_right (le_max_left _ _) _))
        (mul_le_mul_right (le_max_right _ _) _)
    calc S.wei_121 8 * f670928 D S.wei_121 c * max (S.wei_121 8 * f670928 D S.wei_121 c) (S.wei_121 2 * wei_130 D S.wei_121 S.δ0 c)
        ≤ M * (S.wei_121 2 * M) := mul_le_mul' a1 a2
      _ = S.wei_121 2 * M ^ 2 := by rw [sq]; exact mul_left_comm _ _ _
      _ ≤ S.wei_121 2 * X := mul_le_mul_right hM _
  obtain ⟨isa_101, coordinate_transform, h_loc_4777⟩ := dir_120 S d c' _ hC
  have heq' : c' 0 ^ 8 + c' 3 ^ 8 = c' 2 ^ 8 + c' 1 ^ 8 := by rw [heq]; ring
  refine bas_103 S d c' heq _ (fun h => Or.inl (isa_101 h)) (fun h => Or.inl (coordinate_transform h))
    (fun h _ => Or.inl (h_loc_4777 h)) ?_ ?_ ?_
  · intro h0 h2
    exact hbound _ (eig_109 hR D S.wei_121 S.δ0 eval2_smul_of_is_homogeneous S.mul_vec_projection c' heq eva_108 h0 h2)
  · intro h0 h1 _
    have := eig_109 hR D S.wei_121 S.δ0 eval2_smul_of_is_homogeneous S.mul_vec_projection ![c' 0, c' 2, c' 1, c' 3]
      (by simpa using heq') (fun j => by fin_cases j <;> simp [eva_108])
      (by simpa [h_arg_14832] using h0) (by simpa [h_arg_14832] using h1)
    rw [h_arg_14832, sep, h_arg_12456, h_arg_13850] at this
    exact hbound _ this
  · intro h0 h1 h2 _
    exact hbound _ (wei_105 hR D S.wei_121 S.δ0 eval2_smul_of_is_homogeneous S.mul_vec_projection c' heq eva_108 h0 h1 h2)

theorem eqo_105 {x : Γ} (h : x ^ 8 = 1) : x = 1 := by
  rcases lt_trichotomy x 1 with hl | hl | hg
  · exact absurd h (pow_lt_one₀ zero_le hl (by norm_num)).ne
  · exact hl
  · exact absurd h (one_lt_pow₀ hg (by norm_num)).ne'

theorem leo_105 {x y : Γ} (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra hc
  exact (not_lt.mpr h) (pow_lt_pow_left₀ (not_le.mp hc) zero_le (by norm_num))

theorem lto_104 {x y : Γ} (h : x ^ 2 < y ^ 2) : x < y := by
  by_contra hc
  exact (not_le.mpr h) (pow_le_pow_left₀ zero_le (not_lt.mp hc) 2)

theorem rei_100 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a b u : Fin 4 → F) (σ : Fin 4 → Fin 4) (hσ : ∀ i, ∃ j, σ j = i)
    (hu : ∀ i, w (u i) = 1) (hD : ∀ i, D (u i) = 0) (hb : ∀ i, b i = u i * a (σ i)) :
    f670928 D w b = f670928 D w a := by
  have mat_106 : ∀ i j, w (exi_101 D b i j) = w (exi_101 D a (σ i) (σ j)) := by
    intro i j
    have e : exi_101 D b i j = u i * u j * exi_101 D a (σ i) (σ j) := by
      simp only [exi_101, hb, Derivation.leibniz, hD, smul_eq_mul, mul_zero, add_zero]
      ring
    rw [e, map_mul, map_mul, hu, hu, one_mul, one_mul]
  have wed_100 : ∀ i, w (b i) = w (a (σ i)) := by
    intro i
    rw [hb, map_mul, hu, one_mul]
  have hn : n746359 w b = n746359 w a := by
    unfold n746359
    apply le_antisymm
    · exact Finset.sup_le fun i _ => (wed_100 i).le.trans
        (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _))
    · refine Finset.sup_le fun i _ => ?_
      obtain ⟨j, rfl⟩ := hσ i
      exact (wed_100 j).symm.le.trans (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ _))
  have hs : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2)) =
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D a q.1 q.2) := by
    apply le_antisymm
    · exact Finset.sup_le fun q _ => (mat_106 q.1 q.2).le.trans
        (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D a q.1 q.2))
          (Finset.mem_univ (σ q.1, σ q.2)))
    · refine Finset.sup_le fun q _ => ?_
      obtain ⟨i, hi⟩ := hσ q.1
      obtain ⟨j, hj⟩ := hσ q.2
      have := mat_106 i j
      rw [hi, hj] at this
      exact this.symm.le.trans (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2))
        (Finset.mem_univ (i, j)))
  unfold f670928
  rw [hn, hs]

theorem wro_102 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hw : w ζ = 1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : f670928 D w (exi_103 a ζ q) = f670928 D w a := by
  have u1 : ∀ i : Fin 4, w ((fun _ : Fin 4 => (1 : F)) i) = 1 := fun _ => map_one w
  have d1 : ∀ i : Fin 4, D ((fun _ : Fin 4 => (1 : F)) i) = 0 :=
    fun _ => D.map_one_eq_zero
  have mem_subfield_of_algebraic_sequence : ∀ i, w (![1, ζ, 1, ζ] i) = 1 := by
    intro i; fin_cases i <;> simp [hw]
  have d2 : ∀ i, D (![1, ζ, 1, ζ] i) = 0 := by
    intro i; fin_cases i <;> simp [hD]
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact rei_100 D w a _ _ ![0, 1, 2, 3] (by decide) u1 d1
      (by intro i; fin_cases i <;> simp [exi_103, max_101, pro_100])
  · exact rei_100 D w a _ _ ![2, 3, 0, 1] (by decide) u1 d1
      (by intro i; fin_cases i <;> simp [exi_103, max_101, pro_100, exi_116])
  · exact rei_100 D w a _ _ ![0, 2, 1, 3] (by decide) u1 d1
      (by intro i; fin_cases i <;> simp [exi_103, max_101, pro_100])
  · exact rei_100 D w a _ _ ![1, 3, 0, 2] (by decide) u1 d1
      (by intro i; fin_cases i <;> simp [exi_103, max_101, pro_100, exi_116])
  · exact rei_100 D w a _ _ ![0, 3, 2, 1] (by decide) mem_subfield_of_algebraic_sequence d2
      (by intro i; fin_cases i <;> simp [exi_103, max_101, pro_100])
  · exact rei_100 D w a _ _ ![2, 1, 0, 3] (by decide) mem_subfield_of_algebraic_sequence d2
      (by intro i; fin_cases i <;> simp [exi_103, max_101, pro_100, exi_116])

theorem scaled_power_bounds (t E m X e p : Γ) (ht : t ≤ 1) (h1 : t * E ^ 2 ≤ X)
    (h2 : t * (E * m) ≤ X) (he : e ≤ 1) (hp : e * p ≤ E) :
    t ^ 6 * E ^ 2 ≤ t * X ∧ t ^ 4 * E * m ≤ t * X ∧ t ^ 8 * E ^ 4 ≤ (t * X) ^ 2 ∧
      t ^ 8 * e ^ 7 * p * E ^ 3 ≤ (t * X) ^ 2 := by
  have first_factor_relation_of_product : ∀ n : ℕ, t ^ n ≤ 1 := fun n => pow_le_one₀ zero_le ht
  have en : e ^ 6 ≤ 1 := pow_le_one₀ zero_le he
  have lift_compatibility_of_intertwining : t ^ 8 * E ^ 4 ≤ (t * X) ^ 2 := by
    calc t ^ 8 * E ^ 4 = t ^ 2 * (t ^ 4 * (t * E ^ 2) ^ 2) := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm]
      _ ≤ t ^ 2 * (1 * X ^ 2) :=
          mul_le_mul' le_rfl (mul_le_mul' (first_factor_relation_of_product 4) (pow_le_pow_left₀ zero_le h1 2))
      _ = (t * X) ^ 2 := by rw [one_mul, mul_pow]
  refine ⟨?_, ?_, lift_compatibility_of_intertwining, ?_⟩
  · calc t ^ 6 * E ^ 2 = t * (t ^ 4 * (t * E ^ 2)) := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm]
      _ ≤ t * (1 * X) := mul_le_mul' le_rfl (mul_le_mul' (first_factor_relation_of_product 4) h1)
      _ = t * X := by rw [one_mul]
  · calc t ^ 4 * E * m = t * (t ^ 2 * (t * (E * m))) := by
          simp only [pow_succ, pow_zero, mul_assoc, mul_comm, mul_left_comm]
      _ ≤ t * (1 * X) := mul_le_mul' le_rfl (mul_le_mul' (first_factor_relation_of_product 2) h2)
      _ = t * X := by rw [one_mul]
  · have h_loc_14860 : e ^ 7 * p ≤ E := by
      calc e ^ 7 * p = e ^ 6 * (e * p) := by rw [pow_succ, mul_assoc]
        _ ≤ 1 * E := mul_le_mul' en hp
        _ = E := one_mul E
    calc t ^ 8 * e ^ 7 * p * E ^ 3 = t ^ 8 * (e ^ 7 * p) * E ^ 3 := by rw [mul_assoc (t ^ 8)]
      _ ≤ t ^ 8 * E * E ^ 3 := mul_le_mul' (mul_le_mul' le_rfl h_loc_14860) le_rfl
      _ = t ^ 8 * E ^ 4 := by rw [mul_assoc, ← pow_succ']
      _ ≤ (t * X) ^ 2 := lift_compatibility_of_intertwining

theorem par_100 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a)
    (hX : valuation_parameter_1 D S.wei_121 S.δ0 a (algebraMap K F z) ≤ X ^ 2) (q : Fin 3 × Bool)
    (he : e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1)
    (hq : (measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q) ∧
        valuation_parameter_1 D S.wei_121 S.δ0 a (algebraMap K F z) = distinguished_value_1 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q) ∧
        ¬ Wro_100 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q)) ∨
      ¬ ∃ q', measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q')) :
    S.wei_121 64 * max (exists_factorial_unit_bound D S.wei_121 (exi_103 a (algebraMap K F z) q))
        (e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) * f670928 D S.wei_121 (exi_103 a (algebraMap K F z) q)) ^ 2 ≤
      S.wei_121 2 * X ∧
    S.wei_121 16 * max (exists_factorial_unit_bound D S.wei_121 (exi_103 a (algebraMap K F z) q))
        (e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) * f670928 D S.wei_121 (exi_103 a (algebraMap K F z) q)) *
        exi_136 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q) 2 ≤ S.wei_121 2 * X ∧
    S.wei_121 256 * max (exists_factorial_unit_bound D S.wei_121 (exi_103 a (algebraMap K F z) q))
        (e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) * f670928 D S.wei_121 (exi_103 a (algebraMap K F z) q)) ^ 4 ≤
      (S.wei_121 2 * X) ^ 2 ∧
    S.wei_121 256 * e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) ^ 7 * f670928 D S.wei_121 (exi_103 a (algebraMap K F z) q) *
        max (exists_factorial_unit_bound D S.wei_121 (exi_103 a (algebraMap K F z) q))
          (e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) * f670928 D S.wei_121 (exi_103 a (algebraMap K F z) q)) ^ 3 ≤
      (S.wei_121 2 * X) ^ 2 := by
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hw1 : S.wei_121 (algebraMap K F z) = 1 :=
    eqo_105 (by rw [← map_pow, hζ, Valuation.map_neg, map_one])
  have hep := wro_102 D S.wei_121 a (algebraMap K F z) hw1 (D.map_algebraMap z) q
  have ht : S.wei_121 2 ≤ 1 := by
    have := S.small
    rw [Nat.cast_ofNat] at this
    exact this.le
  have h_le_83 : S.wei_121 64 = S.wei_121 2 ^ 6 := by rw [← map_pow]; norm_num
  have h_lt_382 : S.wei_121 16 = S.wei_121 2 ^ 4 := by rw [← map_pow]; norm_num
  have h_loc_22911 : S.wei_121 256 = S.wei_121 2 ^ 8 := by rw [← map_pow]; norm_num
  set b := exi_103 a (algebraMap K F z) q with h_arg_12842
  have hpe : exists_factorial_unit_bound D S.wei_121 b ≤ f670928 D S.wei_121 b := by
    unfold exists_factorial_unit_bound f670928
    simp only [div_eq_mul_inv]
    exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D b q.1 q.2))
      (Finset.mem_univ (0, 1))) le_rfl
  have core : S.wei_121 2 * max (exists_factorial_unit_bound D S.wei_121 b) (e721402 S.wei_121 b * f670928 D S.wei_121 b) ^ 2 ≤ X ∧
      S.wei_121 2 * (max (exists_factorial_unit_bound D S.wei_121 b) (e721402 S.wei_121 b * f670928 D S.wei_121 b) * exi_136 D S.wei_121 S.δ0 b 2) ≤ X := by
    rcases hq with ⟨hr, hxi, hnd⟩ | hno
    · unfold measure_regular_on at hr
      rw [if_pos he] at hr
      have hE : max (exists_factorial_unit_bound D S.wei_121 b) (e721402 S.wei_121 b * f670928 D S.wei_121 b) = e721402 S.wei_121 b * f670928 D S.wei_121 b :=
        max_eq_right hr.1.le
      unfold Wro_100 at hnd
      have hlt : S.wei_121 2 * (e721402 S.wei_121 b * f670928 D S.wei_121 b) ^ 2 < X :=
        lto_104 ((not_le.mp hnd).trans_le (by rw [← hxi]; exact hX))
      rw [hE]
      refine ⟨hlt.le, le_trans ?_ hlt.le⟩
      rw [sq]
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hr.2.le)
    · have eva_108 : ∃ q', e721402 S.wei_121 (exi_103 a (algebraMap K F z) q') < 1 := ⟨q, he⟩
      unfold valuation_parameter_1 at hX
      rw [dif_neg hno, dif_pos eva_108] at hX
      have hc : eva_108.choose = q := twi_103 S.wei_121 a _ hζ hs _ _ eva_108.choose_spec he
      rw [hc] at hX
      change max (exists_factorial_unit_bound D S.wei_121 b * f670928 D S.wei_121 a) (exi_136 D S.wei_121 S.δ0 b 2 ^ 2) ^ 2 ≤ X ^ 2 at hX
      have hM := leo_105 hX
      rw [← hep] at hM
      have hnr : ¬ measure_regular_on D S.wei_121 S.δ0 b := fun h => hno ⟨q, h⟩
      unfold measure_regular_on at hnr
      rw [if_pos he] at hnr
      have hsq : max (exists_factorial_unit_bound D S.wei_121 b) (e721402 S.wei_121 b * f670928 D S.wei_121 b) ^ 2 ≤ X := by
        rcases le_or_gt (e721402 S.wei_121 b * f670928 D S.wei_121 b) (exists_factorial_unit_bound D S.wei_121 b) with h | h
        · rw [max_eq_left h, sq]
          exact (mul_le_mul' le_rfl hpe).trans ((le_max_left _ _).trans hM)
        · have hm : e721402 S.wei_121 b * f670928 D S.wei_121 b ≤ exi_136 D S.wei_121 S.δ0 b 2 :=
            not_lt.mp fun h' => hnr ⟨h, h'⟩
          rw [max_eq_right h.le]
          exact (pow_le_pow_left₀ zero_le hm 2).trans ((le_max_right _ _).trans hM)
      have hmn : exi_136 D S.wei_121 S.δ0 b 2 ^ 2 ≤ X := (le_max_right _ _).trans hM
      refine ⟨(mul_le_mul' ht le_rfl).trans ((one_mul _).le.trans hsq), ?_⟩
      refine (mul_le_mul' ht le_rfl).trans ((one_mul _).le.trans ?_)
      rcases le_total (max (exists_factorial_unit_bound D S.wei_121 b) (e721402 S.wei_121 b * f670928 D S.wei_121 b)) (exi_136 D S.wei_121 S.δ0 b 2)
        with h | h
      · exact (mul_le_mul' h le_rfl).trans ((sq _).symm.le.trans hmn)
      · exact (mul_le_mul' le_rfl h).trans ((sq _).symm.le.trans hsq)
  rw [h_le_83, h_lt_382, h_loc_22911]
  exact scaled_power_bounds _ _ _ _ _ _ ht core.1 core.2 he.le (le_max_right _ _)

end ValuationExtensions_1


theorem dir_124 (hR : Bou_100) (hC : Choice) (hT : pol_101) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationData 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a)
    (hB : derivation_scalar_integrality S a (algebraMap K F z) X) (d : S.Dir) (q : Fin 3 × Bool)
    (hq : (∃ s, measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (q.1, s))) ∨
      ((¬ ∃ q', measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q')) ∧
        (e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1 ∨
          (q = (0, false) ∧ ∀ q', ¬ e721402 S.wei_121 (exi_103 a (algebraMap K F z) q') < 1))))
    (hnd : ∀ q', measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q') →
      ¬ Wro_100 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q')) :
    eta_100 (max (dis_105 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q)) (S.wei_121 2 * X)) =
      eta_100 (max (dis_105 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q)) (S.wei_121 2 * X)) := by
  obtain ⟨i, t⟩ := q
  dsimp only at hq
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : S.wei_121 2 < 1 := S.small
  have analytic_geometry := hC K F D S.wei_121 S.δ0 a (algebraMap K F z) h2 S.mul_vec_projection hζ hs
  have hx0 : S.wei_121 2 * X ≠ 0 := mul_ne_zero ((S.wei_121.ne_zero_iff).mpr two_ne_zero) hB.1
  have key : ∀ c : Fin 4 → F, (∀ k, eta_100 (max (val_173 D (S.w d) (S.δ d) (tra_100 k c)) (S.wei_121 2 * X)) =
      eta_100 (max (val_173 D S.wei_121 S.δ0 (tra_100 k c)) (S.wei_121 2 * X))) →
      eta_100 (max (dis_105 D (S.w d) (S.δ d) c) (S.wei_121 2 * X)) =
        eta_100 (max (dis_105 D S.wei_121 S.δ0 c) (S.wei_121 2 * X)) :=
    fun c h => log_117 D _ _ _ _ c hx0 h
  have split : ∀ k : Fin 4, (k = 0 ∨ k = 2) ∨ (k = 1 ∨ k = 3) := by
    intro k; fin_cases k <;> simp
  have h_loc_9434 : ∀ q' : Fin 3 × Bool, e721402 S.wei_121 (exi_103 a (algebraMap K F z) q') < 1 →
      ((measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q') ∧
        valuation_parameter_1 D S.wei_121 S.δ0 a (algebraMap K F z) = distinguished_value_1 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q') ∧
        ¬ Wro_100 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q')) ∨
      ¬ ∃ q'', measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q'')) →
      eta_100 (max (dis_105 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q')) (S.wei_121 2 * X)) =
        eta_100 (max (dis_105 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q')) (S.wei_121 2 * X)) := by
    intro q' he hc
    obtain ⟨l1, exists_square_decomposition_of_quartic, exi_119, exists_affine_fourth_power_repr⟩ := ValuationExtensions_1.par_100 S a z X hz hs hB.2.2.1 q' he hc
    have aev_102 := (analytic_geometry q').1
    refine key _ fun k => ?_
    rcases split k with hk | hk
    · exact ValuationExtensions_1.dir_133 S d _ aev_102 he _ l1 exists_square_decomposition_of_quartic k hk
    · exact ValuationExtensions_1.dir_136 S d _ aev_102 he _ l1 exi_119 exists_affine_fourth_power_repr k hk
  rcases hq with ⟨s, hr⟩ | ⟨hno, he | ⟨tan_101, h_le_5983⟩⟩
  · have hG : ∀ (w : Valuation F Γ) (δ : F → F), dis_105 D w δ (exi_103 a (algebraMap K F z) (i, t)) =
        dis_105 D w δ (exi_103 a (algebraMap K F z) (i, s)) := fun w δ => by
      rw [dis_107 D w δ a _ i t, dis_107 D w δ a _ i s]
    rw [hG, hG]
    have hxz := ((analytic_geometry (i, s)).2 hr).1
    have h_loc_135 := hnd (i, s) hr
    by_cases he : e721402 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) < 1
    · exact h_loc_9434 (i, s) he (Or.inl ⟨hr, hxz, h_loc_135⟩)
    · have hz2 : distinguished_value_1 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (i, s)) ≤ X ^ 2 := by
        rw [← hxz]; exact hB.2.2.1
      exact key _ fun k => ValuationExtensions_1.reg_100 hR S d _ (analytic_geometry (i, s)).1 hr he h_loc_135 X hz2 k
  · exact h_loc_9434 (i, t) he (Or.inr hno)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ tan_101
    rw [twi_106]
    have hx : valuation_parameter_1 D S.wei_121 S.δ0 a (algebraMap K F z) =
        max (f670928 D S.wei_121 a) (wei_130 D S.wei_121 S.δ0 a) ^ 4 := by
      unfold valuation_parameter_1
      rw [dif_neg hno, dif_neg (fun ⟨q', h⟩ => h_le_5983 q' h)]
    have h_loc_7209 : max (f670928 D S.wei_121 a) (wei_130 D S.wei_121 S.δ0 a) ^ 4 ≤ X ^ 2 := by
      rw [← hx]; exact hB.2.2.1
    exact key _ fun k => ValuationExtensions_1.gen_107 hR S d a hs X h_loc_7209 k

theorem uni_106 {ι : Type*} [Fintype ι] (e : ι ≃ ι) (f : ι → Γ) :
    (Finset.univ.sup fun i => f (e i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (e i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun j => f (e j)) (Finset.mem_univ (e.symm i))
    simpa using h

def pair_permutation : Equiv.Perm (Fin 4) := ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩

theorem swa_103 {F : Type} (b : Fin 4 → F) :
    exi_116 b = fun i => b (pair_permutation i) := by
  funext i; fin_cases i <;> rfl

theorem swa_104 {F : Type} (b : Fin 4 → F) : exi_116 (exi_116 b) = b := by
  funext i; fin_cases i <;> rfl

theorem fou_109 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    n746359 w (exi_116 b) = n746359 w b := by
  rw [swa_103]
  exact uni_106 pair_permutation (fun i => w (b i))

theorem pai_105 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    f670928 D w (exi_116 b) = f670928 D w b := by
  unfold f670928
  rw [fou_109, swa_103]
  congr 1
  exact uni_106 (Equiv.prodCongr pair_permutation pair_permutation)
    (fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2))

theorem pai_111 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (s : Bool) :
    f670928 D w (max_101 s b) = f670928 D w b := by
  cases s
  · simp [max_101]
  · simpa [max_101] using pai_105 D w b

theorem pai_102 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (i : Fin 3) (t t' : Bool) :
    f670928 D w (exi_103 a ζ (i, t)) = f670928 D w (exi_103 a ζ (i, t')) :=
  (pai_111 D w (pro_100 ζ i a) t).trans (pai_111 D w (pro_100 ζ i a) t').symm

theorem twi_109 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (i : Fin 3)
    (t t' : Bool) (h : t ≠ t') : exi_103 a ζ (i, t') = exi_116 (exi_103 a ζ (i, t)) := by
  cases t <;> cases t' <;> simp_all [exi_103, max_101, swa_104]

theorem nor_105 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    e721402 w b ≤ 1 := by
  unfold e721402
  refine div_le_one_of_le₀ (max_le ?_ ?_) zero_le
  · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)
  · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1)

theorem max_121 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (h : b 0 ≠ 0) : n746359 w b ≠ 0 := by
  have h1 : w (b 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr h
  have h2 : w (b 0) ≤ n746359 w b := Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)
  exact fun e => h1 (le_antisymm (e ▸ h2) zero_le)

theorem qua_116 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (h : b 0 ≠ 0) : e721402 w b ≠ 0 := by
  unfold e721402
  refine div_ne_zero ?_ (max_121 w b h)
  have h1 : w (b 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr h
  exact fun e => h1 (le_antisymm (e ▸ le_max_left _ _) zero_le)

theorem inv_102 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (h : b 0 ≠ 0) (hp : exi_101 D b 0 1 ≠ 0) :
    f670928 D w b ≠ 0 := by
  unfold f670928
  refine div_ne_zero ?_ (pow_ne_zero 2 (max_121 w b h))
  have h1 : w (exi_101 D b 0 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr hp
  have h2 : w (exi_101 D b 0 1) ≤ Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2) :=
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2)) (Finset.mem_univ (0, 1))
  exact fun e => h1 (le_antisymm (e ▸ h2) zero_le)

theorem con_104 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : eta_100 x = eta_100 y) : con_103 x y :=
  ⟨iff_of_false hx hy, h⟩

theorem opp_100 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hs : Com_101 D a)
    (i : Fin 3) (t t' : Bool) (h_loc_16547 : t ≠ t') (h : measure_regular_on D w δ (exi_103 a ζ (i, t)))
    (h' : measure_regular_on D w δ (exi_103 a ζ (i, t'))) : e721402 w (exi_103 a ζ (i, t)) = 1 := by
  have fl : exi_103 a ζ (i, t') = exi_116 (exi_103 a ζ (i, t)) := twi_109 a ζ i t t' h_loc_16547
  by_cases hl : e721402 w (exi_103 a ζ (i, t)) < 1
  · exfalso
    by_cases hl' : e721402 w (exi_103 a ζ (i, t')) < 1
    · exact h_loc_16547 (congrArg Prod.snd (twi_103 w a ζ hζ hs (i, t) (i, t') hl hl'))
    · rw [measure_regular_on, if_neg hl', fl, swa_104] at h'
      rw [h'.1] at hl
      exact lt_irrefl 1 hl
  · rw [measure_regular_on, if_neg hl, ← fl] at h
    rw [measure_regular_on, if_neg (by rw [h.1]; exact lt_irrefl 1), fl, swa_104] at h'
    exact h'.1

theorem roo_104 (hC : Choice) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} (w : Valuation F Γ) (δ : F → F)
    (a : Fin 4 → F) (ζ : F) (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (hζ : ζ ^ 8 = -1)
    (hs : Com_101 D a) (i : Fin 3) (t : Bool) (h : measure_regular_on D w δ (exi_103 a ζ (i, t))) :
    (∃ q, measure_regular_on D w δ (exi_103 a ζ q) ∧ Wro_100 D w δ (exi_103 a ζ q)) ↔ Wro_100 D w δ (exi_103 a ζ (i, t)) := by
  have h_loc_13343 := hC K F D w δ a ζ h2 hap hζ hs
  constructor
  · rintro ⟨⟨i', t'⟩, hr, hd⟩
    have hi : i' = i := ((h_loc_13343 (i, t)).2 h).2.2 (i', t') hr
    rw [hi] at hr hd
    have hz : distinguished_value_1 D w δ (exi_103 a ζ (i, t')) = distinguished_value_1 D w δ (exi_103 a ζ (i, t)) :=
      ((h_loc_13343 (i, t')).2 hr).1.symm.trans ((h_loc_13343 (i, t)).2 h).1
    have hep : f670928 D w (exi_103 a ζ (i, t')) = f670928 D w (exi_103 a ζ (i, t)) := pai_102 D w a ζ i t' t
    have hem : e721402 w (exi_103 a ζ (i, t')) = e721402 w (exi_103 a ζ (i, t)) := by
      by_cases h_loc_16547 : t' = t
      · rw [h_loc_16547]
      · rw [opp_100 w δ a ζ hζ hs i t' t h_loc_16547 hr h,
          opp_100 w δ a ζ hζ hs i t t' (Ne.symm h_loc_16547) h hr]
    unfold Wro_100 at hd ⊢
    rwa [hz, hep, hem] at hd
  · exact fun hd => ⟨(i, t), h, hd⟩

theorem sum_108 {x y : Γ} (hx : sum_109 x = 0) (hy : sum_109 y = 0) : sum_109 (x * y) = 0 := by
  by_cases h1 : x = 0
  · rw [h1, zero_mul]; simp [sum_109]
  by_cases h2 : y = 0
  · rw [h2, mul_zero]; simp [sum_109]
  rw [mul_103 h1 h2, hx, hy, add_zero]

theorem coo_114 {x : Γ} (hx : sum_109 x = 0) : sum_109 x⁻¹ = 0 := by
  by_cases h1 : x = 0
  · rw [h1, inv_zero]; simp [sum_109]
  rw [sum_104 h1, hx, neg_zero]

theorem zer_100 {x y : Γ} (hx : sum_109 x = 0) (hy : sum_109 y = 0) : sum_109 (x / y) = 0 := by
  rw [div_eq_mul_inv]; exact sum_108 hx (coo_114 hy)

theorem sum_106 {x : Γ} (hx : sum_109 x = 0) (n : ℕ) : sum_109 (x ^ n) = 0 := by
  induction n with
  | zero =>
    have h1 : (1 : Γ) ≠ 0 := one_ne_zero
    have := mul_103 h1 h1
    rw [mul_one] at this
    rw [pow_zero]; linarith
  | succ n ih => rw [pow_succ]; exact sum_108 ih hx

theorem coo_110 {x y : Γ} (hx : sum_109 x = 0) (hy : sum_109 y = 0) : sum_109 (max x y) = 0 := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx

theorem sec_105 {ι : Type*} (s : Finset ι) {f : ι → Γ} (h : ∀ i ∈ s, sum_109 (f i) = 0) :
    sum_109 (s.sup f) = 0 := by
  induction s using Finset.cons_induction with
  | empty => simp [sum_109]
  | cons i s hi ih =>
    rw [Finset.sup_cons]
    exact coo_110 (h i (Finset.mem_cons_self i s))
      (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

theorem min_124 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (h : b 0 ≠ 0) (hp : exi_101 D b 0 1 ≠ 0) :
    o153732 D w b ≠ 0 := by
  unfold o153732
  refine div_ne_zero ?_ (pow_ne_zero 2 (max_121 w b h))
  have h1 : w (exi_101 D b 0 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr hp
  exact fun e => h1 (le_antisymm (e ▸ le_max_left _ _) zero_le)

theorem dir_121 {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (b : Fin 4 → F) (hb : Com_101 D b)
    (h : eta_100 (distinguished_value_1 D S.wei_121 S.δ0 b) = eta_100 ((S.wei_121 2 * (e721402 S.wei_121 b * f670928 D S.wei_121 b) ^ 2) ^ 2)) :
    distinguished_value_1 D S.wei_121 S.δ0 b = (S.wei_121 2 * (e721402 S.wei_121 b * f670928 D S.wei_121 b) ^ 2) ^ 2 := by
  have hw := S.sum_compl_eq_zero_1
  have hA : sum_109 (n746359 S.wei_121 b) = 0 := sec_105 _ fun i _ => hw _
  have hnn : sum_109 (o153732 D S.wei_121 b) = 0 :=
    zer_100 (coo_110 (hw _) (hw _)) (sum_106 hA 2)
  have hep : sum_109 (f670928 D S.wei_121 b) = 0 :=
    zer_100 (sec_105 _ fun i _ => hw _) (sum_106 hA 2)
  have hem : sum_109 (e721402 S.wei_121 b) = 0 := zer_100 (coo_110 (hw _) (hw _)) hA
  have hnb : sum_109 (o097893 S.wei_121 b) = 0 := zer_100 (hw _) (sum_106 hA 8)
  have hpos : sum_109 (p531163 D S.wei_121 b) = 0 :=
    zer_100 (sum_108 (sum_106 hep 4) (sum_106 hnb 2))
      (sum_108 (sum_106 hem 4)
        (coo_110 hnb (sum_108 (hw _) (sum_106 hem 8))))
  have hz : sum_109 (distinguished_value_1 D S.wei_121 S.δ0 b) = 0 := by
    unfold distinguished_value_1
    refine coo_110 (coo_110 (sum_106
      (sum_108 hnn hep) 2) hpos) ?_
    split_ifs
    · exact sum_106 (hw _) 2
    · simp [sum_109]
  have hr : sum_109 ((S.wei_121 2 * (e721402 S.wei_121 b * f670928 D S.wei_121 b) ^ 2) ^ 2) = 0 :=
    sum_106 (sum_108 (hw _) (sum_106
      (sum_108 hem hep) 2)) 2
  have hp : exi_101 D b 0 1 ≠ 0 := hb.mat_109 0 1 (by decide)
  have nz : distinguished_value_1 D S.wei_121 S.δ0 b ≠ 0 := by
    have h1 : (o153732 D S.wei_121 b * f670928 D S.wei_121 b) ^ 2 ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero (min_124 D _ b (hb.ne 0) hp)
        (inv_102 D _ b (hb.ne 0) hp))
    have h2 : (o153732 D S.wei_121 b * f670928 D S.wei_121 b) ^ 2 ≤ distinguished_value_1 D S.wei_121 S.δ0 b := by
      unfold distinguished_value_1; exact le_max_of_le_left (le_max_left _ _)
    exact fun e => h1 (le_antisymm (e ▸ h2) zero_le)
  have galois_valuation_estimate : (S.wei_121 2 * (e721402 S.wei_121 b * f670928 D S.wei_121 b) ^ 2) ^ 2 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero ((Valuation.ne_zero_iff _).mpr two_ne_zero)
      (pow_ne_zero _ (mul_ne_zero (qua_116 _ b (hb.ne 0))
        (inv_102 D _ b (hb.ne 0) hp))))
  exact eqo_102 nz galois_valuation_estimate h (hz.trans hr.symm)

def local_valuation_condition_19 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (d : S.Dir) (q : Fin 3 × Bool) (t0 : Bool), Bou_100 → Choice → pol_101 → z ^ 8 = -1 →
    Com_101 D a → derivation_scalar_integrality S a (algebraMap K F z) X →
    measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (q.1, t0)) →
    distinguished_value_1 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (q.1, t0)) =
      (S.wei_121 2 * (e721402 S.wei_121 (exi_103 a (algebraMap K F z) (q.1, t0)) *
        f670928 D S.wei_121 (exi_103 a (algebraMap K F z) (q.1, t0))) ^ 2) ^ 2 →
    measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q) →
    ¬ Wro_100 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q) →
    eta_100 (distinguished_value_1 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q)) =
      eta_100 ((S.w d 2 * (e721402 (S.w d) (exi_103 a (algebraMap K F z) q) *
        f670928 D (S.w d) (exi_103 a (algebraMap K F z) q)) ^ 2) ^ 2) →
    eta_100 (max (dis_105 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q)) (S.wei_121 2 * X)) =
      eta_100 (max (o153732 D (S.w d) (exi_103 a (algebraMap K F z) q) *
        f670928 D (S.w d) (exi_103 a (algebraMap K F z) q)) (S.wei_121 2 * X))

theorem twisted_directional_bound (h_loc_9143 : local_valuation_condition_19) (hR : Bou_100) (hC : Choice) (hT : pol_101)
    {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : Com_101 D a) (hB : derivation_scalar_integrality S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ∃ q, measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q))
    (h_loc_6512 : ¬ ((∃ q, measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q) ∧
        Wro_100 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q)) ↔
      (∃ q, measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q) ∧
        Wro_100 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q)))) :
    eta_100 (max (zpow_mul_mem_padic_int_iff D (S.w d) (S.δ d) a (algebraMap K F z)) (S.wei_121 2 * X)) =
      eta_100 (max (zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z)) (S.wei_121 2 * X)) := by
  set ζ := algebraMap K F z with h_arg_9354
  have hζ : ζ ^ 8 = -1 := by rw [h_arg_9354, ← map_pow, hz, map_neg, map_one]
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_loc_17252 : S.w d 2 < 1 := by rw [dir_112 S d]; exact S.small
  have analytic_geometry := hC K F D S.wei_121 S.δ0 a ζ S.small S.mul_vec_projection hζ hs
  have h_loc_18780 := hC K F D (S.w d) (S.δ d) a ζ h_loc_17252 (S.ap d) hζ hs
  have adj_101 := hT K F D S a z X hz hs
  obtain ⟨⟨i0, t0⟩, tan_101⟩ := h0
  obtain ⟨s1, hs1⟩ := (adj_101.2 d).2.2 i0 ⟨t0, tan_101⟩
  have e0 := ((analytic_geometry (i0, t0)).2 tan_101).2.1
  have exists_valuation_witnesses := ((h_loc_18780 (i0, s1)).2 hs1).2.1
  have x0 := ((analytic_geometry (i0, t0)).2 tan_101).1
  have variable_dvd_sub_constant_1 := ((h_loc_18780 (i0, s1)).2 hs1).1
  rw [roo_104 hC S.wei_121 S.δ0 a ζ S.small S.mul_vec_projection hζ hs i0 t0 tan_101,
    roo_104 hC (S.w d) (S.δ d) a ζ h_loc_17252 (S.ap d) hζ hs i0 s1 hs1] at h_loc_6512
  unfold Wro_100 at h_loc_6512
  have hne_108 : Com_101 D (exi_103 a ζ (i0, t0)) := (analytic_geometry (i0, t0)).1
  have h_loc_9303 : Com_101 D (exi_103 a ζ (i0, s1)) := (h_loc_18780 (i0, s1)).1
  have h_loc_24168 : eta_100 (distinguished_value_1 D (S.w d) (S.δ d) (exi_103 a ζ (i0, s1))) =
      eta_100 (distinguished_value_1 D S.wei_121 S.δ0 (exi_103 a ζ (i0, t0))) := by
    rw [← x0, ← variable_dvd_sub_constant_1]; exact (adj_101.2 d).2.1
  have h_ne_zero_253 : distinguished_value_1 D S.wei_121 S.δ0 (exi_103 a ζ (i0, t0)) ≠ 0 := x0 ▸ adj_101.1
  have h_ne_zero_281 : distinguished_value_1 D (S.w d) (S.δ d) (exi_103 a ζ (i0, s1)) ≠ 0 := variable_dvd_sub_constant_1 ▸ (adj_101.2 d).1
  have sZ := con_104 h_ne_zero_281 h_ne_zero_253 h_loc_24168
  have lem : eta_100 (e721402 (S.w d) (exi_103 a ζ (i0, s1))) = eta_100 (e721402 S.wei_121 (exi_103 a ζ (i0, t0))) := by
    by_cases hst : s1 = t0
    · rw [hst]; exact (quadratic_values_congruent_up_to_unit (dir_106 S d) _).2
    · have lie_filtration_coordinate : exi_103 a ζ (i0, s1) = exi_116 (exi_103 a ζ (i0, t0)) :=
        twi_109 a ζ i0 t0 s1 (Ne.symm hst)
      have exists_common_number_field_1 : exi_103 a ζ (i0, t0) = exi_116 (exi_103 a ζ (i0, s1)) :=
        twi_109 a ζ i0 s1 t0 hst
      have key : e721402 S.wei_121 (exi_103 a ζ (i0, t0)) = 1 ∧ e721402 S.wei_121 (exi_103 a ζ (i0, s1)) = 1 := by
        by_cases hl : e721402 S.wei_121 (exi_103 a ζ (i0, t0)) < 1
        · exfalso
          have h_diff_61 := dir_125 S d _ hl
          by_cases hl' : e721402 (S.w d) (exi_103 a ζ (i0, s1)) < 1
          · exact hst (congrArg Prod.snd (twi_103 (S.w d) a ζ hζ hs (i0, s1) (i0, t0) hl' h_diff_61))
          · have r := hs1
            rw [measure_regular_on, if_neg hl', ← exists_common_number_field_1] at r
            rw [r.1] at h_diff_61
            exact lt_irrefl 1 h_diff_61
        · have r := tan_101
          rw [measure_regular_on, if_neg hl, ← lie_filtration_coordinate] at r
          exact ⟨le_antisymm (nor_105 _ _) (not_lt.mp hl), r.1⟩
      rw [(quadratic_values_congruent_up_to_unit (dir_106 S d) _).2, key.1, key.2]
  have pow_le_pow_of_two_le : eta_100 (f670928 D (S.w d) (exi_103 a ζ (i0, s1))) = eta_100 (f670928 D S.wei_121 (exi_103 a ζ (i0, t0))) := by
    rw [(invariant_congruent_up_to_unit D (dir_106 S d) _).2, pai_102 D S.wei_121 a ζ i0 s1 t0]
  have matrix_regularity_of_small_parameter := qua_116 S.wei_121 _ (hne_108.ne 0)
  have h_loc_19555 := qua_116 (S.w d) _ (h_loc_9303.ne 0)
  have h_loc_23542 := inv_102 D S.wei_121 _ (hne_108.ne 0) (hne_108.mat_109 0 1 (by decide))
  have h_loc_6427 := inv_102 D (S.w d) _ (h_loc_9303.ne 0) (h_loc_9303.mat_109 0 1 (by decide))
  have h_loc_23893 : S.wei_121 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have s2 : con_103 (S.w d 2) (S.wei_121 2) := by rw [dir_112 S d]; exact con_103.exists_root_reflection_matrix _
  have projective_family_weight_2 := (s2.mul (((con_104 h_loc_19555 matrix_regularity_of_small_parameter lem).mul
    (con_104 h_loc_6427 h_loc_23542 pow_le_pow_of_two_le)).pow 2)).pow 2
  have h_ne_zero_750 : (S.wei_121 2 * (e721402 S.wei_121 (exi_103 a ζ (i0, t0)) * f670928 D S.wei_121 (exi_103 a ζ (i0, t0))) ^ 2) ^ 2 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero h_loc_23893 (pow_ne_zero _ (mul_ne_zero matrix_regularity_of_small_parameter h_loc_23542)))
  have differential_height_decomposition : eta_100 (distinguished_value_1 D S.wei_121 S.δ0 (exi_103 a ζ (i0, t0))) =
      eta_100 ((S.wei_121 2 * (e721402 S.wei_121 (exi_103 a ζ (i0, t0)) * f670928 D S.wei_121 (exi_103 a ζ (i0, t0))) ^ 2) ^ 2) := by
    rcases lt_trichotomy (eta_100 (distinguished_value_1 D S.wei_121 S.δ0 (exi_103 a ζ (i0, t0))))
      (eta_100 ((S.wei_121 2 * (e721402 S.wei_121 (exi_103 a ζ (i0, t0)) * f670928 D S.wei_121 (exi_103 a ζ (i0, t0))) ^ 2) ^ 2)) with
      l | l | l
    · exact absurd (iff_of_true (lto_106 h_ne_zero_750 l).le (lto_105 sZ.symm projective_family_weight_2.symm h_ne_zero_750 l).le) h_loc_6512
    · exact l
    · exact absurd (iff_of_false (not_le.mpr (lto_106 h_ne_zero_253 l))
        (not_le.mpr (lto_105 projective_family_weight_2.symm sZ.symm h_ne_zero_253 l))) h_loc_6512
  have h_loc_18253 : eta_100 (distinguished_value_1 D (S.w d) (S.δ d) (exi_103 a ζ (i0, s1))) =
      eta_100 ((S.w d 2 * (e721402 (S.w d) (exi_103 a ζ (i0, s1)) * f670928 D (S.w d) (exi_103 a ζ (i0, s1))) ^ 2) ^ 2) := by
    rw [h_loc_24168, differential_height_decomposition, projective_family_weight_2.2]
  have pair_eq_code_of_equality : eta_100 (max (zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a ζ) (S.wei_121 2 * X)) =
      eta_100 (max (o153732 D S.wei_121 (exi_103 a ζ (i0, t0)) * f670928 D S.wei_121 (exi_103 a ζ (i0, t0))) (S.wei_121 2 * X)) := by
    rw [e0, val_104]
    split_ifs with hd
    · rfl
    · exact absurd (le_of_eq (dir_121 S _ hne_108 differential_height_decomposition)) hd
  have fd : eta_100 (max (zpow_mul_mem_padic_int_iff D (S.w d) (S.δ d) a ζ) (S.wei_121 2 * X)) =
      eta_100 (max (o153732 D (S.w d) (exi_103 a ζ (i0, s1)) * f670928 D (S.w d) (exi_103 a ζ (i0, s1))) (S.wei_121 2 * X)) := by
    rw [exists_valuation_witnesses, val_104]
    split_ifs with hd
    · rfl
    · exact h_loc_9143 K F D S a z X d (i0, s1) t0 hR hC hT hz hs hB tan_101
        (dir_121 S _ hne_108 differential_height_decomposition) hs1 hd h_loc_18253
  rw [fd, pair_eq_code_of_equality]
  exact lex_100 (dir_104 S a ζ d i0 s1 t0)

namespace ValuationProlongation_2

def der_103 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : Fin 3 → F :=
  ![gro_100 D δ b, dis_108 D δ ![b 0, b 2, b 1, b 3], dis_108 D δ b]

def qua_102 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) : Prop :=
  Com_101 D b ∧ (∀ i, w (b i) = n746359 w b) ∧ o097893 w b ≤ w 4 ∧ o153732 D w b ≤ w 2 * f670928 D w b ∧
    wei_130 D w δ b ≤ w 2 * f670928 D w b

theorem ord_112 {x y x' y' : Γ} (hx : con_103 x x') (hy : con_103 y y') (h0x : sum_109 x' = 0)
    (h_ne_zero_346 : sum_109 y' = 0) (h : x ≤ y) : x' ≤ y' := by
  by_cases hx0 : x = 0
  · rw [hx.1.mp hx0]; exact zero_le
  have hy0 : y ≠ 0 := fun e => hx0 (le_antisymm (e ▸ h) zero_le)
  have h_loc_24277 : x' ≠ 0 := mt hx.1.mpr hx0
  have h_loc_1219 : y' ≠ 0 := mt hy.1.mpr hy0
  have l : eta_100 x' ≤ eta_100 y' := by rw [← hx.2, ← hy.2]; exact fin_104 hx0 h
  rcases lt_or_eq_of_le l with l | l
  · exact (lto_106 h_loc_1219 l).le
  · exact (eqo_102 h_loc_24277 h_loc_1219 l (h0x.trans h_ne_zero_346.symm)).le

theorem bou_101 {x : Γ} (hx : x ≠ 0) (n : ℕ) : eta_100 (x ^ n) = n * eta_100 x := by
  induction n with
  | zero =>
    have h1 : (1 : Γ) ≠ 0 := one_ne_zero
    have := val_131 h1 h1
    rw [mul_one] at this
    rw [pow_zero]; push_cast; linarith
  | succ n ih => rw [pow_succ, val_131 (pow_ne_zero _ hx) hx, ih]; push_cast; ring

theorem log_121 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : eta_100 (x / y) = eta_100 x - eta_100 y := by
  rw [div_eq_mul_inv, val_131 hx (inv_ne_zero hy), val_102 hy]; ring

theorem log_105 {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) (b : Fin 4 → F) (hs : Com_101 D b)
    (h_exists_3 : eta_100 (distinguished_value_1 D (S.w d) (S.δ d) b) =
      eta_100 ((S.w d 2 * (e721402 (S.w d) b * f670928 D (S.w d) b) ^ 2) ^ 2)) :
    WeightedFiberEstimate 2 S.wei_121 (S.δ d) ∧ Wro_100 D S.wei_121 (S.δ d) b := by
  have hw := S.sum_compl_eq_zero_1
  have congruent_up_to_unit_transfer := dir_106 S d
  have ap := S.ap d
  refine ⟨⟨fun g h => ?_, fun g h => ?_, ?_⟩, ?_⟩
  · exact ord_112 (congruent_up_to_unit_transfer _) ((congruent_up_to_unit_transfer _).mul ((congruent_up_to_unit_transfer g).max (congruent_up_to_unit_transfer h))) (hw _)
      (sum_108 (hw _) (coo_110 (hw _) (hw _))) (ap.add g h)
  · exact ord_112 (congruent_up_to_unit_transfer _) ((congruent_up_to_unit_transfer _).mul ((congruent_up_to_unit_transfer g).mul (congruent_up_to_unit_transfer h))) (hw _)
      (sum_108 (hw _) (sum_108 (hw _) (hw _))) (ap.mul g h)
  · exact ord_112 (congruent_up_to_unit_transfer _) ((congruent_up_to_unit_transfer _).mul (congruent_up_to_unit_transfer _)) (hw _)
      (sum_108 (hw _) (hw _)) ap.prime
  have hp : exi_101 D b 0 1 ≠ 0 := hs.mat_109 0 1 (by decide)
  have he : e721402 S.wei_121 b ≠ 0 := qua_116 _ b (hs.ne 0)
  have hpz : f670928 D S.wei_121 b ≠ 0 := inv_102 D _ b (hs.ne 0) hp
  have hnA : n746359 S.wei_121 b ≠ 0 := max_121 _ b (hs.ne 0)
  have hn : o097893 S.wei_121 b ≠ 0 :=
    div_ne_zero ((Valuation.ne_zero_iff _).mpr (sub_ne_zero.mpr hs.off.1)) (pow_ne_zero _ hnA)
  have exists_norm_reduction : S.wei_121 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have h2 : S.wei_121 2 < 1 := by simpa using S.small
  have weighted_unitary_estimate : eta_100 (1 : Γ) = 0 := by
    have h1 : (1 : Γ) ≠ 0 := one_ne_zero
    have := val_131 h1 h1
    rw [mul_one] at this; linarith
  have def_101 : sum_109 (1 : Γ) = 0 := by simpa using hw 1
  have commute_of_commute_padic_limit : eta_100 (S.wei_121 2) < 0 := weighted_unitary_estimate ▸ fir_103 exists_norm_reduction (hw _) def_101 h2
  have invariant_period_coefficient : S.wei_121 4 = S.wei_121 2 * S.wei_121 2 := by rw [← map_mul]; norm_num
  have h_ne_zero_401 : S.wei_121 4 ≠ 0 := invariant_period_coefficient ▸ mul_ne_zero exists_norm_reduction exists_norm_reduction
  have h_loc_11707 : eta_100 (S.wei_121 4) = 2 * eta_100 (S.wei_121 2) := by rw [invariant_period_coefficient, val_131 exists_norm_reduction exists_norm_reduction]; ring
  have h_le_5977 : e721402 S.wei_121 b ^ 8 ≠ 0 := pow_ne_zero _ he
  have hep : e721402 S.wei_121 b * f670928 D S.wei_121 b ≠ 0 := mul_ne_zero he hpz
  have projective_family_weight_2 : con_103 ((S.w d 2 * (e721402 (S.w d) b * f670928 D (S.w d) b) ^ 2) ^ 2)
      ((S.wei_121 2 * (e721402 S.wei_121 b * f670928 D S.wei_121 b) ^ 2) ^ 2) :=
    ((congruent_up_to_unit_transfer 2).mul (((quadratic_values_congruent_up_to_unit congruent_up_to_unit_transfer b).mul (invariant_congruent_up_to_unit D congruent_up_to_unit_transfer b)).pow 2)).pow 2
  have galois_valuation_estimate : (S.wei_121 2 * (e721402 S.wei_121 b * f670928 D S.wei_121 b) ^ 2) ^ 2 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero exists_norm_reduction (pow_ne_zero _ hep))
  have eva_108 : eta_100 (o097893 S.wei_121 b) ≠ eta_100 (e721402 S.wei_121 b ^ 8) := by
    intro e
    have h_lt_948 : max (o097893 S.wei_121 b) (S.wei_121 4 * e721402 S.wei_121 b ^ 8) ≠ 0 :=
      fun z => hn (le_antisymm (z ▸ le_max_left _ _) zero_le)
    have h_le_8669 : eta_100 (max (o097893 S.wei_121 b) (S.wei_121 4 * e721402 S.wei_121 b ^ 8)) = eta_100 (o097893 S.wei_121 b) := by
      rw [mul_104 hn (mul_ne_zero h_ne_zero_401 h_le_5977), val_131 h_ne_zero_401 h_le_5977, h_loc_11707, ← e]
      exact max_eq_left (by linarith)
    have h_ne_zero_201 : p531163 D S.wei_121 b ≠ 0 :=
      div_ne_zero (mul_ne_zero (pow_ne_zero _ hpz) (pow_ne_zero _ hn))
        (mul_ne_zero (pow_ne_zero _ he) h_lt_948)
    have residue_polynomial_1 : eta_100 (p531163 D S.wei_121 b) = 4 * eta_100 (e721402 S.wei_121 b) + 4 * eta_100 (f670928 D S.wei_121 b) := by
      unfold p531163
      rw [log_121 (mul_ne_zero (pow_ne_zero _ hpz) (pow_ne_zero _ hn))
          (mul_ne_zero (pow_ne_zero _ he) h_lt_948),
        val_131 (pow_ne_zero _ hpz) (pow_ne_zero _ hn), val_131 (pow_ne_zero _ he) h_lt_948, h_le_8669,
        bou_101 hpz, bou_101 hn, bou_101 he]
      rw [bou_101 he] at e
      push_cast at e ⊢; linarith
    have lR : eta_100 ((S.wei_121 2 * (e721402 S.wei_121 b * f670928 D S.wei_121 b) ^ 2) ^ 2) =
        2 * eta_100 (S.wei_121 2) + 4 * eta_100 (e721402 S.wei_121 b) + 4 * eta_100 (f670928 D S.wei_121 b) := by
      rw [bou_101 (mul_ne_zero exists_norm_reduction (pow_ne_zero _ hep)),
        val_131 exists_norm_reduction (pow_ne_zero _ hep),
        bou_101 hep, val_131 he hpz]
      push_cast; ring
    have lower_block_projection_1 := pair_value_congr D congruent_up_to_unit_transfer b
    have h_loc_13041 : p531163 D (S.w d) b ≤ distinguished_value_1 D (S.w d) (S.δ d) b := by
      unfold distinguished_value_1; exact le_max_of_le_left (le_max_right _ _)
    have l := fin_104 (mt lower_block_projection_1.1.mp h_ne_zero_201) h_loc_13041
    rw [lower_block_projection_1.2, h_exists_3, projective_family_weight_2.2, residue_polynomial_1, lR] at l
    linarith
  have hE : con_103 (if o097893 (S.w d) b < e721402 (S.w d) b ^ 8 then S.w d (valuation_center_1 D (S.δ d) b) ^ 2 else 0)
      (if o097893 S.wei_121 b < e721402 S.wei_121 b ^ 8 then S.wei_121 (valuation_center_1 D (S.δ d) b) ^ 2 else 0) := by
    have exists_unit_intertwiner_2 := quad_invariant_congruent congruent_up_to_unit_transfer b
    have matrix_transform_bound_mono_1 := (quadratic_values_congruent_up_to_unit congruent_up_to_unit_transfer b).pow 8
    rcases lt_or_gt_of_ne eva_108 with l | l
    · rw [if_pos (lto_105 exists_unit_intertwiner_2.symm matrix_transform_bound_mono_1.symm h_le_5977 l), if_pos (lto_106 h_le_5977 l)]
      exact (congruent_up_to_unit_transfer _).pow 2
    · rw [if_neg (not_lt.mpr (lto_105 matrix_transform_bound_mono_1.symm exists_unit_intertwiner_2.symm hn l).le),
        if_neg (not_lt.mpr (lto_106 hn l).le)]
      exact con_103.exists_root_reflection_matrix 0
  have sZ : con_103 (distinguished_value_1 D (S.w d) (S.δ d) b) (distinguished_value_1 D S.wei_121 (S.δ d) b) := by
    unfold distinguished_value_1
    exact ((((fiber_gap_congruent D congruent_up_to_unit_transfer b).mul (invariant_congruent_up_to_unit D congruent_up_to_unit_transfer b)).pow 2).max (pair_value_congr D congruent_up_to_unit_transfer b)).max hE
  have hA : sum_109 (n746359 S.wei_121 b) = 0 := sec_105 _ fun i _ => hw _
  have hnn : sum_109 (o153732 D S.wei_121 b) = 0 :=
    zer_100 (coo_110 (hw _) (hw _)) (sum_106 hA 2)
  have h_lt_475 : sum_109 (f670928 D S.wei_121 b) = 0 :=
    zer_100 (sec_105 _ fun i _ => hw _) (sum_106 hA 2)
  have hem : sum_109 (e721402 S.wei_121 b) = 0 := zer_100 (coo_110 (hw _) (hw _)) hA
  have hnb : sum_109 (o097893 S.wei_121 b) = 0 := zer_100 (hw _) (sum_106 hA 8)
  have hpos : sum_109 (p531163 D S.wei_121 b) = 0 :=
    zer_100 (sum_108 (sum_106 h_lt_475 4) (sum_106 hnb 2))
      (sum_108 (sum_106 hem 4)
        (coo_110 hnb (sum_108 (hw _) (sum_106 hem 8))))
  have hz : sum_109 (distinguished_value_1 D S.wei_121 (S.δ d) b) = 0 := by
    unfold distinguished_value_1
    refine coo_110 (coo_110 (sum_106
      (sum_108 hnn h_lt_475) 2) hpos) ?_
    split_ifs
    · exact sum_106 (hw _) 2
    · simp [sum_109]
  have hr : sum_109 ((S.wei_121 2 * (e721402 S.wei_121 b * f670928 D S.wei_121 b) ^ 2) ^ 2) = 0 :=
    sum_106 (sum_108 (hw _) (sum_106
      (sum_108 hem h_lt_475) 2)) 2
  have nz : distinguished_value_1 D S.wei_121 (S.δ d) b ≠ 0 := by
    have h1 : (o153732 D S.wei_121 b * f670928 D S.wei_121 b) ^ 2 ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero (min_124 D _ b (hs.ne 0) hp) hpz)
    have h3 : (o153732 D S.wei_121 b * f670928 D S.wei_121 b) ^ 2 ≤ distinguished_value_1 D S.wei_121 (S.δ d) b := by
      unfold distinguished_value_1; exact le_max_of_le_left (le_max_left _ _)
    exact fun e => h1 (le_antisymm (e ▸ h3) zero_le)
  unfold Wro_100
  exact le_of_eq (eqo_102 nz galois_valuation_estimate (by rw [← sZ.2, h_exists_3, projective_family_weight_2.2]) (hz.trans hr.symm))

theorem log_118 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    [CharZero F] (S : DirectionalValuationData 2 K F D) (d : S.Dir) (b : Fin 4 → F) (hs : Com_101 D b)
    (h_exists_3 : eta_100 (distinguished_value_1 D (S.w d) (S.δ d) b) =
      eta_100 ((S.w d 2 * (e721402 (S.w d) b * f670928 D (S.w d) b) ^ 2) ^ 2)) :
    WeightedFiberEstimate 2 S.wei_121 (S.δ d) ∧ Wro_100 D S.wei_121 (S.δ d) b :=
  log_105 S d b hs h_exists_3

theorem coe_110 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) (k : Fin 4) :
    row_100 D (exi_116 b) (δ ∘ exi_116 b) k = row_100 D b (δ ∘ b) (pair_permutation k) := by
  fin_cases k <;>
    simp [row_100, Matrix.det_fin_three, exi_116, pair_permutation, Fin.succAbove] <;> ring

theorem eva_103 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) :
    wei_130 D w δ (exi_116 b) = wei_130 D w δ b := by
  have h : exi_136 D w δ (exi_116 b) = fun k => exi_136 D w δ b (pair_permutation k) := by
    funext k
    unfold exi_136 m768693
    rw [fou_109, coe_110]
  unfold wei_130
  rw [h]
  exact uni_106 pair_permutation (exi_136 D w δ b)

theorem dif_107 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) : o097893 w (exi_116 b) = o097893 w b := by
  have h : loc_100 (exi_116 b) = loc_100 b := by
    show b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
    linear_combination -hb
  unfold o097893
  rw [fou_109, h]

theorem hal_102 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    o153732 D w (exi_116 b) = o153732 D w b := by
  unfold o153732
  rw [fou_109, max_comm]
  rfl

theorem leo_100 {x y : Γ} (hy : y ≠ 0) (h_le_1941 : sum_109 x = 0) (h_le_4711 : sum_109 y = 0)
    (h : eta_100 x ≤ eta_100 y) : x ≤ y := by
  by_cases hx : x = 0
  · rw [hx]; exact zero_le
  rcases h.lt_or_eq with l | l
  · exact (lto_106 hy l).le
  · exact (eqo_102 hx hy l (h_le_1941.trans h_le_4711.symm)).le

theorem twi_122 (hC : Choice) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K)
    (d : S.Dir) (q : Fin 3 × Bool) (t0 : Bool) (hz : z ^ 8 = -1) (hs : Com_101 D a)
    (h0 : measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (q.1, t0)))
    (hd : measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q)) :
    (e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) = 1 ∧
             measure_regular_on D S.wei_121 (S.δ d) (exi_103 a (algebraMap K F z) q)) ∨
      (e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1 ∧
        exists_factorial_unit_bound D S.wei_121 (exi_103 a (algebraMap K F z) q) <
          e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) * f670928 D S.wei_121 (exi_103 a (algebraMap K F z) q) ∧
        exi_136 D S.wei_121 (S.δ d) (exi_103 a (algebraMap K F z) q) 2 ≤
          e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) * f670928 D S.wei_121 (exi_103 a (algebraMap K F z) q)) := by
  set ζ := algebraMap K F z with h_arg_9354
  have hζ : ζ ^ 8 = -1 := by rw [h_arg_9354, ← map_pow, hz, map_neg, map_one]
  obtain ⟨i, t⟩ := q
  dsimp only at h0 ⊢
  have analytic_geometry := hC K F D S.wei_121 S.δ0 a ζ S.small S.mul_vec_projection hζ hs
  have qua_113 : Com_101 D (exi_103 a ζ (i, t)) := (analytic_geometry (i, t)).1
  have h_ne_zero_1271 : Com_101 D (exi_103 a ζ (i, t0)) := (analytic_geometry (i, t0)).1
  have h_ne_zero_861 : sum_109 (n746359 S.wei_121 (exi_103 a ζ (i, t))) = 0 := sec_105 _ fun j _ => S.sum_compl_eq_zero_1 _
  have matrix_regularity_of_small_parameter := qua_116 S.wei_121 _ (qua_113.ne 0)
  have h_loc_23542 := inv_102 D S.wei_121 _ (qua_113.ne 0) (qua_113.mat_109 0 1 (by decide))
  have hne_104 := max_121 S.wei_121 _ (qua_113.ne 0)
  by_cases hl : e721402 S.wei_121 (exi_103 a ζ (i, t)) < 1
  · right
    have h_loc_16547 : t = t0 := by
      by_contra h_loc_16547
      have fl : exi_103 a ζ (i, t0) = exi_116 (exi_103 a ζ (i, t)) := twi_109 a ζ i t t0 h_loc_16547
      by_cases hlo_200 : e721402 S.wei_121 (exi_103 a ζ (i, t0)) < 1
      · exact h_loc_16547 (congrArg Prod.snd (twi_103 S.wei_121 a ζ hζ hs (i, t) (i, t0) hl hlo_200))
      · have r := h0
        rw [measure_regular_on, if_neg hlo_200, fl, swa_104] at r
        rw [r.1] at hl
        exact lt_irrefl 1 hl
    subst h_loc_16547
    have tendsto_inv_pow_at_top_zero := h0
    rw [measure_regular_on, if_pos hl] at tendsto_inv_pow_at_top_zero
    have h_diff_61 := dir_125 S d _ hl
    have pow_100 := hd
    rw [measure_regular_on, if_pos h_diff_61] at pow_100
    refine ⟨hl, tendsto_inv_pow_at_top_zero.1, ?_⟩
    by_cases hm : exi_136 D S.wei_121 (S.δ d) (exi_103 a ζ (i, t)) 2 = 0
    · rw [hm]; exact zero_le
    have cont_diff_at_smul_fderiv_apply := balancing_value_congr D (dir_106 S d) (S.δ d) (exi_103 a ζ (i, t)) 2
    have matrix_transform_bound_mono_1 := (quadratic_values_congruent_up_to_unit (dir_106 S d) (exi_103 a ζ (i, t))).mul
      (invariant_congruent_up_to_unit D (dir_106 S d) (exi_103 a ζ (i, t)))
    have h_le_3771 : exi_136 D (S.w d) (S.δ d) (exi_103 a ζ (i, t)) 2 ≠ 0 := mt cont_diff_at_smul_fderiv_apply.1.mp hm
    have l := fin_104 h_le_3771 pow_100.2.le
    rw [cont_diff_at_smul_fderiv_apply.2, matrix_transform_bound_mono_1.2] at l
    exact leo_100 (mul_ne_zero matrix_regularity_of_small_parameter h_loc_23542)
      (zer_100 (S.sum_compl_eq_zero_1 _) (sum_106 h_ne_zero_861 3))
      (sum_108 (zer_100 (coo_110 (S.sum_compl_eq_zero_1 _) (S.sum_compl_eq_zero_1 _)) h_ne_zero_861)
        (zer_100 (sec_105 _ fun j _ => S.sum_compl_eq_zero_1 _) (sum_106 h_ne_zero_861 2)))
      l
  · left
    have he : e721402 S.wei_121 (exi_103 a ζ (i, t)) = 1 := le_antisymm (nor_105 _ _) (not_lt.mp hl)
    refine ⟨he, ?_⟩
    have hlo_200 : ¬ e721402 S.wei_121 (exi_103 a ζ (i, t0)) < 1 := by
      by_cases h_loc_16547 : t = t0
      · rw [← h_loc_16547]; exact hl
      intro hlo_200
      have fl : exi_103 a ζ (i, t0) = exi_116 (exi_103 a ζ (i, t)) := twi_109 a ζ i t t0 h_loc_16547
      have h_diff_61 := dir_125 S d _ hlo_200
      by_cases hl' : e721402 (S.w d) (exi_103 a ζ (i, t)) < 1
      · exact h_loc_16547 (congrArg Prod.snd (twi_103 (S.w d) a ζ hζ hs (i, t) (i, t0) hl' h_diff_61))
      · have r := hd
        rw [measure_regular_on, if_neg hl', ← fl] at r
        rw [r.1] at h_diff_61
        exact lt_irrefl 1 h_diff_61
    have tendsto_inv_pow_at_top_zero := h0
    rw [measure_regular_on, if_neg hlo_200] at tendsto_inv_pow_at_top_zero
    have P : e721402 S.wei_121 (exi_116 (exi_103 a ζ (i, t))) = 1 ∧ o097893 S.wei_121 (exi_103 a ζ (i, t)) < 1 ∧
        o153732 D S.wei_121 (exi_103 a ζ (i, t)) < f670928 D S.wei_121 (exi_103 a ζ (i, t)) ∧
        wei_130 D S.wei_121 S.δ0 (exi_103 a ζ (i, t)) < f670928 D S.wei_121 (exi_103 a ζ (i, t)) := by
      by_cases h_loc_16547 : t = t0
      · rw [h_loc_16547]; exact tendsto_inv_pow_at_top_zero
      have fl : exi_103 a ζ (i, t) = exi_116 (exi_103 a ζ (i, t0)) :=
        twi_109 a ζ i t0 t (Ne.symm h_loc_16547)
      rw [fl, swa_104, dif_107 _ _ h_ne_zero_1271.eq, hal_102,
        pai_105, eva_103]
      exact ⟨le_antisymm (nor_105 _ _) (not_lt.mp hlo_200), tendsto_inv_pow_at_top_zero.2.1, tendsto_inv_pow_at_top_zero.2.2.1, tendsto_inv_pow_at_top_zero.2.2.2⟩
    rw [measure_regular_on, if_neg hl]
    refine ⟨P.1, P.2.1, P.2.2.1, ?_⟩
    have h_lt_402 : 0 < n746359 S.wei_121 (exi_103 a ζ (i, t)) ^ 3 :=
      lt_of_le_of_ne zero_le (Ne.symm (pow_ne_zero 3 hne_104))
    have hN : 0 < f670928 D S.wei_121 (exi_103 a ζ (i, t)) * n746359 S.wei_121 (exi_103 a ζ (i, t)) ^ 3 :=
      lt_of_le_of_ne zero_le (Ne.symm (mul_ne_zero h_loc_23542 (pow_ne_zero 3 hne_104)))
    have h_loc_9582 : S.wei_121 8 < 1 := by
      have e : (8 : F) = 2 ^ 3 := by norm_num
      rw [e, map_pow]
      exact pow_lt_one₀ zero_le S.small (by norm_num)
    unfold wei_130
    refine (Finset.sup_lt_iff (lt_of_le_of_lt bot_le (lt_of_le_of_ne zero_le (Ne.symm h_loc_23542)))).mpr
      fun k _ => ?_
    have matrix_comparison_of_local_data : exi_136 D S.wei_121 S.δ0 (exi_103 a ζ (i, t)) k < f670928 D S.wei_121 (exi_103 a ζ (i, t)) :=
      lt_of_le_of_lt (Finset.le_sup (f := exi_136 D S.wei_121 S.δ0 (exi_103 a ζ (i, t))) (Finset.mem_univ k))
        P.2.2.2
    unfold exi_136 at matrix_comparison_of_local_data ⊢
    rw [div_lt_iff₀ h_lt_402] at matrix_comparison_of_local_data ⊢
    have hsplit : m768693 D (S.δ d) (exi_103 a ζ (i, t)) k =
        (m768693 D (S.δ d) (exi_103 a ζ (i, t)) k - m768693 D S.δ0 (exi_103 a ζ (i, t)) k) +
          m768693 D S.δ0 (exi_103 a ζ (i, t)) k := (sub_add_cancel _ _).symm
    rw [hsplit]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ matrix_comparison_of_local_data)
    exact lt_of_le_of_lt (dir_137 S d _ k) (mul_lt_of_lt_one_left hN h_loc_9582)

theorem bot_104 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {N : Γ}
    (hx : w x ≤ N) (hy : w y ≤ N) (hm : max (w x) (w y) = N)
    (hlt : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  rcases lt_or_eq_of_le hx with hx' | hx'
  · exfalso
    have hy' : w y = N := by
      rcases max_choice (w x) (w y) with h | h
      · rw [h] at hm; exact absurd hm (ne_of_lt hx')
      · rw [h] at hm; exact hm
    have hl : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow, hy']; exact pow_lt_pow_left₀ hx' zero_le (by norm_num)
    have he := Valuation.map_sub_eq_of_lt_right w hl
    rw [he, map_pow, hy'] at hlt
    exact lt_irrefl _ hlt
  · refine ⟨hx', ?_⟩
    rcases lt_or_eq_of_le hy with hy' | hy'
    · exfalso
      have hl : w (y ^ 8) < w (x ^ 8) := by
        rw [map_pow, map_pow, hx']; exact pow_lt_pow_left₀ hy' zero_le (by norm_num)
      have he := Valuation.map_sub_eq_of_lt_left w hl
      rw [he, map_pow, hx'] at hlt
      exact lt_irrefl _ hlt
    · exact hy'

theorem hei_112 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    n746359 w b = max (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp
  · have h : ∀ i, w (b i) ≤ n746359 w b := fun i =>
      Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
    exact max_le (max_le (h 0) (h 1)) (max_le (h 2) (h 3))

theorem wro_111 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hs : Com_101 D b) (hle_126 : Wro_100 D w δ b) :
    o153732 D w b ≤ w 2 * e721402 w b ^ 2 * f670928 D w b ∧ o097893 w b ≤ w 4 * e721402 w b ^ 8 ∧
      (e721402 w b < 1 → w (b 2) = n746359 w b ∧ w (b 3) = n746359 w b) ∧
      (e721402 w b = 1 → e721402 w (exi_116 b) = 1 → o097893 w b < 1 → ∀ i, w (b i) = n746359 w b) := by
  have hA : n746359 w b ≠ 0 := max_121 w b (hs.ne 0)
  have h_loc_15843 : 0 < n746359 w b := lt_of_le_of_ne zero_le (Ne.symm hA)
  have hem : e721402 w b ≠ 0 := qua_116 w b (hs.ne 0)
  have hep : f670928 D w b ≠ 0 := inv_102 D w b (hs.ne 0) (hs.mat_109 0 1 (by decide))
  have hbe : loc_100 b ≠ 0 := sub_ne_zero.mpr hs.off.1
  have hnb : o097893 w b ≠ 0 :=
    div_ne_zero ((Valuation.ne_zero_iff w).mpr hbe) (pow_ne_zero 8 hA)
  have hN := hei_112 w b
  have hle : ∀ i, w (b i) ≤ n746359 w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have h_loc_19545 : loc_100 b = b 2 ^ 8 - b 3 ^ 8 := by
    unfold loc_100; linear_combination hs.eq
  have h4 : w 4 = w 2 ^ 2 := by
    rw [← map_pow]; norm_num
  have coordinate_height_bound_one : (o153732 D w b * f670928 D w b) ^ 2 ≤ distinguished_value_1 D w δ b := by
    unfold distinguished_value_1; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hz2 : p531163 D w b ≤ distinguished_value_1 D w δ b := by
    unfold distinguished_value_1; exact le_trans (le_max_right _ _) (le_max_left _ _)
  unfold Wro_100 at hle_126
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : (o153732 D w b * f670928 D w b) ^ 2 ≤ (w 2 * e721402 w b ^ 2 * f670928 D w b * f670928 D w b) ^ 2 := by
      have e : (w 2 * (e721402 w b * f670928 D w b) ^ 2) ^ 2 =
          (w 2 * e721402 w b ^ 2 * f670928 D w b * f670928 D w b) ^ 2 := by
        rw [mul_pow (e721402 w b), pow_two (f670928 D w b)]; simp only [mul_assoc]
      rw [← e]; exact le_trans coordinate_height_bound_one hle_126
    rw [pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero] at h1
    exact (mul_le_mul_iff_of_pos_right (lt_of_le_of_ne zero_le (Ne.symm hep))).mp h1
  · by_cases hc : w 4 * e721402 w b ^ 8 ≤ o097893 w b
    · have hp := le_trans hz2 hle_126
      unfold p531163 at hp
      rw [max_eq_left hc] at hp
      have hpos : 0 < e721402 w b ^ 4 * o097893 w b :=
        lt_of_le_of_ne zero_le (Ne.symm (mul_ne_zero (pow_ne_zero 4 hem) hnb))
      rw [div_le_iff₀ hpos] at hp
      have hq : 0 < f670928 D w b ^ 4 * o097893 w b :=
        lt_of_le_of_ne zero_le (Ne.symm (mul_ne_zero (pow_ne_zero 4 hep) hnb))
      refine (mul_le_mul_iff_of_pos_right hq).mp ?_
      have e1 : o097893 w b * (f670928 D w b ^ 4 * o097893 w b) = f670928 D w b ^ 4 * o097893 w b ^ 2 := by
        rw [mul_left_comm, ← pow_two]
      have e2 : w 4 * e721402 w b ^ 8 * (f670928 D w b ^ 4 * o097893 w b) =
          (w 2 * (e721402 w b * f670928 D w b) ^ 2) ^ 2 * (e721402 w b ^ 4 * o097893 w b) := by
        have differential_control_of_integrality : e721402 w b ^ 8 = e721402 w b ^ 4 * e721402 w b ^ 4 := by rw [← pow_add]
        rw [h4, differential_control_of_integrality]
        simp only [mul_pow, ← pow_mul, Nat.reduceMul, mul_comm, mul_left_comm, mul_assoc]
      rw [e1, e2]; exact hp
    · exact le_of_lt (not_le.mp hc)
  · intro h1
    unfold e721402 at h1
    rw [div_lt_one₀ h_loc_15843] at h1
    have hm : max (w (b 2)) (w (b 3)) = n746359 w b := by
      rw [hN] at h1 ⊢
      rcases max_choice (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) with h | h
      · rw [h] at h1; exact absurd h1 (lt_irrefl _)
      · rw [h]
    have hlt : w (b 2 ^ 8 - b 3 ^ 8) < n746359 w b ^ 8 := by
      rw [← h_loc_19545]
      unfold loc_100
      refine lt_of_le_of_lt (Valuation.map_sub w _ _) ?_
      rw [map_pow, map_pow]
      exact max_lt (pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_left _ _) h1) zero_le (by norm_num))
        (pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_right _ _) h1) zero_le (by norm_num))
    exact bot_104 w (hle 2) (hle 3) hm hlt
  · intro h1 h2 h3
    unfold e721402 at h1 h2
    rw [div_eq_one_iff_eq hA] at h1
    rw [fou_109, div_eq_one_iff_eq hA] at h2
    change max (w (b 2)) (w (b 3)) = n746359 w b at h2
    unfold o097893 at h3
    rw [div_lt_one₀ (pow_pos h_loc_15843 8)] at h3
    have p1 := bot_104 w (hle 0) (hle 1) h1 h3
    rw [h_loc_19545] at h3
    have p2 := bot_104 w (hle 2) (hle 3) h2 h3
    intro i
    fin_cases i
    · exact p1.1
    · exact p1.2
    · exact p2.1
    · exact p2.2

def rea_106 : Γ →*₀ ℝ where
  toFun x := if x = 0 then 0 else Real.exp (eta_100 x)
  map_zero' := if_pos rfl
  map_one' := by
    rw [if_neg one_ne_zero]
    have : eta_100 (1 : Γ) = 0 := by
      rw [show (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) from rfl, real_coordinate_coe_2]; rfl
    rw [this, Real.exp_zero]
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    simp only [if_neg (mul_ne_zero hx hy), if_neg hx, if_neg hy, val_131 hx hy, Real.exp_add]

theorem real_value_hom_nonneg (x : Γ) : 0 ≤ rea_106 x := by
  show 0 ≤ (if x = 0 then 0 else Real.exp (eta_100 x))
  split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le

theorem rea_103 {x : Γ} (hx : x ≠ 0) : 0 < rea_106 x := by
  show 0 < (if x = 0 then 0 else Real.exp (eta_100 x))
  rw [if_neg hx]; exact Real.exp_pos _

theorem rea_100 {x y : Γ} (h : x ≤ y) : rea_106 x ≤ rea_106 y := by
  by_cases hx : x = 0
  · rw [hx, map_zero]; exact real_value_hom_nonneg y
  have hy : y ≠ 0 := fun e => hx (le_antisymm (e ▸ h) zero_le)
  show (if x = 0 then 0 else Real.exp (eta_100 x)) ≤ (if y = 0 then 0 else Real.exp (eta_100 y))
  rw [if_neg hx, if_neg hy]
  exact Real.exp_le_exp.mpr (fin_104 hx h)

theorem real_value_hom_max (x y : Γ) :
    rea_106 (max x y) = max (rea_106 x) (rea_106 y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (rea_100 h)]
  · rw [max_eq_left h, max_eq_left (rea_100 h)]

theorem leo_102 {x y : Γ} (hx : sum_109 x = 0) (hy : sum_109 y = 0)
    (h : rea_106 x ≤ rea_106 y) : x ≤ y := by
  by_cases hx0 : x = 0
  · rw [hx0]; exact zero_le
  by_cases hy0 : y = 0
  · exact absurd (h.trans_eq (by rw [hy0, map_zero])) (not_le.mpr (rea_103 hx0))
  have h' : Real.exp (eta_100 x) ≤ Real.exp (eta_100 y) := by
    have e1 : rea_106 x = Real.exp (eta_100 x) := if_neg hx0
    have e2 : rea_106 y = Real.exp (eta_100 y) := if_neg hy0
    rw [← e1, ← e2]; exact h
  rcases lt_or_eq_of_le (Real.exp_le_exp.mp h') with hl | hl
  · exact (lto_106 hy0 hl).le
  · exact (eqo_102 hx0 hy0 hl (hx.trans hy.symm)).le

theorem rea_105 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    rea_106 (w (x + y)) ≤ max (rea_106 (w x)) (rea_106 (w y)) := by
  rw [← real_value_hom_max]; exact rea_100 (Valuation.map_add _ _ _)

theorem rea_107 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    rea_106 (w (x - y)) ≤ max (rea_106 (w x)) (rea_106 (w y)) := by
  rw [← real_value_hom_max]; exact rea_100 (Valuation.map_sub _ _ _)

theorem log_125 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : WeightedFiberEstimate 2 w δ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x * y) / (x * y) - δ x / x - δ y / y) ≤ w 2 := by
  have e : δ (x * y) / (x * y) - δ x / x - δ y / y =
      (δ (x * y) - x * δ y - y * δ x) / (x * y) := by field_simp; ring
  have hw : w (x * y) ≠ 0 := (Valuation.ne_zero_iff _).mpr (mul_ne_zero hx hy)
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.mpr hw), map_mul]
  exact hap.mul x y

theorem wei_133 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : WeightedFiberEstimate 2 w δ) {x : F} (hx : x ≠ 0) (k : ℕ) :
    w (δ (x ^ k) / x ^ k - k * (δ x / x)) ≤ w 2 := by
  induction k with
  | zero =>
    have h := hap.mul 1 1
    simp only [mul_one, one_mul, map_one, pow_zero, div_one, Nat.cast_zero, zero_mul,
      sub_zero] at h ⊢
    have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [e, Valuation.map_neg] at h
  | succ k ih =>
    have e : δ (x ^ (k + 1)) / x ^ (k + 1) - ((k + 1 : ℕ) : F) * (δ x / x) =
        (δ (x ^ k * x) / (x ^ k * x) - δ (x ^ k) / x ^ k - δ x / x) +
          (δ (x ^ k) / x ^ k - k * (δ x / x)) := by
      rw [← pow_succ]; push_cast; ring
    rw [e]
    exact Valuation.map_add_le _ (log_125 w δ hap (pow_ne_zero k hx) hx) ih

theorem min_102 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) (h0 : b 0 ≠ 0) (h1 : b 1 ≠ 0)
    (h3 : b 3 ≠ 0) :
    m768693 D δ b 2 = b 0 * b 1 * b 3 * (-(4 * symbol D δ (b 0 / b 1) (b 1 / b 3)) +
      4 * (exi_101 D b 1 0 / (b 0 * b 1) *
          (δ (b 1) / b 1 - δ (b 1 / b 3) / (b 1 / b 3) - δ (b 3) / b 3) -
        lam D b * (δ (b 0) / b 0 - δ (b 0 / b 1) / (b 0 / b 1) - δ (b 1) / b 1))) := by
  unfold m768693 row_100 symbol lam exi_101
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Function.comp_apply, Derivation.leibniz_div, smul_eq_mul]
  have s0 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have s1 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have s2 : (2 : Fin 4).succAbove 2 = 3 := rfl
  simp only [s0, s1, s2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  generalize δ (b 0 / b 1) = dA
  generalize δ (b 1 / b 3) = is_homogeneous_det_1
  field_simp
  ring

theorem cen_101 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) (h1 : b 1 ≠ 0)
    (h3 : b 3 ≠ 0) (h_loc_7101 : (2 : F) ≠ 0) (h_loc_7519 : b 0 ^ 8 - b 1 ^ 8 ≠ 0) :
    valuation_center_1 D δ b = (b 1 / b 3) ^ 4 * lam D b * (b 0 / b 1) ^ 8 *
            (4 * symbol D δ (b 0 / b 1) (b 1 / b 3)) +
      (b 1 / b 3) ^ 4 * lam D b ^ 2 * ((b 0 / b 1) ^ 4 - 1 +
        (δ ((b 0 / b 1) ^ 8 - 1) / 2 - 4 * (b 0 / b 1) ^ 7 * δ (b 0 / b 1) - ((b 0 / b 1) ^ 4 - 1))
            +
        ((b 0 / b 1) ^ 8 - 1) * (δ ((b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1)) /
            ((b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1)) - 8 * (δ (b 1 / b 3) / (b 1 / b 3)) -
          δ ((b 0 / b 1) ^ 8 - 1) / ((b 0 / b 1) ^ 8 - 1)) / 2) := by
  have hX : (b 0 / b 1) ^ 8 - 1 ≠ 0 := by
    rw [div_pow, div_sub_one (pow_ne_zero 8 h1)]; exact div_ne_zero h_loc_7519 (pow_ne_zero 8 h1)
  have hg : loc_100 b / b 3 ^ 8 = (b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1) := by
    unfold loc_100; field_simp
  have hbe : loc_100 b = b 3 ^ 8 * ((b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1)) := by
    rw [← hg]; field_simp
  unfold valuation_center_1
  rw [hg, hbe]
  unfold symbol lam exi_101
  simp only [Derivation.leibniz, Derivation.leibniz_pow, map_sub, Derivation.map_one_eq_zero,
    Derivation.leibniz_div, smul_eq_mul]
  generalize δ ((b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1)) = dg
  generalize δ ((b 0 / b 1) ^ 8 - 1) = dX
  generalize δ (b 0 / b 1) = dA
  generalize δ (b 1 / b 3) = is_homogeneous_det_1
  have hX' : (b 0 / b 1) ^ 8 - 1 = (b 0 ^ 8 - b 1 ^ 8) / b 1 ^ 8 := by field_simp
  rw [hX']
  simp only [nsmul_eq_mul, Nat.cast_ofNat, show 8 - 1 = 7 from rfl]
  field_simp
  ring

theorem cen_100 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (h2 : w 2 < 1)
    (finite_criterion_of_specialization : ∀ g, sum_109 (w g) = 0) (hs : Com_101 D b) (hb2 : w (b 2) = n746359 w b) (h_mem_2364 : w (b 3) = n746359 w b)
    (hnn : o153732 D w b ≤ w 2 * e721402 w b ^ 2 * f670928 D w b)
    (hm : rea_106 (w (b 1)) = rea_106 (w (b 0))) :
    (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2)) = w (exi_101 D b 3 1) := by
  have eva_108 := hs.ne
  have analytic_polynomial_condition_of_special_linear := eva_108 0
  have hb1 := eva_108 1
  have h_loc_10692 := eva_108 3
  have hw : ∀ {x : F}, x ≠ 0 → w x ≠ 0 := fun hx => (Valuation.ne_zero_iff _).mpr hx
  have hnon : ∀ x : Γ, 0 ≤ rea_106 x := real_value_hom_nonneg
  have mem_base_of_mem_dvr_localizations : rea_106 (w 2) < 1 := by
    by_contra hc
    have h := leo_102 (finite_criterion_of_specialization 1) (finite_criterion_of_specialization 2) (by rw [map_one, map_one]; exact not_lt.mp hc)
    rw [map_one] at h
    exact absurd h2 (not_lt.mpr h)
  have exc_101 : 0 ≤ rea_106 (w 2) := hnon _
  have hn : 0 < rea_106 (w (b 3)) := rea_103 (hw h_loc_10692)
  have hm0 : 0 < rea_106 (w (b 0)) := rea_103 (hw analytic_polynomial_condition_of_special_linear)
  have h_le_5681 : rea_106 (w (b 0)) ≤ rea_106 (w (b 3)) := by
    rw [h_mem_2364]
    exact rea_100 (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))

  have hanti : ∀ i j, rea_106 (w (exi_101 D b j i)) = rea_106 (w (exi_101 D b i j)) := by
    intro i j
    rw [show exi_101 D b j i = -exi_101 D b i j by unfold exi_101; ring, Valuation.map_neg]
  have hdiag : ∀ i, exi_101 D b i i = 0 := fun i => by unfold exi_101; ring
  have hle_111 : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2)) ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr (hw (hs.mat_109 0 1 (by decide))))
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2))
        (Finset.mem_univ (0, 1)))).ne'
  have h_mem_1051 := rea_103 hle_111
  have h_le_5479 : max (rea_106 (w (exi_101 D b 0 1))) (rea_106 (w (exi_101 D b 2 3))) ≤
      rea_106 (w 2) * (rea_106 (w (b 0)) / rea_106 (w (b 3))) ^ 2 *
          rea_106 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2)) := by
    have h := rea_100 hnn
    unfold o153732 e721402 f670928 at h
    rw [← h_mem_2364] at h
    simp only [map_div₀, map_mul, map_pow, real_value_hom_max, hm, max_self] at h
    rw [div_le_iff₀ (pow_pos hn 2)] at h
    refine h.trans (le_of_eq ?_)
    field_simp
  have h_le_2611 : rea_106 (w (b 0)) / rea_106 (w (b 3)) ≤ 1 := div_le_one_of_le₀ h_le_5681
      hn.le
  have hmn0 : 0 < rea_106 (w (b 0)) / rea_106 (w (b 3)) := div_pos hm0 hn
  have h_lt_370 : rea_106 (w (exi_101 D b 0 1)) ≤ rea_106 (w 2) * rea_106
      (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2)) := by
    refine (le_max_left _ _).trans (h_le_5479.trans ?_)
    have : (rea_106 (w (b 0)) / rea_106 (w (b 3))) ^ 2 ≤ 1 := pow_le_one₀ hmn0.le
        h_le_2611
    calc _ = rea_106 (w 2) * rea_106 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w
        (exi_101 D b q.1 q.2)) *
          (rea_106 (w (b 0)) / rea_106 (w (b 3))) ^ 2 := by ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg exc_101 h_mem_1051.le) this
  have h_loc_6044 : rea_106 (w (exi_101 D b 2 3)) ≤ rea_106 (w 2) * rea_106
      (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2)) := by
    refine (le_max_right _ _).trans (h_le_5479.trans ?_)
    have : (rea_106 (w (b 0)) / rea_106 (w (b 3))) ^ 2 ≤ 1 := pow_le_one₀ hmn0.le
        h_le_2611
    calc _ = rea_106 (w 2) * rea_106 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w
        (exi_101 D b q.1 q.2)) *
          (rea_106 (w (b 0)) / rea_106 (w (b 3))) ^ 2 := by ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg exc_101 h_mem_1051.le) this
  have h_loc_21730 : rea_106 (w (b 3)) / rea_106 (w (b 0)) * rea_106 (w (exi_101 D
      b 0 1)) ≤
      rea_106 (w 2) * rea_106 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D b
          q.1 q.2)) := by
    have h := (le_max_left _ _).trans h_le_5479
    have e : rea_106 (w (b 3)) / rea_106 (w (b 0)) * (rea_106 (w 2) *
        (rea_106 (w (b 0)) / rea_106 (w (b 3))) ^ 2 * rea_106
            (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2))) =
        rea_106 (w 2) * rea_106 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D
            b q.1 q.2)) * (rea_106 (w (b 0)) / rea_106 (w (b 3))) := by
      field_simp
    calc _ ≤ rea_106 (w (b 3)) / rea_106 (w (b 0)) * (rea_106 (w 2) *
          (rea_106 (w (b 0)) / rea_106 (w (b 3))) ^ 2 * rea_106
              (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2))) :=
          mul_le_mul_of_nonneg_left h (div_pos hn hm0).le
      _ = _ := e
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg exc_101 h_mem_1051.le) h_le_2611
  have h_lt_1181 : rea_106 (w (b 2)) = rea_106 (w (b 3)) := by rw [hb2, h_mem_2364]
  have hle_128 : rea_106 (w (exi_101 D b 1 2)) ≤ max (rea_106 (w (exi_101 D b 3 1)))
      (rea_106 (w 2) * rea_106 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D
      b q.1 q.2))) := by
    have e : exi_101 D b 1 2 = b 1 / b 3 * exi_101 D b 3 2 + b 2 / b 3 * exi_101 D b 1 3 := by
      unfold exi_101; field_simp; ring
    have u := rea_105 w (b 1 / b 3 * exi_101 D b 3 2) (b 2 / b 3 * exi_101 D b 1 3)
    rw [← e] at u
    simp only [map_mul, map_div₀, hm, h_lt_1181, div_self hn.ne', one_mul] at u
    rw [hanti 2 3, hanti 3 1] at u
    refine u.trans (max_le ?_ (le_max_left _ _))
    refine le_max_of_le_right ((mul_le_of_le_one_left (hnon _) h_le_2611).trans h_loc_6044)
  have hlo_114 : rea_106 (w (exi_101 D b 0 3)) ≤ max (rea_106 (w (exi_101 D b 3 1)))
      (rea_106 (w 2) * rea_106 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D
      b q.1 q.2))) := by
    have e : exi_101 D b 0 3 = b 0 / b 1 * exi_101 D b 1 3 + b 3 / b 1 * exi_101 D b 0 1 := by
      unfold exi_101; field_simp; ring
    have u := rea_105 w (b 0 / b 1 * exi_101 D b 1 3) (b 3 / b 1 * exi_101 D b 0 1)
    rw [← e] at u
    simp only [map_mul, map_div₀, hm, div_self hm0.ne', one_mul] at u
    rw [hanti 3 1] at u
    exact u.trans (max_le (le_max_left _ _) (le_max_of_le_right h_loc_21730))
  have h_loc_1488 : rea_106 (w (exi_101 D b 0 2)) ≤ max (rea_106 (w (exi_101 D b 3 1)))
      (rea_106 (w 2) * rea_106 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D
      b q.1 q.2))) := by
    have e : exi_101 D b 0 2 = b 0 / b 1 * exi_101 D b 1 2 + b 2 / b 1 * exi_101 D b 0 1 := by
      unfold exi_101; field_simp; ring
    have u := rea_105 w (b 0 / b 1 * exi_101 D b 1 2) (b 2 / b 1 * exi_101 D b 0 1)
    rw [← e] at u
    simp only [map_mul, map_div₀, hm, h_lt_1181, div_self hm0.ne', one_mul] at u
    exact u.trans (max_le hle_128 (le_max_of_le_right h_loc_21730))
  have h_loc_24894 : rea_106 (w (exi_101 D b 0 1)) ≤ max (rea_106 (w (exi_101 D b 3 1)))
      (rea_106 (w 2) * rea_106 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D
      b q.1 q.2))) :=
    le_max_of_le_right h_lt_370
  have h_le_4294 : rea_106 (w (exi_101 D b 2 3)) ≤ max (rea_106 (w (exi_101 D b 3 1)))
      (rea_106 (w 2) * rea_106 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D
      b q.1 q.2))) :=
    le_max_of_le_right h_loc_6044
  have h_le_5410 : rea_106 (w (exi_101 D b 3 1)) ≤ max (rea_106 (w (exi_101 D b 3 1)))
      (rea_106 (w 2) * rea_106 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D
      b q.1 q.2))) :=
    le_max_left _ _
  have hfin : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have key : ∀ i j : Fin 4,
      rea_106 (w (exi_101 D b i j)) ≤ max (rea_106 (w (exi_101 D b 3 1))) (rea_106
          (w 2) * rea_106 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2)))
          := by
    intro i j
    rcases hfin i with rfl | rfl | rfl | rfl <;> rcases hfin j with rfl | rfl | rfl | rfl
    all_goals first
      | (rw [hdiag, map_zero, map_zero]; exact le_max_of_le_left (hnon _))
      | assumption
      | (rw [hanti]; assumption)
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2))
  have hle_118 : rea_106 (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2)) ≤
      rea_106 (w (exi_101 D b 3 1)) := by
    have h := key q.1 q.2
    rw [show w (exi_101 D b q.1 q.2) = (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2))
        from hq.symm] at h
    rcases le_max_iff.mp h with h | h
    · exact h
    · linarith [mul_lt_mul_of_pos_right mem_base_of_mem_dvr_localizations h_mem_1051]
  exact
    le_antisymm (Finset.sup_le fun q _ => leo_102 (finite_criterion_of_specialization _) (finite_criterion_of_specialization _)
      ((rea_100 (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2))
        (Finset.mem_univ q))).trans hle_118))
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2)) (Finset.mem_univ (3, 1)))

theorem nor_107 (hR : Bou_100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : WeightedFiberEstimate 2 w δ) (finite_criterion_of_specialization : ∀ g, sum_109 (w g) = 0) (A : F) (h_loc_16639 : rea_106 (w A) = 1)
    (h_le_927 : rea_106 (w (A ^ 8 - 1)) ≤ rea_106 (w 2) ^ 2) :
    rea_106 (w (A ^ 4 - 1)) ≤ rea_106 (w 2) ∧
      rea_106 (w (δ (A ^ 8 - 1) / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1))) ≤ rea_106
          (w 2) := by
  have hnon : ∀ x : Γ, 0 ≤ rea_106 x := real_value_hom_nonneg
  have mem_base_of_mem_dvr_localizations : rea_106 (w 2) < 1 := by
    by_contra hc
    have h := leo_102 (finite_criterion_of_specialization 1) (finite_criterion_of_specialization 2) (by rw [map_one, map_one]; exact not_lt.mp hc)
    rw [map_one] at h
    exact absurd h2 (not_lt.mpr h)
  have exc_101 : 0 ≤ rea_106 (w 2) := hnon _
  have analytic_estimate_of_local_bounds : rea_106 (w 4) = rea_106 (w 2) ^ 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul, map_mul, sq]
  have hA1 : w (A - 1) < 1 := by
    by_contra hc
    have ha : 1 ≤ rea_106 (w (A - 1)) := by
      have h := rea_100 (not_lt.mp hc); rwa [map_one] at h
    have u1 := rea_107 w (A + 1) 2
    rw [show A + 1 - 2 = A - 1 by ring] at u1
    have p1 : 1 ≤ rea_106 (w (A + 1)) := by
      rcases le_max_iff.mp u1 with h | h <;> linarith
    have mem_subfield_of_algebraic_sequence := rea_107 w (A ^ 2 + 1) (2 * A)
    rw [show A ^ 2 + 1 - 2 * A = (A - 1) ^ 2 by ring,
      map_pow, map_pow, map_mul, map_mul, h_loc_16639, mul_one] at mem_subfield_of_algebraic_sequence
    have p2 : 1 ≤ rea_106 (w (A ^ 2 + 1)) := by
      rcases le_max_iff.mp mem_subfield_of_algebraic_sequence with h | h <;> nlinarith
    have u4 := rea_107 w (A ^ 4 + 1) (2 * A ^ 2)
    rw [show A ^ 4 + 1 - 2 * A ^ 2 =
        ((A - 1) * (A + 1)) ^ 2 by ring] at u4
    simp only [map_pow, map_mul, h_loc_16639, one_pow, mul_one] at u4
    have transpose_mul_form_eq_form_mul : 1 ≤ rea_106 (w (A ^ 4 + 1)) := by
      have : 1 ≤ (rea_106 (w (A - 1)) *
          rea_106 (w (A + 1))) ^ 2 := one_le_pow₀ (one_le_mul_of_one_le_of_one_le ha p1)
      rcases le_max_iff.mp u4 with h | h <;> nlinarith
    have differential_control_of_integrality : A ^ 8 - 1 = (A - 1) * (A + 1) * (A ^ 2 + 1) *
        (A ^ 4 + 1) := by ring
    rw [differential_control_of_integrality, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul] at h_le_927
    have bracket_quadratic_form_le := one_le_mul_of_one_le_of_one_le ha p1
    have definable_formula_exists_arrays := one_le_mul_of_one_le_of_one_le bracket_quadratic_form_le p2
    have eva_104 := one_le_mul_of_one_le_of_one_le definable_formula_exists_arrays transpose_mul_form_eq_form_mul
    nlinarith
  have h_loc_22436 : rea_106 (w (A - 1)) ≤ 1 := by
    have h := rea_100 hA1.le; rwa [map_one] at h
  have h_loc_11492 : rea_106 (w (A + 1)) ≤ 1 := by
    have u := rea_105 w (A - 1) 2
    rw [show A - 1 + 2 = A + 1 by ring] at u
    exact u.trans (max_le h_loc_22436 mem_base_of_mem_dvr_localizations.le)
  have hy : rea_106 (w (A ^ 4 - 1)) ≤ rea_106 (w 2) := by
    by_contra hc
    rw [not_le] at hc
    have u := rea_107 w (A ^ 4 - 1 + 2) 2
    rw [show A ^ 4 - 1 + 2 - 2 = A ^ 4 - 1 by ring] at u
    have p := (le_max_iff.mp u).resolve_right (not_le.mpr hc)
    rw [show A ^ 8 - 1 = (A ^ 4 - 1) * (A ^ 4 - 1 + 2) by ring,
      map_mul, map_mul] at h_le_927
    nlinarith
  have hE := (hR K F w δ h2 hap).2 A hA1
  have h_loc_3017 : rea_106 (w (δ (A ^ 8 - 1) / 2 - 4 * A ^ 7 * δ A -
      (A ^ 4 - 1))) ≤ rea_106 (w 2) := by
    have h := rea_100 hE
    rw [real_value_hom_max, real_value_hom_max, analytic_estimate_of_local_bounds,
      show A ^ 2 - 1 = (A - 1) * (A + 1) by ring,
      map_mul, map_mul, map_mul, map_mul] at h
    refine h.trans (max_le ?_ (max_le ?_ ?_))
    · have := mul_le_one₀ h_loc_22436 (hnon _) h_loc_11492
      nlinarith [hnon (w 2)]
    · nlinarith
    · nlinarith
  exact ⟨hy, h_loc_3017⟩

theorem wei_107 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : WeightedFiberEstimate 2 w δ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x ^ 8 * y) / (x ^ 8 * y) - 8 * (δ x / x) - δ y / y) ≤ w 2 := by
  have u := log_125 w δ hap (pow_ne_zero 8 hx) hy
  have v := wei_133 w δ hap hx 8
  have e : δ (x ^ 8 * y) / (x ^ 8 * y) - 8 * (δ x / x) - δ y / y =
      (δ (x ^ 8 * y) / (x ^ 8 * y) - δ (x ^ 8) / x ^ 8 - δ y / y) +
        (δ (x ^ 8) / x ^ 8 - ((8 : ℕ) : F) * (δ x / x)) := by
    push_cast; ring
  rw [e]
  exact Valuation.map_add_le _ u v

theorem nor_103 {t m n p s valuation_bound_polynomial_eval r a prime_value_eq_inv e2 spe_100 Q : ℝ} (exc_101 : 0 < t) (mem_base_of_mem_dvr_localizations : t < 1)
    (hm : 0 < m) (hn : 0 < n) (hmn : m ≤ n) (hp : 0 < p) (hr : r ≤ t)
    (hpe : valuation_bound_polynomial_eval ≤ t * (m / n * (p / n ^ 2)) ^ 2)
    (int_109 : (m / n) ^ 4 * (p / (m * n)) * s ≤ max valuation_bound_polynomial_eval ((m / n) ^ 4 * (p / (m * n)) ^ 2 * r))
    (h_lt_370 : prime_value_eq_inv ≤ t * (m / n) ^ 2 * p) (ha : a = prime_value_eq_inv / (m * m)) (intertwine_transformed_operator : e2 ≤ t) (h_loc_4200 : spe_100 ≤ t)
    (h_loc_19804 : 0 ≤ e2) (h_le_8534 : 0 ≤ spe_100)
    (hQ : Q ≤ max s (t ^ 2 * max (a * spe_100) (p / (m * n) * e2))) :
    m * m * n * Q / n ^ 3 ≤ t * (m / n) * (p / n ^ 2) := by
  have hl : 0 < p / (m * n) := by positivity
  have hμ : 0 < m / n := by positivity
  have e1 : t * (m / n * (p / n ^ 2)) ^ 2 = (m / n) ^ 4 * (p / (m * n)) * (t * (p / (m * n))) := by
    field_simp
  have hs' : s ≤ t * (p / (m * n)) := by
    have hpos : 0 < (m / n) ^ 4 * (p / (m * n)) := by positivity
    refine le_of_mul_le_mul_left (int_109.trans (max_le (hpe.trans e1.le) ?_)) hpos
    have : (m / n) ^ 4 * (p / (m * n)) ^ 2 * r = (m / n) ^ 4 * (p / (m * n)) * (p / (m * n) * r) :=
        by
      ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hr hl.le)
      hpos.le
  have ha' : a ≤ t * (p / (m * n)) := by
    rw [ha, div_le_iff₀ (by positivity)]
    refine h_lt_370.trans (le_of_sub_nonneg ?_)
    have e : t * (p / (m * n)) * (m * m) - t * (m / n) ^ 2 * p = t * p * m * (n - m) / n ^ 2 := by
      field_simp
    rw [e]
    have : 0 ≤ n - m := by linarith
    positivity
  have core_of_structural_hypotheses : 0 ≤ t * (p / (m * n)) := by positivity
  have h1 : a * spe_100 ≤ t * (p / (m * n)) :=
    (mul_le_mul ha' h_loc_4200 h_le_8534 core_of_structural_hypotheses).trans (mul_le_of_le_one_right core_of_structural_hypotheses mem_base_of_mem_dvr_localizations.le)
  have h2 : p / (m * n) * e2 ≤ t * (p / (m * n)) := by
    rw [mul_comm t]; exact mul_le_mul_of_nonneg_left intertwine_transformed_operator hl.le
  have h3 : t ^ 2 ≤ 1 := by nlinarith
  have hQ' : Q ≤ t * (p / (m * n)) := by
    refine hQ.trans (max_le hs' ?_)
    calc t ^ 2 * max (a * spe_100) (p / (m * n) * e2) ≤ 1 * (t * (p / (m * n))) :=
          mul_le_mul h3 (max_le h1 h2) (le_max_of_le_right (mul_nonneg hl.le h_loc_19804)) zero_le_one
      _ = _ := one_mul _
  calc m * m * n * Q / n ^ 3 ≤ m * m * n * (t * (p / (m * n))) / n ^ 3 := by gcongr
    _ = t * (m / n) * (p / n ^ 2) := by field_simp

theorem cor_103 (hR : Bou_100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (b : Fin 4 → F) (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (finite_criterion_of_specialization : ∀ g, sum_109 (w g) = 0)
    (hs : Com_101 D b) (hb2 : w (b 2) = n746359 w b) (h_mem_2364 : w (b 3) = n746359 w b) (hle_126 : Wro_100 D w δ b) :
    exi_136 D w δ b 2 ≤ w 2 * e721402 w b * f670928 D w b := by
  have eva_108 := hs.ne
  have analytic_polynomial_condition_of_special_linear := eva_108 0
  have hb1 := eva_108 1
  have h_loc_9720 := eva_108 2
  have h_loc_10692 := eva_108 3
  have h_loc_7101 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  obtain ⟨hnn, hnb, -, -⟩ := wro_111 D w δ b hs hle_126
  have hw : ∀ {x : F}, x ≠ 0 → w x ≠ 0 := fun hx => (Valuation.ne_zero_iff _).mpr hx
  have hpos : ∀ {x : F}, x ≠ 0 → 0 < rea_106 (w x) :=
    fun hx => rea_103 (hw hx)
  have hnon : ∀ x : Γ, 0 ≤ rea_106 x := real_value_hom_nonneg
  have mem_base_of_mem_dvr_localizations : rea_106 (w 2) < 1 := by
    by_contra hc
    have h := leo_102 (finite_criterion_of_specialization 1) (finite_criterion_of_specialization 2) (by rw [map_one, map_one]; exact not_lt.mp hc)
    rw [map_one] at h
    exact absurd h2 (not_lt.mpr h)
  have exc_101 : 0 < rea_106 (w 2) := hpos h_loc_7101
  have analytic_estimate_of_local_bounds : rea_106 (w 4) = rea_106 (w 2) ^ 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul, map_mul, sq]
  have hn : 0 < rea_106 (w (b 3)) := hpos h_loc_10692
  have hm0 : 0 < rea_106 (w (b 0)) := hpos analytic_polynomial_condition_of_special_linear
  have hm1 : 0 < rea_106 (w (b 1)) := hpos hb1
  have h_le_5681 : rea_106 (w (b 0)) ≤ rea_106 (w (b 3)) := by
    rw [h_mem_2364]
    exact rea_100 (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))
  have h_ne_zero_364 : e721402 w b ≠ 0 := qua_116 w b analytic_polynomial_condition_of_special_linear
  have h_le_1812 : rea_106 (w (loc_100 b)) ≤ rea_106 (w 2) ^ 2 *
      max (rea_106 (w (b 0))) (rea_106 (w (b 1))) ^ 8 := by
    have h := rea_100 hnb
    unfold o097893 e721402 at h
    rw [← h_mem_2364] at h
    simp only [map_div₀, map_mul, map_pow, real_value_hom_max, analytic_estimate_of_local_bounds] at h
    rw [div_pow, mul_div_assoc', div_le_div_iff_of_pos_right (pow_pos hn 8)] at h
    exact h
  have hm : rea_106 (w (b 1)) = rea_106 (w (b 0)) := by
    have e1 : b 1 ^ 8 = b 0 ^ 8 - loc_100 b := by unfold loc_100; ring
    have e0 : b 0 ^ 8 = b 1 ^ 8 + loc_100 b := by unfold loc_100; ring
    have u1 := rea_107 w (b 0 ^ 8) (loc_100 b)
    have u0 := rea_105 w (b 1 ^ 8) (loc_100 b)
    rw [← e1] at u1
    rw [← e0] at u0
    simp only [map_pow] at u1 u0
    rcases lt_trichotomy (rea_106 (w (b 0))) (rea_106 (w (b 1))) with h | h | h
    · exfalso
      have p := pow_lt_pow_left₀ h hm0.le (by norm_num : (8 : ℕ) ≠ 0)
      have q := (le_max_iff.mp u1).resolve_left (not_le.mpr p)
      rw [max_eq_right h.le] at h_le_1812
      have : rea_106 (w 2) ^ 2 < 1 := by nlinarith
      nlinarith [pow_pos hm1 8]
    · exact h.symm
    · exfalso
      have p := pow_lt_pow_left₀ h hm1.le (by norm_num : (8 : ℕ) ≠ 0)
      have q := (le_max_iff.mp u0).resolve_left (not_le.mpr p)
      rw [max_eq_left h.le] at h_le_1812
      have : rea_106 (w 2) ^ 2 < 1 := by nlinarith
      nlinarith [pow_pos hm0 8]
  rw [hm, max_self] at h_le_1812

  have h_loc_16639 : rea_106 (w (b 0 / b 1)) = 1 := by
    rw [map_div₀, map_div₀, hm, div_self hm0.ne']
  have h_loc_7519 : b 0 ^ 8 - b 1 ^ 8 ≠ 0 := sub_ne_zero.mpr hs.off.1
  have residue_coordinate_1 : (b 0 / b 1) ^ 8 - 1 = loc_100 b / b 1 ^ 8 := by unfold loc_100; field_simp
  have h_loc_24386 : (b 0 / b 1) ^ 8 - 1 ≠ 0 := by
    rw [residue_coordinate_1]; exact div_ne_zero h_loc_7519 (pow_ne_zero 8 hb1)
  have h_le_927 : rea_106 (w ((b 0 / b 1) ^ 8 - 1)) ≤ rea_106 (w 2) ^ 2 := by
    rw [residue_coordinate_1, map_div₀, map_div₀, map_pow, map_pow, hm, div_le_iff₀ (pow_pos hm0 8)]
    exact h_le_1812
  obtain ⟨hy, h_loc_3017⟩ := nor_107 (K := K) hR w δ h2 hap finite_criterion_of_specialization (b 0 / b 1) h_loc_16639 h_le_927
  have log_height_linear_family : b 1 / b 3 ≠ 0 := div_ne_zero hb1 h_loc_10692
  have he1 := wei_107 w δ hap log_height_linear_family h_loc_24386
  have intertwine_transformed_operator : w (δ (b 0) / b 0 - δ (b 0 / b 1) / (b 0 / b 1) - δ (b 1) / b 1) ≤ w 2 := by
    have u := log_125 w δ hap (div_ne_zero analytic_polynomial_condition_of_special_linear hb1) hb1
    rwa [div_mul_cancel₀ _ hb1] at u
  have h_loc_4200 : w (δ (b 1) / b 1 - δ (b 1 / b 3) / (b 1 / b 3) - δ (b 3) / b 3) ≤ w 2 := by
    have u := log_125 w δ hap log_height_linear_family h_loc_10692
    rwa [div_mul_cancel₀ _ h_loc_10692] at u

  have hsup := cen_100 D w b h2 finite_criterion_of_specialization hs hb2 h_mem_2364 hnn hm
  have h_loc_10206 : 0 < rea_106 (w (exi_101 D b 3 1)) := hpos (hs.mat_109 3 1 (by decide))
  have hlt : o097893 w b < e721402 w b ^ 8 := by
    by_contra hc
    have h := rea_100 ((not_lt.mp hc).trans hnb)
    rw [map_mul, map_pow, analytic_estimate_of_local_bounds] at h
    have hp := pow_pos (rea_103 h_ne_zero_364) 8
    have : rea_106 (w 2) ^ 2 < 1 := by nlinarith
    linarith [mul_lt_mul_of_pos_right this hp]
  unfold Wro_100 at hle_126
  have hz : w (valuation_center_1 D δ b) ^ 2 ≤ (w 2 * (e721402 w b * f670928 D w b) ^ 2) ^ 2 :=
    le_trans (by unfold distinguished_value_1; rw [if_pos hlt]; exact le_max_right _ _) hle_126
  have hem : rea_106 (e721402 w b) = rea_106 (w (b 0)) / rea_106 (w (b 3)) :=
      by
    unfold e721402; rw [← h_mem_2364, map_div₀, real_value_hom_max, hm, max_self]
  have hep : rea_106 (f670928 D w b) = rea_106 (w (exi_101 D b 3 1)) / rea_106 (w
      (b 3)) ^ 2 := by
    unfold f670928; rw [hsup, ← h_mem_2364, map_div₀, map_pow]
  have h_le_7924 : rea_106 (w (valuation_center_1 D δ b)) ≤ rea_106 (w 2) * (rea_106 (w (b
      0)) / rea_106 (w (b 3)) *
      (rea_106 (w (exi_101 D b 3 1)) / rea_106 (w (b 3)) ^ 2)) ^ 2 := by
    have h := rea_100 hz
    simp only [map_pow, map_mul, hem, hep] at h
    exact (pow_le_pow_iff_left₀ (hnon _) (mul_nonneg exc_101.le (sq_nonneg _)) two_ne_zero).mp h
  have h_le_5479 : rea_106 (w (exi_101 D b 0 1)) ≤ rea_106 (w 2) * (rea_106 (w (b
      0)) / rea_106 (w (b 3))) ^ 2 *
      rea_106 (w (exi_101 D b 3 1)) := by
    have h := rea_100 hnn
    unfold o153732 e721402 f670928 at h
    rw [hsup, ← h_mem_2364] at h
    simp only [map_div₀, map_mul, map_pow, real_value_hom_max, hm, max_self] at h
    rw [div_le_iff₀ (pow_pos hn 2)] at h
    refine (le_max_left _ _).trans (h.trans (le_of_eq ?_))
    field_simp
  have hL : rea_106 (w (lam D b)) = rea_106 (w (exi_101 D b 3 1)) / (rea_106
      (w (b 0)) * rea_106 (w (b 3))) := by
    unfold lam; simp only [map_div₀, map_mul, hm]
  have hα : rea_106 (w (exi_101 D b 1 0 / (b 0 * b 1))) =
      rea_106 (w (exi_101 D b 0 1)) / (rea_106 (w (b 0)) * rea_106 (w (b 0)))
          := by
    rw [show exi_101 D b 1 0 = -exi_101 D b 0 1 by unfold exi_101; ring]
    simp only [map_div₀, Valuation.map_neg, map_mul, hm]
  have h_loc_14060 := rea_100 he1
  have h_loc_17987 := rea_100 intertwine_transformed_operator
  have h_loc_12423 := rea_100 h_loc_4200
  have hI2 := cen_101 D δ b hb1 h_loc_10692 h_loc_7101 h_loc_7519
  have hI1 := min_102 D δ b analytic_polynomial_condition_of_special_linear hb1 h_loc_10692
  generalize 4 * symbol D δ (b 0 / b 1) (b 1 / b 3) = binary_relation_polynomials at hI1 hI2
  generalize δ ((b 0 / b 1) ^ 8 - 1) / 2 - 4 * (b 0 / b 1) ^ 7 * δ (b 0 / b 1) -
      ((b 0 / b 1) ^ 4 - 1) = E at hI2 h_loc_3017
  generalize δ ((b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1)) /
      ((b 1 / b 3) ^ 8 * ((b 0 / b 1) ^ 8 - 1)) - 8 * (δ (b 1 / b 3) / (b 1 / b 3)) -
      δ ((b 0 / b 1) ^ 8 - 1) / ((b 0 / b 1) ^ 8 - 1) = e1 at hI2 h_loc_14060
  generalize δ (b 0) / b 0 - δ (b 0 / b 1) / (b 0 / b 1) - δ (b 1) / b 1 = e2 at hI1 h_loc_17987
  generalize δ (b 1) / b 1 - δ (b 1 / b 3) / (b 1 / b 3) - δ (b 3) / b 3 = spe_100 at hI1 h_loc_12423
  have int_109 : rea_106 (w ((b 1 / b 3) ^ 4 * lam D b * (b 0 / b 1) ^ 8 * binary_relation_polynomials)) ≤
      max (rea_106 (w (valuation_center_1 D δ b))) (rea_106 (w ((b 1 / b 3) ^ 4 * lam D b ^ 2 *
        ((b 0 / b 1) ^ 4 - 1 + E + ((b 0 / b 1) ^ 8 - 1) * e1 / 2)))) := by
    have u := rea_107 w (valuation_center_1 D δ b) ((b 1 / b 3) ^ 4 * lam D b ^ 2 *
        ((b 0 / b 1) ^ 4 - 1 + E + ((b 0 / b 1) ^ 8 - 1) * e1 / 2))
    rw [hI2, add_sub_cancel_right] at u
    rwa [← hI2] at u
  have hRb : rea_106 (w ((b 0 / b 1) ^ 4 - 1 + E + ((b 0 / b 1) ^ 8 - 1) * e1 / 2)) ≤
      rea_106 (w 2) := by
    have u := rea_105 w ((b 0 / b 1) ^ 4 - 1 + E) (((b 0 / b 1) ^ 8 - 1) * e1 / 2)
    have v := rea_105 w ((b 0 / b 1) ^ 4 - 1) E
    have x : rea_106 (w (((b 0 / b 1) ^ 8 - 1) * e1 / 2)) ≤ rea_106 (w 2) := by
      rw [map_div₀, map_mul, map_div₀, map_mul, div_le_iff₀ exc_101]
      have := mul_le_mul h_le_927 h_loc_14060 (hnon _) (sq_nonneg _)
      nlinarith
    exact u.trans (max_le (v.trans (max_le hy h_loc_3017)) x)
  simp only [map_mul, map_pow, map_div₀, hm, hL, div_self hm0.ne', one_pow, mul_one] at int_109

  have hM : rea_106 (w (-binary_relation_polynomials + 4 * (exi_101 D b 1 0 / (b 0 * b 1) * spe_100 - lam D b * e2))) ≤
      max (rea_106 (w binary_relation_polynomials)) (rea_106 (w 2) ^ 2 * max (rea_106 (w (exi_101 D b
          1 0 / (b 0 * b 1))) *
        rea_106 (w spe_100)) (rea_106 (w (lam D b)) * rea_106 (w e2))) := by
    have u := rea_105 w (-binary_relation_polynomials) (4 * (exi_101 D b 1 0 / (b 0 * b 1) * spe_100 - lam D b * e2))
    have v := rea_107 w (exi_101 D b 1 0 / (b 0 * b 1) * spe_100) (lam D b * e2)
    simp only [Valuation.map_neg, map_mul, analytic_estimate_of_local_bounds] at u
    simp only [map_mul] at v
    exact u.trans (max_le_max le_rfl (mul_le_mul_of_nonneg_left v (sq_nonneg _)))
  rw [hα, hL] at hM
  unfold exi_136 e721402 f670928
  rw [hsup, ← h_mem_2364]
  refine leo_102 (zer_100 (finite_criterion_of_specialization _) (sum_106 (finite_criterion_of_specialization _) 3))
    (sum_108 (sum_108 (finite_criterion_of_specialization 2) (zer_100
      (coo_110 (finite_criterion_of_specialization _) (finite_criterion_of_specialization _)) (finite_criterion_of_specialization _))) (zer_100 (finite_criterion_of_specialization _)
        (sum_106 (finite_criterion_of_specialization _) 2))) ?_
  rw [hI1]
  simp only [map_div₀, map_mul, map_pow, real_value_hom_max, hm, max_self]
  exact nor_103 exc_101 mem_base_of_mem_dvr_localizations hm0 hn h_le_5681 h_loc_10206 hRb h_le_7924 int_109 h_le_5479 rfl h_loc_17987 h_loc_12423
    (hnon _) (hnon _) hM

theorem wei_129 (hR : Bou_100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (finite_criterion_of_specialization : ∀ g, sum_109 (w g) = 0) (hs : Com_101 D b)
    (hb2 : w (b 2) = n746359 w b) (h_mem_2364 : w (b 3) = n746359 w b) (hle_126 : Wro_100 D w δ b) :
    exi_136 D w δ b 2 ≤ w 2 * e721402 w b * f670928 D w b := by
  exact cor_103 hR D w δ b h2 hap finite_criterion_of_specialization hs hb2 h_mem_2364 hle_126

theorem val_182 {F : Type} [Field F] (w : Valuation F Γ) {s t r x y z : F} {c : Γ}
    (hc : c ≠ 0) (h : s * x = t * y + r * z) (hs : w s = c) (ht : w t = c) (hr : w r = c) :
    w x ≤ max (w y) (w z) := by
  have h1 := w.map_add (t * y) (r * z)
  rw [← h, w.map_mul, w.map_mul, w.map_mul, hs, ht, hr, ← mul_max] at h1
  exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr hc)).mp h1

theorem sec_106 {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (hs : Com_101 D b)
    (hu : ∀ i, w (b i) = n746359 w b) (h2 : w 2 < 1) (hnn : o153732 D w b ≤ w 2 * f670928 D w b) :
    w (exi_101 D b 3 1) = f670928 D w b * n746359 w b ^ 2 := by
  have form_nonneg_of_mem : n746359 w b ≠ 0 := max_121 w b (hs.ne 0)
  have hn2 : n746359 w b ^ 2 ≠ 0 := pow_ne_zero 2 form_nonneg_of_mem
  obtain ⟨M, hM⟩ : ∃ M, M = Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2) :=
    ⟨_, rfl⟩
  have hE : f670928 D w b * n746359 w b ^ 2 = M := by rw [f670928, div_mul_cancel₀ _ hn2, hM]
  rw [hE]
  have first_period_eq : M ≠ 0 := by
    rw [← hE]
    exact mul_ne_zero (inv_102 D w b (hs.ne 0) (hs.mat_109 0 1 (by decide))) hn2
  have hle : ∀ i j, w (exi_101 D b i j) ≤ M := fun i j => by
    rw [hM]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2)) (Finset.mem_univ (i, j))
  refine le_antisymm (hle 3 1) ?_
  by_contra h_loc_6654
  have hlt := not_le.mp h_loc_6654
  have eval2_smul_of_is_homogeneous : max (w (exi_101 D b 0 1)) (w (exi_101 D b 2 3)) ≤ w 2 * M := by
    have h := hnn
    rw [o153732, div_le_iff₀ (zero_lt_iff.mpr hn2), mul_assoc, hE] at h
    exact h
  have h_ne_209 : w 2 * M < M := mul_lt_of_lt_one_left (zero_lt_iff.mpr first_period_eq) h2
  have hei_103 : w (exi_101 D b 0 1) < M := lt_of_le_of_lt (le_trans (le_max_left _ _) eval2_smul_of_is_homogeneous) h_ne_209
  have h23 : w (exi_101 D b 2 3) < M := lt_of_le_of_lt (le_trans (le_max_right _ _) eval2_smul_of_is_homogeneous) h_ne_209
  have hlo_119 : ∀ i j, w (exi_101 D b j i) = w (exi_101 D b i j) := fun i j => by
    rw [show exi_101 D b j i = -exi_101 D b i j by unfold exi_101; ring, w.map_neg]
  have hQ : b 0 ^ 8 - b 1 ^ 8 - b 2 ^ 8 + b 3 ^ 8 = 0 := by linear_combination hs.eq
  have hS : b 0 ^ 7 * D (b 0) - b 1 ^ 7 * D (b 1) - b 2 ^ 7 * D (b 2) + b 3 ^ 7 * D (b 3) = 0 := by
    have h := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at h
    norm_num at h
    have h_loc_9582 : (8 : F) ≠ 0 := by norm_num
    have h' : (8 : F) * (b 0 ^ 7 * D (b 0) - b 1 ^ 7 * D (b 1) - b 2 ^ 7 * D (b 2) +
        b 3 ^ 7 * D (b 3)) = 0 := by linear_combination h
    exact (mul_eq_zero.mp h').resolve_left h_loc_9582
  have hc : ∀ i, w (b i ^ 7) = n746359 w b ^ 7 := fun i => by rw [w.map_pow, hu i]
  have uniform_point_valuation_bound : ∀ i, w (-(b i ^ 7)) = n746359 w b ^ 7 := fun i => by rw [w.map_neg, hc i]
  have h_loc_15466 : n746359 w b ^ 7 ≠ 0 := pow_ne_zero 7 form_nonneg_of_mem
  have h_le_6153 : w (exi_101 D b 3 0) < M := by
    have e : b 0 ^ 7 * exi_101 D b 3 0 = b 1 ^ 7 * exi_101 D b 3 1 + b 2 ^ 7 * exi_101 D b 3 2 := by
      unfold exi_101; linear_combination b 3 * hS - D (b 3) * hQ
    refine lt_of_le_of_lt (val_182 w h_loc_15466 e (hc 0) (hc 1) (hc 2)) (max_lt hlt ?_)
    rw [hlo_119]; exact h23
  have h_ne_143 : w (exi_101 D b 0 2) < M := by
    have e : b 2 ^ 7 * exi_101 D b 0 2 = b 3 ^ 7 * exi_101 D b 0 3 + -(b 1 ^ 7) * exi_101 D b 0 1 := by
      unfold exi_101; linear_combination -(b 0) * hS + D (b 0) * hQ
    refine lt_of_le_of_lt (val_182 w h_loc_15466 e (hc 2) (hc 3) (uniform_point_valuation_bound 1)) (max_lt ?_ hei_103)
    rw [hlo_119]; exact h_le_6153
  have h12 : w (exi_101 D b 1 2) < M := by
    have e : b 2 ^ 7 * exi_101 D b 1 2 = b 3 ^ 7 * exi_101 D b 1 3 + b 0 ^ 7 * exi_101 D b 1 0 := by
      unfold exi_101; linear_combination -(b 1) * hS + D (b 1) * hQ
    refine lt_of_le_of_lt (val_182 w h_loc_15466 e (hc 2) (hc 3) (hc 0)) (max_lt ?_ ?_)
    · rw [hlo_119]; exact hlt
    · rw [hlo_119]; exact hei_103
  have hdiag : ∀ i, w (exi_101 D b i i) < M := fun i => by
    rw [show exi_101 D b i i = 0 by unfold exi_101; ring, w.map_zero]; exact zero_lt_iff.mpr first_period_eq
  have szp_100 : ∀ i j, w (exi_101 D b i j) < M := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact hdiag _ | exact hei_103 | exact h_ne_143 | exact h12 | exact h23 | exact h_le_6153 | exact hlt
      | (rw [hlo_119]; exact hei_103) | (rw [hlo_119]; exact h_ne_143) | (rw [hlo_119]; exact h12)
      | (rw [hlo_119]; exact h23) | (rw [hlo_119]; exact h_le_6153) | (rw [hlo_119]; exact hlt)
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2))
  have := szp_100 q.1 q.2
  rw [← hq, ← hM] at this
  exact lt_irrefl _ this


theorem cor_107 (hR : Bou_100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (finite_criterion_of_specialization : ∀ g, sum_109 (w g) = 0) (hs : Com_101 D b)
    (hu : ∀ i, w (b i) = n746359 w b) (hle_126 : Wro_100 D w δ b) :
    exi_136 D w δ b 0 ≤ w 2 * f670928 D w b := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨h_arg_7781, h_arg_5531, -, -⟩ := wro_111 D w δ b hs hle_126
  have form_nonneg_of_mem : n746359 w b ≠ 0 := max_121 w b (hs.ne 0)
  have hem : e721402 w b = 1 := by rw [e721402, hu 0, hu 1, max_self, div_self form_nonneg_of_mem]
  simp only [hem, one_pow, mul_one] at h_arg_7781 h_arg_5531
  have hP := sec_106 D w b hs hu h2 h_arg_7781
  have h_loc_1940 : f670928 D w b ≠ 0 := inv_102 D w b (hs.ne 0) (hs.mat_109 0 1 (by decide))
  obtain ⟨n, hn⟩ : ∃ n, n746359 w b = n := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, f670928 D w b = E := ⟨_, rfl⟩
  have hw : ∀ i, w (b i) = n := fun i => (hu i).trans hn
  rw [hn] at form_nonneg_of_mem
  rw [hE] at h_loc_1940 h_arg_7781 hP
  rw [hn] at hP
  have hn2 : n ^ 2 ≠ 0 := pow_ne_zero 2 form_nonneg_of_mem
  have h_le_6587 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr two_ne_zero
  have h21 : w 2 ≤ 1 := h2.le
  have h4 : w 4 = w 2 ^ 2 := by rw [← w.map_pow]; norm_num
  have h_loc_9582 : w 8 = w 2 ^ 3 := by rw [← w.map_pow]; norm_num
  have h42 : w 4 ≤ w 2 := by rw [h4, sq]; exact mul_le_of_le_one_left zero_le h21
  have h_loc_11540 : w 4 < 1 := lt_of_le_of_lt h42 h2
  have h_le_7847 : w (exi_101 D b 3 2) ≤ w 2 * E * n ^ 2 := by
    have h := h_arg_7781
    rw [o153732, hn, div_le_iff₀ (zero_lt_iff.mpr hn2)] at h
    rw [show exi_101 D b 3 2 = -exi_101 D b 2 3 by unfold exi_101; ring, w.map_neg]
    exact le_trans (le_max_right _ _) h
  obtain ⟨u, hu'⟩ : ∃ u, u = b 1 / b 3 := ⟨_, rfl⟩
  obtain ⟨v, hv'⟩ : ∃ v, v = b 2 / b 3 := ⟨_, rfl⟩
  have h_mem_2364 : b 3 ≠ 0 := hs.ne 3
  have hwu : w u = 1 := by rw [hu', w.map_div, hw 1, hw 3, div_self form_nonneg_of_mem]
  have hwv : w v = 1 := by rw [hv', w.map_div, hw 2, hw 3, div_self form_nonneg_of_mem]
  have h_loc_14607 : D u = exi_101 D b 3 1 / b 3 ^ 2 := by
    rw [hu', Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, exi_101]
    field_simp
  have h_loc_17076 : D v = exi_101 D b 3 2 / b 3 ^ 2 := by
    rw [hv', Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, exi_101]
    field_simp
  have h_loc_8243 : w (D u) = E := by
    rw [h_loc_14607, w.map_div, w.map_pow, hP, hw 3, mul_div_cancel_right₀ _ hn2]
  have h_le_1712 : w (D v) ≤ w 2 * E := by
    rw [h_loc_17076, w.map_div, w.map_pow, hw 3, div_le_iff₀ (zero_lt_iff.mpr hn2)]
    exact h_le_7847
  obtain ⟨W, hW'⟩ : ∃ W, W = v ^ 8 - 1 := ⟨_, rfl⟩
  have hbe : loc_100 b = W * b 3 ^ 8 := by
    rw [loc_100, hW', hv', div_pow, sub_mul, div_mul_cancel₀ _ (pow_ne_zero 8 h_mem_2364), one_mul]
    linear_combination hs.eq
  have h_ne_zero_699 : W ≠ 0 := by
    have h : loc_100 b ≠ 0 := sub_ne_zero.mpr hs.off.1
    rw [hbe] at h
    exact left_ne_zero_of_mul h
  have h_loc_7434 : w W ≤ w 4 := by
    have h := h_arg_5531
    rw [o097893, hbe, w.map_mul, w.map_pow, hw 3, hn, mul_div_cancel_right₀ _ (pow_ne_zero 8 form_nonneg_of_mem)] at h
    exact h
  have h_le_4453 : w (valuation_center_1 D δ b) ≤ w 2 * E ^ 2 := by
    have hd := hle_126
    unfold Wro_100 distinguished_value_1 at hd
    have h_le_5839 : o097893 w b < e721402 w b ^ 8 := by rw [hem, one_pow]; exact lt_of_le_of_lt h_arg_5531 h_loc_11540
    rw [if_pos h_le_5839, hem, one_mul, hE] at hd
    exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp (le_trans (le_max_right _ _) hd)
  obtain ⟨Y, hY'⟩ : ∃ Y, Y = δ W * D u - δ u * D W := ⟨_, rfl⟩
  have hu0 : u ≠ 0 := by rw [← (Valuation.ne_zero_iff w), hwu]; exact one_ne_zero
  have valuation_polynomial_data : b 1 = u * b 3 := by rw [hu', div_mul_cancel₀ _ h_mem_2364]
  have h_loc_6760 : valuation_center_1 D δ b = exi_101 D b 3 1 * Y / (2 * u ^ 6 * b 3 ^ 2) := by
    have hg : loc_100 b / b 3 ^ 8 = W := by rw [hbe, mul_div_cancel_right₀ _ (pow_ne_zero 8 h_mem_2364)]
    rw [valuation_center_1, hg, ← hu', symbol, lam, hbe, hY', valuation_polynomial_data]
    field_simp
  have h_loc_9693 : w Y ≤ w 2 ^ 2 * E := by
    have h := h_le_4453
    rw [h_loc_6760, w.map_div, w.map_mul, w.map_mul, w.map_mul, w.map_pow, w.map_pow, hwu, hP, hw 3,
      one_pow, mul_one, div_le_iff₀ (zero_lt_iff.mpr (mul_ne_zero h_le_6587 hn2))] at h
    have key : (E * n ^ 2) * w Y ≤ (E * n ^ 2) * (w 2 ^ 2 * E) := by
      calc (E * n ^ 2) * w Y = E * n ^ 2 * w Y := rfl
        _ ≤ w 2 * E ^ 2 * (w 2 * n ^ 2) := h
        _ = (E * n ^ 2) * (w 2 ^ 2 * E) := by simp only [sq]; ac_rfl
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (mul_ne_zero h_loc_1940 hn2))).mp key
  have hv1 : w (v - 1) < 1 := by
    by_contra hc0
    have hc := not_lt.mp hc0
    have h1 : w (v - 1) = 1 := by
      refine le_antisymm ?_ hc
      have := w.map_sub v 1
      rwa [hwv, w.map_one, max_self] at this
    have ha : w (v + 1) = 1 := by
      rw [show v + 1 = (v - 1) + 2 by ring, w.map_add_eq_of_lt_left (by rw [h1]; exact h2), h1]
    have hb : w (v ^ 2 + 1) = 1 := by
      rw [show v ^ 2 + 1 = (v - 1) * (v + 1) + 2 by ring,
        w.map_add_eq_of_lt_left (by rw [w.map_mul, h1, ha, one_mul]; exact h2), w.map_mul, h1, ha,
        one_mul]
    have hlo_110 : w (v ^ 4 + 1) = 1 := by
      rw [show v ^ 4 + 1 = (v - 1) * (v + 1) * (v ^ 2 + 1) + 2 by ring,
        w.map_add_eq_of_lt_left
          (by rw [w.map_mul, w.map_mul, h1, ha, hb, one_mul, one_mul]; exact h2),
        w.map_mul, w.map_mul, h1, ha, hb, one_mul, one_mul]
    have h' : w W = 1 := by
      rw [hW', show v ^ 8 - 1 = (v - 1) * (v + 1) * (v ^ 2 + 1) * (v ^ 4 + 1) by ring, w.map_mul,
        w.map_mul, w.map_mul, h1, ha, hb, hlo_110, one_mul, one_mul, one_mul]
    rw [h'] at h_loc_7434
    exact absurd h_loc_7434 (not_le.mpr h_loc_11540)
  have h_le_755 : w (v ^ 4 - 1) ≤ w 2 := by
    by_contra hc0
    have hc := not_le.mp hc0
    have hp : w (v ^ 4 + 1) = w (v ^ 4 - 1) := by
      rw [show v ^ 4 + 1 = (v ^ 4 - 1) + 2 by ring]
      exact w.map_add_eq_of_lt_left hc
    have h' : w W = w (v ^ 4 - 1) ^ 2 := by
      rw [hW', show v ^ 8 - 1 = (v ^ 4 - 1) * (v ^ 4 + 1) by ring, w.map_mul, hp, sq]
    have hlt : w 2 ^ 2 < w (v ^ 4 - 1) ^ 2 := pow_lt_pow_left₀ hc zero_le two_ne_zero
    rw [← h', ← h4] at hlt
    exact absurd h_loc_7434 (not_le.mpr hlt)
  obtain ⟨-, h_loc_13832⟩ := hR K F w δ h2 hap
  have hr := h_loc_13832 v hv1
  rw [← hW'] at hr
  obtain ⟨r, hr'⟩ : ∃ r, r = δ W / 2 - 4 * v ^ 7 * δ v - (v ^ 4 - 1) := ⟨_, rfl⟩
  rw [← hr'] at hr
  have hwr : w r ≤ w 2 := by
    refine le_trans hr (max_le ?_ (max_le h42 (le_trans h_loc_7434 h42)))
    rw [w.map_mul]
    refine mul_le_of_le_one_right zero_le ?_
    have := w.map_sub (v ^ 2) 1
    rwa [w.map_pow, hwv, one_pow, w.map_one, max_self] at this
  have hsum : w (v ^ 4 - 1 + r) ≤ w 2 := w.map_add_le h_le_755 hwr
  obtain ⟨X, hX'⟩ : ∃ X, X = D u * δ v - D v * δ u := ⟨_, rfl⟩
  have h_lt_850 : δ W = 2 * (r + 4 * v ^ 7 * δ v + (v ^ 4 - 1)) := by
    rw [hr']; field_simp; ring
  have h_loc_2549 : D W = 8 * v ^ 7 * D v := by
    rw [hW', map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    norm_num
    ring
  have local_valuation_transfer_of_variable_family : 8 * v ^ 7 * X = Y - 2 * (v ^ 4 - 1 + r) * D u := by
    rw [hX', hY', h_lt_850, h_loc_2549]; ring
  have h_mem_432 : w 2 * w X ≤ E := by
    have h := w.map_sub Y (2 * (v ^ 4 - 1 + r) * D u)
    rw [← local_valuation_transfer_of_variable_family, w.map_mul, w.map_mul, w.map_pow, hwv, one_pow, mul_one, h_loc_9582, w.map_mul, w.map_mul,
      h_loc_8243] at h
    have h' : w 2 ^ 2 * (w 2 * w X) ≤ w 2 ^ 2 * E := by
      calc w 2 ^ 2 * (w 2 * w X) = w 2 ^ 3 * w X := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ max (w Y) (w 2 * w (v ^ 4 - 1 + r) * E) := h
        _ ≤ w 2 ^ 2 * E := by
          refine max_le h_loc_9693 ?_
          rw [sq]
          exact mul_le_mul' (mul_le_mul' le_rfl hsum) le_rfl
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 2 h_le_6587))).mp h'
  obtain ⟨e1, h_lt_922⟩ : ∃ e, e = δ (b 1) - u * δ (b 3) - b 3 * δ u := ⟨_, rfl⟩
  obtain ⟨e2, h_loc_21604⟩ : ∃ e, e = δ (b 2) - v * δ (b 3) - b 3 * δ v := ⟨_, rfl⟩
  have h_le_6761 : w e1 ≤ w 2 * n := by
    have h := hap.mul u (b 3)
    rw [← valuation_polynomial_data, ← h_lt_922, hwu, hw 3, one_mul] at h
    exact h
  have hvb : b 2 = v * b 3 := by rw [hv', div_mul_cancel₀ _ h_mem_2364]
  have h_le_4800 : w e2 ≤ w 2 * n := by
    have h := hap.mul v (b 3)
    rw [← hvb, ← h_loc_21604, hwv, hw 3, one_mul] at h
    exact h
  have stable_subspace_of_commuting_span : row_100 D b (δ ∘ b) 0 = b 3 ^ 3 * X + b 3 ^ 2 * (D u * e2 - D v * e1) := by
    rw [hX', h_lt_922, h_loc_21604, h_loc_14607, h_loc_17076]
    subst hu' hv'
    unfold row_100 exi_101
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Fin.succAbove_zero, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    rw [show (Fin.succ (2 : Fin 3) : Fin 4) = 3 from rfl]
    field_simp
    ring
  have double_block_equiv_1 : w 2 * E * (w 2 * n) ≤ E * (w 2 * n) := by
    rw [mul_assoc]
    exact mul_le_of_le_one_left zero_le h21
  have polynomial_relation_iff : w (D u * e2 - D v * e1) ≤ E * (w 2 * n) := by
    refine w.map_sub_le ?_ ?_
    · rw [w.map_mul, h_loc_8243]; exact mul_le_mul' le_rfl h_le_4800
    · rw [w.map_mul]
      exact le_trans (mul_le_mul' h_le_1712 h_le_6761) double_block_equiv_1
  rw [hE]
  unfold exi_136 m768693
  rw [hn, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 3 form_nonneg_of_mem)), stable_subspace_of_commuting_span, w.map_mul]
  have hmax := w.map_add (b 3 ^ 3 * X) (b 3 ^ 2 * (D u * e2 - D v * e1))
  refine le_trans (mul_le_mul' le_rfl hmax) ?_
  rw [mul_max]
  refine max_le ?_ ?_
  · rw [w.map_mul, w.map_pow, hw 3, h4]
    calc w 2 ^ 2 * (n ^ 3 * w X) = w 2 * n ^ 3 * (w 2 * w X) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ w 2 * n ^ 3 * E := mul_le_mul' le_rfl h_mem_432
      _ = w 2 * E * n ^ 3 := by ac_rfl
  · rw [w.map_mul, w.map_pow, hw 3, h4]
    calc w 2 ^ 2 * (n ^ 2 * w (D u * e2 - D v * e1)) ≤ w 2 ^ 2 * (n ^ 2 * (E * (w 2 * n))) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl polynomial_relation_iff)
      _ = w 2 ^ 2 * (w 2 * E * n ^ 3) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ w 2 * E * n ^ 3 := mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le h21)

theorem val_165 {F : Type} [Field F] (w : Valuation F Γ) {p q r X Y Z : F}
    (hp : w p ≠ 0) (hq : w q ≤ w p) (hr : w r ≤ w p) (h : p * X = q * Y + r * Z) :
    w X ≤ max (w Y) (w Z) := by
  have h1 : w p * w X ≤ w p * max (w Y) (w Z) := by
    rw [← map_mul, h]
    refine (w.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul]; exact mul_le_mul' hq (le_max_left _ _)
    · rw [map_mul]; exact mul_le_mul' hr (le_max_right _ _)
  have h2 := mul_le_mul' (le_refl (w p)⁻¹) h1
  rwa [inv_mul_cancel_left₀ hp, inv_mul_cancel_left₀ hp] at h2

theorem wro_110 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (i j : Fin 4) :
    w (exi_101 D b j i) = w (exi_101 D b i j) := by
  have e : exi_101 D b j i = -exi_101 D b i j := by simp only [exi_101]; ring
  rw [e, Valuation.map_neg]

theorem coe_101 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b c : Fin 4 → F) :
    exi_101 D b 3 1 * row_100 D b c 1 = exi_101 D b 3 0 * row_100 D b c 0 + exi_101 D b 3 2 * row_100 D b c 2 ∧
      exi_101 D b 1 3 * row_100 D b c 3 = exi_101 D b 1 0 * row_100 D b c 0 + exi_101 D b 1 2 * row_100 D b c 2 := by
  simp only [exi_101, row_100, Matrix.det_fin_three, Matrix.of_apply]
  simp [Fin.succAbove]
  constructor <;> ring

theorem val_136 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (i j k : Fin 4)
    (h : w (row_100 D b (δ ∘ b) k) ≤
      max (w (row_100 D b (δ ∘ b) i)) (w (row_100 D b (δ ∘ b) j))) :
    exi_136 D w δ b k ≤ max (exi_136 D w δ b i) (exi_136 D w δ b j) := by
  have key : ∀ l, exi_136 D w δ b l = w 4 * w (row_100 D b (δ ∘ b) l) * (n746359 w b ^ 3)⁻¹ := fun l => by
    simp only [exi_136, m768693, map_mul, div_eq_mul_inv]
  rw [key, key, key]
  rcases le_max_iff.mp h with h | h
  · exact le_max_of_le_left (mul_le_mul' (mul_le_mul' (le_refl _) h) (le_refl _))
  · exact le_max_of_le_right (mul_le_mul' (mul_le_mul' (le_refl _) h) (le_refl _))

theorem bal_103 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hs : Com_101 D b)
    (hu : ∀ i, w (b i) = n746359 w b) (hnn : o153732 D w b < f670928 D w b) :
    exi_136 D w δ b 1 ≤ max (exi_136 D w δ b 0) (exi_136 D w δ b 2) ∧
      exi_136 D w δ b 3 ≤ max (exi_136 D w δ b 0) (exi_136 D w δ b 2) := by
  have hu0 : n746359 w b ≠ 0 := by rw [← hu 0]; exact (Valuation.ne_zero_iff w).mpr (hs.ne 0)
  have hbu : ∀ i j, w (b i) ≤ w (b j) := fun i j => by rw [hu i, hu j]
  have admissible_forms_criterion : ∀ i, w (b i) ≠ 0 := fun i => by rw [hu i]; exact hu0
  have ope_100 := wro_110 D w b
  set s := max (w (exi_101 D b 0 1)) (w (exi_101 D b 2 3)) with h_arg_4937
  set S := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2) with h_arg_6805
  have hsS : s < S := by
    by_contra c
    rw [not_lt] at c
    have : f670928 D w b ≤ o153732 D w b := by
      simp only [f670928, o153732, div_eq_mul_inv]
      exact mul_le_mul' c (le_refl _)
    exact absurd hnn (not_lt.mpr this)
  have h_loc_5483 : w (exi_101 D b 0 3) ≤ max (w (exi_101 D b 1 3)) s := by
    refine (val_165 w (admissible_forms_criterion 1) (hbu 0 1) (hbu 3 1) (q := b 0) (r := b 3)
      (Y := exi_101 D b 1 3) (Z := exi_101 D b 0 1) (by simp only [exi_101]; ring)).trans ?_
    exact max_le_max (le_refl _) (le_max_left _ _)
  have h12 : w (exi_101 D b 1 2) ≤ max (w (exi_101 D b 1 3)) s := by
    refine (val_165 w (admissible_forms_criterion 3) (hbu 2 3) (hbu 1 3) (q := b 2) (r := b 1)
      (Y := exi_101 D b 1 3) (Z := exi_101 D b 3 2) (by simp only [exi_101]; ring)).trans ?_
    rw [ope_100 2 3]
    exact max_le_max (le_refl _) (le_max_right _ _)
  have h_ne_143 : w (exi_101 D b 0 2) ≤ max (w (exi_101 D b 1 3)) s := by
    refine (val_165 w (admissible_forms_criterion 3) (hbu 2 3) (hbu 0 3) (q := b 2) (r := b 0)
      (Y := exi_101 D b 0 3) (Z := exi_101 D b 3 2) (by simp only [exi_101]; ring)).trans ?_
    rw [ope_100 2 3]
    exact max_le h_loc_5483 (le_max_of_le_right (le_max_right _ _))
  have hei_103 : w (exi_101 D b 0 1) ≤ max (w (exi_101 D b 1 3)) s :=
    le_max_of_le_right (le_max_left _ _)
  have h23 : w (exi_101 D b 2 3) ≤ max (w (exi_101 D b 1 3)) s :=
    le_max_of_le_right (le_max_right _ _)
  have h13 : w (exi_101 D b 1 3) ≤ max (w (exi_101 D b 1 3)) s := le_max_left _ _
  have hdiag : ∀ i, w (exi_101 D b i i) = 0 := fun i => by simp [exi_101]
  have szp_100 : ∀ i j, w (exi_101 D b i j) ≤ max (w (exi_101 D b 1 3)) s := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue] <;>
      first
      | exact hei_103 | exact h23 | exact h13 | exact h_loc_5483 | exact h12 | exact h_ne_143
      | (rw [ope_100]; first | exact hei_103 | exact h23 | exact h13 | exact h_loc_5483 | exact h12 | exact h_ne_143)
      | (rw [hdiag]; exact zero_le)
  have h_le_7875 : S ≤ max (w (exi_101 D b 1 3)) s := Finset.sup_le fun q _ => szp_100 q.1 q.2
  have h_le_5141 : S ≤ w (exi_101 D b 1 3) := by
    rcases le_max_iff.mp h_le_7875 with h | h
    · exact h
    · exact absurd (hsS.trans_le h) (lt_irrefl _)
  have hle : ∀ i j, w (exi_101 D b i j) ≤ w (exi_101 D b 1 3) := fun i j =>
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2))
      (Finset.mem_univ (i, j))).trans h_le_5141
  have hP0 : w (exi_101 D b 1 3) ≠ 0 := ((zero_le.trans_lt hsS).trans_le h_le_5141).ne'
  obtain ⟨e1, spe_100⟩ := coe_101 D b (δ ∘ b)
  have m1 := val_165 w (by rw [ope_100]; exact hP0) (by rw [ope_100 1 3]; exact hle 3 0)
    (by rw [ope_100 1 3]; exact hle 3 2) e1
  have ad_cube_apply_eq_ad_apply := val_165 w hP0 (hle 1 0) (hle 1 2) spe_100
  exact ⟨val_136 D w δ b 0 2 1 m1, val_136 D w δ b 0 2 3 ad_cube_apply_eq_ad_apply⟩

theorem val_161 {F : Type} [Field F] (w : Valuation F Γ) {x y u v : F} {P N : Γ}
    (hx : w x ≤ P) (hy : w y = P) (hu : w u = N) (wed_100 : w v = N) (hN : N ≠ 0)
    (hz : w (u * x - v * y) < N * P) : w x = P := by
  by_contra eva_108
  have hlt : w x < P := lt_of_le_of_ne hx eva_108
  have h1 : w (u * x) < w (v * y) := by
    rw [map_mul, map_mul, hu, wed_100, hy]
    exact mul_lt_mul_of_pos_left hlt (zero_lt_iff.mpr hN)
  rw [w.map_sub_eq_of_lt_right h1, map_mul, wed_100, hy] at hz
  exact lt_irrefl _ hz

theorem max_122 {F : Type} [Field F] (w : Valuation F Γ) {z y : F} {E : Γ}
    (hz : w z ≤ E) : max (w (z + y)) E = max (w y) E := by
  apply le_antisymm
  · refine max_le ?_ (le_max_right _ _)
    exact (w.map_add z y).trans (max_le (hz.trans (le_max_right _ _)) (le_max_left _ _))
  · refine max_le ?_ (le_max_right _ _)
    have : w y = w ((z + y) - z) := by rw [add_sub_cancel_left]
    rw [this]
    exact (w.map_sub _ _).trans (max_le (le_max_left _ _) (hz.trans (le_max_right _ _)))

theorem coe_115 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hs : Com_101 D b) (h2 : (2 : F) ≠ 0) :
    b 1 * b 2 ^ 7 * exi_101 D b 2 3 - b 0 ^ 7 * b 3 * exi_101 D b 0 1 = loc_100 b * exi_101 D b 1 3 := by
  have hd := congrArg D hs.eq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hd
  norm_num at hd
  have h_loc_9582 : (8 : F) ≠ 0 := by
    have e : (8 : F) = 2 * 2 * 2 := by norm_num
    rw [e]; exact mul_ne_zero (mul_ne_zero h2 h2) h2
  have hQ : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) :=
    mul_left_cancel₀ h_loc_9582 (by linear_combination hd)
  unfold exi_101 loc_100
  linear_combination (b 1 * b 3) * hQ - (b 1 * D (b 3)) * hs.eq

theorem max_mul_eq_max (a b c : Γ) : max a b * c = max (a * c) (b * c) :=
  Monotone.map_max (f := fun x => x * c) fun _ _ h => mul_le_mul_left h c

theorem mat_103 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (h2 : w 2 < 1)
    (hg : qua_102 D w δ b) :
    max (n746359 w b * w (gro_100 D δ b)) (w 4 * f670928 D w b ^ 2) =
      max (o153732 D w b * f670928 D w b) (w 4 * f670928 D w b ^ 2) := by
  obtain ⟨hs, hu, hnb, hnn, hjm⟩ := hg
  have hN : n746359 w b ≠ 0 := max_121 w b (hs.ne 0)
  have lie_103 : 0 < n746359 w b := zero_lt_iff.mpr hN
  have h_loc_22142 : ∀ i j,
      w (exi_101 D b i j) ≤ Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2) :=
    fun i j => Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2))
      (Finset.mem_univ (i, j))
  set N := n746359 w b with h_loc_22791
  set P := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2) with h_loc_20177
  have hep : f670928 D w b = P / N ^ 2 := rfl
  have h_loc_17220 : f670928 D w b * N ^ 2 = P := by rw [hep]; exact div_mul_cancel₀ _ (pow_ne_zero 2 hN)
  have h_lt_527 : 0 < w (exi_101 D b 0 1) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hs.mat_109 0 1 (by decide)))
  have hP0 : 0 < P := lt_of_lt_of_le h_lt_527 (h_loc_22142 0 1)
  have hM : max (w (exi_101 D b 0 1)) (w (exi_101 D b 2 3)) ≤ w 2 * P := by
    have h := hnn
    unfold o153732 at h
    rw [div_le_iff₀ (pow_pos lie_103 2), mul_assoc, h_loc_17220] at h
    exact h
  have h_loc_9568 : (2 : F) ≠ 0 := by
    intro e
    have : w (exi_101 D b 0 1) ≤ 0 := by
      have := (le_max_left _ _).trans hM
      rwa [e, map_zero, zero_mul] at this
    exact absurd h_lt_527 (not_lt.mpr this)
  have h_lt_469 : w 2 * P < P := mul_lt_of_lt_one_left hP0 h2
  have hei_103 : w (exi_101 D b 0 1) < P := ((le_max_left _ _).trans hM).trans_lt h_lt_469
  have h23 : w (exi_101 D b 2 3) < P := ((le_max_right _ _).trans hM).trans_lt h_lt_469
  have hsym : ∀ i j, w (exi_101 D b j i) = w (exi_101 D b i j) := by
    intro i j
    rw [show exi_101 D b j i = -exi_101 D b i j by unfold exi_101; ring, Valuation.map_neg]
  have coefficient_linear_map_3 : ∀ i j k, b i * exi_101 D b j k - b j * exi_101 D b i k = -(b k * exi_101 D b i j) := by
    intro i j k; unfold exi_101; ring
  have h_loc_18716 : ∀ i j k, w (exi_101 D b i j) < P → w (-(b k * exi_101 D b i j)) < N * P := by
    intro i j k h
    rw [Valuation.map_neg, map_mul, hu k]
    exact mul_lt_mul_of_pos_left h lie_103
  have h13 : w (exi_101 D b 1 3) = P := by
    by_contra eva_108
    have h_lt_936 : w (exi_101 D b 1 3) < P := lt_of_le_of_ne (h_loc_22142 1 3) eva_108
    have h_lt_415 : w (exi_101 D b 0 3) < P := by
      refine lt_of_le_of_ne (h_loc_22142 0 3) fun e => eva_108 ?_
      refine val_161 w (h_loc_22142 1 3) e (hu 0) (hu 1) hN ?_
      rw [coefficient_linear_map_3 0 1 3]; exact h_loc_18716 0 1 3 hei_103
    have h_lt_275 : w (exi_101 D b 0 2) < P := by
      refine lt_of_le_of_ne (h_loc_22142 0 2) fun e => ?_
      have e' : w (exi_101 D b 2 0) = P := by rwa [hsym]
      have := val_161 w (h_loc_22142 3 0) e' (hu 2) (hu 3) hN
        (by rw [coefficient_linear_map_3 2 3 0]; exact h_loc_18716 2 3 0 h23)
      rw [hsym] at this
      exact absurd this (ne_of_lt h_lt_415)
    have h_le_1946 : w (exi_101 D b 1 2) < P := by
      refine lt_of_le_of_ne (h_loc_22142 1 2) fun e => ?_
      have e' : w (exi_101 D b 2 1) = P := by rwa [hsym]
      have := val_161 w (h_loc_22142 3 1) e' (hu 2) (hu 3) hN
        (by rw [coefficient_linear_map_3 2 3 1]; exact h_loc_18716 2 3 1 h23)
      rw [hsym] at this
      exact eva_108 this
    have szp_100 : ∀ q : Fin 4 × Fin 4, w (exi_101 D b q.1 q.2) < P := by
      rintro ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp only
      all_goals first
        | assumption
        | (rwa [hsym])
        | (simp only [exi_101, sub_self, map_zero]; exact hP0)
    exact lt_irrefl P ((Finset.sup_lt_iff hP0).mpr fun q _ => szp_100 q)
  have h4 : w (4 : F) = w 2 ^ 2 := by rw [← map_pow]; norm_num
  have hmi : w (m768693 D δ b 0) ≤ w 2 * f670928 D w b * N ^ 3 := by
    have h := (Finset.le_sup (f := exi_136 D w δ b) (Finset.mem_univ 0)).trans hjm
    unfold exi_136 at h
    rwa [div_le_iff₀ (pow_pos lie_103 3)] at h
  have hbe : w (loc_100 b) ≤ w 4 * N ^ 8 := by
    have h := hnb
    unfold o097893 at h
    rwa [div_le_iff₀ (pow_pos lie_103 8)] at h
  have hlo_102 : w (exi_101 D b 2 3) < w (exi_101 D b 0 1) → w (exi_101 D b 0 1) ≤ w 4 * P := by
    intro hlt
    by_contra hc'
    have hc := not_le.mp hc'
    have g1 : w (b 1 * b 2 ^ 7 * exi_101 D b 2 3) < N ^ 8 * w (exi_101 D b 0 1) := by
      rw [map_mul, map_mul, map_pow, hu 1, hu 2, ← pow_succ' N 7]
      exact mul_lt_mul_of_pos_left hlt (pow_pos lie_103 8)
    have g2 : w (loc_100 b * exi_101 D b 1 3) < N ^ 8 * w (exi_101 D b 0 1) := by
      rw [map_mul, h13]
      calc w (loc_100 b) * P ≤ w 4 * N ^ 8 * P := mul_le_mul_left hbe P
        _ = N ^ 8 * (w 4 * P) := by rw [mul_assoc, mul_left_comm]
        _ < N ^ 8 * w (exi_101 D b 0 1) := mul_lt_mul_of_pos_left hc (pow_pos lie_103 8)
    have lift_compatibility_of_intertwining := Valuation.map_sub_lt w g1 g2
    have e : b 1 * b 2 ^ 7 * exi_101 D b 2 3 - loc_100 b * exi_101 D b 1 3 = b 0 ^ 7 * b 3 * exi_101 D b 0 1 := by
      rw [← coe_115 D b hs h_loc_9568]; ring
    rw [e, map_mul, map_mul, map_pow, hu 0, hu 3, ← pow_succ N 7] at lift_compatibility_of_intertwining
    exact lt_irrefl _ lift_compatibility_of_intertwining
  apply mul_right_cancel₀ (pow_ne_zero 6 hN)
  rw [max_mul_eq_max, max_mul_eq_max]
  have eA : N * w (gro_100 D δ b) * N ^ 6 =
      w (m768693 D δ b 0 ^ 2 + b 1 * b 2 * exi_101 D b 1 3 * exi_101 D b 2 3) := by
    unfold gro_100
    rw [map_div₀, map_pow, hu 0, mul_comm N, mul_assoc, ← pow_succ' N 6]
    exact div_mul_cancel₀ _ (pow_ne_zero 7 hN)
  have odd_box_size_mul_square : w 4 * f670928 D w b ^ 2 * N ^ 6 = (w 4 * f670928 D w b * N ^ 2) * (f670928 D w b * N ^ 4) := by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]
  have eB : o153732 D w b * f670928 D w b * N ^ 6 =
      max (w (exi_101 D b 0 1)) (w (exi_101 D b 2 3)) * (f670928 D w b * N ^ 4) := by
    unfold o153732
    calc max (w (exi_101 D b 0 1)) (w (exi_101 D b 2 3)) / N ^ 2 * f670928 D w b * N ^ 6
        = max (w (exi_101 D b 0 1)) (w (exi_101 D b 2 3)) / N ^ 2 * N ^ 2 * (f670928 D w b * N ^ 4) := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]
      _ = max (w (exi_101 D b 0 1)) (w (exi_101 D b 2 3)) * (f670928 D w b * N ^ 4) := by
          rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
  rw [eA, odd_box_size_mul_square, eB]
  have hz : w (m768693 D δ b 0 ^ 2) ≤ w 4 * f670928 D w b * N ^ 2 * (f670928 D w b * N ^ 4) := by
    rw [map_pow]
    calc w (m768693 D δ b 0) ^ 2 ≤ (w 2 * f670928 D w b * N ^ 3) ^ 2 := pow_le_pow_left₀ zero_le hmi 2
      _ = w 4 * f670928 D w b * N ^ 2 * (f670928 D w b * N ^ 4) := by
          rw [h4]; simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]
  rw [max_122 w hz]
  have hY : w (b 1 * b 2 * exi_101 D b 1 3 * exi_101 D b 2 3) = w (exi_101 D b 2 3) * (f670928 D w b * N ^ 4) := by
    rw [map_mul, map_mul, map_mul, hu 1, hu 2, h13, ← h_loc_17220]
    simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]
  rw [hY]
  rcases le_or_gt (w (exi_101 D b 0 1)) (w (exi_101 D b 2 3)) with hle | hlt
  · rw [max_eq_right hle]
  · have hA : w (exi_101 D b 0 1) * (f670928 D w b * N ^ 4) ≤
        w 4 * f670928 D w b * N ^ 2 * (f670928 D w b * N ^ 4) := by
      calc w (exi_101 D b 0 1) * (f670928 D w b * N ^ 4) ≤ w 4 * P * (f670928 D w b * N ^ 4) :=
            mul_le_mul_left (hlo_102 hlt) _
        _ = w 4 * f670928 D w b * N ^ 2 * (f670928 D w b * N ^ 4) := by
          rw [← h_loc_17220]; simp only [mul_assoc]
    rw [max_eq_left hlt.le, max_eq_right hA,
      max_eq_right ((mul_le_mul_left hlt.le _).trans hA)]

theorem dif_102 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (h_loc_9582 : (8 : F) ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
  have h := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
  norm_num at h
  apply mul_left_cancel₀ h_loc_9582
  linear_combination h

theorem sev_101 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (h0 : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (h1 : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2)) :
    b 0 ^ 7 * exi_101 D b 0 1 + b 2 ^ 7 * exi_101 D b 1 2 - b 3 ^ 7 * exi_101 D b 1 3 = 0 ∧
      b 0 ^ 7 * exi_101 D b 0 2 - b 1 ^ 7 * exi_101 D b 1 2 - b 3 ^ 7 * exi_101 D b 2 3 = 0 ∧
      b 1 ^ 7 * exi_101 D b 0 1 + b 2 ^ 7 * exi_101 D b 0 2 - b 3 ^ 7 * exi_101 D b 0 3 = 0 ∧
      b 0 ^ 7 * exi_101 D b 0 3 - b 1 ^ 7 * exi_101 D b 1 3 - b 2 ^ 7 * exi_101 D b 2 3 = 0 ∧
      b 1 * b 2 ^ 7 * exi_101 D b 2 3 - b 0 ^ 7 * b 3 * exi_101 D b 0 1 = loc_100 b * exi_101 D b 1 3 := by
  simp only [exi_101, loc_100]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination D (b 1) * h0 - b 1 * h1
  · linear_combination D (b 2) * h0 - b 2 * h1
  · linear_combination D (b 0) * h0 - b 0 * h1
  · linear_combination D (b 3) * h0 - b 3 * h1
  · linear_combination b 1 * b 3 * h1 - b 1 * D (b 3) * h0

theorem fin_107 (f : Fin 4 → Fin 4 → Γ) {m : Γ} (hs : ∀ i j, f j i = f i j)
    (hd : ∀ i, f i i ≤ m) (hei_103 : f 0 1 ≤ m) (h_ne_143 : f 0 2 ≤ m) (h_loc_5483 : f 0 3 ≤ m)
    (h12 : f 1 2 ≤ m) (h13 : f 1 3 ≤ m) (h23 : f 2 3 ≤ m) : ∀ i j, f i j ≤ m := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    first | exact hd _ | assumption | rwa [hs]

theorem max_108 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {C : Γ}
    (hy : w y ≤ C) : max (w (x + y)) C = max (w x) C := by
  apply le_antisymm
  · exact max_le ((w.map_add x y).trans (max_le_max le_rfl hy)) (le_max_right _ _)
  · have h := w.map_add (x + y) (-y)
    rw [add_neg_cancel_right, Valuation.map_neg] at h
    exact max_le (h.trans (max_le_max le_rfl hy)) (le_max_right _ _)

theorem div_100 {x y c : Γ} (hc : c ≠ 0) (h : x ≤ y) : x / c ≤ y / c := by
  rw [div_le_iff₀ (zero_lt_iff.mpr hc), div_mul_cancel₀ _ hc]
  exact h

theorem nor_102 {a a' E N c : Γ} (hN : N ≠ 0) (h : a' ≤ max a (c * E)) :
    max (E / N ^ 2 * (a / N ^ 2)) (c * (E / N ^ 2) ^ 2) =
      max (max a a' / N ^ 2 * (E / N ^ 2)) (c * (E / N ^ 2) ^ 2) := by
  have key : ∀ x, x ≤ c * E → x / N ^ 2 * (E / N ^ 2) ≤ c * (E / N ^ 2) ^ 2 := by
    intro x hx
    calc x / N ^ 2 * (E / N ^ 2) ≤ c * E / N ^ 2 * (E / N ^ 2) :=
          mul_le_mul_left (div_100 (pow_ne_zero 2 hN) hx) _
      _ = c * (E / N ^ 2) ^ 2 := by rw [mul_div_assoc, mul_assoc, ← sq]
  rcases le_total a' a with h' | h'
  · rw [max_eq_left h', mul_comm]
  · rcases le_max_iff.mp h with h1 | h1
    · rw [max_eq_left h1, mul_comm]
    · have ha : a ≤ c * E := h'.trans h1
      rw [max_eq_right (by rw [mul_comm]; exact key a ha),
        max_eq_right (key _ (max_le ha h1))]

theorem dis_110 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (h2 : w 2 < 1)
    (hg : qua_102 D w δ b) :
    max (n746359 w b * w (dis_108 D δ b)) (w 4 * f670928 D w b ^ 2) =
        max (o153732 D w b * f670928 D w b) (w 4 * f670928 D w b ^ 2) ∧
      max (n746359 w b * w (dis_108 D δ ![b 0, b 2, b 1, b 3])) (w 4 * f670928 D w b ^ 2) =
        max (o153732 D w b * f670928 D w b) (w 4 * f670928 D w b ^ 2) := by
  obtain ⟨hs, hu, hnb, hnn, hjm⟩ := hg
  have hb : ∀ i, b i ≠ 0 := hs.ne
  have hN : n746359 w b ≠ 0 := by rw [← hu 0]; exact (Valuation.ne_zero_iff w).mpr (hb 0)
  have h_lt_359 : 0 < n746359 w b := zero_lt_iff.mpr hN
  have hr : ∀ i j, w (b i / b j) = 1 := fun i j => by rw [map_div₀, hu, hu, div_self hN]
  have h_ne_zero_401 : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
  obtain ⟨E, hE⟩ : ∃ E, E = Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2) :=
    ⟨_, rfl⟩
  have hep : f670928 D w b = E / n746359 w b ^ 2 := by rw [hE]; rfl
  have h_loc_15265 : o153732 D w b = max (w (exi_101 D b 0 1)) (w (exi_101 D b 2 3)) / n746359 w b ^ 2 := rfl
  have hle : ∀ i j, w (exi_101 D b i j) ≤ E := fun i j => hE ▸
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2)) (Finset.mem_univ (i, j))
  have h_loc_1940 : E ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hs.mat_109 0 1 (by decide)))) (hle 0 1))
  have hlt : w 2 * E < E := mul_lt_of_lt_one_left (zero_lt_iff.mpr h_loc_1940) h2
  have eval2_smul_of_is_homogeneous : max (w (exi_101 D b 0 1)) (w (exi_101 D b 2 3)) ≤ w 2 * E := by
    have h := hnn
    rw [h_loc_15265, hep, div_le_iff₀ (pow_pos h_lt_359 2), ← mul_div_assoc,
      div_mul_cancel₀ _ (pow_ne_zero 2 hN)] at h
    exact h
  have hei_103 : w (exi_101 D b 0 1) ≤ w 2 * E := (le_max_left _ _).trans eval2_smul_of_is_homogeneous
  have h23 : w (exi_101 D b 2 3) ≤ w 2 * E := (le_max_right _ _).trans eval2_smul_of_is_homogeneous
  have h_loc_7519 : loc_100 b ≠ 0 := sub_ne_zero.mpr hs.off.1
  have h_lt_156 : w (loc_100 b) / n746359 w b ^ 8 ≤ w 4 := hnb
  have h_loc_9568 : (2 : F) ≠ 0 := by
    intro h
    apply h_loc_7519
    rw [← Valuation.zero_iff w]
    have h' : w (loc_100 b) ≤ w 4 * n746359 w b ^ 8 := (div_le_iff₀ (pow_pos h_lt_359 8)).mp h_lt_156
    rw [h_ne_zero_401, h, map_zero, zero_pow two_ne_zero, zero_mul] at h'
    exact le_antisymm h' zero_le
  have h_loc_9582 : (8 : F) ≠ 0 := by
    have h_loc_20698 : (8 : F) = 2 * 2 * 2 := by norm_num
    rw [h_loc_20698]; exact mul_ne_zero (mul_ne_zero h_loc_9568 h_loc_9568) h_loc_9568
  obtain ⟨valuation_algebra_map, degree_weight_3, eval_comp_const, lie_representation_prod, h_lt_142⟩ :=
    sev_101 D b hs.eq (dif_102 D b h_loc_9582 hs.eq)
  have log_height_add_le_of_finrank_le : ∀ (i j k l : Fin 4) (x y : F),
      w ((b i / b j) ^ 7 * x + (b k / b l) ^ 7 * y) ≤ max (w x) (w y) := by
    intro i j k l x y
    refine (Valuation.map_add _ _ _).trans (le_of_eq ?_)
    rw [map_mul, map_mul, map_pow, map_pow, hr, hr, one_pow, one_mul, one_mul]
  have hanti : ∀ i j, w (exi_101 D b j i) = w (exi_101 D b i j) := by
    intro i j
    rw [show exi_101 D b j i = -exi_101 D b i j by simp only [exi_101]; ring, Valuation.map_neg]
  have hdiag : ∀ i, w (exi_101 D b i i) = 0 := by
    intro i; rw [show exi_101 D b i i = 0 by simp only [exi_101]; ring, map_zero]
  have exi_122 := hb 0
  have evr_100 := hb 1
  have blm_100 := hb 2
  have def_100 := hb 3
  have eA : exi_101 D b 1 3 = (b 0 / b 3) ^ 7 * exi_101 D b 0 1 + (b 2 / b 3) ^ 7 * exi_101 D b 1 2 := by
    field_simp
    linear_combination -valuation_algebra_map
  have iterate_le_growth_bound : exi_101 D b 1 2 = (b 3 / b 2) ^ 7 * exi_101 D b 1 3 + (b 0 / b 2) ^ 7 * -exi_101 D b 0 1 := by
    field_simp
    linear_combination valuation_algebra_map
  have eB : exi_101 D b 0 2 = (b 1 / b 0) ^ 7 * exi_101 D b 1 2 + (b 3 / b 0) ^ 7 * exi_101 D b 2 3 := by
    field_simp
    linear_combination degree_weight_3
  have h_loc_19239 : exi_101 D b 1 2 = (b 0 / b 1) ^ 7 * exi_101 D b 0 2 + (b 3 / b 1) ^ 7 * -exi_101 D b 2 3 := by
    field_simp
    linear_combination -degree_weight_3
  have assemble_modular_levels : exi_101 D b 0 3 = (b 1 / b 3) ^ 7 * exi_101 D b 0 1 + (b 2 / b 3) ^ 7 * exi_101 D b 0 2 := by
    field_simp
    linear_combination -eval_comp_const
  have lie_derivation_defects : exi_101 D b 0 3 = (b 1 / b 0) ^ 7 * exi_101 D b 1 3 + (b 2 / b 0) ^ 7 * exi_101 D b 2 3 := by
    field_simp
    linear_combination lie_representation_prod
  have is_term_of_coordinate_selection : w (exi_101 D b 1 3) ≤ max (w (exi_101 D b 0 1)) (w (exi_101 D b 1 2)) := eA ▸ log_height_add_le_of_finrank_le _ _ _ _ _ _
  have h_le_2183 : w (exi_101 D b 1 2) ≤ max (w (exi_101 D b 1 3)) (w (exi_101 D b 0 1)) := by
    have h := log_height_add_le_of_finrank_le 3 2 0 2 (exi_101 D b 1 3) (-exi_101 D b 0 1)
    rwa [Valuation.map_neg, ← iterate_le_growth_bound] at h
  have pB : w (exi_101 D b 0 2) ≤ max (w (exi_101 D b 1 2)) (w (exi_101 D b 2 3)) := eB ▸ log_height_add_le_of_finrank_le _ _ _ _ _ _
  have h_le_8755 : w (exi_101 D b 1 2) ≤ max (w (exi_101 D b 0 2)) (w (exi_101 D b 2 3)) := by
    have h := log_height_add_le_of_finrank_le 0 1 3 1 (exi_101 D b 0 2) (-exi_101 D b 2 3)
    rwa [Valuation.map_neg, ← h_loc_19239] at h
  have period_field_value : w (exi_101 D b 0 3) ≤ max (w (exi_101 D b 0 1)) (w (exi_101 D b 0 2)) := assemble_modular_levels ▸ log_height_add_le_of_finrank_le _ _ _ _ _ _
  have map_polynomial_coefficients_2 : w (exi_101 D b 0 3) ≤ max (w (exi_101 D b 1 3)) (w (exi_101 D b 2 3)) := lie_derivation_defects ▸ log_height_add_le_of_finrank_le _ _ _ _ _ _
  have top : ∀ i j, w (exi_101 D b i j) ≤ max (w (exi_101 D b i j)) (w 2 * E) ∧ (w (exi_101 D b 0 1) ≤
      max (w (exi_101 D b i j)) (w 2 * E)) ∧ w (exi_101 D b 2 3) ≤ max (w (exi_101 D b i j)) (w 2 * E) :=
    fun i j => ⟨le_max_left _ _, hei_103.trans (le_max_right _ _), h23.trans (le_max_right _ _)⟩
  have h_lt_844 : w (exi_101 D b 1 3) = E := by
    obtain ⟨t1, h_lt_695, h_lt_796⟩ := top 1 3
    have h_lt_108 := h_le_2183.trans (max_le t1 h_lt_695)
    have h_lt_761 := pB.trans (max_le h_lt_108 h_lt_796)
    have h_lt_1296 := map_polynomial_coefficients_2.trans (max_le t1 h_lt_796)
    have h_loc_3361 : E ≤ max (w (exi_101 D b 1 3)) (w 2 * E) := by
      have h : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2)) ≤
          max (w (exi_101 D b 1 3)) (w 2 * E) := Finset.sup_le fun q _ =>
        fin_107 (fun i j => w (exi_101 D b i j)) hanti
          (fun i => (hdiag i).symm ▸ zero_le) h_lt_695 h_lt_761 h_lt_1296 h_lt_108 t1 h_lt_796 q.1 q.2
      rwa [← hE] at h
    rcases le_max_iff.mp h_loc_3361 with h | h
    · exact le_antisymm (hle 1 3) h
    · exact absurd h (not_le.mpr hlt)
  have h_loc_2652 : w (exi_101 D b 0 2) = E := by
    obtain ⟨t2, h_lt_695, h_lt_796⟩ := top 0 2
    have h_lt_108 := h_le_8755.trans (max_le t2 h_lt_796)
    have h_lt_155 := is_term_of_coordinate_selection.trans (max_le h_lt_695 h_lt_108)
    have h_lt_1296 := period_field_value.trans (max_le h_lt_695 t2)
    have h_loc_3361 : E ≤ max (w (exi_101 D b 0 2)) (w 2 * E) := by
      have h : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2)) ≤
          max (w (exi_101 D b 0 2)) (w 2 * E) := Finset.sup_le fun q _ =>
        fin_107 (fun i j => w (exi_101 D b i j)) hanti
          (fun i => (hdiag i).symm ▸ zero_le) h_lt_695 t2 h_lt_1296 h_lt_108 h_lt_155 h_lt_796 q.1 q.2
      rwa [← hE] at h
    rcases le_max_iff.mp h_loc_3361 with h | h
    · exact le_antisymm (hle 0 2) h
    · exact absurd h (not_le.mpr hlt)

  have h_lt_219 : w (loc_100 b / b 1 ^ 8) ≤ w 4 := by rw [map_div₀, map_pow, hu]; exact h_lt_156
  have h_le_3503 : w (loc_100 b / b 0 ^ 8) ≤ w 4 := by rw [map_div₀, map_pow, hu]; exact h_lt_156
  have even_height_reindex : exi_101 D b 2 3 = (b 0 / b 2) ^ 7 * (b 3 / b 1) * exi_101 D b 0 1 +
      loc_100 b / b 1 ^ 8 * (b 1 / b 2) ^ 7 * exi_101 D b 1 3 := by
    field_simp
    linear_combination h_lt_142
  have h_loc_21202 : exi_101 D b 0 1 = (b 2 / b 0) ^ 7 * (b 1 / b 3) * exi_101 D b 2 3 +
      -(loc_100 b / b 0 ^ 8 * (b 0 / b 3)) * exi_101 D b 1 3 := by
    field_simp
    linear_combination -h_lt_142
  have h_le_8463 : w (exi_101 D b 2 3) ≤ max (w (exi_101 D b 0 1)) (w 4 * E) := by
    rw [even_height_reindex]
    refine (Valuation.map_add _ _ _).trans (max_le_max (le_of_eq ?_) ?_)
    · rw [map_mul, map_mul, map_pow, hr, hr, one_pow, one_mul, one_mul]
    · rw [map_mul, map_mul, map_pow, hr, one_pow, mul_one, h_lt_844]
      exact mul_le_mul_left h_lt_219 _
  have h_le_4345 : w (exi_101 D b 0 1) ≤ max (w (exi_101 D b 2 3)) (w 4 * E) := by
    rw [h_loc_21202]
    refine (Valuation.map_add _ _ _).trans (max_le_max (le_of_eq ?_) ?_)
    · rw [map_mul, map_mul, map_pow, hr, hr, one_pow, one_mul, one_mul]
    · rw [map_mul, Valuation.map_neg, map_mul, hr, mul_one, h_lt_844]
      exact mul_le_mul_left h_le_3503 _
  have hq : ∀ i j, w (exi_101 D b i j / b 0 ^ 2) = w (exi_101 D b i j) / n746359 w b ^ 2 := by
    intro i j; rw [map_div₀, map_pow, hu]
  have hmn : ∀ k, w (m768693 D δ b k / b 0 ^ 3) ≤ w 2 * f670928 D w b := by
    intro k
    rw [map_div₀, map_pow, hu]
    exact (Finset.le_sup (f := exi_136 D w δ b) (Finset.mem_univ k)).trans hjm
  have hsq : ∀ x : Γ, x ≤ w 2 * f670928 D w b → x ^ 2 ≤ w 4 * f670928 D w b ^ 2 := by
    intro x hx
    rw [h_ne_zero_401, ← mul_pow]
    exact pow_le_pow_left₀ (zero_le) hx 2
  have h_loc_1376 : w (exi_101 D b 2 3 / b 0 ^ 2) ≤ w 2 * f670928 D w b := by
    rw [hq, hep, ← mul_div_assoc]
    exact div_100 (pow_ne_zero 2 hN) h23
  have h_loc_16727 : ∀ i j, w ((b i / b j) ^ 14) = 1 := fun i j => by rw [map_pow, hr, one_pow]
  have hlo_151 : ∀ i j k, w ((b i / b j) ^ 5 * (b k / b j)) = 1 := fun i j k => by
    rw [map_mul, map_pow, hr, hr, one_pow, one_mul]
  constructor
  · have h_mem_1416 : b 0 * dis_108 D δ b = exi_101 D b 1 3 / b 0 ^ 2 * (exi_101 D b 0 1 / b 0 ^ 2) *
        ((b 0 / b 2) ^ 5 * (b 3 / b 2)) + ((m768693 D δ b 2 / b 0 ^ 3) ^ 2 * (b 0 / b 2) ^ 14 +
        (exi_101 D b 1 3 / b 0 ^ 2) ^ 2 * (loc_100 b / b 0 ^ 8) * (b 0 / b 2) ^ 14) := by
      unfold dis_108
      field_simp
      ring
    have h_loc_18716 : w ((m768693 D δ b 2 / b 0 ^ 3) ^ 2 * (b 0 / b 2) ^ 14 +
        (exi_101 D b 1 3 / b 0 ^ 2) ^ 2 * (loc_100 b / b 0 ^ 8) * (b 0 / b 2) ^ 14) ≤
        w 4 * f670928 D w b ^ 2 := by
      refine Valuation.map_add_le _ ?_ ?_
      · rw [map_mul, h_loc_16727, mul_one, map_pow]
        exact hsq _ (hmn 2)
      · rw [map_mul, h_loc_16727, mul_one, map_mul, map_pow, hq, h_lt_844, ← hep, mul_comm]
        exact mul_le_mul_left (by rwa [map_div₀, map_pow, hu]) _
    rw [show n746359 w b * w (dis_108 D δ b) = w (b 0 * dis_108 D δ b) by rw [map_mul, hu], h_mem_1416,
      max_108 w h_loc_18716, map_mul, map_mul, hlo_151, mul_one, hq, hq, h_lt_844, h_loc_15265, hep]
    exact nor_102 hN h_le_8463
  · have hmi : m768693 D δ ![b 0, b 2, b 1, b 3] 2 = m768693 D δ b 1 := by
      have key : ∀ i : Fin 3,
          ![b 0, b 2, b 1, b 3] ((2 : Fin 4).succAbove i) = b ((1 : Fin 4).succAbove i) := by
        intro i; fin_cases i <;> rfl
      simp only [m768693, row_100, Function.comp_def, key]
    have det_eq_weight_two_minor : dis_108 D δ ![b 0, b 2, b 1, b 3] = (b 0 ^ 7 * m768693 D δ ![b 0, b 2, b 1, b 3] 2 ^ 2 +
        exi_101 D b 2 3 * (b 1 ^ 8 * b 3 * exi_101 D b 0 2 + (b 0 ^ 8 - b 2 ^ 8) * b 0 * exi_101 D b 2 3)) /
        b 1 ^ 14 := rfl
    have h_mem_1416 : b 0 * dis_108 D δ ![b 0, b 2, b 1, b 3] = exi_101 D b 0 2 / b 0 ^ 2 *
        (exi_101 D b 2 3 / b 0 ^ 2) * ((b 0 / b 1) ^ 5 * (b 3 / b 1)) +
        ((m768693 D δ b 1 / b 0 ^ 3) ^ 2 * (b 0 / b 1) ^ 14 +
        (exi_101 D b 2 3 / b 0 ^ 2) ^ 2 * ((b 0 / b 1) ^ 14 - (b 0 / b 1) ^ 6 * (b 2 / b 1) ^ 8)) := by
      rw [det_eq_weight_two_minor, hmi]
      field_simp
      ring
    have h_loc_18716 : w ((m768693 D δ b 1 / b 0 ^ 3) ^ 2 * (b 0 / b 1) ^ 14 +
        (exi_101 D b 2 3 / b 0 ^ 2) ^ 2 * ((b 0 / b 1) ^ 14 - (b 0 / b 1) ^ 6 * (b 2 / b 1) ^ 8)) ≤
        w 4 * f670928 D w b ^ 2 := by
      refine Valuation.map_add_le _ ?_ ?_
      · rw [map_mul, h_loc_16727, mul_one, map_pow]
        exact hsq _ (hmn 1)
      · have bounded_field_representation_one : w ((b 0 / b 1) ^ 14 - (b 0 / b 1) ^ 6 * (b 2 / b 1) ^ 8) ≤ 1 := by
          refine Valuation.map_sub_le _ (le_of_eq (h_loc_16727 0 1)) (le_of_eq ?_)
          rw [map_mul, map_pow, map_pow, hr, hr, one_pow, one_pow, one_mul]
        rw [map_mul, map_pow]
        calc w (exi_101 D b 2 3 / b 0 ^ 2) ^ 2 *
              w ((b 0 / b 1) ^ 14 - (b 0 / b 1) ^ 6 * (b 2 / b 1) ^ 8) ≤
              w (exi_101 D b 2 3 / b 0 ^ 2) ^ 2 * 1 := mul_le_mul_right bounded_field_representation_one _
          _ ≤ w 4 * f670928 D w b ^ 2 := by rw [mul_one]; exact hsq _ h_loc_1376
    rw [show n746359 w b * w (dis_108 D δ ![b 0, b 2, b 1, b 3]) =
        w (b 0 * dis_108 D δ ![b 0, b 2, b 1, b 3]) by rw [map_mul, hu], h_mem_1416,
      max_108 w h_loc_18716, map_mul, map_mul, hlo_151, mul_one, hq, hq, h_loc_2652, h_loc_15265, hep,
      max_comm (w (exi_101 D b 0 1))]
    exact nor_102 hN h_le_4345

def coordinate_reindex (k : Fin 4) : Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] k

theorem index_transform_involutive (k i : Fin 4) : coordinate_reindex k (coordinate_reindex k i) = i := by
  fin_cases k <;> fin_cases i <;> rfl

def quadruple_perm (k : Fin 4) : Equiv.Perm (Fin 4) :=
  ⟨coordinate_reindex k, coordinate_reindex k, index_transform_involutive k, index_transform_involutive k⟩

theorem tra_107 {F : Type} (k : Fin 4) (b : Fin 4 → F) :
    tra_100 k b = fun i => b (coordinate_reindex k i) := by
  funext i; fin_cases k <;> fin_cases i <;> rfl

theorem fin_four_cases : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide

theorem tup_101 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (k : Fin 4) :
    n746359 w (tra_100 k b) = n746359 w b := by
  rw [tra_107]
  exact uni_106 (quadruple_perm k) (fun i => w (b i))

theorem wro_115 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (k : Fin 4) : f670928 D w (tra_100 k b) = f670928 D w b := by
  unfold f670928
  rw [tup_101, tra_107]
  congr 1
  exact uni_106 (Equiv.prodCongr (quadruple_perm k) (quadruple_perm k))
    (fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2))

theorem wro_108 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (i j : Fin 4) :
    w (exi_101 D b i j) = w (exi_101 D b j i) := by
  rw [← Valuation.map_neg]
  refine congrArg w ?_
  unfold exi_101
  ring

theorem tra_120 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (k : Fin 4) : o153732 D w (tra_100 k b) = o153732 D w b := by
  unfold o153732
  rw [tup_101]
  rcases fin_four_cases k with rfl | rfl | rfl | rfl
  · rfl
  · show max (w (exi_101 D b 1 0)) (w (exi_101 D b 3 2)) / n746359 w b ^ 2 = _
    rw [wro_108 D w b 1 0, wro_108 D w b 3 2]
  · show max (w (exi_101 D b 2 3)) (w (exi_101 D b 0 1)) / n746359 w b ^ 2 = _
    rw [max_comm]
  · show max (w (exi_101 D b 3 2)) (w (exi_101 D b 1 0)) / n746359 w b ^ 2 = _
    rw [wro_108 D w b 3 2, wro_108 D w b 1 0, max_comm]

theorem tra_119 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (k : Fin 4) :
    w (loc_100 (tra_100 k b)) = w (loc_100 b) := by
  rcases fin_four_cases k with rfl | rfl | rfl | rfl
  · rfl
  · show w (b 1 ^ 8 - b 0 ^ 8) = w (b 0 ^ 8 - b 1 ^ 8)
    rw [← Valuation.map_neg]
    refine congrArg w ?_
    ring
  · show w (b 2 ^ 8 - b 3 ^ 8) = w (b 0 ^ 8 - b 1 ^ 8)
    refine congrArg w ?_
    linear_combination (-1 : F) * heq
  · show w (b 3 ^ 8 - b 2 ^ 8) = w (b 0 ^ 8 - b 1 ^ 8)
    rw [← Valuation.map_neg]
    refine congrArg w ?_
    linear_combination (-1 : F) * heq

theorem dif_108 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (k : Fin 4) :
    o097893 w (tra_100 k b) = o097893 w b := by
  unfold o097893
  rw [tra_119 w b heq, tup_101]

def der_116 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a c : Fin 4 → F) (i j l : Fin 4) : F :=
  a i * D (a j) * c l - a i * c j * D (a l) - D (a i) * a j * c l + D (a i) * c j * a l +
    c i * a j * D (a l) - c i * D (a j) * a l

theorem coe_111 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a c : Fin 4 → F) : row_100 D a c 0 = der_116 D a c 1 2 3 := by
  rw [row_100, Matrix.det_fin_three]; rfl

theorem coe_108 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a c : Fin 4 → F) : row_100 D a c 1 = der_116 D a c 0 2 3 := by
  rw [row_100, Matrix.det_fin_three]; rfl

theorem coe_103 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a c : Fin 4 → F) : row_100 D a c 2 = der_116 D a c 0 1 3 := by
  rw [row_100, Matrix.det_fin_three]; rfl

theorem coe_105 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a c : Fin 4 → F) : row_100 D a c 3 = der_116 D a c 0 1 2 := by
  rw [row_100, Matrix.det_fin_three]; rfl

theorem min_110 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (k j : Fin 4) :
    w (m768693 D δ (tra_100 k b) j) = w (m768693 D δ b (coordinate_reindex k j)) := by
  rcases fin_four_cases k with rfl | rfl | rfl | rfl <;>
  rcases fin_four_cases j with rfl | rfl | rfl | rfl <;>
  simp only [coordinate_reindex, Matrix.cons_val] <;>
  simp only [m768693, coe_111, coe_108, coe_103, coe_105] <;>
  simp only [der_116, tra_100, exi_116, Function.comp_apply, Matrix.cons_val] <;>
  first
  | (refine congrArg w ?_; ring1)
  | (rw [← Valuation.map_neg]; refine congrArg w ?_; ring1)

theorem eva_105 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (k : Fin 4) :
    wei_130 D w δ (tra_100 k b) = wei_130 D w δ b := by
  have e : exi_136 D w δ (tra_100 k b) = fun j => exi_136 D w δ b (coordinate_reindex k j) := by
    funext j
    unfold exi_136
    rw [min_110, tup_101]
  unfold wei_130
  rw [e]
  exact uni_106 (quadruple_perm k) (exi_136 D w δ b)

theorem tra_123 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (hs : Com_101 D b) (k : Fin 4) : Com_101 D (tra_100 k b) := by
  obtain ⟨heq, eva_108, ⟨def_101, ist_100, matrix_criterion_of_valuation_reduction⟩, h_cont_63⟩ := hs
  refine ⟨?_, fun i => ?_, ?_, fun i j hij => ?_⟩
  · rcases fin_four_cases k with rfl | rfl | rfl | rfl
    · exact heq
    · show b 1 ^ 8 + b 2 ^ 8 = b 0 ^ 8 + b 3 ^ 8
      linear_combination (-1 : F) * heq
    · show b 2 ^ 8 + b 1 ^ 8 = b 3 ^ 8 + b 0 ^ 8
      linear_combination (-1 : F) * heq
    · show b 3 ^ 8 + b 0 ^ 8 = b 2 ^ 8 + b 1 ^ 8
      linear_combination heq
  · rw [tra_107]
    exact eva_108 _
  · rcases fin_four_cases k with rfl | rfl | rfl | rfl
    · exact ⟨def_101, ist_100, matrix_criterion_of_valuation_reduction⟩
    · show b 1 ^ 8 ≠ b 0 ^ 8 ∧ b 1 ^ 8 ≠ b 3 ^ 8 ∧ b 1 ^ 8 + b 2 ^ 8 ≠ 0
      exact ⟨Ne.symm def_101, fun h => ist_100 (by linear_combination heq + h),
        fun h => matrix_criterion_of_valuation_reduction (by linear_combination heq + h)⟩
    · show b 2 ^ 8 ≠ b 3 ^ 8 ∧ b 2 ^ 8 ≠ b 0 ^ 8 ∧ b 2 ^ 8 + b 1 ^ 8 ≠ 0
      exact ⟨fun h => def_101 (by linear_combination heq + h), Ne.symm ist_100,
        fun h => matrix_criterion_of_valuation_reduction (by linear_combination heq + h)⟩
    · show b 3 ^ 8 ≠ b 2 ^ 8 ∧ b 3 ^ 8 ≠ b 1 ^ 8 ∧ b 3 ^ 8 + b 0 ^ 8 ≠ 0
      exact ⟨fun h => def_101 (by linear_combination heq - h),
        fun h => ist_100 (by linear_combination heq - h), fun h => matrix_criterion_of_valuation_reduction (by linear_combination h)⟩
  · rw [tra_107]
    exact h_cont_63 _ _ fun h => hij ((quadruple_perm k).injective h)

theorem tra_108 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hg : qua_102 D w δ b) (k : Fin 4) :
    qua_102 D w δ (tra_100 k b) ∧ n746359 w (tra_100 k b) = n746359 w b ∧
      f670928 D w (tra_100 k b) = f670928 D w b ∧ o153732 D w (tra_100 k b) = o153732 D w b := by
  obtain ⟨hs, hu, hnb, hnn, hjm⟩ := hg
  have hA := tup_101 w b k
  have hep := wro_115 D w b k
  have hN := tra_120 D w b k
  refine ⟨⟨tra_123 D b hs k, fun i => ?_, ?_, ?_, ?_⟩, hA, hep, hN⟩
  · rw [hA, tra_107]
    exact hu _
  · rw [dif_108 w b hs.eq k]
    exact hnb
  · rw [hN, hep]
    exact hnn
  · rw [eva_105, hep]
    exact hjm

theorem tan_105 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F)
    (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hc : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2))
    (E : F)
    (hE : E = b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2)) :
    (-b 2 ^ 7) * m768693 D δ b 0 = b 0 ^ 7 * m768693 D δ b 2 - 4 * E * exi_101 D b 1 3 ∧
      -((-b 2 ^ 7) * m768693 D δ b 1) = (-b 1 ^ 7) * m768693 D δ b 2 + 4 * E * exi_101 D b 0 3 ∧
      -((-b 2 ^ 7) * m768693 D δ b 3) = b 3 ^ 7 * m768693 D δ b 2 - 4 * E * exi_101 D b 0 1 := by
  subst hE
  simp only [m768693, row_100, exi_101, Matrix.det_fin_three, Matrix.of_apply, Function.comp]
  simp [Fin.succAbove, Fin.lt_def]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (-4 * (D (b 1) * δ (b 3) - D (b 3) * δ (b 1))) * hb +
      (4 * (b 1 * δ (b 3) - b 3 * δ (b 1))) * hc
  · linear_combination (4 * (D (b 0) * δ (b 3) - D (b 3) * δ (b 0))) * hb +
      (-4 * (b 0 * δ (b 3) - b 3 * δ (b 0))) * hc
  · linear_combination (-4 * (D (b 0) * δ (b 1) - D (b 1) * δ (b 0))) * hb +
      (4 * (b 0 * δ (b 1) - b 1 * δ (b 0))) * hc

theorem val_146 {F : Type} [Field F] (w : Valuation F Γ) (x c : F) (R : Γ)
    (hc : w c ≤ w 2 * R) (he : w (x * (x + c)) ≤ w 4 * R ^ 2) : w x ≤ w 2 * R := by
  by_contra h
  replace h := lt_of_not_ge h
  have h1 : w (x + c) = w x := Valuation.map_add_eq_of_lt_left w (lt_of_le_of_lt hc h)
  have h4 : w (4 : F) * R ^ 2 = (w 2 * R) ^ 2 := by
    rw [mul_pow, ← map_pow]; norm_num
  rw [map_mul, h1, h4, ← pow_two] at he
  exact absurd he (not_le.mpr (pow_lt_pow_left₀ h zero_le two_ne_zero))

theorem thi_101 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (b : Fin 4 → F) (hs : Com_101 D b) (hem : e721402 w b < 1) :
    w (b 2) = n746359 w b := by
  have lie_103 : n746359 w b ≠ 0 := max_121 w b (hs.ne 0)
  have hle : ∀ i, w (b i) ≤ n746359 w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have hei_103 : max (w (b 0)) (w (b 1)) < n746359 w b := by
    unfold e721402 at hem
    rwa [div_lt_one₀ (zero_lt_iff.mpr lie_103)] at hem
  by_contra h2
  have h2' : w (b 2) < n746359 w b := lt_of_le_of_ne (hle 2) h2
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty fun i => w (b i)
  have hi' : n746359 w b = w (b i) := hi
  have h3 : w (b 3) = n746359 w b := by
    fin_cases i
    · exact absurd (hi' ▸ le_max_left _ _ : n746359 w b ≤ _) (not_le.mpr hei_103)
    · exact absurd (hi' ▸ le_max_right _ _ : n746359 w b ≤ _) (not_le.mpr hei_103)
    · exact absurd hi'.symm (ne_of_lt h2')
    · exact hi'.symm
  have heq : b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 - b 0 ^ 8 := by linear_combination hs.eq
  have hlt : ∀ j, w (b j) < n746359 w b → w (b j ^ 8) < n746359 w b ^ 8 := fun j hj => by
    rw [map_pow]; exact pow_lt_pow_left₀ hj zero_le (by norm_num)
  have hA : w (b 1 ^ 8 + b 2 ^ 8 - b 0 ^ 8) < n746359 w b ^ 8 :=
    lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add w _ _)
      (max_lt (hlt 1 (lt_of_le_of_lt (le_max_right _ _) hei_103)) (hlt 2 h2')))
      (hlt 0 (lt_of_le_of_lt (le_max_left _ _) hei_103)))
  rw [← heq, map_pow, h3] at hA
  exact lt_irrefl _ hA

theorem sta_105 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hs : Com_101 D b) (hle_126 : Wro_100 D w δ b) :
    w (loc_100 b) ≤ w 4 * n746359 w b ^ 8 := by
  have hp : exi_101 D b 0 1 ≠ 0 := hs.mat_109 0 1 (by decide)
  have lie_103 : n746359 w b ≠ 0 := max_121 w b (hs.ne 0)
  have first_period_eq : e721402 w b ≠ 0 := qua_116 w b (hs.ne 0)
  have adj_101 : f670928 D w b ≠ 0 := inv_102 D w b (hs.ne 0) hp
  have hM1 : e721402 w b ≤ 1 := nor_105 w b
  have hpos : p531163 D w b ≤ (w 2 * (e721402 w b * f670928 D w b) ^ 2) ^ 2 :=
    le_trans (le_max_of_le_left (le_max_right _ _)) hle_126
  have hnb : o097893 w b ≤ w 4 * e721402 w b ^ 8 := by
    by_contra hc
    replace hc := lt_of_not_ge hc
    have h_ne_zero_1225 : o097893 w b ≠ 0 := ne_zero_of_lt hc
    unfold p531163 at hpos
    rw [max_eq_left (le_of_lt hc)] at hpos
    have hd : 0 < e721402 w b ^ 4 * o097893 w b :=
      zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ first_period_eq) h_ne_zero_1225)
    rw [div_le_iff₀ hd] at hpos
    have e1 : f670928 D w b ^ 4 * o097893 w b ^ 2 = o097893 w b * (f670928 D w b ^ 4 * o097893 w b) := by
      rw [pow_two]; ac_rfl
    have e2 : (w 2 * (e721402 w b * f670928 D w b) ^ 2) ^ 2 * (e721402 w b ^ 4 * o097893 w b) =
        (w 4 * e721402 w b ^ 8) * (f670928 D w b ^ 4 * o097893 w b) := by
      have : w (4 : F) = w 2 ^ 2 := by rw [← map_pow]; norm_num
      rw [this]
      simp only [mul_pow, ← pow_mul]
      rw [show e721402 w b ^ 8 = e721402 w b ^ 4 * e721402 w b ^ 4 by rw [← pow_add]]
      simp only [mul_comm, mul_left_comm, mul_assoc]
    rw [e1, e2] at hpos
    have hq : 0 < f670928 D w b ^ 4 * o097893 w b :=
      zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ adj_101) h_ne_zero_1225)
    exact absurd ((mul_le_mul_iff_left₀ hq).mp hpos) (not_le.mpr hc)
  have h_lt_1298 : o097893 w b ≤ w 4 :=
    le_trans hnb (mul_le_of_le_one_right' (pow_le_one₀ zero_le hM1))
  unfold o097893 at h_lt_1298
  rwa [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ lie_103))] at h_lt_1298

theorem wei_106 {F : Type} [Field F] (w : Valuation F Γ) (N T : Γ) (m dot_product_singleton_words u v e p : F)
    (hN : N ≠ 0) (h2 : w 2 < 1) (hu : w u = N ^ 7) (wed_100 : w v ≤ N ^ 7) (par_101 : w dot_product_singleton_words ≤ T * N ^ 3)
    (he : w e ≤ w 2 * N ^ 8) (hp : w p ≤ T * N ^ 2)
    (h : w (u * m) ≤ max (w (v * dot_product_singleton_words)) (w (e * p))) : w m ≤ T * N ^ 3 := by
  rw [map_mul, map_mul, map_mul, hu] at h
  have h1 : w v * w dot_product_singleton_words ≤ N ^ 7 * (T * N ^ 3) := mul_le_mul' wed_100 par_101
  have h3 : w e * w p ≤ N ^ 7 * (T * N ^ 3) :=
    calc w e * w p ≤ (w 2 * N ^ 8) * (T * N ^ 2) := mul_le_mul' he hp
      _ ≤ N ^ 8 * (T * N ^ 2) := mul_le_mul' (mul_le_of_le_one_left' h2.le) le_rfl
      _ = N ^ 7 * (T * N ^ 3) := by
        rw [show N ^ 8 = N ^ 7 * N by rw [pow_succ], show N ^ 3 = N ^ 2 * N by rw [pow_succ]]
        ac_rfl
  exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 7 hN))).mp
    (le_trans h (max_le h1 h3))

theorem cor_111 (hR : Bou_100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (finite_criterion_of_specialization : ∀ g, sum_109 (w g) = 0) (hs : Com_101 D b)
    (hem : e721402 w b < 1) (hpn : exists_factorial_unit_bound D w b < e721402 w b * f670928 D w b)
    (hmn : exi_136 D w δ b 2 ≤ e721402 w b * f670928 D w b) (hle_126 : Wro_100 D w δ b) :
    wei_130 D w δ b ≤ f670928 D w b := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have lie_103 : n746359 w b ≠ 0 := max_121 w b (hs.ne 0)
  have size_le_theta_pow : 0 < n746359 w b ^ 3 := zero_lt_iff.mpr (pow_ne_zero 3 lie_103)
  have hle : ∀ i, w (b i) ≤ n746359 w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have hb2 : w (b 2) = n746359 w b := thi_101 w b hs hem
  have hbe := sta_105 w δ b hs hle_126
  have hsq : ∀ i, w (2 * b i ^ 4) ≤ w 2 * n746359 w b ^ 4 := fun i => by
    rw [map_mul, map_pow]; exact mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (hle i) 4)
  have h_loc_9582 : w 4 * (n746359 w b ^ 4) ^ 2 = w 4 * n746359 w b ^ 8 := by rw [← pow_mul]
  have hy : w (b 0 ^ 4 - b 1 ^ 4) ≤ w 2 * n746359 w b ^ 4 :=
    val_146 w _ (2 * b 1 ^ 4) _ (hsq 1) (by
      rw [h_loc_9582, show (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 1 ^ 4 + 2 * b 1 ^ 4) = loc_100 b by
        unfold loc_100; ring]
      exact hbe)
  have hz : w (b 2 ^ 4 - b 3 ^ 4) ≤ w 2 * n746359 w b ^ 4 :=
    val_146 w _ (2 * b 3 ^ 4) _ (hsq 3) (by
      rw [h_loc_9582, show (b 2 ^ 4 - b 3 ^ 4) * (b 2 ^ 4 - b 3 ^ 4 + 2 * b 3 ^ 4) = loc_100 b by
        unfold loc_100; linear_combination (-1 : F) * hs.eq]
      exact hbe)
  have hQ : w (b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ≤ w 2 * n746359 w b ^ 4 := by
    rw [show b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4 = (b 0 ^ 4 - b 1 ^ 4) - (b 2 ^ 4 - b 3 ^ 4) by
      ring]
    exact le_trans (Valuation.map_sub w _ _) (max_le hy hz)
  have exists_norm_reduction : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff w).mpr two_ne_zero
  have h_le_3344 : w ((b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2) ≤ w 2 * n746359 w b ^ 8 := by
    rw [map_div₀, map_pow, div_le_iff₀ (zero_lt_iff.mpr exists_norm_reduction)]
    calc _ ≤ (w 2 * n746359 w b ^ 4) ^ 2 := pow_le_pow_left₀ zero_le hQ 2
      _ = w 2 * n746359 w b ^ 8 * w 2 := by
        rw [show n746359 w b ^ 8 = (n746359 w b ^ 4) ^ 2 by rw [← pow_mul], mul_pow, pow_two, pow_two]
        ac_rfl
  have lattice_period_condition_holds := (hR K F w δ h2 hap).1 b hs.eq
  have hlt_100 : w (4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) -
      b 2 ^ 7 * δ (b 2))) ≤ w 2 * n746359 w b ^ 8 := by
    rw [← add_sub_cancel_right (4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) -
      b 2 ^ 7 * δ (b 2))) ((b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2)]
    exact le_trans (Valuation.map_sub w _ _) (max_le lattice_period_condition_holds h_le_3344)
  have hc : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
    have hd := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat,
      Nat.reduceSub] at hd
    linear_combination (1 / 8 : F) * hd
  obtain ⟨c0, c1, curve_point_vanishing_of_fiber_hypotheses⟩ := tan_105 D δ b hs.eq hc _ rfl
  have hP : ∀ k l, w (exi_101 D b k l) ≤ f670928 D w b * n746359 w b ^ 2 := fun k l => by
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2))
      (Finset.mem_univ (k, l))
    unfold f670928; rw [div_mul_cancel₀ _ (pow_ne_zero 2 lie_103)]; exact this
  have par_101 : w (m768693 D δ b 2) ≤ f670928 D w b * n746359 w b ^ 3 := by
    have := le_trans hmn (mul_le_of_le_one_left' (nor_105 w b))
    unfold exi_136 at this; rwa [div_le_iff₀ size_le_theta_pow] at this
  have hu : w (-b 2 ^ 7) = n746359 w b ^ 7 := by rw [Valuation.map_neg, map_pow, hb2]
  have wed_100 : ∀ i, w (b i ^ 7) ≤ n746359 w b ^ 7 := fun i => by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le (hle i) 7
  have pair_eq_code_of_equality : w (m768693 D δ b 0) ≤ f670928 D w b * n746359 w b ^ 3 :=
    wei_106 w _ _ _ _ _ _ _ _ lie_103 h2 hu (wed_100 0) par_101 hlt_100 (hP 1 3)
      (by rw [c0]; exact Valuation.map_sub w _ _)
  have f1 : w (m768693 D δ b 1) ≤ f670928 D w b * n746359 w b ^ 3 :=
    wei_106 w _ _ _ _ _ _ _ _ lie_103 h2 hu (by rw [Valuation.map_neg]; exact wed_100 1) par_101
      hlt_100 (hP 0 3) (by rw [← Valuation.map_neg w (-b 2 ^ 7 * m768693 D δ b 1), c1]
                           exact Valuation.map_add w _ _)
  have map_ring_bifiltration_exp_mul_exp : w (m768693 D δ b 3) ≤ f670928 D w b * n746359 w b ^ 3 :=
    wei_106 w _ _ _ _ _ _ _ _ lie_103 h2 hu (wed_100 3) par_101 hlt_100 (hP 0 1)
      (by rw [← Valuation.map_neg w (-b 2 ^ 7 * m768693 D δ b 3), curve_point_vanishing_of_fiber_hypotheses]; exact Valuation.map_sub w _ _)
  have h_le_2117 : ∀ j, exi_136 D w δ b j ≤ f670928 D w b := by
    intro j
    have hj : w (m768693 D δ b j) ≤ f670928 D w b * n746359 w b ^ 3 := by
      fin_cases j
      · exact pair_eq_code_of_equality
      · exact f1
      · exact par_101
      · exact map_ring_bifiltration_exp_mul_exp
    unfold exi_136; rw [div_le_iff₀ size_le_theta_pow]; exact hj
  exact Finset.sup_le fun j _ => h_le_2117 j

theorem max_116 {F : Type} [Field F] (w : Valuation F Γ) (y e : F) {c : Γ}
    (he : w e ≤ c) : max (w (y + e)) c = max (w y) c := by
  apply le_antisymm
  · exact max_le ((w.map_add y e).trans (max_le_max le_rfl he)) (le_max_right _ _)
  · refine max_le ?_ (le_max_right _ _)
    have h := w.map_sub (y + e) e
    rw [add_sub_cancel_right] at h
    exact h.trans (max_le_max le_rfl he)

theorem max_mul_right (x y k : Γ) : max x y * k = max (x * k) (y * k) :=
  Monotone.map_max (f := fun z : Γ => z * k) fun _ _ h => mul_le_mul_left h k

theorem mul_110 {x c : Γ} (hx : x < 1) (hc : c ≠ 0) : x * c < c := by
  by_contra h
  rw [not_lt] at h
  have h2 := mul_le_mul_left h c⁻¹
  rw [mul_inv_cancel_right₀ hc, mul_inv_cancel₀ hc] at h2
  exact absurd hx (not_lt.mpr h2)

theorem leo_101 {a x y : Γ} (ha : a ≠ 0) (h : a * x ≤ a * y) : x ≤ y := by
  have h2 := mul_le_mul_right h a⁻¹
  rwa [inv_mul_cancel_left₀ ha, inv_mul_cancel_left₀ ha] at h2

theorem val_109 {F : Type} [Field F] (w : Valuation F Γ) {p q r X Y Z : F}
    {A B : Γ} (hp : w p ≠ 0) (h : p * X = q * Y + r * Z) (hq : w q * w Y ≤ w p * A)
    (hr : w r * w Z ≤ w p * B) : w X ≤ max A B := by
  refine leo_101 hp ?_
  rw [← map_mul, h, show w p * max A B = max (w p * A) (w p * B) from
    Monotone.map_max (f := fun z : Γ => w p * z) fun _ _ hz => mul_le_mul_right hz _]
  refine (w.map_add _ _).trans (max_le_max ?_ ?_)
  · rw [map_mul]; exact hq
  · rw [map_mul]; exact hr

theorem wro_100 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (i j : Fin 4) :
    w (exi_101 D b j i) = w (exi_101 D b i j) := by
  have e : exi_101 D b j i = -exi_101 D b i j := by simp only [exi_101]; ring
  rw [e, Valuation.map_neg]

theorem las_102 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) {E P N : Γ}
    (hN : N ≠ 0) (hE : E ≤ 1) (h2 : w (a 2) = N) (h3 : w (a 3) = N) (h0 : w (a 0) ≤ E * N)
    (hmi : w (m768693 D δ a 2) ≤ w 2 * E * P * N ^ 3) (hbe : w (loc_100 a) ≤ w 2 * w 2 * E ^ 8 * N ^ 8)
    (h13 : w (exi_101 D a 1 3) = P * N ^ 2) :
    max (w (dis_108 D δ a) * N ^ 14) (w 2 * w 2 * E ^ 2 * P ^ 2 * N ^ 13) =
      max (w (exi_101 D a 0 1) * P * N ^ 11) (w 2 * w 2 * E ^ 2 * P ^ 2 * N ^ 13) := by
  have hnum : w (dis_108 D δ a) * N ^ 14 = w (a 0 ^ 7 * m768693 D δ a 2 ^ 2 +
      exi_101 D a 1 3 * (a 2 ^ 8 * a 3 * exi_101 D a 0 1 + loc_100 a * a 0 * exi_101 D a 1 3)) := by
    rw [dis_108, map_div₀, map_pow, h2, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  have hsplit : a 0 ^ 7 * m768693 D δ a 2 ^ 2 +
      exi_101 D a 1 3 * (a 2 ^ 8 * a 3 * exi_101 D a 0 1 + loc_100 a * a 0 * exi_101 D a 1 3) =
      exi_101 D a 1 3 * (a 2 ^ 8 * a 3 * exi_101 D a 0 1) +
        (a 0 ^ 7 * m768693 D δ a 2 ^ 2 + loc_100 a * a 0 * exi_101 D a 1 3 ^ 2) := by ring
  have h_loc_3471 : w (exi_101 D a 1 3 * (a 2 ^ 8 * a 3 * exi_101 D a 0 1)) =
      w (exi_101 D a 0 1) * P * N ^ 11 := by
    simp only [map_mul, map_pow, h13, h2, h3]
    simp only [mul_pow, pow_succ, pow_zero, one_mul]
    ac_rfl
  have h_loc_24087 : E ^ 9 ≤ E ^ 2 := pow_le_pow_right_of_le_one' hE (by norm_num)
  have h_le_335 : w (a 0 ^ 7 * m768693 D δ a 2 ^ 2) ≤ w 2 * w 2 * E ^ 2 * P ^ 2 * N ^ 13 := by
    rw [map_mul, map_pow, map_pow]
    calc w (a 0) ^ 7 * w (m768693 D δ a 2) ^ 2 ≤ (E * N) ^ 7 * (w 2 * E * P * N ^ 3) ^ 2 :=
          mul_le_mul' (pow_le_pow_left' h0 7) (pow_le_pow_left' hmi 2)
      _ = w 2 * w 2 * P ^ 2 * N ^ 13 * E ^ 9 := by
          simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ w 2 * w 2 * P ^ 2 * N ^ 13 * E ^ 2 := mul_le_mul_right h_loc_24087 _
      _ = _ := by simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
  have h_lt_179 : w (loc_100 a * a 0 * exi_101 D a 1 3 ^ 2) ≤ w 2 * w 2 * E ^ 2 * P ^ 2 * N ^ 13 := by
    rw [map_mul, map_mul, map_pow, h13]
    calc w (loc_100 a) * w (a 0) * (P * N ^ 2) ^ 2 ≤
          w 2 * w 2 * E ^ 8 * N ^ 8 * (E * N) * (P * N ^ 2) ^ 2 :=
          mul_le_mul_left (mul_le_mul' hbe h0) _
      _ = w 2 * w 2 * P ^ 2 * N ^ 13 * E ^ 9 := by
          simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ w 2 * w 2 * P ^ 2 * N ^ 13 * E ^ 2 := mul_le_mul_right h_loc_24087 _
      _ = _ := by simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
  rw [hnum, hsplit, max_116 w _ _ ((w.map_add _ _).trans (max_le h_le_335 h_lt_179)),
    h_loc_3471]

theorem cor_106 (hR : Bou_100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (finite_criterion_of_specialization : ∀ g, sum_109 (w g) = 0) (hs : Com_101 D b)
    (hem : e721402 w b < 1) (hpn : exists_factorial_unit_bound D w b < e721402 w b * f670928 D w b)
    (hmn : exi_136 D w δ b 2 ≤ w 2 * e721402 w b * f670928 D w b) (hjm : wei_130 D w δ b ≤ f670928 D w b)
    (hnn : o153732 D w b ≤ w 2 * e721402 w b ^ 2 * f670928 D w b) (hnb : o097893 w b ≤ w 4 * e721402 w b ^ 8)
    (hb2 : w (b 2) = n746359 w b) (h_mem_2364 : w (b 3) = n746359 w b) (hle_126 : Wro_100 D w δ b) :
    max (max (n746359 w b * w (dis_108 D δ b)) (n746359 w b * w (dis_108 D δ (tra_100 1 b))))
        (w 4 * (e721402 w b * f670928 D w b) ^ 2) =
      max (o153732 D w b * f670928 D w b) (w 4 * (e721402 w b * f670928 D w b) ^ 2) := by
  classical
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have analytic_polynomial_condition_of_special_linear : b 0 ≠ 0 := hs.ne 0
  have hN : n746359 w b ≠ 0 := max_121 w b analytic_polynomial_condition_of_special_linear
  have h_loc_1940 : e721402 w b ≠ 0 := qua_116 w b analytic_polynomial_condition_of_special_linear
  have h_ne_zero_401 : w 4 = w 2 * w 2 := by rw [← map_mul]; norm_num
  have hm : max (w (b 0)) (w (b 1)) = e721402 w b * n746359 w b := by
    rw [e721402, div_mul_cancel₀ _ hN]
  have ht : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2)) =
      f670928 D w b * n746359 w b ^ 2 := by
    rw [f670928, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  have h_loc_10447 : max (w (exi_101 D b 0 1)) (w (exi_101 D b 2 3)) = o153732 D w b * n746359 w b ^ 2 := by
    rw [o153732, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  have hlo_165 : ∀ k, w (m768693 D δ b k) = exi_136 D w δ b k * n746359 w b ^ 3 := fun k => by
    rw [exi_136, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  have h_lt_156 : w (loc_100 b) = o097893 w b * n746359 w b ^ 8 := by
    rw [o097893, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  have hle_106 : ∀ k, exi_136 D w δ b k ≤ f670928 D w b := fun k =>
    (Finset.le_sup (f := exi_136 D w δ b) (Finset.mem_univ k)).trans hjm
  refine mul_right_cancel₀ (pow_ne_zero 13 hN) ?_
  have hle_104 : ∀ x, n746359 w b * x * n746359 w b ^ 13 = x * n746359 w b ^ 14 := fun x => by
    rw [show n746359 w b ^ 14 = n746359 w b ^ 13 * n746359 w b from pow_succ _ _]; ac_rfl
  have aeval_tower_eq_eval_map : w 4 * (e721402 w b * f670928 D w b) ^ 2 * n746359 w b ^ 13 =
      w 2 * w 2 * e721402 w b ^ 2 * f670928 D w b ^ 2 * n746359 w b ^ 13 := by
    rw [h_ne_zero_401, mul_pow]; simp only [mul_comm, mul_assoc, mul_left_comm]
  have valuation_center_1 : o153732 D w b * f670928 D w b * n746359 w b ^ 13 =
      max (w (exi_101 D b 0 1) * f670928 D w b * n746359 w b ^ 11) (w (exi_101 D b 2 3) * f670928 D w b * n746359 w b ^ 11) := by
    rw [show n746359 w b ^ 13 = n746359 w b ^ 2 * n746359 w b ^ 11 by rw [← pow_add],
      show o153732 D w b * f670928 D w b * (n746359 w b ^ 2 * n746359 w b ^ 11) =
        o153732 D w b * n746359 w b ^ 2 * f670928 D w b * n746359 w b ^ 11 by ac_rfl,
      ← h_loc_10447, max_mul_right, max_mul_right]
  rw [max_mul_right, max_mul_right, max_mul_right, hle_104, hle_104, aeval_tower_eq_eval_map, valuation_center_1]
  clear hle_104 aeval_tower_eq_eval_map valuation_center_1 hle_126 hpn
  generalize n746359 w b = N at *
  generalize e721402 w b = E at *
  generalize f670928 D w b = P at *
  have hE : E ≤ 1 := hem.le
  have h_loc_13491 : E * N ≠ 0 := mul_ne_zero h_loc_1940 hN
  have ope_100 := wro_100 D w b
  have mat_106 : ∀ i j, w (exi_101 D b i j) ≤ P * N ^ 2 := fun i j =>
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2))
      (Finset.mem_univ (i, j))).trans ht.le
  have h_le_1959 : w (m768693 D δ b 2) ≤ w 2 * E * P * N ^ 3 := by
    rw [hlo_165]; exact mul_le_mul_left hmn _
  have hle_129 : ∀ k, w (m768693 D δ b k) ≤ P * N ^ 3 := fun k => by
    rw [hlo_165]; exact mul_le_mul_left (hle_106 k) _
  have h_lt_370 : w (exi_101 D b 0 1) ≤ w 2 * E ^ 2 * P * N ^ 2 :=
    (le_max_left _ _).trans (h_loc_10447.le.trans (mul_le_mul_left hnn _))
  have h_loc_6044 : w (exi_101 D b 2 3) ≤ w 2 * E ^ 2 * P * N ^ 2 :=
    (le_max_right _ _).trans (h_loc_10447.le.trans (mul_le_mul_left hnn _))
  have hbe : w (loc_100 b) ≤ w 2 * w 2 * E ^ 8 * N ^ 8 := by
    rw [h_lt_156, ← h_ne_zero_401]; exact mul_le_mul_left hnb _
  have hlt : w (loc_100 b) < (E * N) ^ 8 := by
    refine hbe.trans_lt ?_
    rw [show w 2 * w 2 * E ^ 8 * N ^ 8 = w 2 * w 2 * (E * N) ^ 8 by rw [mul_pow]; ac_rfl]
    exact mul_110 (mul_lt_one' h2 h2) (pow_ne_zero 8 h_loc_13491)
  have h_ne_zero_1195 : w (b 0) = w (b 1) := by
    by_contra eva_108
    rcases lt_or_gt_of_ne eva_108 with l | l
    · have e : w (loc_100 b) = w (b 1) ^ 8 := by
        rw [loc_100, Valuation.map_sub_eq_of_lt_right, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ l zero_le (by norm_num)
      rw [e, ← hm, max_eq_right l.le] at hlt
      exact lt_irrefl _ hlt
    · have e : w (loc_100 b) = w (b 0) ^ 8 := by
        rw [loc_100, Valuation.map_sub_eq_of_lt_left, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ l zero_le (by norm_num)
      rw [e, ← hm, max_eq_left l.le] at hlt
      exact lt_irrefl _ hlt
  have h_loc_9333 : w (b 0) = E * N := by rw [← hm, ← h_ne_zero_1195, max_self]
  have h_loc_23642 : w (b 1) = E * N := by rw [← h_ne_zero_1195, h_loc_9333]
  have adj_101 : P * N ^ 2 ≠ 0 := fun h0 =>
    ((Valuation.ne_zero_iff w).mpr (hs.mat_109 0 1 (by decide)))
      (le_antisymm ((mat_106 0 1).trans h0.le) zero_le)
  have h_loc_23734 : w 2 * E * P * N ^ 2 < P * N ^ 2 := by
    have := mul_110 (mul_lt_one_of_lt_of_le h2 hE) adj_101
    simpa only [mul_assoc] using this
  have double_block_equiv_1 : w 2 * E ^ 2 * P * N ^ 2 ≤ w 2 * E * P * N ^ 2 := by
    calc w 2 * E ^ 2 * P * N ^ 2 = w 2 * E * P * N ^ 2 * E := by rw [pow_two]; ac_rfl
      _ ≤ w 2 * E * P * N ^ 2 * 1 := mul_le_mul_right hE _
      _ = _ := mul_one _
  have h_loc_14010 : N * w (exi_101 D b 0 1) ≤ E * N * (w 2 * E * P * N ^ 2) :=
    (mul_le_mul_right h_lt_370 N).trans (le_of_eq (by rw [pow_two]; ac_rfl))
  have h_le_4489 : E * N * w (exi_101 D b 2 3) ≤ N * (w 2 * E * P * N ^ 2) := by
    calc E * N * w (exi_101 D b 2 3) ≤ E * (N * (w 2 * E * P * N ^ 2)) := by
          rw [mul_assoc]; exact mul_le_mul_right (mul_le_mul_right (h_loc_6044.trans double_block_equiv_1) _) _
      _ ≤ 1 * (N * (w 2 * E * P * N ^ 2)) := mul_le_mul_left hE _
      _ = _ := one_mul _
  have h_loc_9720 : w (b 2) ≠ 0 := by rw [hb2]; exact hN
  have h_loc_10692 : w (b 3) ≠ 0 := by rw [h_mem_2364]; exact hN
  have h_ne_zero_887 : w (b 1) ≠ 0 := by rw [h_loc_23642]; exact h_loc_13491
  have h_ne_zero_158 : w (b 0) ≠ 0 := by rw [h_loc_9333]; exact h_loc_13491
  have h12 : w (exi_101 D b 1 2) ≤ max (w (exi_101 D b 1 3)) (w 2 * E * P * N ^ 2) :=
    val_109 w h_loc_10692 (q := b 2) (r := b 1) (Y := exi_101 D b 1 3) (Z := exi_101 D b 3 2)
      (by simp only [exi_101]; ring) (by rw [hb2, h_mem_2364]) (by rw [h_loc_23642, h_mem_2364, ope_100]; exact h_le_4489)
  have h_ne_143 : w (exi_101 D b 0 2) ≤ max (w (exi_101 D b 1 3)) (w 2 * E * P * N ^ 2) := by
    refine (val_109 w h_ne_zero_887 (q := b 2) (r := b 0) (Y := exi_101 D b 0 1)
      (Z := exi_101 D b 1 2) (A := w 2 * E * P * N ^ 2)
      (B := max (w (exi_101 D b 1 3)) (w 2 * E * P * N ^ 2)) (by simp only [exi_101]; ring)
      (by rw [hb2, h_loc_23642]; exact h_loc_14010)
      (by rw [h_loc_9333, h_loc_23642]; exact mul_le_mul_right h12 _)).trans ?_
    exact max_le (le_max_right _ _) le_rfl
  have h_loc_5483 : w (exi_101 D b 0 3) ≤ max (w (exi_101 D b 1 3)) (w 2 * E * P * N ^ 2) := by
    refine (val_109 w h_ne_zero_887 (q := b 3) (r := b 0) (Y := exi_101 D b 0 1)
      (Z := exi_101 D b 1 3) (A := w 2 * E * P * N ^ 2) (B := w (exi_101 D b 1 3))
      (by simp only [exi_101]; ring) (by rw [h_mem_2364, h_loc_23642]; exact h_loc_14010)
      (by rw [h_loc_9333, h_loc_23642])).trans ?_
    exact max_le (le_max_right _ _) (le_max_left _ _)
  have hei_103 : w (exi_101 D b 0 1) ≤ max (w (exi_101 D b 1 3)) (w 2 * E * P * N ^ 2) :=
    le_max_of_le_right (h_lt_370.trans double_block_equiv_1)
  have h23 : w (exi_101 D b 2 3) ≤ max (w (exi_101 D b 1 3)) (w 2 * E * P * N ^ 2) :=
    le_max_of_le_right (h_loc_6044.trans double_block_equiv_1)
  have h13 : w (exi_101 D b 1 3) ≤ max (w (exi_101 D b 1 3)) (w 2 * E * P * N ^ 2) := le_max_left _ _
  have hdiag : ∀ i, w (exi_101 D b i i) = 0 := fun i => by simp [exi_101]
  have szp_100 : ∀ i j, w (exi_101 D b i j) ≤ max (w (exi_101 D b 1 3)) (w 2 * E * P * N ^ 2) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.isValue] <;>
      first
      | exact hei_103 | exact h23 | exact h13 | exact h_loc_5483 | exact h12 | exact h_ne_143
      | (rw [ope_100]; first | exact hei_103 | exact h23 | exact h13 | exact h_loc_5483 | exact h12 | exact h_ne_143)
      | (rw [hdiag]; exact zero_le)
  have h_le_3913 : P * N ^ 2 ≤ max (w (exi_101 D b 1 3)) (w 2 * E * P * N ^ 2) := by
    rw [← ht]; exact Finset.sup_le fun q _ => szp_100 q.1 q.2
  have h_loc_7530 : w (exi_101 D b 1 3) = P * N ^ 2 := by
    refine le_antisymm (mat_106 1 3) ?_
    rcases le_max_iff.mp h_le_3913 with h | h
    · exact h
    · exact absurd (h_loc_23734.trans_le h) (lt_irrefl _)
  have cross_difference_mem : w (exi_101 D b 1 2) ≤ max (w 2 * E * P * N ^ 2) (w (exi_101 D b 0 2)) :=
    val_109 w h_ne_zero_158 (q := b 2) (r := b 1) (Y := exi_101 D b 1 0) (Z := exi_101 D b 0 2)
      (by simp only [exi_101]; ring) (by rw [hb2, h_loc_9333, ope_100]; exact h_loc_14010) (by rw [h_loc_23642, h_loc_9333])
  have exists_galois_compatible_level : w (exi_101 D b 1 3) ≤ max (max (w 2 * E * P * N ^ 2) (w (exi_101 D b 0 2)))
      (w 2 * E * P * N ^ 2) :=
    val_109 w h_loc_9720 (q := b 3) (r := b 1) (Y := exi_101 D b 1 2) (Z := exi_101 D b 2 3)
      (by simp only [exi_101]; ring) (by rw [h_mem_2364, hb2]; exact mul_le_mul_right cross_difference_mem _)
      (by rw [h_loc_23642, hb2]; exact h_le_4489)
  have h_loc_18900 : w (exi_101 D b 0 2) = P * N ^ 2 := by
    refine le_antisymm (mat_106 0 2) ?_
    have hT : P * N ^ 2 ≤ max (w (exi_101 D b 0 2)) (w 2 * E * P * N ^ 2) := by
      rw [← h_loc_7530]
      exact exists_galois_compatible_level.trans (max_le (max_le (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _))
    rcases le_max_iff.mp hT with h | h
    · exact h
    · exact absurd (h_loc_23734.trans_le h) (lt_irrefl _)
  have hmid : exi_101 D b 1 3 * m768693 D δ b 3 = exi_101 D b 1 0 * m768693 D δ b 0 + exi_101 D b 1 2 * m768693 D δ b 2 := by
    simp only [exi_101, m768693, row_100, Matrix.det_fin_three, Matrix.of_apply]
    simp [Fin.succAbove]
    ring
  have h_le_6453 : w (m768693 D δ b 3) ≤ w 2 * E * P * N ^ 3 := by
    have hq : w (exi_101 D b 1 0) * w (m768693 D δ b 0) ≤ w (exi_101 D b 1 3) * (w 2 * E * P * N ^ 3) := by
      rw [ope_100, h_loc_7530]
      calc w (exi_101 D b 0 1) * w (m768693 D δ b 0) ≤ w 2 * E ^ 2 * P * N ^ 2 * (P * N ^ 3) :=
            mul_le_mul' h_lt_370 (hle_129 0)
        _ = P * N ^ 2 * (w 2 * E * P * N ^ 3) * E := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ P * N ^ 2 * (w 2 * E * P * N ^ 3) * 1 := mul_le_mul_right hE _
        _ = _ := mul_one _
    have hr : w (exi_101 D b 1 2) * w (m768693 D δ b 2) ≤ w (exi_101 D b 1 3) * (w 2 * E * P * N ^ 3) := by
      rw [h_loc_7530]; exact mul_le_mul' (mat_106 1 2) h_le_1959
    have := val_109 w (by rw [h_loc_7530]; exact adj_101) hmid hq hr
    rwa [max_self] at this
  have hkmi : m768693 D δ (tra_100 1 b) 2 = -m768693 D δ b 3 := by
    simp only [m768693, row_100, tra_100, Matrix.det_fin_three, Matrix.of_apply]
    simp [Fin.succAbove]
    ring
  have h_loc_23924 : loc_100 (tra_100 1 b) = -loc_100 b := by
    simp only [loc_100]
    show b 1 ^ 8 - b 0 ^ 8 = -(b 0 ^ 8 - b 1 ^ 8)
    ring
  have h_loc_8820 : exi_101 D (tra_100 1 b) 1 3 = exi_101 D b 0 2 := by simp only [exi_101]; rfl
  have h_loc_19001 : exi_101 D (tra_100 1 b) 0 1 = exi_101 D b 1 0 := by simp only [exi_101]; rfl
  have hA := las_102 D w δ b hN hE hb2 h_mem_2364 h_loc_9333.le h_le_1959 hbe h_loc_7530
  have hB := las_102 D w δ (tra_100 1 b) hN hE (h_mem_2364 : w (tra_100 1 b 2) = N)
    (hb2 : w (tra_100 1 b 3) = N) (h_loc_23642.le : w (tra_100 1 b 0) ≤ E * N)
    (by rw [hkmi, Valuation.map_neg]; exact h_le_6453) (by rw [h_loc_23924, Valuation.map_neg]; exact hbe)
    (by rw [h_loc_8820]; exact h_loc_18900)
  rw [h_loc_19001, ope_100] at hB
  have hd : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
    have h_loc_9582 := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      show (8 - 1 : ℕ) = 7 from rfl] at h_loc_9582
    have h_loc_17763 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h_loc_17763
    linear_combination h_loc_9582
  have local_valuation_transfer_of_variable_family : b 2 ^ 8 * b 0 * b 1 * exi_101 D b 2 3 =
      b 0 ^ 8 * b 2 * b 3 * exi_101 D b 0 1 + loc_100 b * b 0 * b 2 * exi_101 D b 1 3 := by
    simp only [loc_100, exi_101]
    linear_combination (b 0 * b 1 * b 2 * b 3) * hd - (b 0 * b 1 * b 2 * D (b 3)) * hs.eq
  have hz : w (exi_101 D b 2 3) ≤ max (w (exi_101 D b 0 1)) (w 2 * w 2 * E ^ 2 * P * N ^ 2) := by
    have hpz : w (b 2 ^ 8 * b 0 * b 1) ≠ 0 := by
      simp only [map_mul, map_pow]
      rw [hb2, h_loc_9333, h_loc_23642]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hN) h_loc_13491) h_loc_13491
    refine val_109 w hpz local_valuation_transfer_of_variable_family ?_ ?_
    · simp only [map_mul, map_pow]
      rw [h_loc_9333, h_loc_23642, hb2, h_mem_2364]
      refine mul_le_mul_left ?_ _
      calc (E * N) ^ 8 * N * N = N ^ 8 * (E * N) * (E * N) * E ^ 6 := by
            simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ N ^ 8 * (E * N) * (E * N) * 1 := mul_le_mul_right (pow_le_one' hE 6) _
        _ = _ := mul_one _
    · simp only [map_mul, map_pow]
      rw [h_loc_9333, hb2, h_loc_23642, h_loc_7530]
      calc w (loc_100 b) * (E * N) * N * (P * N ^ 2) ≤
            w 2 * w 2 * E ^ 8 * N ^ 8 * (E * N) * N * (P * N ^ 2) :=
            mul_le_mul_left (mul_le_mul_left (mul_le_mul_left hbe _) _) _
        _ = N ^ 8 * (E * N) * (E * N) * (w 2 * w 2 * E ^ 2 * P * N ^ 2) * E ^ 5 := by
            simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ N ^ 8 * (E * N) * (E * N) * (w 2 * w 2 * E ^ 2 * P * N ^ 2) * 1 :=
            mul_le_mul_right (pow_le_one' hE 5) _
        _ = _ := mul_one _
  have int_109 : w (exi_101 D b 2 3) * P * N ^ 11 ≤
      max (w (exi_101 D b 0 1) * P * N ^ 11) (w 2 * w 2 * E ^ 2 * P ^ 2 * N ^ 13) := by
    refine (mul_le_mul_left (mul_le_mul_left hz _) _).trans (le_of_eq ?_)
    rw [max_mul_right, max_mul_right]
    congr 1
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hdist : ∀ x y z : Γ, max (max x y) z = max (max x z) (max y z) := fun x y z =>
    le_antisymm
      (max_le (max_le (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_right (le_max_left _ _)))
        (le_max_of_le_left (le_max_right _ _)))
      (max_le (max_le (le_max_of_le_left (le_max_left _ _)) (le_max_right _ _))
        (max_le (le_max_of_le_left (le_max_right _ _)) (le_max_right _ _)))
  rw [hdist, hA, hB, max_self]
  apply le_antisymm
  · exact max_le (le_max_of_le_left (le_max_left _ _)) (le_max_right _ _)
  · exact max_le (max_le (le_max_left _ _) int_109) (le_max_right _ _)

theorem val_194 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {Z : Γ}
    (hx : w x ≤ Z) (hy : w y ≤ Z) : w (x + y) ≤ Z :=
  (Valuation.map_add w x y).trans (max_le hx hy)

theorem val_129 {F : Type} [Field F] (w : Valuation F Γ) {x c : F} {B : Γ}
    (hc : w c ≤ B) (he : w (x * (x + 2 * c)) ≤ w 4 * B ^ 2) : w x ≤ w 2 * B := by
  by_contra h
  rw [not_le] at h
  have h_lt_1297 : w (2 * c) < w x := by
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_mul' le_rfl hc) h
  have hy : w (x + 2 * c) = w x := Valuation.map_add_eq_of_lt_left w h_lt_1297
  have h4 : w (4 : F) = w 2 ^ 2 := by rw [← map_pow]; norm_num
  rw [map_mul, hy, h4, ← mul_pow, ← sq] at he
  exact absurd he (not_le.mpr (pow_lt_pow_left₀ h zero_le (by norm_num)))

theorem mul_111 {A N Y : Γ} (n : ℕ) (hA : A ≠ 0) (h : N ≤ Y * A ^ n) :
    A * (N / A ^ (n + 1)) ≤ Y := by
  have hp : (0 : Γ) < A ^ (n + 1) := pow_pos (zero_lt_iff.mpr hA) _
  rw [← mul_div_assoc, div_le_iff₀ hp, pow_succ, mul_comm A N, ← mul_assoc]
  exact mul_le_mul' h le_rfl

theorem can_100 {x y c : Γ} (hc : c ≠ 0) (h : c * x ≤ c * y) : x ≤ y := by
  have := mul_le_mul' (le_refl c⁻¹) h
  rwa [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hc, one_mul, one_mul] at this

theorem fir_101 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (analytic_polynomial_condition_of_special_linear : b 0 ≠ 0) (h : e721402 w b < 1) : w (b 0) < n746359 w b ∧ w (b 1) < n746359 w b := by
  have hle : ∀ i, w (b i) ≤ n746359 w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have hn : n746359 w b ≠ 0 := max_121 w b analytic_polynomial_condition_of_special_linear
  constructor
  · refine lt_of_le_of_ne (hle 0) fun e => ?_
    have : e721402 w b = 1 := by
      unfold e721402; rw [max_eq_left ((hle 1).trans e.symm.le), e, div_self hn]
    exact lt_irrefl _ (this ▸ h)
  · refine lt_of_le_of_ne (hle 1) fun e => ?_
    have : e721402 w b = 1 := by
      unfold e721402; rw [max_eq_right ((hle 0).trans e.symm.le), e, div_self hn]
    exact lt_irrefl _ (this ▸ h)

theorem sma_110 (hR : Bou_100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (b : Fin 4 → F) (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (hs : Com_101 D b)
    (hpn : exists_factorial_unit_bound D w b < e721402 w b * f670928 D w b) (hmn : exi_136 D w δ b 2 ≤ w 2 * e721402 w b * f670928 D w b)
    (hnb : o097893 w b ≤ w 4 * e721402 w b ^ 8) (hb2 : w (b 2) = n746359 w b) (h_mem_2364 : w (b 3) = n746359 w b) :
    w (m768693 D δ b 3) ≤ w 2 * e721402 w b * f670928 D w b * n746359 w b ^ 3 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hA : n746359 w b ≠ 0 := max_121 w b (hs.ne 0)
  have hp : ∀ n : ℕ, (0 : Γ) < n746359 w b ^ n := fun n => pow_pos (zero_lt_iff.mpr hA) n
  have hle : ∀ i, w (b i) ≤ n746359 w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have h_loc_7207 := nor_105 w b
  have h_le_6587 : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff w).mpr two_ne_zero
  have hbe : w (loc_100 b) ≤ w 4 * n746359 w b ^ 8 := by
    have h := hnb
    unfold o097893 at h
    refine ((div_le_iff₀ (hp 8)).mp h).trans (mul_le_mul' ?_ le_rfl)
    exact mul_le_of_le_one_right' (pow_le_one' h_loc_7207 8)
  have mat_106 : w (exi_101 D b 0 1) ≤ e721402 w b * f670928 D w b * n746359 w b ^ 2 := by
    have h := hpn.le
    unfold exists_factorial_unit_bound at h
    exact (div_le_iff₀ (hp 2)).mp h
  have par_101 : w (m768693 D δ b 2) ≤ w 2 * e721402 w b * f670928 D w b * n746359 w b ^ 3 := by
    have h := hmn
    unfold exi_136 at h
    exact (div_le_iff₀ (hp 3)).mp h
  have hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
    have h := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    norm_num at h
    linear_combination h / 8
  have local_valuation_transfer_of_variable_family : b 2 ^ 7 * m768693 D δ b 3 = b 3 ^ 7 * m768693 D δ b 2 -
      4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2)) *
        exi_101 D b 0 1 := by
    simp only [m768693, row_100, Matrix.det_fin_three, exi_101, Fin.succAbove, Matrix.of_apply,
      Function.comp_apply]
    simp
    linear_combination (4 * (δ (b 0) * D (b 1) - δ (b 1) * D (b 0))) * hs.eq +
      (4 * (b 0 * δ (b 1) - b 1 * δ (b 0))) * hD
  have hI := (hR K F w δ h2 hap).1 b hs.eq
  have hB : ∀ i, w (b i ^ 4) ≤ n746359 w b ^ 4 := fun i => by
    rw [map_pow]; exact pow_le_pow_left' (hle i) 4
  have h_le_1445 : w 4 * n746359 w b ^ 8 = w 4 * (n746359 w b ^ 4) ^ 2 := by rw [← pow_mul]
  have e1 : w (b 0 ^ 4 - b 1 ^ 4) ≤ w 2 * n746359 w b ^ 4 := by
    refine val_129 w (hB 1) ?_
    have e : (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 1 ^ 4 + 2 * b 1 ^ 4) = loc_100 b := by
      unfold loc_100; ring
    rw [e, ← h_le_1445]; exact hbe
  have e2 : w (b 3 ^ 4 - b 2 ^ 4) ≤ w 2 * n746359 w b ^ 4 := by
    refine val_129 w (hB 2) ?_
    have e : (b 3 ^ 4 - b 2 ^ 4) * (b 3 ^ 4 - b 2 ^ 4 + 2 * b 2 ^ 4) = -loc_100 b := by
      unfold loc_100; linear_combination hs.eq
    rw [e, Valuation.map_neg, ← h_le_1445]; exact hbe
  have h_le_1065 : w (b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ≤ w 2 * n746359 w b ^ 4 := by
    have e : b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4 =
        (b 0 ^ 4 - b 1 ^ 4) + (b 3 ^ 4 - b 2 ^ 4) := by ring
    rw [e]; exact val_194 w e1 e2
  have hsq : w ((b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2) ≤ w 2 * n746359 w b ^ 8 := by
    rw [map_div₀, map_pow, div_le_iff₀ (zero_lt_iff.mpr h_le_6587)]
    calc _ ≤ (w 2 * n746359 w b ^ 4) ^ 2 := pow_le_pow_left' h_le_1065 2
      _ = w 2 * n746359 w b ^ 8 * w 2 := by
        simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  have h_loc_6363 : w (4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) -
      b 2 ^ 7 * δ (b 2))) ≤ w 2 * n746359 w b ^ 8 := by
    rw [← add_sub_cancel_right (4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) -
      b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2))) ((b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2)]
    exact (Valuation.map_sub w _ _).trans (max_le hI hsq)
  have h_loc_12220 : w (b 2 ^ 7) = n746359 w b ^ 7 := by rw [map_pow, hb2]
  apply can_100 (pow_ne_zero 7 hA)
  rw [← h_loc_12220, ← map_mul, local_valuation_transfer_of_variable_family]
  refine (Valuation.map_sub w _ _).trans (max_le ?_ ?_)
  · rw [map_mul, map_pow, h_mem_2364, h_loc_12220]
    exact mul_le_mul' le_rfl par_101
  · rw [map_mul, h_loc_12220]
    calc _ ≤ w 2 * n746359 w b ^ 8 * (e721402 w b * f670928 D w b * n746359 w b ^ 2) := mul_le_mul' h_loc_6363 mat_106
      _ = _ := by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]

theorem cor_102 (hR : Bou_100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (finite_criterion_of_specialization : ∀ g, sum_109 (w g) = 0) (hs : Com_101 D b)
    (hem : e721402 w b < 1) (hpn : exists_factorial_unit_bound D w b < e721402 w b * f670928 D w b)
    (hmn : exi_136 D w δ b 2 ≤ w 2 * e721402 w b * f670928 D w b) (hjm : wei_130 D w δ b ≤ f670928 D w b)
    (hnn : o153732 D w b ≤ w 2 * e721402 w b ^ 2 * f670928 D w b) (hnb : o097893 w b ≤ w 4 * e721402 w b ^ 8)
    (hb2 : w (b 2) = n746359 w b) (h_mem_2364 : w (b 3) = n746359 w b) (hle_126 : Wro_100 D w δ b)
    (k : Fin 4) (hk : k = 2 ∨ k = 3) (c : Fin 3) (hc : w (tra_100 k b (Fin.castSucc c)) = n746359 w b) :
    n746359 w b * w (der_103 D δ (tra_100 k b) c) ≤
      max (o153732 D w b * f670928 D w b) (w 4 * (e721402 w b * f670928 D w b) ^ 2) := by
  have hA : n746359 w b ≠ 0 := max_121 w b (hs.ne 0)
  have hp : ∀ n : ℕ, (0 : Γ) < n746359 w b ^ n := fun n => pow_pos (zero_lt_iff.mpr hA) n
  have hle : ∀ i, w (b i) ≤ n746359 w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have h4 : w (4 : F) = w 2 ^ 2 := by rw [← map_pow]; norm_num
  have thr_100 := sma_110 hR D w δ b h2 hap hs hpn hmn hnb hb2 h_mem_2364
  have par_101 : w (m768693 D δ b 2) ≤ w 2 * e721402 w b * f670928 D w b * n746359 w b ^ 3 := by
    have h := hmn
    unfold exi_136 at h
    exact (div_le_iff₀ (hp 3)).mp h
  have hpe : ∀ i j, w (exi_101 D b i j) ≤ f670928 D w b * n746359 w b ^ 2 := fun i j => by
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2))
      (Finset.mem_univ (i, j))
    refine h.trans (le_of_eq ?_)
    unfold f670928
    exact (div_mul_cancel₀ _ (pow_ne_zero 2 hA)).symm
  have h_le_186 : w (exi_101 D b 0 1) ≤ o153732 D w b * n746359 w b ^ 2 := by
    unfold o153732
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hA)]
    exact le_max_left _ _
  have h_le_1390 : w (exi_101 D b 1 0) ≤ o153732 D w b * n746359 w b ^ 2 := by
    have e : exi_101 D b 1 0 = -exi_101 D b 0 1 := by unfold exi_101; ring
    rw [e, Valuation.map_neg]; exact h_le_186
  have pol_110 : ∀ x : F, w x ≤ w 2 * e721402 w b * f670928 D w b * n746359 w b ^ 3 →
      w (x ^ 2) ≤ max (o153732 D w b * f670928 D w b) (w 4 * (e721402 w b * f670928 D w b) ^ 2) * n746359 w b ^ 6 := by
    intro x hx
    rw [map_pow]
    calc w x ^ 2 ≤ (w 2 * e721402 w b * f670928 D w b * n746359 w b ^ 3) ^ 2 := pow_le_pow_left' hx 2
      _ = w 4 * (e721402 w b * f670928 D w b) ^ 2 * n746359 w b ^ 6 := by
        rw [h4]; simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
      _ ≤ _ := mul_le_mul' (le_max_right _ _) le_rfl
  have polynomial_relation_iff : ∀ u v p q : F, w u ≤ n746359 w b → w v ≤ n746359 w b → w p ≤ f670928 D w b * n746359 w b ^ 2 →
      w q ≤ o153732 D w b * n746359 w b ^ 2 → w (u * v * p * q) ≤
        max (o153732 D w b * f670928 D w b) (w 4 * (e721402 w b * f670928 D w b) ^ 2) * n746359 w b ^ 6 := by
    intro u v p q hu wed_100 hp' hq
    rw [map_mul, map_mul, map_mul]
    calc _ ≤ n746359 w b * n746359 w b * (f670928 D w b * n746359 w b ^ 2) * (o153732 D w b * n746359 w b ^ 2) :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' hu wed_100) hp') hq
      _ = o153732 D w b * f670928 D w b * n746359 w b ^ 6 := by
        simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
      _ ≤ _ := mul_le_mul' (le_max_left _ _) le_rfl
  have combined_bound_eq : ∀ s u p : F, w s ≤ n746359 w b ^ 8 → w u ≤ n746359 w b → w p ≤ f670928 D w b * n746359 w b ^ 2 →
      w (s * u * p) ≤ f670928 D w b * n746359 w b ^ 11 := by
    intro s u p hs' hu hp'
    rw [map_mul, map_mul]
    calc _ ≤ n746359 w b ^ 8 * n746359 w b * (f670928 D w b * n746359 w b ^ 2) :=
          mul_le_mul' (mul_le_mul' hs' hu) hp'
      _ = _ := by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  have hle_109 : ∀ i, w (b i ^ 8) ≤ n746359 w b ^ 8 := fun i => by
    rw [map_pow]; exact pow_le_pow_left' (hle i) 8
  have hlo_152 : ∀ i j, w (b i ^ 8 - b j ^ 8) ≤ n746359 w b ^ 8 := fun i j =>
    (Valuation.map_sub w _ _).trans (max_le (hle_109 i) (hle_109 j))
  have hB : ∀ (x q t : F) (i : Fin 4), w (b i) = n746359 w b → w (x ^ 2) ≤
      max (o153732 D w b * f670928 D w b) (w 4 * (e721402 w b * f670928 D w b) ^ 2) * n746359 w b ^ 6 →
      w q ≤ o153732 D w b * n746359 w b ^ 2 → w t ≤ f670928 D w b * n746359 w b ^ 11 →
      w (b i ^ 7 * x ^ 2 + q * t) ≤
        max (o153732 D w b * f670928 D w b) (w 4 * (e721402 w b * f670928 D w b) ^ 2) * n746359 w b ^ 13 := by
    intro x q t i hi hx hq ht
    refine val_194 w ?_ ?_
    · rw [map_mul, map_pow, hi]
      calc _ ≤ n746359 w b ^ 7 * (max (o153732 D w b * f670928 D w b) (w 4 * (e721402 w b * f670928 D w b) ^ 2) *
            n746359 w b ^ 6) := mul_le_mul' le_rfl hx
        _ = _ := by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
    · rw [map_mul]
      calc _ ≤ o153732 D w b * n746359 w b ^ 2 * (f670928 D w b * n746359 w b ^ 11) := mul_le_mul' hq ht
        _ = o153732 D w b * f670928 D w b * n746359 w b ^ 13 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
        _ ≤ _ := mul_le_mul' (le_max_left _ _) le_rfl
  obtain ⟨analytic_at_of_local_condition, l1⟩ := fir_101 w b (hs.ne 0) hem
  have hc3 : c = 0 ∨ c = 1 ∨ c = 2 := (by decide : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2) c
  rcases hk with rfl | rfl <;> rcases hc3 with rfl | rfl | rfl
  · have e : der_103 D δ (tra_100 2 b) 0 =
        (m768693 D δ b 2 ^ 2 + b 3 * b 0 * exi_101 D b 3 1 * exi_101 D b 0 1) / b 2 ^ 7 := by
      simp only [der_103, tra_100, exi_116, gro_100, m768693, row_100, exi_101, Matrix.det_fin_three,
        Fin.succAbove, Matrix.of_apply, Function.comp_apply]
      simp
      ring
    rw [e, map_div₀, map_pow, hb2]
    exact mul_111 6 hA (val_194 w (pol_110 _ par_101)
      (polynomial_relation_iff _ _ _ _ (hle 3) (hle 0) (hpe 3 1) h_le_186))
  · have e : der_103 D δ (tra_100 2 b) 1 =
        (b 2 ^ 7 * m768693 D δ b 3 ^ 2 + exi_101 D b 0 1 * (b 3 ^ 8 * b 1 * exi_101 D b 2 0 +
          (b 2 ^ 8 - b 0 ^ 8) * b 2 * exi_101 D b 0 1)) / b 3 ^ 14 := by
      simp only [der_103, tra_100, exi_116, dis_108, loc_100, m768693, row_100, exi_101, Matrix.det_fin_three,
        Fin.succAbove, Matrix.of_apply, Function.comp_apply]
      simp
      ring
    rw [e, map_div₀, map_pow, h_mem_2364]
    exact mul_111 13 hA (hB _ _ _ 2 hb2 (pol_110 _ thr_100) h_le_186
      (val_194 w (combined_bound_eq _ _ _ (hle_109 3) (hle 1) (hpe 2 0))
        (combined_bound_eq _ _ _ (hlo_152 2 0) (hle 2) (hpe 0 1))))
  · exfalso
    have h := hc
    simp [tra_100, exi_116] at h
    exact absurd h (ne_of_lt analytic_at_of_local_condition)
  · have e : der_103 D δ (tra_100 3 b) 0 =
        (m768693 D δ b 3 ^ 2 + b 2 * b 1 * exi_101 D b 2 0 * exi_101 D b 1 0) / b 3 ^ 7 := by
      simp only [der_103, tra_100, gro_100, m768693, row_100, exi_101, Matrix.det_fin_three,
        Fin.succAbove, Matrix.of_apply, Function.comp_apply]
      simp
      ring
    rw [e, map_div₀, map_pow, h_mem_2364]
    exact mul_111 6 hA (val_194 w (pol_110 _ thr_100)
      (polynomial_relation_iff _ _ _ _ (hle 2) (hle 1) (hpe 2 0) h_le_1390))
  · have e : der_103 D δ (tra_100 3 b) 1 =
        (b 3 ^ 7 * m768693 D δ b 2 ^ 2 + exi_101 D b 1 0 * (b 2 ^ 8 * b 0 * exi_101 D b 3 1 +
          (b 3 ^ 8 - b 1 ^ 8) * b 3 * exi_101 D b 1 0)) / b 2 ^ 14 := by
      simp only [der_103, tra_100, dis_108, loc_100, m768693, row_100, exi_101, Matrix.det_fin_three,
        Fin.succAbove, Matrix.of_apply, Function.comp_apply]
      simp
      ring
    rw [e, map_div₀, map_pow, hb2]
    exact mul_111 13 hA (hB _ _ _ 3 h_mem_2364 (pol_110 _ par_101) h_le_1390
      (val_194 w (combined_bound_eq _ _ _ (hle_109 2) (hle 0) (hpe 3 1))
        (combined_bound_eq _ _ _ (hlo_152 3 1) (hle 3) (hpe 1 0))))
  · exfalso
    have h := hc
    simp [tra_100] at h
    exact absurd h (ne_of_lt l1)

def first_pair_perm : Equiv.Perm (Fin 4) := ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩

def second_pair_perm : Equiv.Perm (Fin 4) := ⟨![3, 2, 1, 0], ![3, 2, 1, 0], by decide, by decide⟩

theorem max_113 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (k : Fin 4) : n746359 w (tra_100 k b) = n746359 w b := by
  fin_cases k
  · rfl
  · show n746359 w (tra_100 1 b) = n746359 w b
    have e : tra_100 1 b = fun i => b (first_pair_perm i) := by funext i; fin_cases i <;> rfl
    rw [e]; exact uni_106 first_pair_perm (fun i => w (b i))
  · show n746359 w (exi_116 b) = n746359 w b
    exact fou_109 w b
  · show n746359 w (tra_100 3 b) = n746359 w b
    have e : tra_100 3 b = fun i => b (second_pair_perm i) := by funext i; fin_cases i <;> rfl
    rw [e]; exact uni_106 second_pair_perm (fun i => w (b i))

theorem mat_102 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) : der_103 D δ b 0 = gro_100 D δ b :=
  rfl

theorem mat_107 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) :
    der_103 D δ b 1 = dis_108 D δ ![b 0, b 2, b 1, b 3] :=
  rfl

theorem thi_104 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) : der_103 D δ b 2 = dis_108 D δ b :=
  rfl

theorem fin_three_cases : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2 := by decide

theorem eig_121 {x y : Γ} (h : x < y) : x ^ 8 < y ^ 8 := by
  exact pow_lt_pow_left₀ h zero_le (by norm_num)

theorem exi_143 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    ∃ c : Fin 3, w (b (Fin.castSucc c)) = n746359 w b ∧
      val_173 D w δ b = n746359 w b * w (der_103 D δ b c) := by
  have hle : ∀ i, w (b i) ≤ n746359 w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  by_cases h0 : w (b 0) = n746359 w b
  · exact ⟨0, h0, by rw [val_173, if_pos h0]; rfl⟩
  by_cases h2 : w (b 2) = n746359 w b
  · exact ⟨2, h2, by rw [val_173, if_neg h0, if_pos h2]; rfl⟩
  refine ⟨1, ?_, by rw [val_173, if_neg h0, if_neg h2]; rfl⟩
  show w (b 1) = n746359 w b
  by_contra h1
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (b i))
  have analytic_at_of_local_condition := lt_of_le_of_ne (hle 0) h0
  have l1 := lt_of_le_of_ne (hle 1) h1
  have exists_square_decomposition_of_quartic := lt_of_le_of_ne (hle 2) h2
  have h3 : w (b 3) = n746359 w b := by
    fin_cases i
    · exact absurd hi.symm h0
    · exact absurd hi.symm h1
    · exact absurd hi.symm h2
    · exact hi.symm
  have e : b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 - b 0 ^ 8 := by rw [← hb]; ring
  have hlt : ∀ j, w (b j) < n746359 w b → w (b j ^ 8) < n746359 w b ^ 8 := fun j hj => by
    rw [map_pow]; exact eig_121 hj
  have : w (b 3 ^ 8) < n746359 w b ^ 8 := by
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (lt_of_le_of_lt
      (Valuation.map_add _ _ _) (max_lt (hlt 1 l1) (hlt 2 exists_square_decomposition_of_quartic))) (hlt 0 analytic_at_of_local_condition))
  rw [map_pow, h3] at this
  exact lt_irrefl _ this

theorem bas_105 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir) (b : Fin 4 → F) (i : Fin 4)
    (hb : ∀ j, b j ≠ 0) (h : S.w d (b i) = n746359 (S.w d) b) : S.wei_121 (b i) = n746359 S.wei_121 b := by
  have hA : sum_109 (n746359 S.wei_121 b) = 0 := sec_105 _ fun j _ => S.sum_compl_eq_zero_1 _
  have n1 : S.wei_121 (b i) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hb i)
  have power_growth_estimate_of_le_pow : n746359 S.wei_121 b ≠ 0 := max_121 S.wei_121 b (hb 0)
  refine eqo_102 n1 power_growth_estimate_of_le_pow ?_ (by rw [S.sum_compl_eq_zero_1, hA])
  rw [← S.size d, h]; exact (valuation_norm_congruent (dir_106 S d) b).2

theorem sma_104 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (analytic_polynomial_condition_of_special_linear : b 0 ≠ 0) (h : e721402 w b < 1) : w (b 0) < n746359 w b ∧ w (b 1) < n746359 w b := by
  have hle : ∀ i, w (b i) ≤ n746359 w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have hn : n746359 w b ≠ 0 := max_121 w b analytic_polynomial_condition_of_special_linear
  constructor
  · refine lt_of_le_of_ne (hle 0) fun e => ?_
    have : e721402 w b = 1 := by
      unfold e721402; rw [max_eq_left ((hle 1).trans e.symm.le), e, div_self hn]
    exact lt_irrefl _ (this ▸ h)
  · refine lt_of_le_of_ne (hle 1) fun e => ?_
    have : e721402 w b = 1 := by
      unfold e721402; rw [max_eq_right ((hle 0).trans e.symm.le), e, div_self hn]
    exact lt_irrefl _ (this ▸ h)

theorem log_110 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h0x : sum_109 x = 0) (h_ne_zero_346 : sum_109 y = 0)
    (h : eta_100 x ≤ eta_100 y) : x ≤ y := by
  rcases lt_or_eq_of_le h with h | h
  · exact (lto_106 hy h).le
  · exact (eqo_102 hx hy h (h0x.trans h_ne_zero_346.symm)).le

theorem max_107 {A B E C : Γ} (h : max A E = max B E) (hc : E ≤ C) :
    max A C = max B C :=
  calc max A C = max (max A E) C := by rw [max_assoc, max_eq_right hc]
    _ = max (max B E) C := by rw [h]
    _ = max B C := by rw [max_assoc, max_eq_right hc]

theorem max_114 (f : Fin 4 → Γ) {Y E : Γ} (h : ∀ k, max (f k) E = max Y E) :
    max (Finset.univ.sup f) E = max Y E := by
  apply le_antisymm
  · refine max_le (Finset.sup_le fun k _ => ?_) (le_max_right _ _)
    rw [← h k]; exact le_max_left _ _
  · rw [← h 0]; exact max_le_max (Finset.le_sup (Finset.mem_univ 0)) le_rfl

theorem max_111 (f : Fin 4 → Γ) {Y E : Γ} (h : max (max (f 0) (f 1)) E = max Y E)
    (h2 : f 2 ≤ max Y E) (h3 : f 3 ≤ max Y E) : max (Finset.univ.sup f) E = max Y E := by
  apply le_antisymm
  · refine max_le (Finset.sup_le fun k _ => ?_) (le_max_right _ _)
    fin_cases k
    · rw [← h]; exact le_max_of_le_left (le_max_left _ _)
    · rw [← h]; exact le_max_of_le_left (le_max_right _ _)
    · exact h2
    · exact h3
  · rw [← h]
    exact max_le_max (max_le (Finset.le_sup (Finset.mem_univ 0))
      (Finset.le_sup (Finset.mem_univ 1))) le_rfl

theorem gen_104 (hR : Bou_100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (d : S.Dir)
    (b : Fin 4 → F) (X : Γ) (qua_113 : Com_101 D b) (hX : sum_109 X = 0) (h_loc_24386 : X ≠ 0)
    (h_loc_16777 : distinguished_value_1 D (S.w d) (S.δ d) b ≤ X ^ 2) (h_loc_8439 : distinguished_value_1 D (S.w d) (S.δ d) b ≠ 0)
    (h_exists_3 : eta_100 (distinguished_value_1 D (S.w d) (S.δ d) b) =
      eta_100 ((S.w d 2 * (e721402 (S.w d) b * f670928 D (S.w d) b) ^ 2) ^ 2))
    (h_mem_2233 : (e721402 S.wei_121 b = 1 ∧ measure_regular_on D S.wei_121 (S.δ d) b) ∨
      (e721402 S.wei_121 b < 1 ∧ exists_factorial_unit_bound D S.wei_121 b < e721402 S.wei_121 b * f670928 D S.wei_121 b ∧
        exi_136 D S.wei_121 (S.δ d) b 2 ≤ e721402 S.wei_121 b * f670928 D S.wei_121 b)) :
    eta_100 (max (dis_105 D (S.w d) (S.δ d) b) (S.wei_121 2 * X)) =
      eta_100 (max (o153732 D (S.w d) b * f670928 D (S.w d) b) (S.wei_121 2 * X)) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨h_le_1616, h_le_6357⟩ := log_118 S d b qua_113 h_exists_3
  have h_loc_3674 : ∀ k : Fin 4,
      tra_100 k b 0 ^ 8 + tra_100 k b 3 ^ 8 = tra_100 k b 1 ^ 8 + tra_100 k b 2 ^ 8 := by
    intro k; have e := qua_113.eq
    fin_cases k
    · exact e
    · show b 1 ^ 8 + b 2 ^ 8 = b 0 ^ 8 + b 3 ^ 8; exact e.symm
    · show b 2 ^ 8 + b 1 ^ 8 = b 3 ^ 8 + b 0 ^ 8; linear_combination (-1 : F) * e
    · show b 3 ^ 8 + b 0 ^ 8 = b 2 ^ 8 + b 1 ^ 8; linear_combination e
  have h_ne_210 : ∀ k j, tra_100 k b j ≠ 0 := by
    intro k j
    fin_cases k <;> fin_cases j <;>
      first | exact qua_113.ne 0 | exact qua_113.ne 1 | exact qua_113.ne 2 | exact qua_113.ne 3
  choose c h_le_1258 hcf using fun k => exi_143 D (S.w d) (S.δ d) (tra_100 k b) (h_loc_3674 k)
  have hne_110 : ∀ k, S.wei_121 (tra_100 k b (Fin.castSucc (c k))) = n746359 S.wei_121 (tra_100 k b) := fun k =>
    bas_105 S d (tra_100 k b) _ (h_ne_210 k) (h_le_1258 k)
  have sV : con_103 (dis_105 D (S.w d) (S.δ d) b) (Finset.univ.sup fun k =>
      n746359 S.wei_121 (tra_100 k b) * S.wei_121 (der_103 D (S.δ d) (tra_100 k b) (c k))) := by
    unfold dis_105
    refine con_103.ana_100 _ fun k _ => ?_
    rw [hcf k]
    exact (valuation_norm_congruent (dir_106 S d) _).mul (dir_106 S d _)
  have hp : exi_101 D b 0 1 ≠ 0 := qua_113.mat_109 0 1 (by decide)
  have h_ne_zero_539 : S.wei_121 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have matrix_regularity_of_small_parameter := qua_116 S.wei_121 b (qua_113.ne 0)
  have h_loc_23542 := inv_102 D S.wei_121 b (qua_113.ne 0) hp
  obtain ⟨local_pair_relation, hlo_118⟩ : ∃ local_pair_relation, local_pair_relation = S.wei_121 2 * (e721402 S.wei_121 b * f670928 D S.wei_121 b) ^ 2 := ⟨_, rfl⟩
  have h_ne_zero_1219 : local_pair_relation ≠ 0 := hlo_118 ▸ mul_ne_zero h_ne_zero_539 (pow_ne_zero _ (mul_ne_zero matrix_regularity_of_small_parameter h_loc_23542))
  have hA : sum_109 (n746359 S.wei_121 b) = 0 := sec_105 _ fun i _ => S.sum_compl_eq_zero_1 _
  have h_loc_9270 : sum_109 (f670928 D S.wei_121 b) = 0 :=
    zer_100 (sec_105 _ fun i _ => S.sum_compl_eq_zero_1 _) (sum_106 hA 2)
  have h_loc_25151 : sum_109 (e721402 S.wei_121 b) = 0 := zer_100 (coo_110 (S.sum_compl_eq_zero_1 _) (S.sum_compl_eq_zero_1 _)) hA
  have h_loc_20947 : sum_109 local_pair_relation = 0 := hlo_118 ▸ sum_108 (S.sum_compl_eq_zero_1 _)
    (sum_106 (sum_108 h_loc_25151 h_loc_9270) 2)
  have projective_family_weight_2 : con_103 (S.w d 2 * (e721402 (S.w d) b * f670928 D (S.w d) b) ^ 2) local_pair_relation := by
    rw [hlo_118, dir_112 S d]
    exact (con_103.exists_root_reflection_matrix _).mul (((quadratic_values_congruent_up_to_unit (dir_106 S d) b).mul (invariant_congruent_up_to_unit D (dir_106 S d) b)).pow 2)
  have l1 : eta_100 (local_pair_relation ^ 2) ≤ eta_100 (X ^ 2) := by
    rw [← (projective_family_weight_2.pow 2).2, ← h_exists_3]; exact fin_104 h_loc_8439 h_loc_16777
  have exists_square_decomposition_of_quartic : eta_100 local_pair_relation ≤ eta_100 X := by
    rw [sq, sq, val_131 h_ne_zero_1219 h_ne_zero_1219, val_131 h_loc_24386 h_loc_24386] at l1; linarith
  have h_le_3251 : local_pair_relation ≤ X := log_110 h_ne_zero_1219 h_loc_24386 h_loc_20947 hX exists_square_decomposition_of_quartic
  have h_loc_16937 : S.wei_121 4 * (e721402 S.wei_121 b * f670928 D S.wei_121 b) ^ 2 ≤ S.wei_121 2 * X := by
    have finite_prime_condition_of_max_valuation_diff : S.wei_121 4 = S.wei_121 2 * S.wei_121 2 := by rw [← map_mul]; norm_num
    rw [finite_prime_condition_of_max_valuation_diff, mul_assoc, ← hlo_118]
    exact mul_le_mul' le_rfl h_le_3251
  have hV : max (Finset.univ.sup fun k =>
      n746359 S.wei_121 (tra_100 k b) * S.wei_121 (der_103 D (S.δ d) (tra_100 k b) (c k)))
        (S.wei_121 4 * (e721402 S.wei_121 b * f670928 D S.wei_121 b) ^ 2) =
      max (o153732 D S.wei_121 b * f670928 D S.wei_121 b) (S.wei_121 4 * (e721402 S.wei_121 b * f670928 D S.wei_121 b) ^ 2) := by
    rcases h_mem_2233 with ⟨h_loc_7207, h_loc_1568⟩ | ⟨hem, hpn, hmn⟩
    ·
      have hr := h_loc_1568
      rw [measure_regular_on, if_neg (by rw [h_loc_7207]; exact lt_irrefl 1)] at hr
      obtain ⟨h_loc_21936, hnb, hnn, -⟩ := hr
      obtain ⟨h_arg_7781, h_arg_5531, -, hunit⟩ := wro_111 D S.wei_121 (S.δ d) b qua_113 h_le_6357
      have hu := hunit h_loc_7207 h_loc_21936 hnb
      rw [h_loc_7207, one_pow, mul_one] at h_arg_7781 h_arg_5531
      have hD := wei_129 hR D S.wei_121 (S.δ d) b S.small h_le_1616 S.sum_compl_eq_zero_1 qua_113 (hu 2) (hu 3) h_le_6357
      rw [h_loc_7207, mul_one] at hD
      have hE := cor_107 hR D S.wei_121 (S.δ d) b S.small h_le_1616 S.sum_compl_eq_zero_1 qua_113 hu h_le_6357
      have hF := bal_103 D S.wei_121 (S.δ d) b qua_113 hu hnn
      have hm : max (exi_136 D S.wei_121 (S.δ d) b 0) (exi_136 D S.wei_121 (S.δ d) b 2) ≤
          S.wei_121 2 * f670928 D S.wei_121 b := max_le hE hD
      have hjm : wei_130 D S.wei_121 (S.δ d) b ≤ S.wei_121 2 * f670928 D S.wei_121 b := by
        unfold wei_130
        refine Finset.sup_le fun k _ => ?_
        fin_cases k
        · exact hE
        · exact hF.1.trans hm
        · exact hD
        · exact hF.2.trans hm
      have hg : qua_102 D S.wei_121 (S.δ d) b := ⟨qua_113, hu, h_arg_5531, h_arg_7781, hjm⟩
      rw [h_loc_7207, one_mul]
      refine max_114 _ fun k => ?_
      obtain ⟨hg', -, h_le_3187, hnn'⟩ := tra_108 D S.wei_121 (S.δ d) b hg k
      have hG := mat_103 D S.wei_121 (S.δ d) (tra_100 k b) S.small hg'
      have hH := dis_110 D S.wei_121 (S.δ d) (tra_100 k b) S.small hg'
      rw [h_le_3187, hnn'] at hG hH
      rcases fin_three_cases (c k) with h | h | h <;> rw [h]
      · rw [mat_102]; exact hG
      · rw [mat_107]; exact hH.2
      · rw [thi_104]; exact hH.1
    ·
      obtain ⟨h_arg_7781, h_arg_5531, h23, -⟩ := wro_111 D S.wei_121 (S.δ d) b qua_113 h_le_6357
      obtain ⟨hb2, h_mem_2364⟩ := h23 hem
      have h_le_7304 := wei_129 hR D S.wei_121 (S.δ d) b S.small h_le_1616 S.sum_compl_eq_zero_1 qua_113 hb2 h_mem_2364 h_le_6357
      have hjm := cor_111 hR D S.wei_121 (S.δ d) b S.small h_le_1616 S.sum_compl_eq_zero_1 qua_113 hem hpn hmn h_le_6357
      have hK := cor_106 hR D S.wei_121 (S.δ d) b S.small h_le_1616 S.sum_compl_eq_zero_1 qua_113 hem hpn h_le_7304 hjm
        h_arg_7781 h_arg_5531 hb2 h_mem_2364 h_le_6357
      obtain ⟨analytic_at_of_local_condition, l1⟩ := sma_104 S.wei_121 b (qua_113.ne 0) hem
      have hc0 : c 0 = 2 := by
        have v := hne_110 0
        rcases fin_three_cases (c 0) with h | h | h
        · rw [h] at v; exact absurd v (ne_of_lt analytic_at_of_local_condition)
        · rw [h] at v; exact absurd v (ne_of_lt l1)
        · exact h
      have hc1 : c 1 = 2 := by
        have v := hne_110 1
        rw [max_113] at v
        rcases fin_three_cases (c 1) with h | h | h
        · rw [h] at v; exact absurd v (ne_of_lt l1)
        · rw [h] at v; exact absurd v (ne_of_lt analytic_at_of_local_condition)
        · exact h
      have hL : ∀ k, k = 2 ∨ k = 3 →
          n746359 S.wei_121 (tra_100 k b) * S.wei_121 (der_103 D (S.δ d) (tra_100 k b) (c k)) ≤
            max (o153732 D S.wei_121 b * f670928 D S.wei_121 b) (S.wei_121 4 * (e721402 S.wei_121 b * f670928 D S.wei_121 b) ^ 2) := by
        intro k hk
        have v := hne_110 k
        rw [max_113] at v ⊢
        exact cor_102 hR D S.wei_121 (S.δ d) b S.small h_le_1616 S.sum_compl_eq_zero_1 qua_113 hem hpn h_le_7304 hjm h_arg_7781
          h_arg_5531 hb2 h_mem_2364 h_le_6357 k hk (c k) v
      refine max_111 _ ?_ (hL 2 (Or.inl rfl)) (hL 3 (Or.inr rfl))
      show max (max (n746359 S.wei_121 (tra_100 0 b) * S.wei_121 (der_103 D (S.δ d) (tra_100 0 b) (c 0)))
        (n746359 S.wei_121 (tra_100 1 b) * S.wei_121 (der_103 D (S.δ d) (tra_100 1 b) (c 1)))) _ = _
      rw [hc0, hc1, thi_104, thi_104, max_113,
        max_113]
      exact hK
  rw [lex_100 sV,
    lex_100 ((fiber_gap_congruent D (dir_106 S d) b).mul (invariant_congruent_up_to_unit D (dir_106 S d) b)),
    max_107 hV h_loc_16937]

theorem field_algebra_property_1 : local_valuation_condition_19 := by
  intro K F _ _ _ _ _ D S a z X d q t0 hR hC hT hz hs hB h0 _ hd _ h_exists_3
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_loc_17252 : S.w d 2 < 1 := by rw [dir_112 S d]; exact S.small
  have h_loc_18780 := hC K F D (S.w d) (S.δ d) a (algebraMap K F z) h_loc_17252 (S.ap d) hζ hs
  have adj_101 := hT K F D S a z X hz hs
  have hx := ((h_loc_18780 q).2 hd).1
  refine gen_104 hR S d _ X (h_loc_18780 q).1 hB.2.1 hB.1 ?_ ?_ h_exists_3
    (twi_122 hC S a z d q t0 hz hs h0 hd)
  · rw [← hx]; exact hB.2.2.2 d
  · rw [← hx]; exact (adj_101.2 d).1

end ValuationProlongation_2


theorem dir_128 (hR : Bou_100) (hC : Choice) (hT : pol_101) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationData 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a)
    (hB : derivation_scalar_integrality S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ∃ q, measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q))
    (h_loc_6512 : ¬ ((∃ q, measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q) ∧
        Wro_100 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q)) ↔
      (∃ q, measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q) ∧
        Wro_100 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q)))) :
    eta_100 (max (zpow_mul_mem_padic_int_iff D (S.w d) (S.δ d) a (algebraMap K F z)) (S.wei_121 2 * X)) =
      eta_100 (max (zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z)) (S.wei_121 2 * X)) := by
  exact twisted_directional_bound ValuationProlongation_2.field_algebra_property_1 hR hC hT S a z X hz hs hB d h0 h_loc_6512

def paired_coordinate_map_3 (q : Fin 3 × Bool) : Fin 4 → Fin 4 :=
  if q.1 = 0 then (if q.2 then ![2, 3, 0, 1] else ![0, 1, 2, 3])
  else if q.1 = 1 then (if q.2 then ![1, 3, 0, 2] else ![0, 2, 1, 3])
  else (if q.2 then ![2, 1, 0, 3] else ![0, 3, 2, 1])

def sig_104 {F : Type} [Field F] (ζ : F) (q : Fin 3 × Bool) (j : Fin 4) : F :=
  if q.1 = 2 ∧ (j = 1 ∨ j = 3) then ζ else 1

theorem twi_124 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool)
    (j : Fin 4) : exi_103 a ζ q j = sig_104 ζ q j * a (paired_coordinate_map_3 q j) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> fin_cases j <;>
    simp [exi_103, max_101, pro_100, exi_116, sig_104, paired_coordinate_map_3]

theorem quad_index_surjective : ∀ (q : Fin 3 × Bool) (i : Fin 4), ∃ j, paired_coordinate_map_3 q j = i := by
  decide

theorem val_101 {F : Type} [Field F] (w : Valuation F Γ) {ζ : F} (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← w.map_pow, hζ, w.map_neg, w.map_one]
  rcases lt_trichotomy (w ζ) 1 with h1 | h1 | h1
  · exact absurd h (pow_lt_one₀ zero_le h1 (by norm_num)).ne
  · exact h1
  · exact absurd h (one_lt_pow₀ h1 (by norm_num)).ne'

theorem twi_118 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) {ζ : F}
    (hζ : ζ ^ 8 = -1) (q : Fin 3 × Bool) (j : Fin 4) :
    w (exi_103 a ζ q j) = w (a (paired_coordinate_map_3 q j)) := by
  have hc : w (sig_104 ζ q j) = 1 := by
    unfold sig_104; split_ifs
    · exact val_101 w hζ
    · exact w.map_one
  rw [twi_124, w.map_mul, hc, one_mul]

theorem fou_105 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) {ζ : F}
    (hζ : ζ ^ 8 = -1) (q : Fin 3 × Bool) : n746359 w (exi_103 a ζ q) = n746359 w a := by
  unfold n746359
  apply le_antisymm
  · refine Finset.sup_le fun j _ => ?_
    rw [twi_118 w a hζ]
    exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _)
  · refine Finset.sup_le fun i _ => ?_
    obtain ⟨j, rfl⟩ := quad_index_surjective q i
    rw [← twi_118 w a hζ]
    exact Finset.le_sup (f := fun j => w (exi_103 a ζ q j)) (Finset.mem_univ j)

theorem wro_113 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a : Fin 4 → F) {ζ : F} (hD : D ζ = 0) (q : Fin 3 × Bool) (i j : Fin 4) :
    exi_101 D (exi_103 a ζ q) i j =
      sig_104 ζ q i * sig_104 ζ q j * exi_101 D a (paired_coordinate_map_3 q i) (paired_coordinate_map_3 q j) := by
  have hc : ∀ k, D (sig_104 ζ q k) = 0 := by
    intro k; unfold sig_104; split_ifs
    · exact hD
    · exact D.map_one_eq_zero
  simp only [exi_101, twi_124, D.leibniz, hc, smul_eq_mul]
  ring

theorem fib_102 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) {ζ : F} (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : f670928 D w (exi_103 a ζ q) = f670928 D w a := by
  have h1 : ∀ k, w (sig_104 ζ q k) = 1 := by
    intro k; unfold sig_104; split_ifs
    · exact val_101 w hζ
    · exact w.map_one
  have wed_100 : ∀ i j, w (exi_101 D (exi_103 a ζ q) i j) =
      w (exi_101 D a (paired_coordinate_map_3 q i) (paired_coordinate_map_3 q j)) := by
    intro i j
    rw [wro_113 D a hD, w.map_mul, w.map_mul, h1, h1, one_mul, one_mul]
  unfold f670928
  rw [fou_105 w a hζ]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun p _ => ?_
    rw [wed_100]
    exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => w (exi_101 D a p.1 p.2))
      (Finset.mem_univ (paired_coordinate_map_3 q p.1, paired_coordinate_map_3 q p.2))
  · refine Finset.sup_le fun p _ => ?_
    obtain ⟨i, hi⟩ := quad_index_surjective q p.1
    obtain ⟨j, hj⟩ := quad_index_surjective q p.2
    have : w (exi_101 D a p.1 p.2) = w (exi_101 D (exi_103 a ζ q) i j) := by rw [wed_100, hi, hj]
    rw [this]
    exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => w (exi_101 D (exi_103 a ζ q) p.1 p.2))
      (Finset.mem_univ (i, j))

theorem twi_102 {F : Type} [Field F] (a : Fin 4 → F) {ζ : F} (hζ : ζ ^ 8 = -1)
    (ha : ∀ i, a i ≠ 0) (q : Fin 3 × Bool) (j : Fin 4) : exi_103 a ζ q j ≠ 0 := by
  rw [twi_124]
  refine mul_ne_zero ?_ (ha _)
  unfold sig_104; split_ifs
  · rintro rfl; norm_num at hζ
  · exact one_ne_zero

theorem coo_108 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : b 0 ≠ 0) : 0 < n746359 w b :=
  lt_of_lt_of_le (zero_lt_iff.mpr ((w.ne_zero_iff).mpr hb))
    (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))

theorem pai_103 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : b 0 ≠ 0) : e721402 w b ≤ 1 := by
  unfold e721402
  rw [div_le_one₀ (coo_108 w b hb)]
  exact max_le (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))
    (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1))

theorem rat_100 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : b 0 ≠ 0) : e721402 w b ≠ 0 := by
  unfold e721402
  refine div_ne_zero ?_ (coo_108 w b hb).ne'
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((w.ne_zero_iff).mpr hb)) (le_max_left _ _))

theorem fib_103 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (hs : Com_101 D a) : f670928 D w a ≠ 0 := by
  unfold f670928
  refine div_ne_zero ?_ (pow_ne_zero 2 (coo_108 w a (hs.ne 0)).ne')
  refine ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((w.ne_zero_iff).mpr
    (hs.mat_109 0 1 (by decide)))) ?_)
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D a q.1 q.2)) (Finset.mem_univ (0, 1))

theorem dif_101 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : b 0 ≠ 0) (hm : max (w (b 0)) (w (b 1)) = n746359 w b)
    (hl : w (b 0) < n746359 w b ∨ w (b 1) < n746359 w b) : o097893 w b = 1 := by
  have hn := (coo_108 w b hb).ne'
  unfold o097893 loc_100
  rw [div_eq_one_iff_eq (pow_ne_zero 8 hn)]
  rcases hl with hl | hl
  · have h1 : w (b 1) = n746359 w b := by
      rcases le_total (w (b 0)) (w (b 1)) with h | h
      · rwa [max_eq_right h] at hm
      · rw [max_eq_left h] at hm; exact absurd hm hl.ne
    rw [w.map_sub_eq_of_lt_right, w.map_pow, h1]
    rw [w.map_pow, w.map_pow, h1]
    exact pow_lt_pow_left₀ hl zero_le (by norm_num)
  · have h0 : w (b 0) = n746359 w b := by
      rcases le_total (w (b 0)) (w (b 1)) with h | h
      · rw [max_eq_right h] at hm; exact absurd hm hl.ne
      · rwa [max_eq_left h] at hm
    rw [w.map_sub_eq_of_lt_left, w.map_pow, h0]
    rw [w.map_pow, w.map_pow, h0]
    exact pow_lt_pow_left₀ hl zero_le (by norm_num)

theorem twi_115 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (i : Fin 3)
    (s : Bool) : exi_116 (exi_103 a ζ (i, !s)) = exi_103 a ζ (i, s) := by
  funext j
  cases s <;> fin_cases j <;> simp [exi_103, max_101, exi_116]

theorem chart_indices_intersect : ∀ q c : Fin 3 × Bool, q ≠ c → q ≠ (c.1, !c.2) →
    ∃ j j' : Fin 4, (j = 0 ∨ j = 1) ∧ (j' = 0 ∨ j' = 1) ∧
      paired_coordinate_map_3 q j = paired_coordinate_map_3 c j' := by
  decide

theorem log_value_one_4 : eta_100 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, real_coordinate_coe_2]; rfl

theorem twi_125 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) {ζ : F} (hζ : ζ ^ 8 = -1) (hs : Com_101 D a) (d : S.Dir)
    (c q : Fin 3 × Bool) (hc : e721402 S.wei_121 (exi_103 a ζ c) < 1)
    (hq : measure_regular_on D (S.w d) (S.δ d) (exi_103 a ζ q)) : q = c := by
  have hcd : e721402 (S.w d) (exi_103 a ζ c) < 1 := dir_125 S d _ hc
  by_cases h : e721402 (S.w d) (exi_103 a ζ q) < 1
  · exact twi_103 (S.w d) a ζ hζ hs q c h hcd
  exfalso
  unfold measure_regular_on at hq
  rw [if_neg h] at hq
  obtain ⟨hx, hnb, -, -⟩ := hq
  by_cases e : q = (c.1, !c.2)
  · rw [e, twi_115] at hx
    exact absurd hx hcd.ne
  by_cases e' : q = c
  · exact h (e' ▸ hcd)
  obtain ⟨j, j', hj0, hj'0, hj⟩ := chart_indices_intersect q c e' e
  have analytic_polynomial_condition_of_special_linear : exi_103 a ζ q 0 ≠ 0 := twi_102 a hζ hs.ne q 0
  have hc0 : exi_103 a ζ c 0 ≠ 0 := twi_102 a hζ hs.ne c 0
  have h_loc_7207 : e721402 (S.w d) (exi_103 a ζ q) = 1 :=
    le_antisymm (pai_103 _ _ analytic_polynomial_condition_of_special_linear) (not_lt.mp h)
  have hnd := (coo_108 (S.w d) _ analytic_polynomial_condition_of_special_linear).ne'
  have hm : max (S.w d (exi_103 a ζ q 0)) (S.w d (exi_103 a ζ q 1)) = n746359 (S.w d) (exi_103 a ζ q) :=
    (div_eq_one_iff_eq hnd).mp h_loc_7207
  have h_loc_18716 : S.wei_121 (exi_103 a ζ c j') < n746359 S.wei_121 (exi_103 a ζ c) := by
    have hcc := hc
    unfold e721402 at hcc
    rw [div_lt_one₀ (coo_108 _ _ hc0)] at hcc
    rcases hj'0 with rfl | rfl
    · exact lt_of_le_of_lt (le_max_left _ _) hcc
    · exact lt_of_le_of_lt (le_max_right _ _) hcc
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.wei_121 (a i))
  have hk' : n746359 S.wei_121 a = S.wei_121 (a k) := hk
  rw [fou_105 S.wei_121 a hζ, hk'] at h_loc_18716
  have e1 : eta_100 (n746359 (S.w d) a) = eta_100 (n746359 S.wei_121 a) := (valuation_norm_congruent (fun g => dir_106 S d g) a).2
  have hlt : eta_100 (S.w d (exi_103 a ζ q j)) < eta_100 (n746359 (S.w d) (exi_103 a ζ q)) := by
    rw [S.size d, twi_118 S.wei_121 a hζ q j, hj, ← twi_118 S.wei_121 a hζ c j',
      fou_105 (S.w d) a hζ q, e1, hk']
    exact fir_103 ((S.wei_121.ne_zero_iff).mpr (twi_102 a hζ hs.ne c j')) (S.sum_compl_eq_zero_1 _)
      (S.sum_compl_eq_zero_1 _) h_loc_18716
  have hlt' : S.w d (exi_103 a ζ q j) < n746359 (S.w d) (exi_103 a ζ q) := lto_106 hnd hlt
  have h1 := dif_101 (S.w d) _ analytic_polynomial_condition_of_special_linear hm
    (by rcases hj0 with rfl | rfl; exacts [Or.inl hlt', Or.inr hlt'])
  exact absurd h1 hnb.ne

theorem gen_108 (hC : Choice) (hT : pol_101) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationData 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a) (d : S.Dir)
    (q : Fin 3 × Bool) (hq : measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q))
    (hei_109 : (e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) * f670928 D S.wei_121 a) ^ 4 ≤
      valuation_parameter_1 D S.wei_121 S.δ0 a (algebraMap K F z)) :
    ¬ Wro_100 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q) := by
  intro hle_126
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_loc_17252 : S.w d 2 < 1 := by rw [dir_112 S d]; exact S.small
  have h_loc_18780 := hC K F D (S.w d) (S.δ d) a (algebraMap K F z) h_loc_17252 (S.ap d) hζ hs
  have variable_dvd_sub_constant_1 := ((h_loc_18780 q).2 hq).1
  obtain ⟨-, h_loc_10579⟩ := hT K F D S a z X hz hs
  obtain ⟨hxd, hlg, -⟩ := h_loc_10579 d
  have hw : ∀ g, con_103 (S.w d g) (S.wei_121 g) := fun g => dir_106 S d g
  have analytic_polynomial_condition_of_special_linear := twi_102 a hζ hs.ne q 0
  have hR := ((hw 2).mul (((quadratic_values_congruent_up_to_unit hw (exi_103 a (algebraMap K F z) q)).mul
    (invariant_congruent_up_to_unit D hw (exi_103 a (algebraMap K F z) q))).pow 2)).pow 2
  rw [fib_102 D S.wei_121 a hζ hD q] at hR
  have h2 : S.wei_121 2 ≠ 0 := (S.wei_121.ne_zero_iff).mpr two_ne_zero
  have hL : (e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) * f670928 D S.wei_121 a) ^ 4 ≠ 0 :=
    pow_ne_zero 4 (mul_ne_zero (rat_100 S.wei_121 _ analytic_polynomial_condition_of_special_linear) (fib_103 S.wei_121 a hs))
  have projection_relations_vanish : (S.wei_121 2 * (e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) * f670928 D S.wei_121 a) ^ 2) ^ 2 =
      (S.wei_121 2 * S.wei_121 2) * (e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) * f670928 D S.wei_121 a) ^ 4 := by
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have l1 : eta_100 (valuation_parameter_1 D S.wei_121 S.δ0 a (algebraMap K F z)) ≤
      eta_100 ((S.wei_121 2 * (e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) * f670928 D S.wei_121 a) ^ 2) ^ 2) := by
    rw [← hlg, variable_dvd_sub_constant_1, ← hR.2]
    exact fin_104 (by rw [← variable_dvd_sub_constant_1]; exact hxd) hle_126
  have exists_square_decomposition_of_quartic := fin_104 hL hei_109
  rw [projection_relations_vanish, val_131 (mul_ne_zero h2 h2) hL, val_131 h2 h2] at l1
  have exi_119 : eta_100 (S.wei_121 2) < 0 := by
    have := fir_103 h2 (S.sum_compl_eq_zero_1 2) (S.sum_compl_eq_zero_1 1) (by rw [S.wei_121.map_one]; exact S.small)
    rwa [S.wei_121.map_one, log_value_one_4] at this
  linarith

theorem mat_111 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : gro_100 D δ ![c 0, c 2, c 1, c 3] = gro_100 D δ c := by
  simp [gro_100, m768693, row_100, Matrix.det_fin_three, exi_101, Fin.succAbove]
  ring

theorem tan_100 {F : Type} [Field F] (x0 x1 deformed_anticommutator cubic_parameter_bound m1 dot_product_singleton_words H prime_value_eq_inv h_le_2707 translated_term_eq_add_sub h_loc_5370 h_le_8510 : F)
    (h0 : x0 ≠ 0) (h1 : x1 ≠ 0) (h2 : deformed_anticommutator ≠ 0) (h3 : cubic_parameter_bound ≠ 0)
    (hlo_118 : x0 ^ 7 * translated_term_eq_add_sub = x1 ^ 7 * h_loc_5370 + deformed_anticommutator ^ 7 * h_le_8510)
    (h_loc_3705 : x0 ^ 7 * cubic_parameter_bound * prime_value_eq_inv = x1 * deformed_anticommutator ^ 7 * h_le_8510 - (x0 ^ 8 - x1 ^ 8) * h_loc_5370)
    (h_le_3344 : x0 ^ 7 * cubic_parameter_bound * h_le_2707 = deformed_anticommutator * x1 ^ 7 * h_loc_5370 - (x0 ^ 8 - deformed_anticommutator ^ 8) * h_le_8510)
    (hM : x1 ^ 7 * dot_product_singleton_words + deformed_anticommutator ^ 7 * m1 = H * translated_term_eq_add_sub) :
    (x0 ^ 7 * dot_product_singleton_words ^ 2 + h_loc_5370 * (deformed_anticommutator ^ 8 * cubic_parameter_bound * prime_value_eq_inv + (x0 ^ 8 - x1 ^ 8) * x0 * h_loc_5370)) / deformed_anticommutator ^ 14 -
      (x0 ^ 7 * m1 ^ 2 + h_le_8510 * (x1 ^ 8 * cubic_parameter_bound * h_le_2707 + (x0 ^ 8 - deformed_anticommutator ^ 8) * x0 * h_le_8510)) / x1 ^ 14 =
      ((H ^ 2 - (x0 ^ 8 - x1 ^ 8) * (x0 ^ 8 - deformed_anticommutator ^ 8)) * translated_term_eq_add_sub * (deformed_anticommutator ^ 7 * h_le_8510 - x1 ^ 7 * h_loc_5370) +
        2 * H * (dot_product_singleton_words * h_loc_5370 * x1 ^ 14 - m1 * h_le_8510 * deformed_anticommutator ^ 14)) / (x1 ^ 14 * deformed_anticommutator ^ 14) := by
  have e1 : m1 = (H * translated_term_eq_add_sub - x1 ^ 7 * dot_product_singleton_words) / deformed_anticommutator ^ 7 := by
    field_simp
    linear_combination hM
  have h_loc_24590 : translated_term_eq_add_sub = (x1 ^ 7 * h_loc_5370 + deformed_anticommutator ^ 7 * h_le_8510) / x0 ^ 7 := by
    field_simp
    linear_combination hlo_118
  have h_loc_17818 : prime_value_eq_inv = (x1 * deformed_anticommutator ^ 7 * h_le_8510 - (x0 ^ 8 - x1 ^ 8) * h_loc_5370) / (x0 ^ 7 * cubic_parameter_bound) := by
    field_simp
    linear_combination h_loc_3705
  have h_loc_7068 : h_le_2707 = (deformed_anticommutator * x1 ^ 7 * h_loc_5370 - (x0 ^ 8 - deformed_anticommutator ^ 8) * h_le_8510) / (x0 ^ 7 * cubic_parameter_bound) := by
    field_simp
    linear_combination h_le_3344
  subst e1
  subst h_loc_24590
  subst h_loc_17818
  subst h_loc_7068
  field_simp
  ring

theorem map_100 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {a b : Γ}
    (hx : w x ≤ a) (hy : w y ≤ b) : w (x * y) ≤ a * b := by
  rw [map_mul]
  exact mul_le_mul' hx hy

theorem val_120 {F : Type} [Field F] (w : Valuation F Γ) {x : F} {a : Γ}
    (hx : w x ≤ a) (n : ℕ) : w (x ^ n) ≤ a ^ n := by
  rw [map_pow]
  exact pow_le_pow_left' hx n

theorem wei_104 (hR : Bou_100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : WeightedFiberEstimate 2 w δ) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (eva_108 : ∀ j, c j ≠ 0) (h0 : w (c 0) < n746359 w c) (h1 : w (c 1) = n746359 w c)
    (h2' : w (c 2) = n746359 w c) :
    n746359 w c * w (dis_108 D δ c - dis_108 D δ ![c 0, c 2, c 1, c 3]) ≤
      w 2 * max (f670928 D w c) (wei_130 D w δ c) ^ 2 := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hN : n746359 w c ≠ 0 := by rw [← h1]; exact (map_ne_zero w).mpr (eva_108 1)
  have h_le_4976 : w 2 ≤ 1 := h2.le
  have hci : ∀ i, w (c i) ≤ n746359 w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hlo_110 : ∀ i, w (c i ^ 4) ≤ n746359 w c ^ 4 := fun i => val_120 w (hci i) 4
  have mat_106 : ∀ i j, w (exi_101 D c i j) ≤ max (f670928 D w c) (wei_130 D w δ c) * n746359 w c ^ 2 := by
    intro i j
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2))
      (Finset.mem_univ (i, j))
    have e : f670928 D w c * n746359 w c ^ 2 =
        Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2) := by
      simp only [f670928]
      exact div_mul_cancel₀ _ (pow_ne_zero 2 hN)
    calc w (exi_101 D c i j) ≤ f670928 D w c * n746359 w c ^ 2 := by rw [e]; exact h
      _ ≤ _ := mul_le_mul' (le_max_left _ _) le_rfl
  have hmi : ∀ k, w (m768693 D δ c k) ≤ max (f670928 D w c) (wei_130 D w δ c) * n746359 w c ^ 3 := by
    intro k
    have h : exi_136 D w δ c k ≤ wei_130 D w δ c := Finset.le_sup (f := exi_136 D w δ c) (Finset.mem_univ k)
    have e : exi_136 D w δ c k * n746359 w c ^ 3 = w (m768693 D δ c k) := by
      simp only [exi_136]
      exact div_mul_cancel₀ _ (pow_ne_zero 3 hN)
    rw [← e]
    exact mul_le_mul' (h.trans (le_max_right _ _)) le_rfl
  have h_le_7831 : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
    have h := congrArg D heq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    have h_loc_9582 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h_loc_9582
    norm_num at h
    linear_combination h
  have hlo_118 : c 0 ^ 7 * exi_101 D c 0 3 = c 1 ^ 7 * exi_101 D c 1 3 + c 2 ^ 7 * exi_101 D c 2 3 := by
    simp only [exi_101]
    linear_combination D (c 3) * heq - c 3 * h_le_7831
  have h_loc_3705 : c 0 ^ 7 * c 3 * exi_101 D c 0 1 =
      c 1 * c 2 ^ 7 * exi_101 D c 2 3 - (c 0 ^ 8 - c 1 ^ 8) * exi_101 D c 1 3 := by
    simp only [exi_101]
    linear_combination (c 1 * D (c 3)) * heq - (c 1 * c 3) * h_le_7831
  have h_le_3344 : c 0 ^ 7 * c 3 * exi_101 D c 0 2 =
      c 2 * c 1 ^ 7 * exi_101 D c 1 3 - (c 0 ^ 8 - c 2 ^ 8) * exi_101 D c 2 3 := by
    simp only [exi_101]
    linear_combination (c 2 * D (c 3)) * heq - (c 2 * c 3) * h_le_7831
  have hM : c 1 ^ 7 * m768693 D δ c 2 + c 2 ^ 7 * m768693 D δ c 1 =
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) *
        exi_101 D c 0 3 := by
    simp only [m768693, row_100, exi_101, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply]
    simp [Fin.succAbove, Fin.lt_def]
    linear_combination (4 * (D (c 0) * δ (c 3) - D (c 3) * δ (c 0))) * heq -
      (4 * (c 0 * δ (c 3) - c 3 * δ (c 0))) * h_le_7831
  obtain ⟨H, hH⟩ : ∃ H : F, H =
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) :=
    ⟨_, rfl⟩
  rw [← hH] at hM
  have lattice_period_condition_holds := (hR K F w δ h2 hap).1 c heq
  rw [← hH] at lattice_period_condition_holds
  have key : dis_108 D δ c - dis_108 D δ ![c 0, c 2, c 1, c 3] =
      ((H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) * exi_101 D c 0 3 *
          (c 2 ^ 7 * exi_101 D c 2 3 - c 1 ^ 7 * exi_101 D c 1 3) +
        2 * H * (m768693 D δ c 2 * exi_101 D c 1 3 * c 1 ^ 14 - m768693 D δ c 1 * exi_101 D c 2 3 * c 2 ^ 14)) /
        (c 1 ^ 14 * c 2 ^ 14) := by
    have e1 : dis_108 D δ ![c 0, c 2, c 1, c 3] = (c 0 ^ 7 * m768693 D δ c 1 ^ 2 + exi_101 D c 2 3 *
        (c 1 ^ 8 * c 3 * exi_101 D c 0 2 + (c 0 ^ 8 - c 2 ^ 8) * c 0 * exi_101 D c 2 3)) / c 1 ^ 14 := rfl
    have e2 : dis_108 D δ c = (c 0 ^ 7 * m768693 D δ c 2 ^ 2 + exi_101 D c 1 3 *
        (c 2 ^ 8 * c 3 * exi_101 D c 0 1 + (c 0 ^ 8 - c 1 ^ 8) * c 0 * exi_101 D c 1 3)) / c 2 ^ 14 := rfl
    rw [e1, e2]
    exact tan_100 (c 0) (c 1) (c 2) (c 3) (m768693 D δ c 1) (m768693 D δ c 2) H (exi_101 D c 0 1)
      (exi_101 D c 0 2) (exi_101 D c 0 3) (exi_101 D c 1 3) (exi_101 D c 2 3) (eva_108 0) (eva_108 1) (eva_108 2) (eva_108 3)
      hlo_118 h_loc_3705 h_le_3344 hM
  rw [key, map_div₀, map_mul, map_pow, map_pow, h1, h2']
  have hY : (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2 = (c 0 ^ 4 - c 1 ^ 4) *
      (c 0 ^ 4 - c 2 ^ 4) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4 := by
    rw [div_eq_iff two_ne_zero]
    linear_combination (-1 : F) * heq
  rw [hY] at lattice_period_condition_holds
  have het : H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8) =
      (H + ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
        (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4)) ^ 2 -
      2 * (H + ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
        (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4)) *
        ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
          (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4) +
      2 * ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) * (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) *
          c 3 ^ 4 + ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
          (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4) * (c 3 ^ 4) ^ 2 -
        (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) *
          (c 1 ^ 4 * (c 0 ^ 4 - c 2 ^ 4) + c 2 ^ 4 * (c 0 ^ 4 - c 1 ^ 4)) -
        2 * (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) * c 1 ^ 4 * c 2 ^ 4) := by
    linear_combination (-(c 3 ^ 4) ^ 2) * heq
  generalize h_loc_1758 : n746359 w c = N at *
  generalize h_loc_10579 : max (f670928 D w c) (wei_130 D w δ c) = T at *
  generalize h_loc_13041 : c 0 ^ 4 - c 1 ^ 4 = P at *
  generalize h_loc_7783 : c 0 ^ 4 - c 2 ^ 4 = Q at *
  generalize h_loc_19712 : c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4 = G at *
  have hP : w P ≤ N ^ 4 := h_loc_13041 ▸ w.map_sub_le (hlo_110 0) (hlo_110 1)
  have hQ : w Q ≤ N ^ 4 := h_loc_7783 ▸ w.map_sub_le (hlo_110 0) (hlo_110 2)
  have hG : w G ≤ N ^ 4 :=
    h_loc_19712 ▸ w.map_sub_le (w.map_sub_le (w.map_add_le (hlo_110 0) (hlo_110 3)) (hlo_110 1)) (hlo_110 2)
  have h_le_854 : w (P * Q + G * c 3 ^ 4) ≤ N ^ 8 :=
    w.map_add_le ((map_100 w hP hQ).trans_eq (by rw [← pow_add]))
      ((map_100 w hG (hlo_110 3)).trans_eq (by rw [← pow_add]))
  generalize h_le_8416 : P * Q + G * c 3 ^ 4 = Y at *
  have hr : w (H + Y) ≤ w 2 * N ^ 8 := lattice_period_condition_holds
  have h_loc_24104 : w H ≤ N ^ 8 := by
    have e : H = (H + Y) - Y := by ring
    rw [e]
    exact w.map_sub_le (hr.trans (mul_le_of_le_one_left' h_le_4976)) h_le_854
  have int_109 : w (P * Q * G * c 3 ^ 4 + Y * (c 3 ^ 4) ^ 2 - P * Q * (c 1 ^ 4 * Q + c 2 ^ 4 * P) -
      2 * P * Q * c 1 ^ 4 * c 2 ^ 4) ≤ N ^ 16 := by
    have a1 : w (P * Q * G * c 3 ^ 4) ≤ N ^ 16 :=
      (map_100 w (map_100 w (map_100 w hP hQ) hG) (hlo_110 3)).trans_eq
        (by simp only [← pow_add])
    have a2 : w (Y * (c 3 ^ 4) ^ 2) ≤ N ^ 16 :=
      (map_100 w h_le_854 (val_120 w (hlo_110 3) 2)).trans_eq
        (by simp only [← pow_add, ← pow_mul])
    have a3 : w (P * Q * (c 1 ^ 4 * Q + c 2 ^ 4 * P)) ≤ N ^ 16 :=
      (map_100 w (map_100 w hP hQ)
        (w.map_add_le (map_100 w (hlo_110 1) hQ) (map_100 w (hlo_110 2) hP))).trans_eq
        (by simp only [← pow_add])
    have le_one_sub_inv_mul : w (2 * P * Q * c 1 ^ 4 * c 2 ^ 4) ≤ N ^ 16 :=
      (map_100 w (map_100 w (map_100 w
        (map_100 w h_le_4976 hP) hQ) (hlo_110 1)) (hlo_110 2)).trans_eq
        (by simp only [one_mul, ← pow_add])
    exact w.map_sub_le (w.map_sub_le (w.map_add_le a1 a2) a3) le_one_sub_inv_mul
  have h_le_8553 : w (H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) ≤ w 2 * N ^ 16 := by
    rw [het]
    refine w.map_add_le (w.map_sub_le ?_ ?_) ?_
    · calc w ((H + Y) ^ 2) ≤ (w 2 * N ^ 8) ^ 2 := val_120 w hr 2
        _ = w 2 * (w 2 * N ^ 16) := by rw [mul_pow, pow_two (w 2), ← pow_mul, mul_assoc]
        _ ≤ w 2 * N ^ 16 := mul_le_mul' le_rfl (mul_le_of_le_one_left' h_le_4976)
    · calc w (2 * (H + Y) * Y) ≤ w 2 * (w 2 * N ^ 8) * N ^ 8 :=
            map_100 w (map_100 w le_rfl hr) h_le_854
        _ = w 2 * (w 2 * N ^ 16) := by rw [mul_assoc, mul_assoc, ← pow_add]
        _ ≤ w 2 * N ^ 16 := mul_le_mul' le_rfl (mul_le_of_le_one_left' h_le_4976)
    · exact map_100 w le_rfl int_109
  have hD : w ((H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) * exi_101 D c 0 3 *
          (c 2 ^ 7 * exi_101 D c 2 3 - c 1 ^ 7 * exi_101 D c 1 3) +
        2 * H * (m768693 D δ c 2 * exi_101 D c 1 3 * c 1 ^ 14 - m768693 D δ c 1 * exi_101 D c 2 3 * c 2 ^ 14)) ≤
      w 2 * T ^ 2 * N ^ 27 := by
    refine w.map_add_le ?_ ?_
    · refine (map_100 w (map_100 w h_le_8553 (mat_106 0 3))
        (w.map_sub_le (map_100 w (val_120 w (hci 2) 7) (mat_106 2 3))
          (map_100 w (val_120 w (hci 1) 7) (mat_106 1 3)))).trans_eq ?_
      rw [show (27 : ℕ) = 16 + 2 + 7 + 2 from rfl, pow_add, pow_add, pow_add, pow_two T]
      simp only [mul_assoc, mul_comm, mul_left_comm]
    · refine (map_100 w (map_100 w le_rfl h_loc_24104)
        (w.map_sub_le
          (map_100 w (map_100 w (hmi 2) (mat_106 1 3))
            (val_120 w (hci 1) 14))
          (map_100 w (map_100 w (hmi 1) (mat_106 2 3))
            (val_120 w (hci 2) 14)))).trans_eq ?_
      rw [show (27 : ℕ) = 8 + 3 + 2 + 14 from rfl, pow_add, pow_add, pow_add, pow_two T]
      simp only [mul_assoc, mul_comm, mul_left_comm]
  calc N * (w ((H ^ 2 - (c 0 ^ 8 - c 1 ^ 8) * (c 0 ^ 8 - c 2 ^ 8)) * exi_101 D c 0 3 *
          (c 2 ^ 7 * exi_101 D c 2 3 - c 1 ^ 7 * exi_101 D c 1 3) +
        2 * H * (m768693 D δ c 2 * exi_101 D c 1 3 * c 1 ^ 14 - m768693 D δ c 1 * exi_101 D c 2 3 * c 2 ^ 14)) /
        (N ^ 14 * N ^ 14)) ≤ N * (w 2 * T ^ 2 * N ^ 27 / (N ^ 14 * N ^ 14)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul' le_rfl (mul_le_mul' hD le_rfl)
    _ = w 2 * T ^ 2 * (N ^ 27 * (N ^ 27)⁻¹) * (N * N⁻¹) := by
        rw [← pow_add, show 14 + 14 = 27 + 1 from rfl, pow_succ N 27, div_eq_mul_inv, mul_inv]
        simp only [mul_assoc, mul_comm, mul_left_comm]
    _ = w 2 * T ^ 2 := by
        rw [mul_inv_cancel₀ (pow_ne_zero _ hN), mul_inv_cancel₀ hN, mul_one, mul_one]

theorem thi_103 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h0 : w (c 0) ≠ n746359 w c)
    (h1 : w (c 1) ≠ n746359 w c) : w (c 2) = n746359 w c := by
  by_contra h2
  have hle : ∀ j, w (c j) ≤ n746359 w c := fun j =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ j)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty (fun i => w (c i))
  have hi' : n746359 w c = w (c i) := hi
  have h3 : w (c 3) = n746359 w c := by
    fin_cases i
    · exact absurd hi'.symm h0
    · exact absurd hi'.symm h1
    · exact absurd hi'.symm h2
    · exact hi'.symm
  have hlt : ∀ j, w (c j) ≠ n746359 w c → w (c j) ^ 8 < n746359 w c ^ 8 := fun j hj =>
    pow_lt_pow_left₀ (lt_of_le_of_ne (hle j) hj) zero_le (by norm_num)
  have hL : w (c 0 ^ 8 + c 3 ^ 8) = n746359 w c ^ 8 := by
    rw [Valuation.map_add_eq_of_lt_right, map_pow, h3]
    rw [map_pow, map_pow, h3]
    exact hlt 0 h0
  have hR : w (c 1 ^ 8 + c 2 ^ 8) < n746359 w c ^ 8 := by
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · rw [map_pow]; exact hlt 1 h1
    · rw [map_pow]; exact hlt 2 h2
  rw [heq] at hL
  exact absurd hL (ne_of_lt hR)

theorem der_101 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) :
    m768693 D δ a 0 = 4 * (a 1 * D (a 2) * δ (a 3) - a 1 * δ (a 2) * D (a 3) - D (a 1) * a 2 * δ (a 3)
      + D (a 1) * δ (a 2) * a 3 + δ (a 1) * a 2 * D (a 3) - δ (a 1) * D (a 2) * a 3) := by
  simp only [m768693, row_100, Matrix.det_fin_three, Matrix.of_apply, Function.comp]
  simp [Fin.succAbove]

theorem wei_116 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : WeightedFiberEstimate 2 w δ) : δ 0 = 0 ∧ w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h0 : δ 0 = 0 := by
    have h := hap.mul 0 0
    simpa using h
  have h1 : w (δ 1) ≤ w 2 := by
    have h := hap.mul 1 1
    simpa using h
  have hm := hap.add 1 (-1)
  simp only [Nat.cast_ofNat, add_neg_cancel, h0, w.map_one, w.map_neg, max_self, mul_one] at hm
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  refine ⟨h0, h1, ?_⟩
  rw [e]
  exact w.map_sub_le (by rwa [w.map_neg]) h1

theorem eig_120 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {ζ : F}
    (hζ : ζ ^ 8 = -1) : w (ζ - 1) < 1 := by
  have hw := val_101 w hζ
  have sq : ∀ y : F, w (y ^ 2) < 1 → w y < 1 := by
    intro y hy
    rw [w.map_pow] at hy
    by_contra hc
    exact absurd hy (not_lt.mpr (one_le_pow₀ (not_lt.mp hc)))
  have h_loc_6488 : ∀ n : ℕ, w (2 * ζ ^ n) < 1 := by
    intro n
    rw [w.map_mul, w.map_pow, hw, one_pow, mul_one]
    exact h2
  have le_one_sub_inv_mul : w (ζ ^ 4 + 1) < 1 := by
    apply sq
    have : (ζ ^ 4 + 1) ^ 2 = 2 * ζ ^ 4 := by linear_combination hζ
    rw [this]
    exact h_loc_6488 4
  have a2 : w (ζ ^ 2 + 1) < 1 := by
    apply sq
    have : (ζ ^ 2 + 1) ^ 2 = (ζ ^ 4 + 1) + 2 * ζ ^ 2 := by ring
    rw [this]
    exact w.map_add_lt le_one_sub_inv_mul (h_loc_6488 2)
  have a1 : w (ζ + 1) < 1 := by
    apply sq
    have : (ζ + 1) ^ 2 = (ζ ^ 2 + 1) + 2 * ζ ^ 1 := by ring
    rw [this]
    exact w.map_add_lt a2 (h_loc_6488 1)
  have : ζ - 1 = (ζ + 1) + -(2 * ζ ^ 0) := by ring
  rw [this]
  exact w.map_add_lt a1 (by rw [w.map_neg]; exact h_loc_6488 0)

theorem wei_113 (hR : Bou_100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : WeightedFiberEstimate 2 w δ) {ζ : F} (hζ : ζ ^ 8 = -1) : w (4 * ζ * δ ζ - ζ ^ 6) ≤ w 2 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hw := val_101 w hζ
  have h_loc_9568 : (2 : F) ≠ 0 := two_ne_zero
  have exists_norm_reduction : w 2 ≠ 0 := (w.ne_zero_iff).mpr h_loc_9568
  have h_le_4976 : w 2 ≤ 1 := h2.le
  obtain ⟨-, -, hm1⟩ := wei_116 w δ hap
  have hB := (hR K F w δ h2 hap).2 ζ (eig_120 w h2 hζ)
  have differential_control_of_integrality : ζ ^ 8 - 1 = -2 := by rw [hζ]; norm_num
  rw [differential_control_of_integrality] at hB
  have hmax : max (w (2 * (ζ ^ 2 - 1))) (max (w 4) (w (-2))) ≤ w 2 := by
    refine max_le ?_ (max_le ?_ ?_)
    · rw [w.map_mul]
      have : w (ζ ^ 2 - 1) ≤ 1 :=
        w.map_sub_le (by rw [w.map_pow, hw, one_pow]) (by rw [w.map_one])
      calc w 2 * w (ζ ^ 2 - 1) ≤ w 2 * 1 := mul_le_mul' le_rfl this
        _ = w 2 := mul_one _
    · have : (4 : F) = 2 * 2 := by norm_num
      rw [this, w.map_mul]
      calc w 2 * w 2 ≤ w 2 * 1 := mul_le_mul' le_rfl h_le_4976
        _ = w 2 := mul_one _
    · rw [w.map_neg]
  have hA := le_trans hB hmax
  have hmul := hap.mul (-1) 2
  have hpr := hap.prime
  simp only [Nat.cast_ofNat] at hmul hpr
  rw [w.map_neg, w.map_one, one_mul] at hmul
  have hsum : w (δ (-2) + 2) ≤ w 2 * w 2 := by
    have e : δ (-2) + 2 = (δ (-1 * 2) - -1 * δ 2 - 2 * δ (-1)) - (δ 2 - 2) + 2 * δ (-1) := by
      rw [show (-1 : F) * 2 = -2 by norm_num]
      ring
    rw [e]
    refine w.map_add_le (w.map_sub_le hmul hpr) ?_
    rw [w.map_mul]
    exact mul_le_mul' le_rfl hm1
  have h_loc_2946 : w ((δ (-2) + 2) / 2) ≤ w 2 := by
    rw [w.map_div, div_le_iff₀ (zero_lt_iff.mpr exists_norm_reduction)]
    exact hsum
  have key : w (4 * ζ ^ 7 * δ ζ + ζ ^ 4) ≤ w 2 := by
    have e : 4 * ζ ^ 7 * δ ζ + ζ ^ 4 =
        (δ (-2) + 2) / 2 - (δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) := by
      rw [add_div, div_self h_loc_9568]
      ring
    rw [e]
    exact w.map_sub_le h_loc_2946 hA
  have eval_zero_combination_eq_sq : ζ ^ 6 * (4 * ζ * δ ζ - ζ ^ 6) = 4 * ζ ^ 7 * δ ζ + ζ ^ 4 := by
    linear_combination (-ζ ^ 4) * hζ
  rw [← eval_zero_combination_eq_sq, w.map_mul, w.map_pow, hw, one_pow, one_mul] at key
  exact key

theorem coe_100 {F : Type} [Field F] (w : Valuation F Γ) (N Q : Γ) (h2 : w 2 < 1)
    (z t M c1 c2 h_loc_5370 h_le_8510 h_arg_9158 h_arg_6510 e1 spe_100 : F) (hz : w z = 1) (ht : w (t - z ^ 6) ≤ w 2)
    (hc1 : w c1 ≤ N) (nor_101 : w c2 ≤ N) (h13 : w h_loc_5370 ≤ Q * N ^ 2) (h23 : w h_le_8510 ≤ Q * N ^ 2)
    (h21 : w h_arg_9158 ≤ Q * N ^ 2) (h32 : w h_arg_6510 ≤ Q * N ^ 2) (hM : w M ≤ Q * N ^ 3)
    (he1 : w e1 ≤ w 2 * N) (h_loc_4200 : w spe_100 ≤ w 2 * N) :
    w ((4 * z * (spe_100 * h_arg_9158 + e1 * h_arg_6510)) *
        (2 * (-(z ^ 2 * M) - t * (c2 * h_loc_5370)) + 4 * z * (spe_100 * h_arg_9158 + e1 * h_arg_6510)) +
      2 * z ^ 2 * t * M * (c2 * h_loc_5370) + (t - z ^ 6) * (t - z ^ 6 + 2 * z ^ 6) * (c2 * h_loc_5370) ^ 2 -
      2 * z ^ 4 * c1 * c2 * h_loc_5370 * h_le_8510) ≤ w 2 * (Q ^ 2 * N ^ 6) := by
  have h_le_4976 : w 2 ≤ 1 := h2.le
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, w.map_mul]
    exact mul_le_one' h_le_4976 h_le_4976
  have h_ne_zero_6 : w (z ^ 6) = 1 := by rw [w.map_pow, hz, one_pow]
  have h_le_5982 : w t ≤ 1 := by
    have : t = (t - z ^ 6) + z ^ 6 := by ring
    rw [this]
    exact w.map_add_le (ht.trans h_le_4976) h_ne_zero_6.le
  have double_block_equiv_1 : w (t - z ^ 6 + 2 * z ^ 6) ≤ 1 :=
    w.map_add_le (ht.trans h_le_4976) (by rw [w.map_mul, h_ne_zero_6, mul_one]; exact h_le_4976)
  have hP : w (c2 * h_loc_5370) ≤ Q * N ^ 3 := by
    rw [w.map_mul]
    calc w c2 * w h_loc_5370 ≤ N * (Q * N ^ 2) := mul_le_mul' nor_101 h13
      _ = Q * N ^ 3 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hR : w (4 * z * (spe_100 * h_arg_9158 + e1 * h_arg_6510)) ≤ w 2 * (Q * N ^ 3) := by
    have hs : w (spe_100 * h_arg_9158 + e1 * h_arg_6510) ≤ w 2 * (Q * N ^ 3) := by
      apply w.map_add_le
      · rw [w.map_mul]
        calc w spe_100 * w h_arg_9158 ≤ (w 2 * N) * (Q * N ^ 2) := mul_le_mul' h_loc_4200 h21
          _ = w 2 * (Q * N ^ 3) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      · rw [w.map_mul]
        calc w e1 * w h_arg_6510 ≤ (w 2 * N) * (Q * N ^ 2) := mul_le_mul' he1 h32
          _ = w 2 * (Q * N ^ 3) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    rw [w.map_mul, w.map_mul, hz, mul_one]
    calc w 4 * w (spe_100 * h_arg_9158 + e1 * h_arg_6510) ≤ 1 * (w 2 * (Q * N ^ 3)) := mul_le_mul' h4 hs
      _ = w 2 * (Q * N ^ 3) := one_mul _
  have hY : w (2 * (-(z ^ 2 * M) - t * (c2 * h_loc_5370)) + 4 * z * (spe_100 * h_arg_9158 + e1 * h_arg_6510)) ≤
      Q * N ^ 3 := by
    apply w.map_add_le
    · have combine_arithmetic_bounds : w (-(z ^ 2 * M) - t * (c2 * h_loc_5370)) ≤ Q * N ^ 3 := by
        apply w.map_sub_le
        · rw [w.map_neg, w.map_mul, w.map_pow, hz, one_pow, one_mul]
          exact hM
        · rw [w.map_mul]
          calc w t * w (c2 * h_loc_5370) ≤ 1 * (Q * N ^ 3) := mul_le_mul' h_le_5982 hP
            _ = Q * N ^ 3 := one_mul _
      rw [w.map_mul]
      calc w 2 * w (-(z ^ 2 * M) - t * (c2 * h_loc_5370)) ≤ 1 * (Q * N ^ 3) := mul_le_mul' h_le_4976 combine_arithmetic_bounds
        _ = Q * N ^ 3 := one_mul _
    · calc w (4 * z * (spe_100 * h_arg_9158 + e1 * h_arg_6510)) ≤ w 2 * (Q * N ^ 3) := hR
        _ ≤ 1 * (Q * N ^ 3) := mul_le_mul' h_le_4976 le_rfl
        _ = Q * N ^ 3 := one_mul _
  have t1 : w ((4 * z * (spe_100 * h_arg_9158 + e1 * h_arg_6510)) *
      (2 * (-(z ^ 2 * M) - t * (c2 * h_loc_5370)) + 4 * z * (spe_100 * h_arg_9158 + e1 * h_arg_6510))) ≤
      w 2 * (Q ^ 2 * N ^ 6) := by
    rw [w.map_mul]
    calc _ ≤ (w 2 * (Q * N ^ 3)) * (Q * N ^ 3) := mul_le_mul' hR hY
      _ = w 2 * (Q ^ 2 * N ^ 6) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have t2 : w (2 * z ^ 2 * t * M * (c2 * h_loc_5370)) ≤ w 2 * (Q ^ 2 * N ^ 6) := by
    have e : w (2 * z ^ 2 * t * M * (c2 * h_loc_5370)) = w 2 * w t * w M * w (c2 * h_loc_5370) := by
      rw [w.map_mul (2 * z ^ 2 * t * M), w.map_mul (2 * z ^ 2 * t), w.map_mul (2 * z ^ 2),
        w.map_mul 2, w.map_pow, hz, one_pow, mul_one]
    rw [e]
    calc _ ≤ w 2 * 1 * (Q * N ^ 3) * (Q * N ^ 3) :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl h_le_5982) hM) hP
      _ = w 2 * (Q ^ 2 * N ^ 6) := by simp only [pow_succ, pow_zero, one_mul, mul_one]; ac_rfl
  have matrix_submodule_bound_combined : w ((t - z ^ 6) * (t - z ^ 6 + 2 * z ^ 6) * (c2 * h_loc_5370) ^ 2) ≤
      w 2 * (Q ^ 2 * N ^ 6) := by
    rw [w.map_mul, w.map_mul, w.map_pow]
    calc _ ≤ w 2 * 1 * (Q * N ^ 3) ^ 2 :=
          mul_le_mul' (mul_le_mul' ht double_block_equiv_1) (pow_le_pow_left' hP 2)
      _ = w 2 * (Q ^ 2 * N ^ 6) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have integral_base_of_positive_level : w (2 * z ^ 4 * c1 * c2 * h_loc_5370 * h_le_8510) ≤ w 2 * (Q ^ 2 * N ^ 6) := by
    have e : w (2 * z ^ 4 * c1 * c2 * h_loc_5370 * h_le_8510) = w 2 * w c1 * w c2 * w h_loc_5370 * w h_le_8510 := by
      simp only [w.map_mul, w.map_pow, hz, one_pow, mul_one]
    rw [e]
    calc _ ≤ w 2 * N * N * (Q * N ^ 2) * (Q * N ^ 2) :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hc1) nor_101) h13) h23
      _ = w 2 * (Q ^ 2 * N ^ 6) := by simp only [pow_succ, pow_zero, one_mul, mul_one]; ac_rfl
  exact w.map_sub_le (w.map_add_le (w.map_add_le t1 t2) matrix_submodule_bound_combined) integral_base_of_positive_level

theorem wei_111 (hR : Bou_100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : WeightedFiberEstimate 2 w δ) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (eva_108 : ∀ j, c j ≠ 0) (y : K) (hy : y ^ 8 = -1) (h0 : w (c 0) = n746359 w c) :
    ∃ u : F, w u = 1 ∧ n746359 w c * w (gro_100 D δ (pro_100 (algebraMap K F y) 2 c) - u * gro_100 D δ c) ≤
      w 2 * max (f670928 D w c) (wei_130 D w δ c) ^ 2 := by
  have hζ : (algebraMap K F y) ^ 8 = -1 := by rw [← map_pow, hy, map_neg, map_one]
  have h_loc_8592 : D (algebraMap K F y) = 0 := D.map_algebraMap y
  have ht := wei_113 (K := K) hR w δ h2 hap hζ
  generalize algebraMap K F y = ζ at hζ h_loc_8592 ht ⊢
  have hw := val_101 w hζ
  have h_loc_21879 : ∀ x, D (ζ * x) = ζ * D x := by
    intro x
    rw [D.leibniz, h_loc_8592, smul_zero, add_zero, smul_eq_mul]
  refine ⟨ζ ^ 4, by rw [w.map_pow, hw, one_pow], ?_⟩
  have hc0 : c 0 ≠ 0 := eva_108 0
  have lie_103 : n746359 w c ≠ 0 := by rw [← h0]; exact (w.ne_zero_iff).mpr hc0
  have hci : ∀ i, w (c i) ≤ n746359 w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have mat_106 : ∀ i j, w (exi_101 D c i j) ≤ max (f670928 D w c) (wei_130 D w δ c) * n746359 w c ^ 2 := by
    intro i j
    have h1 : w (exi_101 D c i j) ≤ f670928 D w c * n746359 w c ^ 2 := by
      unfold f670928
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 lie_103)]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2))
        (Finset.mem_univ (i, j))
    exact h1.trans (mul_le_mul' (le_max_left _ _) le_rfl)
  have hmi : w (m768693 D δ c 0) ≤ max (f670928 D w c) (wei_130 D w δ c) * n746359 w c ^ 3 := by
    have h1 : exi_136 D w δ c 0 ≤ wei_130 D w δ c := Finset.le_sup (f := exi_136 D w δ c) (Finset.mem_univ 0)
    have h3 : w (m768693 D δ c 0) = exi_136 D w δ c 0 * n746359 w c ^ 3 := by
      unfold exi_136
      rw [div_mul_cancel₀ _ (pow_ne_zero 3 lie_103)]
    rw [h3]
    exact mul_le_mul' (h1.trans (le_max_right _ _)) le_rfl
  rw [der_101] at hmi
  have he : ∀ i, w (δ (ζ * c i) - ζ * δ (c i) - c i * δ ζ) ≤ w 2 * n746359 w c := by
    intro i
    have h := hap.mul ζ (c i)
    simp only [Nat.cast_ofNat] at h
    rw [hw, one_mul] at h
    exact h.trans (mul_le_mul' le_rfl (hci i))
  have pair_eq_code_of_equality : pro_100 ζ 2 c 0 = c 0 := rfl
  have f1 : pro_100 ζ 2 c 1 = ζ * c 3 := rfl
  have f2 : pro_100 ζ 2 c 2 = c 2 := rfl
  have map_ring_bifiltration_exp_mul_exp : pro_100 ζ 2 c 3 = ζ * c 1 := rfl
  have h7 : c 0 ^ 7 ≠ 0 := pow_ne_zero 7 hc0
  have local_valuation_transfer_of_variable_family : gro_100 D δ (pro_100 ζ 2 c) * c 0 ^ 7 - ζ ^ 4 * (gro_100 D δ c * c 0 ^ 7) =
      (4 * ζ * ((δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ) * (c 2 * D (c 1) - c 1 * D (c 2)) +
          (δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) * (c 3 * D (c 2) - c 2 * D (c 3)))) *
        (2 * (-(ζ ^ 2 * (4 * (c 1 * D (c 2) * δ (c 3) - c 1 * δ (c 2) * D (c 3) -
            D (c 1) * c 2 * δ (c 3) + D (c 1) * δ (c 2) * c 3 + δ (c 1) * c 2 * D (c 3) -
            δ (c 1) * D (c 2) * c 3))) - 4 * ζ * δ ζ * (c 2 * (c 1 * D (c 3) - c 3 * D (c 1)))) +
          4 * ζ * ((δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ) * (c 2 * D (c 1) - c 1 * D (c 2)) +
            (δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) * (c 3 * D (c 2) - c 2 * D (c 3)))) +
      2 * ζ ^ 2 * (4 * ζ * δ ζ) * (4 * (c 1 * D (c 2) * δ (c 3) - c 1 * δ (c 2) * D (c 3) -
          D (c 1) * c 2 * δ (c 3) + D (c 1) * δ (c 2) * c 3 + δ (c 1) * c 2 * D (c 3) -
          δ (c 1) * D (c 2) * c 3)) * (c 2 * (c 1 * D (c 3) - c 3 * D (c 1))) +
      (4 * ζ * δ ζ - ζ ^ 6) * (4 * ζ * δ ζ - ζ ^ 6 + 2 * ζ ^ 6) *
        (c 2 * (c 1 * D (c 3) - c 3 * D (c 1))) ^ 2 -
      2 * ζ ^ 4 * c 1 * c 2 * (c 1 * D (c 3) - c 3 * D (c 1)) *
        (c 2 * D (c 3) - c 3 * D (c 2)) := by
    simp only [gro_100, der_101, pair_eq_code_of_equality, f1, f2, map_ring_bifiltration_exp_mul_exp, exi_101, h_loc_21879]
    rw [div_mul_cancel₀ _ h7, div_mul_cancel₀ _ h7]
    linear_combination (ζ ^ 4 * (c 2 * (c 1 * D (c 3) - c 3 * D (c 1))) ^ 2) * hζ
  have hT := coe_100 w (n746359 w c) (max (f670928 D w c) (wei_130 D w δ c)) h2 ζ (4 * ζ * δ ζ)
    (4 * (c 1 * D (c 2) * δ (c 3) - c 1 * δ (c 2) * D (c 3) - D (c 1) * c 2 * δ (c 3) +
      D (c 1) * δ (c 2) * c 3 + δ (c 1) * c 2 * D (c 3) - δ (c 1) * D (c 2) * c 3))
    (c 1) (c 2) (c 1 * D (c 3) - c 3 * D (c 1)) (c 2 * D (c 3) - c 3 * D (c 2))
    (c 2 * D (c 1) - c 1 * D (c 2)) (c 3 * D (c 2) - c 2 * D (c 3))
    (δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) (δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ)
    hw ht (hci 1) (hci 2) (mat_106 1 3) (mat_106 2 3) (mat_106 2 1) (mat_106 3 2) hmi (he 1) (he 3)
  rw [← local_valuation_transfer_of_variable_family] at hT
  have e : gro_100 D δ (pro_100 ζ 2 c) * c 0 ^ 7 - ζ ^ 4 * (gro_100 D δ c * c 0 ^ 7) =
      (gro_100 D δ (pro_100 ζ 2 c) - ζ ^ 4 * gro_100 D δ c) * c 0 ^ 7 := by ring
  rw [e, w.map_mul, w.map_pow, h0] at hT
  have abv_100 : (0 : Γ) < n746359 w c ^ 6 := zero_lt_iff.mpr (pow_ne_zero 6 lie_103)
  have e2 : n746359 w c * w (gro_100 D δ (pro_100 ζ 2 c) - ζ ^ 4 * gro_100 D δ c) =
      w (gro_100 D δ (pro_100 ζ 2 c) - ζ ^ 4 * gro_100 D δ c) * n746359 w c ^ 7 / n746359 w c ^ 6 := by
    rw [eq_div_iff (pow_ne_zero 6 lie_103)]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  rw [e2, div_le_iff₀ abv_100]
  calc _ ≤ w 2 * (max (f670928 D w c) (wei_130 D w δ c) ^ 2 * n746359 w c ^ 6) := hT
    _ = w 2 * max (f670928 D w c) (wei_130 D w δ c) ^ 2 * n746359 w c ^ 6 := (mul_assoc _ _ _).symm

theorem wei_127 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : WeightedFiberEstimate 2 w δ) (h2 : w 2 < 1) (h_le_6587 : (2 : F) ≠ 0) {ζ : F} (hζ : ζ ^ 8 = -1) :
    w (4 * ζ ^ 7 * δ ζ + ζ ^ 4) ≤ w 2 := by
  have hz := val_101 w hζ
  have hii : ζ ^ 4 * ζ ^ 4 = -1 := by linear_combination hζ
  have hwi : w (ζ ^ 4) = 1 := by rw [w.map_pow, hz, one_pow]
  have exists_norm_reduction : w 2 ≠ 0 := (w.ne_zero_iff).mpr h_le_6587
  have h_loc_3173 : w 2 ≤ 1 := h2.le
  have log_height_add_le_of_finrank_le := hap.add
  have hmul := hap.mul
  have hpr := hap.prime
  simp only [Nat.cast_ofNat] at log_height_add_le_of_finrank_le hmul hpr
  have d0 : δ 0 = 0 := by
    have := hmul 0 0
    simp only [mul_zero, zero_mul, sub_zero, w.map_zero] at this
    exact (w.zero_iff).mp (le_antisymm this zero_le)
  have d1 : w (δ 1) ≤ w 2 := by
    have := hmul 1 1
    simp only [mul_one, one_mul, w.map_one] at this
    have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [e, w.map_neg] at this
  have identity_auxiliary_minor : w (δ (-1)) ≤ w 2 := by
    have := log_height_add_le_of_finrank_le 1 (-1)
    rw [add_neg_cancel, d0, w.map_one, w.map_neg, w.map_one, max_self, mul_one] at this
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    exact w.map_sub_le (by rwa [w.map_neg]) d1
  have differential_system_pairing : w (δ (ζ ^ 4)) ≤ 1 := by
    have := hmul (ζ ^ 4) (ζ ^ 4)
    rw [hii, hwi, mul_one, mul_one] at this
    have e : 2 * ζ ^ 4 * δ (ζ ^ 4) =
        δ (-1) - (δ (-1) - ζ ^ 4 * δ (ζ ^ 4) - ζ ^ 4 * δ (ζ ^ 4)) := by ring
    have h : w (2 * ζ ^ 4 * δ (ζ ^ 4)) ≤ w 2 := by rw [e]; exact w.map_sub_le identity_auxiliary_minor this
    rw [w.map_mul, w.map_mul, hwi, mul_one] at h
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr exists_norm_reduction)).mp (by rwa [mul_one])
  have wed_100 : (1 + ζ ^ 4) * (1 + ζ ^ 4) = 2 * ζ ^ 4 := by linear_combination hii
  have hwv : w (1 + ζ ^ 4) ≤ 1 := by
    have := w.map_add 1 (ζ ^ 4)
    rwa [w.map_one, hwi, max_self] at this
  have exists_minor_with_bounded_coordinates_1 := hmul (1 + ζ ^ 4) (1 + ζ ^ 4)
  rw [← w.map_mul, wed_100, w.map_mul, hwi, mul_one] at exists_minor_with_bounded_coordinates_1
  have log_product_ratio_le_matrix_bound := log_height_add_le_of_finrank_le 1 (ζ ^ 4)
  rw [w.map_one, hwi, max_self, mul_one] at log_product_ratio_le_matrix_bound
  have sum_finite_place_le_height := hmul 2 (ζ ^ 4)
  rw [hwi, mul_one] at sum_finite_place_le_height
  have finite_prime_condition_of_max_valuation_diff : 2 * ζ ^ 4 * (1 - δ (ζ ^ 4)) =
      (δ (2 * ζ ^ 4) - (1 + ζ ^ 4) * δ (1 + ζ ^ 4) - (1 + ζ ^ 4) * δ (1 + ζ ^ 4)) +
      2 * (1 + ζ ^ 4) * (δ (1 + ζ ^ 4) - δ 1 - δ (ζ ^ 4)) + 2 * (1 + ζ ^ 4) * δ 1 -
      (δ (2 * ζ ^ 4) - 2 * δ (ζ ^ 4) - ζ ^ 4 * δ 2) - ζ ^ 4 * (δ 2 - 2) := by ring
  have blm_100 : ∀ x : F, w x ≤ w 2 → w (2 * (1 + ζ ^ 4) * x) ≤ w 2 * w 2 := by
    intro x hx
    rw [w.map_mul, w.map_mul]
    calc w 2 * w (1 + ζ ^ 4) * w x ≤ w 2 * 1 * w 2 := by gcongr
      _ = w 2 * w 2 := by rw [mul_one]
  have h4 : w (2 * ζ ^ 4 * (1 - δ (ζ ^ 4))) ≤ w 2 * w 2 := by
    rw [finite_prime_condition_of_max_valuation_diff]
    refine w.map_sub_le (w.map_sub_le (w.map_add_le (w.map_add_le exists_minor_with_bounded_coordinates_1 (blm_100 _ log_product_ratio_le_matrix_bound))
      (blm_100 _ (d1.trans (le_of_eq rfl)))) sum_finite_place_le_height) ?_
    rw [w.map_mul, hwi, one_mul]; exact hpr
  have hi1 : w (1 - δ (ζ ^ 4)) ≤ w 2 := by
    rw [w.map_mul, w.map_mul, hwi, mul_one] at h4
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr exists_norm_reduction)).mp h4
  have AnalyticPolynomials_1 := hmul ζ ζ
  rw [hz, mul_one, mul_one] at AnalyticPolynomials_1
  have DedekindArithmetic_10 := hmul (ζ * ζ) (ζ * ζ)
  rw [w.map_mul, hz, mul_one, mul_one, mul_one] at DedekindArithmetic_10
  have h_loc_4792 : ζ * ζ * (ζ * ζ) = ζ ^ 4 := by ring
  rw [h_loc_4792] at DedekindArithmetic_10
  have h5 : w (δ (ζ ^ 4) - 4 * ζ ^ 3 * δ ζ) ≤ w 2 := by
    have e : δ (ζ ^ 4) - 4 * ζ ^ 3 * δ ζ =
        (δ (ζ ^ 4) - ζ * ζ * δ (ζ * ζ) - ζ * ζ * δ (ζ * ζ)) +
        2 * (ζ * ζ) * (δ (ζ * ζ) - ζ * δ ζ - ζ * δ ζ) := by ring
    rw [e]
    refine w.map_add_le DedekindArithmetic_10 ?_
    rw [w.map_mul, w.map_mul, w.map_mul, hz, mul_one, mul_one]
    calc w 2 * w (δ (ζ * ζ) - ζ * δ ζ - ζ * δ ζ) ≤ 1 * w 2 := by gcongr
      _ = w 2 := one_mul _
  have e : 4 * ζ ^ 7 * δ ζ + ζ ^ 4 =
      ζ ^ 4 * (-(δ (ζ ^ 4) - 4 * ζ ^ 3 * δ ζ) - (1 - δ (ζ ^ 4)) + 2) := by ring
  rw [e, w.map_mul, hwi, one_mul]
  exact w.map_add_le (w.map_sub_le (by rwa [w.map_neg]) hi1) le_rfl

theorem coe_113 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a b : Fin 4 → F) :
    row_100 D a b 2 = a 0 * D (a 1) * b 3 - a 0 * b 1 * D (a 3) - D (a 0) * a 1 * b 3 +
      D (a 0) * b 1 * a 3 + b 0 * a 1 * D (a 3) - b 0 * D (a 1) * a 3 := by
  rw [row_100, Matrix.det_fin_three]
  rfl

theorem wei_124 (hR : Bou_100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : WeightedFiberEstimate 2 w δ) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (eva_108 : ∀ j, c j ≠ 0) (y : K) (hy : y ^ 8 = -1) (h0 : w (c 0) < n746359 w c)
    (h2' : w (c 2) = n746359 w c) :
    ∃ u : F, w u = 1 ∧ n746359 w c * w (dis_108 D δ (pro_100 (algebraMap K F y) 2 c) - u * dis_108 D δ c) ≤
      w 2 * max (f670928 D w c) (wei_130 D w δ c) ^ 2 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_le_6587 : (2 : F) ≠ 0 := two_ne_zero
  have hζ : (algebraMap K F y) ^ 8 = -1 := by rw [← map_pow, hy, map_neg, map_one]
  have h_loc_8592 : D (algebraMap K F y) = 0 := D.map_algebraMap y
  generalize algebraMap K F y = ζ at hζ h_loc_8592 ⊢
  have h_lt_290 := val_101 w hζ
  have h_loc_21879 : ∀ x, D (ζ * x) = ζ * D x := by
    intro x; rw [D.leibniz, h_loc_8592, smul_zero, add_zero, smul_eq_mul]
  refine ⟨ζ ^ 4, by rw [w.map_pow, h_lt_290, one_pow], ?_⟩
  have hmul := hap.mul
  simp only [Nat.cast_ofNat] at hmul
  have lie_103 : n746359 w c ≠ 0 := by rw [← h2']; exact (w.ne_zero_iff).mpr (eva_108 2)
  have hc : ∀ i, w (c i) ≤ n746359 w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hP : ∀ i j, w (exi_101 D c i j) ≤ max (f670928 D w c) (wei_130 D w δ c) * n746359 w c ^ 2 := by
    intro i j
    have h1 : w (exi_101 D c i j) ≤ f670928 D w c * n746359 w c ^ 2 := by
      unfold f670928
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 lie_103)]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2))
        (Finset.mem_univ (i, j))
    exact h1.trans (mul_le_mul' (le_max_left _ _) le_rfl)
  have par_101 : w (m768693 D δ c 2) ≤ max (f670928 D w c) (wei_130 D w δ c) * n746359 w c ^ 3 := by
    have h1 : exi_136 D w δ c 2 ≤ wei_130 D w δ c :=
      Finset.le_sup (f := exi_136 D w δ c) (Finset.mem_univ 2)
    have h3 : w (m768693 D δ c 2) = exi_136 D w δ c 2 * n746359 w c ^ 3 := by
      unfold exi_136; rw [div_mul_cancel₀ _ (pow_ne_zero 3 lie_103)]
    rw [h3]; exact mul_le_mul' (h1.trans (le_max_right _ _)) le_rfl
  have he : ∀ i, w (δ (ζ * c i) - ζ * δ (c i) - c i * δ ζ) ≤ w 2 * n746359 w c := by
    intro i
    have := hmul ζ (c i)
    rw [h_lt_290, one_mul] at this
    exact this.trans (mul_le_mul' le_rfl (hc i))
  have hs := wei_127 w δ hap h2 h_le_6587 hζ
  have h_loc_3173 : w 2 ≤ 1 := h2.le
  have hc0 := hc 0
  have hc1 := hc 1
  have nor_101 := hc 2
  have hc3 := hc 3
  have h_lt_844 := hP 1 3
  have h_le_2917 := hP 0 3
  have h_loc_21415 := hP 0 1
  have he1 := he 1
  have h_loc_4200 := he 3
  have extended_function_family : pro_100 ζ 2 c = ![c 0, ζ * c 3, c 2, ζ * c 1] := rfl
  rw [extended_function_family]
  have exi_122 : (![c 0, ζ * c 3, c 2, ζ * c 1] : Fin 4 → F) 0 = c 0 := rfl
  have evr_100 : (![c 0, ζ * c 3, c 2, ζ * c 1] : Fin 4 → F) 1 = ζ * c 3 := rfl
  have blm_100 : (![c 0, ζ * c 3, c 2, ζ * c 1] : Fin 4 → F) 2 = c 2 := rfl
  have def_100 : (![c 0, ζ * c 3, c 2, ζ * c 1] : Fin 4 → F) 3 = ζ * c 1 := rfl
  have h_loc_8629 : exi_101 D ![c 0, ζ * c 3, c 2, ζ * c 1] 1 3 = -(ζ ^ 2 * exi_101 D c 1 3) := by
    simp only [exi_101, evr_100, def_100, h_loc_21879]; ring
  have h_lt_105 : exi_101 D ![c 0, ζ * c 3, c 2, ζ * c 1] 0 1 = ζ * exi_101 D c 0 3 := by
    simp only [exi_101, exi_122, evr_100, h_loc_21879]; ring
  have hbe : loc_100 ![c 0, ζ * c 3, c 2, ζ * c 1] = c 1 ^ 8 + c 2 ^ 8 := by
    simp only [loc_100, exi_122, evr_100]; linear_combination heq - c 3 ^ 8 * hζ
  have h_le_416 : c 3 * exi_101 D c 0 1 = c 1 * exi_101 D c 0 3 - c 0 * exi_101 D c 1 3 := by
    simp only [exi_101]; ring
  have h_le_6295 : m768693 D δ ![c 0, ζ * c 3, c 2, ζ * c 1] 2 =
      ζ ^ 2 * (-(m768693 D δ c 2) + ζ ^ 4 * c 0 * exi_101 D c 1 3) +
      (4 * ζ * ((δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) * exi_101 D c 0 3 -
        (δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ) * exi_101 D c 0 1) +
        ζ ^ 2 * c 0 * exi_101 D c 1 3 * -(4 * ζ ^ 7 * δ ζ + ζ ^ 4)) := by
    simp only [m768693, coe_113, Function.comp_apply, exi_101, exi_122, evr_100, def_100, h_loc_21879]
    linear_combination 4 * ζ * δ ζ * c 0 * (c 1 * D (c 3) - c 3 * D (c 1)) * hζ
  have hnb : dis_108 D δ ![c 0, ζ * c 3, c 2, ζ * c 1] =
      (c 0 ^ 7 * m768693 D δ ![c 0, ζ * c 3, c 2, ζ * c 1] 2 ^ 2 +
        exi_101 D ![c 0, ζ * c 3, c 2, ζ * c 1] 1 3 * (c 2 ^ 8 * (ζ * c 1) *
          exi_101 D ![c 0, ζ * c 3, c 2, ζ * c 1] 0 1 + loc_100 ![c 0, ζ * c 3, c 2, ζ * c 1] * c 0 *
            exi_101 D ![c 0, ζ * c 3, c 2, ζ * c 1] 1 3)) / c 2 ^ 14 := rfl
  have hnc : dis_108 D δ c = (c 0 ^ 7 * m768693 D δ c 2 ^ 2 + exi_101 D c 1 3 * (c 2 ^ 8 * c 3 * exi_101 D c 0 1 +
      (c 0 ^ 8 - c 1 ^ 8) * c 0 * exi_101 D c 1 3)) / c 2 ^ 14 := rfl
  rw [hnb, hnc, h_loc_8629, h_lt_105, hbe, h_le_6295]
  have hE : w (4 * ζ * ((δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) * exi_101 D c 0 3 -
        (δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ) * exi_101 D c 0 1) +
        ζ ^ 2 * c 0 * exi_101 D c 1 3 * -(4 * ζ ^ 7 * δ ζ + ζ ^ 4)) ≤
      w 2 * (max (f670928 D w c) (wei_130 D w δ c) * n746359 w c ^ 3) := by
    have h4 : w (4 : F) ≤ 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, w.map_mul]
      exact mul_le_one' h2.le h2.le
    refine w.map_add_le ?_ ?_
    · rw [w.map_mul, w.map_mul, h_lt_290, mul_one]
      calc w 4 * w ((δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) * exi_101 D c 0 3 -
            (δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ) * exi_101 D c 0 1)
          ≤ 1 * (w 2 * n746359 w c * (max (f670928 D w c) (wei_130 D w δ c) * n746359 w c ^ 2)) := by
            gcongr
            refine w.map_sub_le ?_ ?_ <;> rw [w.map_mul] <;> gcongr
        _ = w 2 * (max (f670928 D w c) (wei_130 D w δ c) * n746359 w c ^ 3) := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · rw [w.map_mul, w.map_mul, w.map_mul, w.map_neg, w.map_pow, h_lt_290, one_pow, one_mul]
      calc w (c 0) * w (exi_101 D c 1 3) * w (4 * ζ ^ 7 * δ ζ + ζ ^ 4)
          ≤ n746359 w c * (max (f670928 D w c) (wei_130 D w δ c) * n746359 w c ^ 2) * w 2 := by
            gcongr
        _ = w 2 * (max (f670928 D w c) (wei_130 D w δ c) * n746359 w c ^ 3) := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hA : w (-(m768693 D δ c 2) + ζ ^ 4 * c 0 * exi_101 D c 1 3) ≤
      max (f670928 D w c) (wei_130 D w δ c) * n746359 w c ^ 3 := by
    refine w.map_add_le (by rw [w.map_neg]; exact par_101) ?_
    rw [w.map_mul, w.map_mul, w.map_pow, h_lt_290, one_pow, one_mul]
    calc w (c 0) * w (exi_101 D c 1 3) ≤ n746359 w c * (max (f670928 D w c) (wei_130 D w δ c) * n746359 w c ^ 2) := by
          gcongr
      _ = max (f670928 D w c) (wei_130 D w δ c) * n746359 w c ^ 3 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  generalize 4 * ζ * ((δ (ζ * c 1) - ζ * δ (c 1) - c 1 * δ ζ) * exi_101 D c 0 3 -
        (δ (ζ * c 3) - ζ * δ (c 3) - c 3 * δ ζ) * exi_101 D c 0 1) +
        ζ ^ 2 * c 0 * exi_101 D c 1 3 * -(4 * ζ ^ 7 * δ ζ + ζ ^ 4) = E at hE ⊢
  generalize exi_101 D c 1 3 = DedekindArithmetic_1 at h_lt_844 h_le_416 hA ⊢
  generalize exi_101 D c 0 3 = h_arg_11828 at h_le_2917 h_le_416 ⊢
  generalize exi_101 D c 0 1 = h_le_1856 at h_loc_21415 h_le_416 ⊢
  generalize m768693 D δ c 2 = dot_product_singleton_words at par_101 hA ⊢
  have key : ∀ X Y : F, X - ζ ^ 4 * Y = c 0 ^ 7 * (2 * c 0 * DedekindArithmetic_1 * dot_product_singleton_words +
      2 * ζ ^ 2 * (-dot_product_singleton_words + ζ ^ 4 * c 0 * DedekindArithmetic_1) * E + E ^ 2) -
      2 * ζ ^ 4 * DedekindArithmetic_1 * (c 2 ^ 8 * c 1 * h_arg_11828 - c 3 ^ 8 * c 0 * DedekindArithmetic_1) →
      X / c 2 ^ 14 - ζ ^ 4 * (Y / c 2 ^ 14) = (c 0 ^ 7 * (2 * c 0 * DedekindArithmetic_1 * dot_product_singleton_words +
      2 * ζ ^ 2 * (-dot_product_singleton_words + ζ ^ 4 * c 0 * DedekindArithmetic_1) * E + E ^ 2) -
      2 * ζ ^ 4 * DedekindArithmetic_1 * (c 2 ^ 8 * c 1 * h_arg_11828 - c 3 ^ 8 * c 0 * DedekindArithmetic_1)) / c 2 ^ 14 := by
    intro X Y h; rw [← h]; ring
  rw [key]
  · rw [w.map_div, w.map_pow, h2', mul_div_assoc',
      div_le_iff₀ (pow_pos (zero_lt_iff.mpr lie_103) 14)]
    generalize max (f670928 D w c) (wei_130 D w δ c) = M at h_lt_844 h_le_2917 h_loc_21415 par_101 hA hE ⊢
    generalize n746359 w c = N at hc0 hc1 nor_101 hc3 h_lt_844 h_le_2917 h_loc_21415 par_101 hA hE ⊢
    generalize -dot_product_singleton_words + ζ ^ 4 * c 0 * DedekindArithmetic_1 = A at hA ⊢
    have h_le_7275 : w (c 0 ^ 7 * (2 * c 0 * DedekindArithmetic_1 * dot_product_singleton_words + 2 * ζ ^ 2 * A * E + E ^ 2) -
        2 * ζ ^ 4 * DedekindArithmetic_1 * (c 2 ^ 8 * c 1 * h_arg_11828 - c 3 ^ 8 * c 0 * DedekindArithmetic_1)) ≤
        w 2 * M ^ 2 * N ^ 13 := by
      refine w.map_sub_le ?_ ?_
      · have t1 : w (2 * c 0 * DedekindArithmetic_1 * dot_product_singleton_words) ≤ w 2 * M ^ 2 * N ^ 6 := by
          rw [w.map_mul, w.map_mul, w.map_mul]
          calc w 2 * w (c 0) * w DedekindArithmetic_1 * w dot_product_singleton_words ≤ w 2 * N * (M * N ^ 2) * (M * N ^ 3) := by
                gcongr
            _ = w 2 * M ^ 2 * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        have t2 : w (2 * ζ ^ 2 * A * E) ≤ w 2 * M ^ 2 * N ^ 6 := by
          rw [w.map_mul, w.map_mul, w.map_mul, w.map_pow, h_lt_290, one_pow, mul_one]
          calc w 2 * w A * w E ≤ w 2 * (M * N ^ 3) * (w 2 * (M * N ^ 3)) := by gcongr
            _ ≤ w 2 * (M * N ^ 3) * (1 * (M * N ^ 3)) := by gcongr
            _ = w 2 * M ^ 2 * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        have matrix_submodule_bound_combined : w (E ^ 2) ≤ w 2 * M ^ 2 * N ^ 6 := by
          rw [w.map_pow, sq]
          calc w E * w E ≤ w 2 * (M * N ^ 3) * (w 2 * (M * N ^ 3)) := by gcongr
            _ ≤ w 2 * (M * N ^ 3) * (1 * (M * N ^ 3)) := by gcongr
            _ = w 2 * M ^ 2 * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        rw [w.map_mul, w.map_pow]
        calc w (c 0) ^ 7 * w (2 * c 0 * DedekindArithmetic_1 * dot_product_singleton_words + 2 * ζ ^ 2 * A * E + E ^ 2)
            ≤ N ^ 7 * (w 2 * M ^ 2 * N ^ 6) := by
              gcongr
              exact w.map_add_le (w.map_add_le t1 t2) matrix_submodule_bound_combined
          _ = w 2 * M ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      · have u1 : w (c 2 ^ 8 * c 1 * h_arg_11828) ≤ N ^ 8 * N * (M * N ^ 2) := by
          rw [w.map_mul, w.map_mul, w.map_pow]; gcongr
        have mem_subfield_of_algebraic_sequence : w (c 3 ^ 8 * c 0 * DedekindArithmetic_1) ≤ N ^ 8 * N * (M * N ^ 2) := by
          rw [w.map_mul, w.map_mul, w.map_pow]; gcongr
        rw [w.map_mul, w.map_mul, w.map_mul, w.map_pow, h_lt_290, one_pow, mul_one]
        calc w 2 * w DedekindArithmetic_1 * w (c 2 ^ 8 * c 1 * h_arg_11828 - c 3 ^ 8 * c 0 * DedekindArithmetic_1)
            ≤ w 2 * (M * N ^ 2) * (N ^ 8 * N * (M * N ^ 2)) := by
              gcongr
              exact w.map_sub_le u1 mem_subfield_of_algebraic_sequence
          _ = w 2 * M ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    calc N * w (c 0 ^ 7 * (2 * c 0 * DedekindArithmetic_1 * dot_product_singleton_words + 2 * ζ ^ 2 * A * E + E ^ 2) -
        2 * ζ ^ 4 * DedekindArithmetic_1 * (c 2 ^ 8 * c 1 * h_arg_11828 - c 3 ^ 8 * c 0 * DedekindArithmetic_1))
        ≤ N * (w 2 * M ^ 2 * N ^ 13) := mul_le_mul' le_rfl h_le_7275
      _ = w 2 * M ^ 2 * N ^ 14 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · linear_combination (-2 * c 0 ^ 8 * DedekindArithmetic_1 * dot_product_singleton_words + ζ ^ 4 * c 0 ^ 9 * DedekindArithmetic_1 ^ 2) * hζ +
      (-2 * ζ ^ 4 * c 0 * DedekindArithmetic_1 ^ 2) * heq + (-ζ ^ 4 * DedekindArithmetic_1 * c 2 ^ 8) * h_le_416

theorem det_104 {F : Type} [Field F] (x y z : Fin 3 → F) :
    (Matrix.of fun (i j : Fin 3) => ![x i, y i, z i] j).det =
      z 0 * (x 1 * y 2 - x 2 * y 1) - z 1 * (x 0 * y 2 - x 2 * y 0) +
        z 2 * (x 0 * y 1 - x 1 * y 0) := by
  simp [Matrix.det_fin_three]
  ring

theorem der_110 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a b : Fin 4 → F) (k : Fin 4) :
    row_100 D a b k = b (k.succAbove 0) * exi_101 D a (k.succAbove 1) (k.succAbove 2) -
      b (k.succAbove 1) * exi_101 D a (k.succAbove 0) (k.succAbove 2) +
      b (k.succAbove 2) * exi_101 D a (k.succAbove 0) (k.succAbove 1) := by
  have h := det_104 (fun i => a (k.succAbove i)) (fun i => D (a (k.succAbove i)))
    (fun i => b (k.succAbove i))
  unfold row_100
  rw [h]
  simp only [exi_101]

theorem uni_103 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ) (η : F) (hη : w η = 1)
    (hD : D η = 0) (c : Fin 4 → F) (N P : Γ) (hN : ∀ i, w (c i) ≤ N)
    (hP : ∀ i j, w (exi_101 D c i j) ≤ P) (k : Fin 4) :
    w (m768693 D δ (η • c) k - η ^ 3 * m768693 D δ c k) ≤ w 2 ^ 3 * (N * P) := by
  obtain ⟨r, hr⟩ : ∃ r : Fin 4 → F, ∀ i, r i = δ (η * c i) - η * δ (c i) - c i * δ η :=
    ⟨_, fun _ => rfl⟩
  have hrw : ∀ i, w (r i) ≤ w 2 * N := by
    intro i
    rw [hr]
    have h := hap.mul η (c i)
    rw [hη, one_mul] at h
    exact h.trans (mul_le_mul' le_rfl (hN i))
  have key : m768693 D δ (η • c) k - η ^ 3 * m768693 D δ c k = 4 * η ^ 2 *
      (r (k.succAbove 0) * exi_101 D c (k.succAbove 1) (k.succAbove 2) -
        r (k.succAbove 1) * exi_101 D c (k.succAbove 0) (k.succAbove 2) +
        r (k.succAbove 2) * exi_101 D c (k.succAbove 0) (k.succAbove 1)) := by
    simp only [m768693, der_110, hr, Function.comp_apply, Pi.smul_apply, smul_eq_mul, exi_101,
      D.leibniz, hD, mul_zero, add_zero]
    ring
  have h4 : w (4 : F) = w 2 ^ 2 := by rw [← w.map_pow]; norm_num
  rw [key, w.map_mul, w.map_mul, w.map_pow, hη, one_pow, mul_one, h4]
  have hS : w (r (k.succAbove 0) * exi_101 D c (k.succAbove 1) (k.succAbove 2) -
        r (k.succAbove 1) * exi_101 D c (k.succAbove 0) (k.succAbove 2) +
        r (k.succAbove 2) * exi_101 D c (k.succAbove 0) (k.succAbove 1)) ≤ w 2 * N * P := by
    refine w.map_add_le (w.map_sub_le ?_ ?_) ?_ <;>
      (rw [w.map_mul]; exact mul_le_mul' (hrw _) (hP _ _))
  calc _ ≤ w 2 ^ 2 * (w 2 * N * P) := mul_le_mul' le_rfl hS
    _ = w 2 ^ 3 * (N * P) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem val_179 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 ≤ 1)
    (η m e : F) (hη : w η = 1) (N P J : Γ) (hm : w m ≤ J * N ^ 3)
    (he : w e ≤ w 2 ^ 3 * (N * (P * N ^ 2))) :
    w (2 * η ^ 3 * m * e + e ^ 2) ≤ w 2 * max P J ^ 2 * N ^ 6 := by
  apply w.map_add_le
  · rw [w.map_mul, w.map_mul, w.map_mul, w.map_pow, hη, one_pow, mul_one]
    calc w 2 * w m * w e ≤ w 2 * (J * N ^ 3) * (w 2 ^ 3 * (N * (P * N ^ 2))) :=
          mul_le_mul' (mul_le_mul' le_rfl hm) he
      _ = w 2 ^ 3 * (w 2 * (J * P) * N ^ 6) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ 1 * (w 2 * (J * P) * N ^ 6) := mul_le_mul' (pow_le_one' h2 3) le_rfl
      _ ≤ w 2 * max P J ^ 2 * N ^ 6 := by
          rw [one_mul, pow_two]
          exact mul_le_mul' (mul_le_mul' le_rfl
            (mul_le_mul' (le_max_right _ _) (le_max_left _ _))) le_rfl
  · rw [w.map_pow]
    calc w e ^ 2 ≤ (w 2 ^ 3 * (N * (P * N ^ 2))) ^ 2 := pow_le_pow_left' he 2
      _ = w 2 ^ 5 * (w 2 * (P * P) * N ^ 6) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ 1 * (w 2 * (P * P) * N ^ 6) := mul_le_mul' (pow_le_one' h2 5) le_rfl
      _ ≤ w 2 * max P J ^ 2 * N ^ 6 := by
          rw [one_mul, pow_two]
          exact mul_le_mul' (mul_le_mul' le_rfl
            (mul_le_mul' (le_max_left _ _) (le_max_left _ _))) le_rfl

theorem can_101 {x T N : Γ} (a k : ℕ) (ha : a = k + 1) (hN : N ≠ 0)
    (h : x * N ^ a ≤ T * N ^ k) : N * x ≤ T := by
  have hp : 0 < N ^ k := zero_lt_iff.mpr (pow_ne_zero k hN)
  rw [← mul_le_mul_iff_left₀ hp]
  calc N * x * N ^ k = x * N ^ a := by rw [ha, pow_succ]; ac_rfl
    _ ≤ T * N ^ k := h

theorem der_114 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (η : F) (hD : D η = 0) (c : Fin 4 → F) (i j : Fin 4) :
    exi_101 D (η • c) i j = η ^ 2 * exi_101 D c i j := by
  simp only [exi_101, Pi.smul_apply, smul_eq_mul, D.leibniz, hD, smul_zero, add_zero]
  ring

theorem con_109 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 ≤ 1) (hap : WeightedFiberEstimate 2 w δ)
    (η : F) (hη : w η = 1) (hlt_103 : η ≠ 0) (hD : D η = 0) (c : Fin 4 → F) (N P J : Γ)
    (lie_103 : N ≠ 0) (hN : ∀ i, w (c i) ≤ N) (hc : w (c 0) = N) (hc0 : c 0 ≠ 0)
    (hP : ∀ i j, w (exi_101 D c i j) ≤ P * N ^ 2) (blo_104 : w (m768693 D δ c 0) ≤ J * N ^ 3) :
    N * w (gro_100 D δ (η • c) - η⁻¹ * gro_100 D δ c) ≤ w 2 * max P J ^ 2 := by
  have he := uni_103 D w δ hap η hη hD c N _ hN hP 0
  obtain ⟨e, lie_bracket_eq_zero_of_ne⟩ : ∃ e, e = m768693 D δ (η • c) 0 - η ^ 3 * m768693 D δ c 0 := ⟨_, rfl⟩
  rw [← lie_bracket_eq_zero_of_ne] at he
  have hm : m768693 D δ (η • c) 0 = η ^ 3 * m768693 D δ c 0 + e := by rw [lie_bracket_eq_zero_of_ne]; ring
  have local_valuation_transfer_of_variable_family : (gro_100 D δ (η • c) - η⁻¹ * gro_100 D δ c) * (η ^ 7 * c 0 ^ 7) =
      2 * η ^ 3 * m768693 D δ c 0 * e + e ^ 2 := by
    unfold gro_100
    rw [hm]
    simp only [der_114 D η hD, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have wed_100 := congrArg w local_valuation_transfer_of_variable_family
  rw [w.map_mul, w.map_mul, w.map_pow, w.map_pow, hη, one_pow, one_mul, hc] at wed_100
  have hb := val_179 w h2 η (m768693 D δ c 0) e hη N P J blo_104 he
  rw [← wed_100] at hb
  exact can_101 7 6 rfl lie_103 hb

theorem uni_104 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 ≤ 1) (hap : WeightedFiberEstimate 2 w δ)
    (η : F) (hη : w η = 1) (hlt_103 : η ≠ 0) (hD : D η = 0) (c : Fin 4 → F) (N P J : Γ)
    (lie_103 : N ≠ 0) (hN : ∀ i, w (c i) ≤ N) (hc : w (c 2) = N) (nor_101 : c 2 ≠ 0)
    (hP : ∀ i j, w (exi_101 D c i j) ≤ P * N ^ 2) (blo_104 : w (m768693 D δ c 2) ≤ J * N ^ 3) :
    N * w (dis_108 D δ (η • c) - η⁻¹ * dis_108 D δ c) ≤ w 2 * max P J ^ 2 := by
  have he := uni_103 D w δ hap η hη hD c N _ hN hP 2
  obtain ⟨e, lie_bracket_eq_zero_of_ne⟩ : ∃ e, e = m768693 D δ (η • c) 2 - η ^ 3 * m768693 D δ c 2 := ⟨_, rfl⟩
  rw [← lie_bracket_eq_zero_of_ne] at he
  have hm : m768693 D δ (η • c) 2 = η ^ 3 * m768693 D δ c 2 + e := by rw [lie_bracket_eq_zero_of_ne]; ring
  have local_valuation_transfer_of_variable_family : (dis_108 D δ (η • c) - η⁻¹ * dis_108 D δ c) * (η ^ 7 * c 2 ^ 14) =
      c 0 ^ 7 * (2 * η ^ 3 * m768693 D δ c 2 * e + e ^ 2) := by
    unfold dis_108 loc_100
    rw [hm]
    simp only [der_114 D η hD, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have wed_100 := congrArg w local_valuation_transfer_of_variable_family
  rw [w.map_mul, w.map_mul, w.map_mul, w.map_pow, w.map_pow, w.map_pow, hη, one_pow, one_mul,
    hc] at wed_100
  have hb := val_179 w h2 η (m768693 D δ c 2) e hη N P J blo_104 he
  have hb' : w (c 0) ^ 7 * w (2 * η ^ 3 * m768693 D δ c 2 * e + e ^ 2) ≤
      w 2 * max P J ^ 2 * N ^ 13 :=
    calc _ ≤ N ^ 7 * (w 2 * max P J ^ 2 * N ^ 6) := mul_le_mul' (pow_le_pow_left' (hN 0) 7) hb
      _ = w 2 * max P J ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  rw [← wed_100] at hb'
  exact can_101 14 13 rfl lie_103 hb'

theorem sca_101 {F : Type} [Field F] (w : Valuation F Γ) (N E : Γ) (x y u : F)
    (hu : w u = 1) (h : N * w (x - u * y) ≤ E) : max (N * w x) E = max (N * w y) E := by
  have hy : w (u * y) = w y := by rw [w.map_mul, hu, one_mul]
  rcases le_or_gt (N * w x) E with hx | hx
  · rcases le_or_gt (N * w y) E with hy' | hy'
    · rw [max_eq_right hx, max_eq_right hy']
    · have hlt : w (x - u * y) < w (u * y) := by
        by_contra hc
        push_neg at hc
        rw [hy] at hc
        exact absurd (le_trans (mul_le_mul' le_rfl hc) h) (not_le.mpr hy')
      have := w.map_eq_of_sub_lt (x := u * y) (y := x) hlt
      rw [this, hy] at hx
      exact absurd hx (not_le.mpr hy')
  · have hlt : w (u * y - x) < w x := by
      rw [w.map_sub_swap]
      by_contra hc
      push_neg at hc
      exact absurd (le_trans (mul_le_mul' le_rfl hc) h) (not_le.mpr hx)
    have := w.map_eq_of_sub_lt hlt
    rw [hy] at this
    rw [this]

theorem roo_105 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (b : Fin 4 → F)
    (eva_108 : ∀ j, b j ≠ 0) (y : K) (hy : y ^ 8 = -1)
    (h1 : w (b 0) ≠ n746359 w b → w (b 2) ≠ n746359 w b → w (b 1) = n746359 w b) :
    max (val_173 D w δ (algebraMap K F y • b)) (w 2 * max (f670928 D w b) (wei_130 D w δ b) ^ 2) =
      max (val_173 D w δ b) (w 2 * max (f670928 D w b) (wei_130 D w δ b) ^ 2) := by
  have h_le_7698 : algebraMap K F y ^ 8 = -1 := by rw [← map_pow, hy, map_neg, map_one]
  have hη : w (algebraMap K F y) = 1 := val_101 w h_le_7698
  have hlt_103 : algebraMap K F y ≠ 0 := fun h => by
    rw [h, w.map_zero] at hη; exact zero_ne_one hη
  have hD : D (algebraMap K F y) = 0 := D.map_algebraMap y
  have hu : w (algebraMap K F y)⁻¹ = 1 := by rw [w.map_inv, hη, inv_one]
  have h2' : w 2 ≤ 1 := h2.le
  have hw : ∀ i, w ((algebraMap K F y • b) i) = w (b i) := fun i => by
    rw [Pi.smul_apply, smul_eq_mul, w.map_mul, hη, one_mul]
  have hnA : n746359 w (algebraMap K F y • b) = n746359 w b := by simp only [n746359, hw]
  have lie_103 : n746359 w b ≠ 0 := (coo_108 w b (eva_108 0)).ne'
  have hN : ∀ i, w (b i) ≤ n746359 w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have hP : ∀ i j, w (exi_101 D b i j) ≤ f670928 D w b * n746359 w b ^ 2 := by
    intro i j
    rw [f670928, div_mul_cancel₀ _ (pow_ne_zero 2 lie_103)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2))
      (Finset.mem_univ (i, j))
  have blo_104 : ∀ k, w (m768693 D δ b k) ≤ wei_130 D w δ b * n746359 w b ^ 3 := by
    intro k
    have h := Finset.le_sup (f := exi_136 D w δ b) (Finset.mem_univ k)
    have e : w (m768693 D δ b k) = exi_136 D w δ b k * n746359 w b ^ 3 := by
      rw [exi_136, div_mul_cancel₀ _ (pow_ne_zero 3 lie_103)]
    rw [e]
    exact mul_le_mul' h le_rfl
  unfold val_173
  rw [hnA, hw 0, hw 2]
  by_cases h0 : w (b 0) = n746359 w b
  · rw [if_pos h0, if_pos h0]
    exact sca_101 w _ _ _ _ _ hu
      (con_109 D w δ h2' hap _ hη hlt_103 hD b _ _ _ lie_103 hN h0 (eva_108 0) hP (blo_104 0))
  · rw [if_neg h0, if_neg h0]
    by_cases nor_101 : w (b 2) = n746359 w b
    · rw [if_pos nor_101, if_pos nor_101]
      exact sca_101 w _ _ _ _ _ hu
        (uni_104 D w δ h2' hap _ hη hlt_103 hD b _ _ _ lie_103 hN nor_101 (eva_108 2) hP (blo_104 2))
    · rw [if_neg nor_101, if_neg nor_101]
      have hb1 := h1 h0 nor_101
      have hs : ![(algebraMap K F y • b) 0, (algebraMap K F y • b) 2,
          (algebraMap K F y • b) 1, (algebraMap K F y • b) 3] =
          algebraMap K F y • ![b 0, b 2, b 1, b 3] := by
        funext i
        fin_cases i <;> rfl
      rw [hs]
      have hs' : ∀ i, ![b 0, b 2, b 1, b 3] i = b (![0, 2, 1, 3] i) := by
        intro i
        fin_cases i <;> rfl
      have hsN : ∀ i, w (![b 0, b 2, b 1, b 3] i) ≤ n746359 w b := fun i => by
        rw [hs']; exact hN _
      have hsP : ∀ i j, w (exi_101 D ![b 0, b 2, b 1, b 3] i j) ≤ f670928 D w b * n746359 w b ^ 2 := by
        intro i j
        simp only [exi_101, hs']
        exact hP _ _
      have eval2_smul_of_is_homogeneous : m768693 D δ ![b 0, b 2, b 1, b 3] 2 = m768693 D δ b 1 := by
        simp only [m768693, der_110]
        rfl
      exact sca_101 w _ _ _ _ _ hu
        (uni_104 D w δ h2' hap _ hη hlt_103 hD _ _ _ _ lie_103 hsN hb1 (eva_108 1) hsP
          (eval2_smul_of_is_homogeneous ▸ blo_104 1))

theorem roo_101 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (b : Fin 4 → F)
    (eva_108 : ∀ j, b j ≠ 0) (y : K) (hy : y ^ 8 = -1)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    max (val_173 D w δ (algebraMap K F y • b)) (w 2 * max (f670928 D w b) (wei_130 D w δ b) ^ 2) =
      max (val_173 D w δ b) (w 2 * max (f670928 D w b) (wei_130 D w δ b) ^ 2) := by
  refine roo_105 D w δ h2 hap b eva_108 y hy fun h0 nor_101 => ?_
  have hs' : ∀ i, ![b 0, b 2, b 1, b 3] i = b (![0, 2, 1, 3] i) := by
    intro i
    fin_cases i <;> rfl
  have hsA : n746359 w ![b 0, b 2, b 1, b 3] = n746359 w b := by
    apply le_antisymm
    · exact Finset.sup_le fun i _ => by
        rw [hs']
        exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ _)
    · refine Finset.sup_le fun i _ => ?_
      have h := fun j => Finset.le_sup (f := fun i => w (![b 0, b 2, b 1, b 3] i))
        (Finset.mem_univ j)
      fin_cases i
      · exact h 0
      · exact h 2
      · exact h 1
      · exact h 3
  have hq : ![b 0, b 2, b 1, b 3] 0 ^ 8 + ![b 0, b 2, b 1, b 3] 3 ^ 8 =
      ![b 0, b 2, b 1, b 3] 1 ^ 8 + ![b 0, b 2, b 1, b 3] 2 ^ 8 := by
    show b 0 ^ 8 + b 3 ^ 8 = b 2 ^ 8 + b 1 ^ 8
    rw [heq]
    ring
  have hc := thi_103 w ![b 0, b 2, b 1, b 3] hq (by rw [hsA]; exact h0)
    (by rw [hsA]; exact nor_101)
  rw [hsA] at hc
  exact hc

theorem roo_103 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (b : Fin 4 → F)
    (eva_108 : ∀ j, b j ≠ 0) (y : K) (hy : y ^ 8 = -1)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    max (val_173 D w δ (algebraMap K F y • b)) (w 2 * max (f670928 D w b) (wei_130 D w δ b) ^ 2) =
      max (val_173 D w δ b) (w 2 * max (f670928 D w b) (wei_130 D w δ b) ^ 2) :=
  roo_101 D w δ h2 hap b eva_108 y hy heq

theorem sup_105 {ι κ : Type} [Fintype ι] [Fintype κ] (f : ι → Γ) (g : κ → Γ)
    (h1 : ∀ i, ∃ j, f i = g j) (h2 : ∀ j, ∃ i, g j = f i) :
    Finset.univ.sup f = Finset.univ.sup g := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    obtain ⟨j, hj⟩ := h1 i
    rw [hj]
    exact Finset.le_sup (Finset.mem_univ j)
  · refine Finset.sup_le fun j _ => ?_
    obtain ⟨i, hi⟩ := h2 j
    rw [hi]
    exact Finset.le_sup (Finset.mem_univ i)

theorem min_113 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c c' : Fin 4 → F)
    (p : Fin 4 → Fin 4) (hp : Function.Surjective p) (hc : ∀ i, c' i = c (p i))
    (hm : ∀ k, w (m768693 D δ c' k) = w (m768693 D δ c (p k))) :
    n746359 w c' = n746359 w c ∧ f670928 D w c' = f670928 D w c ∧ wei_130 D w δ c' = wei_130 D w δ c := by
  have hN : n746359 w c' = n746359 w c := by
    unfold n746359
    exact sup_105 _ _ (fun i => ⟨p i, by rw [hc]⟩)
      (fun j => by obtain ⟨i, rfl⟩ := hp j; exact ⟨i, by rw [hc]⟩)
  refine ⟨hN, ?_, ?_⟩
  · unfold f670928
    rw [hN]
    congr 1
    exact sup_105 _ _ (fun q => ⟨(p q.1, p q.2), by simp only [exi_101, hc]⟩)
      (fun q => by
        obtain ⟨i, hi⟩ := hp q.1
        obtain ⟨j, hj⟩ := hp q.2
        exact ⟨(i, j), by simp only [exi_101, hc, hi, hj]⟩)
  · unfold wei_130
    exact sup_105 _ _ (fun k => ⟨p k, by simp only [exi_136, hm, hN]⟩)
      (fun k => by obtain ⟨i, rfl⟩ := hp k; exact ⟨i, by simp only [exi_136, hm, hN]⟩)

theorem tra_118 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) :
    (∀ k, n746359 w (tra_100 k c) = n746359 w c ∧ f670928 D w (tra_100 k c) = f670928 D w c ∧
      wei_130 D w δ (tra_100 k c) = wei_130 D w δ c) ∧
    (n746359 w ![c 0, c 2, c 1, c 3] = n746359 w c ∧ f670928 D w ![c 0, c 2, c 1, c 3] = f670928 D w c ∧
      wei_130 D w δ ![c 0, c 2, c 1, c 3] = wei_130 D w δ c) := by
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases k
    · exact ⟨rfl, rfl, rfl⟩
    · refine min_113 D w δ c _ ![1, 0, 3, 2] (by decide)
        (fun i => by fin_cases i <;> rfl) (fun k => ?_)
      fin_cases k <;> first
        | (congr 1; done)
        | (congr 1; rw [m768693, m768693]; congr 1
           simp [row_100, tra_100, exi_116, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def,
             -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring1)
        | (rw [← Valuation.map_neg]; congr 1; rw [m768693, m768693, ← mul_neg]; congr 1
           simp [row_100, tra_100, exi_116, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def,
             -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring1)
    · refine min_113 D w δ c _ ![2, 3, 0, 1] (by decide)
        (fun i => by fin_cases i <;> rfl) (fun k => ?_)
      fin_cases k <;> first
        | (congr 1; done)
        | (congr 1; rw [m768693, m768693]; congr 1
           simp [row_100, tra_100, exi_116, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def,
             -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring1)
        | (rw [← Valuation.map_neg]; congr 1; rw [m768693, m768693, ← mul_neg]; congr 1
           simp [minor, tra_100, exi_116, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def,
             -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring1)
    · refine min_113 D w δ c _ ![3, 2, 1, 0] (by decide)
        (fun i => by fin_cases i <;> rfl) (fun k => ?_)
      fin_cases k <;> first
        | (congr 1; done)
        | (congr 1; rw [m768693, m768693]; congr 1
           simp [row_100, tra_100, exi_116, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def,
             -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring1)
        | (rw [← Valuation.map_neg]; congr 1; rw [m768693, m768693, ← mul_neg]; congr 1
           simp [row_100, tra_100, exi_116, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def,
             -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> ring1)
  · refine min_113 D w δ c _ ![0, 2, 1, 3] (by decide)
      (fun i => by fin_cases i <;> rfl) (fun k => ?_)
    fin_cases k <;> first
      | (congr 1; done)
      | (congr 1; rw [m768693, m768693]; congr 1
         simp [row_100, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def, -mul_eq_mul_left_iff,
         -mul_eq_mul_right_iff] <;> ring1)
      | (rw [← Valuation.map_neg]; congr 1; rw [m768693, m768693, ← mul_neg]; congr 1
         simp [row_100, Matrix.det_fin_three, Fin.succAbove, Fin.lt_def, -mul_eq_mul_left_iff,
         -mul_eq_mul_right_iff] <;> ring1)

theorem val_155 {F : Type} [Field F] (w : Valuation F Γ) {x : F} (h : w (x ^ 2) < 1) :
    w x < 1 := by
  by_contra hc
  push Not at hc
  exact absurd h (not_lt.mpr (by rw [w.map_pow]; exact one_le_pow₀ hc))

theorem roo_100 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {ζ : F}
    (hζ : ζ ^ 8 = -1) : w (ζ - 1) < 1 := by
  have h1 := val_101 w hζ
  have e2 : ∀ n : ℕ, w (2 * ζ ^ n) < 1 := fun n => by
    rw [w.map_mul, w.map_pow, h1, one_pow, mul_one]; exact h2
  have le_one_sub_inv_mul : w (ζ ^ 4 + 1) < 1 := val_155 w (by
    have e : (ζ ^ 4 + 1) ^ 2 = 2 * ζ ^ 4 := by linear_combination hζ
    rw [e]; exact e2 4)
  have a2 : w (ζ ^ 2 + 1) < 1 := val_155 w (by
    have e : (ζ ^ 2 + 1) ^ 2 = (ζ ^ 4 + 1) + 2 * ζ ^ 2 := by ring
    rw [e]; exact w.map_add_lt le_one_sub_inv_mul (e2 2))
  exact val_155 w (by
    have e : (ζ - 1) ^ 2 = (ζ ^ 2 + 1) - 2 * ζ ^ 1 := by ring
    rw [e]; exact w.map_sub_lt a2 (e2 1))

theorem wei_114 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : WeightedFiberEstimate 2 w δ) : w (δ (-2)) ≤ w 2 := by
  have hm1 : w (-1 : F) = 1 := by rw [w.map_neg, w.map_one]
  have h_loc_5346 : w 2 * w 2 ≤ w 2 := mul_le_of_le_one_left' h2.le
  have a1 := hap.mul 1 1
  have a2 := hap.mul (-1) (-1)
  have a3 := hap.mul (-1) 2
  have le_one_sub_inv_mul := hap.prime
  simp only [Nat.cast_ofNat, w.map_one, hm1, mul_one] at a1 a2 a3 le_one_sub_inv_mul
  rw [one_mul] at a3
  have e : δ (-2) = (δ ((-1) * 2) - (-1) * δ 2 - 2 * δ (-1)) - (δ 2 - 2) - 2 +
      (δ ((-1) * (-1)) - (-1) * δ (-1) - (-1) * δ (-1)) + (δ 1 - 1 * δ 1 - 1 * δ 1) := by
    rw [show ((-1 : F) * 2) = -2 by norm_num, show ((-1 : F) * (-1)) = 1 by norm_num]
    ring
  rw [e]
  refine w.map_add_le (w.map_add_le (w.map_sub_le (w.map_sub_le (a3.trans h_loc_5346)
    (le_one_sub_inv_mul.trans h_loc_5346)) le_rfl) a2) a1

theorem fou_108 (hR : Bou_100) (K : Type) {F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : WeightedFiberEstimate 2 w δ) {ζ : F} (hζ : ζ ^ 8 = -1) : w (4 * δ ζ) ≤ 1 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h1 := val_101 w hζ
  have exists_norm_reduction : w 2 ≠ 0 := (w.ne_zero_iff).mpr two_ne_zero
  have h_le_389 := (hR K F w δ h2 hap).2 ζ (roo_100 w h2 hζ)
  rw [hζ, show (-1 : F) - 1 = -2 by norm_num] at h_le_389
  have hA : w (δ (-2) / 2) ≤ 1 := by
    rw [w.map_div, div_le_one₀ (zero_lt_iff.mpr exists_norm_reduction)]; exact wei_114 w δ h2 hap
  have hB : w (ζ ^ 4 - 1) ≤ 1 :=
    w.map_sub_le (by rw [w.map_pow, h1, one_pow]) (by rw [w.map_one])
  have integral_finset : w (2 * (ζ ^ 2 - 1)) ≤ 1 := by
    rw [w.map_mul]
    exact mul_le_one' h2.le (w.map_sub_le (by rw [w.map_pow, h1, one_pow]) (by rw [w.map_one]))
  have finite_group_eq : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, w.map_mul]; exact mul_le_one' h2.le h2.le
  have matrix_geometry_identity : w (-2 : F) ≤ 1 := by rw [w.map_neg]; exact h2.le
  have hC := h_le_389.trans (max_le integral_finset (max_le finite_group_eq matrix_geometry_identity))
  have e : 4 * ζ ^ 7 * δ ζ =
      δ (-2) / 2 - (ζ ^ 4 - 1) - (δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) := by ring
  have h7 : w (4 * ζ ^ 7 * δ ζ) = w (4 * δ ζ) := by
    rw [show 4 * ζ ^ 7 * δ ζ = ζ ^ 7 * (4 * δ ζ) by ring, w.map_mul, w.map_pow, h1, one_pow,
      one_mul]
  rw [← h7, e]
  exact w.map_sub_le (w.map_sub_le hA hB) hC

theorem wei_109 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : WeightedFiberEstimate 2 w δ) {ζ : F} (hζ : ζ ^ 8 = -1) (h4 : w (4 * δ ζ) ≤ 1) (x : F) :
    w (4 * (δ (ζ * x) - ζ * δ x)) ≤ w x := by
  have h1 := val_101 w hζ
  have hm := hap.mul ζ x
  simp only [Nat.cast_ofNat, h1, one_mul] at hm
  have h_ne_zero_401 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, w.map_mul]; exact mul_le_one' h2.le h2.le
  have e : 4 * (δ (ζ * x) - ζ * δ x) =
      x * (4 * δ ζ) + 4 * (δ (ζ * x) - ζ * δ x - x * δ ζ) := by ring
  rw [e]
  refine w.map_add_le ?_ ?_
  · rw [w.map_mul]; exact mul_le_of_le_one_right' h4
  · rw [w.map_mul]
    calc w 4 * w (δ (ζ * x) - ζ * δ x - x * δ ζ) ≤ 1 * (w 2 * w x) := mul_le_mul' h_ne_zero_401 hm
      _ ≤ w x := by rw [one_mul]; exact mul_le_of_le_one_left' h2.le

theorem val_126 {F : Type} [Field F] (w : Valuation F Γ) {u X A P B Q : F} {N M : Γ}
    (hu : w u = 1) (hA : w A ≤ N) (hP : w P ≤ M) (hB : w B ≤ N) (hQ : w Q ≤ M) :
    w (u * X + A * P + B * Q) ≤ max (w X) (N * M) := by
  refine w.map_add_le (w.map_add_le ?_ ?_) ?_
  · rw [w.map_mul, hu, one_mul]; exact le_max_left _ _
  · rw [w.map_mul]; exact (mul_le_mul' hA hP).trans (le_max_right _ _)
  · rw [w.map_mul]; exact (mul_le_mul' hB hQ).trans (le_max_right _ _)

theorem con_106 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (eva_108 : c 0 ≠ 0) {ζ : F} (hζ : ζ ^ 8 = -1)
    (hD : D ζ = 0) (hg : ∀ x, w (4 * (δ (ζ * x) - ζ * δ x)) ≤ w x) (k : Fin 4) :
    ∃ k', w (m768693 D δ (pro_100 ζ 2 c) k) ≤
      max (w (m768693 D δ c k')) (n746359 w c * (f670928 D w c * n746359 w c ^ 2)) := by
  have h1 := val_101 w hζ
  have mat_106 : ∀ i j, w (exi_101 D c i j) ≤ f670928 D w c * n746359 w c ^ 2 := by
    intro i j
    have hN2 : n746359 w c ^ 2 ≠ 0 := pow_ne_zero 2 (coo_108 w c eva_108).ne'
    unfold f670928
    rw [div_mul_cancel₀ _ hN2]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hz : ∀ i j, w (ζ * exi_101 D c i j) ≤ f670928 D w c * n746359 w c ^ 2 := fun i j => by
    rw [w.map_mul, h1, one_mul]; exact mat_106 i j
  have hme_111 : ∀ i j, w (-(ζ * exi_101 D c i j)) ≤ f670928 D w c * n746359 w c ^ 2 := fun i j => by
    rw [w.map_neg]; exact hz i j
  have hn : ∀ i j, w (-exi_101 D c i j) ≤ f670928 D w c * n746359 w c ^ 2 := fun i j => by
    rw [w.map_neg]; exact mat_106 i j
  have hG : ∀ i, w (4 * (δ (ζ * c i) - ζ * δ (c i))) ≤ n746359 w c := fun i =>
    (hg (c i)).trans (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i))
  have h0 : w (0 : F) ≤ n746359 w c := by rw [w.map_zero]; exact zero_le
  have h_loc_19828 : w (0 : F) ≤ f670928 D w c * n746359 w c ^ 2 := by rw [w.map_zero]; exact zero_le
  have hu1 : w (-ζ) = 1 := by rw [w.map_neg, h1]
  have hu2 : w (-ζ ^ 2) = 1 := by rw [w.map_neg, w.map_pow, h1, one_pow]
  have hL : ∀ x, D (ζ * x) = ζ * D x := fun x => by
    rw [D.leibniz, hD, smul_zero, add_zero, smul_eq_mul]
  fin_cases k
  · refine ⟨0, ?_⟩
    have e : m768693 D δ (pro_100 ζ 2 c) 0 = (-ζ ^ 2) * m768693 D δ c 0 +
        (4 * (δ (ζ * c 3) - ζ * δ (c 3))) * (ζ * exi_101 D c 2 1) +
        (4 * (δ (ζ * c 1) - ζ * δ (c 1))) * (ζ * exi_101 D c 3 2) := by
      simp [m768693, row_100, Matrix.det_fin_three, pro_100, exi_101, hL, Fin.succAbove]
      ring
    exact (congrArg w e).le.trans (val_126 w hu2 (hG 3) (hz 2 1) (hG 1) (hz 3 2))
  · refine ⟨3, ?_⟩
    have e : m768693 D δ (pro_100 ζ 2 c) 1 = (-ζ) * m768693 D δ c 3 +
        (4 * (δ (ζ * c 1) - ζ * δ (c 1))) * exi_101 D c 0 2 + 0 * 0 := by
      simp [m768693, row_100, Matrix.det_fin_three, pro_100, exi_101, hL, Fin.succAbove]
      ring
    exact (congrArg w e).le.trans (val_126 w hu1 (hG 1) (mat_106 0 2) h0 h_loc_19828)
  · refine ⟨2, ?_⟩
    have e : m768693 D δ (pro_100 ζ 2 c) 2 = (-ζ ^ 2) * m768693 D δ c 2 +
        (4 * (δ (ζ * c 3) - ζ * δ (c 3))) * (-(ζ * exi_101 D c 0 1)) +
        (4 * (δ (ζ * c 1) - ζ * δ (c 1))) * (ζ * exi_101 D c 0 3) := by
      simp [m768693, row_100, Matrix.det_fin_three, pro_100, exi_101, hL, Fin.succAbove]
      ring
    exact (congrArg w e).le.trans (val_126 w hu2 (hG 3) (hme_111 0 1) (hG 1) (hz 0 3))
  · refine ⟨1, ?_⟩
    have e : m768693 D δ (pro_100 ζ 2 c) 3 = (-ζ) * m768693 D δ c 1 +
        (4 * (δ (ζ * c 3) - ζ * δ (c 3))) * (-exi_101 D c 0 2) + 0 * 0 := by
      simp [m768693, row_100, Matrix.det_fin_three, pro_100, exi_101, hL, Fin.succAbove]
      ring
    exact (congrArg w e).le.trans (val_126 w hu1 (hG 3) (hn 0 2) h0 h_loc_19828)

theorem non_101 (hR : Bou_100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : WeightedFiberEstimate 2 w δ) (c : Fin 4 → F) (eva_108 : ∀ j, c j ≠ 0) (y : K) (hy : y ^ 8 = -1) :
    n746359 w (pro_100 (algebraMap K F y) 2 c) = n746359 w c ∧
      max (f670928 D w (pro_100 (algebraMap K F y) 2 c)) (wei_130 D w δ (pro_100 (algebraMap K F y) 2 c)) ≤
        max (f670928 D w c) (wei_130 D w δ c) := by
  have hζ : (algebraMap K F y) ^ 8 = -1 := by rw [← map_pow, hy, map_neg, map_one]
  have hD : D (algebraMap K F y) = 0 := D.map_algebraMap y
  have hch : pro_100 (algebraMap K F y) 2 c = exi_103 c (algebraMap K F y) (2, false) := by
    simp [exi_103, max_101]
  have hN : n746359 w (pro_100 (algebraMap K F y) 2 c) = n746359 w c := by
    rw [hch]; exact fou_105 w c hζ (2, false)
  refine ⟨hN, ?_⟩
  rw [hch, fib_102 D w c hζ hD, ← hch]
  refine max_le (le_max_left _ _) (Finset.sup_le fun k _ => ?_)
  have h4 := fou_108 hR K w δ h2 hap hζ
  have hpos := coo_108 w c (eva_108 0)
  have hp3 : 0 < n746359 w c ^ 3 := zero_lt_iff.mpr (pow_ne_zero 3 hpos.ne')
  obtain ⟨k', hk⟩ :=
    con_106 D w δ c (eva_108 0) hζ hD (wei_109 w δ h2 hap hζ h4) k
  unfold exi_136
  rw [hN, div_le_iff₀ hp3]
  refine hk.trans (max_le ?_ ?_)
  · have hj : exi_136 D w δ c k' ≤ wei_130 D w δ c := Finset.le_sup (f := exi_136 D w δ c) (Finset.mem_univ k')
    unfold exi_136 at hj
    rw [div_le_iff₀ hp3] at hj
    exact hj.trans (mul_le_mul' (le_max_right _ _) le_rfl)
  · have spe_100 : n746359 w c * (f670928 D w c * n746359 w c ^ 2) = f670928 D w c * n746359 w c ^ 3 := by
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    rw [spe_100]; exact mul_le_mul' (le_max_left _ _) le_rfl

theorem max_123 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hx : w x ≤ N) (hy : w y ≤ N) (h : w (x ^ 8 + y ^ 8) < N ^ 8) : (w x = N ↔ w y = N) := by
  constructor
  · intro h_loc_6434
    by_contra h_le_2894
    have hlt : w (y ^ 8) < w (x ^ 8) := by
      rw [w.map_pow, w.map_pow, h_loc_6434]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hy h_le_2894) zero_le (by norm_num)
    rw [w.map_add_eq_of_lt_left hlt, w.map_pow, h_loc_6434] at h
    exact lt_irrefl _ h
  · intro h_le_2894
    by_contra h_loc_6434
    have hlt : w (x ^ 8) < w (y ^ 8) := by
      rw [w.map_pow, w.map_pow, h_le_2894]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hx h_loc_6434) zero_le (by norm_num)
    rw [w.map_add_eq_of_lt_right hlt, w.map_pow, h_le_2894] at h
    exact lt_irrefl _ h

theorem pai_109 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) {ζ : F}
    (hζ : ζ ^ 8 = -1) (ha : ∀ i, a i ≠ 0) (q : Fin 3 × Bool)
    (h0 : w (a (paired_coordinate_map_3 q 0)) < n746359 w a) (h1 : w (a (paired_coordinate_map_3 q 1)) < n746359 w a) :
    e721402 w (exi_103 a ζ q) < 1 := by
  unfold e721402
  rw [div_lt_one₀ (coo_108 w _ (twi_102 a hζ ha q 0)), max_lt_iff,
    twi_118 w a hζ, twi_118 w a hζ, fou_105 w a hζ]
  exact ⟨h0, h1⟩

theorem twi_117 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (a : Fin 4 → F) {ζ : F} (hζ : ζ ^ 8 = -1) (hs : Com_101 D a) (s : Bool) :
    loc_100 (exi_103 a ζ (2, s)) = a 0 ^ 8 + a 3 ^ 8 := by
  cases s
  · simp [exi_103, max_101, pro_100, loc_100]
    linear_combination (-(a 3 ^ 8)) * hζ
  · simp [exi_103, max_101, pro_100, exi_116, loc_100]
    linear_combination (-(a 1 ^ 8)) * hζ - hs.eq

theorem reg_102 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hs : Com_101 D a)
    (s : Bool) (hq : measure_regular_on D w δ (exi_103 a ζ (2, s))) (k : Fin 4) :
    ¬ (w (tra_100 k a 0) ≠ n746359 w a ∧ w (tra_100 k a 2) ≠ n746359 w a) := by
  have hle : ∀ i, w (a i) ≤ n746359 w a := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  obtain ⟨com_109, -, hk⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (a i))
  have hk' : n746359 w a = w (a com_109) := hk
  have key : ¬ (w (a 0) ≠ n746359 w a ∧ w (a 2) ≠ n746359 w a) ∧
      ¬ (w (a 1) ≠ n746359 w a ∧ w (a 3) ≠ n746359 w a) := by
    unfold measure_regular_on at hq
    split_ifs at hq with hem
    · have eva_108 : ∀ c : Fin 3 × Bool, c ≠ (2, s) → ¬ e721402 w (exi_103 a ζ c) < 1 :=
        fun c hc h => hc (twi_103 w a ζ hζ hs c (2, s) h hem)
      constructor
      · rintro ⟨h0, h2⟩
        exact eva_108 (1, false) (by cases s <;> decide)
          (pai_109 w a hζ hs.ne (1, false) (lt_of_le_of_ne (hle 0) h0)
            (lt_of_le_of_ne (hle 2) h2))
      · rintro ⟨h1, h3⟩
        exact eva_108 (1, true) (by cases s <;> decide)
          (pai_109 w a hζ hs.ne (1, true) (lt_of_le_of_ne (hle 1) h1)
            (lt_of_le_of_ne (hle 3) h3))
    · obtain ⟨-, hnb, -, -⟩ := hq
      have hpos := coo_108 w _ (twi_102 a hζ hs.ne (2, s) 0)
      unfold o097893 at hnb
      rw [div_lt_one₀ (pow_pos hpos 8), twi_117 a hζ hs s,
        fou_105 w a hζ] at hnb
      have h_lt_1298 : w (a 1 ^ 8 + a 2 ^ 8) < n746359 w a ^ 8 := by rw [← hs.eq]; exact hnb
      have h_loc_24590 := max_123 w _ _ _ (hle 0) (hle 3) hnb
      have h_loc_20796 := max_123 w _ _ _ (hle 1) (hle 2) h_lt_1298
      have szp_100 : ¬ (w (a 0) ≠ n746359 w a ∧ w (a 1) ≠ n746359 w a ∧ w (a 2) ≠ n746359 w a ∧
          w (a 3) ≠ n746359 w a) := by
        rintro ⟨h0, h1, h2, h3⟩
        fin_cases com_109
        · exact h0 hk'.symm
        · exact h1 hk'.symm
        · exact h2 hk'.symm
        · exact h3 hk'.symm
      constructor
      · rintro ⟨h0, h2⟩
        exact szp_100 ⟨h0, fun h => h2 (h_loc_20796.mp h), h2, fun h => h0 (h_loc_24590.mpr h)⟩
      · rintro ⟨h1, h3⟩
        exact szp_100 ⟨fun h => h3 (h_loc_24590.mp h), h1, fun h => h1 (h_loc_20796.mpr h), h3⟩
  rintro ⟨hA, hB⟩
  fin_cases k
  · exact key.1 ⟨by simpa [tra_100] using hA, by simpa [tra_100] using hB⟩
  · exact key.2 ⟨by simpa [tra_100] using hA, by simpa [tra_100] using hB⟩
  · exact key.1 ⟨by simpa [tra_100, exi_116] using hB, by simpa [tra_100, exi_116] using hA⟩
  · exact key.2 ⟨by simpa [tra_100] using hB, by simpa [tra_100] using hA⟩

theorem max_102 {F : Type} [Field F] (w : Valuation F Γ) (N E : Γ) (x y u : F)
    (hu : w u = 1) (h : N * w (x - u * y) ≤ E) : max (N * w x) E = max (N * w y) E := by
  have hy : w (u * y) = w y := by rw [w.map_mul, hu, one_mul]
  rcases le_or_gt (N * w x) E with hx | hx
  · rcases le_or_gt (N * w y) E with hy' | hy'
    · rw [max_eq_right hx, max_eq_right hy']
    · have hlt : w (x - u * y) < w (u * y) := by
        by_contra hc
        push_neg at hc
        rw [hy] at hc
        exact absurd (le_trans (mul_le_mul' le_rfl hc) h) (not_le.mpr hy')
      have := w.map_eq_of_sub_lt (x := u * y) (y := x) hlt
      rw [this, hy] at hx
      exact absurd hx (not_le.mpr hy')
  · have hlt : w (u * y - x) < w x := by
      rw [w.map_sub_swap]
      by_contra hc
      push_neg at hc
      exact absurd (le_trans (mul_le_mul' le_rfl hc) h) (not_le.mpr hx)
    have := w.map_eq_of_sub_lt hlt
    rw [hy] at this
    rw [this]

theorem max_118 {x y E E' : Γ} (h : max x E' = max y E') (hE : E' ≤ E) :
    max x E = max y E := by
  have e : ∀ t : Γ, max t E = max (max t E') E := fun t => by rw [max_assoc, max_eq_right hE]
  rw [e x, h, ← e y]

theorem max_105 (f g : Fin 4 → Γ) (π : Fin 4 → Fin 4) (hπ : Function.Bijective π)
    (E : Γ) (h : ∀ k, max (f k) E = max (g (π k)) E) :
    max (Finset.univ.sup f) E = max (Finset.univ.sup g) E := by
  apply le_antisymm
  · refine max_le (Finset.sup_le fun k _ => ?_) (le_max_right _ _)
    calc f k ≤ max (f k) E := le_max_left _ _
      _ = max (g (π k)) E := h k
      _ ≤ _ := max_le_max (Finset.le_sup (f := g) (Finset.mem_univ _)) le_rfl
  · refine max_le (Finset.sup_le fun j _ => ?_) (le_max_right _ _)
    obtain ⟨k, rfl⟩ := hπ.2 j
    calc g (π k) ≤ max (g (π k)) E := le_max_left _ _
      _ = max (f k) E := (h k).symm
      _ ≤ _ := max_le_max (Finset.le_sup (f := f) (Finset.mem_univ _)) le_rfl

theorem log_123 {x y E c : Γ} (h : max x E = max y E) (hc : c ≠ 0) (hE : eta_100 E ≤ eta_100 c) :
    eta_100 (max x c) = eta_100 (max y c) := by
  have key : ∀ t : Γ, t ≤ E → eta_100 (max t c) = eta_100 c := fun t ht => by
    by_cases exc_101 : t = 0
    · rw [exc_101, max_eq_right zero_le]
    · rw [mul_104 exc_101 hc]
      exact max_eq_right (le_trans (fin_104 exc_101 ht) hE)
  rcases le_total x E with hx | hx
  · have hy : y ≤ E := by
      have := le_max_left y E
      rwa [← h, max_eq_right hx] at this
    rw [key x hx, key y hy]
  · rcases le_total y E with hy | hy
    · have hx' : x ≤ E := by
        have := le_max_left x E
        rwa [h, max_eq_right hy] at this
      rw [key x hx', key y hy]
    · rw [max_eq_left hx, max_eq_left hy] at h
      rw [h]

theorem tra_114 {F : Type} [Field F] (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (k : Fin 4) :
    tra_100 k a 0 ^ 8 + tra_100 k a 3 ^ 8 = tra_100 k a 1 ^ 8 + tra_100 k a 2 ^ 8 := by
  fin_cases k <;> simp [tra_100, exi_116] <;>
    first | linear_combination heq | linear_combination -heq

theorem tra_115 {F : Type} [Field F] (a : Fin 4 → F) (eva_108 : ∀ j, a j ≠ 0)
    (k j : Fin 4) : tra_100 k a j ≠ 0 := by
  fin_cases k <;> fin_cases j <;> simp [tra_100, exi_116, eva_108]

theorem cha_102 {F : Type} [Field F] (ζ : F) (c : Fin 4 → F) :
    pro_100 ζ 1 c = ![c 0, c 2, c 1, c 3] := by
  simp [pro_100]

theorem cha_104 {F : Type} [Field F] (ζ : F) (a : Fin 4 → F) (k : Fin 4) :
    tra_100 k (pro_100 ζ 1 a) = pro_100 ζ 1 (tra_100 (![0, 2, 1, 3] k) a) := by
  fin_cases k <;> funext j <;> fin_cases j <;> simp [tra_100, pro_100, exi_116]

theorem cha_103 {F : Type} [Field F] (ζ : F) (hζ : ζ ≠ 0) (a : Fin 4 → F) :
    tra_100 0 (pro_100 ζ 2 a) = pro_100 ζ 2 (tra_100 0 a) ∧
    tra_100 1 (pro_100 ζ 2 a) = ζ • pro_100 ζ⁻¹ 2 (tra_100 3 a) ∧
    tra_100 2 (pro_100 ζ 2 a) = pro_100 ζ 2 (tra_100 2 a) ∧
    tra_100 3 (pro_100 ζ 2 a) = ζ • pro_100 ζ⁻¹ 2 (tra_100 1 a) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext j <;> fin_cases j <;>
    simp [tra_100, pro_100, exi_116, hζ]

theorem fin_103 {F : Type} (c : Fin 4 → F) : ![c 0, c 1, c 2, c 3] = c := by
  funext j; fin_cases j <;> rfl

theorem cha_100 (hR : Bou_100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (ζ : F) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (eva_108 : ∀ j, c j ≠ 0) :
    max (val_173 D w δ (pro_100 ζ 1 c)) (w 2 * max (f670928 D w c) (wei_130 D w δ c) ^ 2) =
      max (val_173 D w δ c) (w 2 * max (f670928 D w c) (wei_130 D w δ c) ^ 2) := by
  rw [cha_102]
  have hnA := (tra_118 D w δ c).2.1
  unfold val_173
  rw [hnA]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, fin_103]
  by_cases h0 : w (c 0) = n746359 w c
  · rw [if_pos h0, if_pos h0, mat_111]
  · rw [if_neg h0, if_neg h0]
    by_cases h1 : w (c 1) = n746359 w c
    · rw [if_pos h1]
      by_cases h_lt_1297 : w (c 2) = n746359 w c
      · rw [if_pos h_lt_1297]
        have hb := wei_104 hR D w δ h2 hap c heq eva_108
          (lt_of_le_of_ne (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0)) h0) h1 h_lt_1297
        refine max_102 w _ _ _ _ 1 w.map_one ?_
        rw [one_mul, w.map_sub_swap]
        exact hb
      · rw [if_neg h_lt_1297]
    · rw [if_neg h1, if_pos (thi_103 w c heq h0 h1)]

theorem oct_101 (hR : Bou_100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (eva_108 : ∀ j, c j ≠ 0) (y : K)
    (hy : y ^ 8 = -1) (hx : ¬ (w (c 0) ≠ n746359 w c ∧ w (c 2) ≠ n746359 w c)) :
    max (val_173 D w δ (pro_100 (algebraMap K F y) 2 c)) (w 2 * max (f670928 D w c) (wei_130 D w δ c) ^ 2) =
      max (val_173 D w δ c) (w 2 * max (f670928 D w c) (wei_130 D w δ c) ^ 2) := by
  obtain ⟨hnA, -⟩ := non_101 hR D w δ h2 hap c eva_108 y hy
  have analytic_polynomial_condition_of_special_linear : pro_100 (algebraMap K F y) 2 c 0 = c 0 := by simp [pro_100]
  have hb2 : pro_100 (algebraMap K F y) 2 c 2 = c 2 := by simp [pro_100]
  unfold val_173
  rw [hnA, analytic_polynomial_condition_of_special_linear, hb2]
  by_cases h0 : w (c 0) = n746359 w c
  · rw [if_pos h0, if_pos h0]
    obtain ⟨u, hu, hb⟩ := wei_111 hR D w δ h2 hap c heq eva_108 y hy h0
    exact max_102 w _ _ _ _ u hu hb
  · have h_lt_1297 : w (c 2) = n746359 w c := by
      by_contra h
      exact hx ⟨h0, h⟩
    rw [if_neg h0, if_neg h0, if_pos h_lt_1297, if_pos h_lt_1297]
    obtain ⟨u, hu, hb⟩ := wei_124 hR D w δ h2 hap c heq eva_108 y hy
      (lt_of_le_of_ne (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0)) h0) h_lt_1297
    exact max_102 w _ _ _ _ u hu hb

theorem wei_132 (hR : Bou_100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (eva_108 : ∀ j, c j ≠ 0) (y y' : K)
    (hy : y ^ 8 = -1) (hy' : y' ^ 8 = -1) (hx : ¬ (w (c 0) ≠ n746359 w c ∧ w (c 2) ≠ n746359 w c)) :
    max (val_173 D w δ (algebraMap K F y' • pro_100 (algebraMap K F y) 2 c))
        (w 2 * max (f670928 D w c) (wei_130 D w δ c) ^ 2) =
      max (val_173 D w δ c) (w 2 * max (f670928 D w c) (wei_130 D w δ c) ^ 2) := by
  have hne_101 : ∀ j, pro_100 (algebraMap K F y) 2 c j ≠ 0 := by
    have hy0 : algebraMap K F y ≠ 0 := by
      intro h0
      have : y = 0 := (algebraMap K F).injective (by rw [h0, map_zero])
      rw [this] at hy
      norm_num at hy
    intro j
    fin_cases j <;> simp [pro_100, eva_108, hy0]
  have h_loc_3933 : pro_100 (algebraMap K F y) 2 c 0 ^ 8 + pro_100 (algebraMap K F y) 2 c 3 ^ 8 =
      pro_100 (algebraMap K F y) 2 c 1 ^ 8 + pro_100 (algebraMap K F y) 2 c 2 ^ 8 := by
    have h_loc_16076 : algebraMap K F y ^ 8 = -1 := by rw [← map_pow, hy, map_neg, map_one]
    have e0 : pro_100 (algebraMap K F y) 2 c 0 = c 0 := by simp [pro_100]
    have e1 : pro_100 (algebraMap K F y) 2 c 1 = algebraMap K F y * c 3 := by simp [pro_100]
    have e2 : pro_100 (algebraMap K F y) 2 c 2 = c 2 := by simp [pro_100]
    have spe_100 : pro_100 (algebraMap K F y) 2 c 3 = algebraMap K F y * c 1 := by simp [pro_100]
    rw [e0, e1, e2, spe_100]
    linear_combination heq + (c 1 ^ 8 - c 3 ^ 8) * h_loc_16076
  have hF := roo_103 D w δ h2 hap _ hne_101 y' hy' h_loc_3933
  have hle := (non_101 hR D w δ h2 hap c eva_108 y hy).2
  have hF' := max_118 hF (mul_le_mul' le_rfl (pow_le_pow_left' hle 2))
  rw [hF']
  exact oct_101 hR D w δ h2 hap c heq eva_108 y hy hx

theorem der_106 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a e : Fin 4 → F) (k : Fin 4) :
    row_100 D a e k = e (k.succAbove 0) * exi_101 D a (k.succAbove 1) (k.succAbove 2) -
      e (k.succAbove 1) * exi_101 D a (k.succAbove 0) (k.succAbove 2) +
      e (k.succAbove 2) * exi_101 D a (k.succAbove 0) (k.succAbove 1) := by
  unfold row_100 exi_101
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

theorem coe_102 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a b b' : Fin 4 → F) (φ : F) (k : Fin 4) :
    row_100 D a b k - row_100 D a b' k = row_100 D a (fun i => b i - b' i - φ * D (a i)) k := by
  rw [der_106, der_106, der_106]
  unfold exi_101
  ring

theorem coe_112 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a e : Fin 4 → F) (C : Γ)
    (he : ∀ i, w (e i) ≤ C) (k : Fin 4) :
    w (row_100 D a e k) ≤ C * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D a q.1 q.2) := by
  rw [der_106]
  have hp : ∀ i j, w (exi_101 D a i j) ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D a q.1 q.2) := fun i j =>
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D a q.1 q.2)) (Finset.mem_univ (i, j))
  have ht : ∀ i j l, w (e i * exi_101 D a j l) ≤
      C * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D a q.1 q.2) := fun i j l => by
    rw [w.map_mul]
    exact mul_le_mul' (he i) (hp j l)
  exact w.map_add_le (w.map_sub_le (ht _ _ _) (ht _ _ _)) (ht _ _ _)

theorem max_112 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (E : Γ)
    (h : w (x - y) ≤ E) : max (w x) E = max (w y) E := by
  rcases le_or_gt (w x) E with hx | hx
  · have hy : w y ≤ E := by
      have e : y = x - (x - y) := by ring
      rw [e]
      exact w.map_sub_le hx h
    rw [max_eq_right hx, max_eq_right hy]
  · have hlt : w (y - x) < w x := by
      rw [w.map_sub_swap]
      exact lt_of_le_of_lt h hx
    rw [w.map_eq_of_sub_lt hlt]

theorem max_div_eq_max (x y N : Γ) : max x y / N = max (x / N) (y / N) := by
  have hm : ∀ s t : Γ, s ≤ t → s / N ≤ t / N := fun s t h => by
    simp only [div_eq_mul_inv]
    exact mul_le_mul' h le_rfl
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (hm x y h)]
  · rw [max_eq_left h, max_eq_left (hm y x h)]

theorem eva_102 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ δ' : F → F) (a : Fin 4 → F) (φ : F) (C : Γ)
    (hC : C ≤ 1) (h4 : w 4 ≤ 1) (hnA : n746359 w a ≠ 0)
    (hφ : ∀ i, w (δ' (a i) - δ (a i) - φ * D (a i)) ≤ C * w (a i)) (k : Fin 4) :
    max (exi_136 D w δ' a k) (f670928 D w a) = max (exi_136 D w δ a k) (f670928 D w a) := by
  have he : ∀ i, w ((δ' ∘ a) i - (δ ∘ a) i - φ * D (a i)) ≤ n746359 w a := fun i => by
    refine le_trans (hφ i) ?_
    calc C * w (a i) ≤ 1 * n746359 w a :=
          mul_le_mul' hC (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i))
      _ = n746359 w a := one_mul _
  have hb : w (m768693 D δ' a k - m768693 D δ a k) ≤ f670928 D w a * n746359 w a ^ 3 := by
    have e1 : m768693 D δ' a k - m768693 D δ a k =
        4 * row_100 D a (fun i => (δ' ∘ a) i - (δ ∘ a) i - φ * D (a i)) k := by
      unfold m768693
      rw [← coe_102 D a (δ' ∘ a) (δ ∘ a) φ k]
      ring
    have e2 : f670928 D w a * n746359 w a ^ 3 =
        n746359 w a * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D a q.1 q.2) := by
      unfold f670928
      rw [show n746359 w a ^ 3 = n746359 w a ^ 2 * n746359 w a from pow_succ _ 2, ← mul_assoc,
        div_mul_cancel₀ _ (pow_ne_zero 2 hnA), mul_comm]
    rw [e1, e2, w.map_mul]
    calc w 4 * w (row_100 D a (fun i => (δ' ∘ a) i - (δ ∘ a) i - φ * D (a i)) k) ≤
          1 * (n746359 w a * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D a q.1 q.2)) :=
        mul_le_mul' h4 (coe_112 D w a _ _ he k)
      _ = _ := one_mul _
  have hc := max_112 w _ _ _ hb
  have hN : n746359 w a ^ 3 ≠ 0 := pow_ne_zero 3 hnA
  unfold exi_136
  calc max (w (m768693 D δ' a k) / n746359 w a ^ 3) (f670928 D w a) =
        max (w (m768693 D δ' a k) / n746359 w a ^ 3) (f670928 D w a * n746359 w a ^ 3 / n746359 w a ^ 3) := by
        rw [mul_div_cancel_right₀ _ hN]
    _ = max (w (m768693 D δ' a k)) (f670928 D w a * n746359 w a ^ 3) / n746359 w a ^ 3 :=
        (max_div_eq_max _ _ _).symm
    _ = max (w (m768693 D δ a k)) (f670928 D w a * n746359 w a ^ 3) / n746359 w a ^ 3 := by rw [hc]
    _ = max (w (m768693 D δ a k) / n746359 w a ^ 3) (f670928 D w a * n746359 w a ^ 3 / n746359 w a ^ 3) :=
        max_div_eq_max _ _ _
    _ = _ := by rw [mul_div_cancel_right₀ _ hN]

theorem log_128 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (hs : Com_101 D a) (d : S.Dir) :
    eta_100 (max (f670928 D (S.w d) a) (wei_130 D (S.w d) (S.δ d) a)) =
      eta_100 (max (f670928 D S.wei_121 a) (wei_130 D S.wei_121 S.δ0 a)) := by
  have hw : ∀ g, con_103 (S.w d g) (S.wei_121 g) := fun g => dir_106 S d g
  have s1 := (invariant_congruent_up_to_unit D hw a).max (reciprocal_value_congr D hw (S.δ d) a)
  rw [s1.2]
  congr 1
  obtain ⟨φ, hφ⟩ := S.compat d
  have h2 : S.wei_121 2 < 1 := S.small
  have h4 : S.wei_121 4 ≤ 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, S.wei_121.map_mul]
    exact mul_le_one' h2.le h2.le
  have hnA : n746359 S.wei_121 a ≠ 0 := by
    intro h
    have h0 : S.wei_121 (a 0) ≤ n746359 S.wei_121 a :=
      Finset.le_sup (f := fun i => S.wei_121 (a i)) (Finset.mem_univ 0)
    rw [h] at h0
    exact hs.ne 0 ((map_eq_zero _).mp (le_antisymm h0 zero_le))
  have key : ∀ k, max (exi_136 D S.wei_121 (S.δ d) a k) (f670928 D S.wei_121 a) =
      max (exi_136 D S.wei_121 S.δ0 a k) (f670928 D S.wei_121 a) := fun k =>
    eva_102 D S.wei_121 S.δ0 (S.δ d) a φ _ S.small.le h4 hnA (fun i => hφ (a i)) k
  unfold wei_130
  rw [max_comm, max_comm (f670928 D S.wei_121 a)]
  exact max_105 _ _ id Function.bijective_id _ key

theorem cor_108 (hR : Bou_100) (hC : Choice) (hT : pol_101) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a)
    (hB : derivation_scalar_integrality S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ¬ ∃ q, measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q))
    (m0 : ∀ q, ¬ e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1) (i : Fin 3) (hi : i ≠ 0) (s : Bool)
    (hq : measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (i, s)))
    (nd : ¬ Wro_100 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (i, s))) :
    eta_100 (max (dis_105 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (i, false))) (S.wei_121 2 * X)) =
      eta_100 (max (dis_105 D (S.w d) (S.δ d) a) (S.wei_121 2 * X)) := by
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_loc_17252 : S.w d 2 < 1 := by rw [dir_112 S d]; exact S.small
  have h_loc_23512 := S.ap d
  have heq := hs.eq
  have eva_108 := hs.ne
  have h_loc_8439 : algebraMap K F z ≠ 0 := by
    intro h
    rw [h] at hζ
    norm_num at hζ
  have hG : ∀ k, S.w d 2 * max (f670928 D (S.w d) (tra_100 k a)) (wei_130 D (S.w d) (S.δ d) (tra_100 k a)) ^ 2
      = S.w d 2 * max (f670928 D (S.w d) a) (wei_130 D (S.w d) (S.δ d) a) ^ 2 := fun k => by
    obtain ⟨-, e1, e2⟩ := (tra_118 D (S.w d) (S.δ d) a).1 k
    rw [e1, e2]
  have hch : exi_103 a (algebraMap K F z) (i, false) = pro_100 (algebraMap K F z) i a := by
    simp [exi_103, max_101]
  have key : max (dis_105 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (i, false)))
      (S.w d 2 * max (f670928 D (S.w d) a) (wei_130 D (S.w d) (S.δ d) a) ^ 2) =
      max (dis_105 D (S.w d) (S.δ d) a)
      (S.w d 2 * max (f670928 D (S.w d) a) (wei_130 D (S.w d) (S.δ d) a) ^ 2) := by
    unfold dis_105
    rw [hch]
    have hi' : i = 1 ∨ i = 2 := by fin_cases i <;> simp_all
    rcases hi' with rfl | rfl
    · refine max_105 _ _ ![0, 2, 1, 3] (by decide) _ fun k => ?_
      show max (val_173 D (S.w d) (S.δ d) (tra_100 k (pro_100 (algebraMap K F z) 1 a))) _ =
        max (val_173 D (S.w d) (S.δ d) (tra_100 (![0, 2, 1, 3] k) a)) _
      rw [cha_104, ← hG (![0, 2, 1, 3] k)]
      exact cha_100 hR D _ _ h_loc_17252 h_loc_23512 _ _ (tra_114 a heq _)
        (tra_115 a eva_108 _)
    · have hx : ∀ k, ¬ (S.w d (tra_100 k a 0) ≠ n746359 (S.w d) (tra_100 k a) ∧
          S.w d (tra_100 k a 2) ≠ n746359 (S.w d) (tra_100 k a)) := fun k => by
        rw [((tra_118 D (S.w d) (S.δ d) a).1 k).1]
        exact reg_102 (S.w d) (S.δ d) a _ hζ hs s hq k
      obtain ⟨com_109, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := cha_103 _ h_loc_8439 a
      have hzi : (algebraMap K F z)⁻¹ = algebraMap K F z⁻¹ := (map_inv₀ _ _).symm
      have h_loc_668 : z⁻¹ ^ 8 = -1 := by rw [inv_pow, hz]; norm_num
      have prime_bound_of_valuation_reduction := fun k => tra_114 a heq k
      have local_test_mul_left := fun k => tra_115 a eva_108 k
      refine max_105 _ _ ![0, 3, 2, 1] (by decide) _ fun k => ?_
      fin_cases k
      · show max (val_173 D (S.w d) (S.δ d) (tra_100 0 (pro_100 (algebraMap K F z) 2 a))) _ =
          max (val_173 D (S.w d) (S.δ d) (tra_100 0 a)) _
        rw [com_109, ← hG 0]
        exact oct_101 hR D _ _ h_loc_17252 h_loc_23512 _ (prime_bound_of_valuation_reduction 0) (local_test_mul_left 0) z hz (hx 0)
      · show max (val_173 D (S.w d) (S.δ d) (tra_100 1 (pro_100 (algebraMap K F z) 2 a))) _ =
          max (val_173 D (S.w d) (S.δ d) (tra_100 3 a)) _
        rw [shifted_commutator_sandwich_eq_zero, hzi, ← hG 3]
        exact wei_132 hR D _ _ h_loc_17252 h_loc_23512 _ (prime_bound_of_valuation_reduction 3) (local_test_mul_left 3) z⁻¹ z h_loc_668 hz (hx 3)
      · show max (val_173 D (S.w d) (S.δ d) (tra_100 2 (pro_100 (algebraMap K F z) 2 a))) _ =
          max (val_173 D (S.w d) (S.δ d) (tra_100 2 a)) _
        rw [mul_106, ← hG 2]
        exact oct_101 hR D _ _ h_loc_17252 h_loc_23512 _ (prime_bound_of_valuation_reduction 2) (local_test_mul_left 2) z hz (hx 2)
      · show max (val_173 D (S.w d) (S.δ d) (tra_100 3 (pro_100 (algebraMap K F z) 2 a))) _ =
          max (val_173 D (S.w d) (S.δ d) (tra_100 1 a)) _
        rw [ad_mul_vec_eq_inclusion_mul_ad_mul_projection, hzi, ← hG 1]
        exact wei_132 hR D _ _ h_loc_17252 h_loc_23512 _ (prime_bound_of_valuation_reduction 1) (local_test_mul_left 1) z⁻¹ z h_loc_668 hz (hx 1)
  have h_le_6587 : S.wei_121 2 ≠ 0 := (S.wei_121.ne_zero_iff).mpr two_ne_zero
  have hc : S.wei_121 2 * X ≠ 0 := mul_ne_zero h_le_6587 hB.1
  refine log_123 key hc ?_
  have first_period_eq : max (f670928 D S.wei_121 a) (wei_130 D S.wei_121 S.δ0 a) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (fib_103 S.wei_121 a hs)) (le_max_left _ _))
  have h_loc_14898 : max (f670928 D (S.w d) a) (wei_130 D (S.w d) (S.δ d) a) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (fib_103 (S.w d) a hs)) (le_max_left _ _))
  have x0 : valuation_parameter_1 D S.wei_121 S.δ0 a (algebraMap K F z) =
      max (f670928 D S.wei_121 a) (wei_130 D S.wei_121 S.δ0 a) ^ 4 := by
    unfold valuation_parameter_1
    rw [dif_neg h0, dif_neg (fun h => m0 h.choose h.choose_spec)]
  have h_le_5888 : max (f670928 D S.wei_121 a) (wei_130 D S.wei_121 S.δ0 a) ^ 2 ≤ X := by
    by_contra hlt
    push_neg at hlt
    have h4 := hB.2.2.1
    rw [x0] at h4
    have := pow_lt_pow_left₀ hlt zero_le (by norm_num : (2 : ℕ) ≠ 0)
    rw [← pow_mul] at this
    exact absurd h4 (not_le.mpr this)
  have hlo_135 : ∀ t : Γ, t ≠ 0 → eta_100 (t ^ 2) = 2 * eta_100 t := fun t ht => by
    rw [pow_two, val_131 ht ht]; ring
  rw [dir_112 S d, val_131 h_le_6587 (pow_ne_zero 2 h_loc_14898), val_131 h_le_6587 hB.1, hlo_135 _ h_loc_14898,
    log_128 S a hs d, ← hlo_135 _ first_period_eq]
  linarith [fin_104 (pow_ne_zero 2 first_period_eq) h_le_5888]

theorem cor_105 (hR : Bou_100) (hC : Choice) (hT : pol_101) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationData 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a)
    (hB : derivation_scalar_integrality S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ¬ ∃ q, measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q))
    (hd : ∃ q, measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q)) :
    eta_100 (max (zpow_mul_mem_padic_int_iff D (S.w d) (S.δ d) a (algebraMap K F z)) (S.wei_121 2 * X)) =
      eta_100 (max (zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z)) (S.wei_121 2 * X)) := by
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_loc_17252 : S.w d 2 < 1 := by rw [dir_112 S d]; exact S.small
  have h_loc_18780 := hC K F D (S.w d) (S.δ d) a (algebraMap K F z) h_loc_17252 (S.ap d) hζ hs
  obtain ⟨⟨i, s⟩, hq⟩ := hd
  have lie_derivation_defects := ((h_loc_18780 (i, s)).2 hq).2.1
  have analytic_polynomial_condition_of_special_linear := twi_102 a hζ hs.ne (i, s) 0
  have hem := pai_103 S.wei_121 _ analytic_polynomial_condition_of_special_linear
  by_cases M0 : ∃ q, e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1
  · have paired_splitting_comparison : (i, s) = M0.choose := twi_125 S a hζ hs d _ _ M0.choose_spec hq
    have hc : e721402 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) < 1 := paired_splitting_comparison ▸ M0.choose_spec
    have x0 : valuation_parameter_1 D S.wei_121 S.δ0 a (algebraMap K F z) =
        max (exists_factorial_unit_bound D S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) * f670928 D S.wei_121 a)
          (exi_136 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (i, s)) 2 ^ 2) ^ 2 := by
      unfold valuation_parameter_1; rw [dif_neg h0, dif_pos M0, ← paired_splitting_comparison]
    have nR : ¬ measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (i, s)) := fun r => h0 ⟨_, r⟩
    unfold measure_regular_on at nR
    rw [if_pos hc, fib_102 D S.wei_121 a hζ hD] at nR
    have hei_109 : (e721402 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) * f670928 D S.wei_121 a) ^ 4 ≤
        valuation_parameter_1 D S.wei_121 S.δ0 a (algebraMap K F z) := by
      rw [x0]
      by_cases hp : exists_factorial_unit_bound D S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) <
          e721402 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) * f670928 D S.wei_121 a
      · have hm := not_lt.mp (fun h => nR ⟨hp, h⟩)
        calc (e721402 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) * f670928 D S.wei_121 a) ^ 4
            = ((e721402 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) * f670928 D S.wei_121 a) ^ 2) ^ 2 := by
              simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ ≤ (exi_136 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (i, s)) 2 ^ 2) ^ 2 :=
            pow_le_pow_left' (pow_le_pow_left' hm 2) 2
          _ ≤ _ := pow_le_pow_left' (le_max_right _ _) 2
      · have hp' := not_lt.mp hp
        calc (e721402 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) * f670928 D S.wei_121 a) ^ 4
            = e721402 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) ^ 2 *
              (e721402 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) * f670928 D S.wei_121 a * f670928 D S.wei_121 a) ^ 2 := by
              simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ ≤ (e721402 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) * f670928 D S.wei_121 a * f670928 D S.wei_121 a) ^ 2 :=
            mul_le_of_le_one_left' (pow_le_one' hem 2)
          _ ≤ (exists_factorial_unit_bound D S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) * f670928 D S.wei_121 a) ^ 2 :=
            pow_le_pow_left' (mul_le_mul' hp' le_rfl) 2
          _ ≤ _ := pow_le_pow_left' (le_max_left _ _) 2
    have nd := gen_108 hC hT S a z X hz hs d (i, s) hq hei_109
    have e0 : zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z) =
        dis_105 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (i, s)) := by
      unfold zpow_mul_mem_padic_int_iff; rw [dif_neg h0, dif_pos M0, ← paired_splitting_comparison]
    rw [lie_derivation_defects, val_104, if_neg nd, e0]
    exact dir_124 hR hC hT S a z X hz hs hB d (i, s) (Or.inr ⟨h0, Or.inl hc⟩)
      (fun q r _ => h0 ⟨q, r⟩)
  · have x0 : valuation_parameter_1 D S.wei_121 S.δ0 a (algebraMap K F z) =
        max (f670928 D S.wei_121 a) (wei_130 D S.wei_121 S.δ0 a) ^ 4 := by
      unfold valuation_parameter_1; rw [dif_neg h0, dif_neg M0]
    have hei_109 : (e721402 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) * f670928 D S.wei_121 a) ^ 4 ≤
        valuation_parameter_1 D S.wei_121 S.δ0 a (algebraMap K F z) := by
      rw [x0]
      calc (e721402 S.wei_121 (exi_103 a (algebraMap K F z) (i, s)) * f670928 D S.wei_121 a) ^ 4 ≤ f670928 D S.wei_121 a ^ 4 :=
            pow_le_pow_left' (mul_le_of_le_one_left' hem) 4
        _ ≤ _ := pow_le_pow_left' (le_max_left _ _) 4
    have nd := gen_108 hC hT S a z X hz hs d (i, s) hq hei_109
    have e0 : zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z) = dis_105 D S.wei_121 S.δ0 a := by
      unfold zpow_mul_mem_padic_int_iff; rw [dif_neg h0, dif_neg M0]
    have B := dir_124 hR hC hT S a z X hz hs hB d (0, false)
      (Or.inr ⟨h0, Or.inr ⟨rfl, fun q h => M0 ⟨q, h⟩⟩⟩) (fun q r _ => h0 ⟨q, r⟩)
    rw [twi_106] at B
    rw [lie_derivation_defects, val_104, if_neg nd, e0, dis_107 D (S.w d) (S.δ d) a _ i s, ← B]
    by_cases hi : i = 0
    · subst hi; rw [twi_106]
    · exact cor_108 hR hC hT S a z X hz hs hB d h0 (fun q h => M0 ⟨q, h⟩) i hi s hq nd

theorem sup_fin_four_eq_max (f : Fin 4 → Γ) :
    Finset.univ.sup f = max (f 0) (max (f 1) (max (f 2) (f 3))) := by
  simp [Fin.univ_succ, Finset.sup_insert]

theorem qua_104 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    n746359 w ![c 0, c 2, c 1, c 3] = n746359 w c := by
  simp only [n746359, sup_fin_four_eq_max]
  simp
  rw [max_left_comm (w (c 2))]

theorem qua_100 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) (k : Fin 4) :
    n746359 w (tra_100 k c) = n746359 w c := by
  fin_cases k <;> simp [tra_100, exi_116, n746359, sup_fin_four_eq_max] <;> ac_rfl

theorem swa_102 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : gro_100 D δ ![c 0, c 2, c 1, c 3] = gro_100 D δ c := by
  simp only [gro_100, m768693, row_100, exi_101, Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem inv_104 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (h : w (c 1) = n746359 w c ↔ w (c 2) ≠ n746359 w c) :
    val_173 D w δ ![c 0, c 2, c 1, c 3] = val_173 D w δ c := by
  have hs : (![(![c 0, c 2, c 1, c 3] : Fin 4 → F) 0, (![c 0, c 2, c 1, c 3] : Fin 4 → F) 2,
      (![c 0, c 2, c 1, c 3] : Fin 4 → F) 1,
      (![c 0, c 2, c 1, c 3] : Fin 4 → F) 3] : Fin 4 → F) = c := by
    funext i; fin_cases i <;> rfl
  unfold val_173
  have x0 : (![c 0, c 2, c 1, c 3] : Fin 4 → F) 0 = c 0 := rfl
  have deformed_anticommutator : (![c 0, c 2, c 1, c 3] : Fin 4 → F) 2 = c 1 := rfl
  rw [hs, qua_104, swa_102, x0, deformed_anticommutator]
  by_cases h0 : w (c 0) = n746359 w c
  · simp only [h0, ite_true]
  · by_cases h1 : w (c 1) = n746359 w c
    · have h2 := h.mp h1
      simp only [h0, h1, h2, ite_false, ite_true]
    · have h2 : w (c 2) = n746359 w c := by
        by_contra h2; exact h1 (h.mpr h2)
      simp only [h0, h1, h2, ite_false, ite_true]

theorem com_118 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)
    (h12 : w (a 1) = n746359 w a ↔ w (a 2) ≠ n746359 w a)
    (h_loc_5483 : w (a 0) = n746359 w a ↔ w (a 3) ≠ n746359 w a) :
    dis_105 D w δ ![a 0, a 2, a 1, a 3] = dis_105 D w δ a := by
  have ope_100 : ∀ k k' : Fin 4, tra_100 k ![a 0, a 2, a 1, a 3] = tra_100 k' a →
      val_173 D w δ (tra_100 k ![a 0, a 2, a 1, a 3]) = val_173 D w δ (tra_100 k' a) := by
    intro k k' e; rw [e]
  have e0 : tra_100 0 ![a 0, a 2, a 1, a 3] = ![(tra_100 0 a) 0, (tra_100 0 a) 2, (tra_100 0 a) 1,
      (tra_100 0 a) 3] := by funext i; fin_cases i <;> rfl
  have e1 : tra_100 1 ![a 0, a 2, a 1, a 3] = ![(tra_100 2 a) 0, (tra_100 2 a) 2, (tra_100 2 a) 1,
      (tra_100 2 a) 3] := by funext i; fin_cases i <;> rfl
  have e2 : tra_100 2 ![a 0, a 2, a 1, a 3] = ![(tra_100 1 a) 0, (tra_100 1 a) 2, (tra_100 1 a) 1,
      (tra_100 1 a) 3] := by funext i; fin_cases i <;> rfl
  have spe_100 : tra_100 3 ![a 0, a 2, a 1, a 3] = ![(tra_100 3 a) 0, (tra_100 3 a) 2, (tra_100 3 a) 1,
      (tra_100 3 a) 3] := by funext i; fin_cases i <;> rfl
  have g : ∀ k : Fin 4,
      (w (tra_100 k a 1) = n746359 w (tra_100 k a) ↔ w (tra_100 k a 2) ≠ n746359 w (tra_100 k a)) := by
    intro k
    rw [qua_100]
    fin_cases k <;> simp only [tra_100, exi_116] <;> simp only [Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
    · exact h12
    · exact h_loc_5483
    · constructor
      · intro e e'; exact (h_loc_5483.mp e') e
      · intro e; by_contra e'; exact e (h_loc_5483.mpr e')
    · constructor
      · intro e e'; exact (h12.mp e') e
      · intro e; by_contra e'; exact e (h12.mpr e')
  unfold dis_105
  rw [sup_fin_four_eq_max, sup_fin_four_eq_max, e0, e1, e2, spe_100, inv_104 D w δ _ (g 0),
    inv_104 D w δ _ (g 2), inv_104 D w δ _ (g 1),
    inv_104 D w δ _ (g 3)]
  rw [max_left_comm (val_173 D w δ (tra_100 2 a))]

theorem exi_134 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (k : Fin 4) (hk : w (a k) = n746359 w a) :
    ∃ j, j ≠ k ∧ w (a j) = n746359 w a := by
  by_contra hc
  push Not at hc
  have lt : ∀ j, j ≠ k → w (a j ^ 8) < n746359 w a ^ 8 := fun j hj => by
    rw [map_pow]
    exact pow_lt_pow_left₀ (lt_of_le_of_ne (Finset.le_sup (f := fun i => w (a i))
      (Finset.mem_univ j)) (hc j hj)) zero_le (by norm_num)
  have top : w (a k ^ 8) = n746359 w a ^ 8 := by rw [map_pow, hk]
  have key : ∀ x y t : F, w x < n746359 w a ^ 8 → w y < n746359 w a ^ 8 → w t < n746359 w a ^ 8 →
      w (x + y - t) < n746359 w a ^ 8 := fun x y t hx hy ht =>
    (w.map_sub _ _).trans_lt (max_lt ((w.map_add _ _).trans_lt (max_lt hx hy)) ht)
  have h_loc_22385 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  rcases h_loc_22385 with rfl | rfl | rfl | rfl
  · have e : a 0 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 3 ^ 8 := by linear_combination heq
    have := key _ _ _ (lt 1 (by decide)) (lt 2 (by decide)) (lt 3 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this
  · have e : a 1 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 2 ^ 8 := by linear_combination -heq
    have := key _ _ _ (lt 0 (by decide)) (lt 3 (by decide)) (lt 2 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this
  · have e : a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 1 ^ 8 := by linear_combination -heq
    have := key _ _ _ (lt 0 (by decide)) (lt 3 (by decide)) (lt 1 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this
  · have e : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8 := by linear_combination heq
    have := key _ _ _ (lt 1 (by decide)) (lt 2 (by decide)) (lt 0 (by decide))
    rw [← e, top] at this
    exact lt_irrefl _ this

theorem bot_102 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (k l : Fin 4) (exists_compatible_local_transform : k ≠ l)
    (hs : ∀ m, m ≠ k → m ≠ l → w (a m) < n746359 w a) :
    w (a k) = n746359 w a ∧ w (a l) = n746359 w a := by
  obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (a i))
  have ht' : w (a t) = n746359 w a := ht.symm
  obtain ⟨t', htt', ht''⟩ := exi_134 w a heq t ht'
  have mem : ∀ m, w (a m) = n746359 w a → m = k ∨ m = l := fun m hm => by
    by_contra hc
    push Not at hc
    exact (hs m hc.1 hc.2).ne hm
  rcases mem t ht' with rfl | rfl <;> rcases mem t' ht'' with rfl | rfl
  · exact absurd rfl htt'
  · exact ⟨ht', ht''⟩
  · exact ⟨ht'', ht'⟩
  · exact absurd rfl htt'

theorem fir_100 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (hb : b 0 ≠ 0)
    (h : e721402 w b < 1) : w (b 0) < n746359 w b ∧ w (b 1) < n746359 w b := by
  have h0 : 0 < n746359 w b := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hb))
    (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))
  rw [e721402, div_lt_one₀ h0] at h
  exact max_lt_iff.mp h

theorem dis_102 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hs : Com_101 D a) (s : Bool)
    (hq : e721402 w (exi_103 a ζ (1, s)) < 1) :
    dis_105 D w δ (exi_103 a ζ (1, false)) = dis_105 D w δ a := by
  have hc : exi_103 a ζ (1, false) = ![a 0, a 2, a 1, a 3] := rfl
  rw [hc]
  have heq := hs.eq
  cases s
  · rw [hc] at hq
    obtain ⟨p0, p2⟩ := fir_100 w ![a 0, a 2, a 1, a 3] (hs.ne 0) hq
    rw [qua_104] at p0 p2
    have h_lt_1216 : w (a 0) < n746359 w a := p0
    have p2' : w (a 2) < n746359 w a := p2
    obtain ⟨evr_100, def_100⟩ := bot_102 w a heq 1 3 (by decide) (fun m h1 h3 => by
      fin_cases m
      · exact h_lt_1216
      · exact absurd rfl h1
      · exact p2'
      · exact absurd rfl h3)
    exact com_118 D w δ a ⟨fun _ => p2'.ne, fun _ => evr_100⟩
      ⟨fun e => absurd e h_lt_1216.ne, fun e => absurd def_100 e⟩
  · have hc' : exi_103 a ζ (1, true) = exi_116 ![a 0, a 2, a 1, a 3] := rfl
    rw [hc'] at hq
    have hn : n746359 w (exi_116 ![a 0, a 2, a 1, a 3]) = n746359 w a := by
      rw [show exi_116 ![a 0, a 2, a 1, a 3] = tra_100 2 ![a 0, a 2, a 1, a 3] from rfl,
        qua_100, qua_104]
    obtain ⟨p1, projection_eq_of_bracket_eq_zero⟩ := fir_100 w (exi_116 ![a 0, a 2, a 1, a 3]) (hs.ne 1) hq
    rw [hn] at p1 projection_eq_of_bracket_eq_zero
    have p1' : w (a 1) < n746359 w a := p1
    have h_loc_4351 : w (a 3) < n746359 w a := projection_eq_of_bracket_eq_zero
    obtain ⟨exi_122, blm_100⟩ := bot_102 w a heq 0 2 (by decide) (fun m h0 h2 => by
      fin_cases m
      · exact absurd rfl h0
      · exact p1'
      · exact absurd rfl h2
      · exact h_loc_4351)
    exact com_118 D w δ a ⟨fun e => absurd e p1'.ne, fun e => absurd blm_100 e⟩
      ⟨fun _ => h_loc_4351.ne, fun _ => exi_122⟩

theorem ratio_coordinate_sup_max_eq (u v : Fin 4 → Γ) (c : Γ) (hc : c ≠ 0)
    (h : ∀ k, eta_100 (max (u k) c) = eta_100 (max (v k) c)) :
    eta_100 (max (Finset.univ.sup u) c) = eta_100 (max (Finset.univ.sup v) c) := by
  have ne : ∀ x : Γ, max x c ≠ 0 := fun x e => hc (max_100.mp e).2
  have f : ∀ x y : Γ, eta_100 (max (max x y) c) = max (eta_100 (max x c)) (eta_100 (max y c)) := fun x y => by
    rw [← mul_104 (ne x) (ne y), max_max_max_comm, max_self]
  rw [sup_fin_four_eq_max, sup_fin_four_eq_max, f, f, f, f, f, f, h 0, h 1, h 2, h 3]

theorem val_124 {F : Type} [Field F] (w : Valuation F Γ) (n : ℕ) :
    w (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ]; exact w.map_add_le ih (le_of_eq w.map_one)

theorem val_133 {F : Type} [Field F] (w : Valuation F Γ) {ζ : F} (hζ : w ζ = 1)
    (c k : ℕ) : w ((c : F) * ζ ^ k) ≤ 1 := by
  rw [w.map_mul, w.map_pow, hζ, one_pow, mul_one]
  exact val_124 w c

theorem val_159 {F : Type} [Field F] (w : Valuation F Γ) {ζ : F} (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← w.map_pow, hζ, w.map_neg, w.map_one]
  exact (pow_eq_one_iff_of_nonneg zero_le (by norm_num)).mp h

theorem roo_106 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {ζ : F}
    (hζ : ζ ^ 8 = -1) : w (ζ - 1) < 1 := by
  have hw := val_159 w hζ
  have e : (ζ - 1) ^ 8 = 2 * (((14 : ℕ) : F) * ζ ^ 6 + ((35 : ℕ) : F) * ζ ^ 4 +
      ((14 : ℕ) : F) * ζ ^ 2 - (((4 : ℕ) : F) * ζ ^ 7 + ((28 : ℕ) : F) * ζ ^ 5 +
      ((28 : ℕ) : F) * ζ ^ 3 + ((4 : ℕ) : F) * ζ ^ 1)) := by
    push_cast; linear_combination hζ
  have hy : w (((14 : ℕ) : F) * ζ ^ 6 + ((35 : ℕ) : F) * ζ ^ 4 +
      ((14 : ℕ) : F) * ζ ^ 2 - (((4 : ℕ) : F) * ζ ^ 7 + ((28 : ℕ) : F) * ζ ^ 5 +
      ((28 : ℕ) : F) * ζ ^ 3 + ((4 : ℕ) : F) * ζ ^ 1)) ≤ 1 := by
    have t := val_133 w hw
    exact w.map_sub_le (w.map_add_le (w.map_add_le (t _ _) (t _ _)) (t _ _))
      (w.map_add_le (w.map_add_le (w.map_add_le (t _ _) (t _ _)) (t _ _)) (t _ _))
  have h_loc_9582 : w (ζ - 1) ^ 8 < 1 := by
    rw [← w.map_pow, e, w.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hy) h2
  exact (pow_lt_one_iff_of_nonneg zero_le (by norm_num)).mp h_loc_9582

theorem wei_119 (hR : Bou_100) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : WeightedFiberEstimate 2 w δ) (ζ : F)
    (hζ : ζ ^ 8 = -1) : w (4 * δ ζ - ζ ^ 5) ≤ w 2 := by
  have hw := val_159 w hζ
  have hrel := (hR K F w δ h2 hA).2 ζ (roo_106 w h2 hζ)
  have h_loc_9582 : ζ ^ 8 - 1 = -2 := by rw [hζ]; norm_num
  rw [h_loc_9582] at hrel
  have h21 : w 2 ≤ 1 := h2.le
  have hr1 : w (2 * (ζ ^ 2 - 1)) ≤ w 2 := by
    rw [w.map_mul]
    refine mul_le_of_le_one_right' (w.map_sub_le ?_ (le_of_eq w.map_one))
    rw [w.map_pow, hw, one_pow]
  have rea_104 : w 4 ≤ w 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, w.map_mul]
    exact mul_le_of_le_one_right' h21
  have hE : w (δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) ≤ w 2 := by
    refine le_trans hrel (max_le hr1 (max_le rea_104 ?_))
    rw [w.map_neg]
  have h0 : δ 0 = 0 := by
    have := hA.add 0 0
    rw [add_zero, map_zero, max_self, mul_zero, le_zero_iff, Valuation.zero_iff, sub_self,
      zero_sub, neg_eq_zero] at this
    exact this
  have hp := hA.prime
  have log_height_add_le_of_finrank_le := hA.add 2 (-2)
  simp only [Nat.cast_ofNat] at hp log_height_add_le_of_finrank_le
  rw [add_neg_cancel, h0, w.map_neg, max_self] at log_height_add_le_of_finrank_le
  have he : w (δ (-2) + 2) ≤ w 2 * w 2 := by
    have : δ (-2) + 2 = -(0 - δ 2 - δ (-2)) - (δ 2 - 2) := by ring
    rw [this]
    exact w.map_sub_le (by rw [w.map_neg]; exact log_height_add_le_of_finrank_le) hp
  have h_loc_9568 : w (2 : F) ≠ 0 := by
    rw [Valuation.ne_zero_iff, ← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).mpr two_ne_zero
  have intertwine_transformed_operator : w ((δ (-2) + 2) / 2) ≤ w 2 := by
    rw [map_div₀]
    calc w (δ (-2) + 2) / w 2 ≤ w 2 * w 2 / w 2 := by
          rw [div_eq_mul_inv, div_eq_mul_inv]; gcongr
      _ = w 2 := by rw [mul_div_assoc, div_self h_loc_9568, mul_one]
  have h_loc_7101 : (2 : F) ≠ 0 := fun e => h_loc_9568 (by rw [e, map_zero])
  have key : 4 * δ ζ - ζ ^ 5 = ζ * ((δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) -
      (δ (-2) + 2) / 2) := by
    linear_combination (4 * δ ζ) * hζ + ζ * inv_mul_cancel₀ h_loc_7101
  rw [key, w.map_mul, hw, one_mul]
  exact w.map_sub_le hE intertwine_transformed_operator

theorem log_101 {x : Γ} (hx : x ≠ 0) (n : ℕ) : eta_100 (x ^ n) = n * eta_100 x := by
  induction n with
  | zero =>
    rw [pow_zero, ← WithZero.coe_one, real_coordinate_coe_2]
    simp
  | succ n ih =>
    rw [pow_succ, val_131 (pow_ne_zero n hx) hx, ih]
    push_cast
    ring

theorem sca_102 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1)
    (hs : Com_101 D a) (hB : derivation_scalar_integrality S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ¬ ∃ q, measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q))
    (m0 : ∀ q, ¬ e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1) :
    max (f670928 D (S.w d) a) (wei_130 D (S.w d) (S.δ d) a) ≠ 0 ∧
      2 * eta_100 (max (f670928 D (S.w d) a) (wei_130 D (S.w d) (S.δ d) a)) ≤ eta_100 X := by
  have hw : ∀ g, con_103 (S.w d g) (S.wei_121 g) := dir_106 S d
  have hnA : n746359 S.wei_121 a ≠ 0 := by
    intro e
    have h := Finset.le_sup (f := fun i => S.wei_121 (a i)) (Finset.mem_univ 0)
    have h' : S.wei_121 (a 0) ≤ n746359 S.wei_121 a := h
    rw [e] at h'
    exact (Valuation.ne_zero_iff _).mpr (hs.ne 0) (le_antisymm h' zero_le)
  have hep : f670928 D S.wei_121 a ≠ 0 := by
    unfold f670928
    refine div_ne_zero ?_ (pow_ne_zero 2 hnA)
    intro e
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.wei_121 (exi_101 D a q.1 q.2))
      (Finset.mem_univ ((0 : Fin 4), (1 : Fin 4)))
    rw [e] at h
    exact (Valuation.ne_zero_iff _).mpr (hs.mat_109 0 1 (by decide)) (le_antisymm h zero_le)
  have h_loc_9582 : S.wei_121 8 ≤ 1 := by
    have h2 : S.wei_121 2 < 1 := by simpa using S.small
    rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]
    exact pow_le_one₀ zero_le h2.le
  have hmn : ∀ k, exi_136 D S.wei_121 (S.δ d) a k ≤ max (f670928 D S.wei_121 a) (wei_130 D S.wei_121 S.δ0 a) := by
    intro k
    have hH := dir_137 S d a k
    have h1 : S.wei_121 (m768693 D (S.δ d) a k) ≤
        max (f670928 D S.wei_121 a) (wei_130 D S.wei_121 S.δ0 a) * n746359 S.wei_121 a ^ 3 := by
      have e : m768693 D (S.δ d) a k = (m768693 D (S.δ d) a k - m768693 D S.δ0 a k) + m768693 D S.δ0 a k := by ring
      rw [e]
      refine (S.wei_121.map_add _ _).trans (max_le ?_ ?_)
      · refine hH.trans ?_
        rw [← mul_assoc]
        refine mul_le_mul_left ?_ _
        calc S.wei_121 8 * f670928 D S.wei_121 a ≤ 1 * f670928 D S.wei_121 a := mul_le_mul_left h_loc_9582 _
          _ = f670928 D S.wei_121 a := one_mul _
          _ ≤ max (f670928 D S.wei_121 a) (wei_130 D S.wei_121 S.δ0 a) := le_max_left _ _
      · have h3 : S.wei_121 (m768693 D S.δ0 a k) = exi_136 D S.wei_121 S.δ0 a k * n746359 S.wei_121 a ^ 3 := by
          rw [exi_136, div_mul_cancel₀ _ (pow_ne_zero 3 hnA)]
        rw [h3]
        refine mul_le_mul_left ?_ _
        exact (Finset.le_sup (f := exi_136 D S.wei_121 S.δ0 a) (Finset.mem_univ k)).trans
          (le_max_right _ _)
    rw [exi_136, div_eq_mul_inv]
    calc S.wei_121 (m768693 D (S.δ d) a k) * (n746359 S.wei_121 a ^ 3)⁻¹ ≤
        max (f670928 D S.wei_121 a) (wei_130 D S.wei_121 S.δ0 a) * n746359 S.wei_121 a ^ 3 * (n746359 S.wei_121 a ^ 3)⁻¹ :=
          mul_le_mul_left h1 _
      _ = max (f670928 D S.wei_121 a) (wei_130 D S.wei_121 S.δ0 a) :=
          mul_inv_cancel_right₀ (pow_ne_zero 3 hnA) _
  have hjm : wei_130 D S.wei_121 (S.δ d) a ≤ max (f670928 D S.wei_121 a) (wei_130 D S.wei_121 S.δ0 a) :=
    Finset.sup_le fun k _ => hmn k
  have h_loc_20622 : con_103 (max (f670928 D (S.w d) a) (wei_130 D (S.w d) (S.δ d) a))
      (max (f670928 D S.wei_121 a) (wei_130 D S.wei_121 (S.δ d) a)) :=
    (invariant_congruent_up_to_unit D hw a).max (reciprocal_value_congr D hw (S.δ d) a)
  have hM' : max (f670928 D S.wei_121 a) (wei_130 D S.wei_121 (S.δ d) a) ≠ 0 := fun e => hep (max_100.mp e).1
  have hle : max (f670928 D S.wei_121 a) (wei_130 D S.wei_121 (S.δ d) a) ≤ max (f670928 D S.wei_121 a) (wei_130 D S.wei_121 S.δ0 a) :=
    max_le (le_max_left _ _) hjm
  refine ⟨mt h_loc_20622.1.mp hM', ?_⟩
  rw [h_loc_20622.2]
  have l1 := fin_104 hM' hle
  have first_period_eq : max (f670928 D S.wei_121 a) (wei_130 D S.wei_121 S.δ0 a) ≠ 0 := fun e => hep (max_100.mp e).1
  have hx : valuation_parameter_1 D S.wei_121 S.δ0 a (algebraMap K F z) =
      max (f670928 D S.wei_121 a) (wei_130 D S.wei_121 S.δ0 a) ^ 4 := by
    rw [valuation_parameter_1, dif_neg h0, dif_neg (fun ⟨q, hq⟩ => m0 q hq)]
  have exists_square_decomposition_of_quartic := fin_104 (pow_ne_zero 4 first_period_eq) (hx ▸ hB.2.2.1)
  rw [log_101 first_period_eq, log_101 hB.1] at exists_square_decomposition_of_quartic
  push_cast at exists_square_decomposition_of_quartic
  linarith

theorem sup_102 {ι : Type*} [Fintype ι] (e : ι ≃ ι) (f : ι → Γ) :
    Finset.univ.sup (fun i => f (e i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (e i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => f (e i)) (Finset.mem_univ (e.symm i))
    simpa using h

theorem hal_101 {F : Type} (c : Fin 4 → F) : exi_116 c = fun i => c (i + 2) := by
  funext i; fin_cases i <;> rfl

theorem min_119 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (k : Fin 4) : m768693 D δ (exi_116 c) k = m768693 D δ c (k + 2) := by
  unfold m768693
  congr 1
  fin_cases k <;> simp only [row_100, Matrix.det_fin_three] <;>
    simp [exi_116, Fin.succAbove] <;> ring

theorem hal_103 {F : Type} (c : Fin 4 → F) (k : Fin 4) :
    tra_100 k (exi_116 c) = tra_100 (k + 2) c := by
  fin_cases k <;> funext i <;> fin_cases i <;> rfl

theorem dis_109 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) :
    f670928 D w (exi_116 c) = f670928 D w c ∧ wei_130 D w δ (exi_116 c) = wei_130 D w δ c ∧
      dis_105 D w δ (exi_116 c) = dis_105 D w δ c := by
  have hA : n746359 w (exi_116 c) = n746359 w c := qua_100 w c 2
  refine ⟨?_, ?_, ?_⟩
  · unfold f670928
    rw [hA, hal_101]
    exact congrArg (· / n746359 w c ^ 2) (sup_102
      ((Equiv.addRight (2 : Fin 4)).prodCongr (Equiv.addRight (2 : Fin 4)))
      (fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2)))
  · have hm : exi_136 D w δ (exi_116 c) = fun k => exi_136 D w δ c (k + 2) := by
      funext k; simp only [exi_136, hA, min_119]
    unfold wei_130
    rw [hm]
    exact sup_102 (Equiv.addRight (2 : Fin 4)) (exi_136 D w δ c)
  · unfold dis_105
    simp only [hal_103]
    exact sup_102 (Equiv.addRight (2 : Fin 4)) (fun k => val_173 D w δ (tra_100 k c))

theorem twi_120 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (ζ : F) (h_loc_8592 : D ζ = 0) (a : Fin 4 → F) :
    m768693 D δ (pro_100 ζ 2 a) 0 + ζ ^ 2 * (m768693 D δ a 0 + ζ ^ 4 * (a 3 * exi_101 D a 1 2 + a 1 * exi_101 D a 2 3))
        = -ζ * ((4 * δ ζ - ζ ^ 5) * a 3) * exi_101 D a 1 2 + -ζ * ((4 * δ ζ - ζ ^ 5) * a 1) * exi_101 D a 2 3
          + -ζ * (4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) * exi_101 D a 1 2
          + -ζ * (4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ)) * exi_101 D a 2 3 ∧
      m768693 D δ (pro_100 ζ 2 a) 1 + ζ * (m768693 D δ a 3 - ζ ^ 4 * (a 1 * exi_101 D a 0 2))
        = 1 * ((4 * δ ζ - ζ ^ 5) * a 1) * exi_101 D a 0 2
          + 1 * (4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ)) * exi_101 D a 0 2 ∧
      m768693 D δ (pro_100 ζ 2 a) 2 + ζ ^ 2 * (m768693 D δ a 2 - ζ ^ 4 * (a 1 * exi_101 D a 0 3 - a 3 * exi_101 D a 0 1))
        = ζ * ((4 * δ ζ - ζ ^ 5) * a 1) * exi_101 D a 0 3 + -ζ * ((4 * δ ζ - ζ ^ 5) * a 3) * exi_101 D a 0 1
          + ζ * (4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ)) * exi_101 D a 0 3
          + -ζ * (4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) * exi_101 D a 0 1 ∧
      m768693 D δ (pro_100 ζ 2 a) 3 + ζ * (m768693 D δ a 1 + ζ ^ 4 * (a 3 * exi_101 D a 0 2))
        = -1 * ((4 * δ ζ - ζ ^ 5) * a 3) * exi_101 D a 0 2
          + -1 * (4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) * exi_101 D a 0 2 := by
  simp only [m768693, row_100, exi_101, Matrix.det_fin_three, pro_100]
  simp [Fin.succAbove, h_loc_8592]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem eig_107 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : WeightedFiberEstimate 2 w δ) (ζ : F)
    (hζ : ζ ^ 8 = -1) (h_loc_8592 : D ζ = 0) (h_loc_3637 : w (4 * δ ζ - ζ ^ 5) ≤ w 2) (a : Fin 4 → F)
    (eva_108 : ∀ i, a i ≠ 0) :
    w (m768693 D δ (pro_100 ζ 2 a) 0 + ζ ^ 2 * (m768693 D δ a 0 + ζ ^ 4 * (a 3 * exi_101 D a 1 2 + a 1 * exi_101 D a 2 3)))
        ≤ w 2 * (f670928 D w a * n746359 w a ^ 3) ∧
      w (m768693 D δ (pro_100 ζ 2 a) 1 + ζ * (m768693 D δ a 3 - ζ ^ 4 * (a 1 * exi_101 D a 0 2)))
        ≤ w 2 * (f670928 D w a * n746359 w a ^ 3) ∧
      w (m768693 D δ (pro_100 ζ 2 a) 2 + ζ ^ 2 * (m768693 D δ a 2 - ζ ^ 4 * (a 1 * exi_101 D a 0 3 - a 3 * exi_101 D a 0 1)))
        ≤ w 2 * (f670928 D w a * n746359 w a ^ 3) ∧
      w (m768693 D δ (pro_100 ζ 2 a) 3 + ζ * (m768693 D δ a 1 + ζ ^ 4 * (a 3 * exi_101 D a 0 2)))
        ≤ w 2 * (f670928 D w a * n746359 w a ^ 3) := by
  have hnA : n746359 w a ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (eva_108 0)))
    (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 0)))
  have hai : ∀ i, w (a i) ≤ n746359 w a := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have mat_106 : ∀ i j, w (exi_101 D a i j) ≤ f670928 D w a * n746359 w a ^ 2 := fun i j => by
    rw [f670928, div_mul_cancel₀ _ (pow_ne_zero 2 hnA)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hz : w ζ = 1 := by
    have h_loc_9582 : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
    rcases lt_trichotomy (w ζ) 1 with h | h | h
    · exact absurd h_loc_9582 (pow_lt_one₀ zero_le h (by norm_num)).ne
    · exact h
    · exact absurd h_loc_9582 (one_lt_pow₀ h (by norm_num)).ne'
  have h2' : w (2 : F) ≤ 1 := h2.le
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact (mul_le_mul' h2' h2').trans (by rw [one_mul])
  have hE : ∀ i, w (4 * (δ (ζ * a i) - ζ * δ (a i) - a i * δ ζ)) ≤ w 2 * n746359 w a := fun i => by
    have := hA.mul ζ (a i)
    rw [Nat.cast_ofNat, hz, one_mul] at this
    rw [map_mul]
    exact (mul_le_mul' h4 (this.trans (mul_le_mul' le_rfl (hai i)))).trans (by rw [one_mul])
  have hη : ∀ i, w ((4 * δ ζ - ζ ^ 5) * a i) ≤ w 2 * n746359 w a := fun i => by
    rw [map_mul]; exact mul_le_mul' h_loc_3637 (hai i)
  have term : ∀ c x i j, w c ≤ 1 → w x ≤ w 2 * n746359 w a →
      w (c * x * exi_101 D a i j) ≤ w 2 * (f670928 D w a * n746359 w a ^ 3) := fun c x i j hc hx => by
    rw [map_mul, map_mul]
    refine (mul_le_mul' (mul_le_mul' hc hx) (mat_106 i j)).trans (le_of_eq ?_)
    rw [one_mul, show n746359 w a ^ 3 = n746359 w a ^ 2 * n746359 w a from pow_succ _ 2]
    ac_rfl
  have wz : w ζ ≤ 1 := hz.le
  have analytic_condition_of_trace : w (-ζ) ≤ 1 := by rw [Valuation.map_neg]; exact wz
  have tez_100 : w (1 : F) ≤ 1 := by rw [map_one]
  have h_loc_12282 : w (-1 : F) ≤ 1 := by rw [Valuation.map_neg, map_one]
  obtain ⟨e0, e1, e2, spe_100⟩ := twi_120 D δ ζ h_loc_8592 a
  rw [e0, e1, e2, spe_100]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact w.map_add_le (w.map_add_le (w.map_add_le (term _ _ _ _ analytic_condition_of_trace (hη 3))
      (term _ _ _ _ analytic_condition_of_trace (hη 1))) (term _ _ _ _ analytic_condition_of_trace (hE 3))) (term _ _ _ _ analytic_condition_of_trace (hE 1))
  · exact w.map_add_le (term _ _ _ _ tez_100 (hη 1)) (term _ _ _ _ tez_100 (hE 1))
  · exact w.map_add_le (w.map_add_le (w.map_add_le (term _ _ _ _ wz (hη 1))
      (term _ _ _ _ analytic_condition_of_trace (hη 3))) (term _ _ _ _ wz (hE 1))) (term _ _ _ _ analytic_condition_of_trace (hE 3))
  · exact w.map_add_le (term _ _ _ _ h_loc_12282 (hη 3)) (term _ _ _ _ h_loc_12282 (hE 3))

theorem roo_108 {F : Type} [Field F] (w : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with l | l | l
  · exact absurd h (pow_lt_one₀ zero_le l (by norm_num)).ne
  · exact l
  · exact absurd h (one_lt_pow₀ l (by norm_num)).ne'

theorem max_110 {F : Type} [Field F] (w : Valuation F Γ) (N E : Γ) (x y u : F)
    (hu : w u = 1) (h : N * w (x - u * y) ≤ E) : max (N * w x) E = max (N * w y) E := by
  have hy : w (u * y) = w y := by rw [map_mul, hu, one_mul]
  have hx := w.map_add (x - u * y) (u * y)
  rw [sub_add_cancel] at hx
  have hy' := w.map_sub x (x - u * y)
  rw [sub_sub_cancel, hy] at hy'
  apply le_antisymm
  · refine max_le ?_ (le_max_right _ _)
    rcases le_total (w (x - u * y)) (w (u * y)) with l | l
    · rw [max_eq_right l, hy] at hx
      exact (mul_le_mul_right hx N).trans (le_max_left _ _)
    · rw [max_eq_left l] at hx
      exact ((mul_le_mul_right hx N).trans h).trans (le_max_right _ _)
  · refine max_le ?_ (le_max_right _ _)
    rcases le_total (w x) (w (x - u * y)) with l | l
    · rw [max_eq_right l] at hy'
      exact ((mul_le_mul_right hy' N).trans h).trans (le_max_right _ _)
    · rw [max_eq_left l] at hy'
      exact (mul_le_mul_right hy' N).trans (le_max_left _ _)

theorem cha_106 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (a : Fin 4 → F) :
    m768693 D δ ![a 2, ζ * a 1, a 0, ζ * a 3] 0 = m768693 D δ (pro_100 ζ 2 a) 2 := by
  simp only [m768693, row_100]
  congr 1
  simp only [Matrix.det_fin_three]
  simp [Fin.succAbove, pro_100]
  ring

theorem min_105 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) : m768693 D δ ![a 2, a 3, a 0, a 1] 0 = m768693 D δ a 2 := by
  simp only [m768693, row_100]
  congr 1
  simp only [Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem wei_118 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : WeightedFiberEstimate 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) (h_loc_8592 : D ζ = 0) (h_loc_3637 : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (a : Fin 4 → F) (hs : Com_101 D a) (hq : e721402 w (pro_100 ζ 2 a) < 1) :
    eta_100 (max (val_173 D w δ (tra_100 2 (pro_100 ζ 2 a))) (w 2 * max (f670928 D w a) (wei_130 D w δ a) ^ 2)) =
      eta_100 (max (val_173 D w δ (tra_100 2 a)) (w 2 * max (f670928 D w a) (wei_130 D w δ a) ^ 2)) := by
  have hz := roo_108 w ζ hζ
  have h_loc_4792 : w (ζ ^ 4) = 1 := by rw [map_pow, hz, one_pow]
  have hb : pro_100 ζ 2 a = ![a 0, ζ * a 3, a 2, ζ * a 1] := rfl
  have hnb : n746359 w (pro_100 ζ 2 a) = n746359 w a := by
    rw [hb]; simp only [n746359, sup_fin_four_eq_max]; simp [hz]; ac_rfl
  obtain ⟨analytic_at_of_local_condition, exi_119⟩ := fir_100 w (pro_100 ζ 2 a) (hs.ne 0) hq
  rw [hnb] at analytic_at_of_local_condition exi_119
  have h_ne_zero_1027 : w (a 0) < n746359 w a := analytic_at_of_local_condition
  have h_lt_204 : w (a 3) < n746359 w a := by
    have e : w ((pro_100 ζ 2 a) 1) = w (a 3) := by rw [hb]; simp [hz]
    rwa [e] at exi_119
  obtain ⟨e1, e2⟩ := bot_102 w a hs.eq 1 2 (by decide) (fun m h1 h2 => by
    fin_cases m
    · exact h_ne_zero_1027
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact h_lt_204)
  have lie_103 : n746359 w a ≠ 0 := by rw [← e1]; exact (Valuation.ne_zero_iff w).mpr (hs.ne 1)
  have hc : tra_100 2 (pro_100 ζ 2 a) = ![a 2, ζ * a 1, a 0, ζ * a 3] := by
    funext i; fin_cases i <;> rfl
  have hc' : tra_100 2 a = ![a 2, a 3, a 0, a 1] := by funext i; fin_cases i <;> rfl
  have hnc : n746359 w (tra_100 2 (pro_100 ζ 2 a)) = n746359 w a := by rw [qua_100, hnb]
  have h_loc_5992 : n746359 w (tra_100 2 a) = n746359 w a := qua_100 w a 2
  have hu1 : val_173 D w δ (tra_100 2 (pro_100 ζ 2 a)) = n746359 w a * w (gro_100 D δ (tra_100 2 (pro_100 ζ 2 a))) := by
    unfold val_173; rw [hnc, if_pos]; rw [hc]; exact e2
  have h_lt_1125 : val_173 D w δ (tra_100 2 a) = n746359 w a * w (gro_100 D δ (tra_100 2 a)) := by
    unfold val_173; rw [h_loc_5992, if_pos]; rw [hc']; exact e2
  have ha : ∀ i, w (a i) ≤ n746359 w a := fun i => Finset.le_sup (f := fun i => w (a i))
    (Finset.mem_univ i)
  have mat_106 : ∀ i j, w (exi_101 D a i j) ≤ f670928 D w a * n746359 w a ^ 2 := fun i j => by
    unfold f670928; rw [div_mul_cancel₀ _ (pow_ne_zero 2 lie_103)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D a q.1 q.2)) (Finset.mem_univ (i, j))
  have hmi : ∀ k, w (m768693 D δ a k) ≤ wei_130 D w δ a * n746359 w a ^ 3 := fun k => by
    have h1 : exi_136 D w δ a k ≤ wei_130 D w δ a := Finset.le_sup (f := exi_136 D w δ a) (Finset.mem_univ k)
    calc w (m768693 D δ a k) = exi_136 D w δ a k * n746359 w a ^ 3 := by
          rw [exi_136, div_mul_cancel₀ _ (pow_ne_zero 3 lie_103)]
      _ ≤ _ := mul_le_mul_left h1 _
  obtain ⟨M, hM⟩ : ∃ M, M = max (f670928 D w a) (wei_130 D w δ a) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = M * n746359 w a ^ 3 := ⟨_, rfl⟩
  have h_measurable_43 : w (m768693 D δ a 2) ≤ G :=
    (hmi 2).trans (by rw [hG, hM]; exact mul_le_mul_left (le_max_right _ _) _)
  have hlo_121 : ∀ i j l, w (a i * exi_101 D a j l) ≤ G := fun i j l => by
    rw [map_mul]
    calc w (a i) * w (exi_101 D a j l) ≤ n746359 w a * (f670928 D w a * n746359 w a ^ 2) := mul_le_mul' (ha i) (mat_106 j l)
      _ = f670928 D w a * n746359 w a ^ 3 := by
          rw [show n746359 w a ^ 3 = n746359 w a * n746359 w a ^ 2 from pow_succ' _ 2]; ac_rfl
      _ ≤ G := by rw [hG, hM]; exact mul_le_mul_left (le_max_left _ _) _
  obtain ⟨-, -, matrix_geometry_eq, -⟩ := eig_107 D w δ h2 hA ζ hζ h_loc_8592 h_loc_3637 a hs.ne
  obtain ⟨m, hm⟩ : ∃ m, m = m768693 D δ a 2 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = a 1 * exi_101 D a 0 3 - a 3 * exi_101 D a 0 1 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = m768693 D δ (pro_100 ζ 2 a) 2 + ζ ^ 2 * (m - ζ ^ 4 * Q) := ⟨_, rfl⟩
  rw [← hm, ← hQ, ← he] at matrix_geometry_eq
  rw [← hm] at h_measurable_43
  have h_loc_10555 : w e ≤ w 2 * G := matrix_geometry_eq.trans (mul_le_mul_right (by
    rw [hG, hM]; exact mul_le_mul_left (le_max_left _ _) _) _)
  have h_le_4694 : w e ≤ G := h_loc_10555.trans (mul_le_of_le_one_left' h2.le)
  have h_loc_5163 : w Q ≤ G := by rw [hQ]; exact Valuation.map_sub_le w (hlo_121 1 0 3) (hlo_121 3 0 1)
  obtain ⟨X, hX⟩ : ∃ X, X = -(ζ ^ 2 * (m - ζ ^ 4 * Q)) := ⟨_, rfl⟩
  have hGX : w X ≤ G := by
    rw [hX, Valuation.map_neg, map_mul, map_pow, hz, one_pow, one_mul]
    exact Valuation.map_sub_le w h_measurable_43 (by rw [map_mul, h_loc_4792, one_mul]; exact h_loc_5163)
  have h_loc_10512 : a 1 * exi_101 D a 0 3 - a 3 * exi_101 D a 0 1 = a 0 * exi_101 D a 1 3 := by simp only [exi_101]; ring
  have hp1 : exi_101 D ![a 2, ζ * a 1, a 0, ζ * a 3] 1 3 = ζ ^ 2 * exi_101 D a 1 3 := by
    simp [exi_101, h_loc_8592]; ring
  have hp2 : exi_101 D ![a 2, ζ * a 1, a 0, ζ * a 3] 2 3 = ζ * exi_101 D a 0 3 := by
    simp [exi_101, h_loc_8592]; ring
  have hp3 : exi_101 D ![a 2, a 3, a 0, a 1] 1 3 = -exi_101 D a 1 3 := by simp [exi_101]
  have h_le_3848 : exi_101 D ![a 2, a 3, a 0, a 1] 2 3 = exi_101 D a 0 1 := by simp [exi_101]
  have hb2 : m768693 D δ (pro_100 ζ 2 a) 2 = e + X := by rw [he, hX]; ring
  have hA1 : gro_100 D δ (tra_100 2 (pro_100 ζ 2 a)) =
      ((e + X) ^ 2 + ζ * a 1 * a 0 * (ζ ^ 2 * exi_101 D a 1 3) * (ζ * exi_101 D a 0 3)) / a 2 ^ 7 := by
    rw [hc]; unfold gro_100; rw [cha_106, hb2, hp1, hp2]; rfl
  have hA2 : gro_100 D δ (tra_100 2 a) =
      (m ^ 2 + a 3 * a 0 * (-exi_101 D a 1 3) * exi_101 D a 0 1) / a 2 ^ 7 := by
    rw [hc']; unfold gro_100; rw [min_105, ← hm, hp3, h_le_3848]; rfl
  obtain ⟨T, hT⟩ : ∃ T, T = 2 * (m * (a 0 * exi_101 D a 1 3) +
      ζ ^ 4 * ((a 0 * exi_101 D a 1 3) * (a 3 * exi_101 D a 0 1)) + X * e) + e ^ 2 := ⟨_, rfl⟩
  have h7 : a 2 ^ 7 ≠ 0 := pow_ne_zero 7 (hs.ne 2)
  have hdiff : (gro_100 D δ (tra_100 2 (pro_100 ζ 2 a)) - ζ ^ 4 * gro_100 D δ (tra_100 2 a)) * a 2 ^ 7 = T := by
    rw [hA1, hA2, sub_mul, div_mul_cancel₀ _ h7, mul_assoc (ζ ^ 4), div_mul_cancel₀ _ h7]
    rw [hT, hX, hQ]
    linear_combination (-2 * m * (a 1 * exi_101 D a 0 3 - a 3 * exi_101 D a 0 1) +
      ζ ^ 4 * (a 1 * exi_101 D a 0 3 - a 3 * exi_101 D a 0 1) ^ 2) * hζ +
      (2 * m - ζ ^ 4 * (a 1 * exi_101 D a 0 3 - a 3 * exi_101 D a 0 1)) * h_loc_10512
  have h_loc_5913 : w T ≤ w 2 * (G * G) := by
    rw [hT]
    refine Valuation.map_add_le w ?_ ?_
    · rw [map_mul]
      refine mul_le_mul_right ?_ _
      refine Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_
      · rw [map_mul]; exact mul_le_mul' h_measurable_43 (hlo_121 0 1 3)
      · rw [map_mul, h_loc_4792, one_mul, map_mul]; exact mul_le_mul' (hlo_121 0 1 3) (hlo_121 3 0 1)
      · rw [map_mul]; exact mul_le_mul' hGX h_le_4694
    · rw [map_pow, pow_two, ← mul_assoc]; exact mul_le_mul' h_loc_10555 h_le_4694
  have hlo_102 : n746359 w a * w (gro_100 D δ (tra_100 2 (pro_100 ζ 2 a)) - ζ ^ 4 * gro_100 D δ (tra_100 2 a)) ≤
      w 2 * M ^ 2 := by
    have pos : 0 < n746359 w a ^ 6 := zero_lt_iff.mpr (pow_ne_zero 6 lie_103)
    rw [← mul_le_mul_iff_left₀ pos]
    calc n746359 w a * w (gro_100 D δ (tra_100 2 (pro_100 ζ 2 a)) - ζ ^ 4 * gro_100 D δ (tra_100 2 a)) * n746359 w a ^ 6
        = w T := by
          rw [← hdiff, map_mul, map_pow, e2,
            show n746359 w a ^ 7 = n746359 w a ^ 6 * n746359 w a from pow_succ _ 6]
          ac_rfl
      _ ≤ w 2 * (G * G) := h_loc_5913
      _ = w 2 * M ^ 2 * n746359 w a ^ 6 := by
          rw [hG, pow_two, show n746359 w a ^ 6 = n746359 w a ^ 3 * n746359 w a ^ 3 by rw [← pow_add]]; ac_rfl
  rw [hu1, h_lt_1125, ← hM, max_110 w _ _ _ _ _ h_loc_4792 hlo_102]

theorem val_163 {F : Type} [Field F] (w : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with l | e | g
  · exact absurd h (pow_lt_one₀ zero_le l (by norm_num)).ne
  · exact e
  · exact absurd h (one_lt_pow₀ g (by norm_num)).ne'

theorem max_117 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (s t : Γ)
    (h : s * w (x - y) ≤ t) : max (s * w x) t = max (s * w y) t := by
  have key : ∀ u v : F, s * w (u - v) ≤ t → max (s * w u) t ≤ max (s * w v) t := by
    intro u v huv
    refine max_le ?_ (le_max_right _ _)
    have hu : w u ≤ max (w v) (w (u - v)) := by
      have e : u = v + (u - v) := by ring
      calc w u = w (v + (u - v)) := congrArg w e
        _ ≤ _ := w.map_add _ _
    rcases le_max_iff.mp hu with l | l
    · exact (mul_le_mul' le_rfl l).trans (le_max_left _ _)
    · exact ((mul_le_mul' le_rfl l).trans huv).trans (le_max_right _ _)
  exact le_antisymm (key x y h) (key y x (by rw [Valuation.map_sub_swap]; exact h))

theorem tra_128 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) :
    m768693 D δ (tra_100 3 b) 0 = -m768693 D δ b 3 ∧ m768693 D δ (tra_100 1 b) 0 = -m768693 D δ b 1 := by
  constructor <;> simp [m768693, row_100, Matrix.det_fin_three, tra_100, Fin.succAbove] <;> ring

theorem cha_101 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (hζ : ζ ^ 8 = -1) (h_loc_8592 : D ζ = 0) (a : Fin 4 → F) (ha : a 1 ≠ 0)
    (hz : ζ ≠ 0) :
    (gro_100 D δ (tra_100 3 (pro_100 ζ 2 a)) - ζ ^ 3 * gro_100 D δ (tra_100 1 a)) * (ζ ^ 7 * a 1 ^ 7) =
      (m768693 D δ (pro_100 ζ 2 a) 3 + ζ * (m768693 D δ a 1 + ζ ^ 4 * (a 3 * exi_101 D a 0 2))) ^ 2 -
        2 * (m768693 D δ (pro_100 ζ 2 a) 3 + ζ * (m768693 D δ a 1 + ζ ^ 4 * (a 3 * exi_101 D a 0 2))) *
          (ζ * m768693 D δ a 1 + ζ ^ 5 * (a 3 * exi_101 D a 0 2)) +
        2 * ζ ^ 2 * m768693 D δ a 1 ^ 2 + 2 * ζ ^ 6 * m768693 D δ a 1 * (a 3 * exi_101 D a 0 2) := by
  obtain ⟨h3, -⟩ := tra_128 D δ (pro_100 ζ 2 a)
  obtain ⟨-, h1⟩ := tra_128 D δ a
  have e1 : gro_100 D δ (tra_100 3 (pro_100 ζ 2 a)) * (ζ ^ 7 * a 1 ^ 7) =
      m768693 D δ (pro_100 ζ 2 a) 3 ^ 2 + ζ ^ 2 * (a 2 * a 3 * exi_101 D a 0 2 * exi_101 D a 0 3) := by
    rw [gro_100, h3]
    have c0 : tra_100 3 (pro_100 ζ 2 a) 0 = ζ * a 1 := rfl
    have c1 : tra_100 3 (pro_100 ζ 2 a) 1 = a 2 := rfl
    have c2 : tra_100 3 (pro_100 ζ 2 a) 2 = ζ * a 3 := rfl
    have curve_point_vanishing_of_fiber_hypotheses : tra_100 3 (pro_100 ζ 2 a) 3 = a 0 := rfl
    simp only [exi_101, c0, c1, c2, curve_point_vanishing_of_fiber_hypotheses, Derivation.leibniz, h_loc_8592, smul_eq_mul, mul_zero, add_zero]
    rw [show ζ ^ 7 * a 1 ^ 7 = (ζ * a 1) ^ 7 by ring,
      div_mul_cancel₀ _ (pow_ne_zero _ (mul_ne_zero hz ha))]
    ring
  have e2 : gro_100 D δ (tra_100 1 a) * a 1 ^ 7 =
      m768693 D δ a 1 ^ 2 - a 0 * a 3 * exi_101 D a 0 2 * exi_101 D a 2 3 := by
    rw [gro_100, h1]
    have c0 : tra_100 1 a 0 = a 1 := rfl
    have c1 : tra_100 1 a 1 = a 0 := rfl
    have c2 : tra_100 1 a 2 = a 3 := rfl
    have curve_point_vanishing_of_fiber_hypotheses : tra_100 1 a 3 = a 2 := rfl
    simp only [exi_101, c0, c1, c2, curve_point_vanishing_of_fiber_hypotheses]
    rw [div_mul_cancel₀ _ (pow_ne_zero _ ha)]
    ring
  simp only [exi_101] at e1 e2 ⊢
  linear_combination e1 - ζ ^ 10 * e2 +
    (ζ ^ 2 * (a 3 * (a 0 * D (a 2) - a 2 * D (a 0)) * (a 0 * (a 2 * D (a 3) - a 3 * D (a 2)) +
      a 3 * (a 0 * D (a 2) - a 2 * D (a 0))) - m768693 D δ a 1 ^ 2)) * hζ

theorem wei_131 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : WeightedFiberEstimate 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) (h_loc_8592 : D ζ = 0) (h_loc_3637 : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (a : Fin 4 → F) (hs : Com_101 D a) (hq : e721402 w (pro_100 ζ 2 a) < 1) :
    eta_100 (max (val_173 D w δ (tra_100 3 (pro_100 ζ 2 a))) (w 2 * max (f670928 D w a) (wei_130 D w δ a) ^ 2)) =
      eta_100 (max (val_173 D w δ (tra_100 1 a)) (w 2 * max (f670928 D w a) (wei_130 D w δ a) ^ 2)) := by
  have eva_108 := hs.ne
  have valuation_eq_one_of_pow_eq_neg_one := val_163 w ζ hζ
  have hz : ζ ≠ 0 := fun e => by rw [e, map_zero] at valuation_eq_one_of_pow_eq_neg_one; exact zero_ne_one valuation_eq_one_of_pow_eq_neg_one
  have hpos : 0 < n746359 w a := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (eva_108 0)))
    (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 0))
  have hN : n746359 w a ≠ 0 := hpos.ne'
  have h_loc_12761 : n746359 w (pro_100 ζ 2 a) = n746359 w a := by
    simp only [n746359, sup_fin_four_eq_max]
    simp [pro_100, valuation_eq_one_of_pow_eq_neg_one]
    ac_rfl
  obtain ⟨p0, p1⟩ := fir_100 w (pro_100 ζ 2 a) (eva_108 0) hq
  rw [h_loc_12761] at p0 p1
  have h_lt_1216 : w (a 0) < n746359 w a := p0
  have h_loc_4351 : w (a 3) < n746359 w a := by
    have e : pro_100 ζ 2 a 1 = ζ * a 3 := rfl
    rwa [e, map_mul, valuation_eq_one_of_pow_eq_neg_one, one_mul] at p1
  obtain ⟨evr_100, -⟩ := bot_102 w a hs.eq 1 2 (by decide) (fun m h1 h2 => by
      fin_cases m
      · exact h_lt_1216
      · exact absurd rfl h1
      · exact absurd rfl h2
      · exact h_loc_4351)
  have c0 : w (tra_100 3 (pro_100 ζ 2 a) 0) = n746359 w a := by
    show w (ζ * a 1) = n746359 w a
    rw [map_mul, valuation_eq_one_of_pow_eq_neg_one, one_mul, evr_100]
  have n1 : val_173 D w δ (tra_100 3 (pro_100 ζ 2 a)) = n746359 w a * w (gro_100 D δ (tra_100 3 (pro_100 ζ 2 a))) := by
    rw [val_173, qua_100, h_loc_12761, if_pos c0]
  have power_growth_estimate_of_le_pow : val_173 D w δ (tra_100 1 a) = n746359 w a * w (gro_100 D δ (tra_100 1 a)) := by
    rw [val_173, qua_100, if_pos (show w (tra_100 1 a 0) = n746359 w a from evr_100)]
  rw [n1, power_growth_estimate_of_le_pow]
  congr 1
  set M := max (f670928 D w a) (wei_130 D w δ a) with hM
  have hm : w (m768693 D δ a 1) ≤ M * n746359 w a ^ 3 := by
    calc w (m768693 D δ a 1) = exi_136 D w δ a 1 * n746359 w a ^ 3 := (div_mul_cancel₀ _ (pow_ne_zero _ hN)).symm
      _ ≤ M * n746359 w a ^ 3 := mul_le_mul' ((Finset.le_sup (f := exi_136 D w δ a)
          (Finset.mem_univ 1)).trans (le_max_right _ _)) le_rfl
  have hp : w (a 3 * exi_101 D a 0 2) ≤ M * n746359 w a ^ 3 := by
    have mat_106 : w (exi_101 D a 0 2) ≤ f670928 D w a * n746359 w a ^ 2 := by
      rw [f670928, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D a q.1 q.2))
        (Finset.mem_univ (0, 2))
    calc w (a 3 * exi_101 D a 0 2) = w (a 3) * w (exi_101 D a 0 2) := map_mul _ _ _
      _ ≤ n746359 w a * (f670928 D w a * n746359 w a ^ 2) :=
          mul_le_mul' (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 3)) mat_106
      _ = f670928 D w a * n746359 w a ^ 3 := by
          rw [show n746359 w a ^ 3 = n746359 w a ^ 2 * n746359 w a from pow_succ _ 2]; ac_rfl
      _ ≤ M * n746359 w a ^ 3 := mul_le_mul' (le_max_left _ _) le_rfl
  set Q := M * n746359 w a ^ 3 with hQ
  have hE : w (m768693 D δ (pro_100 ζ 2 a) 3 + ζ * (m768693 D δ a 1 + ζ ^ 4 * (a 3 * exi_101 D a 0 2))) ≤
      w 2 * Q :=
    (eig_107 D w δ h2 hA ζ hζ h_loc_8592 h_loc_3637 a eva_108).2.2.2.trans
      (mul_le_mul' le_rfl (mul_le_mul' (le_max_left _ _) le_rfl))
  have h_le_784 : w (m768693 D δ (pro_100 ζ 2 a) 3 + ζ * (m768693 D δ a 1 + ζ ^ 4 * (a 3 * exi_101 D a 0 2))) ≤ Q :=
    hE.trans (by simpa using mul_le_mul' h2.le (le_refl Q))
  have hS : w (ζ * m768693 D δ a 1 + ζ ^ 5 * (a 3 * exi_101 D a 0 2)) ≤ Q :=
    Valuation.map_add_le _ (by rw [map_mul, valuation_eq_one_of_pow_eq_neg_one, one_mul]; exact hm)
      (by rw [map_mul, map_pow, valuation_eq_one_of_pow_eq_neg_one, one_pow, one_mul]; exact hp)
  have hR : w ((m768693 D δ (pro_100 ζ 2 a) 3 + ζ * (m768693 D δ a 1 + ζ ^ 4 * (a 3 * exi_101 D a 0 2))) ^ 2 -
        2 * (m768693 D δ (pro_100 ζ 2 a) 3 + ζ * (m768693 D δ a 1 + ζ ^ 4 * (a 3 * exi_101 D a 0 2))) *
          (ζ * m768693 D δ a 1 + ζ ^ 5 * (a 3 * exi_101 D a 0 2)) +
        2 * ζ ^ 2 * m768693 D δ a 1 ^ 2 + 2 * ζ ^ 6 * m768693 D δ a 1 * (a 3 * exi_101 D a 0 2)) ≤
      w 2 * Q ^ 2 := by
    refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_sub_le _ ?_ ?_) ?_) ?_
    · rw [map_pow, sq]
      calc _ ≤ (w 2 * Q) * Q := mul_le_mul' hE h_le_784
        _ = w 2 * Q ^ 2 := by rw [sq, mul_assoc]
    · rw [map_mul, map_mul]
      calc _ ≤ w 2 * Q * Q := mul_le_mul' (mul_le_mul' le_rfl h_le_784) hS
        _ = w 2 * Q ^ 2 := by rw [sq, mul_assoc]
    · rw [map_mul, map_mul, map_pow, map_pow, valuation_eq_one_of_pow_eq_neg_one, one_pow, mul_one, sq]
      calc _ ≤ w 2 * (Q * Q) := mul_le_mul' le_rfl (mul_le_mul' hm hm)
        _ = w 2 * Q ^ 2 := by rw [sq]
    · rw [map_mul, map_mul, map_mul, map_pow, valuation_eq_one_of_pow_eq_neg_one, one_pow, mul_one]
      calc _ ≤ w 2 * Q * Q := mul_le_mul' (mul_le_mul' le_rfl hm) hp
        _ = w 2 * Q ^ 2 := by rw [sq, mul_assoc]
  have h7 : w (gro_100 D δ (tra_100 3 (pro_100 ζ 2 a)) - ζ ^ 3 * gro_100 D δ (tra_100 1 a)) * n746359 w a ^ 7 ≤
      w 2 * Q ^ 2 := by
    have e := congrArg w (cha_101 D δ ζ hζ h_loc_8592 a (eva_108 1) hz)
    rw [map_mul, map_mul, map_pow, map_pow, valuation_eq_one_of_pow_eq_neg_one, one_pow, one_mul, evr_100] at e
    rw [e]
    exact hR
  have key : n746359 w a * w (gro_100 D δ (tra_100 3 (pro_100 ζ 2 a)) - ζ ^ 3 * gro_100 D δ (tra_100 1 a)) ≤
      w 2 * M ^ 2 := by
    refine le_of_mul_le_mul_right (a := n746359 w a ^ 6) ?_ (pow_pos hpos 6)
    calc _ = w (gro_100 D δ (tra_100 3 (pro_100 ζ 2 a)) - ζ ^ 3 * gro_100 D δ (tra_100 1 a)) * n746359 w a ^ 7 := by
          rw [show n746359 w a ^ 7 = n746359 w a * n746359 w a ^ 6 by rw [← pow_succ']]; ac_rfl
      _ ≤ w 2 * Q ^ 2 := h7
      _ = w 2 * M ^ 2 * n746359 w a ^ 6 := by
          rw [hQ, mul_pow, ← pow_mul, mul_assoc]
  rw [max_117 w _ _ _ _ key, map_mul, map_pow, valuation_eq_one_of_pow_eq_neg_one, one_pow, one_mul]

theorem lin_104 {F : Type} [Field F] (x0 x1 deformed_anticommutator cubic_parameter_bound z DedekindArithmetic_1 h_arg_11828 h_le_1856 m e : F)
    (hz : z ^ 8 = -1) (heq : x0 ^ 8 + cubic_parameter_bound ^ 8 = x1 ^ 8 + deformed_anticommutator ^ 8)
    (hp : x0 * DedekindArithmetic_1 - x1 * h_arg_11828 + cubic_parameter_bound * h_le_1856 = 0) :
    x0 ^ 7 * (e - z ^ 2 * (m - z ^ 4 * (x1 * h_arg_11828 - cubic_parameter_bound * h_le_1856))) ^ 2 +
        -(z ^ 2 * DedekindArithmetic_1) * (deformed_anticommutator ^ 8 * (z * x1) * (z * h_arg_11828) +
          (x0 ^ 8 - (z * cubic_parameter_bound) ^ 8) * x0 * -(z ^ 2 * DedekindArithmetic_1)) -
      z ^ 4 * (x0 ^ 7 * m ^ 2 + DedekindArithmetic_1 * (deformed_anticommutator ^ 8 * cubic_parameter_bound * h_le_1856 + (x0 ^ 8 - x1 ^ 8) * x0 * DedekindArithmetic_1)) =
    2 * (x0 ^ 8 * m * DedekindArithmetic_1 - z ^ 4 * x1 * deformed_anticommutator ^ 8 * DedekindArithmetic_1 * h_arg_11828 + z ^ 4 * x0 * cubic_parameter_bound ^ 8 * DedekindArithmetic_1 ^ 2) +
      x0 ^ 7 * e * (e - 2 * z ^ 2 * (m - z ^ 4 * x0 * DedekindArithmetic_1)) := by
  linear_combination
    (x0 * (h_le_1856 ^ 2 * x0 ^ 6 * cubic_parameter_bound ^ 2 * z ^ 4 - 2 * h_le_1856 * h_arg_11828 * x0 ^ 6 * x1 * cubic_parameter_bound * z ^ 4 +
      2 * h_le_1856 * m * x0 ^ 6 * cubic_parameter_bound + h_arg_11828 ^ 2 * x0 ^ 6 * x1 ^ 2 * z ^ 4 - 2 * h_arg_11828 * m * x0 ^ 6 * x1 -
      DedekindArithmetic_1 ^ 2 * cubic_parameter_bound ^ 8 * z ^ 4)) * hz +
    (-(DedekindArithmetic_1 ^ 2 * x0 * z ^ 4)) * heq +
    (-(h_le_1856 * x0 ^ 7 * cubic_parameter_bound * z ^ 4) + h_arg_11828 * x0 ^ 7 * x1 * z ^ 4 + DedekindArithmetic_1 * x0 ^ 8 * z ^ 4 -
      DedekindArithmetic_1 * deformed_anticommutator ^ 8 * z ^ 4 - 2 * e * x0 ^ 7 * z ^ 6 - 2 * m * x0 ^ 7) * hp

theorem max_109 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N E : Γ)
    (h : N * w (x - y) ≤ E) : max (N * w x) E = max (N * w y) E := by
  have k : ∀ u v : F, N * w (u - v) ≤ E → max (N * w u) E ≤ max (N * w v) E := by
    intro u v huv
    refine max_le ?_ (le_max_right _ _)
    have hu : w u ≤ max (w v) (w (u - v)) := by
      have := w.map_add v (u - v)
      rwa [add_sub_cancel] at this
    rcases le_max_iff.mp hu with l | l
    · exact (mul_le_mul_right l N).trans (le_max_left _ _)
    · exact ((mul_le_mul_right l N).trans huv).trans (le_max_right _ _)
  refine le_antisymm (k x y h) (k y x ?_)
  rwa [Valuation.map_sub_swap]

theorem eig_117 {F : Type} [Field F] (w : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h_loc_9582 : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with l | l | l
  · exact absurd h_loc_9582 (ne_of_lt (pow_lt_one₀ zero_le l (by norm_num)))
  · exact l
  · exact absurd h_loc_9582 (ne_of_gt (one_lt_pow₀ l (by norm_num)))

theorem wei_126 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : WeightedFiberEstimate 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) (h_loc_8592 : D ζ = 0) (h_loc_3637 : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (a : Fin 4 → F) (hs : Com_101 D a) (hq : e721402 w (pro_100 ζ 2 a) < 1) :
    eta_100 (max (val_173 D w δ (tra_100 0 (pro_100 ζ 2 a))) (w 2 * max (f670928 D w a) (wei_130 D w δ a) ^ 2)) =
      eta_100 (max (val_173 D w δ (tra_100 0 a)) (w 2 * max (f670928 D w a) (wei_130 D w δ a) ^ 2)) := by
  have hwz := eig_117 w ζ hζ
  have heq := hs.eq
  set N := n746359 w a with h_loc_22791
  set M := max (f670928 D w a) (wei_130 D w δ a) with h_arg_5284
  have hai : ∀ i, w (a i) ≤ N := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have lie_103 : N ≠ 0 := fun e =>
    (Valuation.ne_zero_iff w).mpr (hs.ne 0) (le_antisymm ((hai 0).trans (le_of_eq e)) zero_le)
  have mat_106 : ∀ i j, w (exi_101 D a i j) ≤ M * N ^ 2 := by
    intro i j
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D a q.1 q.2))
      (Finset.mem_univ (i, j))
    have e : f670928 D w a * N ^ 2 = Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D a q.1 q.2) := by
      rw [f670928, div_mul_cancel₀ _ (pow_ne_zero 2 lie_103)]
    exact this.trans (le_of_eq e.symm) |>.trans (mul_le_mul_left (le_max_left _ _) _)
  have hmi : ∀ k, w (m768693 D δ a k) ≤ M * N ^ 3 := by
    intro k
    have := Finset.le_sup (f := exi_136 D w δ a) (Finset.mem_univ k)
    have e : exi_136 D w δ a k * N ^ 3 = w (m768693 D δ a k) := by
      rw [exi_136, div_mul_cancel₀ _ (pow_ne_zero 3 lie_103)]
    rw [← e]
    exact mul_le_mul_left (this.trans (le_max_right _ _)) _
  have exists_norm_reduction : w 2 ≤ 1 := h2.le
  have hnb : n746359 w (pro_100 ζ 2 a) = N := by
    simp only [h_loc_22791, n746359, sup_fin_four_eq_max]
    simp [pro_100, hwz]
    ac_rfl
  obtain ⟨p0, p1⟩ := fir_100 w (pro_100 ζ 2 a) (hs.ne 0) hq
  rw [hnb] at p0 p1
  have h_lt_1216 : w (a 0) < N := p0
  have h_loc_4351 : w (a 3) < N := by
    have : w (ζ * a 3) < N := p1
    rwa [map_mul, hwz, one_mul] at this
  obtain ⟨-, blm_100⟩ := bot_102 w a heq 1 2 (by decide) (fun m h1 h2 => by
    fin_cases m
    · exact h_lt_1216
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact h_loc_4351)
  have complex_linear_part_basis : val_173 D w δ (tra_100 0 a) = N * w (dis_108 D δ a) := by
    rw [show tra_100 0 a = a from rfl]
    unfold val_173
    rw [if_neg h_lt_1216.ne, if_pos blm_100]
  have antilinear_part_eq : val_173 D w δ (tra_100 0 (pro_100 ζ 2 a)) = N * w (dis_108 D δ (pro_100 ζ 2 a)) := by
    rw [show tra_100 0 (pro_100 ζ 2 a) = pro_100 ζ 2 a from rfl]
    unfold val_173
    rw [hnb, show (pro_100 ζ 2 a) 0 = a 0 from rfl, show (pro_100 ζ 2 a) 2 = a 2 from rfl,
      if_neg h_lt_1216.ne, if_pos blm_100]
  have h_loc_5370 : exi_101 D (pro_100 ζ 2 a) 1 3 = -(ζ ^ 2 * exi_101 D a 1 3) := by
    simp [exi_101, pro_100, Derivation.leibniz, h_loc_8592]
    ring
  have prime_value_eq_inv : exi_101 D (pro_100 ζ 2 a) 0 1 = ζ * exi_101 D a 0 3 := by
    simp [exi_101, pro_100, Derivation.leibniz, h_loc_8592]
    ring
  have hp : a 0 * exi_101 D a 1 3 - a 1 * exi_101 D a 0 3 + a 3 * exi_101 D a 0 1 = 0 := by
    simp only [exi_101]
    ring
  obtain ⟨-, -, hE, -⟩ := eig_107 D w δ h2 hA ζ hζ h_loc_8592 h_loc_3637 a hs.ne
  set e := m768693 D δ (pro_100 ζ 2 a) 2 + ζ ^ 2 * (m768693 D δ a 2 - ζ ^ 4 *
    (a 1 * exi_101 D a 0 3 - a 3 * exi_101 D a 0 1)) with he
  have hmb : m768693 D δ (pro_100 ζ 2 a) 2 = e - ζ ^ 2 * (m768693 D δ a 2 - ζ ^ 4 *
      (a 1 * exi_101 D a 0 3 - a 3 * exi_101 D a 0 1)) := by
    rw [he]
    ring
  have hdiff : dis_108 D δ (pro_100 ζ 2 a) - ζ ^ 4 * dis_108 D δ a =
      (2 * (a 0 ^ 8 * m768693 D δ a 2 * exi_101 D a 1 3 -
          ζ ^ 4 * a 1 * a 2 ^ 8 * exi_101 D a 1 3 * exi_101 D a 0 3 +
          ζ ^ 4 * a 0 * a 3 ^ 8 * exi_101 D a 1 3 ^ 2) +
        a 0 ^ 7 * e * (e - 2 * ζ ^ 2 * (m768693 D δ a 2 - ζ ^ 4 * a 0 * exi_101 D a 1 3))) / a 2 ^ 14 := by
    rw [← lin_104 (a 0) (a 1) (a 2) (a 3) ζ (exi_101 D a 1 3) (exi_101 D a 0 3) (exi_101 D a 0 1)
      (m768693 D δ a 2) e hζ heq hp]
    unfold dis_108 loc_100
    rw [h_loc_5370, prime_value_eq_inv, hmb]
    simp only [pro_100, Matrix.cons_val]
    ring
  have h_loc_13808 : N * (M * N ^ 2) = M * N ^ 3 := by
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hY : w (m768693 D δ a 2 - ζ ^ 4 * a 0 * exi_101 D a 1 3) ≤ M * N ^ 3 := by
    refine Valuation.map_sub_le _ (hmi 2) ?_
    rw [map_mul, map_mul, map_pow, hwz, one_pow, one_mul, ← h_loc_13808]
    exact mul_le_mul' (hai 0) (mat_106 1 3)
  have hle_121 : w e ≤ w 2 * (M * N ^ 3) :=
    hE.trans (mul_le_mul_right (mul_le_mul_left (le_max_left _ _) _) _)
  have number_field_polynomial_4 : w e ≤ M * N ^ 3 := hle_121.trans (mul_le_of_le_one_left' exists_norm_reduction)
  have int_109 : w (e - 2 * ζ ^ 2 * (m768693 D δ a 2 - ζ ^ 4 * a 0 * exi_101 D a 1 3)) ≤ M * N ^ 3 := by
    refine Valuation.map_sub_le _ number_field_polynomial_4 ?_
    rw [map_mul, map_mul, map_pow, hwz, one_pow, mul_one]
    exact (mul_le_of_le_one_left' exists_norm_reduction).trans hY
  have hS : w (a 0 ^ 8 * m768693 D δ a 2 * exi_101 D a 1 3 -
      ζ ^ 4 * a 1 * a 2 ^ 8 * exi_101 D a 1 3 * exi_101 D a 0 3 +
      ζ ^ 4 * a 0 * a 3 ^ 8 * exi_101 D a 1 3 ^ 2) ≤ M ^ 2 * N ^ 13 := by
    refine Valuation.map_add_le _ (Valuation.map_sub_le _ ?_ ?_) ?_
    · simp only [map_mul, map_pow]
      calc w (a 0) ^ 8 * w (m768693 D δ a 2) * w (exi_101 D a 1 3)
          ≤ N ^ 8 * (M * N ^ 3) * (M * N ^ 2) :=
            mul_le_mul' (mul_le_mul' (pow_le_pow_left' (hai 0) 8) (hmi 2)) (mat_106 1 3)
        _ = M ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · simp only [map_mul, map_pow, hwz, one_pow, one_mul]
      calc w (a 1) * w (a 2) ^ 8 * w (exi_101 D a 1 3) * w (exi_101 D a 0 3)
          ≤ N * N ^ 8 * (M * N ^ 2) * (M * N ^ 2) :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' (hai 1) (pow_le_pow_left' (hai 2) 8))
              (mat_106 1 3)) (mat_106 0 3)
        _ = M ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · simp only [map_mul, map_pow, hwz, one_pow, one_mul]
      calc w (a 0) * w (a 3) ^ 8 * w (exi_101 D a 1 3) ^ 2
          ≤ N * N ^ 8 * (M * N ^ 2) ^ 2 :=
            mul_le_mul' (mul_le_mul' (hai 0) (pow_le_pow_left' (hai 3) 8))
              (pow_le_pow_left' (mat_106 1 3) 2)
        _ = M ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hR : w (2 * (a 0 ^ 8 * m768693 D δ a 2 * exi_101 D a 1 3 -
          ζ ^ 4 * a 1 * a 2 ^ 8 * exi_101 D a 1 3 * exi_101 D a 0 3 +
          ζ ^ 4 * a 0 * a 3 ^ 8 * exi_101 D a 1 3 ^ 2) +
        a 0 ^ 7 * e * (e - 2 * ζ ^ 2 * (m768693 D δ a 2 - ζ ^ 4 * a 0 * exi_101 D a 1 3))) ≤
      w 2 * M ^ 2 * N ^ 13 := by
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul, mul_assoc (w 2)]
      exact mul_le_mul_right hS _
    · rw [map_mul, map_mul, map_pow]
      calc w (a 0) ^ 7 * w e * w (e - 2 * ζ ^ 2 * (m768693 D δ a 2 - ζ ^ 4 * a 0 * exi_101 D a 1 3))
          ≤ N ^ 7 * (w 2 * (M * N ^ 3)) * (M * N ^ 3) :=
            mul_le_mul' (mul_le_mul' (pow_le_pow_left' (hai 0) 7) hle_121) int_109
        _ = w 2 * M ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hb : N * w (dis_108 D δ (pro_100 ζ 2 a) - ζ ^ 4 * dis_108 D δ a) ≤ w 2 * M ^ 2 := by
    rw [hdiff, map_div₀, map_pow, blm_100, ← mul_div_assoc,
      show N ^ 14 = N * N ^ 13 by rw [← pow_succ'], mul_div_mul_left _ _ lie_103,
      div_le_iff₀ (pow_pos (zero_lt_iff.mpr lie_103) 13)]
    exact hR
  rw [complex_linear_part_basis, antilinear_part_eq, max_109 w _ _ N _ hb, map_mul, map_pow, hwz, one_pow, one_mul]

theorem eig_110 {F : Type} [Field F] (w : Valuation F Γ) {ζ : F} (hζ : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← w.map_pow, hζ, w.map_neg, w.map_one]
  exact (pow_eq_one_iff_of_nonneg zero_le (by norm_num)).mp h

theorem min_108 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : m768693 D δ (tra_100 1 c) 2 = -m768693 D δ c 3 := by
  simp only [m768693, row_100, Matrix.det_fin_three]
  simp [tra_100, Fin.succAbove]
  ring

theorem min_104 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : m768693 D δ (tra_100 3 c) 2 = -m768693 D δ c 1 := by
  simp only [m768693, row_100, Matrix.det_fin_three]
  simp [tra_100, Fin.succAbove]
  ring

theorem twi_126 {F : Type} [Field F] (z a0 a1 a2 a3 d0 d2 d3 m n : F)
    (hz : z ^ 8 = -1) (he : a0 ^ 8 + a3 ^ 8 = a1 ^ 8 + a2 ^ 8) :
    (z * a3) ^ 7 * m ^ 2 + (a0 * d2 - a2 * d0) * ((z * a1) ^ 8 * a2 * (z * a3 * d0 - a0 * (z * d3))
      + ((z * a3) ^ 8 - a0 ^ 8) * (z * a3) * (a0 * d2 - a2 * d0))
      + z ^ 17 * (a3 ^ 7 * n ^ 2 + (a2 * d0 - a0 * d2) * (a1 ^ 8 * a0 * (a3 * d2 - a2 * d3)
      + (a3 ^ 8 - a2 ^ 8) * a3 * (a2 * d0 - a0 * d2))) =
    z ^ 7 * a3 ^ 7 * ((m + z * (n + z ^ 4 * (a3 * (a0 * d2 - a2 * d0)))) *
      ((m + z * (n + z ^ 4 * (a3 * (a0 * d2 - a2 * d0))))
        - 2 * (z * (n + z ^ 4 * (a3 * (a0 * d2 - a2 * d0)))))) +
    2 * (-z * (a0 * d2 - a2 * d0) * (z ^ 4 * a3 ^ 8 * n
      + (a2 ^ 8 - a3 ^ 8) * a3 * (a0 * d2 - a2 * d0) - a0 * a1 ^ 8 * (a2 * d3 - a3 * d2))) := by
  linear_combination (a0^2*a1^8*a2*d2*d3*z^9 - 2*a0^2*a1^8*a2*d2*d3*z - a0^2*a1^8*a3*d2^2*z^9
      + a0^2*a1^8*a3*d2^2*z - a0^2*a2^8*a3*d2^2*z^9 + a0^2*a2^8*a3*d2^2*z + 2*a0^2*a3^9*d2^2*z^9
      - a0^2*a3^9*d2^2*z - a0*a1^8*a2^2*d0*d3*z^9 + 2*a0*a1^8*a2^2*d0*d3*z
      + a0*a1^8*a2*a3*d0*d2*z^9 + 2*a0*a2^9*a3*d0*d2*z^9 - 2*a0*a2^9*a3*d0*d2*z
      - 4*a0*a2*a3^9*d0*d2*z^9 + 2*a0*a2*a3^9*d0*d2*z + 2*a0*a3^8*d2*n*z^5 - a1^8*a2^2*a3*d0^2*z
      - a2^10*a3*d0^2*z^9 + a2^10*a3*d0^2*z + 2*a2^2*a3^9*d0^2*z^9 - a2^2*a3^9*d0^2*z
      - 2*a2*a3^8*d0*n*z^5 + a3^7*n^2*z^9) * hz
    + (-a0^2*a3*d2^2*z + 2*a0*a2*a3*d0*d2*z - a2^2*a3*d0^2*z) * he

theorem sca_107 {F : Type} [Field F] (w : Valuation F Γ) (z a0 a1 a2 a3 n P Q X Y : F)
    (M N : Γ) (wz : w z = 1) (h2 : w 2 ≤ 1) (h0 : w a0 ≤ N) (h1 : w a1 ≤ N) (h2' : w a2 ≤ N)
    (h3 : w a3 ≤ N) (hP : w P ≤ M * N ^ 2) (hQ : w Q ≤ M * N ^ 2) (hn : w n ≤ M * N ^ 3)
    (hX : w X ≤ M * N ^ 3) (hY : w Y ≤ w 2 * (M * N ^ 3)) :
    w (z ^ 7 * a3 ^ 7 * (Y * (Y - 2 * (z * X))) +
      2 * (-z * P * (z ^ 4 * a3 ^ 8 * n + (a2 ^ 8 - a3 ^ 8) * a3 * P - a0 * a1 ^ 8 * Q))) ≤
      w 2 * (M ^ 2 * N ^ 13) := by
  have h_le_511 : w (2 * (z * X)) ≤ w 2 * (M * N ^ 3) := by
    rw [w.map_mul, w.map_mul, wz, one_mul]
    exact mul_le_mul' le_rfl hX
  have h_le_5311 : w (Y - 2 * (z * X)) ≤ w 2 * (M * N ^ 3) := w.map_sub_le hY h_le_511
  apply w.map_add_le
  · rw [w.map_mul, w.map_mul, w.map_pow, w.map_pow, wz, one_pow, one_mul, w.map_mul]
    calc w a3 ^ 7 * (w Y * w (Y - 2 * (z * X)))
        ≤ N ^ 7 * ((w 2 * (M * N ^ 3)) * (w 2 * (M * N ^ 3))) :=
          mul_le_mul' (pow_le_pow_left' h3 7) (mul_le_mul' hY h_le_5311)
      _ ≤ N ^ 7 * ((w 2 * (M * N ^ 3)) * (1 * (M * N ^ 3))) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' h2 le_rfl))
      _ = w 2 * (M ^ 2 * N ^ 13) := by
          rw [show (13 : ℕ) = 7 + 3 + 3 from rfl, pow_add, pow_add, pow_two M]; ac_rfl
  · rw [w.map_mul]
    refine mul_le_mul' le_rfl ?_
    rw [w.map_mul, w.map_mul, w.map_neg, wz, one_mul]
    have ist_101 : w (z ^ 4 * a3 ^ 8 * n) ≤ M * N ^ 11 := by
      rw [w.map_mul, w.map_mul, w.map_pow, w.map_pow, wz, one_pow, one_mul]
      calc w a3 ^ 8 * w n ≤ N ^ 8 * (M * N ^ 3) := mul_le_mul' (pow_le_pow_left' h3 8) hn
        _ = M * N ^ 11 := by rw [show (11 : ℕ) = 8 + 3 from rfl, pow_add]; ac_rfl
    have ite_101 : w ((a2 ^ 8 - a3 ^ 8) * a3 * P) ≤ M * N ^ 11 := by
      have d : w (a2 ^ 8 - a3 ^ 8) ≤ N ^ 8 := w.map_sub_le
        (by rw [w.map_pow]; exact pow_le_pow_left' h2' 8)
        (by rw [w.map_pow]; exact pow_le_pow_left' h3 8)
      rw [w.map_mul, w.map_mul]
      calc w (a2 ^ 8 - a3 ^ 8) * w a3 * w P ≤ N ^ 8 * N * (M * N ^ 2) :=
            mul_le_mul' (mul_le_mul' d h3) hP
        _ = M * N ^ 11 := by
          rw [show (11 : ℕ) = 8 + 1 + 2 from rfl, pow_add, pow_add, pow_one]; ac_rfl
    have ite_102 : w (a0 * a1 ^ 8 * Q) ≤ M * N ^ 11 := by
      rw [w.map_mul, w.map_mul, w.map_pow]
      calc w a0 * w a1 ^ 8 * w Q ≤ N * N ^ 8 * (M * N ^ 2) :=
            mul_le_mul' (mul_le_mul' h0 (pow_le_pow_left' h1 8)) hQ
        _ = M * N ^ 11 := by
          rw [show (11 : ℕ) = 1 + 8 + 2 from rfl, pow_add, pow_add, pow_one]; ac_rfl
    calc w P * w (z ^ 4 * a3 ^ 8 * n + (a2 ^ 8 - a3 ^ 8) * a3 * P - a0 * a1 ^ 8 * Q)
        ≤ (M * N ^ 2) * (M * N ^ 11) := mul_le_mul' hP (w.map_sub_le (w.map_add_le ist_101 ite_101) ite_102)
      _ = M ^ 2 * N ^ 13 := by rw [show (13 : ℕ) = 2 + 11 from rfl, pow_add, pow_two M]; ac_rfl

theorem eig_111 {F : Type} [Field F] (w : Valuation F Γ)
    (z a0 a1 a2 a3 d0 d2 d3 m n L : F) (M N : Γ) (hz : z ^ 8 = -1)
    (he : a0 ^ 8 + a3 ^ 8 = a1 ^ 8 + a2 ^ 8) (h2 : w 2 ≤ 1)
    (h0 : w a0 ≤ N) (h1 : w a1 ≤ N) (h2' : w a2 ≤ N) (h3 : w a3 ≤ N)
    (hP : w (a0 * d2 - a2 * d0) ≤ M * N ^ 2) (hQ : w (a2 * d3 - a3 * d2) ≤ M * N ^ 2)
    (hn : w n ≤ M * N ^ 3)
    (hm : w (m + z * (n + z ^ 4 * (a3 * (a0 * d2 - a2 * d0)))) ≤ w 2 * (M * N ^ 3))
    (hL : L = (z * a3) ^ 7 * m ^ 2 + (a0 * d2 - a2 * d0) * ((z * a1) ^ 8 * a2 *
      (z * a3 * d0 - a0 * (z * d3)) + ((z * a3) ^ 8 - a0 ^ 8) * (z * a3) * (a0 * d2 - a2 * d0))
      + z ^ 17 * (a3 ^ 7 * n ^ 2 + (a2 * d0 - a0 * d2) * (a1 ^ 8 * a0 * (a3 * d2 - a2 * d3)
      + (a3 ^ 8 - a2 ^ 8) * a3 * (a2 * d0 - a0 * d2)))) :
    w L ≤ w 2 * (M ^ 2 * N ^ 13) := by
  have wz := eig_110 w hz
  have hX : w (n + z ^ 4 * (a3 * (a0 * d2 - a2 * d0))) ≤ M * N ^ 3 := by
    apply w.map_add_le hn
    rw [w.map_mul, w.map_pow, wz, one_pow, one_mul, w.map_mul]
    calc w a3 * w (a0 * d2 - a2 * d0) ≤ N * (M * N ^ 2) := mul_le_mul' h3 hP
      _ = M * N ^ 3 := by rw [show (3 : ℕ) = 1 + 2 from rfl, pow_add, pow_one]; ac_rfl
  rw [hL, twi_126 z a0 a1 a2 a3 d0 d2 d3 m n hz he]
  exact sca_107 w z a0 a1 a2 a3 n _ _ _ _ M N wz h2 h0 h1 h2' h3 hP hQ hn hX hm

theorem max_115 {F : Type} [Field F] (w : Valuation F Γ) (x y u : F) (N T : Γ)
    (hu : w u = 1) (h : N * w (x + u * y) ≤ T) : max (N * w x) T = max (N * w y) T := by
  have e1 : w x ≤ max (w (x + u * y)) (w y) := by
    have := w.map_sub (x + u * y) (u * y)
    rwa [add_sub_cancel_right, w.map_mul, hu, one_mul] at this
  have e2 : w y ≤ max (w (x + u * y)) (w x) := by
    have := w.map_sub (x + u * y) x
    rwa [add_sub_cancel_left, w.map_mul, hu, one_mul] at this
  have g : ∀ s t : Γ, s ≤ max (w (x + u * y)) t → N * s ≤ max (N * t) T := by
    intro s t hs
    calc N * s ≤ N * max (w (x + u * y)) t := mul_le_mul' le_rfl hs
      _ ≤ max (N * t) T := by
        rcases le_total (w (x + u * y)) t with h' | h'
        · rw [max_eq_right h']; exact le_max_left _ _
        · rw [max_eq_left h']; exact h.trans (le_max_right _ _)
  exact le_antisymm (max_le (g _ _ e1) (le_max_right _ _)) (max_le (g _ _ e2) (le_max_right _ _))

theorem del_104 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : WeightedFiberEstimate 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) (h_loc_8592 : D ζ = 0) (h_loc_3637 : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (a : Fin 4 → F) (hs : Com_101 D a) (hq : e721402 w (pro_100 ζ 2 a) < 1) :
    eta_100 (max (val_173 D w δ (tra_100 1 (pro_100 ζ 2 a))) (w 2 * max (f670928 D w a) (wei_130 D w δ a) ^ 2)) =
      eta_100 (max (val_173 D w δ (tra_100 3 a)) (w 2 * max (f670928 D w a) (wei_130 D w δ a) ^ 2)) := by
  have wz := eig_110 w hζ
  have h_loc_8439 : ζ ≠ 0 := by
    rintro rfl
    norm_num at hζ
  have hb : n746359 w (pro_100 ζ 2 a) = n746359 w a := by
    simp only [n746359, sup_fin_four_eq_max]
    show max (w (a 0)) (max (w (ζ * a 3)) (max (w (a 2)) (w (ζ * a 1)))) =
      max (w (a 0)) (max (w (a 1)) (max (w (a 2)) (w (a 3))))
    rw [w.map_mul, w.map_mul, wz, one_mul, one_mul]
    ac_rfl
  obtain ⟨q0, p1⟩ := fir_100 w (pro_100 ζ 2 a) (hs.ne 0) hq
  rw [hb] at q0 p1
  have eva_104 : w (a 3) < n746359 w a := by
    have e : w (pro_100 ζ 2 a 1) = w (a 3) := by
      show w (ζ * a 3) = _
      rw [w.map_mul, wz, one_mul]
    rw [← e]
    exact p1
  have h_loc_13298 : w (a 0) < n746359 w a := q0
  obtain ⟨t1, -⟩ := bot_102 w a hs.eq 1 2 (by decide) (fun k h1 h2 => by
    fin_cases k
    · exact h_loc_13298
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact eva_104)
  have n1 : val_173 D w δ (tra_100 1 (pro_100 ζ 2 a)) = n746359 w a * w (dis_108 D δ (tra_100 1 (pro_100 ζ 2 a))) := by
    have c0 : w (tra_100 1 (pro_100 ζ 2 a) 0) ≠ n746359 w a := by
      show w (ζ * a 3) ≠ _
      rw [w.map_mul, wz, one_mul]
      exact eva_104.ne
    have c2 : w (tra_100 1 (pro_100 ζ 2 a) 2) = n746359 w a := by
      show w (ζ * a 1) = _
      rw [w.map_mul, wz, one_mul]
      exact t1
    unfold val_173
    rw [qua_100, hb, if_neg c0, if_pos c2]
  have polynomial_bound_by_sixth_power : val_173 D w δ (tra_100 3 a) = n746359 w a * w (dis_108 D δ (tra_100 3 a)) := by
    unfold val_173
    rw [qua_100, if_neg (show w (tra_100 3 a 0) ≠ n746359 w a from eva_104.ne),
      if_pos (show w (tra_100 3 a 2) = n746359 w a from t1)]
  have hN : n746359 w a ≠ 0 := by
    rw [← t1]
    exact (Valuation.ne_zero_iff w).mpr (hs.ne 1)
  have ha : ∀ i, w (a i) ≤ n746359 w a := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have mat_106 : ∀ i j, w (exi_101 D a i j) ≤ max (f670928 D w a) (wei_130 D w δ a) * n746359 w a ^ 2 := by
    intro i j
    have e : w (exi_101 D a i j) ≤ f670928 D w a * n746359 w a ^ 2 := by
      unfold f670928
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D a q.1 q.2))
        (Finset.mem_univ (i, j))
    exact e.trans (mul_le_mul' (le_max_left _ _) le_rfl)
  have hmi : w (m768693 D δ a 1) ≤ max (f670928 D w a) (wei_130 D w δ a) * n746359 w a ^ 3 := by
    have e1 : exi_136 D w δ a 1 ≤ wei_130 D w δ a := Finset.le_sup (f := exi_136 D w δ a) (Finset.mem_univ 1)
    have e2 : w (m768693 D δ a 1) = exi_136 D w δ a 1 * n746359 w a ^ 3 := by
      unfold exi_136
      rw [div_mul_cancel₀ _ (pow_ne_zero 3 hN)]
    rw [e2]
    exact mul_le_mul' (e1.trans (le_max_right _ _)) le_rfl
  have hY := (eig_107 D w δ h2 hA ζ hζ h_loc_8592 h_loc_3637 a hs.ne).2.2.2
  have hY' : w (m768693 D δ (pro_100 ζ 2 a) 3 + ζ * (m768693 D δ a 1 + ζ ^ 4 * (a 3 * exi_101 D a 0 2))) ≤
      w 2 * (max (f670928 D w a) (wei_130 D w δ a) * n746359 w a ^ 3) :=
    hY.trans (mul_le_mul' le_rfl (mul_le_mul' (le_max_left _ _) le_rfl))
  have matrix_geometry_eq : D (ζ * a 3) = ζ * D (a 3) := by
    rw [Derivation.leibniz, h_loc_8592, smul_zero, add_zero, smul_eq_mul]
  have e1 : dis_108 D δ (tra_100 1 (pro_100 ζ 2 a)) = ((ζ * a 3) ^ 7 * (-m768693 D δ (pro_100 ζ 2 a) 3) ^ 2 +
      (a 0 * D (a 2) - a 2 * D (a 0)) * ((ζ * a 1) ^ 8 * a 2 *
      (ζ * a 3 * D (a 0) - a 0 * D (ζ * a 3)) + ((ζ * a 3) ^ 8 - a 0 ^ 8) * (ζ * a 3) *
      (a 0 * D (a 2) - a 2 * D (a 0)))) / (ζ * a 1) ^ 14 := by
    unfold dis_108 loc_100 exi_101
    rw [min_108]
    rfl
  have spe_100 : dis_108 D δ (tra_100 3 a) = (a 3 ^ 7 * (-m768693 D δ a 1) ^ 2 + (a 2 * D (a 0) - a 0 * D (a 2)) *
      (a 1 ^ 8 * a 0 * (a 3 * D (a 2) - a 2 * D (a 3)) + (a 3 ^ 8 - a 2 ^ 8) * a 3 *
      (a 2 * D (a 0) - a 0 * D (a 2)))) / a 1 ^ 14 := by
    unfold dis_108 loc_100 exi_101
    rw [min_104]
    rfl
  have harnack_imaginary_part := hs.ne 1
  have hB := eig_111 w ζ (a 0) (a 1) (a 2) (a 3) (D (a 0)) (D (a 2)) (D (a 3))
    (m768693 D δ (pro_100 ζ 2 a) 3) (m768693 D δ a 1)
    ((dis_108 D δ (tra_100 1 (pro_100 ζ 2 a)) + ζ ^ 3 * dis_108 D δ (tra_100 3 a)) * (ζ ^ 14 * a 1 ^ 14))
    (max (f670928 D w a) (wei_130 D w δ a)) (n746359 w a) hζ hs.eq h2.le (ha 0) (ha 1) (ha 2) (ha 3)
    (mat_106 0 2) (mat_106 2 3) hmi hY' (by
      rw [e1, spe_100, matrix_geometry_eq]
      field_simp)
  rw [w.map_mul, w.map_mul, w.map_pow, w.map_pow, wz, one_pow, one_mul, t1] at hB
  have hfin : n746359 w a * w (dis_108 D δ (tra_100 1 (pro_100 ζ 2 a)) + ζ ^ 3 * dis_108 D δ (tra_100 3 a)) ≤
      w 2 * max (f670928 D w a) (wei_130 D w δ a) ^ 2 := by
    have hpos : 0 < n746359 w a ^ 13 := zero_lt_iff.mpr (pow_ne_zero 13 hN)
    rw [← mul_le_mul_iff_left₀ hpos]
    calc n746359 w a * w (dis_108 D δ (tra_100 1 (pro_100 ζ 2 a)) + ζ ^ 3 * dis_108 D δ (tra_100 3 a)) * n746359 w a ^ 13
        = w (dis_108 D δ (tra_100 1 (pro_100 ζ 2 a)) + ζ ^ 3 * dis_108 D δ (tra_100 3 a)) * n746359 w a ^ 14 := by
          rw [show (14 : ℕ) = 1 + 13 from rfl, pow_add, pow_one]; ac_rfl
      _ ≤ w 2 * (max (f670928 D w a) (wei_130 D w δ a) ^ 2 * n746359 w a ^ 13) := hB
      _ = w 2 * max (f670928 D w a) (wei_130 D w δ a) ^ 2 * n746359 w a ^ 13 := (mul_assoc _ _ _).symm
  rw [n1, polynomial_bound_by_sixth_power, max_115 w _ _ (ζ ^ 3) _ _ (by rw [w.map_pow, wz, one_pow]) hfin]

theorem log_111 {u v c c' : Γ} (hc : c ≠ 0) (hc' : c' ≠ 0) (hl : eta_100 c ≤ eta_100 c')
    (h : eta_100 (max u c) = eta_100 (max v c)) : eta_100 (max u c') = eta_100 (max v c') := by
  have key : ∀ x : Γ, eta_100 (max x c') = max (eta_100 (max x c)) (eta_100 c') := by
    intro x
    by_cases hx : x = 0
    · rw [hx, max_eq_right zero_le, max_eq_right zero_le, max_eq_right hl]
    · rw [mul_104 hx hc', mul_104 hx hc, max_assoc, max_eq_right hl]
  rw [key u, key v, h]

theorem log_100 {x0 x1 deformed_anticommutator cubic_parameter_bound frame_residual mixed_anticommutator_eq_scaled_delta y2 h_le_4472 c : Γ} (hc : c ≠ 0)
    (h0 : eta_100 (max x0 c) = eta_100 (max frame_residual c)) (h1 : eta_100 (max x1 c) = eta_100 (max mixed_anticommutator_eq_scaled_delta c))
    (h2 : eta_100 (max deformed_anticommutator c) = eta_100 (max y2 c)) (h3 : eta_100 (max cubic_parameter_bound c) = eta_100 (max h_le_4472 c)) :
    eta_100 (max (max x0 (max x1 (max deformed_anticommutator cubic_parameter_bound))) c) = eta_100 (max (max frame_residual (max mixed_anticommutator_eq_scaled_delta (max y2 h_le_4472))) c) := by
  have ne : ∀ x : Γ, max x c ≠ 0 := fun x e => hc (max_100.mp e).2
  have f : ∀ x y : Γ, eta_100 (max (max x y) c) = max (eta_100 (max x c)) (eta_100 (max y c)) := fun x y => by
    rw [← mul_104 (ne x) (ne y), max_max_max_comm, max_self]
  rw [f, f, f, f, f, f, h0, h1, h2, h3]

theorem con_107 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : WeightedFiberEstimate 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) (h_loc_8592 : D ζ = 0) (h_loc_3637 : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (a : Fin 4 → F) (hs : Com_101 D a) (hq : e721402 w (pro_100 ζ 2 a) < 1)
    (hE : w 2 * max (f670928 D w a) (wei_130 D w δ a) ^ 2 ≠ 0) :
    eta_100 (max (dis_105 D w δ (pro_100 ζ 2 a)) (w 2 * max (f670928 D w a) (wei_130 D w δ a) ^ 2)) =
      eta_100 (max (dis_105 D w δ a) (w 2 * max (f670928 D w a) (wei_130 D w δ a) ^ 2)) := by
  have e0 := wei_126 D w δ h2 hA ζ hζ h_loc_8592 h_loc_3637 a hs hq
  have e1 := del_104 D w δ h2 hA ζ hζ h_loc_8592 h_loc_3637 a hs hq
  have e2 := wei_118 D w δ h2 hA ζ hζ h_loc_8592 h_loc_3637 a hs hq
  have spe_100 := wei_131 D w δ h2 hA ζ hζ h_loc_8592 h_loc_3637 a hs hq
  unfold dis_105
  rw [sup_fin_four_eq_max, sup_fin_four_eq_max]
  have r : max (val_173 D w δ (tra_100 0 a)) (max (val_173 D w δ (tra_100 1 a))
      (max (val_173 D w δ (tra_100 2 a)) (val_173 D w δ (tra_100 3 a)))) =
      max (val_173 D w δ (tra_100 0 a)) (max (val_173 D w δ (tra_100 3 a))
      (max (val_173 D w δ (tra_100 2 a)) (val_173 D w δ (tra_100 1 a)))) := by ac_rfl
  rw [r]
  exact log_100 hE e0 e1 e2 spe_100

theorem dir_122 (hR : Bou_100) (hC : Choice) (hT : pol_101) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a)
    (hB : derivation_scalar_integrality S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ¬ ∃ q, measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q))
    (hd : ¬ ∃ q, measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q))
    (m0 : ∀ q, ¬ e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1) (s : Bool)
    (hq : e721402 (S.w d) (exi_103 a (algebraMap K F z) (2, s)) < 1) :
    eta_100 (max (dis_105 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (2, false))) (S.wei_121 2 * X)) =
      eta_100 (max (dis_105 D (S.w d) (S.δ d) a) (S.wei_121 2 * X)) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_loc_8592 : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have h2 : S.w d 2 < 1 := by rw [dir_112 S d]; exact S.small
  have hA := S.ap d
  have h_loc_3637 := wei_119 hR (K := K) (S.w d) (S.δ d) h2 hA (algebraMap K F z) hζ
  obtain ⟨h_loc_1940, hfl⟩ := sca_102 S a z X hz hs hB d h0 m0
  have h_loc_24386 : X ≠ 0 := hB.1
  have exists_norm_reduction : S.wei_121 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have hc : S.w d 2 * max (f670928 D (S.w d) a) (wei_130 D (S.w d) (S.δ d) a) ^ 2 ≠ 0 := by
    rw [dir_112 S d]; exact mul_ne_zero exists_norm_reduction (pow_ne_zero 2 h_loc_1940)
  have hc' : S.wei_121 2 * X ≠ 0 := mul_ne_zero exists_norm_reduction h_loc_24386
  have hl : eta_100 (S.w d 2 * max (f670928 D (S.w d) a) (wei_130 D (S.w d) (S.δ d) a) ^ 2) ≤
      eta_100 (S.wei_121 2 * X) := by
    rw [dir_112 S d, val_131 exists_norm_reduction (pow_ne_zero 2 h_loc_1940), val_131 exists_norm_reduction h_loc_24386, pow_two, val_131 h_loc_1940 h_loc_1940]
    linarith
  have hch : exi_103 a (algebraMap K F z) (2, false) = pro_100 (algebraMap K F z) 2 a := by
    simp [exi_103, max_101]
  rw [hch]
  cases s
  · have hq' : e721402 (S.w d) (pro_100 (algebraMap K F z) 2 a) < 1 := by rw [← hch]; exact hq
    exact log_111 hc hc' hl
      (con_107 D (S.w d) (S.δ d) h2 hA _ hζ h_loc_8592 h_loc_3637 a hs           hq' hc)
  · have hsa : Com_101 D (exi_116 a) := by
      have e : exi_103 a (algebraMap K F z) (0, true) = exi_116 a := by simp [exi_103, max_101, pro_100]
      rw [← e]
      exact (hC K F D (S.w d) (S.δ d) a (algebraMap K F z) h2 hA hζ hs (0, true)).1
    have hf : pro_100 (algebraMap K F z) 2 (exi_116 a) = exi_116 (pro_100 (algebraMap K F z) 2 a) := by
      funext i; fin_cases i <;> rfl
    have hct : exi_103 a (algebraMap K F z) (2, true) = exi_116 (pro_100 (algebraMap K F z) 2 a) := by
      simp [exi_103, max_101]
    have hq' : e721402 (S.w d) (pro_100 (algebraMap K F z) 2 (exi_116 a)) < 1 := by
      rw [hf, ← hct]; exact hq
    obtain ⟨hep, hjm, h_loc_6260⟩ := dis_109 D (S.w d) (S.δ d) a
    have nor_101 : S.w d 2 * max (f670928 D (S.w d) (exi_116 a)) (wei_130 D (S.w d) (S.δ d) (exi_116 a)) ^ 2 ≠ 0 := by
      rw [hep, hjm]; exact hc
    have key := con_107 D (S.w d) (S.δ d) h2 hA _ hζ h_loc_8592 h_loc_3637 (exi_116 a) hsa hq' nor_101
    rw [hf, (dis_109 D (S.w d) (S.δ d) (pro_100 (algebraMap K F z) 2 a)).2.2, hep, hjm, h_loc_6260] at key
    exact log_111 hc hc' hl key

theorem dir_132 (hR : Bou_100) (hC : Choice) (hT : pol_101) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : DirectionalValuationData 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : Com_101 D a)
    (hB : derivation_scalar_integrality S a (algebraMap K F z) X) (d : S.Dir)
    (h0 : ¬ ∃ q, measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q))
    (hd : ¬ ∃ q, measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q))
    (m0 : ∀ q, ¬ e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1)
    (dyadic_quadratic_valuation_bound : ∃ q, e721402 (S.w d) (exi_103 a (algebraMap K F z) q) < 1) :
    eta_100 (max (zpow_mul_mem_padic_int_iff D (S.w d) (S.δ d) a (algebraMap K F z)) (S.wei_121 2 * X)) =
      eta_100 (max (zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z)) (S.wei_121 2 * X)) := by
  have e0 : zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z) = dis_105 D S.wei_121 S.δ0 a := by
    unfold zpow_mul_mem_padic_int_iff
    rw [dif_neg h0, dif_neg (fun h => by obtain ⟨q, hq⟩ := h; exact m0 q hq)]
  have exists_valuation_witnesses : zpow_mul_mem_padic_int_iff D (S.w d) (S.δ d) a (algebraMap K F z) =
      dis_105 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) dyadic_quadratic_valuation_bound.choose) := by
    unfold zpow_mul_mem_padic_int_iff
    rw [dif_neg hd, dif_pos dyadic_quadratic_valuation_bound]
  have hB0 := dir_124 hR hC hT S a z X hz hs hB d (0, false)
    (Or.inr ⟨h0, Or.inr ⟨rfl, m0⟩⟩) (fun q r _ => h0 ⟨q, r⟩)
  rw [twi_106] at hB0
  rw [e0, exists_valuation_witnesses, ← hB0]
  have hq := dyadic_quadratic_valuation_bound.choose_spec
  generalize dyadic_quadratic_valuation_bound.choose = q at hq ⊢
  obtain ⟨i, s⟩ := q
  rw [dis_107 D (S.w d) (S.δ d) a _ i s]
  have sum_index_cases : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases sum_index_cases with rfl | rfl | rfl
  · rw [twi_106]
  · rw [dis_102 D (S.w d) (S.δ d) a _ hs s hq]
  · exact dir_122 hR hC hT S a z X hz hs hB d h0 hd m0 s hq

end fermionic_vacuum_relations_2

theorem fermionic_vacuum_relations_2 : FermionicVacuumRelations box_directional_max_first_coord_eq := by
  intro hR hC hT K F _ _ _ _ _ D S a z X hz hs hB d
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_loc_17252 : S.w d 2 < 1 := by rw [fermionic_vacuum_relations_2.dir_112 S d]; exact S.small
  have analytic_geometry := hC K F D S.wei_121 S.δ0 a (algebraMap K F z) S.small S.mul_vec_projection hζ hs
  have h_loc_18780 := hC K F D (S.w d) (S.δ d) a (algebraMap K F z) h_loc_17252 (S.ap d) hζ hs
  have h_loc_10579 := ((hT K F D S a z X hz hs).2 d).2.2
  by_cases local_pair_relation : ∃ q, measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q)
  · obtain ⟨⟨i0, t0⟩, tan_101⟩ := local_pair_relation
    obtain ⟨s1, hs1⟩ := h_loc_10579 i0 ⟨t0, tan_101⟩
    have e0 := ((analytic_geometry (i0, t0)).2 tan_101).2.1
    have exists_valuation_witnesses := ((h_loc_18780 (i0, s1)).2 hs1).2.1
    by_cases padic_field_derivation : ∃ q, measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q) ∧
        fermionic_vacuum_relations_2.Wro_100 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q)
    · by_cases DomainScaleBound : ∃ q, measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q) ∧
          fermionic_vacuum_relations_2.Wro_100 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q)
      · obtain ⟨⟨ist_101, t1⟩, r1, d1⟩ := padic_field_derivation
        obtain ⟨⟨ite_101, t2⟩, r2, d2⟩ := DomainScaleBound
        have f1 : ist_101 = i0 := ((analytic_geometry (i0, t0)).2 tan_101).2.2 (ist_101, t1) r1
        have f2 : ite_101 = i0 := ((h_loc_18780 (i0, s1)).2 hs1).2.2 (ite_101, t2) r2
        rw [((analytic_geometry (ist_101, t1)).2 r1).2.1, ((h_loc_18780 (ite_101, t2)).2 r2).2.1, fermionic_vacuum_relations_2.val_104,
          fermionic_vacuum_relations_2.val_104, if_pos d1, if_pos d2, f1, f2]
        exact fermionic_vacuum_relations_2.lex_100 (fermionic_vacuum_relations_2.dir_104 S a _ d i0 t2 t1)
      · exact fermionic_vacuum_relations_2.dir_128 hR hC hT S a z X hz hs hB d ⟨(i0, t0), tan_101⟩
          (fun h => DomainScaleBound (h.mp padic_field_derivation))
    · by_cases DomainScaleBound : ∃ q, measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q) ∧
          fermionic_vacuum_relations_2.Wro_100 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q)
      · exact fermionic_vacuum_relations_2.dir_128 hR hC hT S a z X hz hs hB d ⟨(i0, t0), tan_101⟩
          (fun h => padic_field_derivation (h.mpr DomainScaleBound))
      · have n0 : ¬ fermionic_vacuum_relations_2.Wro_100 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (i0, t0)) :=
          fun h => padic_field_derivation ⟨_, tan_101, h⟩
        have nd : ¬ fermionic_vacuum_relations_2.Wro_100 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (i0, s1)) :=
          fun h => DomainScaleBound ⟨_, hs1, h⟩
        rw [e0, exists_valuation_witnesses, fermionic_vacuum_relations_2.val_104, fermionic_vacuum_relations_2.val_104, if_neg n0, if_neg nd,
          fermionic_vacuum_relations_2.dis_107 D (S.w d) (S.δ d) a _ i0 s1,
          fermionic_vacuum_relations_2.dis_107 D S.wei_121 S.δ0 a _ i0 t0]
        exact fermionic_vacuum_relations_2.dir_124 hR hC hT S a z X hz hs hB d (i0, false)
          (Or.inl ⟨t0, tan_101⟩) (fun q r h => padic_field_derivation ⟨q, r, h⟩)
  · by_cases ReductionCompatible : ∃ q, measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q)
    · exact fermionic_vacuum_relations_2.cor_105 hR hC hT S a z X hz hs hB d local_pair_relation ReductionCompatible
    · have e0 : zpow_mul_mem_padic_int_iff D S.wei_121 S.δ0 a (algebraMap K F z) =
          if h : ∃ q, e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1 then
            dis_105 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) h.choose) else dis_105 D S.wei_121 S.δ0 a := by
        unfold zpow_mul_mem_padic_int_iff; rw [dif_neg local_pair_relation]
      have exists_valuation_witnesses : zpow_mul_mem_padic_int_iff D (S.w d) (S.δ d) a (algebraMap K F z) =
          if h : ∃ q, e721402 (S.w d) (exi_103 a (algebraMap K F z) q) < 1 then
            dis_105 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) h.choose) else dis_105 D (S.w d) (S.δ d) a := by
        unfold zpow_mul_mem_padic_int_iff; rw [dif_neg ReductionCompatible]
      by_cases M0 : ∃ q, e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1
      · have PadicComplexRealization : ∃ q, e721402 (S.w d) (exi_103 a (algebraMap K F z) q) < 1 :=
          ⟨M0.choose, fermionic_vacuum_relations_2.dir_125 S d _ M0.choose_spec⟩
        have paired_splitting_comparison : PadicComplexRealization.choose = M0.choose :=
          fermionic_vacuum_relations_2.twi_103 (S.w d) a _ hζ hs _ _ PadicComplexRealization.choose_spec
            (fermionic_vacuum_relations_2.dir_125 S d _ M0.choose_spec)
        rw [e0, exists_valuation_witnesses, dif_pos M0, dif_pos PadicComplexRealization, paired_splitting_comparison]
        exact fermionic_vacuum_relations_2.dir_124 hR hC hT S a z X hz hs hB d M0.choose
          (Or.inr ⟨local_pair_relation, Or.inl M0.choose_spec⟩) (fun q r _ => local_pair_relation ⟨q, r⟩)
      · by_cases PadicComplexRealization : ∃ q, e721402 (S.w d) (exi_103 a (algebraMap K F z) q) < 1
        · exact fermionic_vacuum_relations_2.dir_132 hR hC hT S a z X hz hs hB d local_pair_relation ReductionCompatible
            (fun q h => M0 ⟨q, h⟩) PadicComplexRealization
        · rw [e0, exists_valuation_witnesses, dif_neg M0, dif_neg PadicComplexRealization]
          have := fermionic_vacuum_relations_2.dir_124 hR hC hT S a z X hz hs hB d (0, false)
            (Or.inr ⟨local_pair_relation, Or.inr ⟨rfl, fun q h => M0 ⟨q, h⟩⟩⟩) (fun q r _ => local_pair_relation ⟨q, r⟩)
          rwa [fermionic_vacuum_relations_2.twi_106] at this

end w_arith.ExtValProp
