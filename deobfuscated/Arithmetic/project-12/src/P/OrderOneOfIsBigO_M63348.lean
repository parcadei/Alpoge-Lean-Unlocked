import P.FieldValuedPoint_M60787

noncomputable section

namespace w_arith.ExtValProp

open Classical w_arith.PolyValuations w_arith.BaseValGeom IntermediateField

namespace polynomial_valuation_condition_holds_3

theorem sum_compl_eq_zero_of_nonneg : sum_109 (0 : Γ) = 0 := by simp [sum_109]

theorem order_coe_eq_neg_snd (u : Multiplicative (ℝ ×ₗ ℤ)) :
    sum_109 (u : Γ) = -(ofLex (Multiplicative.toAdd u)).2 := by
  simp [sum_109]

theorem order_one_of_is_big_o : sum_109 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, order_coe_eq_neg_snd]; simp

theorem mul_103 (x y : Γ) (hx : x ≠ 0) (hy : y ≠ 0) : sum_109 (x * y) = sum_109 x + sum_109 y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul, order_coe_eq_neg_snd, order_coe_eq_neg_snd, order_coe_eq_neg_snd, toAdd_mul]
  simp only [ofLex_add, Prod.snd_add]
  ring

theorem sum_104 (x : Γ) : sum_109 x⁻¹ = -sum_109 x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [sum_compl_eq_zero_of_nonneg]
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [← WithZero.coe_inv, order_coe_eq_neg_snd, order_coe_eq_neg_snd, toAdd_inv]
  simp only [ofLex_neg, Prod.snd_neg]

theorem sum_compl_coordinates_mul_nonneg {x y : Γ} (hx : 0 ≤ sum_109 x) (hy : 0 ≤ sum_109 y) : 0 ≤ sum_109 (x * y) := by
  rcases eq_or_ne x 0 with rfl | h1
  · simp [sum_compl_eq_zero_of_nonneg]
  rcases eq_or_ne y 0 with rfl | h2
  · simp [sum_compl_eq_zero_of_nonneg]
  rw [mul_103 _ _ h1 h2]; omega

theorem sum_compl_mul_eq_zero_2 {x y : Γ} (hx : sum_109 x = 0) (hy : sum_109 y = 0) : sum_109 (x * y) = 0 := by
  rcases eq_or_ne x 0 with rfl | h1
  · simp [sum_compl_eq_zero_of_nonneg]
  rcases eq_or_ne y 0 with rfl | h2
  · simp [sum_compl_eq_zero_of_nonneg]
  rw [mul_103 _ _ h1 h2]; omega

theorem order_div_nonneg_of_zero {x y : Γ} (hx : 0 ≤ sum_109 x) (hy : sum_109 y = 0) : 0 ≤ sum_109 (x / y) := by
  rw [div_eq_mul_inv]; exact sum_compl_coordinates_mul_nonneg hx (by rw [sum_104, hy]; simp)

theorem order_div_eq_zero_3 {x y : Γ} (hx : sum_109 x = 0) (hy : sum_109 y = 0) : sum_109 (x / y) = 0 := by
  rw [div_eq_mul_inv]; exact sum_compl_mul_eq_zero_2 hx (by rw [sum_104, hy]; simp)

theorem sum_compl_coordinates_pow_nonneg {x : Γ} (hx : 0 ≤ sum_109 x) (n : ℕ) : 0 ≤ sum_109 (x ^ n) := by
  induction n with
  | zero => simp [order_one_of_is_big_o]
  | succ n ih => rw [pow_succ]; exact sum_compl_coordinates_mul_nonneg ih hx

theorem sum_compl_pow_eq_zero {x : Γ} (hx : sum_109 x = 0) (n : ℕ) : sum_109 (x ^ n) = 0 := by
  induction n with
  | zero => simp [order_one_of_is_big_o]
  | succ n ih => rw [pow_succ]; exact sum_compl_mul_eq_zero_2 ih hx

theorem order_max_nonneg {x y : Γ} (hx : 0 ≤ sum_109 x) (hy : 0 ≤ sum_109 y) : 0 ≤ sum_109 (max x y) := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

theorem max_preserves_zero_order {x y : Γ} (hx : sum_109 x = 0) (hy : sum_109 y = 0) : sum_109 (max x y) = 0 := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

theorem order_sup_nonneg {ι : Type*} (s : Finset ι) (f : ι → Γ) (h : ∀ i, 0 ≤ sum_109 (f i)) :
    0 ≤ sum_109 (s.sup f) :=
  Finset.sup_induction (p := fun γ => 0 ≤ sum_109 γ) (by show 0 ≤ sum_109 0; rw [sum_compl_eq_zero_of_nonneg])
    (fun _ h1 _ h2 => order_max_nonneg h1 h2) (fun i _ => h i)

theorem order_sup_zero {ι : Type*} (s : Finset ι) (f : ι → Γ) (h : ∀ i, sum_109 (f i) = 0) :
    sum_109 (s.sup f) = 0 :=
  Finset.sup_induction (p := fun γ => sum_109 γ = 0) (by show sum_109 0 = 0; rw [sum_compl_eq_zero_of_nonneg])
    (fun _ h1 _ h2 => max_preserves_zero_order h1 h2) (fun i _ => h i)

theorem ord_nonneg_of_eq_zero {x : Γ} (h : sum_109 x = 0) : 0 ≤ sum_109 x := h.ge


section alg
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def U (R : Subalgebra K F) (g : F) : Prop := g ∈ R ∧ g⁻¹ ∈ R

variable {R : Subalgebra K F}

theorem unit_mul_1 {x y : F} (hx : U R x) (hy : U R y) : U R (x * y) :=
  ⟨mul_mem hx.1 hy.1, by rw [mul_inv]; exact mul_mem hx.2 hy.2⟩

theorem exists_right_inverse {x : F} (hx : U R x) : U R x⁻¹ := ⟨hx.2, by rw [inv_inv]; exact hx.1⟩

theorem unit_condition_div {x y : F} (hx : U R x) (hy : U R y) : U R (x / y) := by
  rw [div_eq_mul_inv]; exact unit_mul_1 hx (exists_right_inverse hy)

theorem admissible_pow {x : F} (hx : U R x) (n : ℕ) : U R (x ^ n) :=
  ⟨pow_mem hx.1 n, by rw [← inv_pow]; exact pow_mem hx.2 n⟩

theorem point_valuation_neg {x : F} (hx : U R x) : U R (-x) :=
  ⟨neg_mem hx.1, by rw [inv_neg]; exact neg_mem hx.2⟩

theorem constant_is_admissible (c : K) : U R (algebraMap K F c) :=
  ⟨R.algebraMap_mem c, by rw [← map_inv₀]; exact R.algebraMap_mem _⟩

theorem two_is_unit : U R (2 : F) := by
  have := constant_is_admissible (R := R) (2 : K); rwa [map_ofNat] at this

theorem four_mem_subring : (4 : F) ∈ R := by
  have := R.algebraMap_mem (4 : K); rwa [map_ofNat] at this

theorem div_mem_of_admissible {x y : F} (hx : x ∈ R) (hy : U R y) : x / y ∈ R := by
  rw [div_eq_mul_inv]; exact mul_mem hx hy.2

theorem mem_of_unit_condition {x : F} (hx : U R x) : x ∈ R := hx.1

theorem two_sided_phase_product_identity (M : Matrix (Fin 3) (Fin 3) F) (h : ∀ i j, M i j ∈ R) : M.det ∈ R := by
  rw [Matrix.det_fin_three]
  apply_rules (maxDepth := 400) [sub_mem, add_mem, mul_mem]

variable (D : Derivation K F F) (δ : F → F) (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R)
include hD

theorem lift_polynomial_eq_inf {b : Fin 4 → F} (hb : ∀ i, b i ∈ R) (i j : Fin 4) : exi_101 D b i j ∈ R :=
  sub_mem (mul_mem (hb i) (hD _ (hb j))) (mul_mem (hb j) (hD _ (hb i)))

include hδ

theorem derivation_data_mem_subring {b : Fin 4 → F} (hb : ∀ i, b i ∈ R) (k : Fin 4) : m768693 D δ b k ∈ R := by
  unfold m768693 row_100
  refine mul_mem four_mem_subring (two_sided_phase_product_identity _ fun i j => ?_)
  simp only [Matrix.of_apply]
  fin_cases j
  · simpa using hb _
  · simpa using hD _ (hb _)
  · simpa using hδ _ (hb _)

theorem valuation_center_mem {b : Fin 4 → F} (hb : ∀ i, U R (b i)) (hbe : U R (loc_100 b)) : valuation_center_1 D δ b ∈ R := by
  unfold valuation_center_1 lam symbol
  have hm : ∀ i, b i ∈ R := fun i => (hb i).1
  apply_rules (maxDepth := 400)
    [mul_mem, sub_mem, div_mem_of_admissible, lift_polynomial_eq_inf, hD, hδ, mem_of_unit_condition, unit_mul_1, unit_condition_div, admissible_pow, two_is_unit]

theorem matrix_invariant_mem {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : gro_100 D δ b ∈ R := by
  unfold gro_100
  have hm : ∀ i, b i ∈ R := fun i => (hb i).1
  have hmi : ∀ k, m768693 D δ b k ∈ R := derivation_data_mem_subring D δ hD hδ hm
  have mat_106 : ∀ i j, exi_101 D b i j ∈ R := lift_polynomial_eq_inf D hD hm
  apply_rules (maxDepth := 400) [hmi, mat_106, mul_mem, add_mem, pow_mem, div_mem_of_admissible, admissible_pow]

theorem distinguished_mem_of_units {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : dis_108 D δ b ∈ R := by
  unfold dis_108 loc_100
  have hm : ∀ i, b i ∈ R := fun i => (hb i).1
  have hmi : ∀ k, m768693 D δ b k ∈ R := derivation_data_mem_subring D δ hD hδ hm
  have mat_106 : ∀ i j, exi_101 D b i j ∈ R := lift_polynomial_eq_inf D hD hm
  apply_rules (maxDepth := 400) [hmi, mat_106, mul_mem, add_mem, sub_mem, pow_mem, div_mem_of_admissible, admissible_pow]

end alg


section val
variable {K F : Type} [Field K] [Field F] [Algebra K F] {R : Subalgebra K F}
  (D : Derivation K F F) (δ : F → F) (w : Valuation F Γ)
  (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hw : ∀ g ∈ R, 0 ≤ sum_109 (w g))

theorem four_unit_condition : U R (4 : F) := by
  have := constant_is_admissible (R := R) (4 : K); rwa [map_ofNat] at this

include hw

theorem order_eq_zero_of_unit {g : F} (hg : U R g) : sum_109 (w g) = 0 := by
  have h1 := hw g hg.1
  have h2 := hw _ hg.2
  rw [map_inv₀, sum_104] at h2
  omega

theorem tuple_order_zero_of_units {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : sum_109 (n746359 w b) = 0 :=
  order_sup_zero _ _ fun i => order_eq_zero_of_unit w hw (hb i)

theorem order_quadruple_eq_zero {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : sum_109 (e721402 w b) = 0 :=
  order_div_eq_zero_3 (max_preserves_zero_order (order_eq_zero_of_unit w hw (hb 0)) (order_eq_zero_of_unit w hw (hb 1))) (tuple_order_zero_of_units w hw hb)

theorem order_evaluation_eq_zero {b : Fin 4 → F} (hb : ∀ i, U R (b i)) (hbe : U R (loc_100 b)) : sum_109 (o097893 w b) = 0 :=
  order_div_eq_zero_3 (order_eq_zero_of_unit w hw hbe) (sum_compl_pow_eq_zero (tuple_order_zero_of_units w hw hb) 8)

include hD

theorem minor_height_order_nonneg {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ sum_109 (f670928 D w b) :=
  order_div_nonneg_of_zero (order_sup_nonneg _ _ fun _ => hw _ (lift_polynomial_eq_inf D hD (fun i => (hb i).1) _ _)) (sum_compl_pow_eq_zero (tuple_order_zero_of_units w hw hb) 2)

theorem ord_nonneg_of_units {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ sum_109 (o153732 D w b) :=
  order_div_nonneg_of_zero (order_max_nonneg (hw _ (lift_polynomial_eq_inf D hD (fun i => (hb i).1) _ _))
    (hw _ (lift_polynomial_eq_inf D hD (fun i => (hb i).1) _ _))) (sum_compl_pow_eq_zero (tuple_order_zero_of_units w hw hb) 2)

theorem factorial_bound_order_nonneg {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ sum_109 (exists_factorial_unit_bound D w b) :=
  order_div_nonneg_of_zero (hw _ (lift_polynomial_eq_inf D hD (fun i => (hb i).1) _ _)) (sum_compl_pow_eq_zero (tuple_order_zero_of_units w hw hb) 2)

include hδ

theorem entry_ord_nonneg_of_units {b : Fin 4 → F} (hb : ∀ i, U R (b i)) (k : Fin 4) : 0 ≤ sum_109 (exi_136 D w δ b k) :=
  order_div_nonneg_of_zero (hw _ (derivation_data_mem_subring D δ hD hδ (fun i => (hb i).1) k)) (sum_compl_pow_eq_zero (tuple_order_zero_of_units w hw hb) 3)

theorem reciprocal_evaluation_order_nonneg {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ sum_109 (wei_130 D w δ b) :=
  order_sup_nonneg _ _ fun k => entry_ord_nonneg_of_units D δ w hD hδ hw hb k

theorem distinguished_value_order_nonneg_1 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) (hbe : U R (loc_100 b)) :
    0 ≤ sum_109 (distinguished_value_1 D w δ b) := by
  unfold distinguished_value_1 p531163
  have hn := ord_nonneg_of_units D w hD hw hb
  have he := minor_height_order_nonneg D w hD hw hb
  have hm := order_quadruple_eq_zero w hw hb
  have hnb := order_evaluation_eq_zero w hw hb hbe
  refine order_max_nonneg (order_max_nonneg (sum_compl_coordinates_pow_nonneg (sum_compl_coordinates_mul_nonneg hn he) 2) (order_div_nonneg_of_zero (sum_compl_coordinates_mul_nonneg (sum_compl_coordinates_pow_nonneg he 4) (sum_compl_coordinates_pow_nonneg (ord_nonneg_of_eq_zero hnb) 2))
    (sum_compl_mul_eq_zero_2 (sum_compl_pow_eq_zero hm 4) (max_preserves_zero_order hnb (sum_compl_mul_eq_zero_2 (order_eq_zero_of_unit w hw four_unit_condition) (sum_compl_pow_eq_zero hm 8)))))) ?_
  split_ifs
  · exact sum_compl_coordinates_pow_nonneg (hw _ (valuation_center_mem D δ hD hδ hb hbe)) 2
  · rw [sum_compl_eq_zero_of_nonneg]

theorem normalized_value_order_nonneg {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ sum_109 (val_173 D w δ b) := by
  unfold val_173
  refine sum_compl_coordinates_mul_nonneg (ord_nonneg_of_eq_zero (tuple_order_zero_of_units w hw hb)) ?_
  have hb' : ∀ i, U R (![b 0, b 2, b 1, b 3] i) := by
    intro i; fin_cases i <;> simp <;> exact hb _
  split_ifs
  · exact hw _ (matrix_invariant_mem D δ hD hδ hb)
  · exact hw _ (distinguished_mem_of_units D δ hD hδ hb)
  · exact hw _ (distinguished_mem_of_units D δ hD hδ hb')

omit hD hδ hw in
theorem unit_transform_quadruple {b : Fin 4 → F} (hb : ∀ i, U R (b i)) (k i : Fin 4) : U R (tra_100 k b i) := by
  fin_cases k <;> fin_cases i <;> simp [tra_100, exi_116] <;> exact hb _

theorem distinguished_value_order_nonneg {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ sum_109 (dis_105 D w δ b) :=
  order_sup_nonneg _ _ fun k => normalized_value_order_nonneg D δ w hD hδ hw (unit_transform_quadruple hb k)

theorem threshold_order_nonneg_1 {b : Fin 4 → F} (hb : ∀ i, U R (b i)) : 0 ≤ sum_109 (valuation_threshold D w δ b) := by
  unfold valuation_threshold
  split_ifs
  · exact sum_compl_coordinates_mul_nonneg (ord_nonneg_of_units D w hD hw hb) (minor_height_order_nonneg D w hD hw hb)
  · exact distinguished_value_order_nonneg D δ w hD hδ hw hb

end val

section exists_curve_derivation_bound
variable {K F : Type} [Field K] [Field F] [Algebra K F] {R : Subalgebra K F}

theorem local_coordinate_unit {a : Fin 4 → F} {ζ : F} (ha : ∀ i, U R (a i)) (hζ : U R ζ) (q : Fin 3 × Bool)
    (i : Fin 4) : U R (exi_103 a ζ q i) := by
  rcases q with ⟨j, s⟩
  fin_cases j <;> cases s <;> fin_cases i <;> simp [exi_103, max_101, pro_100, exi_116] <;>
    first | exact ha _ | exact unit_mul_1 hζ (ha _)

theorem local_statistic_unit (D : Derivation K F F) {a : Fin 4 → F} {ζ : F} (hA : ∀ g ∈ exists_valuation_adapted_coordinates D a, U R g)
    (hζ : ζ ^ 8 = -1) (q : Fin 3 × Bool) : U R (loc_100 (exi_103 a ζ q)) := by
  rcases q with ⟨j, s⟩
  fin_cases j <;> cases s <;> simp [exi_103, max_101, pro_100, exi_116, loc_100, mul_pow, hζ] <;>
    first | exact hA _ ⟨_, _, Or.inr (Or.inr (Or.inl rfl))⟩ | exact hA _ ⟨_, _, Or.inr (Or.inl rfl)⟩

end exists_curve_derivation_bound

end polynomial_valuation_condition_holds_3

theorem polynomial_valuation_condition_holds_3 : pol_109 := by
  intro K F _ _ _ _ _ D S a z X hz _ d B hB hme_109
  obtain ⟨R, h_loc_13832, hR⟩ := hme_109
  have hD : ∀ g ∈ R, D g ∈ R := fun g hg => (hR g hg).1
  have hδ : ∀ g ∈ R, S.δ d g ∈ R := fun g hg => (hR g hg).2.1
  have hw : ∀ g ∈ R, 0 ≤ sum_109 (S.w d g) := fun g hg => (hR g hg).2.2
  have hA : ∀ g ∈ exists_valuation_adapted_coordinates D a, polynomial_valuation_condition_holds_3.U R g := fun g hg => h_loc_13832 g (hB hg)
  have ha : ∀ i, polynomial_valuation_condition_holds_3.U R (a i) := fun i => hA _ ⟨i, i, Or.inl rfl⟩
  have hζ : polynomial_valuation_condition_holds_3.U R (algebraMap K F z) := polynomial_valuation_condition_holds_3.constant_is_admissible z
  have h_loc_8115 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hc := polynomial_valuation_condition_holds_3.local_coordinate_unit ha hζ
  have hcb := polynomial_valuation_condition_holds_3.local_statistic_unit D hA h_loc_8115
  refine ⟨?_, ?_, fun g hg => polynomial_valuation_condition_holds_3.order_eq_zero_of_unit (S.w d) hw (hA g hg)⟩
  · unfold valuation_parameter_1
    split_ifs with h1 h2
    · exact polynomial_valuation_condition_holds_3.distinguished_value_order_nonneg_1 D _ _ hD hδ hw (hc _) (hcb _)
    · exact polynomial_valuation_condition_holds_3.sum_compl_coordinates_pow_nonneg (polynomial_valuation_condition_holds_3.order_max_nonneg
        (polynomial_valuation_condition_holds_3.sum_compl_coordinates_mul_nonneg (polynomial_valuation_condition_holds_3.factorial_bound_order_nonneg D _ hD hw (hc _))
          (polynomial_valuation_condition_holds_3.minor_height_order_nonneg D _ hD hw ha))
        (polynomial_valuation_condition_holds_3.sum_compl_coordinates_pow_nonneg (polynomial_valuation_condition_holds_3.entry_ord_nonneg_of_units D _ _ hD hδ hw (hc _) 2) 2)) 2
    · exact polynomial_valuation_condition_holds_3.sum_compl_coordinates_pow_nonneg (polynomial_valuation_condition_holds_3.order_max_nonneg (polynomial_valuation_condition_holds_3.minor_height_order_nonneg D _ hD hw ha)
        (polynomial_valuation_condition_holds_3.reciprocal_evaluation_order_nonneg D _ _ hD hδ hw ha)) 4
  · unfold zpow_mul_mem_padic_int_iff
    split_ifs with h1 h2
    · exact polynomial_valuation_condition_holds_3.threshold_order_nonneg_1 D _ _ hD hδ hw (hc _)
    · exact polynomial_valuation_condition_holds_3.distinguished_value_order_nonneg D _ _ hD hδ hw (hc _)
    · exact polynomial_valuation_condition_holds_3.distinguished_value_order_nonneg D _ _ hD hδ hw ha

end w_arith.ExtValProp
