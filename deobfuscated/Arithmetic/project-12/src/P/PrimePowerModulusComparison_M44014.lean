import P.FieldValuedPoint_M60787

noncomputable section

namespace w_arith.ExtValProp

open Classical w_arith.PolyValuations w_arith.BaseValGeom IntermediateField

def lex_fst_hom : Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative ℝ :=
  AddMonoidHom.toMultiplicative
    { toFun := fun x => (ofLex x).1, map_zero' := rfl, map_add' := fun _ _ => rfl }

def real_value_hom : Γ →*₀ WithZero (Multiplicative ℝ) := WithZero.map' lex_fst_hom

def second_coordinate_hom : Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative ℤ :=
  AddMonoidHom.toMultiplicative
    { toFun := fun x => (ofLex x).2, map_zero' := rfl, map_add' := fun _ _ => rfl }

def discrete_projection : Γ →*₀ WithZero (Multiplicative ℤ) := WithZero.map' second_coordinate_hom

namespace polynomial_valuation_hypothesis_holds

local notation "L" => real_value_hom
local notation "O" => discrete_projection

lemma monotone_on_unit_interval : Monotone L := by
  apply WithZero.map'_mono
  intro x y h
  change (ofLex (Multiplicative.toAdd x)).1 ≤ (ofLex (Multiplicative.toAdd y)).1
  have h' : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := h
  rcases (Prod.Lex.le_iff).1 h' with h1 | ⟨h1, _⟩
  · exact h1.le
  · exact h1.le

lemma map_max_1 (x y : Γ) : L (max x y) = max (L x) (L y) := monotone_on_unit_interval.map_max

lemma projection_finset_sup {β : Type*} (s : Finset β) (f : β → Γ) : L (s.sup f) = s.sup (fun b => L (f b)) := by
  have := Finset.apply_sup_eq_sup_comp (s := s) (f := f) (L : Γ → WithZero (Multiplicative ℝ))
    (fun x y => map_max_1 x y) (map_zero L)
  exact this

lemma projection_eq_zero_iff {x : Γ} : L x = 0 ↔ x = 0 := by
  constructor
  · intro h
    induction x using WithZero.recZeroCoe with
    | zero => rfl
    | coe u => simp [real_value_hom] at h
  · rintro rfl; exact map_zero L

def Z (x : Γ) : Prop := O x = 0 ∨ O x = 1

lemma zero_satisfies_condition : Z 0 := Or.inl (map_zero O)
lemma one_satisfies_condition : Z 1 := Or.inr (map_one O)
lemma sum_compl_mul_eq_zero_2 {x y : Γ} (hx : Z x) (hy : Z y) : Z (x * y) := by
  unfold Z at *; rw [map_mul]
  rcases hx with h | h <;> rcases hy with h' | h' <;> simp [h, h']
lemma zero_component_inv {x : Γ} (hx : Z x) : Z x⁻¹ := by
  unfold Z at *; rw [map_inv₀]
  rcases hx with h | h <;> simp [h]
lemma order_div_eq_zero_3 {x y : Γ} (hx : Z x) (hy : Z y) : Z (x / y) := by
  rw [div_eq_mul_inv]; exact sum_compl_mul_eq_zero_2 hx (zero_component_inv hy)
lemma sum_compl_pow_eq_zero {x : Γ} (hx : Z x) (n : ℕ) : Z (x ^ n) := by
  induction n with
  | zero => simpa using one_satisfies_condition
  | succ n ih => rw [pow_succ]; exact sum_compl_mul_eq_zero_2 ih hx
lemma max_preserves_zero_order {x y : Γ} (hx : Z x) (hy : Z y) : Z (max x y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx
lemma order_sup_zero {β : Type*} (s : Finset β) (f : β → Γ) (h : ∀ b, Z (f b)) : Z (s.sup f) :=
  Finset.sup_induction zero_satisfies_condition (fun _ h1 _ h2 => max_preserves_zero_order h1 h2) (fun b _ => h b)

lemma mem_order_kernel_of_order_zero {x : Γ} (h : sum_109 x = 0) : Z x := by
  induction x using WithZero.recZeroCoe with
  | zero => exact zero_satisfies_condition
  | coe u =>
    right
    simp only [sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at h
    simp only [discrete_projection, WithZero.map'_coe]
    congr 1

lemma strict_mono_on_l {x y : Γ} (hx : Z x) (hy : Z y) (h : x < y) : L x < L y := by
  induction y using WithZero.recZeroCoe with
  | zero => exact absurd h (not_lt_zero (a := x))
  | coe v =>
    induction x using WithZero.recZeroCoe with
    | zero =>
      rw [map_zero]
      exact zero_lt_iff.mpr (fun h0 => by simpa using projection_eq_zero_iff.mp h0)
    | coe u =>
      simp only [real_value_hom, WithZero.map'_coe, WithZero.coe_lt_coe]
      rw [WithZero.coe_lt_coe] at h
      rcases hx with hx | hx
      · simp [discrete_projection] at hx
      rcases hy with hy | hy
      · simp [discrete_projection] at hy
      simp only [discrete_projection, WithZero.map'_coe] at hx hy
      have hx' : second_coordinate_hom u = 1 := by exact_mod_cast hx
      have hy' : second_coordinate_hom v = 1 := by exact_mod_cast hy
      have h' : Multiplicative.toAdd u < Multiplicative.toAdd v := h
      rcases Prod.Lex.lt_iff.1 h' with h1 | ⟨_, h2⟩
      · exact h1
      · exfalso
        have e1 : (ofLex (Multiplicative.toAdd u)).2 = 0 := congrArg Multiplicative.toAdd hx'
        have e2 : (ofLex (Multiplicative.toAdd v)).2 = 0 := congrArg Multiplicative.toAdd hy'
        rw [e1, e2] at h2; exact lt_irrefl _ h2

lemma lt_of_map_lt {x y : Γ} (h : L x < L y) : x < y := by
  by_contra h'
  exact absurd (monotone_on_unit_interval (not_lt.mp h')) (not_le.mpr h)

lemma linear_value_eq {x y : Γ} (h0 : x = 0 ↔ y = 0) (h : eta_100 x = eta_100 y) : L x = L y := by
  induction x using WithZero.recZeroCoe with
  | zero => rw [h0.mp rfl]
  | coe u =>
    induction y using WithZero.recZeroCoe with
    | zero => exact absurd (h0.mpr rfl) (WithZero.coe_ne_zero)
    | coe v =>
      simp only [eta_100, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
      simp only [real_value_hom, WithZero.map'_coe]
      congr 1

end polynomial_valuation_hypothesis_holds

namespace polynomial_valuation_hypothesis_holds

local notation "L" => real_value_hom

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma quadruple_value_projection_congr (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (a : Fin 4 → F) :
    L (n746359 w' a) = L (n746359 w a) := by
  simp only [n746359, projection_finset_sup, H]

lemma quadruple_value_congr (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (a : Fin 4 → F) :
    L (f670928 D w' a) = L (f670928 D w a) := by
  simp only [f670928, map_div₀, map_pow, projection_finset_sup, H, quadruple_value_projection_congr w w' H]

lemma matrix_weight_congr_1 (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (a : Fin 4 → F) :
    L (o153732 D w' a) = L (o153732 D w a) := by
  simp only [o153732, map_div₀, map_pow, map_max_1, H, quadruple_value_projection_congr w w' H]

lemma level_eq_of_valuation_level_eq (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (a : Fin 4 → F) :
    L (e721402 w' a) = L (e721402 w a) := by
  simp only [e721402, map_div₀, map_max_1, H, quadruple_value_projection_congr w w' H]

lemma tuple_log_value_congr (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (a : Fin 4 → F) :
    L (o097893 w' a) = L (o097893 w a) := by
  simp only [o097893, map_div₀, map_pow, H, quadruple_value_projection_congr w w' H]

lemma log_height_congr (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (a : Fin 4 → F) :
    L (exists_factorial_unit_bound D w' a) = L (exists_factorial_unit_bound D w a) := by
  simp only [exists_factorial_unit_bound, map_div₀, map_pow, H, quadruple_value_projection_congr w w' H]

lemma differential_value_projection_congr (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (a : Fin 4 → F) :
    L (p531163 D w' a) = L (p531163 D w a) := by
  simp only [p531163, map_div₀, map_mul, map_pow, map_max_1, quadruple_value_congr w w' H, tuple_log_value_congr w w' H, level_eq_of_valuation_level_eq w w' H, H]

variable (w : Valuation F Γ) (hw : ∀ g, Z (w g))
include hw

lemma quadruple_value_closed (a : Fin 4 → F) : Z (n746359 w a) := order_sup_zero _ _ fun _ => hw _
lemma transform_satisfies_condition (a : Fin 4 → F) : Z (f670928 D w a) :=
  order_div_eq_zero_3 (order_sup_zero _ _ fun _ => hw _) (sum_compl_pow_eq_zero (quadruple_value_closed w hw a) _)
lemma invariant_satisfies_condition (a : Fin 4 → F) : Z (o153732 D w a) := order_div_eq_zero_3 (max_preserves_zero_order (hw _) (hw _)) (sum_compl_pow_eq_zero (quadruple_value_closed w hw a) _)
lemma valuation_tuple_satisfies_relation (a : Fin 4 → F) : Z (e721402 w a) := order_div_eq_zero_3 (max_preserves_zero_order (hw _) (hw _)) (quadruple_value_closed w hw a)
lemma normalized_tuple_condition (a : Fin 4 → F) : Z (o097893 w a) := order_div_eq_zero_3 (hw _) (sum_compl_pow_eq_zero (quadruple_value_closed w hw a) _)
lemma derivative_bound_zero_order (a : Fin 4 → F) : Z (exists_factorial_unit_bound D w a) := order_div_eq_zero_3 (hw _) (sum_compl_pow_eq_zero (quadruple_value_closed w hw a) _)
lemma balanced_satisfies_constraint (δ : F → F) (a : Fin 4 → F) (k : Fin 4) : Z (exi_136 D w δ a k) :=
  order_div_eq_zero_3 (hw _) (sum_compl_pow_eq_zero (quadruple_value_closed w hw a) _)
lemma jacobian_bound_zero_order (δ : F → F) (a : Fin 4 → F) : Z (wei_130 D w δ a) := order_sup_zero _ _ fun k => balanced_satisfies_constraint w hw δ a k

end

end polynomial_valuation_hypothesis_holds

namespace polynomial_valuation_hypothesis_holds

local notation "L" => real_value_hom

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma balancing_value_invariant (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (δ : F → F) (a : Fin 4 → F)
    (k : Fin 4) : L (exi_136 D w' δ a k) = L (exi_136 D w δ a k) := by
  simp only [exi_136, map_div₀, map_pow, H, quadruple_value_projection_congr w w' H]

lemma evaluation_log_congr (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (δ : F → F) (a : Fin 4 → F) :
    L (wei_130 D w' δ a) = L (wei_130 D w δ a) := by
  simp only [wei_130, projection_finset_sup, balancing_value_invariant w w' H]

def σ : Fin 4 → Fin 4 := ![2, 3, 0, 1]

lemma pair_swap_apply (b : Fin 4 → F) (i : Fin 4) : exi_116 b i = b (σ i) := by
  fin_cases i <;> rfl

lemma permutation_involutive (i : Fin 4) : σ (σ i) = i := by fin_cases i <;> rfl

lemma coordinate_transform_involutive (b : Fin 4 → F) : exi_116 (exi_116 b) = b := by
  funext i; rw [pair_swap_apply, pair_swap_apply, permutation_involutive]

lemma valuation_size_transform (w : Valuation F Γ) (b : Fin 4 → F) : n746359 w (exi_116 b) = n746359 w b := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => by
      rw [pair_swap_apply]; exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ _)
  · exact Finset.sup_le fun i _ => by
      have : b i = exi_116 b (σ i) := by rw [pair_swap_apply, permutation_involutive]
      rw [this]; exact Finset.le_sup (f := fun i => w (exi_116 b i)) (Finset.mem_univ _)

lemma wronskian_swap_pairs (b : Fin 4 → F) (i j : Fin 4) : exi_101 D (exi_116 b) i j = exi_101 D b (σ i) (σ j) := by
  simp only [exi_101, pair_swap_apply]

lemma quadruple_invariant_scale (w : Valuation F Γ) (b : Fin 4 → F) : f670928 D w (exi_116 b) = f670928 D w b := by
  unfold f670928
  rw [valuation_size_transform]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => by
      rw [wronskian_swap_pairs]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2))
        (Finset.mem_univ (σ q.1, σ q.2))
  · exact Finset.sup_le fun q _ => by
      have : exi_101 D b q.1 q.2 = exi_101 D (exi_116 b) (σ q.1) (σ q.2) := by rw [wronskian_swap_pairs, permutation_involutive, permutation_involutive]
      rw [this]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D (exi_116 b) q.1 q.2))
        (Finset.mem_univ (σ q.1, σ q.2))

lemma shifted_minor_eq_initial_minor (δ : F → F) (b : Fin 4 → F) : m768693 D δ (exi_116 b) 2 = m768693 D δ b 0 := by
  simp [m768693, row_100, Matrix.det_fin_three, exi_116, Fin.succAbove]
  ring_nf
  try simp

lemma coefficient_det_derivation_difference (δ δ' : F → F) (φ : F) (a : Fin 4 → F) (k : Fin 4) :
    m768693 D δ' a k - m768693 D δ a k = 4 * row_100 D a (fun i => δ' (a i) - δ (a i) - φ * D (a i)) k := by
  fin_cases k <;> simp [m768693, row_100, Matrix.det_fin_three, Fin.succAbove] <;> ring

lemma complementary_minor_identity (a e : Fin 4 → F) (k : Fin 4) : row_100 D a e k =
    e (k.succAbove 0) * exi_101 D a (k.succAbove 1) (k.succAbove 2) -
    e (k.succAbove 1) * exi_101 D a (k.succAbove 0) (k.succAbove 2) +
    e (k.succAbove 2) * exi_101 D a (k.succAbove 0) (k.succAbove 1) := by
  simp [row_100, Matrix.det_fin_three, exi_101]
  ring

end

end polynomial_valuation_hypothesis_holds

namespace polynomial_valuation_hypothesis_holds

local notation "L" => real_value_hom

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma truncated_coefficient_le (w : Valuation F Γ) (a : Fin 4 → F) (i : Fin 4) : w (a i) ≤ n746359 w a :=
  Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)

lemma valuation_factor_ne_zero (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) : n746359 w a ≠ 0 := by
  intro h
  have := truncated_coefficient_le w a 0
  rw [h, le_zero_iff, Valuation.zero_iff] at this
  exact ha 0 this

lemma valuation_entry_le_factor_mul_norm_sq (w : Valuation F Γ) (a : Fin 4 → F) (hn : n746359 w a ≠ 0) (i j : Fin 4) :
    w (exi_101 D a i j) ≤ f670928 D w a * n746359 w a ^ 2 := by
  unfold f670928
  rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D a q.1 q.2)) (Finset.mem_univ (i, j))

lemma valuation_ratio_le_one (w : Valuation F Γ) (a : Fin 4 → F) : e721402 w a ≤ 1 := by
  unfold e721402
  by_cases hn : n746359 w a = 0
  · rw [hn, div_zero]; exact zero_le
  · rw [div_le_one₀ (zero_lt_iff.mpr hn)]
    exact max_le (truncated_coefficient_le w a 0) (truncated_coefficient_le w a 1)

lemma div_le_div_right_3 {x y n : Γ} (h : x ≤ y) : x / n ≤ y / n := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _

lemma height_le_pair_max (w : Valuation F Γ) (a : Fin 4 → F) : exists_factorial_unit_bound D w a ≤ o153732 D w a :=
  div_le_div_right_3 (le_max_left _ _)

lemma swapped_factor_le_local (w : Valuation F Γ) (b : Fin 4 → F) : exists_factorial_unit_bound D w (exi_116 b) ≤ o153732 D w b := by
  unfold exists_factorial_unit_bound o153732
  rw [valuation_size_transform, wronskian_swap_pairs]
  exact div_le_div_right_3 (le_max_right _ _)

lemma balancing_value_le_evaluation (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (k : Fin 4) :
    exi_136 D w δ a k ≤ wei_130 D w δ a :=
  Finset.le_sup (f := exi_136 D w δ a) (Finset.mem_univ k)

lemma swapped_balance_eq (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) :
    exi_136 D w δ (exi_116 b) 2 = exi_136 D w δ b 0 := by
  unfold exi_136; rw [shifted_minor_eq_initial_minor, valuation_size_transform]

lemma div_le_max_of_le_max_mul {x y c n : Γ} (hn : n ≠ 0) (h : x ≤ max y (c * n)) : x / n ≤ max (y / n) c := by
  rcases le_max_iff.mp h with h | h
  · exact le_trans (div_le_div_right_3 h) (le_max_left _ _)
  · refine le_trans (div_le_div_right_3 h) ?_
    rw [mul_div_cancel_right₀ _ hn]; exact le_max_right _ _

lemma valuation_eight_eq_mul (w : Valuation F Γ) : w 8 = w 4 * w 2 := by
  rw [← map_mul]; norm_num

lemma valuation_derivation_change_le (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (a : Fin 4 → F) (hn : n746359 w a ≠ 0) (k : Fin 4) :
    w (m768693 D δ' a k) ≤ max (w (m768693 D δ a k)) (w 8 * f670928 D w a * n746359 w a ^ 3) := by
  have e := coefficient_det_derivation_difference (D := D) δ δ' φ a k
  have e' : m768693 D δ' a k =
      m768693 D δ a k + 4 * row_100 D a (fun i => δ' (a i) - δ (a i) - φ * D (a i)) k := by
    rw [← e]; ring
  rw [e']
  refine le_trans (Valuation.map_add _ _ _) (max_le_max le_rfl ?_)
  rw [map_mul, complementary_minor_identity]
  have hb : ∀ i j l, w ((δ' (a i) - δ (a i) - φ * D (a i)) * exi_101 D a j l) ≤
      w 2 * (f670928 D w a * n746359 w a ^ 3) := by
    intro i j l
    rw [map_mul]
    calc _ ≤ (w 2 * n746359 w a) * (f670928 D w a * n746359 w a ^ 2) :=
          mul_le_mul' (le_trans (hc _) (mul_le_mul_right (truncated_coefficient_le w a i) _)) (valuation_entry_le_factor_mul_norm_sq w a hn j l)
      _ = w 2 * (f670928 D w a * n746359 w a ^ 3) := by rw [pow_succ' _ 2]; ac_rfl
  calc w 4 * _ ≤ w 4 * (w 2 * (f670928 D w a * n746359 w a ^ 3)) :=
        mul_le_mul_right (Valuation.map_add_le _ (Valuation.map_sub_le _ (hb _ _ _) (hb _ _ _))
          (hb _ _ _)) _
    _ = w 8 * f670928 D w a * n746359 w a ^ 3 := by rw [valuation_eight_eq_mul]; ac_rfl

lemma perturbed_coefficient_le (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (a : Fin 4 → F) (hn : n746359 w a ≠ 0) (k : Fin 4) :
    exi_136 D w δ' a k ≤ max (exi_136 D w δ a k) (w 8 * f670928 D w a) := by
  unfold exi_136
  apply div_le_max_of_le_max_mul (pow_ne_zero _ hn)
  exact valuation_derivation_change_le w δ δ' φ hc a hn k

lemma reciprocal_derivation_bound (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (a : Fin 4 → F) (hn : n746359 w a ≠ 0) :
    wei_130 D w δ' a ≤ max (wei_130 D w δ a) (w 8 * f670928 D w a) :=
  Finset.sup_le fun k _ => le_trans (perturbed_coefficient_le w δ δ' φ hc a hn k)
    (max_le_max (balancing_value_le_evaluation w δ a k) le_rfl)

lemma coefficient_det_third (a e : Fin 4 → F) :
    row_100 D a e 2 = e 0 * exi_101 D a 1 3 - e 1 * exi_101 D a 0 3 + e 3 * exi_101 D a 0 1 := by
  rw [complementary_minor_identity]; rfl

lemma balancing_derivation_bound (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (a : Fin 4 → F) (hn : n746359 w a ≠ 0) :
    exi_136 D w δ' a 2 ≤ max (exi_136 D w δ a 2) (w 8 * max (e721402 w a * f670928 D w a) (exists_factorial_unit_bound D w a)) := by
  unfold exi_136
  apply div_le_max_of_le_max_mul (pow_ne_zero _ hn)
  have e := coefficient_det_derivation_difference (D := D) δ δ' φ a 2
  have e' : m768693 D δ' a 2 =
      m768693 D δ a 2 + 4 * row_100 D a (fun i => δ' (a i) - δ (a i) - φ * D (a i)) 2 := by
    rw [← e]; ring
  rw [e']
  refine le_trans (Valuation.map_add _ _ _) (max_le_max le_rfl ?_)
  rw [map_mul, coefficient_det_third]
  set M := max (e721402 w a * f670928 D w a) (exists_factorial_unit_bound D w a)
  have hem : e721402 w a * n746359 w a = max (w (a 0)) (w (a 1)) := by unfold e721402; rw [div_mul_cancel₀ _ hn]
  have hpn : exists_factorial_unit_bound D w a * n746359 w a ^ 2 = w (exi_101 D a 0 1) := by
    unfold exists_factorial_unit_bound; rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
  have hs : ∀ i, i = 0 ∨ i = 1 → ∀ j l, w ((δ' (a i) - δ (a i) - φ * D (a i)) * exi_101 D a j l) ≤
      w 2 * (M * n746359 w a ^ 3) := by
    intro i hi j l
    rw [map_mul]
    have hai : w (a i) ≤ e721402 w a * n746359 w a := by
      rw [hem]; rcases hi with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    calc _ ≤ (w 2 * (e721402 w a * n746359 w a)) * (f670928 D w a * n746359 w a ^ 2) :=
          mul_le_mul' (le_trans (hc _) (mul_le_mul_right hai _)) (valuation_entry_le_factor_mul_norm_sq w a hn j l)
      _ = w 2 * ((e721402 w a * f670928 D w a) * n746359 w a ^ 3) := by rw [pow_succ' _ 2]; ac_rfl
      _ ≤ w 2 * (M * n746359 w a ^ 3) := mul_le_mul_right (mul_le_mul_left (le_max_left _ _) _) _
  have h3 : w ((δ' (a 3) - δ (a 3) - φ * D (a 3)) * exi_101 D a 0 1) ≤ w 2 * (M * n746359 w a ^ 3) := by
    rw [map_mul, ← hpn]
    calc _ ≤ (w 2 * n746359 w a) * (exists_factorial_unit_bound D w a * n746359 w a ^ 2) :=
          mul_le_mul' (le_trans (hc _) (mul_le_mul_right (truncated_coefficient_le w a 3) _)) le_rfl
      _ = w 2 * (exists_factorial_unit_bound D w a * n746359 w a ^ 3) := by rw [pow_succ' _ 2]; ac_rfl
      _ ≤ w 2 * (M * n746359 w a ^ 3) := mul_le_mul_right (mul_le_mul_left (le_max_right _ _) _) _
  calc w 4 * _ ≤ w 4 * (w 2 * (M * n746359 w a ^ 3)) :=
        mul_le_mul_right (Valuation.map_add_le _ (Valuation.map_sub_le _ (hs 0 (Or.inl rfl) _ _)
          (hs 1 (Or.inr rfl) _ _)) h3) _
    _ = w 8 * M * n746359 w a ^ 3 := by rw [valuation_eight_eq_mul]; ac_rfl

end

end polynomial_valuation_hypothesis_holds

namespace polynomial_valuation_hypothesis_holds

local notation "L" => real_value_hom

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma valuation_eight_lt_one (w : Valuation F Γ) (h2 : w 2 < 1) : w 8 < 1 := by
  have : (8 : F) = 2 ^ 3 := by norm_num
  rw [this, map_pow]; exact pow_lt_one₀ zero_le h2 (by norm_num)

lemma coordinate_update_derivation_criterion (wei_121 w' : Valuation F Γ) (δ0 δ' : F → F) (φ : F) (int_109 : ∀ g, Z (wei_121 g))
    (H : ∀ g, L (w' g) = L (wei_121 g)) (hc : ∀ g, wei_121 (δ' g - δ0 g - φ * D g) ≤ wei_121 2 * wei_121 g)
    (h2 : wei_121 2 < 1) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) (R : measure_regular_on D wei_121 δ0 b) :
    measure_regular_on D w' δ' b ∨ (¬ e721402 wei_121 b < 1 ∧ measure_regular_on D w' δ' (exi_116 b)) := by
  have hn : n746359 wei_121 b ≠ 0 := valuation_factor_ne_zero wei_121 b hb
  have h_loc_9582 := valuation_eight_lt_one wei_121 h2
  unfold measure_regular_on at R
  split_ifs at R with hem
  · obtain ⟨r1, r2⟩ := R
    left; unfold measure_regular_on
    have h_loc_3235 : e721402 w' b < 1 := by
      apply lt_of_map_lt
      rw [level_eq_of_valuation_level_eq wei_121 w' H, map_one]
      simpa using strict_mono_on_l (valuation_tuple_satisfies_relation wei_121 int_109 b) one_satisfies_condition hem
    rw [if_pos h_loc_3235]
    have hpos : 0 < e721402 wei_121 b * f670928 D wei_121 b := lt_of_le_of_lt zero_le r1
    refine ⟨?_, ?_⟩
    · apply lt_of_map_lt
      rw [log_height_congr wei_121 w' H, map_mul, level_eq_of_valuation_level_eq wei_121 w' H, quadruple_value_congr wei_121 w' H, ← map_mul]
      exact strict_mono_on_l (derivative_bound_zero_order wei_121 int_109 b) (sum_compl_mul_eq_zero_2 (valuation_tuple_satisfies_relation wei_121 int_109 b) (transform_satisfies_condition wei_121 int_109 b)) r1
    · have hm : exi_136 D wei_121 δ' b 2 < e721402 wei_121 b * f670928 D wei_121 b := by
        refine lt_of_le_of_lt (balancing_derivation_bound wei_121 δ0 δ' φ hc b hn) (max_lt r2 ?_)
        rw [max_eq_left r1.le]
        exact mul_lt_of_lt_one_left hpos h_loc_9582
      apply lt_of_map_lt
      rw [balancing_value_invariant wei_121 w' H, map_mul, level_eq_of_valuation_level_eq wei_121 w' H, quadruple_value_congr wei_121 w' H, ← map_mul]
      exact strict_mono_on_l (balanced_satisfies_constraint wei_121 int_109 δ' b 2) (sum_compl_mul_eq_zero_2 (valuation_tuple_satisfies_relation wei_121 int_109 b) (transform_satisfies_condition wei_121 int_109 b)) hm
  · obtain ⟨tendsto_inv_pow_at_top_zero, r1, r2, add_le_mul_add_div⟩ := R
    have e1 : e721402 wei_121 b = 1 := le_antisymm (valuation_ratio_le_one _ _) (not_lt.mp hem)
    have hep : 0 < f670928 D wei_121 b := lt_of_le_of_lt zero_le r2
    have hjm : wei_130 D wei_121 δ' b < f670928 D wei_121 b :=
      lt_of_le_of_lt (reciprocal_derivation_bound wei_121 δ0 δ' φ hc b hn) (max_lt add_le_mul_add_div (mul_lt_of_lt_one_left hep h_loc_9582))
    have h_loc_6054 : L (e721402 w' b) = 1 := by rw [level_eq_of_valuation_level_eq wei_121 w' H, e1, map_one]
    have h_loc_7242 : L (e721402 w' (exi_116 b)) = 1 := by rw [level_eq_of_valuation_level_eq wei_121 w' H, tendsto_inv_pow_at_top_zero, map_one]
    have h_lt_604 : L (o153732 D w' b) < L (f670928 D w' b) := by
      rw [matrix_weight_congr_1 wei_121 w' H, quadruple_value_congr wei_121 w' H]; exact strict_mono_on_l (invariant_satisfies_condition wei_121 int_109 b) (transform_satisfies_condition wei_121 int_109 b) r2
    have h_lt_126 : L (wei_130 D w' δ' b) < L (f670928 D w' b) := by
      rw [evaluation_log_congr wei_121 w' H, quadruple_value_congr wei_121 w' H]; exact strict_mono_on_l (jacobian_bound_zero_order wei_121 int_109 δ' b) (transform_satisfies_condition wei_121 int_109 b) hjm
    have h_le_7094 : L (exists_factorial_unit_bound D w' b) ≤ L (o153732 D w' b) := monotone_on_unit_interval (height_le_pair_max w' b)
    have h_le_8675 : L (exi_136 D w' δ' b 2) ≤ L (wei_130 D w' δ' b) := monotone_on_unit_interval (balancing_value_le_evaluation w' δ' b 2)
    by_cases hb1 : e721402 w' b < 1
    · left; unfold measure_regular_on; rw [if_pos hb1]
      constructor
      · apply lt_of_map_lt; rw [map_mul, h_loc_6054, one_mul]; exact lt_of_le_of_lt h_le_7094 h_lt_604
      · apply lt_of_map_lt; rw [map_mul, h_loc_6054, one_mul]; exact lt_of_le_of_lt h_le_8675 h_lt_126
    · by_cases hx1 : e721402 w' (exi_116 b) = 1
      · left; unfold measure_regular_on; rw [if_neg hb1]
        refine ⟨hx1, ?_, lt_of_map_lt h_lt_604, lt_of_map_lt h_lt_126⟩
        apply lt_of_map_lt
        rw [tuple_log_value_congr wei_121 w' H, map_one]
        simpa using strict_mono_on_l (normalized_tuple_condition wei_121 int_109 b) one_satisfies_condition r1
      · right
        refine ⟨hem, ?_⟩
        have hx : e721402 w' (exi_116 b) < 1 := lt_of_le_of_ne (valuation_ratio_le_one _ _) hx1
        unfold measure_regular_on; rw [if_pos hx, quadruple_invariant_scale]
        constructor
        · apply lt_of_map_lt; rw [map_mul, h_loc_7242, one_mul]
          exact lt_of_le_of_lt (monotone_on_unit_interval (swapped_factor_le_local w' b)) h_lt_604
        · apply lt_of_map_lt; rw [map_mul, h_loc_7242, one_mul, swapped_balance_eq]
          exact lt_of_le_of_lt (monotone_on_unit_interval (balancing_value_le_evaluation w' δ' b 0)) h_lt_126

end

end polynomial_valuation_hypothesis_holds

namespace polynomial_valuation_hypothesis_holds

local notation "L" => real_value_hom

lemma first_coordinate_eq {x y : Γ} (h : L x = L y) : eta_100 x = eta_100 y := by
  induction x using WithZero.recZeroCoe with
  | zero =>
    induction y using WithZero.recZeroCoe with
    | zero => rfl
    | coe v => exact absurd (projection_eq_zero_iff.mp (by rw [← h, map_zero])) WithZero.coe_ne_zero
  | coe u =>
    induction y using WithZero.recZeroCoe with
    | zero => exact absurd (projection_eq_zero_iff.mp (by rw [h, map_zero])) WithZero.coe_ne_zero
    | coe v =>
      simp only [real_value_hom, WithZero.map'_coe, WithZero.coe_inj] at h
      simp only [eta_100, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
      exact congrArg Multiplicative.toAdd h

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma flip_sign_eq_swap_blocks (a : Fin 4 → F) (ζ : F) (i : Fin 3) (s : Bool) :
    exi_103 a ζ (i, !s) = exi_116 (exi_103 a ζ (i, s)) := by
  cases s
  · rfl
  · simp only [exi_103, max_101, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    rw [coordinate_transform_involutive]

lemma swapped_deriv_apply (δ : F → F) (b : Fin 4 → F) (k : Fin 4) :
    m768693 D δ (exi_116 b) k = m768693 D δ b (σ k) := by
  fin_cases k <;> simp [m768693, row_100, Matrix.det_fin_three, exi_116, Fin.succAbove, σ] <;> ring_nf <;>
    try simp

lemma evaluation_swap (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) :
    wei_130 D w δ (exi_116 b) = wei_130 D w δ b := by
  have e : ∀ k, exi_136 D w δ (exi_116 b) k = exi_136 D w δ b (σ k) := by
    intro k; unfold exi_136; rw [swapped_deriv_apply, valuation_size_transform]
  unfold wei_130
  apply le_antisymm
  · exact Finset.sup_le fun k _ => by rw [e]; exact balancing_value_le_evaluation w δ b _
  · exact Finset.sup_le fun k _ => by
      rw [← permutation_involutive k, ← e]; exact balancing_value_le_evaluation w δ (exi_116 b) _

lemma local_valuation_scale_invariant (w : Valuation F Γ) (b : Fin 4 → F) : o153732 D w (exi_116 b) = o153732 D w b := by
  unfold o153732; rw [valuation_size_transform, wronskian_swap_pairs, wronskian_swap_pairs, max_comm]; rfl

lemma dyadic_transform_invariant (w : Valuation F Γ) (b : Fin 4 → F) (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    o097893 w (exi_116 b) = o097893 w b := by
  unfold o097893; rw [valuation_size_transform]
  congr 2
  unfold loc_100
  simp only [pair_swap_apply]
  change b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
  linear_combination -hb

lemma regular_swapped_of_not_small (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (R : measure_regular_on D w δ b) (hem : ¬ e721402 w b < 1) :
    measure_regular_on D w δ (exi_116 b) := by
  unfold measure_regular_on at R ⊢
  rw [if_neg hem] at R
  obtain ⟨tendsto_inv_pow_at_top_zero, r1, r2, add_le_mul_add_div⟩ := R
  rw [if_neg (by rw [tendsto_inv_pow_at_top_zero]; exact lt_irrefl 1), coordinate_transform_involutive, dyadic_transform_invariant w b hb, local_valuation_scale_invariant,
    quadruple_invariant_scale, evaluation_swap]
  exact ⟨le_antisymm (valuation_ratio_le_one _ _) (not_lt.mp hem), r1, r2, add_le_mul_add_div⟩

lemma fiber_operator_ne_zero (w : Valuation F Γ) (b : Fin 4 → F) (hs : Com_101 D b) : o153732 D w b ≠ 0 := by
  unfold o153732
  refine div_ne_zero ?_ (pow_ne_zero _ (valuation_factor_ne_zero w b hs.ne))
  intro h
  have := le_max_left (w (exi_101 D b 0 1)) (w (exi_101 D b 2 3))
  rw [h, le_zero_iff, Valuation.zero_iff] at this
  exact hs.mat_109 0 1 (by decide) this

lemma factor_ne_zero (w : Valuation F Γ) (b : Fin 4 → F) (hs : Com_101 D b) : exists_factorial_unit_bound D w b ≠ 0 := by
  unfold exists_factorial_unit_bound
  refine div_ne_zero ?_ (pow_ne_zero _ (valuation_factor_ne_zero w b hs.ne))
  rw [Ne, Valuation.zero_iff]; exact hs.mat_109 0 1 (by decide)

lemma derivative_pairing_ne_zero (w : Valuation F Γ) (b : Fin 4 → F) (hs : Com_101 D b) : f670928 D w b ≠ 0 := by
  intro h
  have := valuation_entry_le_factor_mul_norm_sq (D := D) w b (valuation_factor_ne_zero w b hs.ne) 0 1
  rw [h, zero_mul, le_zero_iff, Valuation.zero_iff] at this
  exact hs.mat_109 0 1 (by decide) this

lemma distinguished_value_ne_zero (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hs : Com_101 D b) :
    distinguished_value_1 D w δ b ≠ 0 := by
  have h : (o153732 D w b * f670928 D w b) ^ 2 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (fiber_operator_ne_zero w b hs) (derivative_pairing_ne_zero w b hs))
  have hle : (o153732 D w b * f670928 D w b) ^ 2 ≤ distinguished_value_1 D w δ b := by
    unfold distinguished_value_1; exact le_trans (le_max_left _ _) (le_max_left _ _)
  intro h0
  rw [h0, le_zero_iff] at hle
  exact h hle

lemma valuation_parameter_ne_zero (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (ha : Com_101 D a)
    (hs : ∀ q, Com_101 D (exi_103 a ζ q)) : valuation_parameter_1 D w δ a ζ ≠ 0 := by
  unfold valuation_parameter_1
  split_ifs with h1 h2
  · exact distinguished_value_ne_zero w δ _ (hs _)
  · refine pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le ?_ (le_max_left _ _)))
    exact zero_lt_iff.mpr (mul_ne_zero (factor_ne_zero w _ (hs _)) (derivative_pairing_ne_zero w a ha))
  · refine pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le ?_ (le_max_left _ _)))
    exact zero_lt_iff.mpr (derivative_pairing_ne_zero w a ha)

end

end polynomial_valuation_hypothesis_holds

namespace polynomial_valuation_hypothesis_holds

local notation "L" => real_value_hom

def dedekind_ideal_inequality_condition : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool),
  z ^ 8 = -1 → Com_101 D a → Bou_100 → Choice →
  measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q) → measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q) →
  o097893 (S.w d) (exi_103 a (algebraMap K F z) q) < e721402 (S.w d) (exi_103 a (algebraMap K F z) q) ^ 8 →
  eta_100 (distinguished_value_1 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q)) =
    eta_100 (distinguished_value_1 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q))

def polynomial_generator_condition : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir),
  z ^ 8 = -1 → Com_101 D a → Bou_100 → Choice →
  (¬ ∃ q, measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q)) →
  eta_100 (valuation_parameter_1 D (S.w d) (S.δ d) a (algebraMap K F z)) = eta_100 (valuation_parameter_1 D S.wei_121 S.δ0 a (algebraMap K F z))

theorem reduce (hI : dedekind_ideal_inequality_condition) (hO : polynomial_generator_condition) : polynomial_valuation_hypothesis_2 := by
  intro lattice_period_condition_holds hC K F _ _ _ _ _ D S a z X hz ha
  show _ ∧ _
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have int_109 : ∀ g, Z (S.wei_121 g) := fun g => mem_order_kernel_of_order_zero (S.sum_compl_eq_zero_1 g)
  have H : ∀ d g, L (S.w d g) = L (S.wei_121 g) := fun d g =>
    linear_value_eq (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.wei_121 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h_loc_17252 : ∀ d, S.w d 2 < 1 := fun d => lt_of_map_lt (by
    rw [H d, map_one]; simpa using strict_mono_on_l (int_109 2) one_satisfies_condition h2)
  have analytic_geometry := hC K F D S.wei_121 S.δ0 a (algebraMap K F z) h2 S.mul_vec_projection hζ ha
  have h_loc_18780 := fun d => hC K F D (S.w d) (S.δ d) a (algebraMap K F z) (h_loc_17252 d) (S.ap d) hζ ha
  have hs : ∀ q, Com_101 D (exi_103 a (algebraMap K F z) q) := fun q => (analytic_geometry q).1
  have hcomp : ∀ d, ∃ φ : F, ∀ g, S.wei_121 (S.δ d g - S.δ0 g - φ * D g) ≤ S.wei_121 2 * S.wei_121 g := by
    intro d
    obtain ⟨φ, hφ⟩ := S.compat d
    exact ⟨φ, fun g => by have := hφ g; rwa [Nat.cast_ofNat] at this⟩
  refine ⟨valuation_parameter_ne_zero _ _ a _ ha hs, fun d => ⟨valuation_parameter_ne_zero _ _ a _ ha hs, ?_, ?_⟩⟩
  · obtain ⟨φ, hc⟩ := hcomp d
    have key : ∀ q, measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q) →
        measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q) →
        eta_100 (valuation_parameter_1 D (S.w d) (S.δ d) a (algebraMap K F z)) =
          eta_100 (valuation_parameter_1 D S.wei_121 S.δ0 a (algebraMap K F z)) := by
      intro q tendsto_inv_pow_at_top_zero pow_100
      rw [((h_loc_18780 d) q).2 pow_100 |>.1, (analytic_geometry q).2 tendsto_inv_pow_at_top_zero |>.1]
      by_cases hnb :
          o097893 (S.w d) (exi_103 a (algebraMap K F z) q) < e721402 (S.w d) (exi_103 a (algebraMap K F z) q) ^ 8
      · exact hI K F D S a z d q hz ha lattice_period_condition_holds hC tendsto_inv_pow_at_top_zero pow_100 hnb
      · have h_ne_zero_1225 :
            ¬ o097893 S.wei_121 (exi_103 a (algebraMap K F z) q) < e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) ^ 8 := by
          intro h
          apply hnb
          apply lt_of_map_lt
          rw [tuple_log_value_congr _ _ (H d), map_pow, level_eq_of_valuation_level_eq _ _ (H d), ← map_pow]
          exact strict_mono_on_l (normalized_tuple_condition _ int_109 _) (sum_compl_pow_eq_zero (valuation_tuple_satisfies_relation _ int_109 _) 8) h
        apply first_coordinate_eq
        unfold distinguished_value_1
        rw [if_neg hnb, if_neg h_ne_zero_1225]
        simp only [map_max_1, map_pow, map_mul, map_zero, matrix_weight_congr_1 _ _ (H d), quadruple_value_congr _ _ (H d),
          differential_value_projection_congr _ _ (H d)]
    by_cases hR : ∃ q, measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q)
    · obtain ⟨⟨i, s⟩, hq⟩ := hR
      rcases coordinate_update_derivation_criterion S.wei_121 (S.w d) S.δ0 (S.δ d) φ int_109 (H d) hc h2 _ (hs _).ne hq with h1 | ⟨hem, h1⟩
      · exact key _ hq h1
      · have hq' : measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) (i, !s)) := by
          rw [flip_sign_eq_swap_blocks]; exact regular_swapped_of_not_small _ _ _ (hs _).eq hq hem
        have h_loc_21736 : measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) (i, !s)) := by
          rw [flip_sign_eq_swap_blocks]; exact h1
        exact key _ hq' h_loc_21736
    · exact hO K F D S a z d hz ha lattice_period_condition_holds hC hR
  · rintro i ⟨s, hs0⟩
    obtain ⟨φ, hc⟩ := hcomp d
    rcases coordinate_update_derivation_criterion S.wei_121 (S.w d) S.δ0 (S.δ d) φ int_109 (H d) hc h2 _ (hs _).ne hs0 with h1 | ⟨_, h1⟩
    · exact ⟨s, h1⟩
    · exact ⟨!s, by rw [flip_sign_eq_swap_blocks]; exact h1⟩

end polynomial_valuation_hypothesis_holds

namespace polynomial_valuation_hypothesis_holds

local notation "L" => real_value_hom

def valuative_field_condition_1 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir),
  z ^ 8 = -1 → Com_101 D a → Bou_100 → Choice →
  (¬ ∃ q, measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q)) →
  (∃ q, measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q)) →
  eta_100 (valuation_parameter_1 D (S.w d) (S.δ d) a (algebraMap K F z)) = eta_100 (valuation_parameter_1 D S.wei_121 S.δ0 a (algebraMap K F z))

def residue_specialization_field_condition : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir),
  z ^ 8 = -1 → Com_101 D a → Bou_100 → Choice →
  (¬ ∃ q, measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q)) →
  (¬ ∃ q, measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q)) →
  (∃ q, e721402 (S.w d) (exi_103 a (algebraMap K F z) q) < 1) →
  eta_100 (valuation_parameter_1 D (S.w d) (S.δ d) a (algebraMap K F z)) = eta_100 (valuation_parameter_1 D S.wei_121 S.δ0 a (algebraMap K F z))

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma max_height_change_deriv (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (h2 : w 2 < 1) (a : Fin 4 → F)
    (hn : n746359 w a ≠ 0) : max (f670928 D w a) (wei_130 D w δ' a) = max (f670928 D w a) (wei_130 D w δ a) := by
  have h_loc_9582 : w 8 ≤ 1 := (valuation_eight_lt_one w h2).le
  have hc' : ∀ g, w (δ g - δ' g - (-φ) * D g) ≤ w 2 * w g := by
    intro g
    rw [show δ g - δ' g - (-φ) * D g = -(δ' g - δ g - φ * D g) by ring, Valuation.map_neg]
    exact hc g
  have hle : ∀ x y : Γ, x ≤ max y (w 8 * f670928 D w a) → max (f670928 D w a) x ≤ max (f670928 D w a) y := by
    intro x y h
    refine max_le (le_max_left _ _) (le_trans h (max_le (le_max_right _ _) ?_))
    exact le_trans (mul_le_of_le_one_left zero_le h_loc_9582) (le_max_left _ _)
  exact le_antisymm (hle _ _ (reciprocal_derivation_bound w δ δ' φ hc a hn)) (hle _ _ (reciprocal_derivation_bound w δ' δ (-φ) hc' a hn))

end

theorem list_condition_of_number_field (hR : valuative_field_condition_1) (hC : residue_specialization_field_condition) : polynomial_generator_condition := by
  intro K F _ _ _ _ _ D S a z d hz ha lattice_period_condition_holds h_le_3895 hlo_118
  by_cases h_loc_13445 : ∃ q, measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q)
  · exact hR K F D S a z d hz ha lattice_period_condition_holds h_le_3895 hlo_118 h_loc_13445
  by_cases h_le_3797 : ∃ q, e721402 (S.w d) (exi_103 a (algebraMap K F z) q) < 1
  · exact hC K F D S a z d hz ha lattice_period_condition_holds h_le_3895 hlo_118 h_loc_13445 h_le_3797
  have int_109 : ∀ g, Z (S.wei_121 g) := fun g => mem_order_kernel_of_order_zero (S.sum_compl_eq_zero_1 g)
  have H : ∀ g, L (S.w d g) = L (S.wei_121 g) := fun g =>
    linear_value_eq (by simp only [Valuation.zero_iff]) (S.size d g)
  have h_loc_1940 : ¬ ∃ q, e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1 := by
    rintro ⟨q, hq⟩
    apply h_le_3797
    refine ⟨q, lt_of_map_lt ?_⟩
    rw [level_eq_of_valuation_level_eq _ _ H, map_one]
    simpa using strict_mono_on_l (valuation_tuple_satisfies_relation _ int_109 _) one_satisfies_condition hq
  have h2 : S.wei_121 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.wei_121 (S.δ d g - S.δ0 g - φ * D g) ≤ S.wei_121 2 * S.wei_121 g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  unfold valuation_parameter_1
  rw [dif_neg h_loc_13445, dif_neg h_le_3797, dif_neg hlo_118, dif_neg h_loc_1940]
  apply first_coordinate_eq
  rw [map_pow, map_pow, map_max_1, map_max_1, quadruple_value_congr _ _ H, evaluation_log_congr _ _ H, ← map_max_1, ← map_max_1,
    max_height_change_deriv S.wei_121 S.δ0 (S.δ d) φ hc h2 a (valuation_factor_ne_zero _ a ha.ne)]

theorem valuation_condition_of_number_field (hI : dedekind_ideal_inequality_condition) (hR : valuative_field_condition_1) (hC : residue_specialization_field_condition) : polynomial_valuation_hypothesis_2 := reduce hI (list_condition_of_number_field hR hC)

end polynomial_valuation_hypothesis_holds

namespace polynomial_valuation_hypothesis_holds

local notation "L" => real_value_hom

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma valuation_eq_one_of_pow_eq_neg_one (w : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) : w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with h1 | h1 | h1
  · exact absurd h (ne_of_lt (pow_lt_one₀ zero_le h1 (by norm_num)))
  · exact h1
  · exact absurd h (ne_of_gt (one_lt_pow₀ h1 (by norm_num)))

lemma tuple_max_eq_nested_max_1 (w : Valuation F Γ) (b : Fin 4 → F) :
    n746359 w b = max (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  · exact max_le (max_le (truncated_coefficient_le w b 0) (truncated_coefficient_le w b 1)) (max_le (truncated_coefficient_le w b 2) (truncated_coefficient_le w b 3))

def P : Fin 3 × Bool → Fin 4 × Fin 4
  | (0, false) => (0, 1) | (0, true) => (2, 3) | (1, false) => (0, 2) | (1, true) => (1, 3)
  | (2, false) => (0, 3) | (2, true) => (2, 1)

lemma sup_104 (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (q : Fin 3 × Bool) :
    n746359 w (exi_103 a ζ q) = n746359 w a := by
  have h1 := valuation_eq_one_of_pow_eq_neg_one w ζ hζ
  obtain ⟨i, s⟩ := q
  rw [tuple_max_eq_nested_max_1, tuple_max_eq_nested_max_1]
  fin_cases i <;> cases s <;>
    simp [exi_103, max_101, pro_100, exi_116, map_mul, h1, max_comm, max_left_comm]

lemma oscillation_lt_one_iff (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hn : n746359 w a ≠ 0)
    (q : Fin 3 × Bool) :
    e721402 w (exi_103 a ζ q) < 1 ↔ w (a (P q).1) < n746359 w a ∧ w (a (P q).2) < n746359 w a := by
  have h1 := valuation_eq_one_of_pow_eq_neg_one w ζ hζ
  unfold e721402
  rw [sup_104 w a ζ hζ, div_lt_one₀ (zero_lt_iff.mpr hn), max_lt_iff]
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> simp [exi_103, max_101, pro_100, exi_116, map_mul, h1, P]

lemma fin_four_eq_of_ne_remaining (i j k l m : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hli : l ≠ i)
    (hlj : l ≠ j) (hlk : l ≠ k) (hm : m ≠ l) : m = i ∨ m = j ∨ m = k := by
  revert i j k l m; decide

lemma prime_power_modulus_comparison (w : Valuation F Γ) (a : Fin 4 → F) (ha : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hn : n746359 w a ≠ 0) (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h1 : w (a i) < n746359 w a) (h2 : w (a j) < n746359 w a) (h3 : w (a k) < n746359 w a) : False := by
  have hl : ∃ l, w (a l) = n746359 w a ∧ ∀ m, m ≠ l → w (a m) < n746359 w a := by
    have hex := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4)) Finset.univ_nonempty
      (fun i => w (a i))
    obtain ⟨l, -, hl⟩ := hex
    refine ⟨l, hl.symm, fun m hm => ?_⟩
    have hli : l ≠ i := fun e => by rw [e] at hl; exact absurd hl (ne_of_gt h1)
    have hlj : l ≠ j := fun e => by rw [e] at hl; exact absurd hl (ne_of_gt h2)
    have hlk : l ≠ k := fun e => by rw [e] at hl; exact absurd hl (ne_of_gt h3)
    have : m = i ∨ m = j ∨ m = k := fin_four_eq_of_ne_remaining i j k l m hij hik hjk hli hlj hlk hm
    rcases this with rfl | rfl | rfl <;> assumption
  obtain ⟨l, hl, hm⟩ := hl
  have p : ∀ m, m ≠ l → w (a m ^ 8) < n746359 w a ^ 8 := fun m h => by
    rw [map_pow]; exact pow_lt_pow_left₀ (hm m h) zero_le (by norm_num)
  have h_loc_19093 : w (a l ^ 8) = n746359 w a ^ 8 := by rw [map_pow, hl]
  fin_cases l
  · have e : a 0 ^ 8 = a 1 ^ 8 + a 2 ^ 8 + -(a 3 ^ 8) := by linear_combination ha
    have := Valuation.map_add_lt w (Valuation.map_add_lt w (p 1 (by decide)) (p 2 (by decide)))
      (by rw [Valuation.map_neg]; exact p 3 (by decide))
    simp only [Fin.zero_eta, Fin.isValue] at h_loc_19093
    rw [← e, h_loc_19093] at this; exact lt_irrefl _ this
  · have e : a 1 ^ 8 = a 0 ^ 8 + a 3 ^ 8 + -(a 2 ^ 8) := by linear_combination -ha
    have := Valuation.map_add_lt w (Valuation.map_add_lt w (p 0 (by decide)) (p 3 (by decide)))
      (by rw [Valuation.map_neg]; exact p 2 (by decide))
    simp only [Fin.mk_one, Fin.isValue] at h_loc_19093
    rw [← e, h_loc_19093] at this; exact lt_irrefl _ this
  · have e : a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 + -(a 1 ^ 8) := by linear_combination -ha
    have := Valuation.map_add_lt w (Valuation.map_add_lt w (p 0 (by decide)) (p 3 (by decide)))
      (by rw [Valuation.map_neg]; exact p 1 (by decide))
    simp only [Fin.reduceFinMk, Fin.isValue] at h_loc_19093
    rw [← e, h_loc_19093] at this; exact lt_irrefl _ this
  · have e : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 + -(a 0 ^ 8) := by linear_combination ha
    have := Valuation.map_add_lt w (Valuation.map_add_lt w (p 1 (by decide)) (p 2 (by decide)))
      (by rw [Valuation.map_neg]; exact p 0 (by decide))
    simp only [Fin.reduceFinMk, Fin.isValue] at h_loc_19093
    rw [← e, h_loc_19093] at this; exact lt_irrefl _ this

lemma small_oscillation_unique (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1)
    (ha : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : n746359 w a ≠ 0) (q q' : Fin 3 × Bool)
    (h : e721402 w (exi_103 a ζ q) < 1) (h' : e721402 w (exi_103 a ζ q') < 1) : q = q' := by
  rw [oscillation_lt_one_iff w a ζ hζ hn] at h h'
  obtain ⟨i, s⟩ := q
  obtain ⟨i', s'⟩ := q'
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := h'
  fin_cases i <;> cases s <;> fin_cases i' <;> cases s' <;> simp only [P] at h1 h2 h3 h4 <;>
    first
    | rfl
    | exact (prime_power_modulus_comparison w a ha hn _ _ _ (by decide) (by decide) (by decide) h1 h2 h3).elim
    | exact (prime_power_modulus_comparison w a ha hn _ _ _ (by decide) (by decide) (by decide) h1 h2 h4).elim
    | exact (three w a ha hn _ _ _ (by decide) (by decide) (by decide) h1 h3 h4).elim
    | exact (three w a ha hn _ _ _ (by decide) (by decide) (by decide) h2 h3 h4).elim

end

end polynomial_valuation_hypothesis_holds

namespace polynomial_valuation_hypothesis_holds

local notation "L" => real_value_hom

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma pair_value_twist_outer (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) :
    w (exi_101 D (exi_103 a ζ (2, false)) 0 1) = w (exi_101 D a 0 3) := by
  have e : exi_101 D (exi_103 a ζ (2, false)) 0 1 = ζ * exi_101 D a 0 3 := by
    simp [exi_101, exi_103, max_101, pro_100, Derivation.leibniz, hD]; ring
  rw [e, map_mul, valuation_eq_one_of_pow_eq_neg_one w ζ hζ, one_mul]

lemma pair_value_twist_inner (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) :
    w (exi_101 D (exi_103 a ζ (2, true)) 0 1) = w (exi_101 D a 2 1) := by
  have e : exi_101 D (exi_103 a ζ (2, true)) 0 1 = ζ * exi_101 D a 2 1 := by
    simp [exi_101, exi_103, max_101, pro_100, exi_116, Derivation.leibniz, hD]; ring
  rw [e, map_mul, valuation_eq_one_of_pow_eq_neg_one w ζ hζ, one_mul]

lemma pair_value_twist (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : w (exi_101 D (exi_103 a ζ q) 0 1) = w (exi_101 D a (P q).1 (P q).2) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  all_goals first
    | (simp [exi_101, exi_103, max_101, pro_100, exi_116, P]; done)
    | exact pair_value_twist_outer w a ζ hζ hD
    | exact pair_value_twist_inner w a ζ hζ hD

lemma transformed_derivative_bound_1 (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (hn : n746359 w a ≠ 0) (q : Fin 3 × Bool) : exists_factorial_unit_bound D w (exi_103 a ζ q) ≤ f670928 D w a := by
  unfold exists_factorial_unit_bound
  rw [sup_104 w a ζ hζ, pair_value_twist w a ζ hζ hD, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  exact valuation_entry_le_factor_mul_norm_sq w a hn _ _

lemma max_sq_eq_of_mutual_bounds {X m m' E : Γ} (h1 : m' ≤ max m E) (h2 : m ≤ max m' E) (hE : E ^ 2 ≤ X) :
    max X (m' ^ 2) = max X (m ^ 2) := by
  have one : ∀ x y : Γ, y ≤ max x E → max X (y ^ 2) ≤ max X (x ^ 2) := by
    intro x y h
    refine max_le (le_max_left _ _) ?_
    rcases le_max_iff.mp h with h | h
    · exact le_trans (pow_le_pow_left₀ zero_le h 2) (le_max_right _ _)
    · exact le_trans (le_trans (pow_le_pow_left₀ zero_le h 2) hE) (le_max_left _ _)
  exact le_antisymm (one _ _ h1) (one _ _ h2)

lemma twist_change_deriv_estimate (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (h2 : w 2 < 1) (a : Fin 4 → F) (ζ : F)
    (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (hn : n746359 w a ≠ 0) (q : Fin 3 × Bool)
    (hs : Com_101 D (exi_103 a ζ q)) (he : e721402 w (exi_103 a ζ q) < 1) (hR : ¬ measure_regular_on D w δ (exi_103 a ζ q)) :
    max (exists_factorial_unit_bound D w (exi_103 a ζ q) * f670928 D w a) (exi_136 D w δ' (exi_103 a ζ q) 2 ^ 2) =
      max (exists_factorial_unit_bound D w (exi_103 a ζ q) * f670928 D w a) (exi_136 D w δ (exi_103 a ζ q) 2 ^ 2) := by
  set c := exi_103 a ζ q
  have hnc : n746359 w c ≠ 0 := valuation_factor_ne_zero w c hs.ne
  have hc' : ∀ g, w (δ g - δ' g - (-φ) * D g) ≤ w 2 * w g := by
    intro g
    rw [show δ g - δ' g - (-φ) * D g = -(δ' g - δ g - φ * D g) by ring, Valuation.map_neg]
    exact hc g
  have e1 := balancing_derivation_bound w δ δ' φ hc c hnc
  have e2 := balancing_derivation_bound w δ' δ (-φ) hc' c hnc
  have h_loc_9582 := valuation_eight_lt_one w h2
  unfold measure_regular_on at hR
  rw [if_pos he, not_and_or, not_lt, not_lt] at hR
  rcases le_or_gt (e721402 w c * f670928 D w c) (exists_factorial_unit_bound D w c) with hA | hB
  · rw [max_eq_right hA] at e1 e2
    refine max_sq_eq_of_mutual_bounds e1 e2 ?_
    calc (w 8 * exists_factorial_unit_bound D w c) ^ 2 ≤ exists_factorial_unit_bound D w c ^ 2 :=
          pow_le_pow_left₀ zero_le (mul_le_of_le_one_left zero_le h_loc_9582.le) 2
      _ = exists_factorial_unit_bound D w c * exists_factorial_unit_bound D w c := sq _
      _ ≤ exists_factorial_unit_bound D w c * f670928 D w a := mul_le_mul_right (transformed_derivative_bound_1 w a ζ hζ hD hn q) _
  · rw [max_eq_left hB.le] at e1 e2
    have hpos : 0 < e721402 w c * f670928 D w c := lt_of_le_of_lt zero_le hB
    have hm0 : e721402 w c * f670928 D w c ≤ exi_136 D w δ c 2 := by
      rcases hR with h | h
      · exact absurd h (not_le.mpr hB)
      · exact h
    have hE : w 8 * (e721402 w c * f670928 D w c) < exi_136 D w δ c 2 :=
      lt_of_lt_of_le (mul_lt_of_lt_one_left hpos h_loc_9582) hm0
    have hle : exi_136 D w δ c 2 ≤ exi_136 D w δ' c 2 := by
      rcases le_max_iff.mp e2 with h | h
      · exact h
      · exact absurd h (not_le.mpr hE)
    have has_independent_restrictions : exi_136 D w δ' c 2 ≤ exi_136 D w δ c 2 := le_trans e1 (max_le le_rfl hE.le)
    rw [le_antisymm has_independent_restrictions hle]

end

lemma scaled_invariant_comparison {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (δ : F → F) (a c : Fin 4 → F) :
    L (max (exists_factorial_unit_bound D w' c * f670928 D w' a) (exi_136 D w' δ c 2 ^ 2) ^ 2) =
      L (max (exists_factorial_unit_bound D w c * f670928 D w a) (exi_136 D w δ c 2 ^ 2) ^ 2) := by
  simp only [map_pow, map_max_1, map_mul, log_height_congr w w' H, quadruple_value_congr w w' H, balancing_value_invariant w w' H]

def polynomial_index_space : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir),
  z ^ 8 = -1 → Com_101 D a → Bou_100 → Choice →
  (¬ ∃ q, measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q)) →
  (¬ ∃ q, measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q)) →
  (¬ ∃ q, e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1) →
  (∃ q, e721402 (S.w d) (exi_103 a (algebraMap K F z) q) < 1) →
  eta_100 (valuation_parameter_1 D (S.w d) (S.δ d) a (algebraMap K F z)) = eta_100 (valuation_parameter_1 D S.wei_121 S.δ0 a (algebraMap K F z))

theorem number_field_condition_of_index_space (hV : polynomial_index_space) : residue_specialization_field_condition := by
  intro K F _ _ _ _ _ D S a z d hz ha lattice_period_condition_holds h_le_3895 hlo_118 h_loc_13445 h_le_3797
  by_cases h_loc_1940 : ∃ q, e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1
  swap
  · exact hV K F D S a z d hz ha lattice_period_condition_holds h_le_3895 hlo_118 h_loc_13445 h_loc_1940 h_le_3797
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have int_109 : ∀ g, Z (S.wei_121 g) := fun g => mem_order_kernel_of_order_zero (S.sum_compl_eq_zero_1 g)
  have H : ∀ g, L (S.w d g) = L (S.wei_121 g) := fun g =>
    linear_value_eq (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.wei_121 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.wei_121 (S.δ d g - S.δ0 g - φ * D g) ≤ S.wei_121 2 * S.wei_121 g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have h_loc_17252 : S.w d 2 < 1 := lt_of_map_lt (by
    rw [H, map_one]; simpa using strict_mono_on_l (int_109 2) one_satisfies_condition h2)
  have hs : ∀ q, Com_101 D (exi_103 a (algebraMap K F z) q) := fun q =>
    (h_le_3895 K F D S.wei_121 S.δ0 a _ h2 S.mul_vec_projection hζ ha q).1
  have tan_101 := h_loc_1940.choose_spec
  have h_loc_3709 := h_le_3797.choose_spec
  have h_lt_873 : e721402 (S.w d) (exi_103 a (algebraMap K F z) h_loc_1940.choose) < 1 := by
    apply lt_of_map_lt
    rw [level_eq_of_valuation_level_eq _ _ H, map_one]
    simpa using strict_mono_on_l (valuation_tuple_satisfies_relation _ int_109 _) one_satisfies_condition tan_101
  have heq : h_le_3797.choose = h_loc_1940.choose :=
    small_oscillation_unique (S.w d) a _ hζ ha.eq (valuation_factor_ne_zero _ a ha.ne) _ _ h_loc_3709 h_lt_873
  unfold valuation_parameter_1
  rw [dif_neg h_loc_13445, dif_pos h_le_3797, dif_neg hlo_118, dif_pos h_loc_1940, heq]
  apply first_coordinate_eq
  rw [scaled_invariant_comparison S.wei_121 (S.w d) H,
    twist_change_deriv_estimate S.wei_121 S.δ0 (S.δ d) φ hc h2 a _ hζ hD (valuation_factor_ne_zero _ a ha.ne) _ (hs _) tan_101
    (fun h => hlo_118 ⟨_, h⟩)]

theorem valuation_condition_of_index_space (hI : dedekind_ideal_inequality_condition) (hR : valuative_field_condition_1) (hV : polynomial_index_space) : polynomial_valuation_hypothesis_2 := valuation_condition_of_number_field hI hR (number_field_condition_of_index_space hV)

end polynomial_valuation_hypothesis_holds

namespace polynomial_valuation_hypothesis_holds

local notation "L" => real_value_hom

lemma pair_values_eq_of_regular_gap {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : Com_101 D c) (hr : measure_regular_on D w δ c)
    (hnb : o097893 w c < e721402 w c ^ 8) : w (c 0) = w (c 1) ∧ w (c 3) = n746359 w c := by
  have hN := valuation_factor_ne_zero w c hs.ne
  have h_lt_359 : 0 < n746359 w c ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h_lt_156 : w (loc_100 c) < n746359 w c ^ 8 := by
    have h1 : o097893 w c < 1 := lt_of_lt_of_le hnb (pow_le_one₀ zero_le (valuation_ratio_le_one w c))
    unfold o097893 at h1; rwa [div_lt_one₀ h_lt_359] at h1
  have hei_103 : w (c 0) = w (c 1) := by
    by_contra eva_108
    have key : w (loc_100 c) = max (w (c 0)) (w (c 1)) ^ 8 := by
      unfold loc_100
      rcases lt_or_gt_of_ne eva_108 with h | h
      · rw [Valuation.map_sub_eq_of_lt_right _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
          map_pow, max_eq_right h.le]
      · rw [Valuation.map_sub_eq_of_lt_left _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
          map_pow, max_eq_left h.le]
    have : o097893 w c = e721402 w c ^ 8 := by unfold o097893 e721402; rw [key, div_pow]
    exact absurd this (ne_of_lt hnb)
  have hm : max (w (c 2)) (w (c 3)) = n746359 w c := by
    unfold measure_regular_on at hr
    split_ifs at hr with hem
    · have h4 := tuple_max_eq_nested_max_1 w c
      have hlt : max (w (c 0)) (w (c 1)) < n746359 w c := by
        unfold e721402 at hem; rwa [div_lt_one₀ (zero_lt_iff.mpr hN)] at hem
      apply le_antisymm (max_le (truncated_coefficient_le w c 2) (truncated_coefficient_le w c 3))
      rw [h4] at hlt ⊢
      rcases le_total (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) with h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h] at hlt; exact absurd hlt (lt_irrefl _)
    · have h1 := hr.1
      unfold e721402 at h1
      rw [valuation_size_transform, div_eq_one_iff_eq hN] at h1
      simpa [exi_116] using h1
  have h23 : w (c 2) = w (c 3) := by
    by_contra eva_108
    have e : loc_100 c = c 2 ^ 8 - c 3 ^ 8 := by unfold loc_100; linear_combination hs.eq
    have key : w (loc_100 c) = n746359 w c ^ 8 := by
      rw [e, ← hm]
      rcases lt_or_gt_of_ne eva_108 with h | h
      · rw [Valuation.map_sub_eq_of_lt_right _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
          map_pow, max_eq_right h.le]
      · rw [Valuation.map_sub_eq_of_lt_left _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
          map_pow, max_eq_left h.le]
    exact absurd key (ne_of_lt h_lt_156)
  refine ⟨hei_103, ?_⟩
  rw [← hm, h23, max_self]

lemma center_change_deriv {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ : F) (c : Fin 4 → F) (p r : F) (hc : ∀ i, c i ≠ 0)
    (hbe : loc_100 c ≠ 0) (h2 : (2 : F) ≠ 0) (hp : p ≠ 0) (hr : r ≠ 0) :
    valuation_center_1 D δ' c - valuation_center_1 D δ c =
      loc_100 c / c 3 ^ 8 * (p / c 3 ^ 2) ^ 2 / (c 1 / c 3) ^ 6 * (exi_101 D c 3 1 / p) ^ 2 *
        ((δ' (loc_100 c / c 3 ^ 8) - δ (loc_100 c / c 3 ^ 8) - φ * D (loc_100 c / c 3 ^ 8)) /
          (2 * (loc_100 c / c 3 ^ 8))) -
      8 * ((δ' (c 1 / c 3) - δ (c 1 / c 3) - φ * D (c 1 / c 3)) / (2 * (c 1 / c 3))) *
        (loc_100 c / c 3 ^ 8 * (p / c 3 ^ 2) ^ 2 / (c 1 / c 3) ^ 6 * (exi_101 D c 3 1 / p) ^ 2 -
          exi_101 D c 3 1 / p * ((c 0 / c 1) ^ 7 * (c 1 / c 3) * (exi_101 D c 0 1 / r)) *
            (r / c 3 ^ 2 * (p / c 3 ^ 2))) := by
  have h_loc_9582 : ∀ x : F, D (x ^ 8) = 8 * x ^ 7 * D x := fun x => by
    simp only [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
    norm_num
    ring
  have h0 := hc 0
  have h1 := hc 1
  have h3 := hc 3
  have h_loc_20087 : D (c 1 / c 3) = (c 3 * D (c 1) - c 1 * D (c 3)) / c 3 ^ 2 := by
    simp only [Derivation.leibniz_div, smul_eq_mul]
    field_simp
  have h_loc_1166 : D (loc_100 c) = 8 * c 0 ^ 7 * D (c 0) - 8 * c 1 ^ 7 * D (c 1) := by
    unfold loc_100; rw [map_sub, h_loc_9582, h_loc_9582]
  have h_le_4780 : D (loc_100 c / c 3 ^ 8) = (c 3 ^ 8 * (8 * c 0 ^ 7 * D (c 0) - 8 * c 1 ^ 7 * D (c 1)) -
      loc_100 c * (8 * c 3 ^ 7 * D (c 3))) / (c 3 ^ 8) ^ 2 := by
    simp only [Derivation.leibniz_div, smul_eq_mul]
    rw [h_loc_1166, h_loc_9582]
    field_simp
  unfold valuation_center_1 symbol lam
  rw [h_le_4780, h_loc_20087]
  generalize δ' (loc_100 c / c 3 ^ 8) = x1
  generalize δ (loc_100 c / c 3 ^ 8) = deformed_anticommutator
  generalize δ' (c 1 / c 3) = cubic_parameter_bound
  generalize δ (c 1 / c 3) = delta_le_initial_mul_pow_two
  have h_loc_18397 : c 0 ^ 8 - c 1 ^ 8 ≠ 0 := hbe
  unfold loc_100 exi_101
  field_simp
  ring

theorem derivation_change_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (c : Fin 4 → F) (h2 : w 2 < 1)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (hs : Com_101 D c) (hr : measure_regular_on D w δ c)
    (hnb : o097893 w c < e721402 w c ^ 8) :
    w (valuation_center_1 D δ' c - valuation_center_1 D δ c) ^ 2 ≤ max ((o153732 D w c * f670928 D w c) ^ 2) (p531163 D w c) := by
  by_cases h_le_6587 : (2 : F) = 0
  · have e : ∀ d : F → F, valuation_center_1 D d c = 0 := fun d => by simp [valuation_center_1, h_le_6587]
    rw [e δ', e δ, sub_zero, map_zero, zero_pow two_ne_zero]; exact zero_le
  have eva_108 := hs.ne
  have hbe : loc_100 c ≠ 0 := sub_ne_zero.mpr hs.off.1
  have hw0 : ∀ {x : F}, x ≠ 0 → w x ≠ 0 := fun hx => by rw [Ne, Valuation.zero_iff]; exact hx
  have hpos : ∀ {x : F}, x ≠ 0 → 0 < w x := fun hx => zero_lt_iff.mpr (hw0 hx)
  obtain ⟨hei_103, h3⟩ := pair_values_eq_of_regular_gap D w δ c hs hr hnb
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun q => w (exi_101 D c q.1 q.2))
  have h_loc_6878 : ∀ i j, w (exi_101 D c i j) ≤ w (exi_101 D c q.1 q.2) := fun i j => by
    rw [← hq]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2)) (Finset.mem_univ (i, j))
  set p := exi_101 D c q.1 q.2 with h_loc_5588
  have h_ne_zero_1031 : w (exi_101 D c 0 1) ≠ 0 := hw0 (hs.mat_109 0 1 (by decide))
  have hp0 : p ≠ 0 := by
    intro h
    have := h_loc_6878 0 1
    rw [h, map_zero, le_zero_iff] at this
    exact h_ne_zero_1031 this
  obtain ⟨r, hrv⟩ : ∃ r, w r = max (w (exi_101 D c 0 1)) (w (exi_101 D c 2 3)) := by
    rcases le_total (w (exi_101 D c 0 1)) (w (exi_101 D c 2 3)) with h | h
    · exact ⟨_, (max_eq_right h).symm⟩
    · exact ⟨_, (max_eq_left h).symm⟩
  have h_mem_778 : w (exi_101 D c 0 1) ≤ w r := hrv ▸ le_max_left _ _
  have hr0 : r ≠ 0 := by
    intro h
    rw [h, map_zero, le_zero_iff] at h_mem_778
    exact h_ne_zero_1031 h_mem_778
  have hem : e721402 w c = w (c 1 / c 3) := by unfold e721402; rw [hei_103, max_self, map_div₀, h3]
  have h_loc_12982 : o097893 w c = w (loc_100 c / c 3 ^ 8) := by unfold o097893; rw [map_div₀, map_pow, h3]
  have h_loc_20734 : f670928 D w c = w (p / c 3 ^ 2) := by unfold f670928; rw [hq, map_div₀, map_pow, h3]
  have h_le_1886 : o153732 D w c = w (r / c 3 ^ 2) := by unfold o153732; rw [← hrv, map_div₀, map_pow, h3]
  set A := r / c 3 ^ 2 * (p / c 3 ^ 2) with h_arg_14139
  set B := loc_100 c / c 3 ^ 8 * (p / c 3 ^ 2) ^ 2 / (c 1 / c 3) ^ 6 with h_arg_4920
  have h_loc_15025 : w 8 ≤ 1 := (valuation_eight_lt_one w h2).le
  have hs1 : w (exi_101 D c 3 1 / p) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (hpos hp0)]; exact h_loc_6878 3 1
  have h13 : w (c 1 / c 3) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (hpos (eva_108 3)), h3]; exact truncated_coefficient_le w c 1
  have mem_base_of_mem_dvr_localizations : w ((c 0 / c 1) ^ 7 * (c 1 / c 3) * (exi_101 D c 0 1 / r)) ≤ 1 := by
    rw [map_mul, map_mul, map_pow, map_div₀, hei_103, div_self (hw0 (eva_108 1)), one_pow, one_mul]
    calc _ ≤ 1 * 1 := mul_le_mul' h13 (by rw [map_div₀, div_le_one₀ (hpos hr0)]; exact h_mem_778)
      _ = 1 := one_mul 1
  have hG : loc_100 c / c 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ (eva_108 3))
  have hH : c 1 / c 3 ≠ 0 := div_ne_zero (eva_108 1) (eva_108 3)
  have hu1 : w ((δ' (loc_100 c / c 3 ^ 8) - δ (loc_100 c / c 3 ^ 8) - φ * D (loc_100 c / c 3 ^ 8)) /
      (2 * (loc_100 c / c 3 ^ 8))) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (hpos (mul_ne_zero h_le_6587 hG)), map_mul]; exact hc _
  have hu2 : w ((δ' (c 1 / c 3) - δ (c 1 / c 3) - φ * D (c 1 / c 3)) / (2 * (c 1 / c 3))) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (hpos (mul_ne_zero h_le_6587 hH)), map_mul]; exact hc _
  have hBs : w (B * (exi_101 D c 3 1 / p) ^ 2) ≤ w B := by
    rw [map_mul, map_pow]
    calc _ ≤ w B * 1 := mul_le_mul' le_rfl (pow_le_one₀ zero_le hs1)
      _ = w B := mul_one _
  have hAs : w (exi_101 D c 3 1 / p * ((c 0 / c 1) ^ 7 * (c 1 / c 3) * (exi_101 D c 0 1 / r)) * A) ≤ w A := by
    rw [map_mul, map_mul]
    calc _ ≤ 1 * 1 * w A := mul_le_mul' (mul_le_mul' hs1 mem_base_of_mem_dvr_localizations) le_rfl
      _ = w A := by rw [one_mul, one_mul]
  have hX : w (valuation_center_1 D δ' c - valuation_center_1 D δ c) ≤ max (w A) (w B) := by
    rw [center_change_deriv D δ δ' φ c p r eva_108 hbe h_le_6587 hp0 hr0, ← h_arg_4920, ← h_arg_14139]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
    · refine le_trans ?_ (le_max_right _ _)
      rw [map_mul]
      calc _ ≤ w B * 1 := mul_le_mul' hBs hu1
        _ = w B := mul_one _
    · rw [map_mul, map_mul]
      have combine_arithmetic_bounds : w (B * (exi_101 D c 3 1 / p) ^ 2 -
          exi_101 D c 3 1 / p * ((c 0 / c 1) ^ 7 * (c 1 / c 3) * (exi_101 D c 0 1 / r)) * A) ≤
          max (w A) (w B) :=
        le_trans (Valuation.map_sub _ _ _)
          (max_le (le_trans hBs (le_max_right _ _)) (le_trans hAs (le_max_left _ _)))
      calc _ ≤ 1 * 1 * max (w A) (w B) := mul_le_mul' (mul_le_mul' h_loc_15025 hu2) combine_arithmetic_bounds
        _ = max (w A) (w B) := by rw [one_mul, one_mul]
  have h4 : w 4 ≤ 1 := by
    have : (4 : F) = 2 ^ 2 := by norm_num
    rw [this, map_pow]; exact pow_le_one₀ zero_le h2.le
  have h_ne_zero_364 : e721402 w c ≠ 0 := by rw [hem]; exact hw0 hH
  have h_ne_zero_1225 : o097893 w c ≠ 0 := by rw [h_loc_12982]; exact hw0 hG
  have h_lt_64 : f670928 D w c ^ 4 * o097893 w c ^ 2 / (e721402 w c ^ 4 * e721402 w c ^ 8) ≤ p531163 D w c := by
    unfold p531163
    apply div_le_div_of_nonneg_left zero_le
    · exact zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ h_ne_zero_364)
        (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr h_ne_zero_1225) (le_max_left _ _))))
    · refine mul_le_mul' le_rfl (max_le hnb.le ?_)
      calc w 4 * e721402 w c ^ 8 ≤ 1 * e721402 w c ^ 8 := mul_le_mul' h4 le_rfl
        _ = e721402 w c ^ 8 := one_mul _
  have h_le_3586 : w B ^ 2 = f670928 D w c ^ 4 * o097893 w c ^ 2 / (e721402 w c ^ 4 * e721402 w c ^ 8) := by
    rw [h_loc_20734, h_loc_12982, hem, ← map_pow]
    have e : B ^ 2 = (p / c 3 ^ 2) ^ 4 * (loc_100 c / c 3 ^ 8) ^ 2 /
        ((c 1 / c 3) ^ 4 * (c 1 / c 3) ^ 8) := by rw [h_arg_4920]; ring
    rw [e]; simp only [map_pow, map_mul, map_div₀]
  have h_mem_1180 : w A = o153732 D w c * f670928 D w c := by rw [h_le_1886, h_loc_20734, h_arg_14139, map_mul]
  have hsq := pow_le_pow_left₀ zero_le hX 2
  rcases le_total (w A) (w B) with h | h
  · rw [max_eq_right h, h_le_3586] at hsq
    exact le_trans hsq (le_trans h_lt_64 (le_max_right _ _))
  · rw [max_eq_left h, h_mem_1180] at hsq
    exact le_trans hsq (le_max_left _ _)

lemma leibniz_error_le {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ)
    (g h : F) : w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
  have := hap.mul g h
  rwa [Nat.cast_ofNat] at this

lemma square_derivative_error_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ)
    (h2 : w 2 < 1) (y t : F) (hy : w (δ y - t) ≤ w 2 * w y) :
    w (δ (y ^ 2) - 2 * y * t) ≤ w 2 * w y ^ 2 := by
  have e : δ (y ^ 2) - 2 * y * t = (δ (y * y) - y * δ y - y * δ y) + 2 * y * (δ y - t) := by
    rw [sq]; ring
  rw [e]
  apply Valuation.map_add_le
  · calc _ ≤ w 2 * (w y * w y) := leibniz_error_le w δ hap y y
      _ = w 2 * w y ^ 2 := by rw [sq]
  · rw [map_mul, map_mul]
    calc w 2 * w y * w (δ y - t) ≤ w 2 * w y * (w 2 * w y) := mul_le_mul' le_rfl hy
      _ ≤ 1 * w y * (w 2 * w y) := mul_le_mul' (mul_le_mul' h2.le le_rfl) le_rfl
      _ = w 2 * w y ^ 2 := by rw [one_mul, sq, mul_left_comm]

lemma eighth_power_error_of_weighted {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ)
    (h2 : w 2 < 1) (x : F) : w (δ (x ^ 8) - 8 * x ^ 7 * δ x) ≤ w 2 * w x ^ 8 := by
  have s1 := square_derivative_error_bound w δ hap h2 x (δ x) (by simp)
  have s2 := square_derivative_error_bound w δ hap h2 (x ^ 2) (2 * x * δ x) (by rw [map_pow]; exact s1)
  have mul_vec_eq_zero_of_det_ne_zero := square_derivative_error_bound w δ hap h2 ((x ^ 2) ^ 2) (2 * x ^ 2 * (2 * x * δ x))
    (by rw [map_pow]; exact s2)
  have e1 : ((x ^ 2) ^ 2) ^ 2 = x ^ 8 := by ring
  have e2 : 2 * (x ^ 2) ^ 2 * (2 * x ^ 2 * (2 * x * δ x)) = 8 * x ^ 7 * δ x := by ring
  have spe_100 : w ((x ^ 2) ^ 2) ^ 2 = w x ^ 8 := by rw [← map_pow, e1, map_pow]
  rw [e1, e2, spe_100] at mul_vec_eq_zero_of_det_ne_zero
  exact mul_vec_eq_zero_of_det_ne_zero

lemma sub_one_lt_of_eighth_pow {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (A : F)
    (hA : w A = 1) (h_loc_9582 : w (A ^ 8 - 1) < 1) : w (A - 1) < 1 := by
  by_contra hc'
  have hc := not_lt.mp hc'
  have h1 : w (A - 1) = 1 :=
    le_antisymm (le_trans (Valuation.map_sub _ _ _) (by simp [hA])) hc
  have step : ∀ y : F, w y = 1 → w (y + 2) = 1 := fun y hy => by
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [hy]; exact h2), hy]
  have p1 : w (A + 1) = 1 := by rw [show A + 1 = (A - 1) + 2 by ring]; exact step _ h1
  have p2 : w (A ^ 2 - 1) = 1 := by
    rw [show A ^ 2 - 1 = (A - 1) * (A + 1) by ring, map_mul, h1, p1, one_mul]
  have projection_eq_of_bracket_eq_zero : w (A ^ 2 + 1) = 1 := by rw [show A ^ 2 + 1 = (A ^ 2 - 1) + 2 by ring]; exact step _ p2
  have transpose_mul_form_eq_form_mul : w (A ^ 4 - 1) = 1 := by
    rw [show A ^ 4 - 1 = (A ^ 2 - 1) * (A ^ 2 + 1) by ring, map_mul, p2, projection_eq_of_bracket_eq_zero, one_mul]
  have closed_pair_orbit_bound : w (A ^ 4 + 1) = 1 := by rw [show A ^ 4 + 1 = (A ^ 4 - 1) + 2 by ring]; exact step _ transpose_mul_form_eq_form_mul
  have mul_vec_mem : w (A ^ 8 - 1) = 1 := by
    rw [show A ^ 8 - 1 = (A ^ 4 - 1) * (A ^ 4 + 1) by ring, map_mul, transpose_mul_form_eq_form_mul, closed_pair_orbit_bound, one_mul]
  rw [mul_vec_mem] at h_loc_9582
  exact lt_irrefl _ h_loc_9582

lemma eighth_power_error_near_one {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ) (h2 : w 2 < 1) (h_le_6587 : (2 : F) ≠ 0)
    (hR : ∀ B : F, w (B - 1) < 1 → w (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) ≤
      max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))))
    (h A : F) (hh : h ≠ 0) (hA : w A = 1) (h_loc_20418 : w (A ^ 8 - 1) < 1) (T : Γ)
    (hT : w (D h) ≤ T) (hY : w (4 * (δ (h * A) * D h - δ h * D (h * A))) ≤ w h * T) :
    w (D h * (δ (h ^ 8 * (A ^ 8 - 1)) * D h - δ h * D (h ^ 8 * (A ^ 8 - 1))) / (2 * h ^ 6)) ≤
      (w h * T) ^ 2 := by
  have hA1 := sub_one_lt_of_eighth_pow w h2 A hA h_loc_20418
  have exists_norm_reduction : w 2 ≤ 1 := h2.le
  have h_ne_zero_401 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' exists_norm_reduction exists_norm_reduction
  have hAn : ∀ n : ℕ, w (A ^ n) = 1 := fun n => by rw [map_pow, hA, one_pow]
  have h_loc_4681 : 0 < w h := by rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr hh
  have h_loc_3017 := hR A hA1
  have h_loc_5287 := eighth_power_error_of_weighted w δ hap h2 h
  set G := A ^ 8 - 1 with h_loc_7129
  have continuous_matrix_eq : w G ≤ 1 := h_loc_20418.le
  have h_loc_14438 := leibniz_error_le w δ hap (h ^ 8) G
  have rename_middle_index := leibniz_error_le w δ hap h A
  have hD1 : D (h ^ 8 * G) = h ^ 8 * (8 * A ^ 7 * D A) + G * (8 * h ^ 7 * D h) := by
    simp only [h_loc_7129, Derivation.leibniz, Derivation.leibniz_pow, map_sub,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  have analytic_norm_bound_eq : D (h * A) = h * D A + A * D h := by
    rw [Derivation.leibniz]; simp only [smul_eq_mul]
  have key : D h * (δ (h ^ 8 * G) * D h - δ h * D (h ^ 8 * G)) / (2 * h ^ 6) =
      A ^ 7 * h * D h * (4 * (δ (h * A) * D h - δ h * D (h * A))) + h ^ 2 * D h ^ 2 *
        (-(4 * A ^ 7 * (δ (h * A) - h * δ A - A * δ h) / h) +
          (A ^ 4 - 1 + (δ G / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1))) +
          (G * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * G) - h ^ 8 * δ G - G * δ (h ^ 8))) /
            (2 * h ^ 8)) := by
    rw [hD1, analytic_norm_bound_eq]
    field_simp
    ring
  rw [key]
  generalize 4 * (δ (h * A) * D h - δ h * D (h * A)) = Z at hY
  generalize δ (h * A) - h * δ A - A * δ h = spe_100 at rename_middle_index
  generalize δ G / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1) = E at h_loc_3017
  generalize δ (h ^ 8) - 8 * h ^ 7 * δ h = e2 at h_loc_5287
  generalize δ (h ^ 8 * G) - h ^ 8 * δ G - G * δ (h ^ 8) = e1 at h_loc_14438
  have r1 : w (4 * A ^ 7 * spe_100 / h) ≤ 1 := by
    rw [map_div₀, div_le_one₀ h_loc_4681, map_mul, map_mul, hAn, mul_one]
    calc w 4 * w spe_100 ≤ 1 * (w 2 * (w h * w A)) := mul_le_mul' h_ne_zero_401 rename_middle_index
      _ ≤ 1 * (1 * (w h * 1)) := by rw [hA]; exact mul_le_mul' le_rfl (mul_le_mul' exists_norm_reduction le_rfl)
      _ = w h := by rw [one_mul, one_mul, mul_one]
  have r2 : w (A ^ 4 - 1 + E) ≤ 1 := by
    apply Valuation.map_add_le
    · exact le_trans (Valuation.map_sub _ _ _) (by rw [hAn, map_one, max_self])
    · refine le_trans h_loc_3017 (max_le ?_ (max_le h_ne_zero_401 continuous_matrix_eq))
      rw [map_mul]
      exact mul_le_one' exists_norm_reduction (le_trans (Valuation.map_sub _ _ _) (by rw [hAn, map_one, max_self]))
  have add_le_mul_add_div : w ((G * e2 + e1) / (2 * h ^ 8)) ≤ 1 := by
    have hd : 0 < w (2 * h ^ 8) := by
      rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr (mul_ne_zero h_le_6587 (pow_ne_zero _ hh))
    rw [map_div₀, div_le_one₀ hd, map_mul w 2, map_pow]
    apply Valuation.map_add_le
    · rw [map_mul]
      calc w G * w e2 ≤ 1 * (w 2 * w h ^ 8) := mul_le_mul' continuous_matrix_eq h_loc_5287
        _ = w 2 * w h ^ 8 := one_mul _
    · calc w e1 ≤ w 2 * (w (h ^ 8) * w G) := h_loc_14438
        _ ≤ w 2 * (w (h ^ 8) * 1) := mul_le_mul' le_rfl (mul_le_mul' le_rfl continuous_matrix_eq)
        _ = w 2 * w h ^ 8 := by rw [mul_one, map_pow]
  have h_loc_10868 : w (-(4 * A ^ 7 * spe_100 / h) + (A ^ 4 - 1 + E) + (G * e2 + e1) / (2 * h ^ 8)) ≤ 1 :=
    Valuation.map_add_le _ (Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact r1) r2) add_le_mul_add_div
  apply Valuation.map_add_le
  · rw [map_mul, map_mul, map_mul, hAn, one_mul, sq]
    exact mul_le_mul' (mul_le_mul' le_rfl hT) hY
  · rw [map_mul, map_mul, map_pow, map_pow, mul_pow]
    calc w h ^ 2 * w (D h) ^ 2 * _ ≤ w h ^ 2 * T ^ 2 * 1 :=
          mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' hT 2)) h_loc_10868
      _ = w h ^ 2 * T ^ 2 := mul_one _

theorem dyadic_fiber_estimate_1 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (lattice_period_condition_holds : Bou_100)
    (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (hs : Com_101 D c) (hr : measure_regular_on D w δ c) (hem : e721402 w c < 1)
    (hnb : o097893 w c < e721402 w c ^ 8) :
    w (valuation_center_1 D δ c) ^ 2 ≤ max (max ((o153732 D w c * f670928 D w c) ^ 2) (p531163 D w c)) ((e721402 w c * f670928 D w c) ^ 4) := by
  have hn : n746359 w c ≠ 0 := valuation_factor_ne_zero w c hs.ne
  have hnp : 0 < n746359 w c := zero_lt_iff.mpr hn
  have h_le_6587 : (2 : F) ≠ 0 := by
    have e : algebraMap K F 2 = 2 := map_ofNat _ 2
    rw [← e]; exact (map_ne_zero _).mpr two_ne_zero
  have h_le_8669 : max (w (c 0)) (w (c 1)) < n746359 w c := by
    have := hem; unfold e721402 at this; rwa [div_lt_one₀ hnp] at this
  have hbe : w (loc_100 c) < max (w (c 0)) (w (c 1)) ^ 8 := by
    have := hnb; unfold o097893 e721402 at this
    rwa [div_pow, div_lt_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero _ hn))] at this
  have hei_103 : w (c 0) = w (c 1) := by
    rcases lt_trichotomy (w (c 0)) (w (c 1)) with hlt | heq | hgt
    · exfalso
      have e : w (loc_100 c) = w (c 1) ^ 8 := by
        unfold loc_100
        rw [Valuation.map_sub_eq_of_lt_right _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)), map_pow]
      rw [e, max_eq_right hlt.le] at hbe; exact lt_irrefl _ hbe
    · exact heq
    · exfalso
      have e : w (loc_100 c) = w (c 0) ^ 8 := by
        unfold loc_100
        rw [Valuation.map_sub_eq_of_lt_left _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hgt zero_le (by norm_num)), map_pow]
      rw [e, max_eq_left hgt.le] at hbe; exact lt_irrefl _ hbe
  have h3 : w (c 3) = n746359 w c := by
    apply le_antisymm (truncated_coefficient_le w c 3)
    by_contra h_loc_24669
    have hlt := not_le.mp h_loc_24669
    have finite_prime_condition_of_max_valuation_diff := tuple_max_eq_nested_max_1 w c
    have h2n : w (c 2) = n746359 w c := by
      apply le_antisymm (truncated_coefficient_le w c 2)
      by_contra h2'
      have := max_lt h_le_8669 (max_lt (not_le.mp h2') hlt)
      rw [← finite_prime_condition_of_max_valuation_diff] at this; exact lt_irrefl _ this
    have eq : c 3 ^ 8 - c 2 ^ 8 = -(loc_100 c) := by unfold loc_100; linear_combination hs.eq
    have wed_100 : w (c 3 ^ 8 - c 2 ^ 8) = n746359 w c ^ 8 := by
      rw [Valuation.map_sub_eq_of_lt_right _ (by
        rw [map_pow, map_pow, h2n]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)), map_pow, h2n]
    rw [eq, Valuation.map_neg] at wed_100
    have hp : max (w (c 0)) (w (c 1)) ^ 8 < n746359 w c ^ 8 := pow_lt_pow_left₀ h_le_8669 zero_le (by norm_num)
    rw [wed_100] at hbe; exact lt_irrefl _ (lt_trans hbe hp)
  have hc3 : c 3 ≠ 0 := hs.ne 3
  have hN : w (c 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr hc3
  obtain ⟨h, h_le_3732⟩ : ∃ h, c 1 = c 3 * h := ⟨c 1 / c 3, by field_simp⟩
  have h_ne_zero_782 : h ≠ 0 := by rintro rfl; exact hs.ne 1 (by rw [h_le_3732, mul_zero])
  obtain ⟨A, h_ne_zero_861⟩ : ∃ A, c 0 = c 3 * (h * A) := ⟨c 0 / (c 3 * h), by field_simp⟩
  have h_loc_7383 : w (c 1) = w (c 3) * w h := by rw [h_le_3732, map_mul]
  have h_loc_3235 : e721402 w c = w h := by
    unfold e721402; rw [hei_103, max_self, ← h3, h_loc_7383, mul_div_cancel_left₀ _ hN]
  have hA : w A = 1 := by
    have e : w (c 3) * w h * w A = w (c 3) * w h * 1 := by
      have e0 := hei_103
      rw [h_ne_zero_861, h_le_3732, map_mul, map_mul, map_mul, ← mul_assoc] at e0
      rw [mul_one]; exact e0
    exact mul_left_cancel₀ (mul_ne_zero hN ((Valuation.ne_zero_iff w).mpr h_ne_zero_782)) e
  have h_loc_3933 : A ^ 8 - 1 = loc_100 c / (c 3 * h) ^ 8 := by
    unfold loc_100; rw [h_ne_zero_861, h_le_3732]; field_simp
  have hne_106 : A ^ 8 - 1 ≠ 0 := by
    rw [h_loc_3933]; refine div_ne_zero ?_ (pow_ne_zero _ (mul_ne_zero hc3 h_ne_zero_782))
    unfold loc_100; exact sub_ne_zero.mpr hs.off.1
  have h_loc_20418 : w (A ^ 8 - 1) < 1 := by
    rw [h_loc_3933, map_div₀, map_pow, div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _
      ((Valuation.ne_zero_iff w).mpr (mul_ne_zero hc3 h_ne_zero_782)))), ← h_le_3732]
    rwa [hei_103, max_self] at hbe
  have h_loc_9086 : valuation_center_1 D δ c =
      D h * (δ (h ^ 8 * (A ^ 8 - 1)) * D h - δ h * D (h ^ 8 * (A ^ 8 - 1))) / (2 * h ^ 6) := by
    have hg : loc_100 c / c 3 ^ 8 = h ^ 8 * (A ^ 8 - 1) := by
      unfold loc_100; rw [h_ne_zero_861, h_le_3732]; field_simp
    have hq : c 1 / c 3 = h := by rw [h_le_3732]; field_simp
    unfold valuation_center_1 symbol lam exi_101
    rw [hg, hq]
    unfold loc_100
    rw [h_ne_zero_861, h_le_3732, Derivation.leibniz D (c 3) h]
    simp only [smul_eq_mul]
    field_simp
    ring
  have h_loc_1568 := hr
  unfold measure_regular_on at h_loc_1568
  rw [if_pos hem] at h_loc_1568
  have hmn := h_loc_1568.2
  have hT : w (D h) ≤ f670928 D w c := by
    have e : exi_101 D c 3 1 = c 3 ^ 2 * D h := by
      unfold exi_101; rw [h_le_3732, Derivation.leibniz D (c 3) h]; simp only [smul_eq_mul]; ring
    have hp := valuation_entry_le_factor_mul_norm_sq (D := D) w c hn 3 1
    rw [e, map_mul, map_pow, h3, mul_comm (f670928 D w c)] at hp
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 2 hn))).mp hp
  have h_loc_23 : w (D (h * A)) ≤ f670928 D w c := by
    have e : exi_101 D c 3 0 = c 3 ^ 2 * D (h * A) := by
      unfold exi_101; rw [h_ne_zero_861, Derivation.leibniz D (c 3) (h * A)]; simp only [smul_eq_mul]; ring
    have hp := valuation_entry_le_factor_mul_norm_sq (D := D) w c hn 3 0
    rw [e, map_mul, map_pow, h3, mul_comm (f670928 D w c)] at hp
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 2 hn))).mp hp
  have hY : w (4 * (δ (h * A) * D h - δ h * D (h * A))) ≤ w h * f670928 D w c := by
    have h_loc_6389 : c 3 ^ 3 * (4 * (δ (h * A) * D h - δ h * D (h * A))) = -(m768693 D δ c 2) -
        4 * c 3 ^ 2 * ((δ (c 3 * (h * A)) - c 3 * δ (h * A) - h * A * δ (c 3)) * D h -
          (δ (c 3 * h) - c 3 * δ h - h * δ (c 3)) * D (h * A)) := by
      unfold m768693
      rw [coefficient_det_third]
      simp only [Function.comp_apply]
      unfold exi_101
      rw [h_ne_zero_861, h_le_3732, Derivation.leibniz D (c 3) (h * A), Derivation.leibniz D (c 3) h]
      simp only [smul_eq_mul]
      ring
    have hmi : w (m768693 D δ c 2) ≤ w (c 3) ^ 3 * (w h * f670928 D w c) := by
      have e : w (m768693 D δ c 2) = exi_136 D w δ c 2 * n746359 w c ^ 3 := by
        unfold exi_136; rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
      rw [e, h3, mul_comm, ← h_loc_3235]; exact mul_le_mul' le_rfl hmn.le
    have finite_prime_condition_of_max_valuation_diff := leibniz_error_le w δ hap (c 3) (h * A)
    have integral_polynomial_hypothesis_of_aux_conditions := leibniz_error_le w δ hap (c 3) h
    have exists_norm_reduction : w 2 ≤ 1 := h2.le
    have h_ne_zero_401 : w 4 ≤ 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' exists_norm_reduction exists_norm_reduction
    have hwu : w (h * A) = w h := by rw [map_mul, hA, mul_one]
    rw [hwu] at finite_prime_condition_of_max_valuation_diff
    have h_mem_588 : w (4 * c 3 ^ 2 * ((δ (c 3 * (h * A)) - c 3 * δ (h * A) - h * A * δ (c 3)) * D h -
        (δ (c 3 * h) - c 3 * δ h - h * δ (c 3)) * D (h * A))) ≤ w (c 3) ^ 3 * (w h * f670928 D w c) := by
      rw [map_mul, map_mul, map_pow]
      have combine_arithmetic_bounds : w ((δ (c 3 * (h * A)) - c 3 * δ (h * A) - h * A * δ (c 3)) * D h -
          (δ (c 3 * h) - c 3 * δ h - h * δ (c 3)) * D (h * A)) ≤
          w 2 * (w (c 3) * w h) * f670928 D w c := by
        apply Valuation.map_sub_le
        · rw [map_mul]; exact mul_le_mul' finite_prime_condition_of_max_valuation_diff hT
        · rw [map_mul]; exact mul_le_mul' integral_polynomial_hypothesis_of_aux_conditions h_loc_23
      calc w 4 * w (c 3) ^ 2 * _ ≤ 1 * w (c 3) ^ 2 * (1 * (w (c 3) * w h) * f670928 D w c) :=
            mul_le_mul' (mul_le_mul' h_ne_zero_401 le_rfl) (le_trans combine_arithmetic_bounds
              (mul_le_mul' (mul_le_mul' exists_norm_reduction le_rfl) le_rfl))
        _ = w (c 3) ^ 3 * (w h * f670928 D w c) := by
            rw [one_mul, one_mul, show w (c 3) ^ 3 = w (c 3) ^ 2 * w (c 3) from pow_succ _ 2]
            ac_rfl
    have szp_100 : w (c 3 ^ 3 * (4 * (δ (h * A) * D h - δ h * D (h * A)))) ≤
        w (c 3) ^ 3 * (w h * f670928 D w c) := by
      rw [h_loc_6389]
      exact Valuation.map_sub_le _ (by rw [Valuation.map_neg]; exact hmi) h_mem_588
    rw [map_mul, map_pow] at szp_100
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 3 hN))).mp szp_100
  have hbound := eighth_power_error_near_one D w δ hap h2 h_le_6587 ((lattice_period_condition_holds K F w δ h2 hap).2) h A h_ne_zero_782 hA h_loc_20418
    (f670928 D w c) hT hY
  rw [← h_loc_9086, ← h_loc_3235] at hbound
  calc w (valuation_center_1 D δ c) ^ 2 ≤ ((e721402 w c * f670928 D w c) ^ 2) ^ 2 := pow_le_pow_left' hbound 2
    _ = (e721402 w c * f670928 D w c) ^ 4 := by rw [← pow_mul]
    _ ≤ _ := le_max_right _ _

lemma le_of_log_le_3 {x y : Γ} (hx : Z x) (hy : Z y) (h : L x ≤ L y) : x ≤ y := by
  by_contra h'
  exact absurd h (not_le.mpr (strict_mono_on_l hy hx (not_le.mp h')))

lemma height_eq_of_pair_values {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a c : Fin 4 → F) (π : Fin 4 → Fin 4) (hπ : ∀ k, ∃ i, π i = k)
    (hn : n746359 w c = n746359 w a) (hp : ∀ i j, w (exi_101 D c i j) = w (exi_101 D a (π i) (π j))) :
    f670928 D w c = f670928 D w a := by
  unfold f670928
  rw [hn]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun q _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D a q.1 q.2))
      (Finset.mem_univ (π q.1, π q.2))
  · refine Finset.sup_le fun q _ => ?_
    obtain ⟨i, hi⟩ := hπ q.1
    obtain ⟨j, hj⟩ := hπ q.2
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2))
      (Finset.mem_univ (i, j))
    have e := hp i j
    rw [hi, hj] at e
    exact le_trans e.symm.le this

lemma pair_value_unit_mul {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a u : Fin 4 → F) (π : Fin 4 → Fin 4) (hu : ∀ i, w (u i) = 1)
    (hD : ∀ i, D (u i) = 0) (i j : Fin 4) :
    w (exi_101 D (fun k => u k * a (π k)) i j) = w (exi_101 D a (π i) (π j)) := by
  have e : exi_101 D (fun k => u k * a (π k)) i j = u i * u j * exi_101 D a (π i) (π j) := by
    simp only [exi_101, Derivation.leibniz, hD, smul_eq_mul, mul_zero, add_zero]; ring
  rw [e, map_mul, map_mul, hu, hu, one_mul, one_mul]

lemma height_twist {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : f670928 D w (exi_103 a ζ q) = f670928 D w a := by
  have h1 := valuation_eq_one_of_pow_eq_neg_one w ζ hζ
  have key : ∃ (u : Fin 4 → F) (π : Fin 4 → Fin 4), (∀ k, ∃ i, π i = k) ∧
      (∀ i, w (u i) = 1) ∧ (∀ i, D (u i) = 0) ∧ exi_103 a ζ q = fun k => u k * a (π k) := by
    have def_101 : ∀ i : Fin 4, w ((fun _ => (1 : F)) i) = 1 := fun _ => map_one w
    have ist_100 : ∀ i : Fin 4, D ((fun _ => (1 : F)) i) = 0 := fun _ => D.map_one_eq_zero
    have map_zeta_ratio_inv_action : ∀ i : Fin 4, w (![1, ζ, 1, ζ] i) = 1 := fun i => by
      fin_cases i <;> simp [h1]
    have determinant_product_equations_of_fintype : ∀ i : Fin 4, D (![1, ζ, 1, ζ] i) = 0 := fun i => by
      fin_cases i <;> simp [hD]
    obtain ⟨i, s⟩ := q
    fin_cases i <;> cases s
    · exact ⟨_, ![0, 1, 2, 3], by decide, def_101, ist_100, by
        funext k; fin_cases k <;> simp [exi_103, max_101, pro_100]⟩
    · exact ⟨_, ![2, 3, 0, 1], by decide, def_101, ist_100, by
        funext k; fin_cases k <;> simp [exi_103, max_101, pro_100, exi_116]⟩
    · exact ⟨_, ![0, 2, 1, 3], by decide, def_101, ist_100, by
        funext k; fin_cases k <;> simp [exi_103, max_101, pro_100]⟩
    · exact ⟨_, ![1, 3, 0, 2], by decide, def_101, ist_100, by
        funext k; fin_cases k <;> simp [exi_103, max_101, pro_100, exi_116]⟩
    · exact ⟨_, ![0, 3, 2, 1], by decide, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, by
        funext k; fin_cases k <;> simp [exi_103, max_101, pro_100]⟩
    · exact ⟨_, ![2, 1, 0, 3], by decide, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, by
        funext k; fin_cases k <;> simp [exi_103, max_101, pro_100, exi_116]⟩
  obtain ⟨u, π, hπ, hu, h_loc_14607, hc⟩ := key
  refine height_eq_of_pair_values w a _ π hπ (sup_104 w a ζ hζ q) fun i j => ?_
  rw [hc]
  exact pair_value_unit_mul w a u π hu h_loc_14607 i j

lemma pair_deriv_identity {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    {D : Derivation K F F} (b : Fin 4 → F) (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    b 0 * b 2 ^ 7 * exi_101 D b 2 3 = b 3 * b 1 ^ 7 * exi_101 D b 0 1 + loc_100 b * exi_101 D b 0 3 ∧
    b 1 * b 3 ^ 7 * exi_101 D b 2 3 = b 2 * b 0 ^ 7 * exi_101 D b 0 1 + loc_100 b * exi_101 D b 1 2 := by
  have R : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
    have hd := congrArg D hb
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hd
    norm_num at hd
    have h_loc_9582 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h_loc_9582
    linear_combination hd
  constructor
  · unfold exi_101 loc_100; linear_combination (b 0 * b 3) * R - (b 0 * D (b 3)) * hb
  · unfold exi_101 loc_100; linear_combination (b 1 * b 2) * R - (b 1 * D (b 2)) * hb

lemma local_le_max_factor {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    {D : Derivation K F F} (w : Valuation F Γ) (b : Fin 4 → F) (hs : Com_101 D b)
    (he : e721402 w b < 1) : o153732 D w b ≤ max (exists_factorial_unit_bound D w b) (e721402 w b * f670928 D w b) := by
  have hn : n746359 w b ≠ 0 := valuation_factor_ne_zero w b hs.ne
  have form_nonneg_of_mem : 0 < n746359 w b := zero_lt_iff.mpr hn
  have hP : ∀ i j, w (exi_101 D b i j) ≤ f670928 D w b * n746359 w b ^ 2 := valuation_entry_le_factor_mul_norm_sq w b hn
  have hpn : w (exi_101 D b 0 1) = exists_factorial_unit_bound D w b * n746359 w b ^ 2 := by
    unfold exists_factorial_unit_bound; rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
  have h_le_902 : e721402 w b * n746359 w b = max (w (b 0)) (w (b 1)) := by
    unfold e721402; rw [div_mul_cancel₀ _ hn]
  have height_comparison_of_auxiliary_hypotheses : max (w (b 0)) (w (b 1)) < n746359 w b := by
    have := he; unfold e721402 at this; rwa [div_lt_one₀ form_nonneg_of_mem] at this
  have hbe : w (loc_100 b) ≤ max (w (b 0)) (w (b 1)) ^ 8 := by
    calc w (loc_100 b) ≤ max (w (b 0 ^ 8)) (w (b 1 ^ 8)) := Valuation.map_sub _ _ _
      _ ≤ _ := by
        rw [map_pow, map_pow]
        exact max_le (pow_le_pow_left₀ zero_le (le_max_left _ _) 8)
          (pow_le_pow_left₀ zero_le (le_max_right _ _) 8)
  set n := n746359 w b with h_arg_14238
  set M := max (exists_factorial_unit_bound D w b) (e721402 w b * f670928 D w b) with hM
  set t := max (w (b 0)) (w (b 1)) with ht
  have h0 : w (b 0) < n := lt_of_le_of_lt (le_max_left _ _) height_comparison_of_auxiliary_hypotheses
  have h1 : w (b 1) < n := lt_of_le_of_lt (le_max_right _ _) height_comparison_of_auxiliary_hypotheses
  have h2 : w (b 2) = n := le_antisymm (truncated_coefficient_le w b 2) (not_lt.mp fun h =>
    prime_power_modulus_comparison w b hs.eq hn 0 1 2 (by decide) (by decide) (by decide) h0 h1 h)
  have h3 : w (b 3) = n := le_antisymm (truncated_coefficient_le w b 3) (not_lt.mp fun h =>
    prime_power_modulus_comparison w b hs.eq hn 0 1 3 (by decide) (by decide) (by decide) h0 h1 h)
  have hp1 : w (exi_101 D b 0 1) ≤ M * n ^ 2 := by
    rw [hpn]; exact mul_le_mul' (le_max_left _ _) le_rfl
  have hnt : n * t ^ 7 ≤ t * n ^ 7 := by
    calc n * t ^ 7 = t * (n * t ^ 6) := by rw [(pow_succ t 6 : t ^ 7 = t ^ 6 * t)]; ac_rfl
      _ ≤ t * (n * n ^ 6) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le height_comparison_of_auxiliary_hypotheses.le 6))
      _ = t * n ^ 7 := by rw [(pow_succ' n 6 : n ^ 7 = n * n ^ 6)]
  have key : ∀ x y : Γ, x ≤ max (n * t ^ 7 * w (exi_101 D b 0 1)) (t ^ 8 * y) →
      y ≤ f670928 D w b * n ^ 2 → x ≤ t * n ^ 7 * (M * n ^ 2) := by
    intro x y hx hy
    refine le_trans hx (max_le ?_ ?_)
    · calc n * t ^ 7 * w (exi_101 D b 0 1) ≤ n * t ^ 7 * (M * n ^ 2) := mul_le_mul' le_rfl hp1
        _ ≤ t * n ^ 7 * (M * n ^ 2) := mul_le_mul' hnt le_rfl
    · calc t ^ 8 * y ≤ t ^ 8 * (f670928 D w b * n ^ 2) := mul_le_mul' le_rfl hy
        _ = t ^ 7 * (e721402 w b * n) * (f670928 D w b * n ^ 2) := by
          rw [h_le_902, (pow_succ t 7 : t ^ 8 = t ^ 7 * t)]
        _ = n * t ^ 7 * ((e721402 w b * f670928 D w b) * n ^ 2) := by ac_rfl
        _ ≤ n * t ^ 7 * (M * n ^ 2) :=
          mul_le_mul' le_rfl (mul_le_mul' (le_max_right _ _) le_rfl)
        _ ≤ t * n ^ 7 * (M * n ^ 2) := mul_le_mul' hnt le_rfl
  have htne : t ≠ 0 := by
    intro h_loc_23187
    have := le_max_left (w (b 0)) (w (b 1))
    rw [← ht, h_loc_23187, le_zero_iff, Valuation.zero_iff] at this
    exact hs.ne 0 this
  have exc_101 : 0 < t * n ^ 7 := zero_lt_iff.mpr (mul_ne_zero htne (pow_ne_zero _ hn))
  obtain ⟨e1, e2⟩ := pair_deriv_identity (D := D) b hs.eq
  have h_ne_zero_191 : w (exi_101 D b 2 3) ≤ M * n ^ 2 := by
    apply le_of_mul_le_mul_left _ exc_101
    rcases le_total (w (b 1)) (w (b 0)) with h | h
    · have denominator_mul_height_le_prod : t = w (b 0) := max_eq_left h
      apply key _ (w (exi_101 D b 0 3)) _ (hP 0 3)
      calc t * n ^ 7 * w (exi_101 D b 2 3) = w (b 0 * b 2 ^ 7 * exi_101 D b 2 3) := by
            rw [map_mul, map_mul, map_pow, h2, denominator_mul_height_le_prod]
        _ = w (b 3 * b 1 ^ 7 * exi_101 D b 0 1 + loc_100 b * exi_101 D b 0 3) := by rw [e1]
        _ ≤ max (w (b 3 * b 1 ^ 7 * exi_101 D b 0 1)) (w (loc_100 b * exi_101 D b 0 3)) :=
            Valuation.map_add _ _ _
        _ ≤ _ := by
            refine max_le_max ?_ ?_
            · rw [map_mul, map_mul, map_pow, h3]
              exact mul_le_mul' (mul_le_mul' le_rfl
                (pow_le_pow_left₀ zero_le (le_max_right _ _) 7)) le_rfl
            · rw [map_mul]; exact mul_le_mul' hbe le_rfl
    · have denominator_mul_height_le_prod : t = w (b 1) := max_eq_right h
      apply key _ (w (exi_101 D b 1 2)) _ (hP 1 2)
      calc t * n ^ 7 * w (exi_101 D b 2 3) = w (b 1 * b 3 ^ 7 * exi_101 D b 2 3) := by
            rw [map_mul, map_mul, map_pow, h3, denominator_mul_height_le_prod]
        _ = w (b 2 * b 0 ^ 7 * exi_101 D b 0 1 + loc_100 b * exi_101 D b 1 2) := by rw [e2]
        _ ≤ max (w (b 2 * b 0 ^ 7 * exi_101 D b 0 1)) (w (loc_100 b * exi_101 D b 1 2)) :=
            Valuation.map_add _ _ _
        _ ≤ _ := by
            refine max_le_max ?_ ?_
            · rw [map_mul, map_mul, map_pow, h2]
              exact mul_le_mul' (mul_le_mul' le_rfl
                (pow_le_pow_left₀ zero_le (le_max_left _ _) 7)) le_rfl
            · rw [map_mul]; exact mul_le_mul' hbe le_rfl
  unfold o153732
  rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  exact max_le hp1 h_ne_zero_191

lemma gap_le_scale_pow_eight {F : Type} [Field F]
    (w : Valuation F Γ) (b : Fin 4 → F) (hn : n746359 w b ≠ 0) : o097893 w b ≤ e721402 w b ^ 8 := by
  unfold o097893 e721402
  rw [div_pow, div_le_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  calc w (loc_100 b) ≤ max (w (b 0 ^ 8)) (w (b 1 ^ 8)) := Valuation.map_sub _ _ _
    _ ≤ _ := by
      rw [map_pow, map_pow]
      exact max_le (pow_le_pow_left₀ zero_le (le_max_left _ _) 8)
        (pow_le_pow_left₀ zero_le (le_max_right _ _) 8)

lemma product_le_scaled_height_pow_four {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (b : Fin 4 → F) (hn : n746359 w b ≠ 0) :
    p531163 D w b ≤ (e721402 w b * f670928 D w b) ^ 4 := by
  unfold p531163
  set E := e721402 w b
  set P := f670928 D w b
  set N := o097893 w b
  set m := max N (w 4 * E ^ 8)
  by_cases h0 : E ^ 4 * m = 0
  · rw [h0, div_zero]; exact zero_le
  rw [div_le_iff₀ (zero_lt_iff.mpr h0)]
  have hN : N ≤ E ^ 8 := gap_le_scale_pow_eight w b hn
  calc P ^ 4 * N ^ 2 = (P ^ 4 * N) * N := by rw [sq, mul_assoc]
    _ ≤ (P ^ 4 * E ^ 8) * m := mul_le_mul' (mul_le_mul' le_rfl hN) (le_max_left _ _)
    _ = (E * P) ^ 4 * (E ^ 4 * m) := by
      rw [mul_pow, (pow_add E 4 4 : E ^ 8 = E ^ 4 * E ^ 4)]
      simp only [mul_assoc, mul_comm, mul_left_comm]

theorem directional_root_relation (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : Com_101 D a) (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice)
    (hlo_118 : ¬ ∃ q, measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q))
    (h_loc_13445 : measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q))
    (hB : ∀ (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F), w 2 < 1 → WeightedFiberEstimate 2 w δ → Com_101 D c →
      measure_regular_on D w δ c → e721402 w c < 1 → o097893 w c < e721402 w c ^ 8 →
      w (valuation_center_1 D δ c) ^ 2 ≤ max (max ((o153732 D w c * f670928 D w c) ^ 2) (p531163 D w c)) ((e721402 w c * f670928 D w c) ^ 4))
    (h_loc_1940 : e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1)
    (hp : ¬ exists_factorial_unit_bound D S.wei_121 (exi_103 a (algebraMap K F z) q) < e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) * f670928 D S.wei_121 (exi_103 a (algebraMap K F z) q)) :
    eta_100 (valuation_parameter_1 D (S.w d) (S.δ d) a (algebraMap K F z)) = eta_100 (valuation_parameter_1 D S.wei_121 S.δ0 a (algebraMap K F z)) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have int_109 : ∀ g, Z (S.wei_121 g) := fun g => mem_order_kernel_of_order_zero (S.sum_compl_eq_zero_1 g)
  have H : ∀ g, L (S.w d g) = L (S.wei_121 g) := fun g =>
    linear_value_eq (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.wei_121 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.wei_121 (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.wei_121 2 * S.wei_121 g := fun g => by
    have := hφ g
    rw [Nat.cast_ofNat] at this
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact this
  have h_loc_17252 : S.w d 2 < 1 := lt_of_map_lt (by
    rw [H, map_one]; simpa using strict_mono_on_l (int_109 2) one_satisfies_condition h2)
  have hs : Com_101 D (exi_103 a (algebraMap K F z) q) := (h_le_3895 K F D S.wei_121 S.δ0 a _ h2 S.mul_vec_projection hζ ha q).1
  have hn : n746359 S.wei_121 a ≠ 0 := valuation_factor_ne_zero _ a ha.ne
  have hnc : n746359 S.wei_121 (exi_103 a (algebraMap K F z) q) ≠ 0 := valuation_factor_ne_zero _ _ hs.ne
  have hxd : valuation_parameter_1 D (S.w d) (S.δ d) a (algebraMap K F z) =
      distinguished_value_1 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q) :=
    ((h_le_3895 K F D (S.w d) (S.δ d) a _ h_loc_17252 (S.ap d) hζ ha q).2 h_loc_13445).1
  have h_ne_zero_1026 : ∃ q, e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1 := ⟨q, h_loc_1940⟩
  have hch : h_ne_zero_1026.choose = q := small_oscillation_unique S.wei_121 a _ hζ ha.eq hn _ _ h_ne_zero_1026.choose_spec h_loc_1940
  have hx0 : valuation_parameter_1 D S.wei_121 S.δ0 a (algebraMap K F z) =
      max (exists_factorial_unit_bound D S.wei_121 (exi_103 a (algebraMap K F z) q) * f670928 D S.wei_121 a)
        (exi_136 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q) 2 ^ 2) ^ 2 := by
    unfold valuation_parameter_1; rw [dif_neg hlo_118, dif_pos h_ne_zero_1026, hch]
  have h_le_3797 : e721402 (S.w d) (exi_103 a (algebraMap K F z) q) < 1 := lt_of_map_lt (by
    rw [level_eq_of_valuation_level_eq _ _ H, map_one]; simpa using strict_mono_on_l (valuation_tuple_satisfies_relation _ int_109 _) one_satisfies_condition h_loc_1940)
  have h_loc_21051 := h_loc_13445
  unfold measure_regular_on at h_loc_21051
  rw [if_pos h_le_3797] at h_loc_21051
  obtain ⟨r1, r2⟩ := h_loc_21051
  set c := exi_103 a (algebraMap K F z) q with h_arg_12545
  set E := e721402 S.wei_121 c with h_loc_18443
  set P := f670928 D S.wei_121 c with h_loc_20177
  have h_loc_22709 : Z (E * P) := sum_compl_mul_eq_zero_2 (valuation_tuple_satisfies_relation _ int_109 _) (transform_satisfies_condition _ int_109 _)
  have hP : f670928 D S.wei_121 a = P := (height_twist S.wei_121 a _ hζ hD q).symm
  have hpn : exists_factorial_unit_bound D S.wei_121 c = E * P := by
    refine le_antisymm (le_of_log_le_3 (derivative_bound_zero_order _ int_109 _) h_loc_22709 ?_) (not_lt.mp hp)
    have := monotone_on_unit_interval r1.le
    rwa [log_height_congr _ _ H, map_mul, level_eq_of_valuation_level_eq _ _ H, quadruple_value_congr _ _ H, ← map_mul] at this
  have hm : exi_136 D S.wei_121 S.δ0 c 2 ≤ E * P := by
    have h_le_3771 : exi_136 D S.wei_121 (S.δ d) c 2 ≤ E * P := by
      refine le_of_log_le_3 (balanced_satisfies_constraint _ int_109 _ _ _) h_loc_22709 ?_
      have := monotone_on_unit_interval r2.le
      rwa [balancing_value_invariant _ _ H, map_mul, level_eq_of_valuation_level_eq _ _ H, quadruple_value_congr _ _ H, ← map_mul] at this
    have := balancing_derivation_bound S.wei_121 (S.δ d) S.δ0 (-φ) hc c hnc
    rw [hpn, max_self] at this
    exact le_trans this (max_le h_le_3771 (mul_le_of_le_one_left zero_le (valuation_eight_lt_one _ h2).le))
  have hN : o153732 D S.wei_121 c = E * P := by
    refine le_antisymm ?_ (hpn ▸ height_le_pair_max _ _)
    have := local_le_max_factor S.wei_121 c hs h_loc_1940
    rwa [hpn, max_self] at this
  have number_field_polynomial_4 : E ≤ 1 := valuation_ratio_le_one _ _
  have h_loc_5202 : E * P ≤ P := mul_le_of_le_one_left zero_le number_field_polynomial_4
  set T := (o153732 D S.wei_121 c * P) ^ 2 with hT
  have h_loc_24386 : valuation_parameter_1 D S.wei_121 S.δ0 a (algebraMap K F z) = T := by
    rw [hx0, hP, hpn, hT, hN]
    congr 1
    apply max_eq_left
    calc exi_136 D S.wei_121 S.δ0 c 2 ^ 2 ≤ (E * P) ^ 2 := pow_le_pow_left₀ zero_le hm 2
      _ = (E * P) * (E * P) := sq _
      _ ≤ E * P * P := mul_le_mul' le_rfl h_loc_5202
  have h_le_1140 : (E * P) ^ 4 ≤ T := by
    rw [hT, hN]
    calc (E * P) ^ 4 = ((E * P) * (E * P)) ^ 2 := by rw [← sq, ← pow_mul]
      _ ≤ (E * P * P) ^ 2 := pow_le_pow_left₀ zero_le (mul_le_mul' le_rfl h_loc_5202) 2
  have hpos : p531163 D S.wei_121 c ≤ T := le_trans (product_le_scaled_height_pow_four S.wei_121 c hnc) h_le_1140
  have hA : L (max ((o153732 D (S.w d) c * f670928 D (S.w d) c) ^ 2) (p531163 D (S.w d) c)) = L T := by
    rw [map_max_1, map_pow, map_mul, matrix_weight_congr_1 _ _ H, quadruple_value_congr _ _ H, differential_value_projection_congr _ _ H, ← map_mul, ← map_pow,
      ← map_max_1, max_eq_left hpos]
  rw [hxd, h_loc_24386]
  apply first_coordinate_eq
  unfold distinguished_value_1
  split_ifs with h_loc_4244
  · have hb := hB (S.w d) (S.δ d) c h_loc_17252 (S.ap d) hs h_loc_13445 h_le_3797 h_loc_4244
    have hb' : L (S.w d (valuation_center_1 D (S.δ d) c) ^ 2) ≤ L T := by
      have := monotone_on_unit_interval hb
      have finite_prime_condition_of_max_valuation_diff : L ((e721402 (S.w d) c * f670928 D (S.w d) c) ^ 4) = L ((E * P) ^ 4) := by
        rw [map_pow, map_pow, map_mul, map_mul, level_eq_of_valuation_level_eq _ _ H, quadruple_value_congr _ _ H]
      rw [map_max_1, hA, finite_prime_condition_of_max_valuation_diff, ← map_max_1, max_eq_left h_le_1140] at this
      exact this
    rw [map_max_1, hA, max_eq_left hb']
  · rw [max_eq_left (zero_le : (0 : Γ) ≤ _), hA]

lemma eight_ne_zero {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (8 : F) ≠ 0 := by
  have h : algebraMap K F 8 ≠ 0 := (map_ne_zero _).mpr (by norm_num)
  rwa [map_ofNat] at h

lemma seventh_power_minor_identity {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (ha : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    a 2 ^ 7 * exi_101 D a 2 3 = a 1 ^ 7 * exi_101 D a 3 1 - a 0 ^ 7 * exi_101 D a 3 0 := by
  have h := congrArg D ha
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
  norm_num at h
  have h_loc_9582 := eight_ne_zero (K := K) (F := F)
  have hD : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) - a 2 ^ 7 * D (a 2) = 0 := by
    have : (8 : F) * (a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) -
        a 2 ^ 7 * D (a 2)) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' h_loc_9582
    · exact h'
  unfold exi_101
  linear_combination a 3 * hD - D (a 3) * ha

lemma dyadic_square_congruence_one {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (x : F)
    (h : w (x ^ 2 - 1) < 1) : w (x - 1) < 1 := by
  by_contra hx
  rw [not_lt] at hx
  have e : (x - 1) ^ 2 = (x ^ 2 - 1) - 2 * (x - 1) := by ring
  have hpos : 0 < w (x - 1) := lt_of_lt_of_le zero_lt_one hx
  have h3 : w (2 * (x - 1)) < w (x - 1) := by
    rw [map_mul]; exact mul_lt_of_lt_one_left hpos h2
  have h4 : w ((x ^ 2 - 1) - 2 * (x - 1)) < w (x - 1) :=
    lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (lt_of_lt_of_le h hx) h3)
  have h5 : w (x - 1) ≤ w (x - 1) ^ 2 := by rw [sq]; exact le_mul_of_one_le_left zero_le hx
  rw [← e, map_pow] at h4
  exact absurd (lt_of_le_of_lt h5 h4) (lt_irrefl _)

lemma square_derivative_approximation {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hm : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h)) (h2 : w 2 ≤ 1)
    (y u : F) (hu : w (δ y - u) ≤ w 2 * w y) :
    w (δ (y ^ 2) - 2 * y * u) ≤ w 2 * w y ^ 2 := by
  have e : δ (y ^ 2) - 2 * y * u = (δ (y * y) - y * δ y - y * δ y) + 2 * y * (δ y - u) := by
    rw [sq]; ring
  rw [e]
  refine Valuation.map_add_le _ (by simpa [sq] using hm y y) ?_
  rw [map_mul, map_mul]
  calc w 2 * w y * w (δ y - u) ≤ w 2 * w y * (w 2 * w y) := mul_le_mul_right hu _
    _ = w 2 * (w 2 * w y ^ 2) := by rw [sq]; ac_rfl
    _ ≤ 1 * (w 2 * w y ^ 2) := mul_le_mul_left h2 _
    _ = _ := one_mul _

lemma eighth_power_deriv_error {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hm : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h)) (h2 : w 2 ≤ 1) (x : F) :
    w (δ (x ^ 8) - 8 * x ^ 7 * δ x) ≤ w 2 * w x ^ 8 := by
  have h1 := square_derivative_approximation w δ hm h2 x (δ x) (by simp)
  have h3 := square_derivative_approximation w δ hm h2 (x ^ 2) (2 * x * δ x)
    (by rw [Valuation.map_pow w x 2]; exact h1)
  have h4 := square_derivative_approximation w δ hm h2 ((x ^ 2) ^ 2) (2 * x ^ 2 * (2 * x * δ x))
    (by rw [Valuation.map_pow w (x ^ 2) 2]; exact h3)
  have e1 : ((x ^ 2) ^ 2) ^ 2 = x ^ 8 := by ring
  have e2 : 2 * (x ^ 2) ^ 2 * (2 * x ^ 2 * (2 * x * δ x)) = 8 * x ^ 7 * δ x := by ring
  rw [e1, e2] at h4
  simpa only [map_pow, ← pow_mul, Nat.reduceMul] using h4

lemma le_of_mul_le_mul_right_of_ne_zero_1 {x y c : Γ} (hc : c ≠ 0) (h : x * c ≤ y * c) : x ≤ y := by
  have := mul_le_mul_left h c⁻¹
  simpa [mul_inv_cancel_right₀ hc] using this

lemma lt_of_mul_lt_mul_right_2 {x y c : Γ} (h : x * c < y * c) : x < y := by
  rw [mul_comm x, mul_comm y] at h; exact lt_of_mul_lt_mul_left' h

lemma coordinate_max_pattern {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (ha : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : n746359 w a ≠ 0) (hem : e721402 w a < 1) :
    w (a 0) < n746359 w a ∧ w (a 1) < n746359 w a ∧ w (a 2) = n746359 w a ∧ w (a 3) = n746359 w a := by
  have hei_103 : max (w (a 0)) (w (a 1)) < n746359 w a := by
    unfold e721402 at hem; rwa [div_lt_one₀ (zero_lt_iff.mpr hn)] at hem
  have h0 := lt_of_le_of_lt (le_max_left _ _) hei_103
  have h1 := lt_of_le_of_lt (le_max_right _ _) hei_103
  refine ⟨h0, h1, ?_, ?_⟩
  · by_contra h
    exact prime_power_modulus_comparison w a ha hn 0 1 2 (by decide) (by decide) (by decide) h0 h1
      (lt_of_le_of_ne (truncated_coefficient_le w a 2) h)
  · by_contra h
    exact prime_power_modulus_comparison w a ha hn 0 1 3 (by decide) (by decide) (by decide) h0 h1
      (lt_of_le_of_ne (truncated_coefficient_le w a 3) h)

lemma first_pair_eq_of_gap {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (hnb : o097893 w a < e721402 w a ^ 8) : w (a 0) = w (a 1) := by
  by_contra h
  apply ne_of_lt hnb
  unfold o097893 e721402
  rw [div_pow]
  congr 1
  unfold loc_100
  rcases lt_or_gt_of_ne h with h | h
  · rw [Valuation.map_sub_eq_of_lt_right _
      (by rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
      map_pow, max_eq_right h.le]
  · rw [Valuation.map_sub_eq_of_lt_left _
      (by rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
      map_pow, max_eq_left h.le]

lemma pair_valuation_swap {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) : w (exi_101 D a j i) = w (exi_101 D a i j) := by
  rw [show exi_101 D a j i = -exi_101 D a i j by unfold exi_101; ring, Valuation.map_neg]

lemma eighth_relation_pair_estimate {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F)
    (ha : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : n746359 w a ≠ 0)
    (hei_103 : w (a 0) = w (a 1)) (hm : w (a 1) < n746359 w a) (hm0 : 0 < w (a 1))
    (h2 : w (a 2) = n746359 w a) (h3 : w (a 3) = n746359 w a)
    (hp : w (exi_101 D a 0 1) * n746359 w a < w (a 1) * (f670928 D w a * n746359 w a ^ 2)) :
    w (exi_101 D a 3 1) = f670928 D w a * n746359 w a ^ 2 := by
  set N := n746359 w a with hN
  set m := w (a 1) with h_arg_5314
  set P := f670928 D w a * N ^ 2 with h_loc_20177
  have h_lt_359 : 0 < N := zero_lt_iff.mpr hn
  have hle_118 : ∀ i j, w (exi_101 D a i j) ≤ P := fun i j => valuation_entry_le_factor_mul_norm_sq w a hn i j
  have hPp : 0 < P := by
    have := lt_of_le_of_lt zero_le hp
    have hP0 : P ≠ 0 := by
      intro h0; rw [h0, mul_zero] at this; exact lt_irrefl _ this
    exact zero_lt_iff.mpr hP0
  by_contra eva_108
  have h_lt_1004 : w (exi_101 D a 3 1) < P := lt_of_le_of_ne (hle_118 3 1) eva_108
  have h_loc_9967 : w (exi_101 D a 1 3) < P := by rw [pair_valuation_swap]; exact h_lt_1004
  have eq_zero_or_one_2 : w (exi_101 D a 0 1) < P := by
    refine lt_of_mul_lt_mul_right_2 (c := N) (lt_of_lt_of_le hp ?_)
    rw [mul_comm P]; exact mul_le_mul_left hm.le _
  have h_lt_924 : w (exi_101 D a 0 3) < P := by
    have e : a 1 * exi_101 D a 0 3 = -(a 0 * exi_101 D a 3 1 + a 3 * exi_101 D a 1 0) := by unfold exi_101; ring
    have hb : w (a 1 * exi_101 D a 0 3) < m * P := by
      rw [e, Valuation.map_neg]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
      · rw [map_mul, hei_103]; exact mul_lt_mul_of_pos_left h_lt_1004 hm0
      · rw [map_mul, h3, pair_valuation_swap, mul_comm]; exact hp
    rw [map_mul] at hb
    exact lt_of_mul_lt_mul_left' hb
  have h_loc_22253 : w (exi_101 D a 2 3) < P := by
    have e := seventh_power_minor_identity D a ha
    have hb : w (a 2 ^ 7 * exi_101 D a 2 3) < m ^ 7 * P := by
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
      · rw [map_mul, map_pow]; exact mul_lt_mul_of_pos_left h_lt_1004 (pow_pos hm0 7)
      · rw [map_mul, map_pow, hei_103, pair_valuation_swap]
        exact mul_lt_mul_of_pos_left h_lt_924 (pow_pos hm0 7)
    rw [map_mul, map_pow, h2] at hb
    have : N ^ 7 * w (exi_101 D a 2 3) < N ^ 7 * P :=
      lt_of_lt_of_le hb (mul_le_mul_left (pow_le_pow_left₀ zero_le hm.le 7) _)
    exact lt_of_mul_lt_mul_left' this
  have h_lt_708 : w (exi_101 D a 0 2) < P := by
    have e : a 3 * exi_101 D a 0 2 = -(a 0 * exi_101 D a 2 3 + a 2 * exi_101 D a 3 0) := by unfold exi_101; ring
    have hb : w (a 3 * exi_101 D a 0 2) < N * P := by
      rw [e, Valuation.map_neg]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
      · rw [map_mul, hei_103]
        exact lt_of_lt_of_le (mul_lt_mul_of_pos_left h_loc_22253 hm0) (mul_le_mul_left hm.le _)
      · rw [map_mul, h2, pair_valuation_swap]; exact mul_lt_mul_of_pos_left h_lt_924 h_lt_359
    rw [map_mul, h3] at hb
    exact lt_of_mul_lt_mul_left' hb
  have h_loc_22368 : w (exi_101 D a 1 2) < P := by
    have e : a 3 * exi_101 D a 1 2 = -(a 1 * exi_101 D a 2 3 + a 2 * exi_101 D a 3 1) := by unfold exi_101; ring
    have hb : w (a 3 * exi_101 D a 1 2) < N * P := by
      rw [e, Valuation.map_neg]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        exact lt_of_lt_of_le (mul_lt_mul_of_pos_left h_loc_22253 hm0) (mul_le_mul_left hm.le _)
      · rw [map_mul, h2]; exact mul_lt_mul_of_pos_left h_lt_1004 h_lt_359
    rw [map_mul, h3] at hb
    exact lt_of_mul_lt_mul_left' hb
  have szp_100 : ∀ q : Fin 4 × Fin 4, w (exi_101 D a q.1 q.2) < P := by
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> dsimp only <;>
      first
      | (simp [exi_101]; exact hPp)
      | exact eq_zero_or_one_2 | exact h_lt_708 | exact h_lt_924 | exact h_loc_22368 | exact h_loc_9967 | exact h_loc_22253
      | (rw [pair_valuation_swap]; exact eq_zero_or_one_2) | (rw [pair_valuation_swap]; exact h_lt_708)
      | (rw [pair_valuation_swap]; exact h_lt_924) | (rw [pair_valuation_swap]; exact h_loc_22368)
      | (rw [pair_valuation_swap]; exact h_loc_9967) | (rw [pair_valuation_swap]; exact h_loc_22253)
  have hsup : f670928 D w a * N ^ 2 < P := by
    unfold f670928
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
    exact (Finset.sup_lt_iff hPp).mpr fun q _ => szp_100 q
  exact lt_irrefl _ hsup

lemma normalized_statistic_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (b G : F) (hb : b = a 1 / a 3) (h1 : a 1 ≠ 0) (h3 : a 3 ≠ 0)
    (hg : loc_100 a / a 3 ^ 8 = b ^ 8 * G) (hne_106 : G ≠ 0) (h_ne_112 : D b ≠ 0)
    (mat_106 : exi_101 D a 3 1 = D b * a 3 ^ 2) (h_loc_7101 : (2 : F) ≠ 0) :
    valuation_center_1 D δ a * (2 * a 1 ^ 6) =
      a 3 ^ 6 * D b ^ 2 * (δ (b ^ 8 * G) - δ b * D (b ^ 8 * G) / D b) := by
  have h_loc_18397 : loc_100 a = b ^ 8 * G * a 3 ^ 8 := by rw [← hg]; field_simp
  unfold valuation_center_1 lam symbol
  rw [hg, ← hb, h_loc_18397, mat_106]
  generalize δ (b ^ 8 * G) = u
  generalize δ b = v
  generalize D (b ^ 8 * G) = Dg
  generalize D b = representation_bound at h_ne_112 ⊢
  subst hb
  field_simp

lemma two_ne_zero_in_extension {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).mpr (by norm_num)
  rwa [map_ofNat] at h

lemma dyadic_weighted_estimate {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)
    (lattice_period_condition_holds : Bou_100) (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (hs : Com_101 D a) (hem : e721402 w a < 1)
    (hpn : exists_factorial_unit_bound D w a < e721402 w a * f670928 D w a) (hmn : e721402 w a * f670928 D w a ≤ exi_136 D w δ a 2)
    (hnb : o097893 w a < e721402 w a ^ 8) :
    (e721402 w a * f670928 D w a) ^ 2 ≤ w (valuation_center_1 D δ a) := by
  have hn : n746359 w a ≠ 0 := valuation_factor_ne_zero w a hs.ne
  obtain ⟨-, h1l, hN2, size_le_theta_pow⟩ := coordinate_max_pattern w a hs.eq hn hem
  have hei_103 := first_pair_eq_of_gap w a hnb
  have eva_108 : ∀ i, a i ≠ 0 := hs.ne
  have hm0 : 0 < w (a 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (eva_108 1))
  have h_le_6587 : w 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr (two_ne_zero_in_extension (K := K))
  have h2p : 0 < w 2 := zero_lt_iff.mpr h_le_6587
  have hm : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := fun g h => by
    have := hap.mul g h; rwa [Nat.cast_ofNat] at this
  obtain ⟨N, h_loc_1758⟩ : ∃ N, N = n746359 w a := ⟨_, rfl⟩
  obtain ⟨m, h_le_3771⟩ : ∃ m, m = w (a 1) := ⟨_, rfl⟩
  rw [← h_loc_1758] at hn hN2 size_le_theta_pow h1l
  rw [← h_le_3771] at hei_103 hm0 h1l
  have h_lt_359 : 0 < N := zero_lt_iff.mpr hn
  have h_loc_3235 : e721402 w a = m / N := by unfold e721402; rw [hei_103, ← h_le_3771, max_self, h_loc_1758]
  have spe_100 : N ^ 3 = N ^ 2 * N := pow_succ N 2
  have hp : w (exi_101 D a 0 1) * N < m * (f670928 D w a * N ^ 2) := by
    have := mul_lt_mul_of_pos_right hpn (pow_pos h_lt_359 3)
    unfold exists_factorial_unit_bound at this
    rw [h_loc_3235, ← h_loc_1758] at this
    calc w (exi_101 D a 0 1) * N = w (exi_101 D a 0 1) / N ^ 2 * N ^ 3 := by
          rw [spe_100, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hn)]
      _ < m / N * f670928 D w a * N ^ 3 := this
      _ = m * (f670928 D w a * N ^ 2) := by
          rw [spe_100, mul_comm (N ^ 2) N, mul_mul_mul_comm, div_mul_cancel₀ _ hn]
  have h_loc_8629 : w (exi_101 D a 3 1) = f670928 D w a * N ^ 2 := by
    subst h_loc_1758 h_le_3771; exact eighth_relation_pair_estimate D w a hs.eq hn hei_103 h1l hm0 hN2 size_le_theta_pow hp
  obtain ⟨P, h_loc_13041⟩ : ∃ P, P = f670928 D w a * N ^ 2 := ⟨_, rfl⟩
  rw [← h_loc_13041] at hp h_loc_8629
  have h_lt_475 : f670928 D w a ≠ 0 := derivative_pairing_ne_zero w a hs
  have hPp : 0 < P := by
    rw [h_loc_13041]; exact zero_lt_iff.mpr (mul_ne_zero h_lt_475 (pow_ne_zero _ hn))

  have hmi : m * P ≤ w 4 * w (row_100 D a (δ ∘ a) 2) := by
    have := mul_le_mul_left hmn (N ^ 3)
    unfold exi_136 m768693 at this
    rw [h_loc_3235, ← h_loc_1758, div_mul_cancel₀ _ (pow_ne_zero _ hn), map_mul] at this
    calc m * P = m / N * f670928 D w a * N ^ 3 := by
          rw [h_loc_13041, spe_100, mul_comm (N ^ 2) N, mul_mul_mul_comm, div_mul_cancel₀ _ hn]
      _ ≤ _ := this
  obtain ⟨A, hA⟩ : ∃ A, A = a 0 / a 1 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = a 1 / a 3 := ⟨_, rfl⟩
  have h_loc_2200 : w A = 1 := by rw [hA, Valuation.map_div, hei_103, ← h_le_3771, div_self hm0.ne']
  have hbw : w b = m / N := by rw [hb, Valuation.map_div, ← h_le_3771, size_le_theta_pow]
  have h_loc_6245 : e721402 w a = w b := by rw [h_loc_3235, hbw]
  have h_le_3292 : w b * N = m := by rw [hbw, div_mul_cancel₀ _ hn]
  have analytic_polynomial_condition_of_special_linear : w b ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h_le_3292; exact hm0.ne' h_le_3292.symm
  have hbe : loc_100 a = a 1 ^ 8 * (A ^ 8 - 1) := by
    rw [hA]; unfold loc_100; have := eva_108 1; field_simp
  have hne_106 : A ^ 8 - 1 ≠ 0 := by
    intro h0; apply hs.off.1
    have := hbe; rw [h0, mul_zero] at this; unfold loc_100 at this; exact sub_eq_zero.mp this
  have h_loc_18037 : w (A ^ 8 - 1) < 1 := by
    have := mul_lt_mul_of_pos_right hnb (pow_pos h_lt_359 8)
    unfold o097893 at this
    rw [h_loc_3235, ← h_loc_1758, div_mul_cancel₀ _ (pow_ne_zero _ hn), div_pow,
      div_mul_cancel₀ _ (pow_ne_zero _ hn), hbe, map_mul, map_pow, ← h_le_3771] at this
    exact lt_of_mul_lt_mul_left' (by rwa [mul_one])
  have matrix_differential_eq : w (A ^ 4 - 1) < 1 := dyadic_square_congruence_one w h2 (A ^ 4) (by rw [← pow_mul]; exact h_loc_18037)
  have hA2 : w (A ^ 2 - 1) < 1 := dyadic_square_congruence_one w h2 (A ^ 2) (by rw [← pow_mul]; exact matrix_differential_eq)
  have hA1 : w (A - 1) < 1 := dyadic_square_congruence_one w h2 A hA2
  have hR := (lattice_period_condition_holds K F w δ h2 hap).2 A hA1
  have h_loc_19320 : w (δ (A ^ 8 - 1) / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1)) < 1 := by
    refine lt_of_le_of_lt hR (max_lt ?_ (max_lt ?_ h_loc_18037))
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le hA2.le) h2
    · rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le h2.le) h2
  have h_loc_20842 : D b = exi_101 D a 3 1 / a 3 ^ 2 := by
    rw [hb, Derivation.leibniz_div]; unfold exi_101; simp only [smul_eq_mul]
    have := eva_108 3; field_simp
  have hDA : D A = exi_101 D a 1 0 / a 1 ^ 2 := by
    rw [hA, Derivation.leibniz_div]; unfold exi_101; simp only [smul_eq_mul]
    have := eva_108 1; field_simp
  have h_loc_8829 : w (D b) = f670928 D w a := by
    rw [h_loc_20842, Valuation.map_div, map_pow, size_le_theta_pow, h_loc_8629, h_loc_13041,
      mul_div_cancel_right₀ _ (pow_ne_zero _ hn)]
  have h_ne_112 : D b ≠ 0 := fun h => h_lt_475 (by rw [← h_loc_8829, h, map_zero])

  have he : w (δ (a 0) - A * δ (a 1) - a 1 * δ A) ≤ w 2 * m := by
    have := hm A (a 1)
    have e : A * a 1 = a 0 := by rw [hA]; have := eva_108 1; field_simp
    rwa [e, h_loc_2200, one_mul, ← h_le_3771] at this
  have lie_bracket_eq_zero_of_ne : w (δ (a 1) - b * δ (a 3) - a 3 * δ b) ≤ w 2 * m := by
    have := hm b (a 3)
    have e : b * a 3 = a 1 := by rw [hb]; have := eva_108 3; field_simp
    rwa [e, size_le_theta_pow, h_le_3292] at this
  have sublattice_degree_inequalities : (δ A * D b - δ b * D A) * (a 1 ^ 2 * a 3 ^ 2) = -(a 1 * row_100 D a (δ ∘ a) 2) +
      (a 3 * exi_101 D a 1 0 * (δ (a 1) - b * δ (a 3) - a 3 * δ b) -
        a 1 * exi_101 D a 3 1 * (δ (a 0) - A * δ (a 1) - a 1 * δ A)) := by
    rw [coefficient_det_third, h_loc_20842, hDA]
    simp only [Function.comp_apply]
    have h1 := eva_108 1; have h3 := eva_108 3
    subst hA hb; unfold exi_101; field_simp; ring
  have h_loc_23012 : w (row_100 D a (δ ∘ a) 2) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hmi
    exact absurd (lt_of_lt_of_le (mul_pos hm0 hPp) hmi) (lt_irrefl _)
  have int_109 : w (δ A * D b - δ b * D A) * (m ^ 2 * N ^ 2) = m * w (row_100 D a (δ ∘ a) 2) := by
    have h := congrArg w sublattice_degree_inequalities
    rw [map_mul, map_mul, map_pow, map_pow, size_le_theta_pow, ← h_le_3771] at h
    rw [h, Valuation.map_add_eq_of_lt_left, Valuation.map_neg, map_mul, ← h_le_3771]
    rw [Valuation.map_neg, map_mul, ← h_le_3771]
    have hE : m * P * (w 2 * m) < m * w (row_100 D a (δ ∘ a) 2) := by
      calc m * P * (w 2 * m) ≤ w 4 * w (row_100 D a (δ ∘ a) 2) * (w 2 * m) :=
            mul_le_mul_left hmi _
        _ = w 8 * (m * w (row_100 D a (δ ∘ a) 2)) := by rw [valuation_eight_eq_mul]; ac_rfl
        _ < m * w (row_100 D a (δ ∘ a) 2) :=
            mul_lt_of_lt_one_left (mul_pos hm0 (zero_lt_iff.mpr h_loc_23012)) (valuation_eight_lt_one w h2)
    refine lt_of_le_of_lt (Valuation.map_sub_le _ ?_ ?_) hE
    · rw [map_mul, map_mul, size_le_theta_pow, pair_valuation_swap D w a 0 1]
      calc N * w (exi_101 D a 0 1) * w (δ (a 1) - b * δ (a 3) - a 3 * δ b)
          ≤ N * w (exi_101 D a 0 1) * (w 2 * m) := mul_le_mul_right lie_bracket_eq_zero_of_ne _
        _ ≤ m * P * (w 2 * m) := mul_le_mul_left (by rw [mul_comm]; exact hp.le) _
    · rw [map_mul, map_mul, ← h_le_3771, h_loc_8629]
      exact mul_le_mul_right he _

  have h_le_4780 : D (A ^ 8 - 1) = 8 * A ^ 7 * D A := by
    rw [map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_pow, smul_eq_mul,
      nsmul_eq_mul]
    norm_num; ring
  have h_loc_15708 : δ (A ^ 8 - 1) - δ b * D (A ^ 8 - 1) / D b =
      8 * A ^ 7 * (δ A * D b - δ b * D A) / D b +
        2 * ((A ^ 4 - 1) + (δ (A ^ 8 - 1) / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1))) := by
    have h_loc_7101 : (2 : F) ≠ 0 := two_ne_zero_in_extension (K := K)
    rw [h_le_4780]; field_simp; ring
  have hk : w 2 * f670928 D w a ≤ w 8 * w (δ A * D b - δ b * D A) := by
    refine le_of_mul_le_mul_right_of_ne_zero_1 (mul_ne_zero (pow_ne_zero 2 hm0.ne') (pow_ne_zero 2 hn)) ?_
    calc w 2 * f670928 D w a * (m ^ 2 * N ^ 2) = w 2 * m * (m * P) := by rw [h_loc_13041, sq]; ac_rfl
      _ ≤ w 2 * m * (w 4 * w (row_100 D a (δ ∘ a) 2)) := mul_le_mul_right hmi _
      _ = w 8 * (w (δ A * D b - δ b * D A) * (m ^ 2 * N ^ 2)) := by rw    [int_109, valuation_eight_eq_mul]; ac_rfl
      _ = _ := (mul_assoc _ _ _).symm
  have h_le_7874 : w 2 ≤ w (8 * A ^ 7 * (δ A * D b - δ b * D A) / D b) := by
    rw [Valuation.map_div, map_mul, map_mul, map_pow, h_loc_2200, one_pow, mul_one, h_loc_8829,
      le_div_iff₀ (zero_lt_iff.mpr h_lt_475)]
    exact hk
  have hQ : w 2 ≤ w (δ (A ^ 8 - 1) - δ b * D (A ^ 8 - 1) / D b) := by
    rw [h_loc_15708, Valuation.map_add_eq_of_lt_left]
    · exact h_le_7874
    · refine lt_of_lt_of_le ?_ h_le_7874
      rw [map_mul]
      refine mul_lt_of_lt_one_right h2p
        (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt matrix_differential_eq h_loc_19320))
  have hlo_148 := eighth_power_deriv_error w δ hm h2.le b
  have he1 := hm (b ^ 8) (A ^ 8 - 1)
  have h_loc_2606 : D (b ^ 8 * (A ^ 8 - 1)) = 8 * b ^ 7 * D b * (A ^ 8 - 1) + b ^ 8 * D (A ^ 8 - 1) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      nsmul_eq_mul]
    norm_num; ring
  have h_loc_7338 : δ (b ^ 8 * (A ^ 8 - 1)) - δ b * D (b ^ 8 * (A ^ 8 - 1)) / D b =
      b ^ 8 * (δ (A ^ 8 - 1) - δ b * D (A ^ 8 - 1) / D b) +
        ((A ^ 8 - 1) * (δ (b ^ 8) - 8 * b ^ 7 * δ b) +
          (δ (b ^ 8 * (A ^ 8 - 1)) - b ^ 8 * δ (A ^ 8 - 1) - (A ^ 8 - 1) * δ (b ^ 8))) := by
    rw [h_loc_2606]; field_simp; ring
  have hY : w b ^ 8 * w 2 ≤ w (δ (b ^ 8 * (A ^ 8 - 1)) - δ b * D (b ^ 8 * (A ^ 8 - 1)) / D b) := by
    rw [h_loc_7338, Valuation.map_add_eq_of_lt_left]
    · rw [map_mul, map_pow]; exact mul_le_mul_right hQ _
    · rw [map_mul, map_pow]
      have hx : 0 < w 2 * w b ^ 8 := mul_pos h2p (pow_pos (zero_lt_iff.mpr analytic_polynomial_condition_of_special_linear) 8)
      refine lt_of_lt_of_le ?_ (mul_le_mul_right hQ _)
      refine lt_of_le_of_lt (Valuation.map_add_le _ ?_ ?_)
        (by rw [mul_comm (w b ^ 8) (w 2)]; exact mul_lt_of_lt_one_right hx h_loc_18037 :
          w 2 * w b ^ 8 * w (A ^ 8 - 1) < w b ^ 8 * w 2)
      · rw [map_mul]
        calc w (A ^ 8 - 1) * w (δ (b ^ 8) - 8 * b ^ 7 * δ b) ≤ w (A ^ 8 - 1) * (w 2 * w b ^ 8) :=
              mul_le_mul_right hlo_148 _
          _ = w 2 * w b ^ 8 * w (A ^ 8 - 1) := by ac_rfl
      · rw [map_pow] at he1; rw [mul_assoc]; exact he1

  have hg : loc_100 a / a 3 ^ 8 = b ^ 8 * (A ^ 8 - 1) := by
    rw [hbe, hb]; have := eva_108 3; field_simp
  have h_loc_11835 := normalized_statistic_identity D δ a b (A ^ 8 - 1) hb (eva_108 1) (eva_108 3) hg hne_106 h_ne_112
    (by rw [h_loc_20842]; have := eva_108 3; field_simp) (two_ne_zero_in_extension (K := K))
  have hw := congrArg w h_loc_11835
  simp only [map_mul, map_pow] at hw
  rw [size_le_theta_pow, h_loc_8829, ← h_le_3771] at hw
  rw [h_loc_6245]
  refine le_of_mul_le_mul_right_of_ne_zero_1 (mul_ne_zero h_le_6587 (pow_ne_zero 6 hm0.ne')) ?_
  rw [hw]
  calc (w b * f670928 D w a) ^ 2 * (w 2 * m ^ 6) = N ^ 6 * f670928 D w a ^ 2 * (w b ^ 8 * w 2) := by
        rw [← h_le_3292, mul_pow, mul_pow, show w b ^ 8 = w b ^ 2 * w b ^ 6 by rw [← pow_add]]
        ac_rfl
    _ ≤ _ := mul_le_mul_right hY _

lemma local_le_max_seventh_scale {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (hs : Com_101 D a)
    (hem : e721402 w a < 1) : o153732 D w a ≤ max (exists_factorial_unit_bound D w a) (e721402 w a ^ 7 * f670928 D w a) := by
  have hn := valuation_factor_ne_zero w a hs.ne
  obtain ⟨-, -, hN2, -⟩ := coordinate_max_pattern w a hs.eq hn hem
  have hM : ∀ i, i = 0 ∨ i = 1 → w (a i) ≤ e721402 w a * n746359 w a := by
    intro i hi; unfold e721402; rw [div_mul_cancel₀ _ hn]
    rcases hi with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have h23 : w (exi_101 D a 2 3) ≤ e721402 w a ^ 7 * f670928 D w a * n746359 w a ^ 2 := by
    have e := seventh_power_minor_identity D a hs.eq
    have hb : w (a 2 ^ 7 * exi_101 D a 2 3) ≤ (e721402 w a * n746359 w a) ^ 7 * (f670928 D w a * n746359 w a ^ 2) := by
      rw [e]
      refine Valuation.map_sub_le _ ?_ ?_ <;> rw [map_mul, map_pow] <;>
        exact mul_le_mul' (pow_le_pow_left₀ zero_le (hM _ (by simp)) 7) (valuation_entry_le_factor_mul_norm_sq w a hn _ _)
    rw [map_mul, map_pow, hN2] at hb
    apply le_of_mul_le_mul_right_of_ne_zero_1 (pow_ne_zero 7 hn)
    calc w (exi_101 D a 2 3) * n746359 w a ^ 7 = n746359 w a ^ 7 * w (exi_101 D a 2 3) := mul_comm _ _
      _ ≤ _ := hb
      _ = _ := by rw [mul_pow]; simp only [mul_comm, mul_assoc, mul_left_comm]
  unfold o153732 exists_factorial_unit_bound
  exact div_le_max_of_le_max_mul (pow_ne_zero _ hn) (max_le_max le_rfl h23)

lemma invariant_le_max_pow_eight {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) :
    o097893 w a ≤ e721402 w a ^ 8 := by
  unfold o097893 e721402; rw [div_pow]
  apply div_le_div_right_3
  unfold loc_100
  exact Valuation.map_sub_le _
    (by rw [map_pow]; exact pow_le_pow_left₀ zero_le (le_max_left _ _) 8)
    (by rw [map_pow]; exact pow_le_pow_left₀ zero_le (le_max_right _ _) 8)

lemma product_le_fourth_power {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) : p531163 D w a ≤ (e721402 w a * f670928 D w a) ^ 4 := by
  have hnb := invariant_le_max_pow_eight w a
  unfold p531163
  by_cases hY : e721402 w a ^ 4 * max (o097893 w a) (w 4 * e721402 w a ^ 8) = 0
  · rw [hY, div_zero]; exact zero_le
  rw [div_le_iff₀ (zero_lt_iff.mpr hY)]
  calc f670928 D w a ^ 4 * o097893 w a ^ 2
      ≤ f670928 D w a ^ 4 * (e721402 w a ^ 8 * max (o097893 w a) (w 4 * e721402 w a ^ 8)) :=
        mul_le_mul_right (by rw [sq]; exact mul_le_mul' hnb (le_max_left _ _)) _
    _ = (e721402 w a * f670928 D w a) ^ 4 * (e721402 w a ^ 4 * max (o097893 w a) (w 4 * e721402 w a ^ 8)) := by
        rw [mul_pow, show e721402 w a ^ 8 = e721402 w a ^ 4 * e721402 w a ^ 4 by rw [← pow_add]]
        simp only [mul_comm, mul_assoc, mul_left_comm]

lemma product_eq_of_gap_eq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (h4 : w 4 ≤ 1) (hm : e721402 w a ≠ 0)
    (ht : o097893 w a = e721402 w a ^ 8) : p531163 D w a = (e721402 w a * f670928 D w a) ^ 4 := by
  unfold p531163
  rw [ht, max_eq_left (mul_le_of_le_one_left zero_le h4),
    div_eq_iff (mul_ne_zero (pow_ne_zero _ hm) (pow_ne_zero _ hm))]
  simp only [mul_pow, ← pow_mul, ← pow_add]
  rw [mul_comm (e721402 w a ^ 4), mul_assoc, ← pow_add]

lemma exists_scaled_permutation {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    ∃ π : Fin 4 → Fin 4, Function.Surjective π ∧ ∃ u : Fin 4 → F, (∀ i, u i = 1 ∨ u i = ζ) ∧
      ∀ i, exi_103 a ζ q i = u i * a (π i) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact ⟨![0, 1, 2, 3], by decide, ![1, 1, 1, 1], fun i => by fin_cases i <;> simp,
      fun i => by fin_cases i <;> simp [exi_103, max_101, pro_100]⟩
  · exact ⟨![2, 3, 0, 1], by decide, ![1, 1, 1, 1], fun i => by fin_cases i <;> simp,
      fun i => by fin_cases i <;> simp [exi_103, max_101, pro_100, exi_116]⟩
  · exact ⟨![0, 2, 1, 3], by decide, ![1, 1, 1, 1], fun i => by fin_cases i <;> simp,
      fun i => by fin_cases i <;> simp [exi_103, max_101, pro_100]⟩
  · exact ⟨![1, 3, 0, 2], by decide, ![1, 1, 1, 1], fun i => by fin_cases i <;> simp,
      fun i => by fin_cases i <;> simp [exi_103, max_101, pro_100, exi_116]⟩
  · exact ⟨![0, 3, 2, 1], by decide, ![1, ζ, 1, ζ], fun i => by fin_cases i <;> simp,
      fun i => by fin_cases i <;> simp [exi_103, max_101, pro_100]⟩
  · exact ⟨![2, 1, 0, 3], by decide, ![1, ζ, 1, ζ], fun i => by fin_cases i <;> simp,
      fun i => by fin_cases i <;> simp [exi_103, max_101, pro_100, exi_116]⟩

lemma derivative_height_invariant {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : f670928 D w (exi_103 a ζ q) = f670928 D w a := by
  obtain ⟨π, hπ, u, hu, hc⟩ := exists_scaled_permutation a ζ q
  have hw : ∀ i, w (u i) = 1 := fun i => by
    rcases hu i with h | h
    · rw [h]; exact map_one w
    · rw [h]; exact valuation_eq_one_of_pow_eq_neg_one w ζ hζ
  have h_loc_14607 : ∀ i, D (u i) = 0 := fun i => by
    rcases hu i with h | h
    · rw [h]; exact D.map_one_eq_zero
    · rw [h]; exact hD
  have mat_106 : ∀ i j, w (exi_101 D (exi_103 a ζ q) i j) = w (exi_101 D a (π i) (π j)) := by
    intro i j
    have e : exi_101 D (exi_103 a ζ q) i j = u i * u j * exi_101 D a (π i) (π j) := by
      unfold exi_101; rw [hc i, hc j, Derivation.leibniz, Derivation.leibniz, h_loc_14607 i, h_loc_14607 j]
      simp only [smul_eq_mul]; ring
    rw [e, map_mul, map_mul, hw, hw, one_mul, one_mul]
  unfold f670928; rw [sup_104 w a ζ hζ]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun r _ => by
      rw [mat_106]
      exact Finset.le_sup (f := fun r : Fin 4 × Fin 4 => w (exi_101 D a r.1 r.2))
        (Finset.mem_univ (π r.1, π r.2))
  · exact Finset.sup_le fun r _ => by
      obtain ⟨i, hi⟩ := hπ r.1
      obtain ⟨j, hj⟩ := hπ r.2
      have : w (exi_101 D a r.1 r.2) = w (exi_101 D (exi_103 a ζ q) i j) := by rw [mat_106, hi, hj]
      rw [this]
      exact Finset.le_sup (f := fun r : Fin 4 × Fin 4 => w (exi_101 D (exi_103 a ζ q) r.1 r.2))
        (Finset.mem_univ (i, j))

lemma le_of_log_le_1 {x y : Γ} (hx : Z x) (hy : Z y) (h : L x ≤ L y) : x ≤ y := by
  by_contra h'
  exact absurd h (not_le.mpr (strict_mono_on_l hy hx (not_le.mp h')))

lemma weighted_estimate_transfer {F : Type} [Field F] (wei_121 w' : Valuation F Γ) (int_109 : ∀ g, Z (wei_121 g))
    (H : ∀ g, L (w' g) = L (wei_121 g)) (δ : F → F) (hap : WeightedFiberEstimate 2 w' δ) : WeightedFiberEstimate 2 wei_121 δ where
  add g h := le_of_log_le_1 (int_109 _) (sum_compl_mul_eq_zero_2 (int_109 _) (max_preserves_zero_order (int_109 _) (int_109 _))) (by
    have := monotone_on_unit_interval (hap.add g h); simp only [map_mul, map_max_1, H] at this
    simpa only [map_mul, map_max_1] using this)
  mul g h := le_of_log_le_1 (int_109 _) (sum_compl_mul_eq_zero_2 (int_109 _) (sum_compl_mul_eq_zero_2 (int_109 _) (int_109 _))) (by
    have := monotone_on_unit_interval (hap.mul g h); simp only [map_mul, H] at this
    simpa only [map_mul] using this)
  prime := le_of_log_le_1 (int_109 _) (sum_compl_mul_eq_zero_2 (int_109 _) (int_109 _)) (by
    have := monotone_on_unit_interval hap.prime; simp only [map_mul, H] at this
    simpa only [map_mul] using this)

theorem transformed_fiber_valuation_estimate (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : Com_101 D a) (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice)
    (hlo_118 : ¬ ∃ q, measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q))
    (h_loc_13445 : measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q))
    (hB : ∀ (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F), w 2 < 1 → WeightedFiberEstimate 2 w δ → Com_101 D c →
      measure_regular_on D w δ c → e721402 w c < 1 → o097893 w c < e721402 w c ^ 8 →
      w (valuation_center_1 D δ c) ^ 2 ≤ max (max ((o153732 D w c * f670928 D w c) ^ 2) (p531163 D w c)) ((e721402 w c * f670928 D w c) ^ 4))
    (h_loc_1940 : e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1)
    (hp : exists_factorial_unit_bound D S.wei_121 (exi_103 a (algebraMap K F z) q) < e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) * f670928 D S.wei_121 (exi_103 a (algebraMap K F z) q)) :
    eta_100 (valuation_parameter_1 D (S.w d) (S.δ d) a (algebraMap K F z)) = eta_100 (valuation_parameter_1 D S.wei_121 S.δ0 a (algebraMap K F z)) := by
  obtain ⟨ζ, h_diff_4⟩ : ∃ ζ, ζ = algebraMap K F z := ⟨_, rfl⟩
  rw [← h_diff_4] at hlo_118 h_loc_13445 h_loc_1940 hp ⊢
  have hζ : ζ ^ 8 = -1 := by rw [h_diff_4, ← map_pow, hz, map_neg, map_one]
  have hD : D ζ = 0 := by rw [h_diff_4]; exact D.map_algebraMap z
  have int_109 : ∀ g, Z (S.wei_121 g) := fun g => mem_order_kernel_of_order_zero (S.sum_compl_eq_zero_1 g)
  have H : ∀ g, L (S.w d g) = L (S.wei_121 g) := fun g =>
    linear_value_eq (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.wei_121 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h_loc_17252 : S.w d 2 < 1 := lt_of_map_lt (by rw [H, map_one]; simpa using strict_mono_on_l (int_109 2) one_satisfies_condition h2)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.wei_121 (S.δ d g - S.δ0 g - φ * D g) ≤ S.wei_121 2 * S.wei_121 g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hc' : ∀ g, S.wei_121 (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.wei_121 2 * S.wei_121 g := by
    intro g
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact hc g
  have aev_102 : Com_101 D (exi_103 a ζ q) := (h_le_3895 K F D S.wei_121 S.δ0 a ζ h2 S.mul_vec_projection hζ ha q).1
  have hxd : valuation_parameter_1 D (S.w d) (S.δ d) a ζ = distinguished_value_1 D (S.w d) (S.δ d) (exi_103 a ζ q) :=
    ((h_le_3895 K F D (S.w d) (S.δ d) a ζ h_loc_17252 (S.ap d) hζ ha q).2 h_loc_13445).1
  have h_ne_zero_1026 : ∃ q', e721402 S.wei_121 (exi_103 a ζ q') < 1 := ⟨q, h_loc_1940⟩
  have hx0 : valuation_parameter_1 D S.wei_121 S.δ0 a ζ =
      max (exists_factorial_unit_bound D S.wei_121 (exi_103 a ζ q) * f670928 D S.wei_121 a) (exi_136 D S.wei_121 S.δ0 (exi_103 a ζ q) 2 ^ 2) ^ 2 := by
    unfold valuation_parameter_1
    rw [dif_neg hlo_118, dif_pos h_ne_zero_1026,
      small_oscillation_unique S.wei_121 a ζ hζ ha.eq (valuation_factor_ne_zero _ a ha.ne) _ _ h_ne_zero_1026.choose_spec h_loc_1940]
  have h_loc_20449 : ¬ measure_regular_on D S.wei_121 S.δ0 (exi_103 a ζ q) := fun h => hlo_118 ⟨q, h⟩
  rw [hxd, hx0, ← derivative_height_invariant D S.wei_121 a ζ hζ hD q]
  generalize exi_103 a ζ q = c at aev_102 h_loc_13445 h_loc_1940 hp h_loc_20449 ⊢
  have form_nonneg_of_mem : n746359 S.wei_121 c ≠ 0 := valuation_factor_ne_zero _ c aev_102.ne
  have h_lt_171 : e721402 (S.w d) c < 1 := lt_of_map_lt (by
    rw [level_eq_of_valuation_level_eq _ _ H, map_one]; simpa using strict_mono_on_l (valuation_tuple_satisfies_relation _ int_109 _) one_satisfies_condition h_loc_1940)
  have h_ne_zero_364 : e721402 S.wei_121 c ≠ 0 := by
    unfold e721402
    refine div_ne_zero (ne_of_gt (lt_of_lt_of_le ?_ (le_max_left _ _))) form_nonneg_of_mem
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (aev_102.ne 0))
  have h_lt_475 : f670928 D S.wei_121 c ≠ 0 := derivative_pairing_ne_zero _ c aev_102
  have hee : 0 < e721402 S.wei_121 c * f670928 D S.wei_121 c := zero_lt_iff.mpr (mul_ne_zero h_ne_zero_364 h_lt_475)
  have h_loc_9582 := valuation_eight_lt_one S.wei_121 h2
  have hmn0 : e721402 S.wei_121 c * f670928 D S.wei_121 c ≤ exi_136 D S.wei_121 S.δ0 c 2 := by
    have := h_loc_20449; unfold measure_regular_on at this; rw [if_pos h_loc_1940, not_and_or, not_lt, not_lt] at this
    rcases this with h | h
    · exact absurd hp (not_lt.mpr h)
    · exact h
  have e1 := balancing_derivation_bound S.wei_121 S.δ0 (S.δ d) φ hc c form_nonneg_of_mem
  have e2 := balancing_derivation_bound S.wei_121 (S.δ d) S.δ0 (-φ) hc' c form_nonneg_of_mem
  rw [max_eq_left hp.le] at e1 e2
  have h_le_6766 : exi_136 D S.wei_121 (S.δ d) c 2 ≤ e721402 S.wei_121 c * f670928 D S.wei_121 c := by
    have hr := h_loc_13445; unfold measure_regular_on at hr; rw [if_pos h_lt_171] at hr
    apply le_of_log_le_1 (balanced_satisfies_constraint _ int_109 _ _ _) (sum_compl_mul_eq_zero_2 (valuation_tuple_satisfies_relation _ int_109 _) (transform_satisfies_condition _ int_109 _))
    have := monotone_on_unit_interval hr.2.le
    rwa [balancing_value_invariant _ _ H, map_mul, level_eq_of_valuation_level_eq _ _ H, quadruple_value_congr _ _ H, ← map_mul] at this
  have h_loc_13666 : exi_136 D S.wei_121 S.δ0 c 2 = e721402 S.wei_121 c * f670928 D S.wei_121 c :=
    le_antisymm (le_trans e2 (max_le h_le_6766 (mul_le_of_le_one_left zero_le h_loc_9582.le))) hmn0
  have hmn' : e721402 S.wei_121 c * f670928 D S.wei_121 c ≤ exi_136 D S.wei_121 (S.δ d) c 2 := by
    rcases le_max_iff.mp (le_trans hmn0 e2) with h | h
    · exact h
    · exact absurd (lt_of_le_of_lt h (mul_lt_of_lt_one_left hee h_loc_9582)) (lt_irrefl _)
  rw [h_loc_13666]
  apply first_coordinate_eq
  have hsq : ∀ x y : Γ, max x y ^ 2 = max (x ^ 2) (y ^ 2) := fun x y =>
    (show Monotone (fun t : Γ => t ^ 2) from fun s t h => pow_le_pow_left₀ zero_le h 2).map_max
  have h4 : S.wei_121 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2.le h2.le
  have hnn := local_le_max_seventh_scale D S.wei_121 c aev_102 h_loc_1940
  have hpos := product_le_fourth_power D S.wei_121 c
  have h_lt_305 : Z (p531163 D S.wei_121 c) :=
    order_div_eq_zero_3 (sum_compl_mul_eq_zero_2 (sum_compl_pow_eq_zero (transform_satisfies_condition _ int_109 _) 4) (sum_compl_pow_eq_zero (normalized_tuple_condition _ int_109 _) 2))
      (sum_compl_mul_eq_zero_2 (sum_compl_pow_eq_zero (valuation_tuple_satisfies_relation _ int_109 _) 4) (max_preserves_zero_order (normalized_tuple_condition _ int_109 _) (sum_compl_mul_eq_zero_2 (int_109 4) (sum_compl_pow_eq_zero (valuation_tuple_satisfies_relation _ int_109 _) 8))))
  obtain ⟨X, hX⟩ : ∃ X, X = max (exists_factorial_unit_bound D S.wei_121 c * f670928 D S.wei_121 c) ((e721402 S.wei_121 c * f670928 D S.wei_121 c) ^ 2) :=
    ⟨_, rfl⟩
  rw [← hX]
  have h_le_2510 : (o153732 D S.wei_121 c * f670928 D S.wei_121 c) ^ 2 ≤ X ^ 2 := by
    apply pow_le_pow_left₀ zero_le
    rw [hX]
    rcases le_max_iff.mp hnn with h | h
    · exact le_max_of_le_left (mul_le_mul_left h _)
    · refine le_max_of_le_right (le_trans (mul_le_mul_left h _) ?_)
      calc e721402 S.wei_121 c ^ 7 * f670928 D S.wei_121 c * f670928 D S.wei_121 c
          = e721402 S.wei_121 c ^ 5 * (e721402 S.wei_121 c * f670928 D S.wei_121 c) ^ 2 := by
            rw [mul_pow, show e721402 S.wei_121 c ^ 7 = e721402 S.wei_121 c ^ 5 * e721402 S.wei_121 c ^ 2 by rw [← pow_add],
              sq (f670928 D S.wei_121 c)]
            simp only [mul_assoc]
        _ ≤ 1 * (e721402 S.wei_121 c * f670928 D S.wei_121 c) ^ 2 :=
            mul_le_mul_left (pow_le_one₀ zero_le (valuation_ratio_le_one _ _)) _
        _ = _ := one_mul _
  have h_le_1108 : (e721402 S.wei_121 c * f670928 D S.wei_121 c) ^ 4 ≤ X ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul]
    exact pow_le_pow_left₀ zero_le (by rw [hX]; exact le_max_right _ _) 2
  have h_lt_832 : (exists_factorial_unit_bound D S.wei_121 c * f670928 D S.wei_121 c) ^ 2 ≤ (o153732 D S.wei_121 c * f670928 D S.wei_121 c) ^ 2 :=
    pow_le_pow_left₀ zero_le (mul_le_mul_left (height_le_pair_max _ _) _) 2
  have hX2 : X ^ 2 = max ((exists_factorial_unit_bound D S.wei_121 c * f670928 D S.wei_121 c) ^ 2) ((e721402 S.wei_121 c * f670928 D S.wei_121 c) ^ 4) := by
    rw [hX, hsq, ← pow_mul]
  have h_lt_1118 : o097893 S.wei_121 c < e721402 S.wei_121 c ^ 8 → o097893 (S.w d) c < e721402 (S.w d) c ^ 8 := fun h =>
    lt_of_map_lt (by
      rw [tuple_log_value_congr _ _ H, map_pow, level_eq_of_valuation_level_eq _ _ H, ← map_pow]
      exact strict_mono_on_l (normalized_tuple_condition _ int_109 _) (sum_compl_pow_eq_zero (valuation_tuple_satisfies_relation _ int_109 _) 8) h)
  have h_lt_892 : ¬ o097893 S.wei_121 c < e721402 S.wei_121 c ^ 8 → p531163 D S.wei_121 c = (e721402 S.wei_121 c * f670928 D S.wei_121 c) ^ 4 :=
    fun h => product_eq_of_gap_eq D S.wei_121 c h4 h_ne_zero_364
      (le_antisymm (invariant_le_max_pow_eight _ _) (not_lt.mp h))
  unfold distinguished_value_1
  by_cases h_loc_4244 : o097893 (S.w d) c < e721402 (S.w d) c ^ 8
  · rw [if_pos h_loc_4244]
    have hL : L (max (max ((o153732 D (S.w d) c * f670928 D (S.w d) c) ^ 2) (p531163 D (S.w d) c))
        (S.w d (valuation_center_1 D (S.δ d) c) ^ 2)) = L (max (max ((o153732 D S.wei_121 c * f670928 D S.wei_121 c) ^ 2)
          (p531163 D S.wei_121 c)) (S.wei_121 (valuation_center_1 D (S.δ d) c) ^ 2)) := by
      simp only [map_max_1, map_pow, map_mul, matrix_weight_congr_1 _ _ H, quadruple_value_congr _ _ H, differential_value_projection_congr _ _ H, H]
    rw [hL]
    congr 1
    have height_linear_forms_le : S.wei_121 (valuation_center_1 D (S.δ d) c) ^ 2 ≤
        max (max ((o153732 D S.wei_121 c * f670928 D S.wei_121 c) ^ 2) (p531163 D S.wei_121 c))
          ((e721402 S.wei_121 c * f670928 D S.wei_121 c) ^ 4) := by
      have hb := hB (S.w d) (S.δ d) c h_loc_17252 (S.ap d) aev_102 h_loc_13445 h_lt_171 h_loc_4244
      apply le_of_log_le_1 (sum_compl_pow_eq_zero (int_109 _) 2) (max_preserves_zero_order (max_preserves_zero_order (sum_compl_pow_eq_zero (sum_compl_mul_eq_zero_2 (invariant_satisfies_condition _ int_109 _)
        (transform_satisfies_condition _ int_109 _)) 2) h_lt_305) (sum_compl_pow_eq_zero (sum_compl_mul_eq_zero_2 (valuation_tuple_satisfies_relation _ int_109 _) (transform_satisfies_condition _ int_109 _)) 4))
      have := monotone_on_unit_interval hb
      simp only [map_max_1, map_pow, map_mul, matrix_weight_congr_1 _ _ H, quadruple_value_congr _ _ H, differential_value_projection_congr _ _ H, level_eq_of_valuation_level_eq _ _ H,
        H] at this
      simpa only [map_max_1, map_pow, map_mul] using this
    apply le_antisymm
    · exact max_le (max_le h_le_2510 (hpos.trans h_le_1108))
        (height_linear_forms_le.trans (max_le (max_le h_le_2510 (hpos.trans h_le_1108)) h_le_1108))
    · rw [hX2]
      refine max_le (h_lt_832.trans (le_trans (le_max_left _ _) (le_max_left _ _))) ?_
      by_cases h_ne_zero_1225 : o097893 S.wei_121 c < e721402 S.wei_121 c ^ 8
      · have hei_109 := dyadic_weighted_estimate D S.wei_121 (S.δ d) c lattice_period_condition_holds h2
          (weighted_estimate_transfer S.wei_121 (S.w d) int_109 H (S.δ d) (S.ap d)) aev_102 h_loc_1940 hp hmn' h_ne_zero_1225
        refine le_trans ?_ (le_max_right _ _)
        rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul]
        exact pow_le_pow_left₀ zero_le hei_109 2
      · rw [← h_lt_892 h_ne_zero_1225]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  · rw [if_neg h_loc_4244]
    have h_ne_zero_1225 : ¬ o097893 S.wei_121 c < e721402 S.wei_121 c ^ 8 := fun h => h_loc_4244 (h_lt_1118 h)
    have hL : L (max (max ((o153732 D (S.w d) c * f670928 D (S.w d) c) ^ 2) (p531163 D (S.w d) c)) 0) =
        L (max (max ((o153732 D S.wei_121 c * f670928 D S.wei_121 c) ^ 2) (p531163 D S.wei_121 c)) 0) := by
      simp only [map_max_1, map_pow, map_mul, matrix_weight_congr_1 _ _ H, quadruple_value_congr _ _ H, differential_value_projection_congr _ _ H, map_zero]
    rw [hL]
    congr 1
    rw [max_eq_left zero_le, h_lt_892 h_ne_zero_1225]
    refine le_antisymm (max_le h_le_2510 h_le_1108) ?_
    rw [hX2]
    exact max_le (h_lt_832.trans (le_max_left _ _)) (le_max_right _ _)


lemma derivative_height_scaled_reindex {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a s : Fin 4 → F) (π : Fin 4 → Fin 4) (hπ : Function.Surjective π)
    (hs : ∀ i, w (s i) = 1) (hDs : ∀ i, D (s i) = 0) :
    f670928 D w (fun i => s i * a (π i)) = f670928 D w a := by
  have hnA : n746359 w (fun i => s i * a (π i)) = n746359 w a := by
    unfold n746359
    apply le_antisymm
    · exact Finset.sup_le fun i _ => by
        rw [map_mul, hs, one_mul]
        exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _)
    · exact Finset.sup_le fun i _ => by
        obtain ⟨j, rfl⟩ := hπ i
        have : w (a (π j)) = w (s j * a (π j)) := by rw [map_mul, hs, one_mul]
        rw [this]
        exact Finset.le_sup (f := fun i => w (s i * a (π i))) (Finset.mem_univ j)
  have mat_106 : ∀ i j, w (exi_101 D (fun i => s i * a (π i)) i j) = w (exi_101 D a (π i) (π j)) := by
    intro i j
    have e : exi_101 D (fun i => s i * a (π i)) i j = s i * s j * exi_101 D a (π i) (π j) := by
      simp only [exi_101, Derivation.leibniz, hDs, smul_eq_mul, mul_zero, add_zero]; ring
    rw [e, map_mul, map_mul, hs, hs, one_mul, one_mul]
  unfold f670928
  rw [hnA]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => by
      rw [mat_106]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D a q.1 q.2))
        (Finset.mem_univ (π q.1, π q.2))
  · exact Finset.sup_le fun q _ => by
      obtain ⟨i, hi⟩ := hπ q.1
      obtain ⟨j, hj⟩ := hπ q.2
      have : w (exi_101 D a q.1 q.2) = w (exi_101 D (fun i => s i * a (π i)) i j) := by rw [mat_106, hi, hj]
      rw [this]
      exact Finset.le_sup
        (f := fun q : Fin 4 × Fin 4 => w (exi_101 D (fun i => s i * a (π i)) q.1 q.2))
        (Finset.mem_univ (i, j))

lemma exists_constant_unit_reindex {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : ∃ (s : Fin 4 → F) (π : Fin 4 → Fin 4), Function.Surjective π ∧
      (∀ i, w (s i) = 1) ∧ (∀ i, D (s i) = 0) ∧ exi_103 a ζ q = fun i => s i * a (π i) := by
  have h1 := valuation_eq_one_of_pow_eq_neg_one w ζ hζ
  have hu : ∀ i, w (![1, ζ, 1, ζ] i) = 1 := by intro i; fin_cases i <;> simp [h1]
  have hd : ∀ i, D (![1, ζ, 1, ζ] i) = 0 := by intro i; fin_cases i <;> simp [hD]
  have hu1 : ∀ i, w (![(1 : F), 1, 1, 1] i) = 1 := by intro i; fin_cases i <;> simp
  have exists_normalized_moment_derivative : ∀ i, D (![(1 : F), 1, 1, 1] i) = 0 := by intro i; fin_cases i <;> simp
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact ⟨_, ![0, 1, 2, 3], by decide, hu1, exists_normalized_moment_derivative, by
      funext j; fin_cases j <;> simp [exi_103, max_101, pro_100]⟩
  · exact ⟨_, ![2, 3, 0, 1], by decide, hu1, exists_normalized_moment_derivative, by
      funext j; fin_cases j <;> simp [exi_103, max_101, pro_100, exi_116]⟩
  · exact ⟨_, ![0, 2, 1, 3], by decide, hu1, exists_normalized_moment_derivative, by
      funext j; fin_cases j <;> simp [exi_103, max_101, pro_100]⟩
  · exact ⟨_, ![1, 3, 0, 2], by decide, hu1, exists_normalized_moment_derivative, by
      funext j; fin_cases j <;> simp [exi_103, max_101, pro_100, exi_116]⟩
  · exact ⟨_, ![0, 3, 2, 1], by decide, hu, hd, by
      funext j; fin_cases j <;> simp [exi_103, max_101, pro_100]⟩
  · exact ⟨_, ![2, 1, 0, 3], by decide, hu, hd, by
      funext j; fin_cases j <;> simp [exi_103, max_101, pro_100, exi_116]⟩

lemma invariant_twist {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : f670928 D w (exi_103 a ζ q) = f670928 D w a := by
  obtain ⟨s, π, hπ, hs, hDs, e⟩ := exists_constant_unit_reindex (D := D) w a ζ hζ hD q
  rw [e]; exact derivative_height_scaled_reindex w a s π hπ hs hDs

lemma four_mul_root_error_le_one {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) : w (4 * δ ζ) ≤ 1 := by
  have h1 := valuation_eq_one_of_pow_eq_neg_one w ζ hζ
  have log_height_add_le_of_finrank_le := hap.add
  have hmul := hap.mul
  simp only [Nat.cast_ofNat] at log_height_add_le_of_finrank_le hmul
  have d0 : δ 0 = 0 := by
    have := hmul 0 0
    simpa using this
  have d1 : w (δ 1) ≤ w 2 := by
    have := hmul 1 1
    rw [show δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 by simp, Valuation.map_neg] at this
    simpa using this
  have identity_auxiliary_minor : w (δ (-1)) ≤ w 2 := by
    have := log_height_add_le_of_finrank_le 1 (-1)
    rw [show δ (1 + -1) - δ 1 - δ (-1) = -(δ 1 + δ (-1)) by simp [d0]; ring,
      Valuation.map_neg] at this
    simp only [map_one, Valuation.map_neg, max_self, mul_one] at this
    have e : δ (-1) = (δ 1 + δ (-1)) + -(δ 1) := by ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _) (max_le this (by rw [Valuation.map_neg]; exact d1))
  have ind : ∀ n : ℕ, w (δ (ζ ^ (n + 1)) - ((n : F) + 1) * ζ ^ n * δ ζ) ≤ w 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hm := hmul (ζ ^ (n + 1)) ζ
      rw [map_pow, h1, one_pow, one_mul, mul_one] at hm
      rw [pow_succ ζ (n + 1)]
      calc w (δ (ζ ^ (n + 1) * ζ) - (((n + 1 : ℕ) : F) + 1) * ζ ^ (n + 1) * δ ζ)
          = w ((δ (ζ ^ (n + 1) * ζ) - ζ ^ (n + 1) * δ ζ - ζ * δ (ζ ^ (n + 1))) +
              ζ * (δ (ζ ^ (n + 1)) - ((n : F) + 1) * ζ ^ n * δ ζ)) := by
            congr 1; push_cast; ring
        _ ≤ w 2 := by
            refine le_trans (Valuation.map_add _ _ _) (max_le hm ?_)
            rw [map_mul, h1, one_mul]; exact ih
  have h7 := ind 7
  rw [hζ] at h7
  have h_loc_9582 : w (8 * ζ ^ 7 * δ ζ) ≤ w 2 := by
    have e : 8 * ζ ^ 7 * δ ζ = δ (-1) + -(δ (-1) - ((7 : ℕ) + 1) * ζ ^ 7 * δ ζ) := by
      push_cast; ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _) (max_le identity_auxiliary_minor (by rw [Valuation.map_neg]; exact h7))
  rw [map_mul, map_mul, map_pow, h1, one_pow, mul_one, valuation_eight_eq_mul] at h_loc_9582
  by_cases h_le_6587 : w 2 = 0
  · have : w 4 = 0 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul, h_le_6587, zero_mul]
    rw [map_mul, this, zero_mul]; exact zero_le
  · rw [map_mul, ← div_self h_le_6587, le_div_iff₀ (zero_lt_iff.mpr h_le_6587)]
    calc w 4 * w (δ ζ) * w 2 = w 4 * w 2 * w (δ ζ) := by ac_rfl
      _ ≤ w 2 := h_loc_9582

lemma derivation_root_twist_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : WeightedFiberEstimate 2 w δ) (ζ : F) (hζ : ζ ^ 8 = -1) (x : F) :
    w (4 * (δ (ζ * x) - ζ * δ x)) ≤ w x := by
  have h1 := valuation_eq_one_of_pow_eq_neg_one w ζ hζ
  have hm := hap.mul ζ x
  simp only [Nat.cast_ofNat] at hm
  rw [h1, one_mul] at hm
  have h4 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2.le h2.le
  have e : 4 * (δ (ζ * x) - ζ * δ x) =
      4 * (δ (ζ * x) - ζ * δ x - x * δ ζ) + x * (4 * δ ζ) := by ring
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · rw [map_mul]
    calc w 4 * _ ≤ 1 * (w 2 * w x) := mul_le_mul' h4 hm
      _ ≤ w x := by rw [one_mul]; exact mul_le_of_le_one_left zero_le h2.le
  · rw [map_mul]; exact mul_le_of_le_one_right zero_le (four_mul_root_error_le_one w δ hap ζ hζ)

lemma swap_minor_eq_up_to_sign {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (k : Fin 4) :
    m768693 D δ (pro_100 ζ 1 a) k = m768693 D δ a (![0, 2, 1, 3] k) ∨
      m768693 D δ (pro_100 ζ 1 a) k = -m768693 D δ a (![0, 2, 1, 3] k) := by
  fin_cases k
  · right; simp [m768693, row_100, Matrix.det_fin_three, pro_100, Fin.succAbove]; ring
  · left; simp [m768693, row_100, Matrix.det_fin_three, pro_100, Fin.succAbove]
  · left; simp [m768693, row_100, Matrix.det_fin_three, pro_100, Fin.succAbove]
  · right; simp [m768693, row_100, Matrix.det_fin_three, pro_100, Fin.succAbove]; ring

lemma twist_minor_formula {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) (k : Fin 4) :
    m768693 D δ (pro_100 ζ 2 a) k = ![-ζ ^ 2, -ζ, -ζ ^ 2, -ζ] k * m768693 D δ a (![0, 3, 2, 1] k) +
      4 * row_100 D (pro_100 ζ 2 a) (fun j => δ (pro_100 ζ 2 a j) -
        ![δ (a 0), ζ * δ (a 3), δ (a 2), ζ * δ (a 1)] j) k := by
  fin_cases k <;>
    simp [m768693, row_100, Matrix.det_fin_three, pro_100, Fin.succAbove, Derivation.leibniz, hD] <;> ring

lemma twist_minor_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (a : Fin 4 → F)
    (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (hn : n746359 w a ≠ 0) :
    wei_130 D w δ a ≤ max (wei_130 D w δ (pro_100 ζ 2 a)) (f670928 D w a) := by
  have h1 := valuation_eq_one_of_pow_eq_neg_one w ζ hζ
  have hch : pro_100 ζ 2 a = exi_103 a ζ (2, false) := by simp [exi_103, max_101]
  have hnc : n746359 w (pro_100 ζ 2 a) = n746359 w a := by rw [hch]; exact sup_104 w a ζ hζ _
  have hep : f670928 D w (pro_100 ζ 2 a) = f670928 D w a := by rw [hch]; exact invariant_twist w a ζ hζ hD _
  have h_loc_23926 : n746359 w (pro_100 ζ 2 a) ≠ 0 := by rw [hnc]; exact hn
  have hE : ∀ j, w (4 * (δ (pro_100 ζ 2 a j) -
      ![δ (a 0), ζ * δ (a 3), δ (a 2), ζ * δ (a 1)] j)) ≤ n746359 w a := by
    intro j
    fin_cases j
    · simp [pro_100]
    · simp only [pro_100]
      simp only [Fin.isValue, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
      exact le_trans (derivation_root_twist_bound w δ h2 hap ζ hζ _) (truncated_coefficient_le w a 3)
    · simp [pro_100]
    · simp only [pro_100]
      simp only [Fin.isValue, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_two]
      exact le_trans (derivation_root_twist_bound w δ h2 hap ζ hζ _) (truncated_coefficient_le w a 1)
  have hM : ∀ k, w (4 * row_100 D (pro_100 ζ 2 a) (fun j => δ (pro_100 ζ 2 a j) -
      ![δ (a 0), ζ * δ (a 3), δ (a 2), ζ * δ (a 1)] j) k) ≤ f670928 D w a * n746359 w a ^ 3 := by
    intro k
    set E := fun j => δ (pro_100 ζ 2 a j) - ![δ (a 0), ζ * δ (a 3), δ (a 2), ζ * δ (a 1)] j
    have hb : ∀ j i l, w ((4 * E j) * exi_101 D (pro_100 ζ 2 a) i l) ≤ f670928 D w a * n746359 w a ^ 3 := by
      intro j i l
      rw [map_mul]
      calc _ ≤ n746359 w a * (f670928 D w (pro_100 ζ 2 a) * n746359 w (pro_100 ζ 2 a) ^ 2) :=
            mul_le_mul' (hE j) (valuation_entry_le_factor_mul_norm_sq w _ h_loc_23926 i l)
        _ = f670928 D w a * n746359 w a ^ 3 := by rw [hep, hnc, pow_succ' _ 2]; ac_rfl
    rw [complementary_minor_identity]
    have e : 4 * (E (k.succAbove 0) * exi_101 D (pro_100 ζ 2 a) (k.succAbove 1) (k.succAbove 2) -
        E (k.succAbove 1) * exi_101 D (pro_100 ζ 2 a) (k.succAbove 0) (k.succAbove 2) +
        E (k.succAbove 2) * exi_101 D (pro_100 ζ 2 a) (k.succAbove 0) (k.succAbove 1)) =
        (4 * E (k.succAbove 0)) * exi_101 D (pro_100 ζ 2 a) (k.succAbove 1) (k.succAbove 2) -
        (4 * E (k.succAbove 1)) * exi_101 D (pro_100 ζ 2 a) (k.succAbove 0) (k.succAbove 2) +
        (4 * E (k.succAbove 2)) * exi_101 D (pro_100 ζ 2 a) (k.succAbove 0) (k.succAbove 1) := by ring
    rw [e]
    exact Valuation.map_add_le _ (Valuation.map_sub_le _ (hb _ _ _) (hb _ _ _)) (hb _ _ _)
  have hk : ∀ k, exi_136 D w δ a (![0, 3, 2, 1] k) ≤ max (exi_136 D w δ (pro_100 ζ 2 a) k) (f670928 D w a) := by
    intro k
    unfold exi_136
    rw [hnc]
    apply div_le_max_of_le_max_mul (pow_ne_zero 3 hn)
    have e := twist_minor_formula (D := D) δ a ζ hD k
    have hu : w (![-ζ ^ 2, -ζ, -ζ ^ 2, -ζ] k) = 1 := by
      fin_cases k <;> simp [h1]
    have e' : ![-ζ ^ 2, -ζ, -ζ ^ 2, -ζ] k * m768693 D δ a (![0, 3, 2, 1] k) =
        m768693 D δ (pro_100 ζ 2 a) k - 4 * row_100 D (pro_100 ζ 2 a) (fun j => δ (pro_100 ζ 2 a j) -
          ![δ (a 0), ζ * δ (a 3), δ (a 2), ζ * δ (a 1)] j) k := by rw [e]; ring
    calc w (m768693 D δ a (![0, 3, 2, 1] k))
        = w (![-ζ ^ 2, -ζ, -ζ ^ 2, -ζ] k * m768693 D δ a (![0, 3, 2, 1] k)) := by
          rw [map_mul, hu, one_mul]
      _ ≤ _ := by rw [e']; exact le_trans (Valuation.map_sub _ _ _) (max_le_max le_rfl (hM k))
  refine Finset.sup_le fun l _ => ?_
  have hl : l = (![0, 3, 2, 1] : Fin 4 → Fin 4) (![0, 3, 2, 1] l) := by fin_cases l <;> rfl
  rw [hl]
  exact le_trans (hk _) (max_le_max (balancing_value_le_evaluation w δ _ _) le_rfl)

lemma reindexed_minor_estimate {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (a : Fin 4 → F)
    (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (hn : n746359 w a ≠ 0) (q : Fin 3 × Bool) :
    wei_130 D w δ a ≤ max (wei_130 D w δ (exi_103 a ζ q)) (f670928 D w a) := by
  obtain ⟨i, s⟩ := q
  have hs : wei_130 D w δ (exi_103 a ζ (i, s)) = wei_130 D w δ (pro_100 ζ i a) := by
    cases s
    · simp [exi_103, max_101]
    · simp only [exi_103, max_101, if_true]; exact evaluation_swap w δ _
  rw [hs]
  fin_cases i
  · exact le_max_of_le_left (le_of_eq (by simp [pro_100]))
  · change wei_130 D w δ a ≤ max (wei_130 D w δ (pro_100 ζ 1 a)) (f670928 D w a)
    refine le_max_of_le_left (le_of_eq ?_)
    have hnc : n746359 w (pro_100 ζ 1 a) = n746359 w a := by
      have : pro_100 ζ 1 a = exi_103 a ζ (1, false) := by simp [exi_103, max_101]
      rw [this]; exact sup_104 w a ζ hζ _
    have hk : ∀ k, exi_136 D w δ (pro_100 ζ 1 a) k = exi_136 D w δ a (![0, 2, 1, 3] k) := by
      intro k
      unfold exi_136
      rw [hnc]
      rcases swap_minor_eq_up_to_sign (D := D) δ a ζ k with e | e <;> rw [e]
      rw [Valuation.map_neg]
    unfold wei_130
    apply le_antisymm
    · exact Finset.sup_le fun l _ => by
        have hl : l = (![0, 2, 1, 3] : Fin 4 → Fin 4) (![0, 2, 1, 3] l) := by
          fin_cases l <;> rfl
        rw [hl, ← hk]; exact balancing_value_le_evaluation w δ _ _
    · exact Finset.sup_le fun k _ => by rw [hk]; exact balancing_value_le_evaluation w δ _ _
  · exact twist_minor_valuation_bound w δ h2 hap a ζ hζ hD hn

lemma fermat_tangent_identity {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (c e : Fin 4 → F)
    (h1 : c 0 ^ 7 * c 0 - c 1 ^ 7 * c 1 - c 2 ^ 7 * c 2 + c 3 ^ 7 * c 3 = 0)
    (h2 : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) + c 3 ^ 7 * D (c 3) = 0) :
    c 0 ^ 7 * row_100 D c e 2 + c 2 ^ 7 * row_100 D c e 0 =
        (c 0 ^ 7 * e 0 - c 1 ^ 7 * e 1 - c 2 ^ 7 * e 2 + c 3 ^ 7 * e 3) * exi_101 D c 1 3 ∧
      c 1 ^ 7 * row_100 D c e 2 + c 2 ^ 7 * row_100 D c e 1 =
        (c 0 ^ 7 * e 0 - c 1 ^ 7 * e 1 - c 2 ^ 7 * e 2 + c 3 ^ 7 * e 3) * exi_101 D c 0 3 ∧
      c 3 ^ 7 * row_100 D c e 2 - c 2 ^ 7 * row_100 D c e 3 =
        (c 0 ^ 7 * e 0 - c 1 ^ 7 * e 1 - c 2 ^ 7 * e 2 + c 3 ^ 7 * e 3) * exi_101 D c 0 1 := by
  simp only [row_100, Matrix.det_fin_three, exi_101]
  simp [Fin.succAbove]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (D (c 1) * e 3 - D (c 3) * e 1) * h1 - (c 1 * e 3 - c 3 * e 1) * h2
  · linear_combination (D (c 0) * e 3 - D (c 3) * e 0) * h1 - (c 0 * e 3 - c 3 * e 0) * h2
  · linear_combination (D (c 0) * e 1 - D (c 1) * e 0) * h1 - (c 0 * e 1 - c 1 * e 0) * h2

lemma valuation_pow_le_sup_pow {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) (i : Fin 4)
    (n : ℕ) : w (c i ^ n) ≤ n746359 w c ^ n := by
  rw [map_pow]; exact pow_le_pow_left₀ zero_le (truncated_coefficient_le w c i) n

lemma fourth_power_close_of_eighth_power_close {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (c : Fin 4 → F)
    (hn : n746359 w c ≠ 0) (i j : Fin 4) (hb : w (c i ^ 8 - c j ^ 8) < n746359 w c ^ 8) :
    w (c i ^ 4 - c j ^ 4) < n746359 w c ^ 4 := by
  have hP : w (c i ^ 4 - c j ^ 4) ≤ n746359 w c ^ 4 :=
    Valuation.map_sub_le _ (valuation_pow_le_sup_pow w c i 4) (valuation_pow_le_sup_pow w c j 4)
  refine lt_of_le_of_ne hP fun hE => ?_
  have h4 : 0 < n746359 w c ^ 4 := zero_lt_iff.mpr (pow_ne_zero _ hn)
  have hs : w (2 * c j ^ 4) < w (c i ^ 4 - c j ^ 4) := by
    rw [hE, map_mul]
    calc w 2 * w (c j ^ 4) ≤ w 2 * n746359 w c ^ 4 := mul_le_mul_right (valuation_pow_le_sup_pow w c j 4) _
      _ < 1 * n746359 w c ^ 4 := mul_lt_mul_of_pos_right h2 h4
      _ = n746359 w c ^ 4 := one_mul _
  have e : c i ^ 8 - c j ^ 8 = (c i ^ 4 - c j ^ 4) * ((c i ^ 4 - c j ^ 4) + 2 * c j ^ 4) := by
    ring
  rw [e, map_mul, Valuation.map_add_eq_of_lt_left _ hs, hE, ← pow_add] at hb
  exact lt_irrefl _ hb

lemma fermat_error_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (lattice_period_condition_holds : Bou_100) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : WeightedFiberEstimate 2 w δ) (c : Fin 4 → F) (hc : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hn : n746359 w c ≠ 0) :
    w (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)))
        ≤ n746359 w c ^ 8 ∧
      (w (c 0 ^ 8 - c 1 ^ 8) < n746359 w c ^ 8 →
        w (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)))
          < n746359 w c ^ 8) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hR := (lattice_period_condition_holds K F w δ h2 hap).1 c hc
  set T := 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))
  set binary_relation_polynomials := c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4
  have key : binary_relation_polynomials ^ 2 / 2 = (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) + binary_relation_polynomials * c 3 ^ 4 := by
    simp only [binary_relation_polynomials]; linear_combination (-1 / 2 : F) * hc
  have hS : binary_relation_polynomials = (c 0 ^ 4 - c 1 ^ 4) - (c 2 ^ 4 - c 3 ^ 4) := by simp only [binary_relation_polynomials]; ring
  have h_loc_9582 : 0 < n746359 w c ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hn)
  have hR' : w (T + binary_relation_polynomials ^ 2 / 2) < n746359 w c ^ 8 :=
    lt_of_le_of_lt hR (lt_of_lt_of_eq (mul_lt_mul_of_pos_right h2 h_loc_9582) (one_mul _))
  have hT : w T ≤ max (w (T + binary_relation_polynomials ^ 2 / 2)) (w (binary_relation_polynomials ^ 2 / 2)) := by
    calc w T = w ((T + binary_relation_polynomials ^ 2 / 2) - binary_relation_polynomials ^ 2 / 2) := by rw [add_sub_cancel_right]
      _ ≤ _ := Valuation.map_sub _ _ _
  have transpose_mul_form_eq_form_mul : ∀ i, w (c i ^ 4) ≤ n746359 w c ^ 4 := fun i => valuation_pow_le_sup_pow w c i 4
  have h_loc_12590 : n746359 w c ^ 8 = n746359 w c ^ 4 * n746359 w c ^ 4 := by rw [← pow_add]
  have hPR : ∀ x y : F, w x ≤ n746359 w c ^ 4 → w y ≤ n746359 w c ^ 4 →
      w (x * y + binary_relation_polynomials * c 3 ^ 4) ≤ max (w x) (w binary_relation_polynomials) * n746359 w c ^ 4 := by
    intro x y hx hy
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_) <;> rw [map_mul]
    · exact mul_le_mul' (le_max_left _ _) hy
    · exact mul_le_mul' (le_max_right _ _) (transpose_mul_form_eq_form_mul 3)
  have hP1 : w (c 0 ^ 4 - c 1 ^ 4) ≤ n746359 w c ^ 4 := Valuation.map_sub_le _ (transpose_mul_form_eq_form_mul 0) (transpose_mul_form_eq_form_mul 1)
  have hP2 : w (c 0 ^ 4 - c 2 ^ 4) ≤ n746359 w c ^ 4 := Valuation.map_sub_le _ (transpose_mul_form_eq_form_mul 0) (transpose_mul_form_eq_form_mul 2)
  have hQ : w (c 2 ^ 4 - c 3 ^ 4) ≤ n746359 w c ^ 4 := Valuation.map_sub_le _ (transpose_mul_form_eq_form_mul 2) (transpose_mul_form_eq_form_mul 3)
  have integral_polynomial_data_1 : w binary_relation_polynomials ≤ max (w (c 0 ^ 4 - c 1 ^ 4)) (w (c 2 ^ 4 - c 3 ^ 4)) := by
    rw [hS]; exact Valuation.map_sub _ _ _
  constructor
  · refine le_trans hT (max_le hR'.le ?_)
    rw [key, h_loc_12590]
    exact le_trans (hPR _ _ hP1 hP2)
      (mul_le_mul_left (max_le hP1 (le_trans integral_polynomial_data_1 (max_le hP1 hQ))) _)
  · intro hb
    have hb' : w (c 2 ^ 8 - c 3 ^ 8) < n746359 w c ^ 8 := by
      have : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination -hc
      rwa [this]
    have l1 := fourth_power_close_of_eighth_power_close w h2 c hn 0 1 hb
    have exists_square_decomposition_of_quartic := fourth_power_close_of_eighth_power_close w h2 c hn 2 3 hb'
    refine lt_of_le_of_lt hT (max_lt hR' ?_)
    rw [key, h_loc_12590]
    have h4 : 0 < n746359 w c ^ 4 := zero_lt_iff.mpr (pow_ne_zero _ hn)
    exact lt_of_le_of_lt (hPR _ _ hP1 hP2)
      (mul_lt_mul_of_pos_right (max_lt l1 (lt_of_le_of_lt integral_polynomial_data_1 (max_lt l1 exists_square_decomposition_of_quartic))) h4)

lemma valuation_le_max_of_add_or_sub {F : Type} [Field F] (w : Valuation F Γ) (A B C : F)
    (h : A + B = C ∨ A - B = C) : w B ≤ max (w C) (w A) := by
  rcases h with h | h
  · have e : B = C - A := by rw [← h]; ring
    rw [e]; exact Valuation.map_sub _ _ _
  · have e : B = A - C := by rw [← h]; ring
    rw [e, max_comm]; exact Valuation.map_sub _ _ _

lemma dyadic_generic_fiber_estimate {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (lattice_period_condition_holds : Bou_100) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (c : Fin 4 → F) (hs : Com_101 D c)
    (nor_101 : w (c 2) = n746359 w c)
    (hlt : f670928 D w c < wei_130 D w δ c ∨ (o097893 w c < 1 ∧ f670928 D w c ≤ wei_130 D w δ c)) :
    wei_130 D w δ c ≤ exi_136 D w δ c 2 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hn : n746359 w c ≠ 0 := valuation_factor_ne_zero w c hs.ne
  have dedekind_valuation : c 0 ^ 7 * c 0 - c 1 ^ 7 * c 1 - c 2 ^ 7 * c 2 + c 3 ^ 7 * c 3 = 0 := by
    linear_combination hs.eq
  have double_le_scaled_pow : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) +
      c 3 ^ 7 * D (c 3) = 0 := by
    have e := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at e
    norm_num at e
    have h_loc_9582 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h_loc_9582
    linear_combination e
  have hI := fermat_tangent_identity (D := D) c (δ ∘ c) dedekind_valuation double_le_scaled_pow
  simp only [Function.comp_apply] at hI
  set T := 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))
    with h_arg_14208
  have hF := fermat_error_bound (K := K) lattice_period_condition_holds w δ h2 hap c hs.eq hn
  have i0 : c 0 ^ 7 * m768693 D δ c 2 + c 2 ^ 7 * m768693 D δ c 0 = T * exi_101 D c 1 3 := by
    simp only [m768693, h_arg_14208]; linear_combination 4 * hI.1
  have ist_101 : c 1 ^ 7 * m768693 D δ c 2 + c 2 ^ 7 * m768693 D δ c 1 = T * exi_101 D c 0 3 := by
    simp only [m768693, h_arg_14208]; linear_combination 4 * hI.2.1
  have ite_102 : c 3 ^ 7 * m768693 D δ c 2 - c 2 ^ 7 * m768693 D δ c 3 = T * exi_101 D c 0 1 := by
    simp only [m768693, h_arg_14208]; linear_combination 4 * hI.2.2
  obtain ⟨com_109, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (exi_136 D w δ c)
  have hjm : wei_130 D w δ c = exi_136 D w δ c com_109 := hk
  by_contra h_loc_12698
  rw [not_le] at h_loc_12698
  have h3 : 0 < n746359 w c ^ 3 := zero_lt_iff.mpr (pow_ne_zero _ hn)
  have h7 : 0 < n746359 w c ^ 7 := zero_lt_iff.mpr (pow_ne_zero _ hn)
  have hlo_156 : 0 < n746359 w c ^ 10 := zero_lt_iff.mpr (pow_ne_zero _ hn)
  have hmi : ∀ k, w (m768693 D δ c k) = exi_136 D w δ c k * n746359 w c ^ 3 := fun k => by
    unfold exi_136; rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
  have h_loc_12877 : ∀ x : Γ, n746359 w c ^ 7 * (x * n746359 w c ^ 3) = x * n746359 w c ^ 10 := fun x => by
    rw [mul_left_comm, ← pow_add]
  have h_loc_17842 : ∀ x : Γ, n746359 w c ^ 8 * (x * n746359 w c ^ 2) = x * n746359 w c ^ 10 := fun x => by
    rw [mul_left_comm, ← pow_add]
  have t1 : ∀ i j, w (T * exi_101 D c i j) < wei_130 D w δ c * n746359 w c ^ 10 := by
    intro i j
    rw [map_mul]
    have hp := valuation_entry_le_factor_mul_norm_sq (D := D) w c hn i j
    rcases hlt with hA | ⟨hb, hB⟩
    · calc w T * w (exi_101 D c i j) ≤ n746359 w c ^ 8 * (f670928 D w c * n746359 w c ^ 2) := mul_le_mul' hF.1 hp
        _ = f670928 D w c * n746359 w c ^ 10 := h_loc_17842 _
        _ < wei_130 D w δ c * n746359 w c ^ 10 := mul_lt_mul_of_pos_right hA hlo_156
    · have hb' : w (c 0 ^ 8 - c 1 ^ 8) < n746359 w c ^ 8 := by
        unfold o097893 loc_100 at hb
        rwa [div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))] at hb
      have hep : 0 < f670928 D w c * n746359 w c ^ 2 :=
        zero_lt_iff.mpr (mul_ne_zero (derivative_pairing_ne_zero w c hs) (pow_ne_zero _ hn))
      calc w T * w (exi_101 D c i j) ≤ w T * (f670928 D w c * n746359 w c ^ 2) := mul_le_mul_right hp _
        _ < n746359 w c ^ 8 * (f670928 D w c * n746359 w c ^ 2) := mul_lt_mul_of_pos_right (hF.2 hb') hep
        _ = f670928 D w c * n746359 w c ^ 10 := h_loc_17842 _
        _ ≤ wei_130 D w δ c * n746359 w c ^ 10 := mul_le_mul_left hB _
  have t2 : ∀ k, w (c k ^ 7 * m768693 D δ c 2) < wei_130 D w δ c * n746359 w c ^ 10 := by
    intro k
    rw [map_mul, map_pow, hmi]
    calc w (c k) ^ 7 * (exi_136 D w δ c 2 * n746359 w c ^ 3)
        ≤ n746359 w c ^ 7 * (exi_136 D w δ c 2 * n746359 w c ^ 3) :=
          mul_le_mul_left (pow_le_pow_left₀ zero_le (truncated_coefficient_le w c k) 7) _
      _ = exi_136 D w δ c 2 * n746359 w c ^ 10 := h_loc_12877 _
      _ < wei_130 D w δ c * n746359 w c ^ 10 := mul_lt_mul_of_pos_right h_loc_12698 hlo_156
  have h_loc_24011 : w (c 2 ^ 7 * m768693 D δ c com_109) = wei_130 D w δ c * n746359 w c ^ 10 := by
    rw [map_mul, map_pow, nor_101, hmi, ← hjm, h_loc_12877]
  have fin : ∀ k i j, (c k ^ 7 * m768693 D δ c 2 + c 2 ^ 7 * m768693 D δ c com_109 = T * exi_101 D c i j ∨
      c k ^ 7 * m768693 D δ c 2 - c 2 ^ 7 * m768693 D δ c com_109 = T * exi_101 D c i j) → False := by
    intro k i j h
    have := valuation_le_max_of_add_or_sub w _ _ _ h
    rw [h_loc_24011] at this
    exact absurd this (not_le.mpr (max_lt (t1 i j) (t2 k)))
  fin_cases com_109
  · exact fin 0 1 3 (Or.inl i0)
  · exact fin 1 0 3 (Or.inl ist_101)
  · exact absurd hjm (ne_of_gt h_loc_12698)
  · exact fin 3 0 1 (Or.inr ite_102)

lemma log_injective_of_le {x y : Γ} (hx : Z x) (hy : Z y) (h : x ≤ y) (hL : L x = L y) : x = y := by
  rcases h.lt_or_eq with h | h
  · exact absurd hL (ne_of_lt (strict_mono_on_l hx hy h))
  · exact h

lemma minor_bound_le_derivative_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (c : Fin 4 → F) : o153732 D w c ≤ f670928 D w c := by
  unfold o153732 f670928
  exact div_le_div_right_3 (max_le
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2)) (Finset.mem_univ (0, 1)))
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2)) (Finset.mem_univ (2, 3))))

lemma normalized_gap_le_one {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hn : n746359 w c ≠ 0) : o097893 w c ≤ 1 := by
  unfold o097893 loc_100
  rw [div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  calc w (c 0 ^ 8 - c 1 ^ 8) ≤ max (w (c 0 ^ 8)) (w (c 1 ^ 8)) := Valuation.map_sub _ _ _
    _ ≤ n746359 w c ^ 8 := by
      rw [map_pow, map_pow]
      exact max_le (pow_le_pow_left₀ zero_le (truncated_coefficient_le w c 0) 8)
        (pow_le_pow_left₀ zero_le (truncated_coefficient_le w c 1) 8)

def dyadic_fiber_condition : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
  [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir)
  (q : Fin 3 × Bool), z ^ 8 = -1 → Com_101 D a → Bou_100 → Choice →
  (¬ ∃ q, measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q)) →
  measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q) →
  e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) = 1 → e721402 S.wei_121 (exi_116 (exi_103 a (algebraMap K F z) q)) = 1 →
  e721402 (S.w d) (exi_103 a (algebraMap K F z) q) < 1 →
  o097893 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1 →
  o153732 D S.wei_121 (exi_103 a (algebraMap K F z) q) < f670928 D S.wei_121 (exi_103 a (algebraMap K F z) q) →
  exi_136 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q) 2 = f670928 D S.wei_121 (exi_103 a (algebraMap K F z) q) →
  wei_130 D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q) = f670928 D S.wei_121 (exi_103 a (algebraMap K F z) q) →
  real_value_hom (f670928 D S.wei_121 (exi_103 a (algebraMap K F z) q) ^ 4) ≤
    real_value_hom (S.w d (valuation_center_1 D (S.δ d) (exi_103 a (algebraMap K F z) q)) ^ 2)

theorem directional_reindex_estimate (h_loc_9909 : dyadic_fiber_condition) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DirectionalValuationData 2 K F D)
    (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : Com_101 D a) (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice)
    (hlo_118 : ¬ ∃ q, measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q))
    (h_loc_13445 : measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q))
    (hB : ∀ (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F), w 2 < 1 → WeightedFiberEstimate 2 w δ → Com_101 D c →
      measure_regular_on D w δ c → e721402 w c < 1 → o097893 w c < e721402 w c ^ 8 →
      w (valuation_center_1 D δ c) ^ 2 ≤
        max (max ((o153732 D w c * f670928 D w c) ^ 2) (p531163 D w c)) ((e721402 w c * f670928 D w c) ^ 4))
    (h_loc_1940 : ¬ e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1)
    (h_le_3797 : e721402 (S.w d) (exi_103 a (algebraMap K F z) q) < 1) :
    eta_100 (valuation_parameter_1 D (S.w d) (S.δ d) a (algebraMap K F z)) =
      eta_100 (valuation_parameter_1 D S.wei_121 S.δ0 a (algebraMap K F z)) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have int_109 : ∀ g, Z (S.wei_121 g) := fun g => mem_order_kernel_of_order_zero (S.sum_compl_eq_zero_1 g)
  have H : ∀ g, L (S.w d g) = L (S.wei_121 g) := fun g =>
    linear_value_eq (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.wei_121 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h_loc_17252 : S.w d 2 < 1 := lt_of_map_lt (by
    rw [H, map_one]; simpa using strict_mono_on_l (int_109 2) one_satisfies_condition h2)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.wei_121 (S.δ d g - S.δ0 g - φ * D g) ≤ S.wei_121 2 * S.wei_121 g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hc' : ∀ g, S.wei_121 (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.wei_121 2 * S.wei_121 g := by
    intro g
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact hc g
  have hs : ∀ q, Com_101 D (exi_103 a (algebraMap K F z) q) := fun q =>
    (h_le_3895 K F D S.wei_121 S.δ0 a _ h2 S.mul_vec_projection hζ ha q).1
  have hna : n746359 S.wei_121 a ≠ 0 := valuation_factor_ne_zero _ a ha.ne
  have affine_lie_embedding_of_ne_zero : ∀ q', e721402 S.wei_121 (exi_103 a (algebraMap K F z) q') < 1 →
      e721402 (S.w d) (exi_103 a (algebraMap K F z) q') < 1 := fun q' h =>
    lt_of_map_lt (by rw [level_eq_of_valuation_level_eq _ _ H, map_one]; simpa using strict_mono_on_l (valuation_tuple_satisfies_relation _ int_109 _) one_satisfies_condition h)
  have h_ne_zero_1026 : ¬ ∃ q', e721402 S.wei_121 (exi_103 a (algebraMap K F z) q') < 1 := by
    rintro ⟨q', h'⟩
    have e := small_oscillation_unique (S.w d) a _ hζ ha.eq (valuation_factor_ne_zero _ a ha.ne) q' q (affine_lie_embedding_of_ne_zero q' h') h_le_3797
    subst e; exact h_loc_1940 h'
  have hxd : valuation_parameter_1 D (S.w d) (S.δ d) a (algebraMap K F z) =
      distinguished_value_1 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q) :=
    (((h_le_3895 K F D (S.w d) (S.δ d) a _ h_loc_17252 (S.ap d) hζ ha) q).2 h_loc_13445).1
  have hx0 : valuation_parameter_1 D S.wei_121 S.δ0 a (algebraMap K F z) =
      max (f670928 D S.wei_121 a) (wei_130 D S.wei_121 S.δ0 a) ^ 4 := by
    unfold valuation_parameter_1; rw [dif_neg hlo_118, dif_neg h_ne_zero_1026]
  have h_loc_24414 : e721402 S.wei_121 (exi_116 (exi_103 a (algebraMap K F z) q)) = 1 := by
    by_contra hx
    have hx' : e721402 S.wei_121 (exi_103 a (algebraMap K F z) (q.1, !q.2)) < 1 := by
      rw [flip_sign_eq_swap_blocks]; exact lt_of_le_of_ne (valuation_ratio_le_one _ _) hx
    have e := small_oscillation_unique (S.w d) a _ hζ ha.eq (valuation_factor_ne_zero _ a ha.ne) _ q (affine_lie_embedding_of_ne_zero _ hx') h_le_3797
    have e2 := congrArg Prod.snd e
    simp at e2
  set c := exi_103 a (algebraMap K F z) q with h_arg_12545
  have h_loc_21936 : e721402 S.wei_121 (exi_116 c) = 1 := h_loc_24414
  have aev_102 : Com_101 D c := hs q
  have hnc : n746359 S.wei_121 c ≠ 0 := valuation_factor_ne_zero _ c aev_102.ne
  have h_ne_zero_427 : n746359 (S.w d) c ≠ 0 := valuation_factor_ne_zero _ c aev_102.ne
  have h_loc_7207 : e721402 S.wei_121 c = 1 := le_antisymm (valuation_ratio_le_one _ _) (not_lt.mp h_loc_1940)
  have h_mem_1540 : ¬ (o097893 S.wei_121 c < 1 ∧ o153732 D S.wei_121 c < f670928 D S.wei_121 c ∧ wei_130 D S.wei_121 S.δ0 c < f670928 D S.wei_121 c) := by
    rintro ⟨r1, r2, add_le_mul_add_div⟩
    apply hlo_118
    refine ⟨q, ?_⟩
    unfold measure_regular_on; rw [if_neg h_loc_1940]; exact ⟨h_loc_21936, r1, r2, add_le_mul_add_div⟩
  have h_loc_21051 : exi_136 D (S.w d) (S.δ d) c 2 < e721402 (S.w d) c * f670928 D (S.w d) c := by
    have := h_loc_13445; unfold measure_regular_on at this; rw [if_pos h_le_3797] at this; exact this.2
  have nor_101 : S.wei_121 (c 2) = n746359 S.wei_121 c := by
    have hd : S.w d (c 2) = n746359 (S.w d) c := by
      have hlt := h_le_3797
      unfold e721402 at hlt
      rw [div_lt_one₀ (zero_lt_iff.mpr h_ne_zero_427), max_lt_iff] at hlt
      by_contra eva_108
      exact prime_power_modulus_comparison (S.w d) c aev_102.eq h_ne_zero_427 0 1 2 (by decide) (by decide) (by decide) hlt.1 hlt.2
        (lt_of_le_of_ne (truncated_coefficient_le _ c 2) eva_108)
    apply log_injective_of_le (int_109 _) (quadruple_value_closed _ int_109 c) (truncated_coefficient_le _ c 2)
    rw [← H, hd]; exact quadruple_value_projection_congr _ _ H c
  have h_loc_20526 : ∀ w : Valuation F Γ, f670928 D w c = f670928 D w a := fun w =>
    invariant_twist w a _ hζ hD q
  have h_loc_9582 := valuation_eight_lt_one S.wei_121 h2
  have h_lt_666 : 0 < f670928 D S.wei_121 c := zero_lt_iff.mpr (derivative_pairing_ne_zero _ c aev_102)
  have h_loc_18716 : S.wei_121 8 * max (e721402 S.wei_121 c * f670928 D S.wei_121 c) (exists_factorial_unit_bound D S.wei_121 c) < f670928 D S.wei_121 c := by
    refine lt_of_le_of_lt (mul_le_mul_right (max_le
      (mul_le_of_le_one_left zero_le (valuation_ratio_le_one _ _))
      (le_trans (height_le_pair_max _ c) (minor_bound_le_derivative_bound _ c))) _) (mul_lt_of_lt_one_left h_lt_666 h_loc_9582)
  have hmn : ∀ x, x ≤ exi_136 D S.wei_121 S.δ0 c 2 → f670928 D S.wei_121 c ≤ x → x ≤ exi_136 D S.wei_121 (S.δ d) c 2 := by
    intro x hx hex
    have e := balancing_derivation_bound S.wei_121 (S.δ d) S.δ0 (-φ) hc' c hnc
    rcases le_max_iff.mp (le_trans hx e) with h | h
    · exact h
    · exact absurd (lt_of_le_of_lt (le_trans hex h) h_loc_18716) (lt_irrefl _)
  have h_le_5073 : L (exi_136 D S.wei_121 (S.δ d) c 2) ≤ L (f670928 D S.wei_121 c) := by
    rw [← balancing_value_invariant S.wei_121 (S.w d) H, ← quadruple_value_congr S.wei_121 (S.w d) H]
    exact monotone_on_unit_interval (le_trans h_loc_21051.le (mul_le_of_le_one_left zero_le (valuation_ratio_le_one _ _)))
  have h_mem_999 : wei_130 D S.wei_121 S.δ0 c ≤ f670928 D S.wei_121 c := by
    by_contra hlt
    push_neg at hlt
    have hm := dyadic_generic_fiber_estimate lattice_period_condition_holds S.wei_121 S.δ0 h2 S.mul_vec_projection c aev_102 nor_101 (Or.inl hlt)
    have h1 := hmn _ hm hlt.le
    have h3 : L (f670928 D S.wei_121 c) < L (exi_136 D S.wei_121 (S.δ d) c 2) :=
      strict_mono_on_l (transform_satisfies_condition _ int_109 c) (balanced_satisfies_constraint _ int_109 _ c 2) (lt_of_lt_of_le hlt h1)
    exact absurd h_le_5073 (not_le.mpr h3)
  have h_loc_2793 : wei_130 D S.wei_121 S.δ0 a ≤ f670928 D S.wei_121 a := by
    have := reindexed_minor_estimate S.wei_121 S.δ0 h2 S.mul_vec_projection a _ hζ hD hna q
    refine le_trans this (max_le ?_ le_rfl)
    rw [← h_loc_20526 S.wei_121]; exact h_mem_999
  have h_le_5839 : o097893 S.wei_121 c ≤ 1 := normalized_gap_le_one _ c hnc
  have h_ne_zero_1225 : o097893 S.wei_121 c ≠ 0 := by
    unfold o097893 loc_100
    exact div_ne_zero ((Valuation.ne_zero_iff _).mpr (sub_ne_zero.mpr aev_102.off.1))
      (pow_ne_zero _ hnc)
  have h4 : S.wei_121 4 ≤ 1 := by
    have finite_prime_condition_of_max_valuation_diff : (4 : F) = 2 * 2 := by norm_num
    rw [finite_prime_condition_of_max_valuation_diff, map_mul]; exact mul_le_one' h2.le h2.le
  have h_loc_17620 : p531163 D S.wei_121 c ≤ f670928 D S.wei_121 c ^ 4 := by
    unfold p531163
    rw [h_loc_7207, one_pow, one_pow, one_mul, mul_one,
      div_le_iff₀ (lt_of_lt_of_le (zero_lt_iff.mpr h_ne_zero_1225) (le_max_left _ _))]
    calc f670928 D S.wei_121 c ^ 4 * o097893 S.wei_121 c ^ 2 ≤ f670928 D S.wei_121 c ^ 4 * o097893 S.wei_121 c :=
          mul_le_mul_right (by rw [sq]; exact mul_le_of_le_one_left zero_le h_le_5839) _
      _ ≤ f670928 D S.wei_121 c ^ 4 * max (o097893 S.wei_121 c) (S.wei_121 4) := mul_le_mul_right (le_max_left _ _) _
  have hT : L (valuation_parameter_1 D S.wei_121 S.δ0 a (algebraMap K F z)) = L (f670928 D S.wei_121 c ^ 4) := by
    rw [hx0, max_eq_left h_loc_2793, h_loc_20526]
  apply first_coordinate_eq
  rw [hxd, hT]
  have coordinate_height_bound_one : L ((o153732 D (S.w d) c * f670928 D (S.w d) c) ^ 2) ≤ L (distinguished_value_1 D (S.w d) (S.δ d) c) :=
    monotone_on_unit_interval (le_trans (le_max_left _ _) (le_max_left _ _))
  have hz2 : L (p531163 D (S.w d) c) ≤ L (distinguished_value_1 D (S.w d) (S.δ d) c) :=
    monotone_on_unit_interval (le_trans (le_max_right _ _) (le_max_left _ _))
  have exponential_coordinates : L (f670928 D S.wei_121 c ^ 4) = L (f670928 D (S.w d) c ^ 4) := by
    rw [map_pow, map_pow, quadruple_value_congr S.wei_121 (S.w d) H]
  apply le_antisymm
  · have e1 : L ((o153732 D (S.w d) c * f670928 D (S.w d) c) ^ 2) ≤ L (f670928 D S.wei_121 c ^ 4) := by
      rw [exponential_coordinates]; apply monotone_on_unit_interval
      calc (o153732 D (S.w d) c * f670928 D (S.w d) c) ^ 2 ≤ (f670928 D (S.w d) c * f670928 D (S.w d) c) ^ 2 :=
            pow_le_pow_left₀ zero_le (mul_le_mul_left (minor_bound_le_derivative_bound _ c) _) 2
        _ = f670928 D (S.w d) c ^ 4 := by rw [← sq, ← pow_mul]
    have e2 : L (p531163 D (S.w d) c) ≤ L (f670928 D S.wei_121 c ^ 4) := by
      rw [differential_value_projection_congr S.wei_121 (S.w d) H]; exact monotone_on_unit_interval h_loc_17620
    have spe_100 : L ((e721402 (S.w d) c * f670928 D (S.w d) c) ^ 4) ≤ L (f670928 D S.wei_121 c ^ 4) := by
      rw [exponential_coordinates]; apply monotone_on_unit_interval
      exact pow_le_pow_left₀ zero_le (mul_le_of_le_one_left zero_le (valuation_ratio_le_one _ _)) 4
    unfold distinguished_value_1
    rw [map_max_1, map_max_1]
    refine max_le (max_le e1 e2) ?_
    split_ifs with h_loc_4244
    · have hb := hB (S.w d) (S.δ d) c h_loc_17252 (S.ap d) aev_102 h_loc_13445 h_le_3797 h_loc_4244
      refine le_trans (monotone_on_unit_interval hb) ?_
      rw [map_max_1, map_max_1]; exact max_le (max_le e1 e2) spe_100
    · rw [map_zero]; exact zero_le
  · by_cases hnb : o097893 S.wei_121 c < 1
    · by_cases hnn : o153732 D S.wei_121 c < f670928 D S.wei_121 c
      · have hj : f670928 D S.wei_121 c ≤ wei_130 D S.wei_121 S.δ0 c := by
          by_contra h; exact h_mem_1540 ⟨hnb, hnn, not_le.mp h⟩
        have h_loc_21485 : wei_130 D S.wei_121 S.δ0 c = f670928 D S.wei_121 c := le_antisymm h_mem_999 hj
        have hm := dyadic_generic_fiber_estimate lattice_period_condition_holds S.wei_121 S.δ0 h2 S.mul_vec_projection c aev_102 nor_101 (Or.inr ⟨hnb, hj⟩)
        have h_loc_21093 : exi_136 D S.wei_121 S.δ0 c 2 = f670928 D S.wei_121 c :=
          le_antisymm (le_trans (balancing_value_le_evaluation _ _ c 2) h_mem_999) (le_trans hj hm)
        have hle_126 := h_loc_9909 K F D S a z d q hz ha lattice_period_condition_holds h_le_3895 hlo_118 h_loc_13445 h_loc_7207 h_loc_21936 h_le_3797 hnb hnn h_loc_21093 h_loc_21485
        have h_loc_4244 : o097893 (S.w d) c < e721402 (S.w d) c ^ 8 := lt_of_map_lt (by
          rw [tuple_log_value_congr S.wei_121 (S.w d) H, map_pow, level_eq_of_valuation_level_eq S.wei_121 (S.w d) H, h_loc_7207, map_one, one_pow]
          simpa using strict_mono_on_l (normalized_tuple_condition _ int_109 c) one_satisfies_condition hnb)
        refine le_trans hle_126 (monotone_on_unit_interval ?_)
        unfold distinguished_value_1; rw [if_pos h_loc_4244]; exact le_max_right _ _
      · have h_le_2298 : o153732 D S.wei_121 c = f670928 D S.wei_121 c :=
          le_antisymm (minor_bound_le_derivative_bound _ c) (not_lt.mp hnn)
        refine le_trans (le_of_eq ?_) coordinate_height_bound_one
        rw [map_pow, map_pow, map_mul, matrix_weight_congr_1 S.wei_121 (S.w d) H, quadruple_value_congr S.wei_121 (S.w d) H, h_le_2298, ← sq,
          ← pow_mul]
    · have h_loc_18039 : o097893 S.wei_121 c = 1 := le_antisymm h_le_5839 (not_lt.mp hnb)
      have hp : p531163 D S.wei_121 c = f670928 D S.wei_121 c ^ 4 := by
        unfold p531163; rw [h_loc_7207, h_loc_18039]; simp [max_eq_left h4]
      refine le_trans (le_of_eq ?_) hz2
      rw [differential_value_projection_congr S.wei_121 (S.w d) H, hp]

namespace ValuationTower

theorem both_eq_max_of_eighth_power_close {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hm : max (w x) (w y) = N) (hb : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  have hx : w x ≤ N := hm ▸ le_max_left _ _
  have hy : w y ≤ N := hm ▸ le_max_right _ _
  rcases lt_or_eq_of_le hx with hx' | hx'
  · exfalso
    have h_le_2894 : w y = N := by
      rcases max_choice (w x) (w y) with h | h
      · rw [h] at hm; exact absurd hm hx'.ne
      · rw [h] at hm; exact hm
    have hlt : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow, h_le_2894]; exact pow_lt_pow_left₀ hx' zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ hlt, map_pow, h_le_2894] at hb
    exact lt_irrefl _ hb
  · refine ⟨hx', ?_⟩
    rcases lt_or_eq_of_le hy with hy' | hy'
    · exfalso
      have hlt : w (y ^ 8) < w (x ^ 8) := by
        rw [map_pow, map_pow, hx']; exact pow_lt_pow_left₀ hy' zero_le (by norm_num)
      rw [Valuation.map_sub_eq_of_lt_left _ hlt, map_pow, hx'] at hb
      exact lt_irrefl _ hb
    · exact hy'

theorem coordinate_max_dyadic_transform {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    n746359 w (exi_116 c) = n746359 w c := by
  unfold n746359
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp only [exi_116] <;>
      exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ _)
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i
    · exact Finset.le_sup (f := fun i => w (exi_116 c i)) (Finset.mem_univ 2)
    · exact Finset.le_sup (f := fun i => w (exi_116 c i)) (Finset.mem_univ 3)
    · exact Finset.le_sup (f := fun i => w (exi_116 c i)) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => w (exi_116 c i)) (Finset.mem_univ 1)

theorem equal_values_of_small_gap {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hn : n746359 w c ≠ 0)
    (hem : e721402 w c = 1) (h_loc_21936 : e721402 w (exi_116 c) = 1) (hnb : o097893 w c < 1) :
    ∀ i, w (c i) = n746359 w c := by
  have hp := both_eq_max_of_eighth_power_close w (c 0) (c 1) (n746359 w c) ((div_eq_one_iff_eq hn).1 hem)
    ((div_lt_one₀ (pow_pos (zero_lt_iff.2 hn) 8)).1 hnb)
  have h_le_8669 : max (w (c 2)) (w (c 3)) = n746359 w c := by
    have h := (div_eq_one_iff_eq (by rwa [coordinate_max_dyadic_transform])).1 h_loc_21936
    rw [coordinate_max_dyadic_transform] at h
    simpa [exi_116] using h
  have hb2 : w (c 2 ^ 8 - c 3 ^ 8) < n746359 w c ^ 8 := by
    have h_loc_9582 : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * heq
    rw [h_loc_9582]; exact (div_lt_one₀ (pow_pos (zero_lt_iff.2 hn) 8)).1 hnb
  have hq := both_eq_max_of_eighth_power_close w (c 2) (c 3) (n746359 w c) h_le_8669 hb2
  intro i
  fin_cases i
  exacts [hp.1, hp.2, hq.1, hq.2]

theorem wronskian_three_term_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (i j k : Fin 4) :
    c k * exi_101 D c i j = c j * exi_101 D c i k + c i * exi_101 D c k j := by
  unfold exi_101; ring

theorem wronskian_bound_transitive {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (szp_100 : ∀ i, w (c i) = n746359 w c)
    (hn : n746359 w c ≠ 0) (M : Γ) (i j k : Fin 4) (h1 : w (exi_101 D c i k) < M)
    (h2 : w (exi_101 D c k j) < M) : w (exi_101 D c i j) < M := by
  have h0 : (0 : Γ) < n746359 w c := zero_lt_iff.mpr hn
  have h := congrArg w (wronskian_three_term_identity D c i j k)
  rw [map_mul, szp_100] at h
  have hle := Valuation.map_add w (c j * exi_101 D c i k) (c i * exi_101 D c k j)
  rw [← h, map_mul, map_mul, szp_100, szp_100, ← mul_max] at hle
  have hlt : n746359 w c * max (w (exi_101 D c i k)) (w (exi_101 D c k j)) < n746359 w c * M :=
    (mul_lt_mul_iff_right₀ h0).mpr (max_lt h1 h2)
  exact (mul_lt_mul_iff_right₀ h0).mp (lt_of_le_of_lt hle hlt)

theorem lambda_bound_of_strict_gap {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (eva_108 : ∀ i, c i ≠ 0) (szp_100 : ∀ i, w (c i) = n746359 w c)
    (hnn : o153732 D w c < f670928 D w c) :
    w (lam D c) = f670928 D w c := by
  have hn : n746359 w c ≠ 0 := by
    intro h
    have h0 := szp_100 0
    rw [h, Valuation.zero_iff] at h0
    exact eva_108 0 h0
  set M := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2) with hM
  have hle : ∀ i j, w (exi_101 D c i j) ≤ M := fun i j =>
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hep : f670928 D w c = M / n746359 w c ^ 2 := rfl
  have hnn' : o153732 D w c = max (w (exi_101 D c 0 1)) (w (exi_101 D c 2 3)) / n746359 w c ^ 2 := rfl
  have hmax : max (w (exi_101 D c 0 1)) (w (exi_101 D c 2 3)) < M := by
    by_contra h
    rw [not_lt] at h
    have h' : f670928 D w c ≤ o153732 D w c := by
      rw [hep, hnn', div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_left h _
    exact absurd hnn (not_lt.mpr h')
  have hei_103 : w (exi_101 D c 0 1) < M := lt_of_le_of_lt (le_max_left _ _) hmax
  have h23 : w (exi_101 D c 2 3) < M := lt_of_le_of_lt (le_max_right _ _) hmax
  have h31 : w (exi_101 D c 3 1) = M := by
    refine le_antisymm (hle 3 1) ?_
    by_contra h
    rw [not_le] at h
    have first_period_eq : (0 : Γ) < M := lt_of_le_of_lt zero_le hei_103
    have hsym : ∀ i j, w (exi_101 D c i j) < M → w (exi_101 D c j i) < M := by
      intro i j hij
      have e : exi_101 D c j i = - exi_101 D c i j := by unfold exi_101; ring
      rwa [e, Valuation.map_neg]
    have hdiag : ∀ i, w (exi_101 D c i i) < M := by
      intro i
      have e : exi_101 D c i i = 0 := by unfold exi_101; ring
      rw [e, map_zero]
      exact first_period_eq
    have exi_200 := wronskian_bound_transitive D w c szp_100 hn M
    have h13 := hsym _ _ h
    have h_loc_5483 := exi_200 0 3 1 hei_103 h13
    have h21 := exi_200 2 1 3 h23 h
    have h_ne_143 := exi_200 0 2 3 h_loc_5483 (hsym _ _ h23)
    have hlo_156 := hsym _ _ hei_103
    have h32 := hsym _ _ h23
    have h_le_6153 := hsym _ _ h_loc_5483
    have h12 := hsym _ _ h21
    have h_le_6587 := hsym _ _ h_ne_143
    have h_loc_18716 : ∀ q : Fin 4 × Fin 4, w (exi_101 D c q.1 q.2) < M := by
      rintro ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> first | exact hdiag _ | assumption
    have hlt : M < M := (Finset.sup_lt_iff (s := (Finset.univ : Finset (Fin 4 × Fin 4)))
      (lt_of_le_of_lt bot_le first_period_eq)).mpr (fun q _ => h_loc_18716 q)
    exact lt_irrefl _ hlt
  unfold lam
  rw [map_div₀, map_mul, szp_100, szp_100, h31, hep, sq]

theorem minor_symbol_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (eva_108 : ∀ i, c i ≠ 0) :
    m768693 D δ c 2 + 4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3) =
      -4 * (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) * exi_101 D c 3 1 +
        4 * ((δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / c 1) * c 3 *
          exi_101 D c 1 0 := by
  have h0 := eva_108 0
  have h1 := eva_108 1
  have h3 := eva_108 3
  have s0 : (2 : Fin 4).succAbove 0 = 0 := by decide
  have s1 : (2 : Fin 4).succAbove 1 = 1 := by decide
  have s2 : (2 : Fin 4).succAbove 2 = 3 := by decide
  unfold m768693 row_100 symbol exi_101
  rw [Matrix.det_fin_three, Derivation.leibniz_div, Derivation.leibniz_div]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_fin_one, Function.comp_apply, smul_eq_mul, s0, s1, s2, Matrix.vecHead,
    Matrix.vecTail, Fin.succ_zero_eq_one]
  field_simp
  ring

theorem minor_symbol_error_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ) (c : Fin 4 → F) (eva_108 : ∀ i, c i ≠ 0) :
    w (m768693 D δ c 2 + 4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3)) ≤
      w 8 * f670928 D w c * n746359 w c ^ 3 := by
  have hN : n746359 w c ≠ 0 := valuation_factor_ne_zero w c eva_108
  have hm : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
    intro g h
    have := hap.mul g h
    simpa only [Nat.cast_ofNat] using this
  have number_field_polynomial_4 : w (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) ≤ w 2 * w (c 0) := by
    have := hm (c 0 / c 1) (c 1)
    rwa [← map_mul, div_mul_cancel₀ _ (eva_108 1)] at this
  have double_block_equiv_1 : w ((δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / c 1) ≤ w 2 := by
    have := hm (c 1 / c 3) (c 3)
    rw [← map_mul, div_mul_cancel₀ _ (eva_108 3)] at this
    rw [div_eq_mul_inv, map_mul]
    calc _ ≤ w 2 * w (c 1) * w (c 1)⁻¹ := mul_le_mul' this le_rfl
      _ = w 2 := by rw [mul_assoc, ← map_mul, mul_inv_cancel₀ (eva_108 1), map_one, mul_one]
  have h_loc_9582 : w 8 = w 4 * w 2 := by rw [← map_mul]; norm_num
  have hn3 : n746359 w c ^ 3 = n746359 w c ^ 2 * n746359 w c := pow_succ _ _
  have hc : ∀ i, w (c i) ≤ n746359 w c := truncated_coefficient_le w c
  have hp : ∀ i j, w (exi_101 D c i j) ≤ f670928 D w c * n746359 w c ^ 2 := valuation_entry_le_factor_mul_norm_sq w c hN
  rw [minor_symbol_identity D δ c eva_108]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · rw [map_mul, map_mul, Valuation.map_neg]
    calc _ ≤ w 4 * (w 2 * n746359 w c) * (f670928 D w c * n746359 w c ^ 2) :=
          mul_le_mul' (mul_le_mul' le_rfl (le_trans number_field_polynomial_4 (mul_le_mul' le_rfl (hc 0)))) (hp 3 1)
      _ = w 8 * f670928 D w c * n746359 w c ^ 3 := by rw [h_loc_9582, hn3]; ac_rfl
  · rw [map_mul, map_mul, map_mul]
    calc _ ≤ w 4 * w 2 * n746359 w c * (f670928 D w c * n746359 w c ^ 2) :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl double_block_equiv_1) (hc 3)) (hp 1 0)
      _ = w 8 * f670928 D w c * n746359 w c ^ 3 := by rw [h_loc_9582, hn3]; ac_rfl

theorem normalized_gap_factorization_1 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (hs : Com_101 D c) :
    lam D c = D (c 1 / c 3) / (c 1 / c 3) ∧
    loc_100 c / c 3 ^ 8 = (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1) ∧
    valuation_center_1 D δ c = c 3 ^ 4 / (2 * c 1 ^ 4) * lam D c *
      (lam D c * δ (loc_100 c / c 3 ^ 8) - δ (c 1 / c 3) / (c 1 / c 3) * D (loc_100 c / c 3 ^ 8)) := by
  have eva_108 := hs.ne
  have h1 := eva_108 1
  have h3 := eva_108 3
  have hb : loc_100 c ≠ 0 := by unfold loc_100; exact sub_ne_zero.mpr hs.off.1
  have hl : lam D c = D (c 1 / c 3) / (c 1 / c 3) := by
    unfold lam exi_101
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  refine ⟨hl, ?_, ?_⟩
  · unfold loc_100
    field_simp
  · have hG : loc_100 c / c 3 ^ 8 ≠ 0 := div_ne_zero hb (pow_ne_zero 8 h3)
    have hh : c 1 / c 3 ≠ 0 := div_ne_zero h1 h3
    unfold valuation_center_1 symbol
    rw [hl]
    generalize hX : δ (loc_100 c / c 3 ^ 8) = X
    generalize hY : δ (c 1 / c 3) = Y
    generalize hP : D (c 1 / c 3) = P
    generalize hQ : D (loc_100 c / c 3 ^ 8) = Q
    have hbe : loc_100 c = c 3 ^ 8 * (loc_100 c / c 3 ^ 8) := by field_simp
    generalize hg : loc_100 c / c 3 ^ 8 = G at hG hbe
    rw [hbe]
    generalize hh' : c 1 / c 3 = h at hh
    have hc1 : c 1 = h * c 3 := by rw [← hh']; field_simp
    rw [hc1]
    rcases eq_or_ne (2 : F) 0 with h2 | h2
    · simp [h2]
    · field_simp

theorem power_rule_error_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : WeightedFiberEstimate 2 w δ) (h : F) (n : ℕ) :
    w (δ (h ^ (n + 1)) - ((n : F) + 1) * h ^ n * δ h) ≤ w 2 * w h ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := hap.mul h (h ^ (n + 1))
    have h2 : ((2 : ℕ) : F) = 2 := by norm_num
    rw [h2] at hm
    have key : δ (h ^ (n + 1 + 1)) - ((↑(n + 1) : F) + 1) * h ^ (n + 1) * δ h =
        (δ (h * h ^ (n + 1)) - h * δ (h ^ (n + 1)) - h ^ (n + 1) * δ h) +
          h * (δ (h ^ (n + 1)) - ((n : F) + 1) * h ^ n * δ h) := by
      rw [show h * h ^ (n + 1) = h ^ (n + 1 + 1) by ring]
      push_cast
      ring
    rw [key]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · refine le_trans hm (le_of_eq ?_)
      rw [map_pow, pow_succ' (w h) (n + 1)]
    · rw [map_mul]
      calc w h * w (δ (h ^ (n + 1)) - ((n : F) + 1) * h ^ n * δ h)
          ≤ w h * (w 2 * w h ^ (n + 1)) := mul_le_mul_right ih _
        _ = w 2 * w h ^ (n + 1 + 1) := by rw [pow_succ' (w h) (n + 1), mul_left_comm]

theorem scaled_symbol_error_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ) (h G : F) :
    w (D h / h * δ (h ^ 8 * G) - δ h / h * D (h ^ 8 * G) -
      h ^ 8 * (D h / h * δ G - δ h / h * D G)) ≤ w 2 * (w (D h / h) * (w h ^ 8 * w G)) := by
  by_cases hh : h = 0
  · subst hh
    simp
  have h2 : ((2 : ℕ) : F) = 2 := by norm_num
  have hm := hap.mul (h ^ 8) G
  rw [h2, map_pow] at hm
  have hp := power_rule_error_bound w δ hap h 7
  norm_num at hp
  have key : D h / h * δ (h ^ 8 * G) - δ h / h * D (h ^ 8 * G) -
      h ^ 8 * (D h / h * δ G - δ h / h * D G) =
      D h / h * ((δ (h ^ 8 * G) - h ^ 8 * δ G - G * δ (h ^ 8)) +
        G * (δ (h ^ 8) - 8 * h ^ 7 * δ h)) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    field_simp
    push_cast
    ring
  have hb : w ((δ (h ^ 8 * G) - h ^ 8 * δ G - G * δ (h ^ 8)) +
      G * (δ (h ^ 8) - 8 * h ^ 7 * δ h)) ≤ w 2 * (w h ^ 8 * w G) := by
    refine le_trans (Valuation.map_add _ _ _) (max_le hm ?_)
    rw [map_mul]
    calc w G * w (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ w G * (w 2 * w h ^ 8) :=
          mul_le_mul_right hp _
      _ = w 2 * (w h ^ 8 * w G) := by rw [mul_left_comm, mul_comm (w G)]
  rw [key, map_mul]
  calc w (D h / h) * w ((δ (h ^ 8 * G) - h ^ 8 * δ G - G * δ (h ^ 8)) +
        G * (δ (h ^ 8) - 8 * h ^ 7 * δ h))
      ≤ w (D h / h) * (w 2 * (w h ^ 8 * w G)) := mul_le_mul_right hb _
    _ = w 2 * (w (D h / h) * (w h ^ 8 * w G)) := mul_left_comm _ _ _

theorem quotient_symbol_estimate {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (lattice_period_condition_holds : Bou_100) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : WeightedFiberEstimate 2 w δ) (A h : F) (hA : A ≠ 0) (hh : h ≠ 0) (hA1 : w (A - 1) < 1) :
    w (D h / h * δ (A ^ 8 - 1) - δ h / h * D (A ^ 8 - 1) - 8 * A ^ 8 * symbol D δ A h) ≤
      w 2 * w (D h / h) *
        max (w (A ^ 4 - 1)) (max (w (2 * (A ^ 2 - 1))) (max (w 4) (w (A ^ 8 - 1)))) := by
  have h_loc_7101 : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat, map_zero] at this
  have hDA : D (A ^ 8 - 1) = 8 * A ^ 7 * D A := by
    rw [map_sub, Derivation.map_one_eq_zero, Derivation.leibniz_pow]
    simp [nsmul_eq_mul, smul_eq_mul]
    ring
  set r := δ (A ^ 8 - 1) / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1) with h_arg_1849
  have key : D h / h * δ (A ^ 8 - 1) - δ h / h * D (A ^ 8 - 1) - 8 * A ^ 8 * symbol D δ A h =
      D h / h * 2 * ((A ^ 4 - 1) + r) := by
    rw [hDA, h_arg_1849]
    unfold symbol
    field_simp
    ring
  have hr := (lattice_period_condition_holds K F w δ h2 hap).2 A hA1
  rw [key, map_mul, map_mul]
  calc w (D h / h) * w 2 * w ((A ^ 4 - 1) + r)
      ≤ w (D h / h) * w 2 * max (w (A ^ 4 - 1)) (w r) :=
        mul_le_mul_right (Valuation.map_add _ _ _) _
    _ ≤ w (D h / h) * w 2 *
        max (w (A ^ 4 - 1)) (max (w (2 * (A ^ 2 - 1))) (max (w 4) (w (A ^ 8 - 1)))) :=
        mul_le_mul_right (max_le_max le_rfl hr) _
    _ = _ := by rw [mul_comm (w (D h / h)) (w 2)]

theorem eighth_power_gap_bounds {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (A : F)
    (hA : w (A ^ 8 - 1) < 1) :
    w (A - 1) < 1 ∧
      max (w (A ^ 4 - 1)) (max (w (2 * (A ^ 2 - 1))) (max (w 4) (w (A ^ 8 - 1)))) < 1 := by
  have hmul : ∀ a b : Γ, a < 1 → b < 1 → a * b < 1 := fun a b ha hb =>
    lt_of_le_of_lt (mul_le_of_le_one_right' hb.le) ha
  have log_height_add_le_of_finrank_le : ∀ x : F, w 2 < w x → w (x + 2) = w x := fun x hx =>
    Valuation.map_add_eq_of_lt_left w hx
  have e2 : ∀ B : F, B ^ 2 - 1 = (B - 1) * ((B - 1) + 2) := fun B => by ring
  have h1 : w (A - 1) < 1 := by
    by_contra has_independent_restrictions
    rw [not_lt] at has_independent_restrictions
    have step : ∀ B : F, 1 ≤ w (B - 1) → w (B ^ 2 - 1) = w (B - 1) ^ 2 := fun B hB => by
      rw [e2, map_mul, log_height_add_le_of_finrank_le _ (lt_of_lt_of_le h2 hB), sq]
    have up : ∀ B : F, 1 ≤ w (B - 1) → 1 ≤ w (B ^ 2 - 1) := fun B hB => by
      rw [step B hB]; exact one_le_pow_of_one_le' hB 2
    have h2' := up A has_independent_restrictions
    have h4 := up (A ^ 2) h2'
    have h_loc_9582 := up (A ^ 4) (by rw [← pow_mul] at h4; exact h4)
    rw [← pow_mul] at h_loc_9582
    exact absurd hA (not_lt.mpr h_loc_9582)
  have hq : w (A ^ 2 - 1) < 1 := by
    rw [e2, map_mul]; exact hmul _ _ h1 (Valuation.map_add_lt w h1 h2)
  have hr : w (A ^ 2 + 1) < 1 := by
    have e : A ^ 2 + 1 = (A ^ 2 - 1) + 2 := by ring
    rw [e]; exact Valuation.map_add_lt w hq h2
  have hs : w (A ^ 4 - 1) < 1 := by
    have e : A ^ 4 - 1 = (A ^ 2 - 1) * (A ^ 2 + 1) := by ring
    rw [e, map_mul]; exact hmul _ _ hq hr
  have ht : w (2 * (A ^ 2 - 1)) < 1 := by rw [map_mul]; exact hmul _ _ h2 hq
  have hf : w (4 : F) < 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]; exact hmul _ _ h2 h2
  exact ⟨h1, max_lt hs (max_lt ht (max_lt hf hA))⟩

theorem normalized_gap_error_estimate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ δ' : F → F) (φ : F) (c : Fin 4 → F) :
    valuation_center_1 D δ' c - valuation_center_1 D δ c = loc_100 c * lam D c *
      ((δ' (loc_100 c / c 3 ^ 8) - δ (loc_100 c / c 3 ^ 8) - φ * D (loc_100 c / c 3 ^ 8)) * D (c 1 / c 3) -
        (δ' (c 1 / c 3) - δ (c 1 / c 3) - φ * D (c 1 / c 3)) * D (loc_100 c / c 3 ^ 8)) /
      (loc_100 c / c 3 ^ 8 * (c 1 / c 3) * 2 * c 1 ^ 4 * c 3 ^ 4) := by
  unfold valuation_center_1 symbol
  ring

theorem ratio_derivative_eq_wronskian_div_sq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (eva_108 : ∀ i, c i ≠ 0) :
    D (c 1 / c 3) = exi_101 D c 3 1 / c 3 ^ 2 := by
  have h3 := eva_108 3
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul, exi_101]
  field_simp

theorem normalized_gap_derivative_formula {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (eva_108 : ∀ i, c i ≠ 0) :
    D (loc_100 c / c 3 ^ 8) = 8 * (c 0 ^ 7 * exi_101 D c 3 0 - c 1 ^ 7 * exi_101 D c 3 1) / c 3 ^ 9 := by
  have h3 := eva_108 3
  rw [Derivation.leibniz_div]
  simp only [loc_100, map_sub, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, exi_101]
  field_simp
  ring

theorem fiber_ratio_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (h2 : w 2 < 1)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (c : Fin 4 → F) (hs : Com_101 D c)
    (szp_100 : ∀ i, w (c i) = n746359 w c) (hnb : o097893 w c < 1) :
    w (valuation_center_1 D δ' c - valuation_center_1 D δ c) < f670928 D w c ^ 2 := by
  have eva_108 := hs.ne
  have hN : n746359 w c ≠ 0 := valuation_factor_ne_zero w c eva_108
  have hN2 : 0 < n746359 w c ^ 2 := zero_lt_iff.mpr (pow_ne_zero 2 hN)
  have hT : f670928 D w c ≠ 0 := derivative_pairing_ne_zero w c hs
  have adj_101 : 0 < f670928 D w c ^ 2 := zero_lt_iff.mpr (pow_ne_zero 2 hT)
  have h_loc_9582 := valuation_eight_lt_one w h2
  rw [normalized_gap_error_estimate D δ δ' φ c]
  by_cases two : (2 : F) = 0
  · rw [two]
    simp only [mul_zero, zero_mul, div_zero, map_zero]
    exact adj_101
  have twm_100 : w 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two
  have hbe : loc_100 c ≠ 0 := sub_ne_zero.mpr hs.off.1
  have exists_compatible_valuation_family : w (c 1 / c 3) = 1 := by rw [map_div₀, szp_100, szp_100, div_self hN]
  have h_loc_1457 : w (loc_100 c) = o097893 w c * n746359 w c ^ 8 := by
    unfold o097893; rw [div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  have witt_polynomial_component : w (loc_100 c / c 3 ^ 8) = o097893 w c := by
    rw [map_div₀, map_pow, szp_100]; rfl
  have h_le_7636 : w (lam D c) ≤ f670928 D w c := by
    unfold lam
    rw [map_div₀, map_mul, szp_100, szp_100, ← sq, div_le_iff₀ hN2]
    exact valuation_entry_le_factor_mul_norm_sq w c hN 3 1
  have h_le_6430 : w (D (c 1 / c 3)) ≤ f670928 D w c := by
    rw [ratio_derivative_eq_wronskian_div_sq D c eva_108, map_div₀, map_pow, szp_100, div_le_iff₀ hN2]
    exact valuation_entry_le_factor_mul_norm_sq w c hN 3 1
  have h_le_4872 : w (D (loc_100 c / c 3 ^ 8)) ≤ w 8 * f670928 D w c := by
    rw [normalized_gap_derivative_formula D c eva_108, map_div₀, map_mul, map_pow, szp_100,
      div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 9 hN))]
    have hsub : w (c 0 ^ 7 * exi_101 D c 3 0 - c 1 ^ 7 * exi_101 D c 3 1) ≤ f670928 D w c * n746359 w c ^ 9 := by
      refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_) <;> rw [map_mul, map_pow, szp_100]
      · calc n746359 w c ^ 7 * w (exi_101 D c 3 0) ≤ n746359 w c ^ 7 * (f670928 D w c * n746359 w c ^ 2) :=
              mul_le_mul_right (valuation_entry_le_factor_mul_norm_sq w c hN 3 0) _
          _ = f670928 D w c * n746359 w c ^ 9 := by
              rw [show (9 : ℕ) = 7 + 2 from rfl, pow_add]; ac_rfl
      · calc n746359 w c ^ 7 * w (exi_101 D c 3 1) ≤ n746359 w c ^ 7 * (f670928 D w c * n746359 w c ^ 2) :=
              mul_le_mul_right (valuation_entry_le_factor_mul_norm_sq w c hN 3 1) _
          _ = f670928 D w c * n746359 w c ^ 9 := by
              rw [show (9 : ℕ) = 7 + 2 from rfl, pow_add]; ac_rfl
    calc w 8 * w (c 0 ^ 7 * exi_101 D c 3 0 - c 1 ^ 7 * exi_101 D c 3 1)
        ≤ w 8 * (f670928 D w c * n746359 w c ^ 9) := mul_le_mul_right hsub _
      _ = w 8 * f670928 D w c * n746359 w c ^ 9 := by ac_rfl
  have h_le_3039 : w (δ' (loc_100 c / c 3 ^ 8) - δ (loc_100 c / c 3 ^ 8) - φ * D (loc_100 c / c 3 ^ 8)) ≤
      w 2 * o097893 w c := by
    rw [← witt_polynomial_component]; exact hc _
  have h_le_6578 : w (δ' (c 1 / c 3) - δ (c 1 / c 3) - φ * D (c 1 / c 3)) ≤ w 2 := by
    simpa [exists_compatible_valuation_family] using hc (c 1 / c 3)
  have h_loc_11832 : w ((δ' (loc_100 c / c 3 ^ 8) - δ (loc_100 c / c 3 ^ 8) - φ * D (loc_100 c / c 3 ^ 8)) *
        D (c 1 / c 3) - (δ' (c 1 / c 3) - δ (c 1 / c 3) - φ * D (c 1 / c 3)) *
        D (loc_100 c / c 3 ^ 8)) ≤ w 2 * (max (o097893 w c) (w 8) * f670928 D w c) := by
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_) <;> rw [map_mul]
    · calc _ ≤ w 2 * o097893 w c * f670928 D w c := mul_le_mul' h_le_3039 h_le_6430
        _ ≤ w 2 * (max (o097893 w c) (w 8) * f670928 D w c) := by
          rw [mul_assoc]
          exact mul_le_mul_right (mul_le_mul_left (le_max_left _ _) _) _
    · calc _ ≤ w 2 * (w 8 * f670928 D w c) := mul_le_mul' h_le_6578 h_le_4872
        _ ≤ w 2 * (max (o097893 w c) (w 8) * f670928 D w c) :=
          mul_le_mul_right (mul_le_mul_left (le_max_right _ _) _) _
  have hden : w (loc_100 c / c 3 ^ 8 * (c 1 / c 3) * 2 * c 1 ^ 4 * c 3 ^ 4) =
      w 2 * (o097893 w c * n746359 w c ^ 8) := by
    simp only [map_mul, map_pow, witt_polynomial_component, exists_compatible_valuation_family, szp_100, mul_one]
    rw [show (8 : ℕ) = 4 + 4 from rfl, pow_add]; ac_rfl
  have first_period_eq : o097893 w c * n746359 w c ^ 8 ≠ 0 := by
    rw [← h_loc_1457]; exact (Valuation.ne_zero_iff _).mpr hbe
  have hpos : 0 < w 2 * (o097893 w c * n746359 w c ^ 8) := zero_lt_iff.mpr (mul_ne_zero twm_100 first_period_eq)
  rw [map_div₀, hden, map_mul, map_mul, h_loc_1457, div_lt_iff₀ hpos]
  have hm : max (o097893 w c) (w 8) * f670928 D w c ^ 2 < f670928 D w c ^ 2 :=
    mul_lt_of_lt_one_left adj_101 (max_lt hnb h_loc_9582)
  calc o097893 w c * n746359 w c ^ 8 * w (lam D c) * w _
      ≤ o097893 w c * n746359 w c ^ 8 * f670928 D w c * (w 2 * (max (o097893 w c) (w 8) * f670928 D w c)) :=
        mul_le_mul' (mul_le_mul_right h_le_7636 _) h_loc_11832
    _ = max (o097893 w c) (w 8) * f670928 D w c ^ 2 * (w 2 * (o097893 w c * n746359 w c ^ 8)) := by
        rw [sq]; ac_rfl
    _ < f670928 D w c ^ 2 * (w 2 * (o097893 w c * n746359 w c ^ 8)) := mul_lt_mul_of_pos_right hm hpos

theorem weighted_fiber_gap_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (lattice_period_condition_holds : Bou_100) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (c : Fin 4 → F) (hs : Com_101 D c)
    (szp_100 : ∀ i, w (c i) = n746359 w c) (hnb : o097893 w c < 1) (hnn : o153732 D w c < f670928 D w c)
    (hmn : exi_136 D w δ c 2 = f670928 D w c) :
    f670928 D w c ^ 2 ≤ w (valuation_center_1 D δ c) := by
  have eva_108 := hs.ne
  have hN : n746359 w c ≠ 0 := valuation_factor_ne_zero w c eva_108
  have adj_101 : 0 < f670928 D w c := zero_lt_iff.mpr (derivative_pairing_ne_zero w c hs)
  have lie_103 : 0 < n746359 w c := zero_lt_iff.mpr hN
  have two : (2 : F) ≠ 0 := by
    have h0 := (algebraMap K F).injective.ne (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat, map_zero] at h0
  have twm_100 : w 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two
  have wr : ∀ i j, w (c i / c j) = 1 := fun i j => by
    rw [map_div₀, szp_100, szp_100, div_self hN]
  obtain ⟨hl, hg, he⟩ := normalized_gap_factorization_1 D δ c hs
  have homogeneous_pred := lambda_bound_of_strict_gap D w c eva_108 szp_100 hnn
  have hA : c 0 / c 1 ≠ 0 := div_ne_zero (eva_108 0) (eva_108 1)
  have hh : c 1 / c 3 ≠ 0 := div_ne_zero (eva_108 1) (eva_108 3)
  have hmi : w (m768693 D δ c 2) = f670928 D w c * n746359 w c ^ 3 := by
    unfold exi_136 at hmn; exact (div_eq_iff (pow_ne_zero 3 hN)).mp hmn
  have hC := minor_symbol_error_bound D w δ hap c eva_108
  have h_loc_9582 := valuation_eight_lt_one w h2
  have hlt : w (m768693 D δ c 2 + 4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3)) <
      w (m768693 D δ c 2) := by
    refine lt_of_le_of_lt hC ?_
    rw [hmi, mul_assoc]
    exact mul_lt_of_lt_one_left (mul_pos adj_101 (pow_pos lie_103 3)) h_loc_9582
  have hX : w (4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3)) =
      f670928 D w c * n746359 w c ^ 3 := by
    have e : 4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3) =
        (m768693 D δ c 2 + 4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3)) -
          m768693 D δ c 2 := by ring
    rw [e, Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_left _ hlt, hmi]
  have hY : w (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) = f670928 D w c := by
    have e : 4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3) =
        (c 0 * c 1 * c 3) * (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) := by ring
    rw [e, map_mul, map_mul, map_mul, szp_100, szp_100, szp_100] at hX
    have spe_100 : n746359 w c * n746359 w c * n746359 w c = n746359 w c ^ 3 := by rw [pow_three, mul_assoc]
    rw [spe_100, mul_comm (f670928 D w c)] at hX
    exact mul_left_cancel₀ (pow_ne_zero 3 hN) hX
  have h_mem_1975 : w ((c 1 / c 3) ^ 4 * lam D c * (4 * (c 0 / c 1) ^ 8 *
      symbol D δ (c 0 / c 1) (c 1 / c 3))) = f670928 D w c ^ 2 := by
    have e : (c 1 / c 3) ^ 4 * lam D c * (4 * (c 0 / c 1) ^ 8 *
        symbol D δ (c 0 / c 1) (c 1 / c 3)) = (c 1 / c 3) ^ 4 * (c 0 / c 1) ^ 8 * lam D c *
        (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) := by ring
    rw [e, map_mul, map_mul, map_mul, map_pow, map_pow, hY, homogeneous_pred, wr, wr, one_pow, one_pow,
      one_mul, one_mul, sq]
  have h_loc_20418 : w ((c 0 / c 1) ^ 8 - 1) < 1 := by
    have e : (c 0 / c 1) ^ 8 - 1 = loc_100 c / c 1 ^ 8 := by
      unfold loc_100; field_simp [eva_108 1]
    rw [e, map_div₀, map_pow, szp_100]; unfold o097893 at hnb; exact hnb
  obtain ⟨hA1, hm⟩ := eighth_power_gap_bounds w h2 _ h_loc_20418
  have hE := scaled_symbol_error_bound D w δ hap (c 1 / c 3) ((c 0 / c 1) ^ 8 - 1)
  have hF := quotient_symbol_estimate D lattice_period_condition_holds w δ h2 hap (c 0 / c 1) (c 1 / c 3) hA hh hA1
  rw [← hl, homogeneous_pred, wr, one_pow, one_mul] at hE
  rw [← hl, homogeneous_pred] at hF
  have hP : c 3 ^ 4 / (2 * c 1 ^ 4) * (c 1 / c 3) ^ 8 * 8 = 4 * (c 1 / c 3) ^ 4 := by
    field_simp [eva_108 1, eva_108 3]; ring
  have key : valuation_center_1 D δ c - (c 1 / c 3) ^ 4 * lam D c * (4 * (c 0 / c 1) ^ 8 *
      symbol D δ (c 0 / c 1) (c 1 / c 3)) = c 3 ^ 4 / (2 * c 1 ^ 4) * lam D c *
      ((lam D c * δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) -
          δ (c 1 / c 3) / (c 1 / c 3) * D ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) -
          (c 1 / c 3) ^ 8 * (lam D c * δ ((c 0 / c 1) ^ 8 - 1) -
            δ (c 1 / c 3) / (c 1 / c 3) * D ((c 0 / c 1) ^ 8 - 1))) +
        (c 1 / c 3) ^ 8 * (lam D c * δ ((c 0 / c 1) ^ 8 - 1) -
            δ (c 1 / c 3) / (c 1 / c 3) * D ((c 0 / c 1) ^ 8 - 1) -
          8 * (c 0 / c 1) ^ 8 * symbol D δ (c 0 / c 1) (c 1 / c 3))) := by
    rw [he, hg]
    linear_combination (lam D c * (c 0 / c 1) ^ 8 * symbol D δ (c 0 / c 1) (c 1 / c 3)) * hP
  have hwP : w (c 3 ^ 4 / (2 * c 1 ^ 4)) * w 2 = 1 := by
    rw [map_div₀, map_mul, map_pow, map_pow, szp_100, szp_100, div_mul_eq_mul_div,
      mul_comm (n746359 w c ^ 4) (w 2), div_self (mul_ne_zero twm_100 (pow_ne_zero 4 hN))]
  have h_measurable_43 : w ((c 0 / c 1) ^ 8 - 1) ≤
      max (w ((c 0 / c 1) ^ 4 - 1)) (max (w (2 * ((c 0 / c 1) ^ 2 - 1)))
        (max (w 4) (w ((c 0 / c 1) ^ 8 - 1)))) :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hdiff : w (valuation_center_1 D δ c - (c 1 / c 3) ^ 4 * lam D c * (4 * (c 0 / c 1) ^ 8 *
      symbol D δ (c 0 / c 1) (c 1 / c 3))) < f670928 D w c ^ 2 := by
    rw [key, map_mul, map_mul, homogeneous_pred]
    refine lt_of_le_of_lt (mul_le_mul_right (Valuation.map_add_le w
      (le_trans hE (mul_le_mul_right (mul_le_mul_right h_measurable_43 _) _)) ?_) _) ?_
    · rw [Valuation.map_mul, map_pow, wr, one_pow, one_mul, ← mul_assoc]; exact hF
    have e : w (c 3 ^ 4 / (2 * c 1 ^ 4)) * f670928 D w c * (w 2 * (f670928 D w c *
        max (w ((c 0 / c 1) ^ 4 - 1)) (max (w (2 * ((c 0 / c 1) ^ 2 - 1)))
          (max (w 4) (w ((c 0 / c 1) ^ 8 - 1)))))) =
        (w (c 3 ^ 4 / (2 * c 1 ^ 4)) * w 2) * (f670928 D w c ^ 2 *
        max (w ((c 0 / c 1) ^ 4 - 1)) (max (w (2 * ((c 0 / c 1) ^ 2 - 1)))
          (max (w 4) (w ((c 0 / c 1) ^ 8 - 1))))) := by
      rw [sq (f670928 D w c)]; ac_rfl
    rw [e, hwP, one_mul]
    exact mul_lt_of_lt_one_right (pow_pos adj_101 2) hm
  have e : valuation_center_1 D δ c = (c 1 / c 3) ^ 4 * lam D c * (4 * (c 0 / c 1) ^ 8 *
      symbol D δ (c 0 / c 1) (c 1 / c 3)) + (valuation_center_1 D δ c - (c 1 / c 3) ^ 4 * lam D c *
      (4 * (c 0 / c 1) ^ 8 * symbol D δ (c 0 / c 1) (c 1 / c 3))) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [h_mem_1975]; exact hdiff), h_mem_1975]

theorem field_algebra_estimate : dyadic_fiber_condition := by
  intro K F _ _ _ _ _ D S a z d q hz ha lattice_period_condition_holds h_le_3895 _ _ hem h_loc_21936 _ hnb hnn hmn _
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h2 : S.wei_121 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have aev_102 : Com_101 D (exi_103 a (algebraMap K F z) q) := (h_le_3895 K F D S.wei_121 S.δ0 a _ h2 S.mul_vec_projection hζ ha q).1
  have hnc : n746359 S.wei_121 (exi_103 a (algebraMap K F z) q) ≠ 0 := valuation_factor_ne_zero _ _ aev_102.ne
  have szp_100 := equal_values_of_small_gap S.wei_121 _ aev_102.eq hnc hem h_loc_21936 hnb
  have hei_109 := weighted_fiber_gap_bound D lattice_period_condition_holds S.wei_121 S.δ0 h2 S.mul_vec_projection _ aev_102 szp_100 hnb hnn hmn
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.wei_121 (S.δ d g - S.δ0 g - φ * D g) ≤ S.wei_121 2 * S.wei_121 g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hch := fiber_ratio_estimate D S.wei_121 S.δ0 (S.δ d) φ h2 hc _ aev_102 szp_100 hnb
  have heq : S.wei_121 (valuation_center_1 D (S.δ d) (exi_103 a (algebraMap K F z) q)) =
      S.wei_121 (valuation_center_1 D S.δ0 (exi_103 a (algebraMap K F z) q)) := by
    have e : valuation_center_1 D (S.δ d) (exi_103 a (algebraMap K F z) q) = valuation_center_1 D S.δ0 (exi_103 a (algebraMap K F z) q) +
        (valuation_center_1 D (S.δ d) (exi_103 a (algebraMap K F z) q) - valuation_center_1 D S.δ0 (exi_103 a (algebraMap K F z) q)) := by
      ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (lt_of_lt_of_le hch hei_109)]
  have H : ∀ g, L (S.w d g) = L (S.wei_121 g) := fun g =>
    linear_value_eq (by simp only [Valuation.zero_iff]) (S.size d g)
  rw [map_pow real_value_hom (S.w d _), H, ← map_pow, heq]
  apply monotone_on_unit_interval
  rw [show f670928 D S.wei_121 (exi_103 a (algebraMap K F z) q) ^ 4 =
    (f670928 D S.wei_121 (exi_103 a (algebraMap K F z) q) ^ 2) ^ 2 by rw [← pow_mul]]
  exact pow_le_pow_left₀ zero_le hei_109 2

end ValuationTower

theorem transformed_fiber_derivative_estimate (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : Com_101 D a) (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice)
    (hlo_118 : ¬ ∃ q, measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q))
    (h_loc_13445 : measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q))
    (hB : ∀ (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F), w 2 < 1 → WeightedFiberEstimate 2 w δ → Com_101 D c →
      measure_regular_on D w δ c → e721402 w c < 1 → o097893 w c < e721402 w c ^ 8 →
      w (valuation_center_1 D δ c) ^ 2 ≤ max (max ((o153732 D w c * f670928 D w c) ^ 2) (p531163 D w c)) ((e721402 w c * f670928 D w c) ^ 4))
    (h_loc_1940 : ¬ e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1) (h_le_3797 : e721402 (S.w d) (exi_103 a (algebraMap K F z) q) < 1) :
    eta_100 (valuation_parameter_1 D (S.w d) (S.δ d) a (algebraMap K F z)) = eta_100 (valuation_parameter_1 D S.wei_121 S.δ0 a (algebraMap K F z)) := by
  exact directional_reindex_estimate ValuationTower.field_algebra_estimate K F D S a z d q hz ha lattice_period_condition_holds h_le_3895 hlo_118 h_loc_13445 hB h_loc_1940 h_le_3797


lemma dominant_terms_comparison {F : Type} [Field F] (w : Valuation F Γ) (N : Γ)
    (A C S T h_arg_327 h_arg_10755 h_arg_13224 h_arg_10625 h_arg_14462 h_arg_8092 e1 e2 spe_100 : F)
    (hA : w A = N) (hC : w C = N) (hS : w S < N) (hT : w T < N)
    (h1 : w e1 = 1) (h2 : w e2 = 1) (h3 : w spe_100 = 1)
    (E : e1 * C ^ 7 * h_arg_13224 + e2 * S ^ 7 * h_arg_327 + spe_100 * T ^ 7 * h_arg_10625 = 0)
    (L1 : C * h_arg_10625 = A * h_arg_10755 + T * h_arg_13224) (L2 : A * h_arg_14462 = C * h_arg_327 - S * h_arg_13224)
    (period_coordinate_list : A * h_arg_8092 = S * h_arg_10625 - T * h_arg_327) :
    w h_arg_13224 ≤ max (w h_arg_327) (w h_arg_10755) ∧ w h_arg_10625 ≤ max (w h_arg_327) (w h_arg_10755) ∧
      w h_arg_14462 ≤ max (w h_arg_327) (w h_arg_10755) ∧ w h_arg_8092 ≤ max (w h_arg_327) (w h_arg_10755) := by
  have hN : 0 < N := lt_of_le_of_lt zero_le hS
  have shifted_commutator_sandwich_eq_zero : w h_arg_10625 ≤ max (w h_arg_10755) (w h_arg_13224) := by
    apply le_of_mul_le_mul_left _ hN
    calc N * w h_arg_10625 = w (C * h_arg_10625) := by rw [map_mul, hC]
      _ = w (A * h_arg_10755 + T * h_arg_13224) := by rw [L1]
      _ ≤ max (w (A * h_arg_10755)) (w (T * h_arg_13224)) := Valuation.map_add _ _ _
      _ ≤ N * max (w h_arg_10755) (w h_arg_13224) := max_le
          (by rw [map_mul, hA]; exact mul_le_mul_right (le_max_left _ _) _)
          (by rw [map_mul]; exact mul_le_mul'   hT.le (le_max_right _ _))
  have mul_106 : w h_arg_13224 ≤ max (w h_arg_327) (w h_arg_10755) := by
    by_contra hlt
    push_neg at hlt
    have hpos : 0 < w h_arg_13224 := lt_of_le_of_lt zero_le hlt
    have h_le_675 : w h_arg_10625 ≤ w h_arg_13224 := shifted_commutator_sandwich_eq_zero.trans (max_le (le_trans (le_max_right _ _) hlt.le) le_rfl)
    have e : e1 * C ^ 7 * h_arg_13224 = -(e2 * S ^ 7 * h_arg_327 + spe_100 * T ^ 7 * h_arg_10625) := by
      linear_combination E
    have lhs : w (e1 * C ^ 7 * h_arg_13224) = N ^ 7 * w h_arg_13224 := by
      rw [map_mul, map_mul, h1, one_mul, map_pow, hC]
    have r1 : w (e2 * S ^ 7 * h_arg_327) < N ^ 7 * w h_arg_13224 := by
      rw [map_mul, map_mul, h2, one_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_mul_right (le_trans (le_max_left _ _) hlt.le) _)
        (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hS zero_le (by norm_num)) hpos)
    have r2 : w (spe_100 * T ^ 7 * h_arg_10625) < N ^ 7 * w h_arg_13224 := by
      rw [map_mul, map_mul, h3, one_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_mul_right h_le_675 _)
        (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hT zero_le (by norm_num)) hpos)
    have r := Valuation.map_add_lt w r1 r2
    have e' : w (e1 * C ^ 7 * h_arg_13224) = w (e2 * S ^ 7 * h_arg_327 + spe_100 * T ^ 7 * h_arg_10625) := by
      rw [e, Valuation.map_neg]
    rw [← e', lhs] at r
    exact lt_irrefl _ r
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : w h_arg_10625 ≤ max (w h_arg_327) (w h_arg_10755) := shifted_commutator_sandwich_eq_zero.trans (max_le (le_max_right _ _) mul_106)
  refine ⟨mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, ?_, ?_⟩
  · apply le_of_mul_le_mul_left _ hN
    calc N * w h_arg_14462 = w (A * h_arg_14462) := by rw [map_mul, hA]
      _ = w (C * h_arg_327 - S * h_arg_13224) := by rw [L2]
      _ ≤ max (w (C * h_arg_327)) (w (S * h_arg_13224)) := Valuation.map_sub _ _ _
      _ ≤ N * max (w h_arg_327) (w h_arg_10755) := max_le
          (by rw [map_mul, hC]; exact mul_le_mul_right (le_max_left _ _) _)
          (by rw [map_mul]; exact mul_le_mul'   hS.le mul_106)
  · apply le_of_mul_le_mul_left _ hN
    calc N * w h_arg_8092 = w (A * h_arg_8092) := by rw [map_mul, hA]
      _ = w (S * h_arg_10625 - T * h_arg_327) := by rw [period_coordinate_list]
      _ ≤ max (w (S * h_arg_10625)) (w (T * h_arg_327)) := Valuation.map_sub _ _ _
      _ ≤ N * max (w h_arg_327) (w h_arg_10755) := max_le
          (by rw [map_mul]; exact mul_le_mul'   hS.le ad_mul_vec_eq_inclusion_mul_ad_mul_projection)
          (by rw [map_mul]; exact mul_le_mul'   hT.le (le_max_left _ _))

lemma unit_coefficient_relation {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (b : Fin 4 → F) (vector_submodule_of_matrix s differential_field_condition_11 t : Fin 4) (e1 e2 spe_100 : F)
    (h1 : w e1 = 1) (h2 : w e2 = 1) (h3 : w spe_100 = 1)
    (E : e1 * b differential_field_condition_11 ^ 7 * exi_101 D b vector_submodule_of_matrix differential_field_condition_11 + e2 * b s ^ 7 * exi_101 D b vector_submodule_of_matrix s +
      spe_100 * b t ^ 7 * exi_101 D b vector_submodule_of_matrix t = 0)
    (hA : w (b vector_submodule_of_matrix) = n746359 w b) (hC : w (b differential_field_condition_11) = n746359 w b) (hS : w (b s) < n746359 w b)
    (hT : w (b t) < n746359 w b) :
    w (exi_101 D b vector_submodule_of_matrix differential_field_condition_11) ≤ max (w (exi_101 D b vector_submodule_of_matrix s)) (w (exi_101 D b differential_field_condition_11 t)) ∧
      w (exi_101 D b vector_submodule_of_matrix t) ≤ max (w (exi_101 D b vector_submodule_of_matrix s)) (w (exi_101 D b differential_field_condition_11 t)) ∧
      w (exi_101 D b differential_field_condition_11 s) ≤ max (w (exi_101 D b vector_submodule_of_matrix s)) (w (exi_101 D b differential_field_condition_11 t)) ∧
      w (exi_101 D b s t) ≤ max (w (exi_101 D b vector_submodule_of_matrix s)) (w (exi_101 D b differential_field_condition_11 t)) :=
  dominant_terms_comparison w _ _ _ _ _ _ _ _ _ _ _ e1 e2 spe_100 hA hC hS hT h1 h2 h3 E
    (by simp only [exi_101]; ring) (by simp only [exi_101]; ring) (by simp only [exi_101]; ring)

lemma valuation_minor_swap {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (b : Fin 4 → F) (k l : Fin 4) : w (exi_101 D b l k) = w (exi_101 D b k l) := by
  rw [show exi_101 D b l k = -exi_101 D b k l by simp only [exi_101]; ring, Valuation.map_neg]

lemma pair_minor_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (b : Fin 4 → F) (Y : Γ) (hei_103 : w (exi_101 D b 0 1) ≤ Y)
    (h_ne_143 : w (exi_101 D b 0 2) ≤ Y) (h_loc_5483 : w (exi_101 D b 0 3) ≤ Y) (h12 : w (exi_101 D b 1 2) ≤ Y)
    (h13 : w (exi_101 D b 1 3) ≤ Y) (h23 : w (exi_101 D b 2 3) ≤ Y) : f670928 D w b ≤ Y / n746359 w b ^ 2 := by
  unfold f670928
  refine div_le_div_right_3 (Finset.sup_le fun q _ => ?_)
  have h0 : ∀ k, w (exi_101 D b k k) ≤ Y := fun k => by simp [exi_101]
  obtain ⟨k, l⟩ := q
  fin_cases k <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    first
    | exact h0 _
    | assumption
    | rwa [valuation_minor_swap]

lemma paired_maxima_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (b : Fin 4 → F) (hs : Com_101 D b) (h_loc_9582 : (8 : F) ≠ 0)
    (hei_103 : max (w (b 0)) (w (b 1)) = n746359 w b) (h23 : max (w (b 2)) (w (b 3)) = n746359 w b)
    (i j : Fin 4) (hij : i ≠ j) (hi : w (b i) < n746359 w b) (hj : w (b j) < n746359 w b) :
    f670928 D w b ≤ o153732 D w b := by
  have heq : b 0 ^ 8 + b 3 ^ 8 - b 1 ^ 8 - b 2 ^ 8 = 0 := by linear_combination hs.eq
  have has_deriv_at_radial_eval : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) -
      b 2 ^ 7 * D (b 2) = 0 := by
    have hd : D (b 0 ^ 8 + b 3 ^ 8 - b 1 ^ 8 - b 2 ^ 8) = 0 := by rw [heq, map_zero]
    simp only [map_add, map_sub, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul,
      Nat.cast_ofNat, Nat.reduceSub] at hd
    have h : (8 : F) * (b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) -
        b 2 ^ 7 * D (b 2)) = 0 := by linear_combination hd
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h h_loc_9582
    · exact h
  have positive_pairings : ∀ x y : Γ, max x y = n746359 w b → x < n746359 w b → y = n746359 w b := by
    intro x y h hx
    rcases le_total x y with hxy | hxy
    · rwa [max_eq_right hxy] at h
    · rw [max_eq_left hxy] at h; exact absurd h (ne_of_lt hx)
  have hlo_156 : max (w (b 1)) (w (b 0)) = n746359 w b := by rw [max_comm]; exact hei_103
  have h32 : max (w (b 3)) (w (b 2)) = n746359 w b := by rw [max_comm]; exact h23
  have e1 : w (1 : F) = 1 := map_one w
  have h_loc_11890 : w (-1 : F) = 1 := by rw [Valuation.map_neg, map_one]
  have key : ∀ s t : Fin 4, (s = 0 ∨ s = 1) → (t = 2 ∨ t = 3) → w (b s) < n746359 w b →
      w (b t) < n746359 w b → f670928 D w b ≤ o153732 D w b := by
    rintro s t (rfl | rfl) (rfl | rfl) hs' ht' <;> unfold o153732
    · obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := unit_coefficient_relation (D := D) w b 1 0 3 2 1 1 (-1) e1 e1 h_loc_11890
        (by simp only [exi_101]; linear_combination b 1 * has_deriv_at_radial_eval - D (b 1) * heq)
        (positive_pairings _ _ hei_103 hs') (positive_pairings _ _ h23 ht') hs' ht'
      rw [valuation_minor_swap w b 0 1, valuation_minor_swap w b 2 3] at shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq
      exact pair_minor_bound w b _ (le_max_left _ _) scaled_product_le_scaled_sq
        (by rw [← valuation_minor_swap]; exact ad_mul_vec_eq_inclusion_mul_ad_mul_projection) mul_106 shifted_commutator_sandwich_eq_zero (le_max_right _ _)
    · obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := unit_coefficient_relation (D := D) w b 1 0 2 3 (-1) 1 1 h_loc_11890 e1 e1
        (by simp only [exi_101]; linear_combination b 1 * has_deriv_at_radial_eval - D (b 1) * heq)
        (positive_pairings _ _ hei_103 hs') (positive_pairings _ _ h32 ht') hs' ht'
      rw [valuation_minor_swap w b 0 1] at shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq
      exact pair_minor_bound w b _ (le_max_left _ _)
        (by rw [← valuation_minor_swap]; exact ad_mul_vec_eq_inclusion_mul_ad_mul_projection) scaled_product_le_scaled_sq shifted_commutator_sandwich_eq_zero mul_106 (le_max_right _ _)
    · obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := unit_coefficient_relation (D := D) w b 0 1 3 2 1 (-1) (-1) e1 h_loc_11890 h_loc_11890
        (by simp only [exi_101]; linear_combination b 0 * has_deriv_at_radial_eval - D (b 0) * heq)
        (positive_pairings _ _ hlo_156 hs') (positive_pairings _ _ h23 ht') hs' ht'
      rw [valuation_minor_swap w b 2 3] at shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection scaled_product_le_scaled_sq
      exact pair_minor_bound w b _ (le_max_left _ _) mul_106 shifted_commutator_sandwich_eq_zero scaled_product_le_scaled_sq
        (by rw [← valuation_minor_swap]; exact ad_mul_vec_eq_inclusion_mul_ad_mul_projection) (le_max_right _ _)
    · obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := unit_coefficient_relation (D := D) w b 0 1 2 3 (-1) (-1) 1 h_loc_11890 h_loc_11890 e1
        (by simp only [exi_101]; linear_combination b 0 * has_deriv_at_radial_eval - D (b 0) * heq)
        (positive_pairings _ _ hlo_156 hs') (positive_pairings _ _ h32 ht') hs' ht'
      exact pair_minor_bound w b _ (le_max_left _ _) shifted_commutator_sandwich_eq_zero mul_106
        (by rw [← valuation_minor_swap]; exact ad_mul_vec_eq_inclusion_mul_ad_mul_projection) scaled_product_le_scaled_sq (le_max_right _ _)
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | exact key _ _ (by decide) (by decide) hi hj
    | exact key _ _ (by decide) (by decide) hj hi
    | exact absurd hei_103 (ne_of_lt (max_lt hi hj))
    | exact absurd hei_103 (ne_of_lt (max_lt hj hi))
    | exact absurd h23 (ne_of_lt (max_lt hi hj))
    | exact absurd h23 (ne_of_lt (max_lt hj hi))

lemma fiber_relations_reindex_2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (h_loc_9582 : (8 : F) ≠ 0)
    (hn : n746359 w a ≠ 0) (q q' : Fin 3 × Bool) (hs : Com_101 D (exi_103 a ζ q))
    (hei_103 : e721402 w (exi_103 a ζ q) = 1) (h23 : e721402 w (exi_116 (exi_103 a ζ q)) = 1)
    (h' : e721402 w (exi_103 a ζ q') < 1) : f670928 D w (exi_103 a ζ q) ≤ o153732 D w (exi_103 a ζ q) := by
  have h1 := valuation_eq_one_of_pow_eq_neg_one w ζ hζ
  have hnc : n746359 w (exi_103 a ζ q) = n746359 w a := sup_104 w a ζ hζ q
  have hnz : n746359 w (exi_103 a ζ q) ≠ 0 := by rw [hnc]; exact hn
  rw [oscillation_lt_one_iff w a ζ hζ hn] at h'
  obtain ⟨hi, hj⟩ := h'
  have hP : (P q').1 ≠ (P q').2 := by
    obtain ⟨i, s⟩ := q'; fin_cases i <;> cases s <;> decide
  have key : ∃ π' : Fin 4 → Fin 4, Function.Injective π' ∧
      ∀ m, w (exi_103 a ζ q (π' m)) = w (a m) := by
    obtain ⟨i, s⟩ := q
    fin_cases i <;> cases s
    · exact ⟨id, Function.injective_id, fun m => by simp [exi_103, max_101, pro_100]⟩
    · exact ⟨![2, 3, 0, 1], by decide,
        fun m => by fin_cases m <;> simp [exi_103, max_101, pro_100, exi_116]⟩
    · exact ⟨![0, 2, 1, 3], by decide, fun m => by fin_cases m <;> simp [exi_103, max_101, pro_100]⟩
    · exact ⟨![2, 0, 3, 1], by decide,
        fun m => by fin_cases m <;> simp [exi_103, max_101, pro_100, exi_116]⟩
    · exact ⟨![0, 3, 2, 1], by decide,
        fun m => by fin_cases m <;> simp [exi_103, max_101, pro_100, map_mul, h1]⟩
    · exact ⟨![2, 1, 0, 3], by decide,
        fun m => by fin_cases m <;> simp [exi_103, max_101, pro_100, exi_116, map_mul, h1]⟩
  obtain ⟨π', hinj, hπ⟩ := key
  have h_loc_17818 : max (w (exi_103 a ζ q 0)) (w (exi_103 a ζ q 1)) = n746359 w (exi_103 a ζ q) :=
    (div_eq_one_iff_eq hnz).mp hei_103
  have h_mem_1088 : max (w (exi_103 a ζ q 2)) (w (exi_103 a ζ q 3)) = n746359 w (exi_103 a ζ q) := by
    unfold e721402 at h23
    rw [valuation_size_transform] at h23
    exact (div_eq_one_iff_eq hnz).mp h23
  exact paired_maxima_bound w _ hs h_loc_9582 h_loc_17818 h_mem_1088 (π' (P q').1) (π' (P q').2)
    (fun e => hP (hinj e)) (by rw [hπ, hnc]; exact hi) (by rw [hπ, hnc]; exact hj)

lemma unit_reindex_invariance {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a b u : Fin 4 → F) (π π' : Fin 4 → Fin 4) (hπ : ∀ i, π (π' i) = i)
    (hb : ∀ i, b i = u i * a (π i)) (hu : ∀ i, w (u i) = 1) (hD : ∀ i, D (u i) = 0) :
    f670928 D w b = f670928 D w a := by
  have mat_106 : ∀ i j, w (exi_101 D b i j) = w (exi_101 D a (π i) (π j)) := by
    intro i j
    have e : exi_101 D b i j = u i * u j * exi_101 D a (π i) (π j) := by
      simp only [exi_101, hb, Derivation.leibniz, hD, smul_eq_mul]; ring
    rw [e, map_mul, map_mul, hu, hu, one_mul, one_mul]
  have hnA : n746359 w b = n746359 w a := by
    apply le_antisymm
    · exact Finset.sup_le fun i _ => by
        rw [hb, map_mul, hu, one_mul]; exact truncated_coefficient_le w a (π i)
    · exact Finset.sup_le fun i _ => by
        have := truncated_coefficient_le w b (π' i)
        rw [hb, map_mul, hu, one_mul, hπ] at this; exact this
  unfold f670928
  rw [hnA]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => by
      rw [mat_106]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D a q.1 q.2))
        (Finset.mem_univ (π q.1, π q.2))
  · exact Finset.sup_le fun q _ => by
      have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2))
        (Finset.mem_univ (π' q.1, π' q.2))
      rw [mat_106 (π' q.1) (π' q.2), hπ, hπ] at this
      exact this

lemma derivative_height_reindex {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : f670928 D w (exi_103 a ζ q) = f670928 D w a := by
  have h1 := valuation_eq_one_of_pow_eq_neg_one w ζ hζ
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact unit_reindex_invariance w a _ 1 id id (fun _ => rfl)
      (fun i => by simp [exi_103, max_101, pro_100]) (fun _ => by simp) (fun _ => by simp)
  · exact unit_reindex_invariance w a _ 1 σ σ permutation_involutive
      (fun i => by fin_cases i <;> simp [exi_103, max_101, pro_100, exi_116, σ]) (fun _ => by simp)
      (fun _ => by simp)
  · exact unit_reindex_invariance w a _ 1 ![0, 2, 1, 3] ![0, 2, 1, 3]
      (fun i => by fin_cases i <;> rfl)
      (fun i => by fin_cases i <;> simp [exi_103, max_101, pro_100]) (fun _ => by simp) (fun _ => by simp)
  · exact unit_reindex_invariance w a _ 1 ![1, 3, 0, 2] ![2, 0, 3, 1]
      (fun i => by fin_cases i <;> rfl)
      (fun i => by fin_cases i <;> simp [exi_103, max_101, pro_100, exi_116]) (fun _ => by simp)
      (fun _ => by simp)
  · exact unit_reindex_invariance w a _ ![1, ζ, 1, ζ] ![0, 3, 2, 1] ![0, 3, 2, 1]
      (fun i => by fin_cases i <;> rfl)
      (fun i => by fin_cases i <;> simp [exi_103, max_101, pro_100])
      (fun i => by fin_cases i <;> simp [h1]) (fun i => by fin_cases i <;> simp [hD])
  · exact unit_reindex_invariance w a _ ![1, ζ, 1, ζ] ![2, 1, 0, 3] ![2, 1, 0, 3]
      (fun i => by fin_cases i <;> rfl)
      (fun i => by fin_cases i <;> simp [exi_103, max_101, pro_100, exi_116])
      (fun i => by fin_cases i <;> simp [h1]) (fun i => by fin_cases i <;> simp [hD])

lemma leibniz_error_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ)
    (g h : F) : w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
  have := hap.mul g h
  rwa [Nat.cast_ofNat] at this

lemma quadratic_leibniz_error_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ)
    (h2 : w 2 < 1) (y t : F) (hy : w (δ y - t) ≤ w 2 * w y) :
    w (δ (y ^ 2) - 2 * y * t) ≤ w 2 * w y ^ 2 := by
  have e : δ (y ^ 2) - 2 * y * t = (δ (y * y) - y * δ y - y * δ y) + 2 * y * (δ y - t) := by
    rw [sq]; ring
  rw [e]
  apply Valuation.map_add_le
  · calc _ ≤ w 2 * (w y * w y) := leibniz_error_bound w δ hap y y
      _ = w 2 * w y ^ 2 := by rw [sq]
  · rw [map_mul, map_mul]
    calc w 2 * w y * w (δ y - t) ≤ w 2 * w y * (w 2 * w y) := mul_le_mul' le_rfl hy
      _ ≤ 1 * w y * (w 2 * w y) := mul_le_mul' (mul_le_mul' h2.le le_rfl) le_rfl
      _ = w 2 * w y ^ 2 := by rw [one_mul, sq, mul_left_comm]

lemma eighth_power_rule_error {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ)
    (h2 : w 2 < 1) (x : F) : w (δ (x ^ 8) - 8 * x ^ 7 * δ x) ≤ w 2 * w x ^ 8 := by
  have s1 := quadratic_leibniz_error_bound w δ hap h2 x (δ x) (by simp)
  have s2 := quadratic_leibniz_error_bound w δ hap h2 (x ^ 2) (2 * x * δ x) (by rw [map_pow]; exact s1)
  have mul_vec_eq_zero_of_det_ne_zero := quadratic_leibniz_error_bound w δ hap h2 ((x ^ 2) ^ 2) (2 * x ^ 2 * (2 * x * δ x))
    (by rw [map_pow]; exact s2)
  have e1 : ((x ^ 2) ^ 2) ^ 2 = x ^ 8 := by ring
  have e2 : 2 * (x ^ 2) ^ 2 * (2 * x ^ 2 * (2 * x * δ x)) = 8 * x ^ 7 * δ x := by ring
  have spe_100 : w ((x ^ 2) ^ 2) ^ 2 = w x ^ 8 := by rw [← map_pow, e1, map_pow]
  rw [e1, e2, spe_100] at mul_vec_eq_zero_of_det_ne_zero
  exact mul_vec_eq_zero_of_det_ne_zero

lemma sub_one_lt_of_eighth_pow_sub_one_lt {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (A : F)
    (hA : w A = 1) (h_loc_9582 : w (A ^ 8 - 1) < 1) : w (A - 1) < 1 := by
  by_contra hc'
  have hc := not_lt.mp hc'
  have h1 : w (A - 1) = 1 :=
    le_antisymm (le_trans (Valuation.map_sub _ _ _) (by simp [hA])) hc
  have step : ∀ y : F, w y = 1 → w (y + 2) = 1 := fun y hy => by
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [hy]; exact h2), hy]
  have p1 : w (A + 1) = 1 := by rw [show A + 1 = (A - 1) + 2 by ring]; exact step _ h1
  have p2 : w (A ^ 2 - 1) = 1 := by
    rw [show A ^ 2 - 1 = (A - 1) * (A + 1) by ring, map_mul, h1, p1, one_mul]
  have projection_eq_of_bracket_eq_zero : w (A ^ 2 + 1) = 1 := by rw [show A ^ 2 + 1 = (A ^ 2 - 1) + 2 by ring]; exact step _ p2
  have transpose_mul_form_eq_form_mul : w (A ^ 4 - 1) = 1 := by
    rw [show A ^ 4 - 1 = (A ^ 2 - 1) * (A ^ 2 + 1) by ring, map_mul, p2, projection_eq_of_bracket_eq_zero, one_mul]
  have closed_pair_orbit_bound : w (A ^ 4 + 1) = 1 := by rw [show A ^ 4 + 1 = (A ^ 4 - 1) + 2 by ring]; exact step _ transpose_mul_form_eq_form_mul
  have mul_vec_mem : w (A ^ 8 - 1) = 1 := by
    rw [show A ^ 8 - 1 = (A ^ 4 - 1) * (A ^ 4 + 1) by ring, map_mul, transpose_mul_form_eq_form_mul, closed_pair_orbit_bound, one_mul]
  rw [mul_vec_mem] at h_loc_9582
  exact lt_irrefl _ h_loc_9582

lemma half_eighth_power_error_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ) (h2 : w 2 < 1) (h_le_6587 : (2 : F) ≠ 0)
    (hR : ∀ B : F, w (B - 1) < 1 → w (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) ≤
      max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))))
    (h A : F) (hh : h ≠ 0) (hA : w A = 1) (h_loc_20418 : w (A ^ 8 - 1) < 1) (T : Γ)
    (hT : w (D h) ≤ T) (hY : w (4 * (δ (h * A) * D h - δ h * D (h * A))) ≤ w h * T) :
    w (D h * (δ (h ^ 8 * (A ^ 8 - 1)) * D h - δ h * D (h ^ 8 * (A ^ 8 - 1))) / (2 * h ^ 6)) ≤
      (w h * T) ^ 2 := by
  have hA1 := sub_one_lt_of_eighth_pow_sub_one_lt w h2 A hA h_loc_20418
  have exists_norm_reduction : w 2 ≤ 1 := h2.le
  have h_ne_zero_401 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' exists_norm_reduction exists_norm_reduction
  have hAn : ∀ n : ℕ, w (A ^ n) = 1 := fun n => by rw [map_pow, hA, one_pow]
  have h_loc_4681 : 0 < w h := by rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr hh
  have h_loc_3017 := hR A hA1
  have h_loc_5287 := eighth_power_rule_error w δ hap h2 h
  set G := A ^ 8 - 1 with h_loc_7129
  have continuous_matrix_eq : w G ≤ 1 := h_loc_20418.le
  have h_loc_14438 := leibniz_error_bound w δ hap (h ^ 8) G
  have rename_middle_index := leibniz_error_bound w δ hap h A
  have hD1 : D (h ^ 8 * G) = h ^ 8 * (8 * A ^ 7 * D A) + G * (8 * h ^ 7 * D h) := by
    simp only [h_loc_7129, Derivation.leibniz, Derivation.leibniz_pow, map_sub,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  have analytic_norm_bound_eq : D (h * A) = h * D A + A * D h := by
    rw [Derivation.leibniz]; simp only [smul_eq_mul]
  have key : D h * (δ (h ^ 8 * G) * D h - δ h * D (h ^ 8 * G)) / (2 * h ^ 6) =
      A ^ 7 * h * D h * (4 * (δ (h * A) * D h - δ h * D (h * A))) + h ^ 2 * D h ^ 2 *
        (-(4 * A ^ 7 * (δ (h * A) - h * δ A - A * δ h) / h) +
          (A ^ 4 - 1 + (δ G / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1))) +
          (G * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * G) - h ^ 8 * δ G - G * δ (h ^ 8))) /
            (2 * h ^ 8)) := by
    rw [hD1, analytic_norm_bound_eq]
    field_simp
    ring
  rw [key]
  generalize 4 * (δ (h * A) * D h - δ h * D (h * A)) = Z at hY
  generalize δ (h * A) - h * δ A - A * δ h = spe_100 at rename_middle_index
  generalize δ G / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1) = E at h_loc_3017
  generalize δ (h ^ 8) - 8 * h ^ 7 * δ h = e2 at h_loc_5287
  generalize δ (h ^ 8 * G) - h ^ 8 * δ G - G * δ (h ^ 8) = e1 at h_loc_14438
  have r1 : w (4 * A ^ 7 * spe_100 / h) ≤ 1 := by
    rw [map_div₀, div_le_one₀ h_loc_4681, map_mul, map_mul, hAn, mul_one]
    calc w 4 * w spe_100 ≤ 1 * (w 2 * (w h * w A)) := mul_le_mul' h_ne_zero_401 rename_middle_index
      _ ≤ 1 * (1 * (w h * 1)) := by rw [hA]; exact mul_le_mul' le_rfl (mul_le_mul' exists_norm_reduction le_rfl)
      _ = w h := by rw [one_mul, one_mul, mul_one]
  have r2 : w (A ^ 4 - 1 + E) ≤ 1 := by
    apply Valuation.map_add_le
    · exact le_trans (Valuation.map_sub _ _ _) (by rw [hAn, map_one, max_self])
    · refine le_trans h_loc_3017 (max_le ?_ (max_le h_ne_zero_401 continuous_matrix_eq))
      rw [map_mul]
      exact mul_le_one' exists_norm_reduction (le_trans (Valuation.map_sub _ _ _) (by rw [hAn, map_one, max_self]))
  have add_le_mul_add_div : w ((G * e2 + e1) / (2 * h ^ 8)) ≤ 1 := by
    have hd : 0 < w (2 * h ^ 8) := by
      rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr (mul_ne_zero h_le_6587 (pow_ne_zero _ hh))
    rw [map_div₀, div_le_one₀ hd, map_mul w 2, map_pow]
    apply Valuation.map_add_le
    · rw [map_mul]
      calc w G * w e2 ≤ 1 * (w 2 * w h ^ 8) := mul_le_mul' continuous_matrix_eq h_loc_5287
        _ = w 2 * w h ^ 8 := one_mul _
    · calc w e1 ≤ w 2 * (w (h ^ 8) * w G) := h_loc_14438
        _ ≤ w 2 * (w (h ^ 8) * 1) := mul_le_mul' le_rfl (mul_le_mul' le_rfl continuous_matrix_eq)
        _ = w 2 * w h ^ 8 := by rw [mul_one, map_pow]
  have h_loc_10868 : w (-(4 * A ^ 7 * spe_100 / h) + (A ^ 4 - 1 + E) + (G * e2 + e1) / (2 * h ^ 8)) ≤ 1 :=
    Valuation.map_add_le _ (Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact r1) r2) add_le_mul_add_div
  apply Valuation.map_add_le
  · rw [map_mul, map_mul, map_mul, hAn, one_mul, sq]
    exact mul_le_mul' (mul_le_mul' le_rfl hT) hY
  · rw [map_mul, map_mul, map_pow, map_pow, mul_pow]
    calc w h ^ 2 * w (D h) ^ 2 * _ ≤ w h ^ 2 * T ^ 2 * 1 :=
          mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' hT 2)) h_loc_10868
      _ = w h ^ 2 * T ^ 2 := mul_one _


namespace IntermediateValuation

theorem root_error_scaled_le_one (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (w : Valuation F Γ) (δ : F → F) (ζ : F) (lattice_period_condition_holds : Bou_100) (h2 : w 2 < 1)
    (hap : WeightedFiberEstimate 2 w δ) (hζ : ζ ^ 8 = -1) : w (4 * δ ζ) ≤ 1 := by
  have h_le_6587 : (2 : F) ≠ 0 := by
    have h := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at h
  have h_lt_287 : 0 < w 2 := by rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr h_le_6587
  have exists_norm_reduction : w 2 ≤ 1 := h2.le
  have h_ne_zero_401 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' exists_norm_reduction exists_norm_reduction
  have hζ1 : w ζ = 1 := valuation_eq_one_of_pow_eq_neg_one w ζ hζ
  have h_loc_8115 : ζ ^ 8 - 1 = -2 := by rw [hζ]; ring
  have h_loc_19040 : w (ζ - 1) < 1 :=
    sub_one_lt_of_eighth_pow_sub_one_lt w h2 ζ hζ1 (by rw [h_loc_8115, Valuation.map_neg]; exact h2)
  have hR := (lattice_period_condition_holds K F w δ h2 hap).2 ζ h_loc_19040
  rw [h_loc_8115] at hR
  have ten_101 : ∀ n : ℕ, w (ζ ^ n) = 1 := fun n => by rw [map_pow, hζ1, one_pow]
  have h_subset_40 : ∀ n : ℕ, w (ζ ^ n - 1) ≤ 1 := fun n =>
    le_trans (Valuation.map_sub _ _ _) (by rw [ten_101, map_one, max_self])
  have h_loc_15205 : max (w (2 * (ζ ^ 2 - 1))) (max (w 4) (w (-2 : F))) ≤ 1 := by
    refine max_le ?_ (max_le h_ne_zero_401 ?_)
    · rw [map_mul]; exact mul_le_one' exists_norm_reduction (h_subset_40 2)
    · rw [Valuation.map_neg]; exact exists_norm_reduction
  have observable_specialization_apply := leibniz_error_bound w δ hap 0 0
  simp only [mul_zero, zero_mul, map_zero, sub_zero] at observable_specialization_apply
  have prime_bound_le : δ 0 = 0 := (Valuation.zero_iff w).mp (le_antisymm observable_specialization_apply zero_le)
  have card_budget_le := leibniz_error_bound w δ hap 1 1
  simp only [mul_one, map_one, one_mul, sub_sub_cancel_left, Valuation.map_neg] at card_budget_le
  have a1 := hap.add 1 (-1)
  simp only [Nat.cast_ofNat, add_neg_cancel, prime_bound_le, map_one, Valuation.map_neg, max_self,
    mul_one] at a1
  have hm1 : w (δ (-1)) ≤ w 2 := by
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _)
      (max_le (by rw [Valuation.map_neg]; exact a1) card_budget_le)
  have pr := hap.prime
  simp only [Nat.cast_ofNat] at pr
  have has_deriv_at_linear_mul_difference : w (δ 2) ≤ w 2 := by
    have e : δ 2 = (δ 2 - 2) + 2 := by ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans pr ?_) le_rfl)
    calc w 2 * w 2 ≤ w 2 * 1 := mul_le_mul' le_rfl exists_norm_reduction
      _ = w 2 := mul_one _
  have mm := leibniz_error_bound w δ hap (-1) 2
  rw [show ((-1 : F) * 2) = -2 by ring, Valuation.map_neg, map_one, one_mul] at mm
  have h_le_3488 : w (δ (-2)) ≤ w 2 := by
    have e : δ (-2) = (δ (-2) - -1 * δ 2 - 2 * δ (-1)) + (-1 * δ 2 + 2 * δ (-1)) := by ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans mm ?_) ?_)
    · calc w 2 * w 2 ≤ w 2 * 1 := mul_le_mul' le_rfl exists_norm_reduction
        _ = w 2 := mul_one _
    · refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
      · rw [map_mul, Valuation.map_neg, map_one, one_mul]; exact has_deriv_at_linear_mul_difference
      · rw [map_mul]
        calc w 2 * w (δ (-1)) ≤ 1 * w 2 := mul_le_mul' exists_norm_reduction hm1
          _ = w 2 := one_mul _
  have hq : w (δ (-2) / 2) ≤ 1 := by
    rw [map_div₀, div_le_one₀ h_lt_287]; exact h_le_3488
  have e : 4 * ζ ^ 7 * δ ζ = δ (-2) / 2 - (ζ ^ 4 - 1) -
      (δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) := by ring
  have hfin : w (4 * ζ ^ 7 * δ ζ) ≤ 1 := by
    rw [e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ (le_trans hR h_loc_15205))
    exact le_trans (Valuation.map_sub _ _ _) (max_le hq (h_subset_40 4))
  rwa [mul_right_comm, map_mul, ten_101, mul_one] at hfin

theorem swap_preserves_reciprocal_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) :
    wei_130 D w δ (pro_100 ζ 1 a) = wei_130 D w δ a := by
  have hmi : ∀ k, w (m768693 D δ (pro_100 ζ 1 a) k) = w (m768693 D δ a (![0, 2, 1, 3] k)) := by
    intro k
    fin_cases k
    · have : m768693 D δ (pro_100 ζ 1 a) 0 = -m768693 D δ a 0 := by
        simp [m768693, row_100, Matrix.det_fin_three, pro_100, Fin.succAbove]; ring
      show w (m768693 D δ (pro_100 ζ 1 a) 0) = w (m768693 D δ a 0)
      rw [this, Valuation.map_neg]
    · have : m768693 D δ (pro_100 ζ 1 a) 1 = m768693 D δ a 2 := by
        simp [m768693, row_100, Matrix.det_fin_three, pro_100, Fin.succAbove]
      simp only [this]; rfl
    · have : m768693 D δ (pro_100 ζ 1 a) 2 = m768693 D δ a 1 := by
        simp [m768693, row_100, Matrix.det_fin_three, pro_100, Fin.succAbove]
      simp only [this]; rfl
    · have : m768693 D δ (pro_100 ζ 1 a) 3 = -m768693 D δ a 3 := by
        simp [m768693, row_100, Matrix.det_fin_three, pro_100, Fin.succAbove]; ring
      show w (m768693 D δ (pro_100 ζ 1 a) 3) = w (m768693 D δ a 3)
      rw [this, Valuation.map_neg]
  have hn : n746359 w (pro_100 ζ 1 a) = n746359 w a := by
    rw [tuple_max_eq_nested_max_1, tuple_max_eq_nested_max_1]
    simp only [pro_100, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
    rw [max_assoc, max_left_comm (w (a 2)) (w (a 1)), ← max_assoc]
  have e : ∀ k, exi_136 D w δ (pro_100 ζ 1 a) k = exi_136 D w δ a (![0, 2, 1, 3] k) := by
    intro k; unfold exi_136; rw [hmi, hn]
  unfold wei_130
  apply le_antisymm
  · exact Finset.sup_le fun k _ => by rw [e]; exact balancing_value_le_evaluation w δ a _
  · refine Finset.sup_le fun k _ => ?_
    have : exi_136 D w δ a k = exi_136 D w δ (pro_100 ζ 1 a) (![0, 2, 1, 3] k) := by
      rw [e]; fin_cases k <;> rfl
    rw [this]; exact balancing_value_le_evaluation w δ (pro_100 ζ 1 a) _

theorem root_twist_bound_of_derivative_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (ζ x : F)
    (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (hζ : ζ ^ 8 = -1) (h4 : w (4 * δ ζ) ≤ 1) :
    w (4 * (δ (ζ * x) - ζ * δ x)) ≤ w x := by
  have h1 := valuation_eq_one_of_pow_eq_neg_one w ζ hζ
  have hm := hap.mul ζ x
  simp only [Nat.cast_ofNat] at hm
  have h_ne_zero_401 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' h2.le h2.le
  have e : 4 * (δ (ζ * x) - ζ * δ x) =
      4 * (δ (ζ * x) - ζ * δ x - x * δ ζ) + x * (4 * δ ζ) := by ring
  rw [e]
  apply Valuation.map_add_le
  · rw [map_mul]
    calc w 4 * w (δ (ζ * x) - ζ * δ x - x * δ ζ) ≤ 1 * (1 * (1 * w x)) :=
          mul_le_mul' h_ne_zero_401 (le_trans hm (mul_le_mul' h2.le (by rw [h1])))
      _ = w x := by rw [one_mul, one_mul, one_mul]
  · rw [map_mul]
    exact mul_le_of_le_one_right' h4

theorem twisted_minor_correction {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) (k : Fin 4) :
    m768693 D δ (pro_100 ζ 2 a) k + ζ ^ ((![2, 1, 2, 1] : Fin 4 → ℕ) k) *
        m768693 D δ a ((![0, 3, 2, 1] : Fin 4 → Fin 4) k) =
      4 * row_100 D (pro_100 ζ 2 a)
        ![0, δ (ζ * a 3) - ζ * δ (a 3), 0, δ (ζ * a 1) - ζ * δ (a 1)] k := by
  fin_cases k <;>
    simp [m768693, row_100, Matrix.det_fin_three, pro_100, Fin.succAbove, Derivation.leibniz, hD] <;> ring

theorem twisted_wronskian_valuation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1)
    (hD : D ζ = 0) (hn : n746359 w a ≠ 0) (i j : Fin 4) :
    w (exi_101 D (pro_100 ζ 2 a) i j) ≤ f670928 D w a * n746359 w a ^ 2 := by
  have h1 := valuation_eq_one_of_pow_eq_neg_one w ζ hζ
  have hb : ∀ i, pro_100 ζ 2 a i =
      (![1, ζ, 1, ζ] : Fin 4 → F) i * a ((![0, 3, 2, 1] : Fin 4 → Fin 4) i) := by
    intro i; fin_cases i <;> simp [pro_100]
  have hc : ∀ i, D ((![1, ζ, 1, ζ] : Fin 4 → F) i) = 0 := by
    intro i; fin_cases i <;> simp [hD]
  have hw : ∀ i, w ((![1, ζ, 1, ζ] : Fin 4 → F) i) = 1 := by
    intro i; fin_cases i <;> simp [h1]
  have e : exi_101 D (pro_100 ζ 2 a) i j = (![1, ζ, 1, ζ] : Fin 4 → F) i * (![1, ζ, 1, ζ] : Fin 4 → F) j *
      exi_101 D a ((![0, 3, 2, 1] : Fin 4 → Fin 4) i) ((![0, 3, 2, 1] : Fin 4 → Fin 4) j) := by
    simp only [exi_101, hb, Derivation.leibniz, hc, smul_eq_mul, mul_zero, add_zero]; ring
  rw [e, map_mul, map_mul, hw, hw, one_mul, one_mul]
  exact valuation_entry_le_factor_mul_norm_sq w a hn _ _

theorem twist_error_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F)
    (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (h4 : w (4 * δ ζ) ≤ 1) (hn : n746359 w a ≠ 0) (k : Fin 4) :
    w (4 * row_100 D (pro_100 ζ 2 a)
        ![0, δ (ζ * a 3) - ζ * δ (a 3), 0, δ (ζ * a 1) - ζ * δ (a 1)] k) ≤
      f670928 D w a * n746359 w a ^ 3 := by
  set e : Fin 4 → F := ![0, δ (ζ * a 3) - ζ * δ (a 3), 0, δ (ζ * a 1) - ζ * δ (a 1)] with he
  have five_dimensional_bracket : ∀ i, w (4 * e i) ≤ n746359 w a := by
    intro i
    fin_cases i
    · simp [he]
    · exact le_trans (root_twist_bound_of_derivative_bound w δ ζ (a 3) h2 hap hζ h4) (truncated_coefficient_le w a 3)
    · simp [he]
    · exact le_trans (root_twist_bound_of_derivative_bound w δ ζ (a 1) h2 hap hζ h4) (truncated_coefficient_le w a 1)
  have hb : ∀ i j l, w (4 * (e i * exi_101 D (pro_100 ζ 2 a) j l)) ≤ f670928 D w a * n746359 w a ^ 3 := by
    intro i j l
    rw [← mul_assoc, map_mul]
    calc _ ≤ n746359 w a * (f670928 D w a * n746359 w a ^ 2) :=
          mul_le_mul' (five_dimensional_bracket i) (twisted_wronskian_valuation D w a ζ hζ hD hn j l)
      _ = f670928 D w a * n746359 w a ^ 3 := by rw [pow_succ' _ 2]; ac_rfl
  rw [complementary_minor_identity]
  rw [show ∀ x y z : F, 4 * (x - y + z) = 4 * x - 4 * y + 4 * z from fun x y z => by ring]
  exact Valuation.map_add_le _ (Valuation.map_sub_le _ (hb _ _ _) (hb _ _ _)) (hb _ _ _)

theorem twist_preserves_fiber_estimate {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ)
    (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (h4 : w (4 * δ ζ) ≤ 1) (hn : n746359 w a ≠ 0) :
    wei_130 D w δ a ≤ max (wei_130 D w δ (pro_100 ζ 2 a)) (f670928 D w a) := by
  have h1 := valuation_eq_one_of_pow_eq_neg_one w ζ hζ
  have hnb : n746359 w (pro_100 ζ 2 a) = n746359 w a := by
    simpa [exi_103, max_101] using sup_104 w a ζ hζ (2, false)
  have hk : ∀ k, exi_136 D w δ a ((![0, 3, 2, 1] : Fin 4 → Fin 4) k) ≤
      max (wei_130 D w δ (pro_100 ζ 2 a)) (f670928 D w a) := by
    intro k
    unfold exi_136
    refine le_trans (div_le_max_of_le_max_mul (y := w (m768693 D δ (pro_100 ζ 2 a) k)) (pow_ne_zero _ hn) ?_)
      (max_le_max ?_ le_rfl)
    · have id := twisted_minor_correction D δ a ζ hD k
      have hw : w (m768693 D δ a ((![0, 3, 2, 1] : Fin 4 → Fin 4) k)) =
          w (4 * row_100 D (pro_100 ζ 2 a)
            ![0, δ (ζ * a 3) - ζ * δ (a 3), 0, δ (ζ * a 1) - ζ * δ (a 1)] k -
            m768693 D δ (pro_100 ζ 2 a) k) := by
        rw [← id, add_sub_cancel_left, map_mul, map_pow, h1, one_pow, one_mul]
      rw [hw]
      refine le_trans (Valuation.map_sub _ _ _) ?_
      rw [max_comm]
      exact max_le_max le_rfl (twist_error_bound D w δ a ζ h2 hap hζ hD h4 hn k)
    · rw [← hnb]; exact balancing_value_le_evaluation w δ (pro_100 ζ 2 a) k
  show Finset.univ.sup (exi_136 D w δ a) ≤ _
  refine Finset.sup_le fun k _ => ?_
  have h_le_515 : k = (![0, 3, 2, 1] : Fin 4 → Fin 4) ((![0, 3, 2, 1] : Fin 4 → Fin 4) k) := by
    fin_cases k <;> rfl
  rw [h_le_515]
  exact hk _

lemma values_eq_max_of_eighth_power_close {F : Type} [Field F] (w : Valuation F Γ) (u v : F) (N : Γ)
    (hm : max (w u) (w v) = N) (hb : w (u ^ 8 - v ^ 8) < N ^ 8) : w u = N ∧ w v = N := by
  have hu : w u ≤ N := hm ▸ le_max_left _ _
  have wed_100 : w v ≤ N := hm ▸ le_max_right _ _
  rcases lt_or_eq_of_le hu with hu' | hu'
  · have hv' : w v = N := by
      rcases le_total (w u) (w v) with h | h
      · rwa [max_eq_right h] at hm
      · rw [max_eq_left h] at hm; exact absurd hm (ne_of_lt hu')
    have hlt : w (u ^ 8) < w (v ^ 8) := by
      rw [map_pow, map_pow, hv']; exact pow_lt_pow_left₀ hu' zero_le' (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ hlt, map_pow, hv'] at hb
    exact absurd hb (lt_irrefl _)
  · refine ⟨hu', ?_⟩
    rcases lt_or_eq_of_le wed_100 with hv' | hv'
    · have hlt : w (v ^ 8) < w (u ^ 8) := by
        rw [map_pow, map_pow, hu']; exact pow_lt_pow_left₀ hv' zero_le' (by norm_num)
      rw [Valuation.map_sub_eq_of_lt_left _ hlt, map_pow, hu'] at hb
      exact absurd hb (lt_irrefl _)
    · exact hv'

theorem equal_values_of_regular_fiber {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : Com_101 D c) (hr : measure_regular_on D w δ c)
    (hem : ¬ e721402 w c < 1) : ∀ i, w (c i) = n746359 w c := by
  have hn : n746359 w c ≠ 0 := valuation_factor_ne_zero w c hs.ne
  have h_loc_1568 := hr
  unfold measure_regular_on at h_loc_1568
  rw [if_neg hem] at h_loc_1568
  obtain ⟨h_loc_13543, hnb, _, _⟩ := h_loc_1568
  have h_loc_7207 : e721402 w c = 1 := le_antisymm (valuation_ratio_le_one w c) (not_lt.mp hem)
  have h_loc_17818 : max (w (c 0)) (w (c 1)) = n746359 w c := (div_eq_one_iff_eq hn).mp h_loc_7207
  have h_mem_1088 : max (w (c 2)) (w (c 3)) = n746359 w c := by
    unfold e721402 at h_loc_13543
    rw [valuation_size_transform] at h_loc_13543
    exact (div_eq_one_iff_eq hn).mp h_loc_13543
  have hb : w (loc_100 c) < n746359 w c ^ 8 := by
    unfold o097893 at hnb
    exact (div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))).mp hnb
  have hb01 : w (c 0 ^ 8 - c 1 ^ 8) < n746359 w c ^ 8 := hb
  have h_lt_1181 : w (c 3 ^ 8 - c 2 ^ 8) < n746359 w c ^ 8 := by
    rw [show c 3 ^ 8 - c 2 ^ 8 = -(c 0 ^ 8 - c 1 ^ 8) by linear_combination hs.eq,
      Valuation.map_neg]
    exact hb01
  obtain ⟨h0, h1⟩ := values_eq_max_of_eighth_power_close w _ _ _ h_loc_17818 hb01
  obtain ⟨h3, h2⟩ := values_eq_max_of_eighth_power_close w _ _ _ (by rw [max_comm]; exact h_mem_1088) h_lt_1181
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem generic_fiber_valuation_bound (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (lattice_period_condition_holds : Bou_100) (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (hs : Com_101 D c)
    (log_height_le_of_size_bound : ∀ i, w (c i) = n746359 w c) (hnb : o097893 w c < 1) (hmn : exi_136 D w δ c 2 < f670928 D w c) :
    w (valuation_center_1 D δ c) ≤ f670928 D w c ^ 2 := by
  have hn : n746359 w c ≠ 0 := valuation_factor_ne_zero w c hs.ne
  have hnp : 0 < n746359 w c := zero_lt_iff.mpr hn
  have h_le_6587 : (2 : F) ≠ 0 := by
    have e : algebraMap K F 2 = 2 := map_ofNat _ 2
    rw [← e]; exact (map_ne_zero _).mpr two_ne_zero
  have h3 : w (c 3) = n746359 w c := log_height_le_of_size_bound 3
  have hc3 : c 3 ≠ 0 := hs.ne 3
  have hN : w (c 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr hc3
  obtain ⟨h, h_le_3732⟩ : ∃ h, c 1 = c 3 * h := ⟨c 1 / c 3, by field_simp⟩
  have h_ne_zero_782 : h ≠ 0 := by rintro rfl; exact hs.ne 1 (by rw [h_le_3732, mul_zero])
  obtain ⟨A, h_ne_zero_861⟩ : ∃ A, c 0 = c 3 * (h * A) := ⟨c 0 / (c 3 * h), by field_simp⟩
  have h_loc_7383 : w (c 1) = w (c 3) * w h := by rw [h_le_3732, map_mul]
  have h_loc_10284 : w h = 1 := by
    have e : w (c 3) * w h = w (c 3) * 1 := by rw [← h_loc_7383, mul_one, log_height_le_of_size_bound 1, h3]
    exact mul_left_cancel₀ hN e
  have hA : w A = 1 := by
    have e : w (c 3) * w h * w A = w (c 3) * w h * 1 := by
      have e0 : w (c 0) = w (c 1) := by rw [log_height_le_of_size_bound 0, log_height_le_of_size_bound 1]
      rw [h_ne_zero_861, h_le_3732, map_mul, map_mul, map_mul, ← mul_assoc] at e0
      rw [mul_one]; exact e0
    exact mul_left_cancel₀ (mul_ne_zero hN ((Valuation.ne_zero_iff w).mpr h_ne_zero_782)) e
  have h_loc_3933 : A ^ 8 - 1 = loc_100 c / (c 3 * h) ^ 8 := by
    unfold loc_100; rw [h_ne_zero_861, h_le_3732]; field_simp
  have hne_106 : A ^ 8 - 1 ≠ 0 := by
    rw [h_loc_3933]; refine div_ne_zero ?_ (pow_ne_zero _ (mul_ne_zero hc3 h_ne_zero_782))
    unfold loc_100; exact sub_ne_zero.mpr hs.off.1
  have h_loc_20418 : w (A ^ 8 - 1) < 1 := by
    have h_lt_1298 := hnb
    unfold o097893 at h_lt_1298
    rw [h_loc_3933, map_div₀, map_pow, ← h_le_3732, log_height_le_of_size_bound 1]
    exact h_lt_1298
  have h_loc_9086 : valuation_center_1 D δ c =
      D h * (δ (h ^ 8 * (A ^ 8 - 1)) * D h - δ h * D (h ^ 8 * (A ^ 8 - 1))) / (2 * h ^ 6) := by
    have hg : loc_100 c / c 3 ^ 8 = h ^ 8 * (A ^ 8 - 1) := by
      unfold loc_100; rw [h_ne_zero_861, h_le_3732]; field_simp
    have hq : c 1 / c 3 = h := by rw [h_le_3732]; field_simp
    unfold valuation_center_1 symbol lam exi_101
    rw [hg, hq]
    unfold loc_100
    rw [h_ne_zero_861, h_le_3732, Derivation.leibniz D (c 3) h]
    simp only [smul_eq_mul]
    field_simp
    ring
  have hT : w (D h) ≤ f670928 D w c := by
    have e : exi_101 D c 3 1 = c 3 ^ 2 * D h := by
      unfold exi_101; rw [h_le_3732, Derivation.leibniz D (c 3) h]; simp only [smul_eq_mul]; ring
    have hp := valuation_entry_le_factor_mul_norm_sq (D := D) w c hn 3 1
    rw [e, map_mul, map_pow, h3, mul_comm (f670928 D w c)] at hp
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 2 hn))).mp hp
  have h_loc_23 : w (D (h * A)) ≤ f670928 D w c := by
    have e : exi_101 D c 3 0 = c 3 ^ 2 * D (h * A) := by
      unfold exi_101; rw [h_ne_zero_861, Derivation.leibniz D (c 3) (h * A)]; simp only [smul_eq_mul]; ring
    have hp := valuation_entry_le_factor_mul_norm_sq (D := D) w c hn 3 0
    rw [e, map_mul, map_pow, h3, mul_comm (f670928 D w c)] at hp
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 2 hn))).mp hp
  have hY : w (4 * (δ (h * A) * D h - δ h * D (h * A))) ≤ w h * f670928 D w c := by
    have h_loc_6389 : c 3 ^ 3 * (4 * (δ (h * A) * D h - δ h * D (h * A))) = -(m768693 D δ c 2) -
        4 * c 3 ^ 2 * ((δ (c 3 * (h * A)) - c 3 * δ (h * A) - h * A * δ (c 3)) * D h -
          (δ (c 3 * h) - c 3 * δ h - h * δ (c 3)) * D (h * A)) := by
      unfold m768693
      rw [coefficient_det_third]
      simp only [Function.comp_apply]
      unfold exi_101
      rw [h_ne_zero_861, h_le_3732, Derivation.leibniz D (c 3) (h * A), Derivation.leibniz D (c 3) h]
      simp only [smul_eq_mul]
      ring
    have hmi : w (m768693 D δ c 2) ≤ w (c 3) ^ 3 * (w h * f670928 D w c) := by
      have e : w (m768693 D δ c 2) = exi_136 D w δ c 2 * n746359 w c ^ 3 := by
        unfold exi_136; rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
      rw [e, h3, mul_comm, h_loc_10284, one_mul]; exact mul_le_mul' le_rfl hmn.le
    have finite_prime_condition_of_max_valuation_diff := leibniz_error_bound w δ hap (c 3) (h * A)
    have integral_polynomial_hypothesis_of_aux_conditions := leibniz_error_bound w δ hap (c 3) h
    have exists_norm_reduction : w 2 ≤ 1 := h2.le
    have h_ne_zero_401 : w 4 ≤ 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' exists_norm_reduction exists_norm_reduction
    have hwu : w (h * A) = w h := by rw [map_mul, hA, mul_one]
    rw [hwu] at finite_prime_condition_of_max_valuation_diff
    have h_mem_588 : w (4 * c 3 ^ 2 * ((δ (c 3 * (h * A)) - c 3 * δ (h * A) - h * A * δ (c 3)) * D h -
        (δ (c 3 * h) - c 3 * δ h - h * δ (c 3)) * D (h * A))) ≤
        w (c 3) ^ 3 * (w h * f670928 D w c) := by
      rw [map_mul, map_mul, map_pow]
      have combine_arithmetic_bounds : w ((δ (c 3 * (h * A)) - c 3 * δ (h * A) - h * A * δ (c 3)) * D h -
          (δ (c 3 * h) - c 3 * δ h - h * δ (c 3)) * D (h * A)) ≤
          w 2 * (w (c 3) * w h) * f670928 D w c := by
        apply Valuation.map_sub_le
        · rw [map_mul]; exact mul_le_mul' finite_prime_condition_of_max_valuation_diff hT
        · rw [map_mul]; exact mul_le_mul' integral_polynomial_hypothesis_of_aux_conditions h_loc_23
      calc w 4 * w (c 3) ^ 2 * _ ≤ 1 * w (c 3) ^ 2 * (1 * (w (c 3) * w h) * f670928 D w c) :=
            mul_le_mul' (mul_le_mul' h_ne_zero_401 le_rfl) (le_trans combine_arithmetic_bounds
              (mul_le_mul' (mul_le_mul' exists_norm_reduction le_rfl) le_rfl))
        _ = w (c 3) ^ 3 * (w h * f670928 D w c) := by
            rw [one_mul, one_mul, show w (c 3) ^ 3 = w (c 3) ^ 2 * w (c 3) from pow_succ _ 2]
            ac_rfl
    have szp_100 : w (c 3 ^ 3 * (4 * (δ (h * A) * D h - δ h * D (h * A)))) ≤
        w (c 3) ^ 3 * (w h * f670928 D w c) := by
      rw [h_loc_6389]
      exact Valuation.map_sub_le _ (by rw [Valuation.map_neg]; exact hmi) h_mem_588
    rw [map_mul, map_pow] at szp_100
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 3 hN))).mp szp_100
  have hbound := half_eighth_power_error_bound D w δ hap h2 h_le_6587 ((lattice_period_condition_holds K F w δ h2 hap).2) h A h_ne_zero_782 hA h_loc_20418
    (f670928 D w c) hT hY
  rw [← h_loc_9086, h_loc_10284, one_mul] at hbound
  exact hbound

lemma correspondence_root_estimate (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)
    (ζ : F) (lattice_period_condition_holds : Bou_100) (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (hn : n746359 w a ≠ 0) (q : Fin 3 × Bool) :
    wei_130 D w δ a ≤ max (wei_130 D w δ (exi_103 a ζ q)) (f670928 D w a) := by
  obtain ⟨i, s⟩ := q
  have h_le_8100 : wei_130 D w δ (exi_103 a ζ (i, s)) = wei_130 D w δ (pro_100 ζ i a) := by
    cases s
    · simp only [exi_103, max_101, Bool.false_eq_true, ite_false]
    · simp only [exi_103, max_101, ite_true]
      exact evaluation_swap w δ _
  rw [h_le_8100]
  fin_cases i
  · exact le_max_left _ _
  · rw [show ((⟨1, by decide⟩ : Fin 3)) = 1 from rfl, swap_preserves_reciprocal_estimate D w δ a ζ]
    exact le_max_left _ _
  · exact twist_preserves_fiber_estimate D w δ a ζ h2 hap hζ hD (root_error_scaled_le_one K F w δ ζ lattice_period_condition_holds h2 hap hζ) hn

lemma fiber_relations_valuation_bound (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (lattice_period_condition_holds : Bou_100) (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (hs : Com_101 D c) (hr : measure_regular_on D w δ c)
    (hem : ¬ e721402 w c < 1) :
    w (valuation_center_1 D δ c) ^ 2 ≤ max (max ((o153732 D w c * f670928 D w c) ^ 2) (p531163 D w c)) (f670928 D w c ^ 4) := by
  have log_height_le_of_size_bound := equal_values_of_regular_fiber D w δ c hs hr hem
  have h_loc_1568 := hr
  unfold measure_regular_on at h_loc_1568
  rw [if_neg hem] at h_loc_1568
  obtain ⟨_, hnb, _, hjm⟩ := h_loc_1568
  have hmn : exi_136 D w δ c 2 < f670928 D w c := lt_of_le_of_lt (balancing_value_le_evaluation w δ c 2) hjm
  have hE := generic_fiber_valuation_bound K F D w δ c lattice_period_condition_holds h2 hap hs log_height_le_of_size_bound hnb hmn
  calc w (valuation_center_1 D δ c) ^ 2 ≤ (f670928 D w c ^ 2) ^ 2 := pow_le_pow_left' hE 2
    _ = f670928 D w c ^ 4 := by rw [← pow_mul]
    _ ≤ _ := le_max_right _ _

end IntermediateValuation


theorem transformed_fiber_local_bound (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : Com_101 D a) (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice)
    (hlo_118 : ¬ ∃ q, measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q))
    (h_loc_13445 : measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q))
    (h_le_3797 : ¬ e721402 (S.w d) (exi_103 a (algebraMap K F z) q) < 1) (hn : ¬ o097893 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1) :
    eta_100 (valuation_parameter_1 D (S.w d) (S.δ d) a (algebraMap K F z)) = eta_100 (valuation_parameter_1 D S.wei_121 S.δ0 a (algebraMap K F z)) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have int_109 : ∀ g, Z (S.wei_121 g) := fun g => mem_order_kernel_of_order_zero (S.sum_compl_eq_zero_1 g)
  have H : ∀ g, L (S.w d g) = L (S.wei_121 g) := fun g =>
    linear_value_eq (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.wei_121 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h_loc_17252 : S.w d 2 < 1 := lt_of_map_lt (by
    rw [H, map_one]; simpa using strict_mono_on_l (int_109 2) one_satisfies_condition h2)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc' : ∀ g, S.wei_121 (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.wei_121 2 * S.wei_121 g := fun g => by
    have := hφ g
    rw [Nat.cast_ofNat] at this
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact this
  have h_loc_9582 : (8 : F) ≠ 0 := by
    have e : (8 : F) = algebraMap K F 8 := (map_ofNat (algebraMap K F) 8).symm
    rw [e, Ne, map_eq_zero_iff _ (algebraMap K F).injective]; norm_num
  set c := exi_103 a (algebraMap K F z) q with h_arg_12545
  have hs : Com_101 D c := (h_le_3895 K F D S.wei_121 S.δ0 a _ h2 S.mul_vec_projection hζ ha q).1
  have hnA : n746359 S.wei_121 a ≠ 0 := valuation_factor_ne_zero _ a ha.ne
  have hnc : n746359 S.wei_121 c ≠ 0 := valuation_factor_ne_zero _ _ hs.ne
  have hxd : valuation_parameter_1 D (S.w d) (S.δ d) a (algebraMap K F z) = distinguished_value_1 D (S.w d) (S.δ d) c :=
    ((h_le_3895 K F D (S.w d) (S.δ d) a _ h_loc_17252 (S.ap d) hζ ha q).2 h_loc_13445).1
  have h_lt_171 : e721402 (S.w d) c = 1 := le_antisymm (valuation_ratio_le_one _ _) (not_lt.mp h_le_3797)
  have h_loc_21051 := h_loc_13445
  unfold measure_regular_on at h_loc_21051
  rw [if_neg h_le_3797] at h_loc_21051
  obtain ⟨h_arg_14716, h_loc_4244, h_loc_23304, h_arg_4980⟩ := h_loc_21051
  have h_loc_1940 : ¬ ∃ q', e721402 S.wei_121 (exi_103 a (algebraMap K F z) q') < 1 := by
    rintro ⟨q', hq'⟩
    have h_lt_760 : e721402 (S.w d) (exi_103 a (algebraMap K F z) q') < 1 := lt_of_map_lt (by
      rw [level_eq_of_valuation_level_eq _ _ H, map_one]; simpa using strict_mono_on_l (valuation_tuple_satisfies_relation _ int_109 _) one_satisfies_condition hq')
    exact absurd (fiber_relations_reindex_2 (S.w d) a _ hζ h_loc_9582 (valuation_factor_ne_zero _ a ha.ne) q q' hs h_lt_171 h_arg_14716 h_lt_760)
      (not_le.mpr h_loc_23304)
  have h_ne_zero_364 : e721402 S.wei_121 c = 1 := by
    refine le_antisymm (valuation_ratio_le_one _ _) (not_lt.mp fun h => ?_)
    have := strict_mono_on_l (valuation_tuple_satisfies_relation _ int_109 _) one_satisfies_condition h
    rw [← level_eq_of_valuation_level_eq _ _ H, h_lt_171] at this; exact lt_irrefl _ this
  have h_ne_zero_1225 : o097893 S.wei_121 c = 1 := by
    refine le_antisymm (not_lt.mp fun h => ?_) (not_lt.mp hn)
    have h1 := strict_mono_on_l one_satisfies_condition (normalized_tuple_condition _ int_109 _) h
    have h3 := monotone_on_unit_interval h_loc_4244.le
    rw [tuple_log_value_congr _ _ H] at h3
    exact absurd h3 (not_le.mpr h1)
  have h4 : S.wei_121 4 ≤ 1 := by
    have finite_prime_condition_of_max_valuation_diff : (4 : F) = 2 * 2 := by norm_num
    rw [finite_prime_condition_of_max_valuation_diff, map_mul]; exact mul_le_one' h2.le h2.le
  have h_loc_17620 : p531163 D S.wei_121 c = f670928 D S.wei_121 c ^ 4 := by
    unfold p531163
    rw [h_ne_zero_1225, h_ne_zero_364]
    simp only [one_pow, mul_one, max_eq_left h4, div_one]
  have hep := derivative_height_reindex (D := D) S.wei_121 a _ hζ hD q
  have h_le_4252 : L (wei_130 D S.wei_121 S.δ0 a) ≤ L (f670928 D S.wei_121 a) := by
    have e1 := IntermediateValuation.correspondence_root_estimate K F D S.wei_121 S.δ0 a _ lattice_period_condition_holds h2 S.mul_vec_projection hζ hD hnA q
    have e2 := reciprocal_derivation_bound S.wei_121 (S.δ d) S.δ0 (-φ) hc' c hnc
    have spe_100 : L (wei_130 D S.wei_121 (S.δ d) c) ≤ L (f670928 D S.wei_121 c) := by
      rw [← evaluation_log_congr _ _ H, ← quadruple_value_congr _ _ H]; exact monotone_on_unit_interval h_arg_4980.le
    rw [hep] at e2 spe_100
    have h_loc_20698 : S.wei_121 8 ≤ 1 := (valuation_eight_lt_one _ h2).le
    refine le_trans (monotone_on_unit_interval e1) ?_
    rw [map_max_1]; refine max_le ?_ le_rfl
    refine le_trans (monotone_on_unit_interval e2) ?_
    rw [map_max_1]; exact max_le spe_100 (monotone_on_unit_interval (mul_le_of_le_one_left zero_le h_loc_20698))
  have polynomial_data_16 := IntermediateValuation.fiber_relations_valuation_bound K F D (S.w d) (S.δ d) c lattice_period_condition_holds h_loc_17252 (S.ap d) hs h_loc_13445 h_le_3797
  have submodule_criterion_eq : L (f670928 D (S.w d) c ^ 4) = L (f670928 D S.wei_121 a) ^ 4 := by
    rw [map_pow, quadruple_value_congr _ _ H, hep]
  have hB : L (p531163 D (S.w d) c) = L (f670928 D S.wei_121 a) ^ 4 := by
    rw [differential_value_projection_congr _ _ H, h_loc_17620, map_pow, hep]
  have hA : L ((o153732 D (S.w d) c * f670928 D (S.w d) c) ^ 2) ≤ L (f670928 D S.wei_121 a) ^ 4 := by
    have e := monotone_on_unit_interval h_loc_23304.le
    rw [matrix_weight_congr_1 _ _ H, quadruple_value_congr _ _ H, hep] at e
    rw [map_pow, map_mul, matrix_weight_congr_1 _ _ H, quadruple_value_congr _ _ H, hep]
    calc (L (o153732 D S.wei_121 c) * L (f670928 D S.wei_121 a)) ^ 2 ≤ (L (f670928 D S.wei_121 a) * L (f670928 D S.wei_121 a)) ^ 2 :=
          pow_le_pow_left₀ zero_le (mul_le_mul_left e _) 2
      _ = L (f670928 D S.wei_121 a) ^ 4 := by rw [← sq, ← pow_mul]
  have hC : L (S.w d (valuation_center_1 D (S.δ d) c) ^ 2) ≤ L (f670928 D S.wei_121 a) ^ 4 := by
    refine le_trans (monotone_on_unit_interval polynomial_data_16) ?_
    rw [map_max_1, map_max_1, hB, submodule_criterion_eq]
    exact max_le (max_le hA le_rfl) le_rfl
  rw [hxd]
  unfold valuation_parameter_1
  rw [dif_neg hlo_118, dif_neg h_loc_1940]
  apply first_coordinate_eq
  rw [map_pow, map_max_1, max_eq_left h_le_4252]
  unfold distinguished_value_1
  rw [if_pos (by rw [h_lt_171, one_pow]; exact h_loc_4244), map_max_1, map_max_1, hB]
  exact le_antisymm (max_le (max_le hA le_rfl) hC) (le_trans (le_max_right _ _) (le_max_left _ _))

lemma approx_derivation_zero {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ) :
    δ 0 = 0 := by
  have := hap.mul 0 0
  simpa using this

lemma derivation_one_le_two {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ) :
    w (δ 1) ≤ w 2 := by
  have := hap.mul 1 1
  simp only [one_mul, map_one, mul_one, Nat.cast_ofNat] at this
  rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at this

lemma derivation_neg_one_le_two {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : WeightedFiberEstimate 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h := hap.add 1 (-1)
  simp only [add_neg_cancel, approx_derivation_zero w δ hap, Valuation.map_neg, map_one, max_self,
    mul_one, Nat.cast_ofNat] at h
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ (derivation_one_le_two w δ hap))
  rw [Valuation.map_neg]; exact h

lemma subtraction_rule_error_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ)
    (g h : F) : w (δ (g - h) - δ g + δ h) ≤ w 2 * max (w g) (w h) := by
  have h1 := hap.add g (-h)
  have h2 := hap.mul (-1) h
  rw [Valuation.map_neg, Nat.cast_ofNat] at h1
  rw [Valuation.map_neg, map_one, one_mul, Nat.cast_ofNat, show (-1 : F) * h = -h by ring] at h2
  have e : δ (g - h) - δ g + δ h = (δ (g + -h) - δ g - δ (-h)) +
      ((δ (-h) - -1 * δ h - h * δ (-1)) + h * δ (-1)) := by rw [← sub_eq_add_neg]; ring
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le h1 ?_)
  refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans h2 ?_) ?_)
  · exact mul_le_mul_right (le_max_right _ _) _
  · rw [map_mul, mul_comm]
    exact mul_le_mul' (derivation_neg_one_le_two w δ hap) (le_max_right _ _)

lemma successor_power_derivative_error {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ)
    (x : F) (n : ℕ) : w (δ (x ^ (n + 1)) - ((n : F) + 1) * x ^ n * δ x) ≤ w 2 * w x ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := hap.mul x (x ^ (n + 1))
    simp only [Nat.cast_ofNat, map_pow] at hm
    have e : δ (x ^ (n + 1 + 1)) - ((((n + 1 : ℕ) : F)) + 1) * x ^ (n + 1) * δ x =
        (δ (x * x ^ (n + 1)) - x * δ (x ^ (n + 1)) - x ^ (n + 1) * δ x) +
        x * (δ (x ^ (n + 1)) - ((n : F) + 1) * x ^ n * δ x) := by
      rw [← pow_succ']; push_cast; ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · refine le_trans hm (le_of_eq ?_); rw [pow_succ' (w x) (n + 1)]
    · rw [map_mul]
      calc w x * _ ≤ w x * (w 2 * w x ^ (n + 1)) := mul_le_mul_right ih _
        _ = _ := by rw [pow_succ' (w x) (n + 1)]; exact mul_left_comm _ _ _

lemma root_error_mul_four_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) (h_le_6587 : w 2 ≠ 0) : w 4 * w (δ ζ) ≤ 1 := by
  have hp := successor_power_derivative_error w δ hap ζ 7
  rw [show (7 + 1 : ℕ) = 8 from rfl, hζ, valuation_eq_one_of_pow_eq_neg_one w ζ hζ, one_pow, mul_one] at hp
  have h_loc_9582 : w (8 * ζ ^ 7 * δ ζ) ≤ w 2 := by
    have e : 8 * ζ ^ 7 * δ ζ = δ (-1) - (δ (-1) - ((7 : ℕ) + 1 : F) * ζ ^ 7 * δ ζ) := by
      push_cast; ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le (derivation_neg_one_le_two w δ hap) hp)
  rw [map_mul, map_mul, map_pow, valuation_eq_one_of_pow_eq_neg_one w ζ hζ, one_pow, mul_one, valuation_eight_eq_mul] at h_loc_9582
  have : w 2 * (w 4 * w (δ ζ)) ≤ w 2 * 1 := by
    rw [mul_one]
    calc w 2 * (w 4 * w (δ ζ)) = w 4 * w 2 * w (δ ζ) := by rw [mul_comm (w 4) (w 2), mul_assoc]
      _ ≤ _ := h_loc_9582
  exact le_of_mul_le_mul_left this (zero_lt_iff.mpr h_le_6587)

lemma quotient_rule_error_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ)
    (u v : F) (wed_100 : v ≠ 0) :
    w (δ (u / v) - (v * δ u - u * δ v) / v ^ 2) ≤ w 2 * w (u / v) := by
  have hm := hap.mul (u / v) v
  rw [Nat.cast_ofNat, div_mul_cancel₀ u wed_100] at hm
  generalize δ (u / v) = t at hm ⊢
  have e : t - (v * δ u - u * δ v) / v ^ 2 = -(δ u - u / v * δ v - v * t) / v := by
    field_simp; ring
  rw [e, map_div₀, Valuation.map_neg,
    div_le_iff₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr wed_100))]
  refine le_trans hm (le_of_eq ?_)
  rw [mul_assoc]

lemma normalized_minor_le_invariant {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (c : Fin 4 → F) (hN : n746359 w c ≠ 0) (hu : ∀ i, w (c i) = n746359 w c)
    (i j k : Fin 4) : w (exi_101 D c i j / c k ^ 2) ≤ f670928 D w c := by
  rw [map_div₀, map_pow, hu, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hN))]
  exact valuation_entry_le_factor_mul_norm_sq w c hN i j

lemma uniform_fiber_estimate {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ) (h2 : w 2 ≤ 1) (h_le_6587 : w 2 ≠ 0)
    (c : Fin 4 → F) (hs : Com_101 D c) (hu : ∀ i, w (c i) = n746359 w c) :
    w (valuation_center_1 D δ c) ≤ f670928 D w c * max (exi_136 D w δ c 2) (f670928 D w c) := by
  have eva_108 := hs.ne
  have hN : n746359 w c ≠ 0 := valuation_factor_ne_zero w c eva_108
  have hbe : loc_100 c ≠ 0 := sub_ne_zero.mpr hs.off.1
  have h0 := eva_108 0
  have h1 := eva_108 1
  have h3 := eva_108 3
  have two : (2 : F) ≠ 0 := fun h => h_le_6587 (by rw [h, map_zero])
  have hG : loc_100 c / c 3 ^ 8 = (c 0 / c 3) ^ 8 - (c 1 / c 3) ^ 8 := by
    rw [loc_100]; field_simp
  have hlo_117 : D (c 1 / c 3) = exi_101 D c 3 1 / c 3 ^ 2 := by
    rw [Derivation.leibniz_div]; simp only [exi_101, smul_eq_mul]; field_simp
  have hne_103 : D (c 0 / c 3) = exi_101 D c 3 0 / c 3 ^ 2 := by
    rw [Derivation.leibniz_div]; simp only [exi_101, smul_eq_mul]; field_simp
  have h_le_4780 : D (loc_100 c / c 3 ^ 8) =
      8 * (c 0 / c 3) ^ 7 * D (c 0 / c 3) - 8 * (c 1 / c 3) ^ 7 * D (c 1 / c 3) := by
    rw [hG, map_sub, Derivation.leibniz_pow, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    norm_num
    ring
  have hE : valuation_center_1 D δ c = lam D c * c 3 ^ 5 / (2 * c 1 ^ 5) *
      (δ (loc_100 c / c 3 ^ 8) * D (c 1 / c 3) - δ (c 1 / c 3) * D (loc_100 c / c 3 ^ 8)) := by
    unfold valuation_center_1 symbol
    generalize δ (loc_100 c / c 3 ^ 8) = bounded_relation_complexity_comp
    generalize D (loc_100 c / c 3 ^ 8) = affine_lie_arithmetic_point_transfer
    generalize δ (c 1 / c 3) = exists_gl_of_dyadic_inverse
    generalize D (c 1 / c 3) = derivation_y_eq
    field_simp
    try ring
  have differential_lie_comparison_sigma : w (c 0 / c 3) = 1 := by rw [map_div₀, hu, hu, div_self hN]
  have coordinate_exponent_2 : w (c 1 / c 3) = 1 := by rw [map_div₀, hu, hu, div_self hN]
  have number_field_polynomial_4 : w (δ (loc_100 c / c 3 ^ 8) - (8 * (c 0 / c 3) ^ 7 * δ (c 0 / c 3) -
      8 * (c 1 / c 3) ^ 7 * δ (c 1 / c 3))) ≤ w 2 := by
    rw [hG]
    have p1 := successor_power_derivative_error w δ hap (c 0 / c 3) 7
    have p2 := successor_power_derivative_error w δ hap (c 1 / c 3) 7
    have s := subtraction_rule_error_bound w δ hap ((c 0 / c 3) ^ 8) ((c 1 / c 3) ^ 8)
    rw [show (7 + 1 : ℕ) = 8 from rfl, differential_lie_comparison_sigma, one_pow, mul_one] at p1
    rw [show (7 + 1 : ℕ) = 8 from rfl, coordinate_exponent_2, one_pow, mul_one] at p2
    rw [map_pow, map_pow, differential_lie_comparison_sigma, coordinate_exponent_2, one_pow, max_self, mul_one] at s
    have e : δ ((c 0 / c 3) ^ 8 - (c 1 / c 3) ^ 8) - (8 * (c 0 / c 3) ^ 7 * δ (c 0 / c 3) -
        8 * (c 1 / c 3) ^ 7 * δ (c 1 / c 3)) =
        (δ ((c 0 / c 3) ^ 8 - (c 1 / c 3) ^ 8) - δ ((c 0 / c 3) ^ 8) + δ ((c 1 / c 3) ^ 8)) +
        (δ ((c 0 / c 3) ^ 8) - (((7 : ℕ) : F) + 1) * (c 0 / c 3) ^ 7 * δ (c 0 / c 3)) -
        (δ ((c 1 / c 3) ^ 8) - (((7 : ℕ) : F) + 1) * (c 1 / c 3) ^ 7 * δ (c 1 / c 3)) := by
      push_cast; ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _)
      (max_le (le_trans (Valuation.map_add _ _ _) (max_le s p1)) p2)
  have double_block_equiv_1 := quotient_rule_error_bound w δ hap (c 0) (c 3) h3
  have specialize_rename_eq_aeval := quotient_rule_error_bound w δ hap (c 1) (c 3) h3
  rw [differential_lie_comparison_sigma, mul_one] at double_block_equiv_1
  rw [coordinate_exponent_2, mul_one] at specialize_rename_eq_aeval
  have hQ : δ (loc_100 c / c 3 ^ 8) * D (c 1 / c 3) - δ (c 1 / c 3) * D (loc_100 c / c 3 ^ 8) =
      (δ (loc_100 c / c 3 ^ 8) - (8 * (c 0 / c 3) ^ 7 * δ (c 0 / c 3) -
        8 * (c 1 / c 3) ^ 7 * δ (c 1 / c 3))) * (exi_101 D c 3 1 / c 3 ^ 2) +
      8 * (c 0 / c 3) ^ 7 *
        ((δ (c 0 / c 3) - (c 3 * δ (c 0) - c 0 * δ (c 3)) / c 3 ^ 2) * (exi_101 D c 3 1 / c 3 ^ 2) -
         (δ (c 1 / c 3) - (c 3 * δ (c 1) - c 1 * δ (c 3)) / c 3 ^ 2) * (exi_101 D c 3 0 / c 3 ^ 2)) -
      2 * (c 0 / c 3) ^ 7 * m768693 D δ c 2 / c 3 ^ 3 := by
    rw [h_le_4780, hne_103, hlo_117]
    unfold m768693
    rw [coefficient_det_third]
    simp only [Function.comp, exi_101]
    generalize δ (loc_100 c / c 3 ^ 8) = bounded_relation_complexity_comp
    generalize δ (c 0 / c 3) = has_deriv_at_linear_exp_action
    generalize δ (c 1 / c 3) = exists_gl_of_dyadic_inverse
    field_simp
    ring
  have h_loc_20089 := normalized_minor_le_invariant (D := D) w c hN hu 3 1 3
  have h_loc_17730 := normalized_minor_le_invariant (D := D) w c hN hu 3 0 3
  have h_loc_9582 : w (8 : F) ≤ 1 := by
    rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]; exact pow_le_one₀ zero_le h2
  set M := max (exi_136 D w δ c 2) (f670928 D w c) with hM
  have h_le_4838 : f670928 D w c ≤ M := le_max_right _ _
  have hQb : w (δ (loc_100 c / c 3 ^ 8) * D (c 1 / c 3) - δ (c 1 / c 3) * D (loc_100 c / c 3 ^ 8)) ≤
      w 2 * M := by
    rw [hQ]
    refine le_trans (Valuation.map_sub _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
      (max_le ?_ ?_)) ?_)
    · rw [map_mul]; exact mul_le_mul' number_field_polynomial_4 (le_trans h_loc_20089 h_le_4838)
    · rw [map_mul, map_mul, map_pow, differential_lie_comparison_sigma, one_pow, mul_one]
      refine le_trans (mul_le_of_le_one_left zero_le h_loc_9582) ?_
      refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
      · rw [map_mul]; exact mul_le_mul' double_block_equiv_1 (le_trans h_loc_20089 h_le_4838)
      · rw [map_mul]; exact mul_le_mul' specialize_rename_eq_aeval (le_trans h_loc_17730 h_le_4838)
    · rw [map_div₀, map_mul, map_mul, map_pow, differential_lie_comparison_sigma, one_pow, mul_one, map_pow, hu, mul_div_assoc]
      exact mul_le_mul_right (le_max_left _ _) _
  rw [hE, map_mul, map_div₀, map_mul, map_mul, map_pow, map_pow, hu, hu,
    mul_comm (w 2), div_mul_eq_div_div, mul_div_cancel_right₀ _ (pow_ne_zero _ hN),
    div_mul_eq_mul_div, mul_div_assoc]
  have homogeneous_pred : w (lam D c) ≤ f670928 D w c := by
    unfold lam
    rw [map_div₀, map_mul, hu, hu, div_le_iff₀ (zero_lt_iff.mpr (mul_ne_zero hN hN)), ← sq]
    exact valuation_entry_le_factor_mul_norm_sq w c hN 3 1
  have hq : w (δ (loc_100 c / c 3 ^ 8) * D (c 1 / c 3) - δ (c 1 / c 3) * D (loc_100 c / c 3 ^ 8)) / w 2
      ≤ M := by
    rw [div_le_iff₀ (zero_lt_iff.mpr h_le_6587), mul_comm M]; exact hQb
  exact mul_le_mul' homogeneous_pred hq

lemma valuation_eq_of_unit_mul {F : Type} [Field F] (w : Valuation F Γ) (X Y u : F) (hu : w u = 1)
    (h : X = u * Y) : w X = w Y := by
  rw [h, map_mul, hu, one_mul]

lemma wronskian_scaled_permutation {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (a b t : Fin 4 → F) (π : Fin 4 → Fin 4) (h_loc_9617 : ∀ i, D (t i) = 0)
    (hb : ∀ i, b i = t i * a (π i)) (i j : Fin 4) :
    exi_101 D b i j = t i * t j * exi_101 D a (π i) (π j) := by
  simp only [exi_101, hb, Derivation.leibniz, h_loc_9617, smul_eq_mul, mul_zero, add_zero]
  ring

lemma involutive_reindex_invariance {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a b t : Fin 4 → F) (π : Fin 4 → Fin 4) (hπ : ∀ i, π (π i) = i)
    (h_loc_9617 : ∀ i, D (t i) = 0) (hwt : ∀ i, w (t i) = 1) (hb : ∀ i, b i = t i * a (π i))
    (hn : n746359 w b = n746359 w a) : f670928 D w b = f670928 D w a := by
  have hw : ∀ i j, w (exi_101 D b i j) = w (exi_101 D a (π i) (π j)) := by
    intro i j
    rw [wronskian_scaled_permutation a b t π h_loc_9617 hb, map_mul, map_mul, hwt, hwt, one_mul, one_mul]
  unfold f670928
  rw [hn]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => by
      rw [hw]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D a q.1 q.2))
        (Finset.mem_univ (π q.1, π q.2))
  · exact Finset.sup_le fun q _ => by
      have : w (exi_101 D a q.1 q.2) = w (exi_101 D b (π q.1) (π q.2)) := by rw [hw, hπ, hπ]
      rw [this]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D b q.1 q.2))
        (Finset.mem_univ (π q.1, π q.2))

lemma exists_involutive_coordinate_twist {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (a : Fin 4 → F) (i : Fin 3) :
    ∃ (t : Fin 4 → F) (π : Fin 4 → Fin 4), (∀ j, π (π j) = j) ∧ (∀ j, D (t j) = 0) ∧
      (∀ j, w (t j) = 1) ∧ ∀ j, pro_100 ζ i a j = t j * a (π j) := by
  have h1 := valuation_eq_one_of_pow_eq_neg_one w ζ hζ
  fin_cases i
  · refine ⟨![1, 1, 1, 1], ![0, 1, 2, 3], ?_, ?_, ?_, ?_⟩ <;> intro j <;> fin_cases j <;>
      simp [pro_100]
  · refine ⟨![1, 1, 1, 1], ![0, 2, 1, 3], ?_, ?_, ?_, ?_⟩ <;> intro j <;> fin_cases j <;>
      simp [pro_100]
  · refine ⟨![1, ζ, 1, ζ], ![0, 3, 2, 1], ?_, ?_, ?_, ?_⟩ <;> intro j <;> fin_cases j <;>
      simp [pro_100, hD, h1]

lemma fiber_transform_preserves_derivative_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : f670928 D w (exi_103 a ζ q) = f670928 D w a := by
  have hf : f670928 D w (pro_100 ζ q.1 a) = f670928 D w a := by
    obtain ⟨t, π, hπ, h_loc_9617, hwt, hb⟩ := exists_involutive_coordinate_twist D w ζ hζ hD a q.1
    refine involutive_reindex_invariance w a _ t π hπ h_loc_9617 hwt hb ?_
    have := sup_104 w a ζ hζ (q.1, false)
    simpa [exi_103, max_101] using this
  obtain ⟨i, s⟩ := q
  cases s
  · simpa [exi_103, max_101] using hf
  · simp only [exi_103, max_101, ite_true]; rw [quadruple_invariant_scale]; exact hf

lemma coefficient_det_add {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (a e f : Fin 4 → F) (k : Fin 4) :
    row_100 D a (fun j => e j + f j) k = row_100 D a e k + row_100 D a f k := by
  rw [complementary_minor_identity, complementary_minor_identity, complementary_minor_identity]; ring

lemma unit_mul_error_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ)
    (h_loc_9582 : w 8 ≤ 1) (t x : F) (hwt : w t = 1) (ht : w 4 * w (δ t) ≤ 1) :
    w (4 * (δ (t * x) - t * δ x)) ≤ w x := by
  have hm := hap.mul t x
  rw [Nat.cast_ofNat, hwt, one_mul] at hm
  have e : 4 * (δ (t * x) - t * δ x) = 4 * (δ (t * x) - t * δ x - x * δ t) + 4 * δ t * x := by ring
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · rw [map_mul]
    calc w 4 * _ ≤ w 4 * (w 2 * w x) := mul_le_mul_right hm _
      _ = w 8 * w x := by rw [valuation_eight_eq_mul, mul_assoc]
      _ ≤ w x := mul_le_of_le_one_left zero_le h_loc_9582
  · rw [map_mul, map_mul]; exact mul_le_of_le_one_left zero_le ht

lemma equal_height_transfer {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (a b e' : Fin 4 → F) (k k' : Fin 4) (hN : n746359 w b ≠ 0)
    (hnA : n746359 w b = n746359 w a) (hep : f670928 D w b = f670928 D w a)
    (stable_subspace_of_commuting_span : w (row_100 D b e' k) = w (row_100 D a (δ ∘ a) k'))
    (hlo_101 : ∀ j, w (4 * (δ (b j) - e' j)) ≤ n746359 w b) :
    exi_136 D w δ a k' ≤ max (exi_136 D w δ b k) (f670928 D w a) := by
  have e1 : m768693 D δ b k = 4 * row_100 D b e' k + 4 * row_100 D b (fun j => δ (b j) - e' j) k := by
    unfold m768693
    rw [← mul_add, ← coefficient_det_add]
    congr 2
    funext j
    simp
  have hb : w (4 * row_100 D b (fun j => δ (b j) - e' j) k) ≤ f670928 D w b * n746359 w b ^ 3 := by
    rw [complementary_minor_identity]
    have t : ∀ i j l, w (4 * (δ (b i) - e' i) * exi_101 D b j l) ≤ f670928 D w b * n746359 w b ^ 3 := by
      intro i j l
      rw [map_mul]
      calc _ ≤ n746359 w b * (f670928 D w b * n746359 w b ^ 2) := mul_le_mul' (hlo_101 i) (valuation_entry_le_factor_mul_norm_sq w b hN j l)
        _ = f670928 D w b * n746359 w b ^ 3 := by rw [pow_succ' _ 2]; exact mul_left_comm _ _ _
    have e : ∀ (u v s : F) (P Q R : F), 4 * (u * P - v * Q + s * R) =
        4 * u * P - 4 * v * Q + 4 * s * R := by intros; ring
    rw [e]
    exact Valuation.map_add_le _ (Valuation.map_sub_le _ (t _ _ _) (t _ _ _)) (t _ _ _)
  have ha : w (m768693 D δ a k') ≤ max (w (m768693 D δ b k)) (f670928 D w b * n746359 w b ^ 3) := by
    have e2 : m768693 D δ a k' = 4 * (row_100 D a (δ ∘ a) k') := rfl
    have spe_100 : w (m768693 D δ a k') = w (m768693 D δ b k - 4 * row_100 D b (fun j => δ (b j) - e' j) k) := by
      rw [e1, add_sub_cancel_right, e2, map_mul, map_mul, stable_subspace_of_commuting_span]
    rw [spe_100]
    exact le_trans (Valuation.map_sub _ _ _) (max_le_max le_rfl hb)
  unfold exi_136
  rw [← hnA, ← hep]
  exact div_le_max_of_le_max_mul (pow_ne_zero _ hN) ha

lemma twisted_coordinate_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ) (h_loc_9582 : w 8 ≤ 1) (a b t : Fin 4 → F)
    (π : Fin 4 → Fin 4) (hb : ∀ j, b j = t j * a (π j)) (hwt : ∀ j, w (t j) = 1)
    (h_loc_13320 : ∀ j, w 4 * w (δ (t j)) ≤ 1) (hN : n746359 w b ≠ 0) (hnA : n746359 w b = n746359 w a)
    (hep : f670928 D w b = f670928 D w a)
    (stable_subspace_of_commuting_span : ∀ k, w (row_100 D b (fun j => t j * δ (a (π j))) (π k)) = w (row_100 D a (δ ∘ a) k)) :
    wei_130 D w δ a ≤ max (wei_130 D w δ b) (f670928 D w a) := by
  refine Finset.sup_le fun k _ => le_trans (equal_height_transfer w δ a b _ (π k) k hN hnA hep
    (stable_subspace_of_commuting_span k) ?_) (max_le_max (balancing_value_le_evaluation w δ b _) le_rfl)
  intro j
  rw [hb j]
  refine le_trans (unit_mul_error_bound w δ hap h_loc_9582 (t j) (a (π j)) (hwt j) (h_loc_13320 j)) ?_
  rw [hnA]; exact truncated_coefficient_le w a _

lemma root_twist_height_estimate {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ) (h2 : w 2 ≤ 1) (h_le_6587 : w 2 ≠ 0)
    (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (hN : n746359 w a ≠ 0)
    (q : Fin 3 × Bool) : wei_130 D w δ a ≤ max (wei_130 D w δ (exi_103 a ζ q)) (f670928 D w a) := by
  have h1 := valuation_eq_one_of_pow_eq_neg_one w ζ hζ
  have h_loc_9582 : w (8 : F) ≤ 1 := by
    rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]; exact pow_le_one₀ zero_le h2
  have hδ1 : w 4 * w (δ 1) ≤ 1 :=
    le_trans (mul_le_mul_right (derivation_one_le_two w δ hap) _) (by rw [← valuation_eight_eq_mul]; exact h_loc_9582)
  have h_loc_3637 := root_error_mul_four_bound w δ hap ζ hζ h_le_6587
  obtain ⟨i, s⟩ := q
  have hnA : n746359 w (pro_100 ζ i a) = n746359 w a := by
    have := sup_104 w a ζ hζ (i, false)
    simpa [exi_103, max_101] using this
  have hep : f670928 D w (pro_100 ζ i a) = f670928 D w a := by
    have := fiber_transform_preserves_derivative_bound (D := D) w a ζ hζ hD (i, false)
    simpa [exi_103, max_101] using this
  have hN' : n746359 w (pro_100 ζ i a) ≠ 0 := by rw [hnA]; exact hN
  have hf : wei_130 D w δ a ≤ max (wei_130 D w δ (pro_100 ζ i a)) (f670928 D w a) := by
    fin_cases i
    · exact le_max_left _ _
    · refine twisted_coordinate_bound w δ hap h_loc_9582 a _ ![1, 1, 1, 1] ![0, 2, 1, 3] ?_ ?_ ?_ hN' hnA hep ?_
      · intro j; fin_cases j <;> simp [pro_100]
      · intro j; fin_cases j <;> simp
      · intro j; fin_cases j <;> simpa using hδ1
      · intro k
        fin_cases k
        all_goals
        first
        | (apply valuation_eq_of_unit_mul w _ _ (1) (by simp [h1])
           simp [row_100, Matrix.det_fin_three, Fin.succAbove, pro_100, hD, Derivation.leibniz] <;> ring1)
        | (apply valuation_eq_of_unit_mul w _ _ (-1) (by simp [h1])
           simp [row_100, Matrix.det_fin_three, Fin.succAbove, pro_100, hD, Derivation.leibniz] <;> ring1)
        | (apply valuation_eq_of_unit_mul w _ _ (ζ) (by simp [h1])
           simp [minor, Matrix.det_fin_three, Fin.succAbove, pro_100, hD, Derivation.leibniz] <;> ring1)
        | (apply valuation_eq_of_unit_mul w _ _ (-ζ) (by simp [h1])
           simp [minor, Matrix.det_fin_three, Fin.succAbove, pro_100, hD, Derivation.leibniz] <;> ring1)
        | (apply valuation_eq_of_unit_mul w _ _ (ζ ^ 2) (by simp [h1])
           simp [minor, Matrix.det_fin_three, Fin.succAbove, pro_100, hD, Derivation.leibniz] <;> ring1)
        | (apply valuation_eq_of_unit_mul w _ _ (-ζ ^ 2) (by simp [h1])
           simp [minor, Matrix.det_fin_three, Fin.succAbove, pro_100, hD, Derivation.leibniz] <;> ring1)
    · refine twisted_coordinate_bound w δ hap h_loc_9582 a _ ![1, ζ, 1, ζ] ![0, 3, 2, 1] ?_ ?_ ?_ hN' hnA hep ?_
      · intro j; fin_cases j <;> simp [pro_100]
      · intro j; fin_cases j <;> simp [h1]
      · intro j; fin_cases j <;> simpa using (by assumption : _)
      · intro k
        fin_cases k
        all_goals
        first
        | (apply valuation_eq_of_unit_mul w _ _ (1) (by simp [h1])
           simp [row_100, Matrix.det_fin_three, Fin.succAbove, pro_100, hD, Derivation.leibniz] <;> ring1)
        | (apply valuation_eq_of_unit_mul w _ _ (-1) (by simp [h1])
           simp [row_100, Matrix.det_fin_three, Fin.succAbove, pro_100, hD, Derivation.leibniz] <;> ring1)
        | (apply valuation_eq_of_unit_mul w _ _ (ζ) (by simp [h1])
           simp [row_100, Matrix.det_fin_three, Fin.succAbove, pro_100, hD, Derivation.leibniz] <;> ring1)
        | (apply valuation_eq_of_unit_mul w _ _ (-ζ) (by simp [h1])
           simp [row_100, Matrix.det_fin_three, Fin.succAbove, pro_100, hD, Derivation.leibniz] <;> ring1)
        | (apply valuation_eq_of_unit_mul w _ _ (ζ ^ 2) (by simp [h1])
           simp [row_100, Matrix.det_fin_three, Fin.succAbove, pro_100, hD, Derivation.leibniz] <;> ring1)
        | (apply valuation_eq_of_unit_mul w _ _ (-ζ ^ 2) (by simp [h1])
           simp [row_100, Matrix.det_fin_three, Fin.succAbove, pro_100, hD, Derivation.leibniz] <;> ring1)
  cases s
  · simpa [exi_103, max_101] using hf
  · simp only [exi_103, max_101, ite_true]; rw [evaluation_swap]; exact hf

lemma log_injective_on_slice {x y : Γ} (hx : Z x) (hy : Z y) (h : L x = L y) : x = y := by
  rcases lt_trichotomy x y with h1 | h1 | h1
  · exact absurd h (ne_of_lt (strict_mono_on_l hx hy h1))
  · exact h1
  · exact absurd h.symm (ne_of_lt (strict_mono_on_l hy hx h1))

lemma first_pair_attains_max {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hN : n746359 w b ≠ 0) (he : e721402 w b = 1) (hn : o097893 w b < 1) :
    w (b 0) = n746359 w b ∧ w (b 1) = n746359 w b := by
  unfold e721402 at he
  unfold o097893 loc_100 at hn
  rw [div_eq_one_iff_eq hN] at he
  rw [div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ hN))] at hn
  rcases lt_trichotomy (w (b 0)) (w (b 1)) with h | h | h
  · exfalso
    rw [max_eq_right h.le] at he
    have h_loc_9582 : w (b 0 ^ 8) < w (b 1 ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ h_loc_9582, map_pow, he] at hn
    exact lt_irrefl _ hn
  · rw [← h, max_self] at he; exact ⟨he, h ▸ he⟩
  · exfalso
    rw [max_eq_left h.le] at he
    have h_loc_9582 : w (b 1 ^ 8) < w (b 0 ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ h_loc_9582, map_pow, he] at hn
    exact lt_irrefl _ hn

theorem transformed_fiber_directional_estimate (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : Com_101 D a) (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice)
    (hlo_118 : ¬ ∃ q, measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q))
    (h_loc_13445 : measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q))
    (h_le_3797 : ¬ e721402 (S.w d) (exi_103 a (algebraMap K F z) q) < 1) (hn : o097893 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1)
    (ht : ¬ o153732 D S.wei_121 (exi_103 a (algebraMap K F z) q) < f670928 D S.wei_121 (exi_103 a (algebraMap K F z) q)) :
    eta_100 (valuation_parameter_1 D (S.w d) (S.δ d) a (algebraMap K F z)) = eta_100 (valuation_parameter_1 D S.wei_121 S.δ0 a (algebraMap K F z)) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have int_109 : ∀ g, Z (S.wei_121 g) := fun g => mem_order_kernel_of_order_zero (S.sum_compl_eq_zero_1 g)
  have H : ∀ g, L (S.w d g) = L (S.wei_121 g) := fun g =>
    linear_value_eq (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.wei_121 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h_loc_17252 : S.w d 2 < 1 := lt_of_map_lt (by
    rw [H, map_one]; simpa using strict_mono_on_l (int_109 2) one_satisfies_condition h2)
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_ne_zero_993 : S.w d 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc' : ∀ g, S.wei_121 (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.wei_121 2 * S.wei_121 g := fun g => by
    have := hφ g
    rw [Nat.cast_ofNat] at this
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact this
  have hs : Com_101 D (exi_103 a (algebraMap K F z) q) := (h_le_3895 K F D S.wei_121 S.δ0 a _ h2 S.mul_vec_projection hζ ha q).1
  have hxd : valuation_parameter_1 D (S.w d) (S.δ d) a (algebraMap K F z) =
      distinguished_value_1 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q) :=
    ((h_le_3895 K F D (S.w d) (S.δ d) a _ h_loc_17252 (S.ap d) hζ ha q).2 h_loc_13445).1
  set c := exi_103 a (algebraMap K F z) q with h_arg_12545
  have h_loc_1758 := valuation_factor_ne_zero (S.w d) c hs.ne
  have h_loc_21051 := h_loc_13445
  unfold measure_regular_on at h_loc_21051
  rw [if_neg h_le_3797] at h_loc_21051
  obtain ⟨tendsto_inv_pow_at_top_zero, r1, r2, add_le_mul_add_div⟩ := h_loc_21051
  have e1 : e721402 (S.w d) c = 1 := le_antisymm (valuation_ratio_le_one _ _) (not_lt.mp h_le_3797)
  have u1 := first_pair_attains_max (S.w d) c h_loc_1758 e1 r1
  have mem_subfield_of_algebraic_sequence := first_pair_attains_max (S.w d) (exi_116 c) (by rw [valuation_size_transform]; exact h_loc_1758) tendsto_inv_pow_at_top_zero
    (by rw [dyadic_transform_invariant _ _ hs.eq]; exact r1)
  rw [valuation_size_transform] at mem_subfield_of_algebraic_sequence
  have hud : ∀ i, S.w d (c i) = n746359 (S.w d) c := by
    intro i
    fin_cases i
    · exact u1.1
    · exact u1.2
    · exact mem_subfield_of_algebraic_sequence.1
    · exact mem_subfield_of_algebraic_sequence.2
  have hu0 : ∀ i, S.wei_121 (c i) = n746359 S.wei_121 c := fun i =>
    log_injective_on_slice (int_109 _) (quadruple_value_closed _ int_109 c) (by rw [← H, hud, quadruple_value_projection_congr _ _ H])
  have hua : ∀ i, S.wei_121 (a i) = n746359 S.wei_121 a := by
    obtain ⟨t, π, hπ, h_loc_9617, hwt, hb⟩ := exists_involutive_coordinate_twist D S.wei_121 _ hζ hD a q.1
    have hf : ∀ j, S.wei_121 (pro_100 (algebraMap K F z) q.1 a j) = n746359 S.wei_121 a := by
      rw [← sup_104 S.wei_121 a _ hζ q]
      obtain ⟨i', s⟩ := q
      cases s
      · intro j; exact hu0 j
      · intro j
        have := hu0 (σ j)
        simp only [h_arg_12545, exi_103, max_101, ite_true, pair_swap_apply, permutation_involutive] at this
        exact this
    intro i
    have := hf (π i)
    rwa [hb, hπ, map_mul, hwt, one_mul] at this
  have h_loc_19091 := valuation_factor_ne_zero S.wei_121 a ha.ne
  have h_loc_1940 : ¬ ∃ q', e721402 S.wei_121 (exi_103 a (algebraMap K F z) q') < 1 := by
    rintro ⟨q', hq'⟩
    rw [oscillation_lt_one_iff S.wei_121 a _ hζ h_loc_19091] at hq'
    exact lt_irrefl _ (hua _ ▸ hq'.1)
  have hx0 : valuation_parameter_1 D S.wei_121 S.δ0 a (algebraMap K F z) = max (f670928 D S.wei_121 a) (wei_130 D S.wei_121 S.δ0 a) ^ 4 := by
    unfold valuation_parameter_1
    rw [dif_neg hlo_118, dif_neg h_loc_1940]
  have h_lt_666 : f670928 D S.wei_121 c = f670928 D S.wei_121 a := fiber_transform_preserves_derivative_bound S.wei_121 a _ hζ hD q
  have h_loc_22773 : f670928 D (S.w d) c = f670928 D (S.w d) a := fiber_transform_preserves_derivative_bound (S.w d) a _ hζ hD q
  have h_loc_5824 : L (f670928 D (S.w d) c) = L (f670928 D S.wei_121 a) := by rw [quadruple_value_congr _ _ H, h_lt_666]
  have h_lt_604 : L (o153732 D (S.w d) c) = L (f670928 D S.wei_121 a) := by
    apply le_antisymm
    · rw [← h_loc_5824]; exact monotone_on_unit_interval r2.le
    · rw [matrix_weight_congr_1 _ _ H, ← h_lt_666]; exact monotone_on_unit_interval (not_lt.mp ht)
  have h_loc_2026 : wei_130 D (S.w d) (S.δ d) a ≤ f670928 D (S.w d) a := by
    refine le_trans (root_twist_height_estimate (S.w d) (S.δ d) (S.ap d) h_loc_17252.le h_ne_zero_993 a _ hζ hD
      (valuation_factor_ne_zero _ a ha.ne) q) (max_le ?_ le_rfl)
    rw [← h_loc_22773]; exact add_le_mul_add_div.le
  have h_lt_126 : L (wei_130 D S.wei_121 S.δ0 a) ≤ L (f670928 D S.wei_121 a) := by
    have e := reciprocal_derivation_bound S.wei_121 (S.δ d) S.δ0 (-φ) hc' a h_loc_19091
    have h_loc_9582 : S.wei_121 8 ≤ 1 := (valuation_eight_lt_one S.wei_121 h2).le
    refine le_trans (monotone_on_unit_interval e) ?_
    rw [map_max_1]
    refine max_le ?_ (monotone_on_unit_interval (mul_le_of_le_one_left zero_le h_loc_9582))
    rw [← evaluation_log_congr _ _ H, ← quadruple_value_congr _ _ H]
    exact monotone_on_unit_interval h_loc_2026
  have h_loc_5387 : S.w d (valuation_center_1 D (S.δ d) c) ≤ f670928 D (S.w d) c * f670928 D (S.w d) c := by
    refine le_trans (uniform_fiber_estimate (S.w d) (S.δ d) (S.ap d) h_loc_17252.le h_ne_zero_993 c hs hud) ?_
    exact mul_le_mul_right (max_le (le_trans (balancing_value_le_evaluation _ _ _ 2) add_le_mul_add_div.le) le_rfl) _
  have hzu : distinguished_value_1 D (S.w d) (S.δ d) c ≤ f670928 D (S.w d) c ^ 4 := by
    have finite_prime_condition_of_max_valuation_diff : f670928 D (S.w d) c ^ 4 = (f670928 D (S.w d) c * f670928 D (S.w d) c) ^ 2 := by
      rw [← sq, ← pow_mul]
    unfold distinguished_value_1
    refine max_le (max_le ?_ ?_) ?_
    · rw [finite_prime_condition_of_max_valuation_diff]
      exact pow_le_pow_left₀ zero_le (mul_le_mul_left r2.le _) 2
    · unfold p531163
      rw [e1, one_pow, one_pow, one_mul, mul_one]
      by_cases hm0 : max (o097893 (S.w d) c) (S.w d 4) = 0
      · rw [hm0, div_zero]; exact zero_le
      · rw [div_le_iff₀ (zero_lt_iff.mpr hm0)]
        refine mul_le_mul_right ?_ _
        calc o097893 (S.w d) c ^ 2 = o097893 (S.w d) c * o097893 (S.w d) c := sq _
          _ ≤ o097893 (S.w d) c * 1 := mul_le_mul_right r1.le _
          _ = o097893 (S.w d) c := mul_one _
          _ ≤ _ := le_max_left _ _
    · split_ifs
      · rw [finite_prime_condition_of_max_valuation_diff]; exact pow_le_pow_left₀ zero_le h_loc_5387 2
      · exact zero_le
  have h_le_1280 : (o153732 D (S.w d) c * f670928 D (S.w d) c) ^ 2 ≤ distinguished_value_1 D (S.w d) (S.δ d) c := by
    unfold distinguished_value_1; exact le_trans (le_max_left _ _) (le_max_left _ _)
  apply first_coordinate_eq
  rw [hxd, hx0]
  apply le_antisymm
  · refine le_trans (monotone_on_unit_interval hzu) ?_
    rw [map_pow, map_pow, h_loc_5824, map_max_1, max_eq_left h_lt_126]
  · refine le_trans ?_ (monotone_on_unit_interval h_le_1280)
    rw [map_pow, map_pow, map_max_1, max_eq_left h_lt_126, map_mul, h_lt_604, h_loc_5824, ← sq, ← pow_mul]

theorem weighted_estimate_derivation_perturbation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (hap : WeightedFiberEstimate 2 w δ)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) : WeightedFiberEstimate 2 w δ' := by
  have a1 := hap.add
  have a2 := hap.mul
  have a3 := hap.prime
  simp only [Nat.cast_ofNat] at a1 a2 a3
  refine ⟨fun g h => ?_, fun g h => ?_, ?_⟩ <;> simp only [Nat.cast_ofNat]
  · have e : δ' (g + h) - δ' g - δ' h = (δ (g + h) - δ g - δ h) +
        ((δ' (g + h) - δ (g + h) - φ * D (g + h)) - (δ' g - δ g - φ * D g) -
          (δ' h - δ h - φ * D h)) := by rw [D.map_add]; ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le (a1 g h) ?_)
    refine le_trans (Valuation.map_sub _ _ _) (max_le (le_trans (Valuation.map_sub _ _ _)
      (max_le ?_ ?_)) ?_)
    · exact le_trans (hc _) (mul_le_mul_right (Valuation.map_add _ _ _) _)
    · exact le_trans (hc _) (mul_le_mul_right (le_max_left _ _) _)
    · exact le_trans (hc _) (mul_le_mul_right (le_max_right _ _) _)
  · have e : δ' (g * h) - g * δ' h - h * δ' g = (δ (g * h) - g * δ h - h * δ g) +
        ((δ' (g * h) - δ (g * h) - φ * D (g * h)) - g * (δ' h - δ h - φ * D h) -
          h * (δ' g - δ g - φ * D g)) := by rw [D.leibniz]; simp only [smul_eq_mul]; ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le (a2 g h) ?_)
    refine le_trans (Valuation.map_sub _ _ _) (max_le (le_trans (Valuation.map_sub _ _ _)
      (max_le ?_ ?_)) ?_)
    · exact le_trans (hc _) (le_of_eq (by rw [map_mul]))
    · rw [map_mul]
      calc w g * w (δ' h - δ h - φ * D h) ≤ w g * (w 2 * w h) := mul_le_mul_right (hc _) _
        _ = w 2 * (w g * w h) := by ac_rfl
    · rw [map_mul]
      calc w h * w (δ' g - δ g - φ * D g) ≤ w h * (w 2 * w g) := mul_le_mul_right (hc _) _
        _ = w 2 * (w g * w h) := by ac_rfl
  · have hD : D 2 = 0 := by
      have := D.map_natCast 2
      simpa using this
    have e : δ' 2 - 2 = (δ 2 - 2) + (δ' 2 - δ 2 - φ * D 2) := by rw [hD]; ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _) (max_le a3 (hc _))

theorem wronskian_eq_mul_log_derivative_sub {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) (hc : ∀ i, c i ≠ 0) (i j : Fin 4) :
    exi_101 D c i j = c i * c j * (D (c j) / c j - D (c i) / c i) := by
  unfold exi_101; field_simp [hc i, hc j]

theorem wronskian_bound_of_height_gap {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (hs : Com_101 D c) (szp_100 : ∀ i, w (c i) = n746359 w c)
    (ht : o153732 D w c < f670928 D w c) : w (exi_101 D c 1 3) = f670928 D w c * n746359 w c ^ 2 := by
  set N := n746359 w c with h_loc_22791
  have hN : N ≠ 0 := valuation_factor_ne_zero w c hs.ne
  have hN2 : 0 < N ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  set E := f670928 D w c with hE
  have h_loc_1940 : 0 < E := zero_lt_iff.mpr (derivative_pairing_ne_zero w c hs)
  set x : Fin 4 → F := fun i => D (c i) / c i with hx
  have mat_106 : ∀ i j, w (exi_101 D c i j) = N ^ 2 * w (x j - x i) := by
    intro i j
    rw [wronskian_eq_mul_log_derivative_sub D c hs.ne i j, map_mul, map_mul, szp_100 i, szp_100 j, sq]
  have small : ∀ i j, w (exi_101 D c i j) < E * N ^ 2 → w (x j - x i) < E := by
    intro i j h
    by_contra h'
    rw [not_lt] at h'
    have := mul_le_mul_right h' (N ^ 2)
    rw [← mat_106, mul_comm] at this
    exact absurd h (not_lt.mpr this)
  have exi_138 : ∀ i j, w (x j - x i) < E → w (exi_101 D c i j) < E * N ^ 2 := by
    intro i j h
    rw [mat_106, mul_comm E]
    exact mul_lt_mul_of_pos_left h hN2
  have hnn : max (w (exi_101 D c 0 1)) (w (exi_101 D c 2 3)) < E * N ^ 2 := by
    have := ht
    unfold o153732 at this
    rwa [div_lt_iff₀ hN2] at this
  have hei_103 := small 0 1 (lt_of_le_of_lt (le_max_left _ _) hnn)
  have h23 := small 2 3 (lt_of_le_of_lt (le_max_right _ _) hnn)
  refine le_antisymm (valuation_entry_le_factor_mul_norm_sq w c hN 1 3) ?_
  by_contra h_loc_6680
  rw [not_le] at h_loc_6680
  have h13 := small 1 3 h_loc_6680
  have hy : ∀ i, w (x i - x 3) < E := by
    intro i
    fin_cases i
    · have e : x 0 - x 3 = -(x 1 - x 0) - (x 3 - x 1) := by ring
      simp only [Fin.zero_eta, Fin.isValue]
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _)
        (max_lt (by rw [Valuation.map_neg]; exact hei_103) h13)
    · have e : x 1 - x 3 = -(x 3 - x 1) := by ring
      simp only [Fin.mk_one, Fin.isValue]
      rw [e, Valuation.map_neg]; exact h13
    · have e : x 2 - x 3 = -(x 3 - x 2) := by ring
      simp only [Fin.reduceFinMk, Fin.isValue]
      rw [e, Valuation.map_neg]; exact h23
    · simp only [Fin.reduceFinMk, Fin.isValue, sub_self, map_zero]; exact h_loc_1940
  have h_lt_33 : ∀ i j, w (exi_101 D c i j) < E * N ^ 2 := by
    intro i j
    apply exi_138
    have e : x j - x i = (x j - x 3) - (x i - x 3) := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hy j) (hy i))
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2))
  have h_loc_18923 : E * N ^ 2 = w (exi_101 D c p.1 p.2) := by
    rw [hE]; unfold f670928; rw [hp, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  exact lt_irrefl _ (h_loc_18923 ▸ h_lt_33 p.1 p.2)

theorem statistic_div_eighth_pow {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) (hs : Com_101 D c) : loc_100 c / c 3 ^ 8 = (c 2 / c 3) ^ 8 - 1 := by
  have h3 := hs.ne 3
  unfold loc_100
  field_simp
  linear_combination hs.eq

theorem dyadic_quadratic_smallness {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (z : F)
    (hz : w z ≤ 1) (h : w (z ^ 2 + 2 * z) < 1) : w z < 1 := by
  by_contra h'
  have e : w z = 1 := le_antisymm hz (not_lt.mp h')
  have h1 : w (2 * z) < w (z ^ 2) := by
    rw [map_mul, map_pow, e]; simpa using h2
  rw [Valuation.map_add_eq_of_lt_left _ h1, map_pow, e, one_pow] at h
  exact lt_irrefl _ h

theorem small_gap_of_eighth_power {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (B : F)
    (hB : w B = 1) (h_loc_9582 : w (B ^ 8 - 1) < 1) : w (B - 1) < 1 ∧ w (B ^ 4 - 1) < 1 := by
  have diagonal_exponent_le_add_one : ∀ n : ℕ, w (B ^ n - 1) ≤ 1 := fun n =>
    le_trans (Valuation.map_sub _ _ _) (max_le (by rw [map_pow, hB, one_pow]) (by rw [map_one]))
  have determinant_product_equations_of_pos : w (B ^ 4 - 1) < 1 := dyadic_quadratic_smallness w h2 _ (diagonal_exponent_le_add_one 4) (by
    have e : (B ^ 4 - 1) ^ 2 + 2 * (B ^ 4 - 1) = B ^ 8 - 1 := by ring
    rw [e]; exact h_loc_9582)
  have s2 : w (B ^ 2 - 1) < 1 := dyadic_quadratic_smallness w h2 _ (diagonal_exponent_le_add_one 2) (by
    have e : (B ^ 2 - 1) ^ 2 + 2 * (B ^ 2 - 1) = B ^ 4 - 1 := by ring
    rw [e]; exact determinant_product_equations_of_pos)
  have s1 : w (B - 1) < 1 := dyadic_quadratic_smallness w h2 _ (by simpa using diagonal_exponent_le_add_one 1) (by
    have e : (B - 1) ^ 2 + 2 * (B - 1) = B ^ 2 - 1 := by ring
    rw [e]; exact s2)
  exact ⟨s1, determinant_product_equations_of_pos⟩

theorem center_symbol_formula {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (hs : Com_101 D c) (h_loc_7101 : (2 : F) ≠ 0) :
    valuation_center_1 D δ c = D (c 1 / c 3) / (c 1 / c 3) * (c 2 / c 3) ^ 8 *
            (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)) / (c 1 / c 3) ^ 4 +
      (D (c 1 / c 3) / (c 1 / c 3)) ^ 2 * ((c 2 / c 3) ^ 4 - 1 +
        (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3) -
          ((c 2 / c 3) ^ 4 - 1))) / (c 1 / c 3) ^ 4 := by
  have h1 := hs.ne 1
  have h2 := hs.ne 2
  have h3 := hs.ne 3
  have hg : (c 2 / c 3) ^ 8 - 1 ≠ 0 := by
    rw [← statistic_div_eighth_pow D c hs]
    refine div_ne_zero ?_ (pow_ne_zero _ h3)
    unfold loc_100; exact sub_ne_zero.mpr hs.off.1
  set B := c 2 / c 3 with h_le_2249
  set h := c 1 / c 3 with h_le_545
  have hB0 : B ≠ 0 := div_ne_zero h2 h3
  have log_height_linear_family : h ≠ 0 := div_ne_zero h1 h3
  have hc1 : c 1 = h * c 3 := by rw [h_le_545]; field_simp
  have hD1 : D (c 1) = h * D (c 3) + c 3 * D h := by
    rw [hc1, D.leibniz, smul_eq_mul, smul_eq_mul]
  have h_loc_2606 : D (B ^ 8 - 1) = 8 * B ^ 7 * D B := by
    rw [map_sub, D.leibniz_pow, D.map_one_eq_zero]; simp only [nsmul_eq_mul, smul_eq_mul]
    push_cast; ring
  have homogeneous_pred : lam D c = D h / h := by
    unfold lam exi_101
    rw [hD1, hc1]
    field_simp
    ring
  have hbe : loc_100 c = (B ^ 8 - 1) * c 3 ^ 8 := by
    rw [← statistic_div_eighth_pow D c hs]; field_simp
  unfold valuation_center_1
  rw [statistic_div_eighth_pow D c hs, ← h_le_2249, ← h_le_545, homogeneous_pred, hbe, hc1]
  unfold symbol
  rw [h_loc_2606]
  clear_value B h
  generalize δ (B ^ 8 - 1) = G
  generalize δ h = is_homogeneous_det_1
  generalize δ B = h_le_1636
  generalize D h = evaluation_hom_condition
  generalize D B = int_104
  field_simp
  ring

theorem four_coordinate_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) :
    m768693 D δ c 0 = 4 * (δ (c 1) * exi_101 D c 2 3 - δ (c 2) * exi_101 D c 1 3 + δ (c 3) * exi_101 D c 1 2) ∧
    m768693 D δ c 1 = 4 * (δ (c 0) * exi_101 D c 2 3 - δ (c 2) * exi_101 D c 0 3 + δ (c 3) * exi_101 D c 0 2) ∧
    m768693 D δ c 2 = 4 * (δ (c 0) * exi_101 D c 1 3 - δ (c 1) * exi_101 D c 0 3 + δ (c 3) * exi_101 D c 0 1) ∧
    m768693 D δ c 3 = 4 * (δ (c 0) * exi_101 D c 1 2 - δ (c 1) * exi_101 D c 0 2 + δ (c 2) * exi_101 D c 0 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (unfold m768693; rw [complementary_minor_identity]; rfl)

theorem symbol_eq_normalized_minor_add_error {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (hs : Com_101 D c) :
    4 * symbol D δ (c 2 / c 3) (c 1 / c 3) = m768693 D δ c 0 / (c 1 * c 2 * c 3) +
      4 * (-((δ (c 2) - c 2 / c 3 * δ (c 3) - c 3 * δ (c 2 / c 3)) / c 2) *
          (D (c 1 / c 3) / (c 1 / c 3)) +
        (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / c 1 *
          (D (c 2 / c 3) / (c 2 / c 3))) := by
  have h1 := hs.ne 1
  have h2 := hs.ne 2
  have h3 := hs.ne 3
  set B := c 2 / c 3 with h_le_2249
  set h := c 1 / c 3 with h_le_545
  have hB0 : B ≠ 0 := div_ne_zero h2 h3
  have log_height_linear_family : h ≠ 0 := div_ne_zero h1 h3
  have hc1 : c 1 = h * c 3 := by rw [h_le_545]; field_simp
  have nor_101 : c 2 = B * c 3 := by rw [h_le_2249]; field_simp
  have hD1 : D (c 1) = h * D (c 3) + c 3 * D h := by
    rw [hc1, D.leibniz, smul_eq_mul, smul_eq_mul]
  have analytic_norm_bound_eq : D (c 2) = B * D (c 3) + c 3 * D B := by
    rw [nor_101, D.leibniz, smul_eq_mul, smul_eq_mul]
  unfold symbol
  rw [(four_coordinate_identity D δ c).1]
  unfold exi_101
  generalize δ (c 1) = e1 at *
  generalize δ (c 2) = e2 at *
  generalize δ (c 3) = spe_100 at *
  generalize δ h = is_homogeneous_det_1
  generalize δ B = h_le_1636
  rw [hD1, analytic_norm_bound_eq]
  clear_value B h
  rw [hc1, nor_101]
  generalize D h = evaluation_hom_condition
  generalize D B = int_104
  generalize D (c 3) = number_field_extension_property
  field_simp
  ring

theorem fermat_minor_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F)
    (hX : c 0 ^ 8 - c 1 ^ 8 - c 2 ^ 8 + c 3 ^ 8 = 0)
    (hY : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) + c 3 ^ 7 * D (c 3) = 0) :
    c 0 ^ 7 * m768693 D δ c 1 - c 1 ^ 7 * m768693 D δ c 0 =
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) *
        exi_101 D c 2 3 := by
  rw [(four_coordinate_identity D δ c).1, (four_coordinate_identity D δ c).2.1]
  unfold exi_101
  linear_combination (4 * (D (c 2) * δ (c 3) - D (c 3) * δ (c 2))) * hX -
    (4 * (c 2 * δ (c 3) - c 3 * δ (c 2))) * hY

theorem fermat_tangent_minor_relation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F)
    (hX : c 0 ^ 8 - c 1 ^ 8 - c 2 ^ 8 + c 3 ^ 8 = 0)
    (hY : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) + c 3 ^ 7 * D (c 3) = 0) :
    c 0 ^ 7 * m768693 D δ c 2 + c 2 ^ 7 * m768693 D δ c 0 =
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) *
        exi_101 D c 1 3 := by
  rw [(four_coordinate_identity D δ c).1, (four_coordinate_identity D δ c).2.2.1]
  unfold exi_101
  linear_combination (4 * (D (c 1) * δ (c 3) - D (c 3) * δ (c 1))) * hX -
    (4 * (c 1 * δ (c 3) - c 3 * δ (c 1))) * hY

theorem fermat_differential_relation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F)
    (hX : c 0 ^ 8 - c 1 ^ 8 - c 2 ^ 8 + c 3 ^ 8 = 0)
    (hY : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) + c 3 ^ 7 * D (c 3) = 0) :
    c 0 ^ 7 * m768693 D δ c 3 + c 3 ^ 7 * m768693 D δ c 0 =
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) *
        exi_101 D c 1 2 := by
  rw [(four_coordinate_identity D δ c).1, (four_coordinate_identity D δ c).2.2.2]
  unfold exi_101
  linear_combination (4 * (D (c 1) * δ (c 2) - D (c 2) * δ (c 1))) * hX -
    (4 * (c 1 * δ (c 2) - c 2 * δ (c 1))) * hY

theorem log_derivative_ratio_eq_minor_div {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) (hs : Com_101 D c) (i : Fin 4) :
    D (c i / c 3) / (c i / c 3) = exi_101 D c 3 i / (c i * c 3) := by
  have hi := hs.ne i
  have h3 := hs.ne 3
  have e : c i = c i / c 3 * c 3 := by field_simp
  have hD : D (c i) = c i / c 3 * D (c 3) + c 3 * D (c i / c 3) := by
    conv_lhs => rw [e]
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
  unfold exi_101
  rw [hD]
  generalize D (c i / c 3) = X
  field_simp
  ring

theorem uniform_minor_bound_of_error {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : Com_101 D c)
    (szp_100 : ∀ i, w (c i) = n746359 w c)
    (hσ : w (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)))
      < n746359 w c ^ 8)
    (hj1 : wei_130 D w δ c ≤ f670928 D w c) (hj2 : f670928 D w c ≤ wei_130 D w δ c)
    (hX : c 0 ^ 8 - c 1 ^ 8 - c 2 ^ 8 + c 3 ^ 8 = 0)
    (hY : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) + c 3 ^ 7 * D (c 3) = 0) :
    w (m768693 D δ c 0) = f670928 D w c * n746359 w c ^ 3 := by
  set N := n746359 w c with h_loc_1758
  have hN : N ≠ 0 := valuation_factor_ne_zero w c hs.ne
  have size_le_theta_pow : 0 < N ^ 3 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have polynomial_data_11 : 0 < N ^ 7 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  set E := f670928 D w c with h_le_3797
  have hE : 0 < E := zero_lt_iff.mpr (derivative_pairing_ne_zero w c hs)
  have h_loc_13491 : 0 < E * N ^ 2 := mul_pos hE (zero_lt_iff.mpr (pow_ne_zero _ hN))
  set σ := 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))
    with h_loc_6959
  have mem_102 : w (m768693 D δ c 0) ≤ E * N ^ 3 := by
    have := le_trans (balancing_value_le_evaluation w δ c 0) hj1
    unfold exi_136 at this
    rwa [div_le_iff₀ size_le_theta_pow] at this
  refine le_antisymm mem_102 ?_
  by_contra hlt
  rw [not_le] at hlt
  have step : ∀ (m : Fin 4) (s : F) (i j : Fin 4), w s = N ^ 7 →
      c 0 ^ 7 * m768693 D δ c m + s * m768693 D δ c 0 = σ * exi_101 D c i j → exi_136 D w δ c m < E := by
    intro m s i j h_loc_18164 e
    have h0 : w (c 0 ^ 7 * m768693 D δ c m) < N ^ 7 * (E * N ^ 3) := by
      have e' : c 0 ^ 7 * m768693 D δ c m = σ * exi_101 D c i j - s * m768693 D δ c 0 := by rw [← e]; ring
      rw [e']
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        calc w σ * w (exi_101 D c i j) ≤ w σ * (E * N ^ 2) := mul_le_mul_right (valuation_entry_le_factor_mul_norm_sq w c hN i j) _
          _ < N ^ 8 * (E * N ^ 2) := mul_lt_mul_of_pos_right hσ h_loc_13491
          _ = N ^ 7 * (E * N ^ 3) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      · rw [map_mul, h_loc_18164]; exact mul_lt_mul_of_pos_left hlt polynomial_data_11
    rw [map_mul, map_pow, szp_100 0] at h0
    unfold exi_136
    rw [div_lt_iff₀ size_le_theta_pow]
    by_contra h'
    rw [not_lt] at h'
    exact absurd h0 (not_lt.mpr (mul_le_mul_right h' _))
  have m1 := step 1 (-(c 1 ^ 7)) 2 3 (by rw [Valuation.map_neg, map_pow, szp_100 1])
    (by rw [← fermat_minor_identity D δ c hX hY]; ring)
  have dot_product_singleton_words := step 2 (c 2 ^ 7) 1 3 (by rw [map_pow, szp_100 2]) (fermat_tangent_minor_relation D δ c hX hY)
  have ad_cube_apply_eq_ad_apply := step 3 (c 3 ^ 7) 1 2 (by rw [map_pow, szp_100 3]) (fermat_differential_relation D δ c hX hY)
  have m0 : exi_136 D w δ c 0 < E := by
    unfold exi_136; rw [div_lt_iff₀ size_le_theta_pow]; exact hlt
  have : wei_130 D w δ c < E := by
    unfold wei_130
    rw [Finset.sup_lt_iff (by simpa using hE)]
    intro k _
    fin_cases k
    · exact m0
    · exact m1
    · exact dot_product_singleton_words
    · exact ad_cube_apply_eq_ad_apply
  exact absurd hj2 (not_le.mpr this)

theorem generic_fiber_minor_estimate (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (lattice_period_condition_holds : Bou_100) (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (hs : Com_101 D c)
    (szp_100 : ∀ i, w (c i) = n746359 w c) (hnb : o097893 w c < 1) (ht : o153732 D w c < f670928 D w c)
    (hj1 : wei_130 D w δ c ≤ f670928 D w c) (hj2 : f670928 D w c ≤ wei_130 D w δ c) :
    w (valuation_center_1 D δ c) = f670928 D w c ^ 2 := by
  obtain ⟨maximal_valuation_difference, has_prescribed_valuation_weights_1⟩ := lattice_period_condition_holds K F w δ h2 hap
  have h_loc_7101 : (2 : F) ≠ 0 := by
    have : algebraMap K F 2 ≠ 0 := (map_ne_zero _).mpr two_ne_zero
    rwa [map_ofNat] at this
  have h_loc_9774 : (8 : F) ≠ 0 := by
    have : algebraMap K F 8 ≠ 0 := (map_ne_zero _).mpr (by norm_num)
    rwa [map_ofNat] at this
  have am := hap.mul
  simp only [Nat.cast_ofNat] at am
  set N := n746359 w c with h_loc_1758
  have hN : N ≠ 0 := valuation_factor_ne_zero w c hs.ne
  have h_lt_359 : ∀ n : ℕ, 0 < N ^ n := fun n => zero_lt_iff.mpr (pow_ne_zero _ hN)
  set E := f670928 D w c with h_le_3797
  have hE : 0 < E := zero_lt_iff.mpr (derivative_pairing_ne_zero w c hs)
  have h1 := hs.ne 1
  have h2' := hs.ne 2
  have h3 := hs.ne 3
  have h_mem_1474 : w (c 2 / c 3) = 1 := by rw [map_div₀, szp_100, szp_100, div_self hN]
  have h_loc_9557 : w (c 1 / c 3) = 1 := by rw [map_div₀, szp_100, szp_100, div_self hN]
  have h_loc_21539 : w ((c 2 / c 3) ^ 8 - 1) < 1 := by
    rw [← statistic_div_eighth_pow D c hs, map_div₀, map_pow, szp_100 3]
    exact hnb
  obtain ⟨hB1, finsupp_identity⟩ := small_gap_of_eighth_power w h2 _ h_mem_1474 h_loc_21539
  have h4 : w 4 < 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le h2.le) h2
  have hρ : w (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3) -
      ((c 2 / c 3) ^ 4 - 1)) < 1 := by
    refine lt_of_le_of_lt (has_prescribed_valuation_weights_1 _ hB1) (max_lt ?_ (max_lt h4 h_loc_21539))
    rw [map_mul]
    have : w ((c 2 / c 3) ^ 2 - 1) ≤ 1 := le_trans (Valuation.map_sub _ _ _)
      (max_le (by rw [map_pow, h_mem_1474, one_pow]) (by rw [map_one]))
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le this) h2
  have hlo_110 : ∀ i, w (c i ^ 4) = N ^ 4 := fun i => by rw [map_pow, szp_100]
  have hP : w (c 0 ^ 4 - c 1 ^ 4) < N ^ 4 := by
    by_contra hP'
    have component_mul_projection_apply : w (c 0 ^ 4 - c 1 ^ 4) = N ^ 4 := le_antisymm
      (le_trans (Valuation.map_sub _ _ _) (max_le (hlo_110 0).le (hlo_110 1).le)) (not_lt.mp hP')
    have hb : loc_100 c = (c 0 ^ 4 - c 1 ^ 4) * ((c 0 ^ 4 - c 1 ^ 4) + 2 * c 1 ^ 4) := by
      unfold loc_100; ring
    have h_lt_1297 : w (2 * c 1 ^ 4) < w (c 0 ^ 4 - c 1 ^ 4) := by
      rw [component_mul_projection_apply, map_mul, hlo_110]; exact mul_lt_of_lt_one_left (h_lt_359 4) h2
    have : o097893 w c = 1 := by
      unfold o097893
      rw [hb, map_mul, Valuation.map_add_eq_of_lt_left _ h_lt_1297, component_mul_projection_apply, ← pow_add]
      exact div_self (pow_ne_zero _ hN)
    exact absurd hnb (by rw [this]; exact lt_irrefl 1)
  have hee : (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 =
      2 * ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
        (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4) := by
    linear_combination (-1 : F) * hs.eq
  have hR : w (c 0 ^ 4 - c 2 ^ 4) ≤ N ^ 4 :=
    le_trans (Valuation.map_sub _ _ _) (max_le (hlo_110 0).le (hlo_110 2).le)
  have h_lt_1240 : w (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ≤ N ^ 4 := by
    refine le_trans (Valuation.map_sub _ _ _) (max_le (le_trans (Valuation.map_sub _ _ _)
      (max_le (le_trans (Valuation.map_add _ _ _) (max_le (hlo_110 0).le (hlo_110 3).le)) (hlo_110 1).le))
      (hlo_110 2).le)
  have hPR : w ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4)) < N ^ 8 := by
    rw [map_mul, show (8 : ℕ) = 4 + 4 from rfl, pow_add]
    exact lt_of_le_of_lt (mul_le_mul_right hR _) (mul_lt_mul_of_pos_right hP (h_lt_359 4))
  have he : w (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) < N ^ 4 := by
    by_contra lie_bracket_eq_zero_of_ne
    have finite_prime_condition_of_max_valuation_diff := le_antisymm h_lt_1240 (not_lt.mp lie_bracket_eq_zero_of_ne)
    have lhs : w ((c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2) = N ^ 8 := by
      rw [map_pow, finite_prime_condition_of_max_valuation_diff, ← pow_mul]
    have rhs : w (2 * ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
        (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4)) < N ^ 8 := by
      rw [map_mul]
      refine lt_of_le_of_lt (mul_le_mul_right (le_trans (Valuation.map_add _ _ _)
        (max_le hPR.le ?_)) _) (mul_lt_of_lt_one_left (h_lt_359 8) h2)
      rw [map_mul, finite_prime_condition_of_max_valuation_diff, hlo_110, ← pow_add]
    rw [hee] at lhs
    exact absurd lhs (ne_of_lt rhs)
  have hsq : w ((c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2) < N ^ 8 := by
    rw [hee, mul_div_cancel_left₀ _ h_loc_7101]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hPR ?_)
    rw [map_mul, hlo_110, show (8 : ℕ) = 4 + 4 from rfl, pow_add]
    exact mul_lt_mul_of_pos_right he (h_lt_359 4)
  have hσ : w (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
      c 2 ^ 7 * δ (c 2))) < N ^ 8 := by
    have r1 := maximal_valuation_difference c hs.eq
    rw [← h_loc_1758] at r1
    set σ := 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))
    set q := (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2
    have e : σ = (σ + q) - q := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _)
      (max_lt (lt_of_le_of_lt r1 (mul_lt_of_lt_one_left (h_lt_359 8) h2)) hsq)
  have hX : c 0 ^ 8 - c 1 ^ 8 - c 2 ^ 8 + c 3 ^ 8 = 0 := by linear_combination hs.eq
  have hlo_152 : ∀ x : F, D (x ^ 8) = 8 * x ^ 7 * D x := by
    intro x
    rw [D.leibniz_pow]; simp only [nsmul_eq_mul, smul_eq_mul]; push_cast; ring
  have hY : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) +
      c 3 ^ 7 * D (c 3) = 0 := by
    have e := congrArg D hs.eq
    rw [map_add, map_add, hlo_152, hlo_152, hlo_152, hlo_152] at e
    have : 8 * (c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) +
        c 3 ^ 7 * D (c 3)) = 0 := by linear_combination e
    exact (mul_eq_zero.mp this).resolve_left h_loc_9774
  have hm0 := uniform_minor_bound_of_error D w δ c hs szp_100 hσ hj1 hj2 hX hY
  have hla : w (D (c 1 / c 3) / (c 1 / c 3)) = E := by
    rw [log_derivative_ratio_eq_minor_div D c hs 1, map_div₀, map_mul, szp_100, szp_100,
      show exi_101 D c 3 1 = -exi_101 D c 1 3 by unfold exi_101; ring, Valuation.map_neg,
      wronskian_bound_of_height_gap D w c hs szp_100 ht, ← sq, mul_div_assoc, div_self (pow_ne_zero _ hN),
      mul_one]
  have h_le_8724 : w (D (c 2 / c 3) / (c 2 / c 3)) ≤ E := by
    rw [log_derivative_ratio_eq_minor_div D c hs 2, map_div₀, map_mul, szp_100, szp_100, ← sq,
      div_le_iff₀ (h_lt_359 2)]
    exact valuation_entry_le_factor_mul_norm_sq w c hN 3 2
  have blo_104 : w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)) = E := by
    rw [symbol_eq_normalized_minor_add_error D δ c hs]
    have h_loc_3471 : w (m768693 D δ c 0 / (c 1 * c 2 * c 3)) = E := by
      rw [map_div₀, map_mul, map_mul, szp_100, szp_100, szp_100, hm0, ← sq, ← pow_succ,
        mul_div_assoc, div_self (pow_ne_zero _ hN), mul_one]
    have he1 : w (δ (c 2) - c 2 / c 3 * δ (c 3) - c 3 * δ (c 2 / c 3)) ≤ w 2 * N := by
      have := am (c 2 / c 3) (c 3)
      rwa [show c 2 / c 3 * c 3 = c 2 by field_simp, h_mem_1474, szp_100, one_mul] at this
    have intertwine_transformed_operator : w (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) ≤ w 2 * N := by
      have := am (c 1 / c 3) (c 3)
      rwa [show c 1 / c 3 * c 3 = c 1 by field_simp, h_loc_9557, szp_100, one_mul] at this
    have hlo_101 : w (4 * (-((δ (c 2) - c 2 / c 3 * δ (c 3) - c 3 * δ (c 2 / c 3)) / c 2) *
          (D (c 1 / c 3) / (c 1 / c 3)) +
        (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / c 1 *
          (D (c 2 / c 3) / (c 2 / c 3)))) < E := by
      have evr_100 : w (-((δ (c 2) - c 2 / c 3 * δ (c 3) - c 3 * δ (c 2 / c 3)) / c 2) *
          (D (c 1 / c 3) / (c 1 / c 3))) ≤ w 2 * E := by
        rw [map_mul, Valuation.map_neg, map_div₀, szp_100, hla]
        refine mul_le_mul_left ?_ _
        rw [div_le_iff₀ (zero_lt_iff.mpr hN)]; exact he1
      have blm_100 : w ((δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / c 1 *
          (D (c 2 / c 3) / (c 2 / c 3))) ≤ w 2 * E := by
        rw [map_mul, map_div₀, szp_100]
        refine mul_le_mul' ?_ h_le_8724
        rw [div_le_iff₀ (zero_lt_iff.mpr hN)]; exact intertwine_transformed_operator
      rw [map_mul]
      calc w 4 * _ ≤ w 4 * (w 2 * E) :=
            mul_le_mul_right (le_trans (Valuation.map_add _ _ _) (max_le evr_100 blm_100)) _
        _ = w 8 * E := by rw [valuation_eight_eq_mul]; ac_rfl
        _ < E := mul_lt_of_lt_one_left hE (valuation_eight_lt_one w h2)
    rw [Valuation.map_add_eq_of_lt_left _ (h_loc_3471 ▸ hlo_101), h_loc_3471]
  rw [center_symbol_formula D δ c hs h_loc_7101]
  have hX' : w (D (c 1 / c 3) / (c 1 / c 3) * (c 2 / c 3) ^ 8 *
      (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)) / (c 1 / c 3) ^ 4) = E ^ 2 := by
    rw [map_div₀, map_mul, map_mul, map_pow, map_pow, hla, h_mem_1474, blo_104, h_loc_9557, one_pow, one_pow,
      mul_one, div_one, sq]
  have hY' : w ((D (c 1 / c 3) / (c 1 / c 3)) ^ 2 * ((c 2 / c 3) ^ 4 - 1 +
      (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3) -
        ((c 2 / c 3) ^ 4 - 1))) / (c 1 / c 3) ^ 4) < E ^ 2 := by
    rw [map_div₀, map_mul, map_pow, map_pow, hla, h_loc_9557, one_pow, div_one]
    calc E ^ 2 * _ < E ^ 2 * 1 := mul_lt_mul_of_pos_left
          (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt finsupp_identity hρ)) (pow_pos hE 2)
      _ = E ^ 2 := mul_one _
  rw [Valuation.map_add_eq_of_lt_left _ (hX' ▸ hY'), hX']

theorem wronskian_unit_reindex {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a c u : Fin 4 → F) (π : Fin 4 → Fin 4) (hu : ∀ i, D (u i) = 0)
    (hc : ∀ i, c i = u i * a (π i)) (i j : Fin 4) :
    exi_101 D c i j = u i * u j * exi_101 D a (π i) (π j) := by
  unfold exi_101
  rw [hc, hc, D.leibniz, D.leibniz, hu, hu]
  simp only [smul_eq_mul, mul_zero, add_zero]
  ring

theorem coordinate_max_unit_involution {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a c u : Fin 4 → F) (π : Fin 4 → Fin 4) (hu : ∀ i, D (u i) = 0)
    (hw : ∀ i, w (u i) = 1) (hπ : ∀ i, π (π i) = i) (hc : ∀ i, c i = u i * a (π i))
    (hn : n746359 w c = n746359 w a) : f670928 D w c = f670928 D w a := by
  have e : ∀ i j, w (exi_101 D c i j) = w (exi_101 D a (π i) (π j)) := fun i j => by
    rw [wronskian_unit_reindex D a c u π hu hc, map_mul, map_mul, hw, hw, one_mul, one_mul]
  unfold f670928
  rw [hn]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun p _ => ?_
    rw [e]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D a q.1 q.2))
      (Finset.mem_univ (π p.1, π p.2))
  · refine Finset.sup_le fun p _ => ?_
    have : w (exi_101 D a p.1 p.2) = w (exi_101 D c (π p.1) (π p.2)) := by rw [e, hπ, hπ]
    rw [this]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D c q.1 q.2))
      (Finset.mem_univ (π p.1, π p.2))

theorem swap_coordinates_formula {F : Type} [Field F] (ζ : F) (a : Fin 4 → F) (i : Fin 4) :
    pro_100 ζ 1 a i = (fun _ => (1 : F)) i * a (![0, 2, 1, 3] i) := by
  fin_cases i <;> simp [pro_100]

theorem twist_coordinates_formula {F : Type} [Field F] (ζ : F) (a : Fin 4 → F) (i : Fin 4) :
    pro_100 ζ 2 a i = ![1, ζ, 1, ζ] i * a (![0, 3, 2, 1] i) := by
  fin_cases i <;> simp [pro_100]

theorem invariant_eq_of_twist {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : f670928 D w (exi_103 a ζ q) = f670928 D w a := by
  have h1 := valuation_eq_one_of_pow_eq_neg_one w ζ hζ
  have hn : ∀ i, n746359 w (pro_100 ζ i a) = n746359 w a := fun i => by
    have := sup_104 w a ζ hζ (i, false)
    simpa [exi_103, max_101] using this
  have hf : ∀ i, f670928 D w (pro_100 ζ i a) = f670928 D w a := by
    intro i
    fin_cases i
    · rfl
    · exact coordinate_max_unit_involution D w a _ _ _ (fun _ => D.map_one_eq_zero) (fun _ => map_one w)
        (by decide) (swap_coordinates_formula ζ a) (hn 1)
    · refine coordinate_max_unit_involution D w a _ _ _ ?_ ?_ (by decide) (twist_coordinates_formula ζ a) (hn 2)
      · intro i; fin_cases i <;> simp [hD]
      · intro i; fin_cases i <;> simp [h1]
  obtain ⟨i, s⟩ := q
  cases s
  · exact hf i
  · simp only [exi_103, max_101, ite_true]
    rw [quadruple_invariant_scale]; exact hf i

theorem valuation_eq_of_unit_mul_2 {F : Type} [Field F] (w : Valuation F Γ) (x y s : F) (hs : w s = 1)
    (e : y = s * x) : w x = w y := by
  rw [e, map_mul, hs, one_mul]

theorem reciprocal_estimate_swap {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) :
    wei_130 D w δ a ≤ wei_130 D w δ (pro_100 ζ 1 a) := by
  have hn : n746359 w (pro_100 ζ 1 a) = n746359 w a := by
    have := sup_104 w a ζ hζ (1, false)
    simpa [exi_103, max_101] using this
  obtain ⟨c, hcd⟩ : ∃ c, c = pro_100 ζ 1 a := ⟨_, rfl⟩
  rw [← hcd] at hn ⊢
  have c0 : c 0 = a 0 := by rw [hcd]; rfl
  have c1 : c 1 = a 2 := by rw [hcd]; rfl
  have c2 : c 2 = a 1 := by rw [hcd]; rfl
  have curve_point_vanishing_of_fiber_hypotheses : c 3 = a 3 := by rw [hcd]; rfl
  have m := four_coordinate_identity D δ a
  have m' := four_coordinate_identity D δ c
  have e : ∀ k k' (s : F), w s = 1 → m768693 D δ c k' = s * m768693 D δ a k →
      exi_136 D w δ a k ≤ wei_130 D w δ c := by
    intro k k' s hs h
    have : exi_136 D w δ a k = exi_136 D w δ c k' := by
      unfold exi_136; rw [valuation_eq_of_unit_mul_2 w _ _ s hs h, hn]
    rw [this]; exact balancing_value_le_evaluation _ _ _ _
  have e0 := e 0 0 (-1) (by simp) (by rw [m.1, m'.1]; unfold exi_101; simp only [c0, c1, c2, curve_point_vanishing_of_fiber_hypotheses]; ring)
  have e1 := e 1 2 1 (by simp)
    (by rw [m.2.1, m'.2.2.1]; unfold exi_101; simp only [c0, c1, c2, curve_point_vanishing_of_fiber_hypotheses]; ring)
  have e2 := e 2 1 1 (by simp)
    (by rw [m.2.2.1, m'.2.1]; unfold exi_101; simp only [c0, c1, c2, curve_point_vanishing_of_fiber_hypotheses]; ring)
  have spe_100 := e 3 3 (-1) (by simp)
    (by rw [m.2.2.2, m'.2.2.2]; unfold exi_101; simp only [c0, c1, c2, curve_point_vanishing_of_fiber_hypotheses]; ring)
  refine Finset.sup_le fun k _ => ?_
  fin_cases k
  · exact e0
  · exact e1
  · exact e2
  · exact spe_100

theorem scaled_linear_combination_bound {F : Type} [Field F] (w : Valuation F Γ) (r1 add_le_mul_add_div X Y : F) (N E : Γ)
    (h1 : w (4 * r1) ≤ N) (h3 : w (4 * add_le_mul_add_div) ≤ N) (hX : w X ≤ E * N ^ 2) (hY : w Y ≤ E * N ^ 2) :
    w (4 * (r1 * X + add_le_mul_add_div * Y)) ≤ E * N ^ 3 := by
  have e : 4 * (r1 * X + add_le_mul_add_div * Y) = (4 * r1) * X + (4 * add_le_mul_add_div) * Y := by ring
  rw [e]
  have b : ∀ r Z : F, w r ≤ N → w Z ≤ E * N ^ 2 → w (r * Z) ≤ E * N ^ 3 := by
    intro r Z hr int_109
    rw [map_mul]
    calc w r * w Z ≤ N * (E * N ^ 2) := mul_le_mul' hr int_109
      _ = E * N ^ 3 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  exact le_trans (Valuation.map_add _ _ _) (max_le (b _ _ h1 hX) (b _ _ h3 hY))

theorem twisted_determinant_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (h_loc_4792 : w (4 * δ ζ) ≤ 1) :
    wei_130 D w δ a ≤ max (wei_130 D w δ (pro_100 ζ 2 a)) (f670928 D w a) := by
  have hw1 := valuation_eq_one_of_pow_eq_neg_one w ζ hζ
  have am := hap.mul
  simp only [Nat.cast_ofNat] at am
  have hn : n746359 w (pro_100 ζ 2 a) = n746359 w a := by
    have := sup_104 w a ζ hζ (2, false)
    simpa [exi_103, max_101] using this
  have hep : f670928 D w (pro_100 ζ 2 a) = f670928 D w a := by
    have := invariant_eq_of_twist D w a ζ hζ hD (2, false)
    simpa [exi_103, max_101] using this
  obtain ⟨c, hcd⟩ : ∃ c, c = pro_100 ζ 2 a := ⟨_, rfl⟩
  rw [← hcd] at hn hep ⊢
  set N := n746359 w a with h_loc_1758
  by_cases hN : N = 0
  · refine Finset.sup_le fun k _ => ?_
    unfold exi_136; rw [← h_loc_1758, hN, zero_pow (by norm_num), div_zero]; exact zero_le
  have c0 : c 0 = a 0 := by rw [hcd]; rfl
  have c1 : c 1 = ζ * a 3 := by rw [hcd]; rfl
  have c2 : c 2 = a 2 := by rw [hcd]; rfl
  have curve_point_vanishing_of_fiber_hypotheses : c 3 = ζ * a 1 := by rw [hcd]; rfl
  have hDz : ∀ x, D (ζ * x) = ζ * D x := fun x => by
    rw [D.leibniz, hD, smul_zero, add_zero, smul_eq_mul]
  have hr : ∀ x, w x ≤ N → w (4 * (δ (ζ * x) - ζ * δ x)) ≤ N := by
    intro x hx
    have e : 4 * (δ (ζ * x) - ζ * δ x) = 4 * (δ (ζ * x) - ζ * δ x - x * δ ζ) + x * (4 * δ ζ) := by
      ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · rw [map_mul]
      refine le_trans (mul_le_of_le_one_left zero_le ?_) ?_
      · rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
        exact mul_le_one' h2.le h2.le
      · refine le_trans (am ζ x) ?_
        rw [hw1, one_mul]
        exact le_trans (mul_le_of_le_one_left zero_le h2.le) hx
    · rw [map_mul]; exact le_trans (mul_le_of_le_one_right zero_le h_loc_4792) hx
  have r1 := hr (a 3) (truncated_coefficient_le w a 3)
  have add_le_mul_add_div := hr (a 1) (truncated_coefficient_le w a 1)
  have mat_106 : ∀ i j, w (exi_101 D c i j) ≤ f670928 D w a * N ^ 2 := fun i j => by
    have := valuation_entry_le_factor_mul_norm_sq (D := D) w c (by rw [hn]; exact hN) i j
    rwa [hn, hep] at this
  have h_le_5204 : ∀ i j, w (-exi_101 D c i j) ≤ f670928 D w a * N ^ 2 := fun i j => by
    rw [Valuation.map_neg]; exact mat_106 i j
  have h0 : w (0 : F) ≤ f670928 D w a * N ^ 2 := by rw [map_zero]; exact zero_le
  have m := four_coordinate_identity D δ a
  have m' := four_coordinate_identity D δ c
  have e : ∀ k k' (s X Y : F), w s = 1 → w X ≤ f670928 D w a * N ^ 2 → w Y ≤ f670928 D w a * N ^ 2 →
      m768693 D δ c k' - 4 * ((δ (ζ * a 3) - ζ * δ (a 3)) * X + (δ (ζ * a 1) - ζ * δ (a 1)) * Y) =
        s * m768693 D δ a k → exi_136 D w δ a k ≤ max (wei_130 D w δ c) (f670928 D w a) := by
    intro k k' s X Y hs hX hY h
    have hb : w (m768693 D δ a k) ≤ max (w (m768693 D δ c k')) (f670928 D w a * N ^ 3) := by
      rw [valuation_eq_of_unit_mul_2 w _ _ s hs h]
      exact le_trans (Valuation.map_sub _ _ _)
        (max_le_max le_rfl (scaled_linear_combination_bound w _ _ X Y N _ r1 add_le_mul_add_div hX hY))
    have := div_le_max_of_le_max_mul (pow_ne_zero 3 hN) hb
    unfold exi_136
    refine le_trans this (max_le_max ?_ le_rfl)
    have : w (m768693 D δ c k') / N ^ 3 = exi_136 D w δ c k' := by unfold exi_136; rw [hn]
    rw [this]; exact balancing_value_le_evaluation _ _ _ _
  have e0 := e 0 0 (-ζ ^ 2) (exi_101 D c 2 3) (exi_101 D c 1 2) (by simp [hw1]) (mat_106 2 3) (mat_106 1 2)
    (by rw [m.1, m'.1]; unfold exi_101; simp only [c0, c1, c2, curve_point_vanishing_of_fiber_hypotheses, hDz]; ring)
  have spe_100 := e 3 1 (-ζ) 0 (exi_101 D c 0 2) (by simp [hw1]) h0 (mat_106 0 2)
    (by rw [m.2.2.2, m'.2.1]; unfold exi_101; simp only [c0, c1, c2, curve_point_vanishing_of_fiber_hypotheses, hDz]; ring)
  have e2 := e 2 2 (-ζ ^ 2) (-exi_101 D c 0 3) (exi_101 D c 0 1) (by simp [hw1]) (h_le_5204 0 3) (mat_106 0 1)
    (by rw [m.2.2.1, m'.2.2.1]; unfold exi_101; simp only [c0, c1, c2, curve_point_vanishing_of_fiber_hypotheses, hDz]; ring)
  have e1 := e 1 3 (-ζ) (-exi_101 D c 0 2) 0 (by simp [hw1]) (h_le_5204 0 2) h0
    (by rw [m.2.1, m'.2.2.2]; unfold exi_101; simp only [c0, c1, c2, curve_point_vanishing_of_fiber_hypotheses, hDz]; ring)
  refine Finset.sup_le fun k _ => ?_
  fin_cases k
  · exact e0
  · exact e1
  · exact e2
  · exact spe_100

theorem scaled_root_derivative_bound (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (w : Valuation F Γ) (δ : F → F) (ζ : F) (lattice_period_condition_holds : Bou_100) (h2 : w 2 < 1)
    (hap : WeightedFiberEstimate 2 w δ) (hζ : ζ ^ 8 = -1) : w (4 * δ ζ) ≤ 1 := by
  have h_loc_7101 : (2 : F) ≠ 0 := by
    have : algebraMap K F 2 ≠ 0 := (map_ne_zero _).mpr two_ne_zero
    rwa [map_ofNat] at this
  have hw1 := valuation_eq_one_of_pow_eq_neg_one w ζ hζ
  have am := hap.mul
  simp only [Nat.cast_ofNat] at am
  obtain ⟨b, hb⟩ : ∃ b : Fin 4 → F, b = ![1, 0, 0, ζ] := ⟨_, rfl⟩
  have exi_122 : b 0 = 1 := by rw [hb]; rfl
  have evr_100 : b 1 = 0 := by rw [hb]; rfl
  have blm_100 : b 2 = 0 := by rw [hb]; rfl
  have def_100 : b 3 = ζ := by rw [hb]; rfl
  have r := (lattice_period_condition_holds K F w δ h2 hap).1 b (by rw [exi_122, evr_100, blm_100, def_100, hζ]; ring)
  have hnb : n746359 w b = 1 := by
    rw [tuple_max_eq_nested_max_1, exi_122, evr_100, blm_100, def_100, map_one, map_zero, hw1]; simp
  rw [hnb, one_pow, mul_one, exi_122, evr_100, blm_100, def_100] at r
  have hq : (1 ^ 4 + ζ ^ 4 - 0 ^ 4 - 0 ^ 4 : F) ^ 2 = 2 * ζ ^ 4 := by linear_combination hζ
  rw [hq, mul_div_cancel_left₀ _ h_loc_7101] at r
  have exists_normalized_moment_derivative : w (δ 1) ≤ 1 := by
    have := am 1 1
    rw [mul_one, one_mul, map_one, mul_one, show δ 1 - δ 1 - δ 1 = -δ 1 by ring,
      Valuation.map_neg] at this
    exact le_trans this (by simpa using h2.le)
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2.le h2.le
  have e : ζ ^ 7 * (4 * δ ζ) = (4 * (1 ^ 7 * δ 1 + ζ ^ 7 * δ ζ - 0 ^ 7 * δ 0 - 0 ^ 7 * δ 0) +
      ζ ^ 4) - (4 * δ 1 + ζ ^ 4) := by ring
  have : w (ζ ^ 7 * (4 * δ ζ)) ≤ 1 := by
    rw [e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le (le_trans r h2.le) ?_)
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · rw [map_mul]; exact mul_le_one' h4 exists_normalized_moment_derivative
    · rw [map_pow, hw1, one_pow]
  rwa [map_mul, map_pow, hw1, one_pow, one_mul] at this

theorem twisted_fiber_comparison {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (h2 : w 2 < 1) (hap : WeightedFiberEstimate 2 w δ) (h_loc_4792 : w (4 * δ ζ) ≤ 1) (q : Fin 3 × Bool) :
    wei_130 D w δ a ≤ max (wei_130 D w δ (exi_103 a ζ q)) (f670928 D w a) := by
  obtain ⟨i, s⟩ := q
  have hf : wei_130 D w δ a ≤ max (wei_130 D w δ (pro_100 ζ i a)) (f670928 D w a) := by
    fin_cases i
    · exact le_max_of_le_left le_rfl
    · exact le_max_of_le_left (reciprocal_estimate_swap D w δ a ζ hζ)
    · exact twisted_determinant_bound D w δ a ζ hζ hD h2 hap h_loc_4792
  cases s
  · simpa [exi_103, max_101] using hf
  · simp only [exi_103, max_101, ite_true]
    rw [evaluation_swap]; exact hf

theorem uniform_values_of_reindex {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F)
    (hζ : ζ ^ 8 = -1) (q : Fin 3 × Bool) (h : ∀ i, w (exi_103 a ζ q i) = n746359 w a) :
    ∀ j, w (a j) = n746359 w a := by
  have hw1 := valuation_eq_one_of_pow_eq_neg_one w ζ hζ
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  obtain ⟨i, s⟩ := q
  intro j
  fin_cases i <;> cases s <;> fin_cases j <;>
    simp [exi_103, max_101, pro_100, exi_116, map_mul, hw1] at h0 h1 h2 h3 ⊢ <;> assumption

theorem max_attained_of_eighth_power_close {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hm : max (w x) (w y) = N) (hb : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  rcases lt_or_eq_of_le (le_max_left (w x) (w y)) with hx | hx <;>
    rcases lt_or_eq_of_le (le_max_right (w x) (w y)) with hy | hy
  · rw [hm] at hx hy
    exact absurd hm (ne_of_lt (max_lt hx hy))
  · rw [hm] at hx hy
    have e : x ^ 8 - y ^ 8 = -(y ^ 8) + x ^ 8 := by ring
    have : w (x ^ 8) < w (-(y ^ 8)) := by
      rw [Valuation.map_neg, map_pow, map_pow, hy]; exact pow_lt_pow_left₀ hx zero_le (by norm_num)
    rw [e, Valuation.map_add_eq_of_lt_left _ this, Valuation.map_neg, map_pow, hy] at hb
    exact absurd hb (lt_irrefl _)
  · rw [hm] at hx hy
    have : w (-(y ^ 8)) < w (x ^ 8) := by
      rw [Valuation.map_neg, map_pow, map_pow, hx]; exact pow_lt_pow_left₀ hy zero_le (by norm_num)
    rw [sub_eq_add_neg, Valuation.map_add_eq_of_lt_left _ this, map_pow, hx] at hb
    exact absurd hb (lt_irrefl _)
  · rw [hm] at hx hy; exact ⟨hx, hy⟩

theorem normalized_height_product_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (hs : Com_101 D c) (he : e721402 w c = 1) (hnb : o097893 w c ≤ 1) :
    max ((o153732 D w c * f670928 D w c) ^ 2) (p531163 D w c) ≤ f670928 D w c ^ 4 := by
  have hN : n746359 w c ≠ 0 := valuation_factor_ne_zero w c hs.ne
  have hnn : o153732 D w c ≤ f670928 D w c := by
    unfold o153732
    rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hN))]
    exact max_le (valuation_entry_le_factor_mul_norm_sq w c hN 0 1) (valuation_entry_le_factor_mul_norm_sq w c hN 2 3)
  refine max_le ?_ ?_
  · calc (o153732 D w c * f670928 D w c) ^ 2 ≤ (f670928 D w c * f670928 D w c) ^ 2 :=
          pow_le_pow_left₀ zero_le (mul_le_mul_left hnn _) 2
      _ = f670928 D w c ^ 4 := by rw [← sq, ← pow_mul]
  · unfold p531163
    rw [he, one_pow, one_pow, one_mul, mul_one, mul_div_assoc]
    refine mul_le_of_le_one_right zero_le ?_
    by_cases hm : max (o097893 w c) (w 4) = 0
    · rw [hm, div_zero]; exact zero_le
    · rw [div_le_one₀ (zero_lt_iff.mpr hm), sq]
      exact le_trans (mul_le_of_le_one_right zero_le hnb) (le_max_left _ _)

theorem transformed_fiber_comparison (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : Com_101 D a) (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice)
    (hlo_118 : ¬ ∃ q, measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q))
    (h_loc_13445 : measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q))
    (h_le_3797 : ¬ e721402 (S.w d) (exi_103 a (algebraMap K F z) q) < 1) (hn : o097893 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1)
    (ht : o153732 D S.wei_121 (exi_103 a (algebraMap K F z) q) < f670928 D S.wei_121 (exi_103 a (algebraMap K F z) q)) :
    eta_100 (valuation_parameter_1 D (S.w d) (S.δ d) a (algebraMap K F z)) = eta_100 (valuation_parameter_1 D S.wei_121 S.δ0 a (algebraMap K F z)) := by
  set ζ := algebraMap K F z with h_diff_4
  have hζ : ζ ^ 8 = -1 := by rw [h_diff_4, ← map_pow, hz, map_neg, map_one]
  have hD : D ζ = 0 := D.map_algebraMap z
  have int_109 : ∀ g, Z (S.wei_121 g) := fun g => mem_order_kernel_of_order_zero (S.sum_compl_eq_zero_1 g)
  have H : ∀ g, L (S.w d g) = L (S.wei_121 g) := fun g =>
    linear_value_eq (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.wei_121 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h_loc_17252 : S.w d 2 < 1 := lt_of_map_lt (by
    rw [H, map_one]; simpa using strict_mono_on_l (int_109 2) one_satisfies_condition h2)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.wei_121 (S.δ d g - S.δ0 g - φ * D g) ≤ S.wei_121 2 * S.wei_121 g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hc' : ∀ g, S.wei_121 (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.wei_121 2 * S.wei_121 g := by
    intro g
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact hc g
  have hs : Com_101 D (exi_103 a ζ q) := (h_le_3895 K F D S.wei_121 S.δ0 a ζ h2 S.mul_vec_projection hζ ha q).1
  have hxd : valuation_parameter_1 D (S.w d) (S.δ d) a ζ = distinguished_value_1 D (S.w d) (S.δ d) (exi_103 a ζ q) :=
    ((h_le_3895 K F D (S.w d) (S.δ d) a ζ h_loc_17252 (S.ap d) hζ ha q).2 h_loc_13445).1
  set c := exi_103 a ζ q with hcd
  have h_loc_12239 : ∀ {x y : Γ}, Z x → Z y → L x ≤ L y → x ≤ y := fun hx hy h =>
    not_lt.mp fun h' => absurd (strict_mono_on_l hy hx h') (not_lt.mpr h)
  have h_loc_19555 : e721402 (S.w d) c = 1 := le_antisymm (valuation_ratio_le_one _ _) (not_lt.mp h_le_3797)
  have ReductionCompatible := h_loc_13445
  unfold measure_regular_on at ReductionCompatible
  rw [if_neg h_le_3797] at ReductionCompatible
  obtain ⟨reindex_sum_matrix, h_arg_900, -, h_arg_1536⟩ := ReductionCompatible
  have matrix_regularity_of_small_parameter : e721402 S.wei_121 c = 1 := le_antisymm (valuation_ratio_le_one _ _)
    (h_loc_12239 one_satisfies_condition (valuation_tuple_satisfies_relation _ int_109 _) (by rw [map_one, ← level_eq_of_valuation_level_eq S.wei_121 (S.w d) H c, h_loc_19555, map_one]))
  have h_loc_19632 : e721402 S.wei_121 (exi_116 c) = 1 := le_antisymm (valuation_ratio_le_one _ _)
    (h_loc_12239 one_satisfies_condition (valuation_tuple_satisfies_relation _ int_109 _) (by rw [map_one, ← level_eq_of_valuation_level_eq S.wei_121 (S.w d) H (exi_116 c), reindex_sum_matrix, map_one]))
  have hj0 : f670928 D S.wei_121 c ≤ wei_130 D S.wei_121 S.δ0 c := by
    by_contra h
    apply hlo_118
    refine ⟨q, ?_⟩
    unfold measure_regular_on
    rw [if_neg (by rw [matrix_regularity_of_small_parameter]; exact lt_irrefl 1)]
    exact ⟨h_loc_19632, hn, ht, not_le.mp h⟩
  have lie_103 : n746359 S.wei_121 c ≠ 0 := valuation_factor_ne_zero _ c hs.ne
  have h_lt_475 : 0 < f670928 D S.wei_121 c := zero_lt_iff.mpr (derivative_pairing_ne_zero _ c hs)
  have h_le_7530 : wei_130 D S.wei_121 (S.δ d) c ≤ f670928 D S.wei_121 c :=
    h_loc_12239 (jacobian_bound_zero_order _ int_109 _ _) (transform_satisfies_condition _ int_109 _)
      (by rw [← evaluation_log_congr S.wei_121 (S.w d) H, ← quadruple_value_congr S.wei_121 (S.w d) H]; exact monotone_on_unit_interval h_arg_1536.le)
  have h_le_8224 : f670928 D S.wei_121 c ≤ wei_130 D S.wei_121 (S.δ d) c := by
    by_contra h
    rw [not_le] at h
    have := reciprocal_derivation_bound S.wei_121 (S.δ d) S.δ0 (-φ) hc' c lie_103
    exact absurd hj0 (not_le.mpr (lt_of_le_of_lt this
      (max_lt h (mul_lt_of_lt_one_left h_lt_475 (valuation_eight_lt_one _ h2)))))
  have szp_100 : ∀ i, S.wei_121 (c i) = n746359 S.wei_121 c := by
    have h_loc_15901 : max (S.wei_121 (c 0)) (S.wei_121 (c 1)) = n746359 S.wei_121 c := by
      have := matrix_regularity_of_small_parameter; unfold e721402 at this; exact (div_eq_one_iff_eq lie_103).mp this
    have h_loc_1303 : max (S.wei_121 (c 2)) (S.wei_121 (c 3)) = n746359 S.wei_121 c := by
      have := h_loc_19632; unfold e721402 at this
      rw [valuation_size_transform] at this
      exact (div_eq_one_iff_eq lie_103).mp this
    have extract_matrix_block : S.wei_121 (c 0 ^ 8 - c 1 ^ 8) < n746359 S.wei_121 c ^ 8 := by
      have := hn; unfold o097893 loc_100 at this
      rwa [div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ lie_103))] at this
    have analytic_index_matrix : S.wei_121 (c 2 ^ 8 - c 3 ^ 8) < n746359 S.wei_121 c ^ 8 := by
      rw [show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 by linear_combination -hs.eq]; exact extract_matrix_block
    obtain ⟨p0, p1⟩ := max_attained_of_eighth_power_close S.wei_121 _ _ _ h_loc_15901 extract_matrix_block
    obtain ⟨p2, projection_eq_of_bracket_eq_zero⟩ := max_attained_of_eighth_power_close S.wei_121 _ _ _ h_loc_1303 analytic_index_matrix
    intro i
    fin_cases i
    · exact p0
    · exact p1
    · exact p2
    · exact projection_eq_of_bracket_eq_zero
  have h_loc_8594 : WeightedFiberEstimate 2 S.wei_121 (S.δ d) := weighted_estimate_derivation_perturbation D S.wei_121 S.δ0 (S.δ d) φ S.mul_vec_projection hc
  have core := generic_fiber_minor_estimate K F D S.wei_121 (S.δ d) c lattice_period_condition_holds h2 h_loc_8594 hs szp_100 hn ht h_le_7530 h_le_8224
  have hnc : n746359 S.wei_121 c = n746359 S.wei_121 a := sup_104 S.wei_121 a ζ hζ q
  have h_loc_18549 := uniform_values_of_reindex S.wei_121 a ζ hζ q (fun i => by rw [← hnc]; exact szp_100 i)
  have h_loc_24857 : n746359 S.wei_121 a ≠ 0 := valuation_factor_ne_zero _ a ha.ne
  have h_loc_1940 : ¬ ∃ q', e721402 S.wei_121 (exi_103 a ζ q') < 1 := by
    rintro ⟨q', h⟩
    rw [oscillation_lt_one_iff S.wei_121 a ζ hζ h_loc_24857] at h
    exact absurd h.1 (by rw [h_loc_18549]; exact lt_irrefl _)
  have hx0 : valuation_parameter_1 D S.wei_121 S.δ0 a ζ = max (f670928 D S.wei_121 a) (wei_130 D S.wei_121 S.δ0 a) ^ 4 := by
    unfold valuation_parameter_1; rw [dif_neg hlo_118, dif_neg h_loc_1940]
  have h_loc_20526 : f670928 D S.wei_121 c = f670928 D S.wei_121 a := invariant_eq_of_twist D S.wei_121 a ζ hζ hD q
  have hjc : wei_130 D S.wei_121 S.δ0 c ≤ f670928 D S.wei_121 c :=
    le_trans (reciprocal_derivation_bound S.wei_121 (S.δ d) S.δ0 (-φ) hc' c lie_103)
      (max_le h_le_7530 (mul_le_of_le_one_left zero_le (valuation_eight_lt_one _ h2).le))
  have h_loc_4792 := scaled_root_derivative_bound K F S.wei_121 S.δ0 ζ lattice_period_condition_holds h2 S.mul_vec_projection hζ
  have h_ne_28 : wei_130 D S.wei_121 S.δ0 a ≤ f670928 D S.wei_121 a := by
    refine le_trans (twisted_fiber_comparison D S.wei_121 S.δ0 a ζ hζ hD h2 S.mul_vec_projection h_loc_4792 q) (max_le ?_ le_rfl)
    rw [← h_loc_20526]; exact hjc
  apply first_coordinate_eq
  rw [hxd, hx0, max_eq_left h_ne_28]
  unfold distinguished_value_1
  rw [if_pos (by rw [h_loc_19555, one_pow]; exact h_arg_900)]
  have hle := normalized_height_product_bound D (S.w d) c hs h_loc_19555 h_arg_900.le
  have smo_100 : L (S.w d (valuation_center_1 D (S.δ d) c) ^ 2) = L (f670928 D (S.w d) c ^ 4) := by
    rw [map_pow, H, core, map_pow, map_pow, quadruple_value_congr S.wei_121 (S.w d) H, ← pow_mul]
  rw [map_max_1, smo_100, max_eq_right (monotone_on_unit_interval hle), map_pow, map_pow, quadruple_value_congr S.wei_121 (S.w d) H, h_loc_20526]


lemma log_reflects_order {x y : Γ} (hx : Z x) (hy : Z y) (h : L x ≤ L y) : x ≤ y :=
  le_of_not_gt fun h' => not_le.mpr (strict_mono_on_l hy hx h') h

lemma exists_root_scaled_reindex {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    ∃ π ρ : Fin 4 → Fin 4, ∃ u : Fin 4 → F, (∀ i, π (ρ i) = i) ∧ (∀ i, u i = 1 ∨ u i = ζ) ∧
      ∀ i, exi_103 a ζ q i = u i * a (π i) := by
  obtain ⟨k, s⟩ := q
  fin_cases k <;> cases s
  · refine ⟨![0, 1, 2, 3], ![0, 1, 2, 3], fun _ => 1, by decide, fun _ => Or.inl rfl, ?_⟩
    intro i; fin_cases i <;> simp [exi_103, max_101, pro_100]
  · refine ⟨![2, 3, 0, 1], ![2, 3, 0, 1], fun _ => 1, by decide, fun _ => Or.inl rfl, ?_⟩
    intro i; fin_cases i <;> simp [exi_103, max_101, pro_100, exi_116]
  · refine ⟨![0, 2, 1, 3], ![0, 2, 1, 3], fun _ => 1, by decide, fun _ => Or.inl rfl, ?_⟩
    intro i; fin_cases i <;> simp [exi_103, max_101, pro_100, exi_116]
  · refine ⟨![1, 3, 0, 2], ![2, 0, 3, 1], fun _ => 1, by decide, fun _ => Or.inl rfl, ?_⟩
    intro i; fin_cases i <;> simp [exi_103, max_101, pro_100, exi_116]
  · refine ⟨![0, 3, 2, 1], ![0, 3, 2, 1], ![1, ζ, 1, ζ], by decide, ?_, ?_⟩
    · intro i; fin_cases i <;> simp
    · intro i; fin_cases i <;> simp [exi_103, max_101, pro_100, exi_116]
  · refine ⟨![2, 1, 0, 3], ![2, 1, 0, 3], ![1, ζ, 1, ζ], by decide, ?_, ?_⟩
    · intro i; fin_cases i <;> simp
    · intro i; fin_cases i <;> simp [exi_103, max_101, pro_100, exi_116]

lemma scaled_wronskian_formula {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (a b u : Fin 4 → F) (π : Fin 4 → Fin 4) (hb : ∀ i, b i = u i * a (π i))
    (hu : ∀ i, D (u i) = 0) (i j : Fin 4) : exi_101 D b i j = u i * u j * exi_101 D a (π i) (π j) := by
  simp only [exi_101, hb, Derivation.leibniz, hu, smul_eq_mul, mul_zero, add_zero]
  ring

lemma reindex_preserves_derivative_height {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q0 : Fin 3 × Bool) : f670928 D w (exi_103 a ζ q0) = f670928 D w a := by
  obtain ⟨π, ρ, u, hπ, hu, hc⟩ := exists_root_scaled_reindex a ζ q0
  have hw : ∀ i, w (u i) = 1 := fun i => by
    rcases hu i with h | h
    · rw [h, map_one]
    · rw [h, valuation_eq_one_of_pow_eq_neg_one w ζ hζ]
  have h_loc_14607 : ∀ i, D (u i) = 0 := fun i => by
    rcases hu i with h | h
    · rw [h, Derivation.map_one_eq_zero]
    · rw [h, hD]
  have hp : ∀ i j, w (exi_101 D (exi_103 a ζ q0) i j) = w (exi_101 D a (π i) (π j)) := fun i j => by
    rw [scaled_wronskian_formula a _ u π hc h_loc_14607, map_mul, map_mul, hw, hw, one_mul, one_mul]
  unfold f670928
  rw [sup_104 w a ζ hζ]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => by
      rw [hp]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D a q.1 q.2))
        (Finset.mem_univ (π q.1, π q.2))
  · exact Finset.sup_le fun q _ => by
      have e : w (exi_101 D a q.1 q.2) = w (exi_101 D (exi_103 a ζ q0) (ρ q.1) (ρ q.2)) := by
        rw [hp, hπ, hπ]
      rw [e]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (exi_101 D (exi_103 a ζ q0) q.1 q.2))
        (Finset.mem_univ (ρ q.1, ρ q.2))

lemma scaled_root_error_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : WeightedFiberEstimate 2 w δ) (h2 : w 2 < 1) (h_le_6587 : w 2 ≠ 0) (ζ : F) (hζ : ζ ^ 8 = -1) :
    w (4 * δ ζ) ≤ 1 := by
  have hm : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := fun g h => by
    have := hap.mul g h; rwa [Nat.cast_ofNat] at this
  have log_height_add_le_of_finrank_le : ∀ g h, w (δ (g + h) - δ g - δ h) ≤ w 2 * max (w g) (w h) := fun g h => by
    have := hap.add g h; rwa [Nat.cast_ofNat] at this
  have h1 := valuation_eq_one_of_pow_eq_neg_one w ζ hζ
  have h_le_4976 : w 2 ≤ 1 := h2.le
  have prime_bound_le : δ 0 = 0 := by
    have := hm 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
    exact (Valuation.zero_iff w).mp (le_antisymm this zero_le)
  have hδ1 : w (δ 1) ≤ w 2 := by
    have := hm 1 1
    have e : δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 := by rw [one_mul, one_mul]; ring
    rwa [e, Valuation.map_neg, map_one, mul_one, mul_one] at this
  have h_loc_18390 : w (δ (-1)) ≤ w 2 := by
    have := log_height_add_le_of_finrank_le 1 (-1)
    simp only [add_neg_cancel, prime_bound_le, map_one, Valuation.map_neg, max_self, mul_one] at this
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ hδ1)
    rw [Valuation.map_neg]; exact this
  have e1 := hm ζ ζ
  have e2 := hm (ζ * ζ) (ζ * ζ)
  have spe_100 := hm (ζ * ζ * (ζ * ζ)) (ζ * ζ * (ζ * ζ))
  have h_le_3210 : ζ * ζ * (ζ * ζ) * (ζ * ζ * (ζ * ζ)) = -1 := by rw [← hζ]; ring
  rw [h_le_3210] at spe_100
  simp only [map_mul, h1, mul_one] at e1 e2 spe_100
  have key : 2 * ζ ^ 7 * (4 * δ ζ) = δ (-1)
      - (δ (-1) - ζ * ζ * (ζ * ζ) * δ (ζ * ζ * (ζ * ζ)) - ζ * ζ * (ζ * ζ) * δ (ζ * ζ * (ζ * ζ)))
      - 2 * (ζ * ζ * (ζ * ζ)) * (δ (ζ * ζ * (ζ * ζ)) - ζ * ζ * δ (ζ * ζ) - ζ * ζ * δ (ζ * ζ))
      - 4 * (ζ * ζ * (ζ * ζ)) * (ζ * ζ) * (δ (ζ * ζ) - ζ * δ ζ - ζ * δ ζ) := by ring
  have exists_norm_reduction : w (2 * ζ ^ 7 * (4 * δ ζ)) ≤ w 2 := by
    rw [key]
    have invariant_period_coefficient : w 4 ≤ 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h_le_4976 h_le_4976
    refine Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _ h_loc_18390 ?_) ?_) ?_
    · exact spe_100
    · simp only [map_mul, h1, mul_one]
      exact le_trans (mul_le_mul_right e2 _) (mul_le_of_le_one_right zero_le h_le_4976)
    · simp only [map_mul, h1, mul_one]
      exact le_trans (mul_le_of_le_one_left zero_le invariant_period_coefficient) e1
  rw [show (2 : F) * ζ ^ 7 * (4 * δ ζ) = 2 * (ζ ^ 7 * (4 * δ ζ)) by ring, map_mul, map_mul,
    map_pow, h1, one_pow, one_mul] at exists_norm_reduction
  calc w (4 * δ ζ) = (w 2)⁻¹ * (w 2 * w (4 * δ ζ)) := by
        rw [← mul_assoc, inv_mul_cancel₀ h_le_6587, one_mul]
    _ ≤ (w 2)⁻¹ * w 2 := mul_le_mul_right exists_norm_reduction _
    _ = 1 := inv_mul_cancel₀ h_le_6587

lemma reindexed_height_comparison {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (hap : WeightedFiberEstimate 2 w δ) (h2 : w 2 < 1) (h_le_6587 : w 2 ≠ 0)
    (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (hn : n746359 w a ≠ 0)
    (q0 : Fin 3 × Bool) :
    w (m768693 D δ (exi_103 a ζ q0) 2) ≤ max (wei_130 D w δ a) (f670928 D w a) * n746359 w a ^ 3 := by
  set M := max (wei_130 D w δ a) (f670928 D w a) * n746359 w a ^ 3 with hM
  have h1 := valuation_eq_one_of_pow_eq_neg_one w ζ hζ
  have hk : ∀ k, w (m768693 D δ a k) ≤ M := fun k => by
    have := balancing_value_le_evaluation (D := D) w δ a k
    unfold exi_136 at this
    rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))] at this
    exact le_trans this (mul_le_mul_left (le_max_left _ _) _)
  have h_loc_16582 : f670928 D w a * n746359 w a ^ 3 ≤ M := mul_le_mul_left (le_max_right _ _) _
  have hp : ∀ x j l, w x ≤ n746359 w a → w (x * exi_101 D a j l) ≤ M := fun x j l hx => by
    rw [map_mul]
    refine le_trans ?_ h_loc_16582
    calc w x * w (exi_101 D a j l) ≤ n746359 w a * (f670928 D w a * n746359 w a ^ 2) :=
          mul_le_mul' hx (valuation_entry_le_factor_mul_norm_sq w a hn j l)
      _ = f670928 D w a * n746359 w a ^ 3 := by rw [pow_succ' _ 2]; ac_rfl
  have h4 := scaled_root_error_bound w δ hap h2 h_le_6587 ζ hζ
  have hB : ∀ i j l, w (4 * δ ζ * (ζ * (a i * exi_101 D a j l))) ≤ M := fun i j l => by
    rw [map_mul, Valuation.map_mul w ζ, h1, one_mul]
    exact le_trans (mul_le_of_le_one_left zero_le h4) (hp _ j l (truncated_coefficient_le w a i))
  have hm : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := fun g h => by
    have := hap.mul g h; rwa [Nat.cast_ofNat] at this
  have h_loc_9582 : w 8 ≤ 1 := (valuation_eight_lt_one w h2).le
  have hE : ∀ i j l, w (4 * (ζ * ((δ (ζ * a i) - ζ * δ (a i) - a i * δ ζ) * exi_101 D a j l))) ≤ M :=
    fun i j l => by
      have e := hm ζ (a i)
      rw [h1, one_mul] at e
      rw [map_mul, map_mul, h1, one_mul, map_mul]
      refine le_trans ?_ h_loc_16582
      calc w 4 * (w (δ (ζ * a i) - ζ * δ (a i) - a i * δ ζ) * w (exi_101 D a j l))
          ≤ w 4 * ((w 2 * n746359 w a) * (f670928 D w a * n746359 w a ^ 2)) :=
            mul_le_mul_right (mul_le_mul' (le_trans e (mul_le_mul_right (truncated_coefficient_le w a i) _))
              (valuation_entry_le_factor_mul_norm_sq w a hn j l)) _
        _ = w 8 * (f670928 D w a * n746359 w a ^ 3) := by rw [valuation_eight_eq_mul, pow_succ' _ 2]; ac_rfl
        _ ≤ f670928 D w a * n746359 w a ^ 3 := mul_le_of_le_one_left zero_le h_loc_9582
  have hneg : ∀ k, w (-(ζ ^ 2 * m768693 D δ a k)) ≤ M := fun k => by
    rw [Valuation.map_neg, map_mul, map_pow, h1, one_pow, one_mul]; exact hk k
  obtain ⟨k, s⟩ := q0
  fin_cases k <;> cases s
  · convert hk 2 using 3
    simp [exi_103, max_101, pro_100]
  · convert hk 0 using 2
    exact shifted_minor_eq_initial_minor δ a
  · convert hk 1 using 2
    simp [m768693, row_100, Matrix.det_fin_three, exi_103, max_101, pro_100, Fin.succAbove]
  · convert hk 0 using 1
    rw [← Valuation.map_neg]
    congr 1
    simp [m768693, row_100, Matrix.det_fin_three, exi_103, max_101, pro_100, exi_116, Fin.succAbove]
    ring
  · calc w (m768693 D δ (exi_103 a ζ _) 2) = w (-(ζ ^ 2 * m768693 D δ a 2) + 4 * δ ζ * (ζ * (a 0 * exi_101 D a 1 3)) +
          (4 * (ζ * ((δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ) * exi_101 D a 0 3)) -
            4 * (ζ * ((δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ) * exi_101 D a 0 1)))) := by
          congr 1
          simp only [m768693, coefficient_det_third]
          simp [exi_103, max_101, pro_100, exi_101, Derivation.leibniz, hD]
          ring
      _ ≤ M := Valuation.map_add_le _ (Valuation.map_add_le _ (hneg 2) (hB 0 1 3))
          (Valuation.map_sub_le _ (hE 1 0 3) (hE 3 0 1))
  · calc w (m768693 D δ (exi_103 a ζ _) 2) = w (-(ζ ^ 2 * m768693 D δ a 0) + 4 * δ ζ * (ζ * (a 2 * exi_101 D a 3 1)) +
          (4 * (ζ * ((δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ) * exi_101 D a 2 1)) -
            4 * (ζ * ((δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ) * exi_101 D a 2 3)))) := by
          congr 1
          simp only [m768693, coefficient_det_third]
          simp [exi_103, max_101, pro_100, exi_116, exi_101, row_100, Matrix.det_fin_three, Fin.succAbove,
            Derivation.leibniz, hD]
          ring
      _ ≤ M := Valuation.map_add_le _ (Valuation.map_add_le _ (hneg 0) (hB 2 3 1))
          (Valuation.map_sub_le _ (hE 3 2 1) (hE 1 2 3))

theorem bounded_correspondence_fiber_estimate (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir)
    (hz : z ^ 8 = -1) (ha : Com_101 D a) (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice)
    (hlo_118 : ¬ ∃ q, measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q))
    (h_loc_13445 : ¬ ∃ q, measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q))
    (h_loc_1940 : ¬ ∃ q, e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1)
    (h_le_3797 : ∃ q, e721402 (S.w d) (exi_103 a (algebraMap K F z) q) < 1)
    (blo_104 : wei_130 D S.wei_121 S.δ0 a ≤ f670928 D S.wei_121 a) :
    eta_100 (valuation_parameter_1 D (S.w d) (S.δ d) a (algebraMap K F z)) = eta_100 (valuation_parameter_1 D S.wei_121 S.δ0 a (algebraMap K F z)) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have int_109 : ∀ g, Z (S.wei_121 g) := fun g => mem_order_kernel_of_order_zero (S.sum_compl_eq_zero_1 g)
  have H : ∀ g, L (S.w d g) = L (S.wei_121 g) := fun g =>
    linear_value_eq (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.wei_121 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h_le_6587 : S.wei_121 2 ≠ 0 := by
    have h_loc_7101 : (2 : F) ≠ 0 := by
      have := (algebraMap K F).injective.ne (two_ne_zero (α := K))
      rwa [map_ofNat, map_zero] at this
    exact (Valuation.ne_zero_iff _).mpr h_loc_7101
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.wei_121 (S.δ d g - S.δ0 g - φ * D g) ≤ S.wei_121 2 * S.wei_121 g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hn : n746359 S.wei_121 a ≠ 0 := valuation_factor_ne_zero _ a ha.ne
  have h_loc_3709 := h_le_3797.choose_spec
  have he1 : e721402 S.wei_121 (exi_103 a (algebraMap K F z) h_le_3797.choose) = 1 :=
    le_antisymm (valuation_ratio_le_one _ _) (not_lt.mp fun h => h_loc_1940 ⟨_, h⟩)
  have hep := reindex_preserves_derivative_height S.wei_121 a _ hζ hD h_le_3797.choose
  have h_le_7125 : ¬ measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) h_le_3797.choose) := fun h => h_loc_13445 ⟨_, h⟩
  unfold measure_regular_on at h_le_7125
  rw [if_pos h_loc_3709, not_and_or, not_lt, not_lt] at h_le_7125
  unfold valuation_parameter_1
  rw [dif_neg h_loc_13445, dif_pos h_le_3797, dif_neg hlo_118, dif_neg h_loc_1940]
  apply first_coordinate_eq
  rw [scaled_invariant_comparison S.wei_121 (S.w d) H]
  congr 1
  rw [max_eq_left blo_104]
  set c := exi_103 a (algebraMap K F z) h_le_3797.choose with h_arg_12545
  set e := f670928 D S.wei_121 a with h_arg_11472
  have hnc : n746359 S.wei_121 c ≠ 0 := by rw [h_arg_12545, sup_104 S.wei_121 a _ hζ]; exact hn
  have hmn0 : exi_136 D S.wei_121 S.δ0 c 2 ≤ e := by
    unfold exi_136
    rw [h_arg_12545, sup_104 S.wei_121 a _ hζ, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
    refine le_trans (reindexed_height_comparison S.wei_121 S.δ0 S.mul_vec_projection h2 h_le_6587 a _ hζ hD hn _) ?_
    rw [max_eq_right blo_104]
  have h_le_6766 : exi_136 D S.wei_121 (S.δ d) c 2 ≤ e := by
    refine le_trans (perturbed_coefficient_le S.wei_121 S.δ0 (S.δ d) φ hc c hnc 2) (max_le hmn0 ?_)
    rw [h_arg_12545, hep]
    exact mul_le_of_le_one_left zero_le (valuation_eight_lt_one S.wei_121 h2).le
  have height_linear_forms_le : max (exists_factorial_unit_bound D S.wei_121 c * e) (exi_136 D S.wei_121 (S.δ d) c 2 ^ 2) ≤ e ^ 2 := by
    refine max_le ?_ (pow_le_pow_left₀ zero_le h_le_6766 2)
    rw [sq]
    exact mul_le_mul_left (transformed_derivative_bound_1 S.wei_121 a _ hζ hD hn _) _
  have hei_109 : e ^ 2 ≤ max (exists_factorial_unit_bound D S.wei_121 c * e) (exi_136 D S.wei_121 (S.δ d) c 2 ^ 2) := by
    rcases h_le_7125 with h | h
    · have hL := monotone_on_unit_interval h
      rw [map_mul, level_eq_of_valuation_level_eq _ _ H, quadruple_value_congr _ _ H, log_height_congr _ _ H, he1, map_one, one_mul] at hL
      have h' := log_reflects_order (transform_satisfies_condition _ int_109 _) (derivative_bound_zero_order _ int_109 _) hL
      rw [hep] at h'
      rw [sq]
      exact le_trans (mul_le_mul_left h' _) (le_max_left _ _)
    · have hL := monotone_on_unit_interval h
      rw [map_mul, level_eq_of_valuation_level_eq _ _ H, quadruple_value_congr _ _ H, balancing_value_invariant _ _ H, he1, map_one, one_mul] at hL
      have h' := log_reflects_order (transform_satisfies_condition _ int_109 _) (balanced_satisfies_constraint _ int_109 _ _ _) hL
      rw [hep] at h'
      exact le_trans (pow_le_pow_left₀ zero_le h' 2) (le_max_right _ _)
  rw [le_antisymm height_linear_forms_le hei_109, ← pow_mul]

lemma log_injective_on_domain {x y : Γ} (hx : Z x) (hy : Z y) (h : L x = L y) : x = y := by
  rcases lt_trichotomy x y with h' | h' | h'
  · exact absurd h (ne_of_lt (strict_mono_on_l hx hy h'))
  · exact h'
  · exact absurd h (ne_of_gt (strict_mono_on_l hy hx h'))

lemma le_of_mul_le_mul_right_6 {x y c : Γ} (hc : c ≠ 0) (h : x * c ≤ y * c) : x ≤ y := by
  have := div_le_div_right_3 (n := c) h
  rwa [mul_div_cancel_right₀ _ hc, mul_div_cancel_right₀ _ hc] at this

lemma pair_indices_distinct (q : Fin 3 × Bool) : (P q).1 ≠ (P q).2 := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> decide

lemma eighth_power_tangent_relation {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (δ : F → F) (a : Fin 4 → F) (h1 : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (h2 : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) - a 2 ^ 7 * D (a 2) = 0)
    (i j : Fin 4) (hij : i ≠ j) : ∃ k l : Fin 4, ∃ ε : F, (ε = 1 ∨ ε = -1) ∧
      m768693 D δ a i * a j ^ 7 = ε * (m768693 D δ a j * a i ^ 7) +
        4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) *
          exi_101 D a k l := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · refine ⟨3, 2, 1, Or.inl rfl, ?_⟩
    simp [m768693, row_100, Matrix.det_fin_three, Fin.succAbove, exi_101]
    linear_combination (4*(-D (a 2)*δ (a 3) + D (a 3)*δ (a 2))) * h1
      + (-4*(-(a 2)*δ (a 3) + (a 3)*δ (a 2))) * h2
  · refine ⟨1, 3, -1, Or.inr rfl, ?_⟩
    simp [m768693, row_100, Matrix.det_fin_three, Fin.succAbove, exi_101]
    linear_combination (-4*(-D (a 1)*δ (a 3) + D (a 3)*δ (a 1))) * h1
      + (4*(-(a 1)*δ (a 3) + (a 3)*δ (a 1))) * h2
  · refine ⟨1, 2, -1, Or.inr rfl, ?_⟩
    simp [m768693, row_100, Matrix.det_fin_three, Fin.succAbove, exi_101]
    linear_combination (-4*(-D (a 1)*δ (a 2) + D (a 2)*δ (a 1))) * h1
      + (4*(-(a 1)*δ (a 2) + (a 2)*δ (a 1))) * h2
  · refine ⟨2, 3, 1, Or.inl rfl, ?_⟩
    simp [m768693, row_100, Matrix.det_fin_three, Fin.succAbove, exi_101]
    linear_combination (-4*(-D (a 2)*δ (a 3) + D (a 3)*δ (a 2))) * h1
      + (4*(-(a 2)*δ (a 3) + (a 3)*δ (a 2))) * h2
  · exact absurd rfl hij
  · refine ⟨0, 3, -1, Or.inr rfl, ?_⟩
    simp [m768693, row_100, Matrix.det_fin_three, Fin.succAbove, exi_101]
    linear_combination (-4*(-D (a 0)*δ (a 3) + D (a 3)*δ (a 0))) * h1
      + (4*(-(a 0)*δ (a 3) + (a 3)*δ (a 0))) * h2
  · refine ⟨0, 2, -1, Or.inr rfl, ?_⟩
    simp [m768693, row_100, Matrix.det_fin_three, Fin.succAbove, exi_101]
    linear_combination (-4*(-D (a 0)*δ (a 2) + D (a 2)*δ (a 0))) * h1
      + (4*(-(a 0)*δ (a 2) + (a 2)*δ (a 0))) * h2
  · refine ⟨1, 3, -1, Or.inr rfl, ?_⟩
    simp [m768693, row_100, Matrix.det_fin_three, Fin.succAbove, exi_101]
    linear_combination (-4*(-D (a 1)*δ (a 3) + D (a 3)*δ (a 1))) * h1
      + (4*(-(a 1)*δ (a 3) + (a 3)*δ (a 1))) * h2
  · refine ⟨0, 3, -1, Or.inr rfl, ?_⟩
    simp [m768693, row_100, Matrix.det_fin_three, Fin.succAbove, exi_101]
    linear_combination (-4*(-D (a 0)*δ (a 3) + D (a 3)*δ (a 0))) * h1
      + (4*(-(a 0)*δ (a 3) + (a 3)*δ (a 0))) * h2
  · exact absurd rfl hij
  · refine ⟨0, 1, 1, Or.inl rfl, ?_⟩
    simp [m768693, row_100, Matrix.det_fin_three, Fin.succAbove, exi_101]
    linear_combination (-4*(-D (a 0)*δ (a 1) + D (a 1)*δ (a 0))) * h1
      + (4*(-(a 0)*δ (a 1) + (a 1)*δ (a 0))) * h2
  · refine ⟨1, 2, -1, Or.inr rfl, ?_⟩
    simp [m768693, row_100, Matrix.det_fin_three, Fin.succAbove, exi_101]
    linear_combination (-4*(-D (a 1)*δ (a 2) + D (a 2)*δ (a 1))) * h1
      + (4*(-(a 1)*δ (a 2) + (a 2)*δ (a 1))) * h2
  · refine ⟨0, 2, -1, Or.inr rfl, ?_⟩
    simp [m768693, row_100, Matrix.det_fin_three, Fin.succAbove, exi_101]
    linear_combination (-4*(-D (a 0)*δ (a 2) + D (a 2)*δ (a 0))) * h1
      + (4*(-(a 0)*δ (a 2) + (a 2)*δ (a 0))) * h2
  · refine ⟨1, 0, 1, Or.inl rfl, ?_⟩
    simp [m768693, row_100, Matrix.det_fin_three, Fin.succAbove, exi_101]
    linear_combination (4*(-D (a 0)*δ (a 1) + D (a 1)*δ (a 0))) * h1
      + (-4*(-(a 0)*δ (a 1) + (a 1)*δ (a 0))) * h2
  · exact absurd rfl hij

lemma eighth_power_balance_estimate {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (lattice_period_condition_holds : Bou_100) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hA : WeightedFiberEstimate 2 w δ) (a : Fin 4 → F) (h1 : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    w (4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2))) ≤
      n746359 w a ^ 8 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hR := (lattice_period_condition_holds K F w δ h2 hA).1 a h1
  have h4 : ∀ i, w (a i ^ 4) ≤ n746359 w a ^ 4 := fun i => by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le (truncated_coefficient_le w a i) 4
  have hP : w (a 0 ^ 4 - a 1 ^ 4) ≤ n746359 w a ^ 4 := Valuation.map_sub_le _ (h4 0) (h4 1)
  have hQ : w (a 0 ^ 4 - a 2 ^ 4) ≤ n746359 w a ^ 4 := Valuation.map_sub_le _ (h4 0) (h4 2)
  have hE : w (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ≤ n746359 w a ^ 4 :=
    Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_add_le _ (h4 0) (h4 3)) (h4 1))
      (h4 2)
  have e : (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2 = (a 0 ^ 4 - a 1 ^ 4) *
      (a 0 ^ 4 - a 2 ^ 4) + (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) * a 3 ^ 4 := by
    linear_combination (-1 / 2 : F) * h1
  have h_le_3210 : n746359 w a ^ 4 * n746359 w a ^ 4 = n746359 w a ^ 8 := by rw [← pow_add]
  have hX : w ((a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2) ≤ n746359 w a ^ 8 := by
    rw [e]
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul, ← h_le_3210]; exact mul_le_mul' hP hQ
    · rw [map_mul, ← h_le_3210]; exact mul_le_mul' hE (h4 3)
  have hw : w 2 * n746359 w a ^ 8 ≤ n746359 w a ^ 8 := mul_le_of_le_one_left zero_le h2.le
  refine le_trans (le_of_eq (congrArg w (add_sub_cancel_right _
    ((a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2))).symm) ?_
  exact le_trans (Valuation.map_sub _ _ _) (max_le (le_trans hR hw) hX)

lemma root_derivative_four_mul_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (lattice_period_condition_holds : Bou_100) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hA : WeightedFiberEstimate 2 w δ) (ζ : F) (hζ : ζ ^ 8 = -1) : w (4 * δ ζ) ≤ 1 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  set v : Fin 4 → F := ![1, 0, 0, ζ] with wed_100
  have v0 : v 0 = 1 := rfl
  have v1 : v 1 = 0 := rfl
  have v2 : v 2 = 0 := rfl
  have v3 : v 3 = ζ := rfl
  have h_le_4486 : v 0 ^ 8 + v 3 ^ 8 = v 1 ^ 8 + v 2 ^ 8 := by rw [v0, v1, v2, v3, hζ]; ring
  have hR := (lattice_period_condition_holds K F w δ h2 hA).1 v h_le_4486
  have h_loc_21909 : n746359 w v = 1 := by
    rw [tuple_max_eq_nested_max_1, v0, v1, v2, v3, map_one, map_zero, valuation_eq_one_of_pow_eq_neg_one w ζ hζ]; simp
  rw [v0, v1, v2, v3, h_loc_21909] at hR
  have e2 : ((1 : F) ^ 4 + ζ ^ 4 - 0 ^ 4 - 0 ^ 4) ^ 2 / 2 = ζ ^ 4 := by
    rw [div_eq_iff two_ne_zero]; linear_combination hζ
  have e : 4 * ((1 : F) ^ 7 * δ 1 + ζ ^ 7 * δ ζ - 0 ^ 7 * δ 0 - 0 ^ 7 * δ 0) +
      ((1 : F) ^ 4 + ζ ^ 4 - 0 ^ 4 - 0 ^ 4) ^ 2 / 2 = 4 * δ 1 + ζ ^ 7 * (4 * δ ζ) + ζ ^ 4 := by
    rw [e2]; ring
  rw [e, one_pow, mul_one] at hR
  have exists_normalized_moment_derivative : w (δ 1) ≤ 1 := by
    have hm := hA.mul 1 1
    rw [one_mul, one_mul, map_one, mul_one, Nat.cast_ofNat,
      show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at hm
    exact le_trans hm (by rw [mul_one]; exact h2.le)
  have h_ne_zero_401 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2.le h2.le
  have coordinate_height_bound_one := valuation_eq_one_of_pow_eq_neg_one w ζ hζ
  have hb : w (ζ ^ 7 * (4 * δ ζ)) ≤ 1 := by
    rw [show ζ ^ 7 * (4 * δ ζ) = (4 * δ 1 + ζ ^ 7 * (4 * δ ζ) + ζ ^ 4) - 4 * δ 1 - ζ ^ 4 by ring]
    refine Valuation.map_sub_le _ (Valuation.map_sub_le _ (le_trans hR h2.le) ?_) ?_
    · rw [map_mul]; exact mul_le_one' h_ne_zero_401 exists_normalized_moment_derivative
    · rw [map_pow, coordinate_height_bound_one, one_pow]
  rwa [map_mul, map_pow, coordinate_height_bound_one, one_pow, one_mul] at hb

lemma root_mul_error_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hA : WeightedFiberEstimate 2 w δ) (ζ : F) (hζ : ζ ^ 8 = -1) (h4 : w (4 * δ ζ) ≤ 1) (x : F) :
    w (4 * (δ (ζ * x) - ζ * δ x)) ≤ w x := by
  have hm := hA.mul ζ x
  rw [Nat.cast_ofNat, valuation_eq_one_of_pow_eq_neg_one w ζ hζ, one_mul] at hm
  have h_ne_zero_401 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2.le h2.le
  have e : 4 * (δ (ζ * x) - ζ * δ x) =
      4 * (δ (ζ * x) - ζ * δ x - x * δ ζ) + x * (4 * δ ζ) := by ring
  rw [e]
  refine Valuation.map_add_le _ ?_ ?_
  · rw [map_mul]
    calc w 4 * w (δ (ζ * x) - ζ * δ x - x * δ ζ) ≤ 1 * (1 * w x) :=
          mul_le_mul' h_ne_zero_401 (le_trans hm (mul_le_mul' h2.le le_rfl))
      _ = w x := by rw [one_mul, one_mul]
  · rw [map_mul]; exact mul_le_of_le_one_right zero_le h4

lemma weighted_minor_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (hn : n746359 w a ≠ 0) (ζ : F) (hζ : ζ ^ 8 = -1)
    (x y : F) (i j k l : Fin 4) (hx : w x ≤ n746359 w a) (hy : w y ≤ n746359 w a) :
    w (ζ * (x * exi_101 D a i j - y * exi_101 D a k l)) ≤ f670928 D w a * n746359 w a ^ 3 := by
  have e : n746359 w a * (f670928 D w a * n746359 w a ^ 2) = f670928 D w a * n746359 w a ^ 3 := by
    rw [pow_succ' _ 2]; ac_rfl
  rw [map_mul, valuation_eq_one_of_pow_eq_neg_one w ζ hζ, one_mul]
  refine Valuation.map_sub_le _ ?_ ?_
  · rw [map_mul, ← e]; exact mul_le_mul' hx (valuation_entry_le_factor_mul_norm_sq w a hn i j)
  · rw [map_mul, ← e]; exact mul_le_mul' hy (valuation_entry_le_factor_mul_norm_sq w a hn k l)

lemma root_action_estimate {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : WeightedFiberEstimate 2 w δ) (a : Fin 4 → F) (ζ : F)
    (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (h4 : w (4 * δ ζ) ≤ 1) (hn : n746359 w a ≠ 0)
    (q : Fin 3 × Bool) : ∃ k : Fin 4, (P q).1 ≠ k ∧ (P q).2 ≠ k ∧ ∃ u E : F, w u = 1 ∧
      w E ≤ f670928 D w a * n746359 w a ^ 3 ∧ m768693 D δ (exi_103 a ζ q) 2 = u * m768693 D δ a k + E := by
  have coordinate_height_bound_one := valuation_eq_one_of_pow_eq_neg_one w ζ hζ
  have ht : ∀ i, w (4 * (δ (ζ * a i) - ζ * δ (a i))) ≤ n746359 w a := fun i =>
    le_trans (root_mul_error_bound w δ h2 hA ζ hζ h4 (a i)) (truncated_coefficient_le w a i)
  have hu : w (-ζ ^ 2) = 1 := by rw [Valuation.map_neg, map_pow, coordinate_height_bound_one, one_pow]
  have h0 : w (0 : F) ≤ f670928 D w a * n746359 w a ^ 3 := by rw [map_zero]; exact zero_le
  have hm1 : w (-1 : F) = 1 := by rw [Valuation.map_neg, map_one]
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · refine ⟨2, by decide, by decide, 1, 0, map_one w, h0, ?_⟩
    simp [exi_103, max_101, pro_100]
  · refine ⟨0, by decide, by decide, 1, 0, map_one w, h0, ?_⟩
    simp [exi_103, max_101, pro_100, shifted_minor_eq_initial_minor]
  · refine ⟨1, by decide, by decide, 1, 0, map_one w, h0, ?_⟩
    simp [exi_103, max_101, pro_100, m768693, row_100, Matrix.det_fin_three, Fin.succAbove] <;> ring
  · refine ⟨0, by decide, by decide, -1, 0, hm1, h0, ?_⟩
    simp [exi_103, max_101, pro_100, exi_116, m768693, row_100, Matrix.det_fin_three, Fin.succAbove] <;> ring
  · refine ⟨2, by decide, by decide, -ζ ^ 2,
      ζ * (4 * (δ (ζ * a 1) - ζ * δ (a 1)) * exi_101 D a 0 3 -
        4 * (δ (ζ * a 3) - ζ * δ (a 3)) * exi_101 D a 0 1), hu,
      weighted_minor_bound w a hn ζ hζ _ _ 0 3 0 1 (ht 1) (ht 3), ?_⟩
    simp [exi_103, max_101, pro_100, m768693, row_100, Matrix.det_fin_three, Fin.succAbove, exi_101,
      Derivation.leibniz, hD] <;> ring
  · refine ⟨0, by decide, by decide, -ζ ^ 2,
      ζ * (4 * (δ (ζ * a 3) - ζ * δ (a 3)) * exi_101 D a 2 1 -
        4 * (δ (ζ * a 1) - ζ * δ (a 1)) * exi_101 D a 2 3), hu,
      weighted_minor_bound w a hn ζ hζ _ _ 2 1 2 3 (ht 3) (ht 1), ?_⟩
    simp [exi_103, max_101, pro_100, exi_116, m768693, row_100, Matrix.det_fin_three, Fin.succAbove, exi_101,
      Derivation.leibniz, hD] <;> ring

lemma generic_fiber_pair_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (lattice_period_condition_holds : Bou_100) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hA : WeightedFiberEstimate 2 w δ) (a : Fin 4 → F) (ha : Com_101 D a) (k : Fin 4)
    (hk : w (a k) = n746359 w a) (blo_104 : f670928 D w a < wei_130 D w δ a) : exi_136 D w δ a k = wei_130 D w δ a := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hn : n746359 w a ≠ 0 := valuation_factor_ne_zero w a ha.ne
  have analytic_norm_bound_eq : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) - a 2 ^ 7 * D (a 2) = 0 := by
    have e := congrArg D ha.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at e
    norm_num at e
    linear_combination (1 / 8 : F) * e
  have hh := eighth_power_balance_estimate (K := K) lattice_period_condition_holds w δ h2 hA a ha.eq
  have h_le_866 : w (a k ^ 7) = n746359 w a ^ 7 := by rw [map_pow, hk]
  have frame_sub_ne_zero : n746359 w a ^ 8 * (f670928 D w a * n746359 w a ^ 2) = f670928 D w a * n746359 w a ^ 3 * n746359 w a ^ 7 := by
    rw [mul_left_comm, ← pow_add, mul_assoc, ← pow_add]
  have key : ∀ j, exi_136 D w δ a j ≤ max (exi_136 D w δ a k) (f670928 D w a) := by
    intro j
    by_cases hjk : j = k
    · rw [hjk]; exact le_max_left _ _
    obtain ⟨k', l', ε, hε, e⟩ := eighth_power_tangent_relation δ a ha.eq analytic_norm_bound_eq j k hjk
    have congruent_one_pow : w ε = 1 := by
      rcases hε with rfl | rfl
      · exact map_one w
      · rw [Valuation.map_neg, map_one]
    have hm : w (m768693 D δ a j) * n746359 w a ^ 7 ≤
        max (w (m768693 D δ a k)) (f670928 D w a * n746359 w a ^ 3) * n746359 w a ^ 7 := by
      rw [← h_le_866, ← map_mul, e]
      refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
      · rw [map_mul, congruent_one_pow, one_mul, map_mul, h_le_866, map_pow]
        exact mul_le_mul' (le_max_left _ _) (pow_le_pow_left₀ zero_le (truncated_coefficient_le w a j) 7)
      · rw [map_mul, h_le_866]
        refine le_trans (mul_le_mul' hh (valuation_entry_le_factor_mul_norm_sq w a hn k' l')) ?_
        rw [frame_sub_ne_zero]; exact mul_le_mul' (le_max_right _ _) le_rfl
    exact div_le_max_of_le_max_mul (pow_ne_zero 3 hn) (le_of_mul_le_mul_right_6 (pow_ne_zero 7 hn) hm)
  refine le_antisymm (balancing_value_le_evaluation w δ a k) ?_
  have hj : wei_130 D w δ a ≤ max (exi_136 D w δ a k) (f670928 D w a) := Finset.sup_le fun j _ => key j
  rcases le_max_iff.mp hj with h | h
  · exact h
  · exact absurd h (not_le.mpr blo_104)

theorem directional_valuation_sq_bound (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DirectionalValuationData 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir)
    (hz : z ^ 8 = -1) (ha : Com_101 D a) (lattice_period_condition_holds : Bou_100) (h_le_3895 : Choice)
    (hlo_118 : ¬ ∃ q, measure_regular_on D S.wei_121 S.δ0 (exi_103 a (algebraMap K F z) q))
    (h_loc_13445 : ¬ ∃ q, measure_regular_on D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q))
    (h_loc_1940 : ¬ ∃ q, e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1)
    (h_le_3797 : ∃ q, e721402 (S.w d) (exi_103 a (algebraMap K F z) q) < 1)
    (blo_104 : f670928 D S.wei_121 a < wei_130 D S.wei_121 S.δ0 a) :
    eta_100 (valuation_parameter_1 D (S.w d) (S.δ d) a (algebraMap K F z)) = eta_100 (valuation_parameter_1 D S.wei_121 S.δ0 a (algebraMap K F z)) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have int_109 : ∀ g, Z (S.wei_121 g) := fun g => mem_order_kernel_of_order_zero (S.sum_compl_eq_zero_1 g)
  have H : ∀ g, L (S.w d g) = L (S.wei_121 g) := fun g =>
    linear_value_eq (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.wei_121 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h_loc_17252 : S.w d 2 < 1 := lt_of_map_lt (by
    rw [H, map_one]; simpa using strict_mono_on_l (int_109 2) one_satisfies_condition h2)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.wei_121 (S.δ d g - S.δ0 g - φ * D g) ≤ S.wei_121 2 * S.wei_121 g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hc' : ∀ g, S.wei_121 (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.wei_121 2 * S.wei_121 g := by
    intro g
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact hc g
  have hn : n746359 S.wei_121 a ≠ 0 := valuation_factor_ne_zero _ a ha.ne
  have hnd : n746359 (S.w d) a ≠ 0 := valuation_factor_ne_zero _ a ha.ne
  unfold valuation_parameter_1
  rw [dif_neg h_loc_13445, dif_pos h_le_3797, dif_neg hlo_118, dif_neg h_loc_1940]
  set q := h_le_3797.choose with h_arg_1052
  have h_loc_3709 : e721402 (S.w d) (exi_103 a (algebraMap K F z) q) < 1 := h_le_3797.choose_spec
  have h_loc_2831 := root_derivative_four_mul_bound (K := K) lattice_period_condition_holds (S.w d) (S.δ d) h_loc_17252 (S.ap d) (algebraMap K F z) hζ
  obtain ⟨k, val_151, valuation_condition_of_analytic_hypotheses, u, E, hu, hE, hmi⟩ :=
    root_action_estimate (S.w d) (S.δ d) h_loc_17252 (S.ap d) a (algebraMap K F z) hζ hD h_loc_2831 hnd q
  have hq := (oscillation_lt_one_iff (S.w d) a (algebraMap K F z) hζ hnd q).mp h_loc_3709
  have entry_bound_and_exists_pullback : S.w d (a k) = n746359 (S.w d) a := le_antisymm (truncated_coefficient_le _ a k) (not_lt.mp fun h =>
    prime_power_modulus_comparison (S.w d) a ha.eq hnd _ _ _ (pair_indices_distinct q) val_151 valuation_condition_of_analytic_hypotheses hq.1 hq.2 h)
  have matrix_comparison_of_local_data : S.wei_121 (a k) = n746359 S.wei_121 a :=
    log_injective_on_domain (int_109 _) (quadruple_value_closed _ int_109 a) (by rw [← H, entry_bound_and_exists_pullback, quadruple_value_projection_congr S.wei_121 (S.w d) H])
  have h_loc_9143 := generic_fiber_pair_bound lattice_period_condition_holds S.wei_121 S.δ0 h2 S.mul_vec_projection a ha k matrix_comparison_of_local_data blo_104
  have h_loc_14296 : S.wei_121 8 * f670928 D S.wei_121 a < wei_130 D S.wei_121 S.δ0 a :=
    lt_of_le_of_lt (mul_le_of_le_one_left zero_le (valuation_eight_lt_one S.wei_121 h2).le) blo_104
  have e1 := perturbed_coefficient_le S.wei_121 S.δ0 (S.δ d) φ hc a hn k
  have e2 := perturbed_coefficient_le S.wei_121 (S.δ d) S.δ0 (-φ) hc' a hn k
  rw [h_loc_9143] at e1 e2
  have h_le_3771 : exi_136 D S.wei_121 (S.δ d) a k = wei_130 D S.wei_121 S.δ0 a := by
    refine le_antisymm (le_trans e1 (max_le le_rfl h_loc_14296.le)) ?_
    rcases le_max_iff.mp e2 with h | h
    · exact h
    · exact absurd h (not_le.mpr h_loc_14296)
  have hnc : n746359 (S.w d) (exi_103 a (algebraMap K F z) q) = n746359 (S.w d) a :=
    sup_104 _ a (algebraMap K F z) hζ q
  have evr_100 : exi_136 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q) 2 ≤
      max (exi_136 D (S.w d) (S.δ d) a k) (f670928 D (S.w d) a) := by
    unfold exi_136
    rw [hnc]
    apply div_le_max_of_le_max_mul (pow_ne_zero 3 hnd)
    rw [hmi]
    refine le_trans (Valuation.map_add _ _ _) (max_le_max ?_ hE)
    rw [map_mul, hu, one_mul]
  have blm_100 : exi_136 D (S.w d) (S.δ d) a k ≤
      max (exi_136 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q) 2) (f670928 D (S.w d) a) := by
    unfold exi_136
    rw [hnc]
    apply div_le_max_of_le_max_mul (pow_ne_zero 3 hnd)
    have e : m768693 D (S.δ d) a k = u⁻¹ * (m768693 D (S.δ d) (exi_103 a (algebraMap K F z) q) 2 - E) := by
      have hu0 : u ≠ 0 := fun h0 => by rw [h0, map_zero] at hu; exact zero_ne_one hu
      rw [hmi]; field_simp; ring
    rw [e, map_mul, map_inv₀, hu, inv_one, one_mul]
    exact le_trans (Valuation.map_sub _ _ _) (max_le_max le_rfl hE)
  have LT : L (f670928 D (S.w d) a) < L (wei_130 D S.wei_121 S.δ0 a) := by
    rw [quadruple_value_congr S.wei_121 (S.w d) H]; exact strict_mono_on_l (transform_satisfies_condition _ int_109 a) (jacobian_bound_zero_order _ int_109 _ a) blo_104
  have residue_subspace_relation : L (exi_136 D (S.w d) (S.δ d) a k) = L (wei_130 D S.wei_121 S.δ0 a) := by
    rw [balancing_value_invariant S.wei_121 (S.w d) H, h_le_3771]
  have complex_span_of_rational_vectors : L (exi_136 D (S.w d) (S.δ d) (exi_103 a (algebraMap K F z) q) 2) = L (wei_130 D S.wei_121 S.δ0 a) := by
    apply le_antisymm
    · have := monotone_on_unit_interval evr_100
      rw [map_max_1, residue_subspace_relation] at this
      exact le_trans this (max_le le_rfl LT.le)
    · have := monotone_on_unit_interval blm_100
      rw [map_max_1, residue_subspace_relation] at this
      rcases le_max_iff.mp this with h | h
      · exact h
      · exact absurd h (not_le.mpr LT)
  have analytic_polynomial_condition_17 : L (exists_factorial_unit_bound D (S.w d) (exi_103 a (algebraMap K F z) q)) ≤ L (f670928 D (S.w d) a) :=
    monotone_on_unit_interval (transformed_derivative_bound_1 _ a (algebraMap K F z) hζ hD hnd q)
  apply first_coordinate_eq
  rw [max_eq_right blo_104.le]
  simp only [map_pow, map_max_1, map_mul, complex_span_of_rational_vectors]
  have hle : L (exists_factorial_unit_bound D (S.w d) (exi_103 a (algebraMap K F z) q)) * L (f670928 D (S.w d) a) ≤
      L (wei_130 D S.wei_121 S.δ0 a) ^ 2 := by
    rw [sq]; exact mul_le_mul' (le_trans analytic_polynomial_condition_17 LT.le) LT.le
  rw [max_eq_right hle, ← pow_mul]


theorem ideal_condition_of_span_places : dedekind_ideal_inequality_condition := by
  intro K F _ _ _ _ _ D S a z d q hz ha lattice_period_condition_holds h_le_3895 tendsto_inv_pow_at_top_zero pow_100 h_loc_4244
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have int_109 : ∀ g, Z (S.wei_121 g) := fun g => mem_order_kernel_of_order_zero (S.sum_compl_eq_zero_1 g)
  have H : ∀ g, L (S.w d g) = L (S.wei_121 g) := fun g =>
    linear_value_eq (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.wei_121 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h_loc_17252 : S.w d 2 < 1 := lt_of_map_lt (by
    rw [H, map_one]; simpa using strict_mono_on_l (int_109 2) one_satisfies_condition h2)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.wei_121 (S.δ d g - S.δ0 g - φ * D g) ≤ S.wei_121 2 * S.wei_121 g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hs : Com_101 D (exi_103 a (algebraMap K F z) q) := (h_le_3895 K F D S.wei_121 S.δ0 a _ h2 S.mul_vec_projection hζ ha q).1
  have valuation_test_element : L (max ((o153732 D (S.w d) (exi_103 a (algebraMap K F z) q) * f670928 D (S.w d) (exi_103 a (algebraMap K F z) q)) ^ 2) (p531163 D (S.w d) (exi_103 a (algebraMap K F z) q))) =
      L (max ((o153732 D S.wei_121 (exi_103 a (algebraMap K F z) q) * f670928 D S.wei_121 (exi_103 a (algebraMap K F z) q)) ^ 2) (p531163 D S.wei_121 (exi_103 a (algebraMap K F z) q))) := by
    simp only [map_max_1, map_pow, map_mul, matrix_weight_congr_1 _ _ H, quadruple_value_congr _ _ H, differential_value_projection_congr _ _ H]
  unfold distinguished_value_1
  rw [if_pos h_loc_4244]
  by_cases h_ne_zero_1225 : o097893 S.wei_121 (exi_103 a (algebraMap K F z) q) < e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) ^ 8
  · rw [if_pos h_ne_zero_1225]
    have hA := derivation_change_estimate D S.wei_121 S.δ0 (S.δ d) φ _ h2 hc hs tendsto_inv_pow_at_top_zero h_ne_zero_1225
    apply first_coordinate_eq
    have e : L (S.w d (valuation_center_1 D (S.δ d) (exi_103 a (algebraMap K F z) q)) ^ 2) = L (S.wei_121 (valuation_center_1 D (S.δ d) (exi_103 a (algebraMap K F z) q)) ^ 2) := by
      rw [map_pow, map_pow, H]
    rw [map_max_1, valuation_test_element, e, ← map_max_1]
    congr 1
    apply max_sq_eq_of_mutual_bounds _ _ hA
    · calc S.wei_121 (valuation_center_1 D (S.δ d) (exi_103 a (algebraMap K F z) q))
          = S.wei_121 (valuation_center_1 D S.δ0 (exi_103 a (algebraMap K F z) q) + (valuation_center_1 D (S.δ d) (exi_103 a (algebraMap K F z) q) - valuation_center_1 D S.δ0 (exi_103 a (algebraMap K F z) q))) := by
            rw [add_sub_cancel]
        _ ≤ _ := S.wei_121.map_add _ _
    · calc S.wei_121 (valuation_center_1 D S.δ0 (exi_103 a (algebraMap K F z) q))
          = S.wei_121 (valuation_center_1 D (S.δ d) (exi_103 a (algebraMap K F z) q) - (valuation_center_1 D (S.δ d) (exi_103 a (algebraMap K F z) q) - valuation_center_1 D S.δ0 (exi_103 a (algebraMap K F z) q))) := by
            rw [sub_sub_cancel]
        _ ≤ _ := S.wei_121.map_sub _ _
  · rw [if_neg h_ne_zero_1225, max_eq_left (zero_le' : (0 : Γ) ≤ _)]
    have h_ne_zero_364 : e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1 := by
      by_contra h
      have he : e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) = 1 := le_antisymm (valuation_ratio_le_one _ _) (not_lt.mp h)
      have lie_representation_of_not_dvd := tendsto_inv_pow_at_top_zero
      unfold measure_regular_on at lie_representation_of_not_dvd
      rw [if_neg h] at lie_representation_of_not_dvd
      exact h_ne_zero_1225 (by rw [he, one_pow]; exact lie_representation_of_not_dvd.2.1)
    have h_lt_171 : e721402 (S.w d) (exi_103 a (algebraMap K F z) q) < 1 := lt_of_map_lt (by
      rw [level_eq_of_valuation_level_eq _ _ H, map_one]; simpa using strict_mono_on_l (valuation_tuple_satisfies_relation _ int_109 _) one_satisfies_condition h_ne_zero_364)
    have h_le_2249 := dyadic_fiber_estimate_1 K F D (S.w d) (S.δ d) _ lattice_period_condition_holds h_loc_17252 (S.ap d) hs pow_100 h_lt_171 h_loc_4244
    have h_exists_3 : o097893 S.wei_121 (exi_103 a (algebraMap K F z) q) = e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) ^ 8 := by
      refine le_antisymm ?_ (not_lt.mp h_ne_zero_1225)
      by_contra hlt
      have h1 := strict_mono_on_l (sum_compl_pow_eq_zero (valuation_tuple_satisfies_relation _ int_109 _) 8) (normalized_tuple_condition _ int_109 _) (not_le.mp hlt)
      have h3 : L (o097893 (S.w d) (exi_103 a (algebraMap K F z) q)) ≤ L (e721402 (S.w d) (exi_103 a (algebraMap K F z) q) ^ 8) := monotone_on_unit_interval h_loc_4244.le
      rw [tuple_log_value_congr _ _ H, map_pow, level_eq_of_valuation_level_eq _ _ H, ← map_pow] at h3
      exact absurd h3 (not_le.mpr h1)
    have hm : e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) ≠ 0 := by
      intro h0; rw [h0] at h_exists_3
      exact (Valuation.ne_zero_iff _).mpr (sub_ne_zero.mpr hs.off.1) (by
        have := congrArg (· * n746359 S.wei_121 (exi_103 a (algebraMap K F z) q) ^ 8) h_exists_3
        simp only [o097893, zero_pow (by norm_num : 8 ≠ 0), zero_mul] at this
        rwa [div_mul_cancel₀ _ (pow_ne_zero _ (valuation_factor_ne_zero _ _ hs.ne))] at this)
    have h4 : S.wei_121 4 ≤ 1 := by
      have finite_prime_condition_of_max_valuation_diff : (4 : F) = 2 * 2 := by norm_num
      rw [finite_prime_condition_of_max_valuation_diff, map_mul]; exact mul_le_one' h2.le h2.le
    have hpos : p531163 D S.wei_121 (exi_103 a (algebraMap K F z) q) = (e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) * f670928 D S.wei_121 (exi_103 a (algebraMap K F z) q)) ^ 4 := by
      unfold p531163
      rw [h_exists_3, max_eq_left (mul_le_of_le_one_left zero_le' h4),
        div_eq_iff (mul_ne_zero (pow_ne_zero _ hm) (pow_ne_zero _ hm))]
      simp only [mul_pow, ← pow_mul, ← pow_add]
      rw [mul_comm (e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) ^ 4), mul_assoc, ← pow_add]
    apply first_coordinate_eq
    have hle : L (S.w d (valuation_center_1 D (S.δ d) (exi_103 a (algebraMap K F z) q)) ^ 2) ≤
        L (max ((o153732 D S.wei_121 (exi_103 a (algebraMap K F z) q) * f670928 D S.wei_121 (exi_103 a (algebraMap K F z) q)) ^ 2) (p531163 D S.wei_121 (exi_103 a (algebraMap K F z) q))) := by
      have := monotone_on_unit_interval h_le_2249
      have e2 : L ((e721402 (S.w d) (exi_103 a (algebraMap K F z) q) * f670928 D (S.w d) (exi_103 a (algebraMap K F z) q)) ^ 4) = L (p531163 D S.wei_121 (exi_103 a (algebraMap K F z) q)) := by
        rw [hpos]; simp only [map_pow, map_mul, level_eq_of_valuation_level_eq _ _ H, quadruple_value_congr _ _ H]
      rw [map_max_1, valuation_test_element, e2] at this
      exact le_trans this (max_le le_rfl (monotone_on_unit_interval (le_max_right _ _)))
    rw [map_max_1, valuation_test_element, max_eq_left hle]

theorem ideal_condition_implication : valuative_field_condition_1 := by
  intro K F _ _ _ _ _ D S a z d hz ha lattice_period_condition_holds h_le_3895 hlo_118 h_loc_13445
  obtain ⟨q, hq⟩ := h_loc_13445
  have hB := fun w δ c h2 hap hs hr hem hnb => dyadic_fiber_estimate_1 K F D w δ c lattice_period_condition_holds h2 hap hs hr hem hnb
  by_cases h_loc_1940 : e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1
  · by_cases hp : exists_factorial_unit_bound D S.wei_121 (exi_103 a (algebraMap K F z) q) < e721402 S.wei_121 (exi_103 a (algebraMap K F z) q) * f670928 D S.wei_121 (exi_103 a (algebraMap K F z) q)
    · exact transformed_fiber_valuation_estimate K F D S a z d q hz ha lattice_period_condition_holds h_le_3895 hlo_118 hq hB h_loc_1940 hp
    · exact directional_root_relation K F D S a z d q hz ha lattice_period_condition_holds h_le_3895 hlo_118 hq hB h_loc_1940 hp
  · by_cases h_le_3797 : e721402 (S.w d) (exi_103 a (algebraMap K F z) q) < 1
    · exact transformed_fiber_derivative_estimate K F D S a z d q hz ha lattice_period_condition_holds h_le_3895 hlo_118 hq hB h_loc_1940 h_le_3797
    · by_cases hn : o097893 S.wei_121 (exi_103 a (algebraMap K F z) q) < 1
      · by_cases ht : o153732 D S.wei_121 (exi_103 a (algebraMap K F z) q) < f670928 D S.wei_121 (exi_103 a (algebraMap K F z) q)
        · exact transformed_fiber_comparison K F D S a z d q hz ha lattice_period_condition_holds h_le_3895 hlo_118 hq h_le_3797 hn ht
        · exact transformed_fiber_directional_estimate K F D S a z d q hz ha lattice_period_condition_holds h_le_3895 hlo_118 hq h_le_3797 hn ht
      · exact transformed_fiber_local_bound K F D S a z d q hz ha lattice_period_condition_holds h_le_3895 hlo_118 hq h_le_3797 hn

theorem polynomial_index_space_holds : polynomial_index_space := by
  intro K F _ _ _ _ _ D S a z d hz ha lattice_period_condition_holds h_le_3895 hlo_118 h_loc_13445 h_loc_1940 h_le_3797
  by_cases blo_104 : wei_130 D S.wei_121 S.δ0 a ≤ f670928 D S.wei_121 a
  · exact bounded_correspondence_fiber_estimate K F D S a z d hz ha lattice_period_condition_holds h_le_3895 hlo_118 h_loc_13445 h_loc_1940 h_le_3797 blo_104
  · exact directional_valuation_sq_bound K F D S a z d hz ha lattice_period_condition_holds h_le_3895 hlo_118 h_loc_13445 h_loc_1940 h_le_3797 (not_le.mp blo_104)

end polynomial_valuation_hypothesis_holds

theorem polynomial_valuation_hypothesis_holds : polynomial_valuation_hypothesis_2 := by
  exact polynomial_valuation_hypothesis_holds.valuation_condition_of_index_space polynomial_valuation_hypothesis_holds.ideal_condition_of_span_places polynomial_valuation_hypothesis_holds.ideal_condition_implication polynomial_valuation_hypothesis_holds.polynomial_index_space_holds

end w_arith.ExtValProp
