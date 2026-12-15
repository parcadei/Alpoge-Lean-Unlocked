import P.ModelLiftingPrinciples_M96061
import P.ValuationComparisonOfLinearForms_M83695

noncomputable section

open MvPolynomial w_arith.V w_arith.V.SchemeSetting_1 NumberField Module

namespace w_arith.dyadic_derivation_condition.FinitePlaces_1

private theorem log_sup_discrepancy_bound {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {q L : ℕ}
    (g : Fin (q + 1) → F) (hL : L ≠ 0) (hg : g 0 ≠ 0) {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, w (g i) ^ L ≤ B ^ L) :
    Real.log (⨆ i, w (g i)) ≤ Real.log B := by
  have hle : ∀ i, w (g i) ≤ B := fun i => (pow_le_pow_iff_left₀ (apply_nonneg w _) hB hL).1 (h i)
  have hpos : 0 < ⨆ i, w (g i) :=
    (FinitePlace.pos_iff.2 hg).trans_le (le_ciSup (f := fun i => w (g i)) (Set.finite_range _).bddAbove 0)
  exact Real.log_le_log hpos (ciSup_le hle)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {Y : ProjectiveImageCriterion k K} (Δ : GradedEquationFamily Y) (P : AbcStatement_1.Pair)
  (ι : P.K →+* K) (m : ℕ) {p : ℕ} (f : Fin (p + 1) → K)

private theorem finite_place_factorial_bound {F : Type} [Field F] [NumberField F] (z : FieldValuedPoint K F) (w : FinitePlace F)
    (u : Fin P.n → P.K) (y : K) (i : Fin (p + 1)) (hy : y ∈ z.A) (hy0 : y ≠ 0)
    (hq : exists_factor_cyclic_quotient Δ P ι m f u y i ∈ z.A) (tangent_size_one_of_height_axioms : w (z.val (exists_factor_cyclic_quotient Δ P ι m f u y i)) ≤ 1) (hfi : f i ∈ z.A)
    (blo_104 : ι (P.der_117 u) ∈ z.A) (h_loc_16021 : ι (P.der_117 u) ≠ 0) :
    w (z.val (f i)) ^ Δ.level ≤ w (z.val (ι (P.der_117 u))) ^ (m * Δ.level) * w (z.val y) ^ m := by
  have key : f i ^ Δ.level = exists_factor_cyclic_quotient Δ P ι m f u y i * y ^ m * ι (P.der_117 u) ^ (m * Δ.level) := by
    simp only [exists_factor_cyclic_quotient, div_pow, ← pow_mul]
    field_simp
  rw [← map_pow, ← valuation_bound_of_curve_expansion z hfi, key, residue_congr_mul z (mul_mem hq (pow_mem hy m)) (pow_mem blo_104 _),
    residue_congr_mul z hq (pow_mem hy m), valuation_bound_of_curve_expansion z hy, valuation_bound_of_curve_expansion z blo_104, map_mul, map_mul, map_pow, map_pow]
  have h0 : 0 ≤ w (z.val y) ^ m * w (z.val (ι (P.der_117 u))) ^ (m * Δ.level) :=
    mul_nonneg (pow_nonneg (apply_nonneg w _) _) (pow_nonneg (apply_nonneg w _) _)
  calc _ = w (z.val (exists_factor_cyclic_quotient Δ P ι m f u y i)) *
        (w (z.val y) ^ m * w (z.val (ι (P.der_117 u))) ^ (m * Δ.level)) := by ring
    _ ≤ 1 * (w (z.val y) ^ m * w (z.val (ι (P.der_117 u))) ^ (m * Δ.level)) :=
        mul_le_mul_of_nonneg_right tangent_size_one_of_height_axioms h0
    _ = _ := by ring

open Classical in
theorem galois_embedding_estimate {F : Type} [Field F] [NumberField F] [Algebra k F] (z : FieldValuedPoint K F) (w : FinitePlace F)
    (c : The_100 Δ P) (u : Fin P.n → P.K) (hc : theta_value_entry_nonvanishing Δ P c) (hu : valuation_comparison_of_linear_forms Δ P c = some u)
    (hk : ∀ a : k, z.val (algebraMap k K a) = algebraMap k F a)
    (hA : ∀ a ∈ theta_value_support Δ P ι m f c, a ∈ z.A ∧ w (z.val a) ≤ 1)
    (hB : ∀ b ∈ bounded_coordinate_set Δ P c, b ∈ z.A ∧ w (z.val b) < 1) (hf : ∀ i, f i ∈ z.A) (eq_zero_of_rat_mul_integral : z.val (f 0) ≠ 0)
    (blo_104 : ι (P.der_117 u) ∈ z.A) (hJ' : (ι (P.der_117 u))⁻¹ ∈ z.A)
    (hx : ∀ i, Y.x i ∈ z.A) (hx' : ∀ i, (Y.x i)⁻¹ ∈ z.A) (hE : ∀ j l, row_position_coefficient Δ j l ∈ z.A) :
    Real.log (⨆ i, w (z.val (f i))) ≤
      m * (Real.log (w (z.val (ι (P.der_117 u)))) -
        if ∃ i, w (z.val (ι (u i))) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
      m * (if Δ.finite_place_point_condition (fun i => z.val (Y.x i)) w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
  have hN1 : (1 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := one_lt_abs_norm_height_one w
  have h_le_5243 : 0 < Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := Real.log_pos hN1
  have h_le_1119 : (0 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ := inv_pos.2 (zero_lt_one.trans hN1)
  have h_loc_16021 : ι (P.der_117 u) ≠ 0 := (map_ne_zero ι).2 (jacobian_ne_zero_of_comparison_some Δ P hc hu)
  have h_le_8654 : 0 < w (z.val (ι (P.der_117 u))) := FinitePlace.pos_iff.2 (specialization_bound_of_alg_size z blo_104 hJ' h_loc_16021)
  have hL : Δ.level ≠ 0 := Δ.trace_constant_pos.ne'
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h_le_1191 : (∀ i, w (z.val (f i)) ^ Δ.level ≤
      (w (z.val (ι (P.der_117 u))) ^ m * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ^ m) ^ Δ.level) →
      Real.log (⨆ i, w (z.val (f i))) ≤
      m * (Real.log (w (z.val (ι (P.der_117 u)))) -
        if ∃ i, w (z.val (ι (u i))) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
      m * (if Δ.finite_place_point_condition (fun i => z.val (Y.x i)) w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro h
    have hS := log_sup_discrepancy_bound w (fun i => z.val (f i)) hL eq_zero_of_rat_mul_integral (mul_pos (pow_pos h_le_8654 m) (pow_pos h_le_1119 m)).le h
    rw [Real.log_mul (pow_pos h_le_8654 m).ne' (pow_pos h_le_1119 m).ne', Real.log_pow, Real.log_pow, Real.log_inv] at hS
    split_ifs <;> nlinarith
  have h_loc_23604 : (∀ i, w (z.val (f i)) ^ Δ.level ≤ (w (z.val (ι (P.der_117 u))) ^ m) ^ Δ.level) →
      ((if ∃ i, w (z.val (ι (u i))) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
        if Δ.finite_place_point_condition (fun i => z.val (Y.x i)) w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) →
      Real.log (⨆ i, w (z.val (f i))) ≤
      m * (Real.log (w (z.val (ι (P.der_117 u)))) -
        if ∃ i, w (z.val (ι (u i))) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
      m * (if Δ.finite_place_point_condition (fun i => z.val (Y.x i)) w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro h hle
    have hS := log_sup_discrepancy_bound w (fun i => z.val (f i)) hL eq_zero_of_rat_mul_integral (pow_pos h_le_8654 m).le h
    rw [Real.log_pow] at hS
    nlinarith [mul_le_mul_of_nonneg_left hle hm]
  have hA' : ∀ a ∈ theta_table_entries Δ P ι m f c, a ∈ z.A ∧ w (z.val a) ≤ 1 := fun a ha =>
    hA a (by simpa only [theta_value_support, hc, ↓reduceIte] using ha)
  have hB' : ∀ b ∈ theta_constraint_entries Δ P c, b ∈ z.A ∧ w (z.val b) < 1 := fun b hb =>
    hB b (by simpa only [bounded_coordinate_set, hc, ↓reduceIte] using hb)
  cases c with
  | integer n => simp [valuation_comparison_of_linear_forms] at hu
  | unit u' =>
    simp only [valuation_comparison_of_linear_forms, Option.some.injEq] at hu
    subst hu
    have hu0 : ∀ i, u' i ≠ 0 := by
      intro i h0
      apply (show P.der_117 u' ≠ 0 from hc)
      rw [AbcStatement_1.Pair.der_117]
      exact Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [h0]
    have hw1 : ∀ i, w (z.val (ι (u' i))) = 1 := by
      intro i
      obtain ⟨ha, harnack_imaginary_part⟩ := hA' (ι (u' i)) (by simp [theta_table_entries])
      obtain ⟨hb, hb1⟩ := hA' (ι (u' i))⁻¹ (by simp [theta_table_entries])
      have eva_108 : z.val (ι (u' i)) ≠ 0 := specialization_bound_of_alg_size z ha hb ((map_ne_zero ι).2 (hu0 i))
      rw [map_inv_of_mem z ha hb, map_inv₀, inv_le_one₀ (FinitePlace.pos_iff.2 eva_108)] at hb1
      exact le_antisymm harnack_imaginary_part hb1
    refine h_loc_23604 (fun i => ?_) ?_
    · have hq := hA' (exists_factor_cyclic_quotient Δ P ι m f u' 1 i) (by simp [theta_table_entries])
      refine (finite_place_factorial_bound Δ P ι m f z w u' 1 i (one_mem _) one_ne_zero hq.1 hq.2 (hf i) blo_104 h_loc_16021).trans ?_
      rw [val_100, map_one, one_pow, mul_one, pow_mul]
    · have hno : ¬ ∃ i, w (z.val (ι (u' i))) ≠ 1 := not_exists.2 fun i h => h (hw1 i)
      simp only [hno, ↓reduceIte]
      split_ifs <;> linarith
  | small u' x =>
    simp only [valuation_comparison_of_linear_forms, Option.some.injEq] at hu
    subst hu
    obtain ⟨hxA, hx1⟩ := hB' x (by simp [theta_constraint_entries])
    have h_le_8727 := finite_place_le_inv_norm_of_lt_one w hx1
    refine h_le_1191 fun i => ?_
    have hq := hA' (exists_factor_cyclic_quotient Δ P ι m f u' (x ^ Δ.level) i) (by simp [theta_table_entries])
    refine (finite_place_factorial_bound Δ P ι m f z w u' (x ^ Δ.level) i (pow_mem hxA _) (pow_ne_zero _ hc.2) hq.1 hq.2 (hf i)
      blo_104 h_loc_16021).trans ?_
    have hxp : (w (z.val x) ^ Δ.level) ^ m ≤ ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ^ m) ^ Δ.level := by
      rw [← pow_mul, ← pow_mul, mul_comm]
      exact pow_le_pow_left₀ (apply_nonneg w _) h_le_8727 _
    rw [valuation_bound_of_curve_expansion z hxA, map_pow, pow_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left hxp (pow_nonneg (pow_nonneg h_le_8654.le _) _)
  | eqn u' x j b l =>
    simp only [valuation_comparison_of_linear_forms, Option.some.injEq] at hu
    subst hu
    obtain ⟨-, hx0, h_loc_17080⟩ := hc
    obtain ⟨hxA, hx1⟩ := hB' x (by simp [theta_constraint_entries])
    have analytic_polynomial_condition_of_special_linear : Y.x b ≠ 0 := Y.x_ne b
    have hyb : z.val (Y.x b) ≠ 0 := specialization_bound_of_alg_size z (hx b) (hx' b) analytic_polynomial_condition_of_special_linear
    have h_lt_282 : 0 < w (z.val (Y.x b)) := FinitePlace.pos_iff.2 hyb
    have h_loc_24243 : ∀ l', z.val (row_position_coefficient Δ j l') = aeval (fun i => z.val (Y.x i)) (Δ.eqn j l') := fun l' =>
      (valuation_aeval z hk Y.x hx (Δ.eqn j l')).2
    have h_le_782 : ∀ i, w (z.val (Y.x i)) ≤ w (z.val (Y.x b)) := by
      intro i
      have h := (hA' (Y.x i / Y.x b) (by simp [theta_table_entries])).2
      rwa [val_aeval_div z (hx i) (hx b) (hx' b), map_div₀, div_le_one h_lt_282] at h
    have h_loc_5477 : ∀ l', w (aeval (fun i => z.val (Y.x i)) (Δ.eqn j l')) ≤
        w (aeval (fun i => z.val (Y.x i)) (Δ.eqn j l)) := by
      intro l'
      rw [← h_loc_24243, ← h_loc_24243]
      have hq := hA' (row_position_coefficient Δ j l' / row_position_coefficient Δ j l) (by simp [theta_table_entries])
      have e : row_position_coefficient Δ j l' = row_position_coefficient Δ j l' / row_position_coefficient Δ j l * row_position_coefficient Δ j l := (div_mul_cancel₀ _ h_loc_17080).symm
      calc w (z.val (row_position_coefficient Δ j l')) = w (z.val (row_position_coefficient Δ j l' / row_position_coefficient Δ j l * row_position_coefficient Δ j l)) := by rw [← e]
        _ = w (z.val (row_position_coefficient Δ j l' / row_position_coefficient Δ j l)) * w (z.val (row_position_coefficient Δ j l)) := by
          rw [residue_congr_mul z hq.1 (hE j l), map_mul]
        _ ≤ w (z.val (row_position_coefficient Δ j l)) := mul_le_of_le_one_left (apply_nonneg w _) hq.2
    have hX : w (z.val x) * w (z.val (Y.x b)) ^ Δ.deg j = w (z.val (row_position_coefficient Δ j l)) := by
      have ha := hA' (x * Y.x b ^ Δ.deg j / row_position_coefficient Δ j l) (by simp [theta_table_entries])
      have ha' := hA' (row_position_coefficient Δ j l / (x * Y.x b ^ Δ.deg j)) (by simp [theta_table_entries])
      have height_bound_prod : x * Y.x b ^ Δ.deg j / row_position_coefficient Δ j l * (row_position_coefficient Δ j l / (x * Y.x b ^ Δ.deg j)) = 1 := by
        rw [div_mul_div_comm, mul_comm (x * Y.x b ^ Δ.deg j) (row_position_coefficient Δ j l)]
        exact div_self (mul_ne_zero h_loc_17080 (mul_ne_zero hx0 (pow_ne_zero _ analytic_polynomial_condition_of_special_linear)))
      have hw := congrArg w (congrArg z.val height_bound_prod)
      rw [residue_congr_mul z ha.1 ha'.1, map_mul, val_100, map_one] at hw
      have h0 := apply_nonneg w (z.val (x * Y.x b ^ Δ.deg j / row_position_coefficient Δ j l))
      have h1 : w (z.val (x * Y.x b ^ Δ.deg j / row_position_coefficient Δ j l)) = 1 := le_antisymm ha.2 (by nlinarith [ha'.2])
      have e : x * Y.x b ^ Δ.deg j = x * Y.x b ^ Δ.deg j / row_position_coefficient Δ j l * row_position_coefficient Δ j l :=
        (div_mul_cancel₀ _ h_loc_17080).symm
      have he := congrArg w (congrArg z.val e)
      rw [residue_congr_mul z hxA (pow_mem (hx b) _), valuation_bound_of_curve_expansion z (hx b), residue_congr_mul z ha.1 (hE j l), map_mul, map_mul,
        map_pow, h1, one_mul] at he
      exact he
    have h_loc_12721 : (⨆ l', w (aeval (fun i => z.val (Y.x i)) (Δ.eqn j l'))) /
        (⨆ i, w (z.val (Y.x i))) ^ Δ.deg j = w (z.val x) := by
      rw [supremum_eq_max_value Δ (fun i => z.val (Y.x i)) w j b l h_le_782 h_loc_5477, ← h_loc_24243, ← hX,
        mul_div_assoc, div_self (pow_pos h_lt_282 _).ne', mul_one]
    have hbound : ∀ i, w (z.val (f i)) ^ Δ.level ≤
        (w (z.val (ι (P.der_117 u'))) ^ m) ^ Δ.level * (w (z.val x) ^ Δ.weight j) ^ m := by
      intro i
      have hq := hA' (exists_factor_cyclic_quotient Δ P ι m f u' (x ^ Δ.weight j) i) (by simp [theta_table_entries])
      have h := finite_place_factorial_bound Δ P ι m f z w u' (x ^ Δ.weight j) i (pow_mem hxA _) (pow_ne_zero _ hx0) hq.1 hq.2
        (hf i) blo_104 h_loc_16021
      rwa [valuation_bound_of_curve_expansion z hxA, map_pow, pow_mul] at h
    by_cases h_loc_9509 : Δ.finite_place_point_condition (fun i => z.val (Y.x i)) w
    · refine h_loc_23604 (fun i => (hbound i).trans ?_) ?_
      · exact mul_le_of_le_one_right (pow_nonneg (pow_nonneg h_le_8654.le _) _)
          (pow_le_one₀ (pow_nonneg (apply_nonneg w _) _) (pow_le_one₀ (apply_nonneg w _) hx1.le))
      · simp only [h_loc_9509, ↓reduceIte]
        split_ifs <;> linarith
    · have hlo_148 := normalized_equation_value_pow_bound Δ (fun i => z.val (Y.x i)) w j h_loc_9509 (h_loc_12721 ▸ hx1)
      rw [h_loc_12721] at hlo_148
      refine h_le_1191 fun i => (hbound i).trans ?_
      calc _ ≤ (w (z.val (ι (P.der_117 u'))) ^ m) ^ Δ.level *
            ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ^ Δ.level) ^ m :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg (apply_nonneg w _) _) hlo_148 m)
            (pow_nonneg (pow_nonneg h_le_8654.le _) _)
        _ = _ := by ring

end w_arith.dyadic_derivation_condition.FinitePlaces_1
