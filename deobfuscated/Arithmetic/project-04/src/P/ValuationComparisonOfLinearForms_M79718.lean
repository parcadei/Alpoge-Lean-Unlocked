import P.PointTransferHypotheses_M36082
import P.ResidueCongrMul_M12290
import P.InfinitePlaceApplyNatCast_M59626

noncomputable section

open MvPolynomial w_arith.V w_arith.V.SchemeSetting_1 NumberField Module

namespace w_arith.dyadic_derivation_condition.ExtendedAbsoluteValues

open w_arith.dyadic_derivation_condition.FinitePlaces_1 (residue_congr_mul valuation_bound_of_curve_expansion val_100 map_inv_of_mem specialization_bound_of_alg_size one_lt_abs_norm_height_one
  finite_place_le_inv_norm_of_lt_one)

inductive ValuationOperatorBounds (k K : Type) (p M c s : ℕ) where
  | unit (u : Fin p → K)
  | small (u : Fin p → K) (x : K)
  | eqn (u : Fin p → K) (j : Fin c) (b : Fin (M + 1)) (l : Fin s)
  | const (a : k)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {Y : ProjectiveImageCriterion k K} (Δ : GradedEquationFamily Y) {p : ℕ}
  (D : Fin p → Derivation k K K) (E : Set K) (m : ℕ) (f : Fin (p + 1) → K)

abbrev The_100 : Type := ValuationOperatorBounds k K p Y.M Δ.count Δ.size

def row_position_coefficient (j : Fin Δ.count) (l : Fin Δ.size) : K := aeval Y.x (Δ.eqn j l)

def valuation_expansion_coefficient (j : Fin Δ.count) (b : Fin (Y.M + 1)) (l : Fin Δ.size) : K := row_position_coefficient Δ j l / Y.x b ^ Δ.deg j

def exists_factor_cyclic_quotient (u : Fin p → K) (y : K) (i : Fin (p + 1)) : K := (f i / complement_jacobian D u ^ m) ^ Δ.level / y ^ m

def valuation_comparison_of_linear_forms : The_100 Δ (p := p) → Option (Fin p → K)
  | .unit u => some u
  | .small u _ => some u
  | .eqn u _ _ _ => some u
  | .const _ => none

def theta_value_entry_nonvanishing : The_100 Δ (p := p) → Prop
  | .unit u => complement_jacobian D u ≠ 0 ∧ ∀ i, u i ∈ E
  | .small u x => complement_jacobian D u ≠ 0 ∧ (∀ i, u i ∈ E) ∧ x ≠ 0
  | .eqn u j _ l => complement_jacobian D u ≠ 0 ∧ (∀ i, u i ∈ E) ∧ row_position_coefficient Δ j l ≠ 0
  | .const a => a ≠ 0

open Classical in
def theta_table_entries : The_100 Δ (p := p) → Finset K
  | .unit u => Finset.univ.image (exists_factor_cyclic_quotient Δ D m f u 1) ∪ Finset.univ.image u ∪ Finset.univ.image (fun i => (u i)⁻¹)
  | .small u x => Finset.univ.image (exists_factor_cyclic_quotient Δ D m f u (x ^ Δ.level))
  | .eqn u j b l => Finset.univ.image (exists_factor_cyclic_quotient Δ D m f u (valuation_expansion_coefficient Δ j b l ^ Δ.weight j)) ∪
      Finset.univ.image (fun i => Y.x i / Y.x b) ∪ Finset.univ.image (fun l' => row_position_coefficient Δ j l' / row_position_coefficient Δ j l)
  | .const _ => ∅

open Classical in
def theta_constraint_entries : The_100 Δ (p := p) → Finset K
  | .unit _ => ∅
  | .small _ x => {x}
  | .eqn _ j b l => {valuation_expansion_coefficient Δ j b l}
  | .const a => {algebraMap k K a}

open Classical in
def theta_value_support (c : The_100 Δ (p := p)) : Finset K := if theta_value_entry_nonvanishing Δ D E c then theta_table_entries Δ D m f c else ∅

open Classical in
def bounded_coordinate_set (c : The_100 Δ (p := p)) : Finset K := if theta_value_entry_nonvanishing Δ D E c then theta_constraint_entries Δ c else {1}

theorem theta_table_valuation {c : The_100 Δ (p := p)} {u : Fin p → K} (hc : theta_value_entry_nonvanishing Δ D E c) (hu : valuation_comparison_of_linear_forms Δ c = some u) :
    complement_jacobian D u ≠ 0 ∧ ∀ i, u i ∈ E := by
  cases c <;> simp only [valuation_comparison_of_linear_forms, Option.some.injEq, reduceCtorEq] at hu <;> subst hu <;>
    simp only [theta_value_entry_nonvanishing] at hc <;> first | exact hc | exact ⟨hc.1, hc.2.1⟩

theorem theta_table_local_bound {c : The_100 Δ (p := p)} (hc : valuation_comparison_of_linear_forms Δ c = none) : ∃ a, c = .const a := by
  cases c <;> simp only [valuation_comparison_of_linear_forms, reduceCtorEq] at hc
  exact ⟨_, rfl⟩

private theorem mem_of_pow_mem_1 {O : ValuationSubring K} {a : K} {e : ℕ} (he : 0 < e) (h : a ^ e ∈ O) : a ∈ O := by
  rw [← O.valuation_le_one_iff] at h ⊢
  rw [map_pow] at h
  exact (pow_le_one_iff he.ne').mp h

private theorem mem_of_pow_div_pow_mem {O : ValuationSubring K} {a y : K} {e n : ℕ} (he : 0 < e) (hy : y ∈ O)
    (hy0 : y ≠ 0) (h : a ^ e / y ^ n ∈ O) : a ∈ O := by
  refine mem_of_pow_mem_1 he ?_
  rw [← div_mul_cancel₀ (a ^ e) (pow_ne_zero n hy0)]
  exact mul_mem h (pow_mem hy n)

theorem valuation_bound_of_coordinates {O : ValuationSubring K} {c : The_100 Δ (p := p)} {u : Fin p → K} (hc : theta_value_entry_nonvanishing Δ D E c)
    (hu : valuation_comparison_of_linear_forms Δ c = some u) (hA : ∀ a ∈ theta_value_support Δ D E m f c, a ∈ O) (hB : ∀ b ∈ bounded_coordinate_set Δ D E c, O.valuation b < 1)
    (i : Fin (p + 1)) : f i / complement_jacobian D u ^ m ∈ O := by
  have hA' : ∀ a ∈ theta_table_entries Δ D m f c, a ∈ O := by simpa only [theta_value_support, hc, ↓reduceIte] using hA
  have hB' : ∀ b ∈ theta_constraint_entries Δ c, O.valuation b < 1 := by simpa only [bounded_coordinate_set, hc, ↓reduceIte] using hB
  cases c with
  | unit u' =>
    simp only [valuation_comparison_of_linear_forms, Option.some.injEq] at hu
    subst hu
    have hq := hA' (exists_factor_cyclic_quotient Δ D m f u' 1 i) (by simp [theta_table_entries])
    exact mem_of_pow_div_pow_mem Δ.trace_constant_pos (one_mem O) one_ne_zero hq
  | small u' x =>
    simp only [valuation_comparison_of_linear_forms, Option.some.injEq] at hu
    subst hu
    have hx0 : x ≠ 0 := hc.2.2
    have hx : x ∈ O := (O.valuation_le_one_iff x).mp (hB' x (by simp [theta_constraint_entries])).le
    have hq := hA' (exists_factor_cyclic_quotient Δ D m f u' (x ^ Δ.level) i) (by simp [theta_table_entries])
    exact mem_of_pow_div_pow_mem Δ.trace_constant_pos (pow_mem hx _) (pow_ne_zero _ hx0) hq
  | eqn u' j b l =>
    simp only [valuation_comparison_of_linear_forms, Option.some.injEq] at hu
    subst hu
    have he0 : valuation_expansion_coefficient Δ j b l ≠ 0 := div_ne_zero hc.2.2 (pow_ne_zero _ (Y.x_ne b))
    have he : valuation_expansion_coefficient Δ j b l ∈ O := (O.valuation_le_one_iff _).mp (hB' _ (by simp [theta_constraint_entries])).le
    have hq := hA' (exists_factor_cyclic_quotient Δ D m f u' (valuation_expansion_coefficient Δ j b l ^ Δ.weight j) i) (by simp [theta_table_entries])
    exact mem_of_pow_div_pow_mem Δ.trace_constant_pos (pow_mem he _) (pow_ne_zero _ he0) hq
  | const a => simp [valuation_comparison_of_linear_forms] at hu

theorem theta_table_valuation_condition {O : ValuationSubring K} (hk : ∀ a : k, algebraMap k K a ∈ O) {c : The_100 Δ (p := p)}
    (hc : theta_value_entry_nonvanishing Δ D E c) (hB : ∀ b ∈ bounded_coordinate_set Δ D E c, O.valuation b < 1) : (valuation_comparison_of_linear_forms Δ c).isSome := by
  cases c with
  | const a =>
    exfalso
    have ha : a ≠ 0 := hc
    have hlt : O.valuation (algebraMap k K a) < 1 := hB _ (by simp [bounded_coordinate_set, hc, theta_constraint_entries])
    have hinv : O.valuation (algebraMap k K a)⁻¹ ≤ 1 := by
      rw [← map_inv₀]
      exact (O.valuation_le_one_iff _).mpr (hk a⁻¹)
    have h1 := (O.valuation.one_lt_val_iff (inv_ne_zero ((map_ne_zero (algebraMap k K)).mpr ha))).mpr
      (by rwa [inv_inv])
    exact (not_lt.mpr hinv) h1
  | _ => rfl

theorem exists_nonzero_homogeneous_auxiliary (h_loc_13832 : ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) → ∃ (u : Fin p → K) (y : K),
      (∀ i, u i ∈ E) ∧ complement_jacobian D u ≠ 0 ∧ y ≠ 0 ∧ (∀ i, (f i / complement_jacobian D u ^ m) ^ Δ.level / y ^ m ∈ O) ∧
      (((∀ i, O.valuation (u i) = 1) ∧ y = 1) ∨
        ∃ x, O.valuation x < 1 ∧ (y = x ^ Δ.level ∨ ∃ j, Δ.IntegralMonicRelation O j x ∧ y = x ^ Δ.weight j)))
    (O : ValuationSubring K) : ∃ c : The_100 Δ (p := p), theta_value_entry_nonvanishing Δ D E c ∧ (∀ a ∈ theta_value_support Δ D E m f c, a ∈ O) ∧
      ∀ b ∈ bounded_coordinate_set Δ D E c, O.valuation b < 1 := by
  classical
  by_cases hk : ∀ a : k, algebraMap k K a ∈ O
  swap
  · obtain ⟨a, ha⟩ := not_forall.mp hk
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact ha (by rw [map_zero]; exact zero_mem O)
    have hgt : 1 < O.valuation (algebraMap k K a) := not_le.mp fun h => ha ((O.valuation_le_one_iff _).mp h)
    have hlt : O.valuation (algebraMap k K a⁻¹) < 1 := by
      rw [map_inv₀]
      exact (O.valuation.one_lt_val_iff ((map_ne_zero (algebraMap k K)).mpr ha0)).mp hgt
    have hV : theta_value_entry_nonvanishing Δ D E (.const a⁻¹ : The_100 Δ (p := p)) := inv_ne_zero ha0
    refine ⟨.const a⁻¹, hV, ?_, ?_⟩
    · simp [theta_value_support, hV, theta_table_entries]
    · simpa [bounded_coordinate_set, hV, theta_constraint_entries] using hlt
  obtain ⟨u, y, hE, blo_104, hy0, hq, h_mem_2233⟩ := h_loc_13832 O hk
  rcases h_mem_2233 with ⟨hu, rfl⟩ | ⟨x, hx, rfl | ⟨j, ⟨b, l, hb, wed_100, hmax⟩, rfl⟩⟩
  · have hV : theta_value_entry_nonvanishing Δ D E (.unit u : The_100 Δ (p := p)) := ⟨blo_104, hE⟩
    refine ⟨.unit u, hV, ?_, ?_⟩
    · simp only [theta_value_support, hV, ↓reduceIte, theta_table_entries, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      rintro a ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · exact hq i
      · exact (O.valuation_le_one_iff _).mp (hu i).le
      · exact (O.valuation_le_one_iff _).mp (by rw [map_inv₀, hu i, inv_one])
    · simp [bounded_coordinate_set, hV, theta_constraint_entries]
  · have hx0 : x ≠ 0 := by
      rintro rfl
      exact hy0 (zero_pow Δ.trace_constant_pos.ne')
    have hV : theta_value_entry_nonvanishing Δ D E (.small u x : The_100 Δ (p := p)) := ⟨blo_104, hE, hx0⟩
    refine ⟨.small u x, hV, ?_, ?_⟩
    · simp only [theta_value_support, hV, ↓reduceIte, theta_table_entries, Finset.mem_image, Finset.mem_univ, true_and]
      rintro a ⟨i, rfl⟩
      exact hq i
    · simpa [bounded_coordinate_set, hV, theta_constraint_entries] using hx
  · have hv' : O.valuation x = O.valuation (valuation_expansion_coefficient Δ j b l) := wed_100
    have h_loc_1940 : row_position_coefficient Δ j l ≠ 0 := by
      intro h_loc_1940
      obtain ⟨l', hl'⟩ := Δ.proper j
      have h0 := hmax l'
      rw [show aeval Y.x (Δ.eqn j l) = 0 from h_loc_1940, map_zero, le_zero_iff, Valuation.zero_iff] at h0
      exact hl' h0
    have hV : theta_value_entry_nonvanishing Δ D E (.eqn u j b l : The_100 Δ (p := p)) := ⟨blo_104, hE, h_loc_1940⟩
    refine ⟨.eqn u j b l, hV, ?_, ?_⟩
    · simp only [theta_value_support, hV, ↓reduceIte, theta_table_entries, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      rintro a ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨l', rfl⟩)
      · refine (O.valuation_le_one_iff _).mp ?_
        have h := (O.valuation_le_one_iff _).mpr (hq i)
        simpa only [exists_factor_cyclic_quotient, map_div₀, map_pow, hv'] using h
      · exact hb i
      · refine (O.valuation_le_one_iff _).mp ?_
        rw [map_div₀]
        exact div_le_one_of_le₀ (hmax l') zero_le
    · simp only [bounded_coordinate_set, hV, ↓reduceIte, theta_constraint_entries, Finset.mem_singleton, forall_eq]
      rw [← hv']
      exact hx

private theorem log_sup_discrepancy_bound {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {q L : ℕ}
    (g : Fin (q + 1) → F) (hL : L ≠ 0) (hg : g 0 ≠ 0) {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, w (g i) ^ L ≤ B ^ L) :
    Real.log (⨆ i, w (g i)) ≤ Real.log B := by
  have hle : ∀ i, w (g i) ≤ B := fun i => (pow_le_pow_iff_left₀ (apply_nonneg w _) hB hL).1 (h i)
  have hpos : 0 < ⨆ i, w (g i) :=
    (FinitePlace.pos_iff.2 hg).trans_le (le_ciSup (f := fun i => w (g i)) (Set.finite_range _).bddAbove 0)
  exact Real.log_le_log hpos (ciSup_le hle)

private theorem finite_place_factorial_bound {F : Type} [Field F] [NumberField F] (z : FieldValuedPoint K F) (w : FinitePlace F)
    (u : Fin p → K) (y : K) (i : Fin (p + 1)) (hy : y ∈ z.A) (hy0 : y ≠ 0)
    (hq : exists_factor_cyclic_quotient Δ D m f u y i ∈ z.A) (tangent_size_one_of_height_axioms : w (z.val (exists_factor_cyclic_quotient Δ D m f u y i)) ≤ 1) (hfi : f i ∈ z.A)
    (blo_104 : complement_jacobian D u ∈ z.A) (h_loc_16021 : complement_jacobian D u ≠ 0) :
    w (z.val (f i)) ^ Δ.level ≤ w (z.val (complement_jacobian D u)) ^ (m * Δ.level) * w (z.val y) ^ m := by
  have key : f i ^ Δ.level = exists_factor_cyclic_quotient Δ D m f u y i * y ^ m * complement_jacobian D u ^ (m * Δ.level) := by
    simp only [exists_factor_cyclic_quotient, div_pow, ← pow_mul]
    field_simp
  rw [← map_pow, ← valuation_bound_of_curve_expansion z hfi, key, residue_congr_mul z (mul_mem hq (pow_mem hy m)) (pow_mem blo_104 _),
    residue_congr_mul z hq (pow_mem hy m), valuation_bound_of_curve_expansion z hy, valuation_bound_of_curve_expansion z blo_104, map_mul, map_mul, map_pow, map_pow]
  have h0 : 0 ≤ w (z.val y) ^ m * w (z.val (complement_jacobian D u)) ^ (m * Δ.level) :=
    mul_nonneg (pow_nonneg (apply_nonneg w _) _) (pow_nonneg (apply_nonneg w _) _)
  calc _ = w (z.val (exists_factor_cyclic_quotient Δ D m f u y i)) * (w (z.val y) ^ m * w (z.val (complement_jacobian D u)) ^ (m * Δ.level)) := by
        ring
    _ ≤ 1 * (w (z.val y) ^ m * w (z.val (complement_jacobian D u)) ^ (m * Δ.level)) := mul_le_mul_of_nonneg_right tangent_size_one_of_height_axioms h0
    _ = _ := by ring

open Classical in
theorem galois_embedding_estimate {F : Type} [Field F] [NumberField F] (z : FieldValuedPoint K F) (w : FinitePlace F)
    (c : The_100 Δ (p := p)) (u : Fin p → K) (hc : theta_value_entry_nonvanishing Δ D E c) (hu : valuation_comparison_of_linear_forms Δ c = some u)
    (hA : ∀ a ∈ theta_value_support Δ D E m f c, a ∈ z.A ∧ w (z.val a) ≤ 1)
    (hB : ∀ b ∈ bounded_coordinate_set Δ D E c, b ∈ z.A ∧ w (z.val b) < 1) (hf : ∀ i, f i ∈ z.A) (eq_zero_of_rat_mul_integral : z.val (f 0) ≠ 0)
    (blo_104 : complement_jacobian D u ∈ z.A) (hJ' : (complement_jacobian D u)⁻¹ ∈ z.A) (hu' : ∀ i, u i ∈ z.A ∧ (u i)⁻¹ ∈ z.A)
    (hlo_168 : Δ.PointTransferHypotheses z w) :
    Real.log (⨆ i, w (z.val (f i))) ≤
      m * (Real.log (w (z.val (complement_jacobian D u))) -
        if ∃ i, w (z.val (u i)) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
  have hN1 : (1 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := one_lt_abs_norm_height_one w
  have h_le_5243 : 0 < Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := Real.log_pos hN1
  have h_le_1119 : (0 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ := inv_pos.2 (zero_lt_one.trans hN1)
  have h_loc_16021 : complement_jacobian D u ≠ 0 := (theta_table_valuation Δ D E hc hu).1
  have h_le_8654 : 0 < w (z.val (complement_jacobian D u)) := FinitePlace.pos_iff.2 (specialization_bound_of_alg_size z blo_104 hJ' h_loc_16021)
  have hL : Δ.level ≠ 0 := Δ.trace_constant_pos.ne'
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h_le_1191 : (∀ i, w (z.val (f i)) ^ Δ.level ≤
      (w (z.val (complement_jacobian D u)) ^ m * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ^ m) ^ Δ.level) →
      Real.log (⨆ i, w (z.val (f i))) ≤ m * (Real.log (w (z.val (complement_jacobian D u))) -
        if ∃ i, w (z.val (u i)) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro h
    have hS := log_sup_discrepancy_bound w (fun i => z.val (f i)) hL eq_zero_of_rat_mul_integral (mul_pos (pow_pos h_le_8654 m) (pow_pos h_le_1119 m)).le h
    rw [Real.log_mul (pow_pos h_le_8654 m).ne' (pow_pos h_le_1119 m).ne', Real.log_pow, Real.log_pow, Real.log_inv] at hS
    split_ifs <;> nlinarith
  have hA' : ∀ a ∈ theta_table_entries Δ D m f c, a ∈ z.A ∧ w (z.val a) ≤ 1 := fun a ha =>
    hA a (by simpa only [theta_value_support, hc, ↓reduceIte] using ha)
  have hB' : ∀ b ∈ theta_constraint_entries Δ c, b ∈ z.A ∧ w (z.val b) < 1 := fun b hb =>
    hB b (by simpa only [bounded_coordinate_set, hc, ↓reduceIte] using hb)
  cases c with
  | const a => simp [valuation_comparison_of_linear_forms] at hu
  | unit u' =>
    simp only [valuation_comparison_of_linear_forms, Option.some.injEq] at hu
    subst hu
    have hu0 : ∀ i, u' i ≠ 0 := by
      intro i h0
      apply h_loc_16021
      unfold complement_jacobian
      exact Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [h0]
    have hw1 : ∀ i, w (z.val (u' i)) = 1 := by
      intro i
      obtain ⟨ha, harnack_imaginary_part⟩ := hA' (u' i) (by simp [theta_table_entries])
      obtain ⟨hb, hb1⟩ := hA' (u' i)⁻¹ (by simp [theta_table_entries])
      have eva_108 : z.val (u' i) ≠ 0 := specialization_bound_of_alg_size z ha hb (hu0 i)
      rw [map_inv_of_mem z ha hb, map_inv₀, inv_le_one₀ (FinitePlace.pos_iff.2 eva_108)] at hb1
      exact le_antisymm harnack_imaginary_part hb1
    have hno : ¬ ∃ i, w (z.val (u' i)) ≠ 1 := not_exists.2 fun i h => h (hw1 i)
    have hS := log_sup_discrepancy_bound w (fun i => z.val (f i)) hL eq_zero_of_rat_mul_integral (pow_pos h_le_8654 m).le fun i => by
      have hq := hA' (exists_factor_cyclic_quotient Δ D m f u' 1 i) (by simp [theta_table_entries])
      refine (finite_place_factorial_bound Δ D m f z w u' 1 i (one_mem _) one_ne_zero hq.1 hq.2 (hf i) blo_104 h_loc_16021).trans ?_
      rw [val_100, map_one, one_pow, mul_one, pow_mul]
    rw [Real.log_pow] at hS
    simp only [hno, ↓reduceIte, sub_zero]
    exact hS
  | small u' x =>
    simp only [valuation_comparison_of_linear_forms, Option.some.injEq] at hu
    subst hu
    obtain ⟨hxA, hx1⟩ := hB' x (by simp [theta_constraint_entries])
    have h_le_8727 := finite_place_le_inv_norm_of_lt_one w hx1
    refine h_le_1191 fun i => ?_
    have hq := hA' (exists_factor_cyclic_quotient Δ D m f u' (x ^ Δ.level) i) (by simp [theta_table_entries])
    refine (finite_place_factorial_bound Δ D m f z w u' (x ^ Δ.level) i (pow_mem hxA _) (pow_ne_zero _ hc.2.2) hq.1 hq.2 (hf i)
      blo_104 h_loc_16021).trans ?_
    have hxp : (w (z.val x) ^ Δ.level) ^ m ≤ ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ^ m) ^ Δ.level := by
      rw [← pow_mul, ← pow_mul, mul_comm]
      exact pow_le_pow_left₀ (apply_nonneg w _) h_le_8727 _
    rw [valuation_bound_of_curve_expansion z hxA, map_pow, pow_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left hxp (pow_nonneg (pow_nonneg h_le_8654.le _) _)
  | eqn u' j b l =>
    simp only [valuation_comparison_of_linear_forms, Option.some.injEq] at hu
    subst hu
    obtain ⟨-, -, h_loc_17080⟩ := hc
    have he0 : valuation_expansion_coefficient Δ j b l ≠ 0 := div_ne_zero h_loc_17080 (pow_ne_zero _ (Y.x_ne b))
    obtain ⟨h_mem_1801, he1⟩ := hB' (valuation_expansion_coefficient Δ j b l) (by simp [theta_constraint_entries])
    have hg := hlo_168 j b l h_loc_17080 (fun i => hA' (Y.x i / Y.x b) (by simp [theta_table_entries]))
      (fun l' => hA' (row_position_coefficient Δ j l' / row_position_coefficient Δ j l) (by simp [theta_table_entries])) h_mem_1801 he1
    have hg' : w (z.val (valuation_expansion_coefficient Δ j b l)) ^ Δ.weight j ≤
        ((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) ^ Δ.level := by
      rw [inv_pow, ← one_div, le_div_iff₀ (pow_pos (zero_lt_one.trans hN1) _)]
      exact hg
    refine h_le_1191 fun i => ?_
    have hq := hA' (exists_factor_cyclic_quotient Δ D m f u' (valuation_expansion_coefficient Δ j b l ^ Δ.weight j) i) (by simp [theta_table_entries])
    have h := finite_place_factorial_bound Δ D m f z w u' (valuation_expansion_coefficient Δ j b l ^ Δ.weight j) i (pow_mem h_mem_1801 _)
      (pow_ne_zero _ he0) hq.1 hq.2 (hf i) blo_104 h_loc_16021
    rw [valuation_bound_of_curve_expansion z h_mem_1801, map_pow] at h
    calc _ ≤ w (z.val (complement_jacobian D u')) ^ (m * Δ.level) * (w (z.val (valuation_expansion_coefficient Δ j b l)) ^ Δ.weight j) ^ m := h
      _ ≤ w (z.val (complement_jacobian D u')) ^ (m * Δ.level) *
            (((Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹) ^ Δ.level) ^ m :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg (apply_nonneg w _) _) hg' m)
            (pow_nonneg h_le_8654.le _)
      _ = _ := by ring

end w_arith.dyadic_derivation_condition.ExtendedAbsoluteValues
