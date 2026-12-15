import P.ModelLiftingPrinciples_M96061
import P.ResidueCongrMul_M12290
import P.InfinitePlaceApplyNatCast_M59626
import P.SupremumEqMaxValue_M72376

noncomputable section

open MvPolynomial w_arith.V w_arith.V.SchemeSetting_1 NumberField Module

namespace w_arith.dyadic_derivation_condition.FinitePlaces_1

inductive ValuationOperatorBounds (K L : Type) (n M c s : ℕ) where
  | unit (u : Fin n → L)
  | small (u : Fin n → L) (x : K)
  | eqn (u : Fin n → L) (x : K) (j : Fin c) (b : Fin (M + 1)) (l : Fin s)
  | integer (n : ℕ)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {Y : ProjectiveImageCriterion k K} (Δ : GradedEquationFamily Y) (P : AbcStatement_1.Pair)
  (ι : P.K →+* K) (m : ℕ) {p : ℕ} (f : Fin (p + 1) → K)

abbrev The_100 : Type := ValuationOperatorBounds K P.K P.n Y.M Δ.count Δ.size

def row_position_coefficient (j : Fin Δ.count) (l : Fin Δ.size) : K := aeval Y.x (Δ.eqn j l)

def exists_factor_cyclic_quotient (u : Fin P.n → P.K) (y : K) (i : Fin (p + 1)) : K := (f i / ι (P.der_117 u) ^ m) ^ Δ.level / y ^ m

def valuation_comparison_of_linear_forms : The_100 Δ P → Option (Fin P.n → P.K)
  | .unit u => some u
  | .small u _ => some u
  | .eqn u _ _ _ _ => some u
  | .integer _ => none

def theta_value_entry_nonvanishing : The_100 Δ P → Prop
  | .unit u => P.der_117 u ≠ 0
  | .small u x => P.der_117 u ≠ 0 ∧ x ≠ 0
  | .eqn u x j _ l => P.der_117 u ≠ 0 ∧ x ≠ 0 ∧ row_position_coefficient Δ j l ≠ 0
  | .integer _ => True

open Classical in
def theta_table_entries : The_100 Δ P → Finset K
  | .unit u => Finset.univ.image (exists_factor_cyclic_quotient Δ P ι m f u 1) ∪ Finset.univ.image (fun i => ι (u i)) ∪
      Finset.univ.image (fun i => (ι (u i))⁻¹)
  | .small u x => Finset.univ.image (exists_factor_cyclic_quotient Δ P ι m f u (x ^ Δ.level))
  | .eqn u x j b l => Finset.univ.image (exists_factor_cyclic_quotient Δ P ι m f u (x ^ Δ.weight j)) ∪
      Finset.univ.image (fun i => Y.x i / Y.x b) ∪
      {x * Y.x b ^ Δ.deg j / row_position_coefficient Δ j l, row_position_coefficient Δ j l / (x * Y.x b ^ Δ.deg j)} ∪
      Finset.univ.image (fun l' => row_position_coefficient Δ j l' / row_position_coefficient Δ j l)
  | .integer _ => ∅

open Classical in
def theta_constraint_entries : The_100 Δ P → Finset K
  | .unit _ => ∅
  | .small _ x => {x}
  | .eqn _ x _ _ _ => {x}
  | .integer n => {((n + 2 : ℕ) : K)}

open Classical in
def theta_value_support (c : The_100 Δ P) : Finset K := if theta_value_entry_nonvanishing Δ P c then theta_table_entries Δ P ι m f c else ∅

open Classical in
def bounded_coordinate_set (c : The_100 Δ P) : Finset K := if theta_value_entry_nonvanishing Δ P c then theta_constraint_entries Δ P c else {1}

theorem jacobian_ne_zero_of_comparison_some {c : The_100 Δ P} {u : Fin P.n → P.K} (hc : theta_value_entry_nonvanishing Δ P c)
    (hu : valuation_comparison_of_linear_forms Δ P c = some u) : P.der_117 u ≠ 0 := by
  cases c <;> simp only [valuation_comparison_of_linear_forms, Option.some.injEq, reduceCtorEq] at hu <;> subst hu <;>
    simp only [theta_value_entry_nonvanishing] at hc <;> first | exact hc | exact hc.1

theorem integer_of_comparison_none {c : The_100 Δ P} (hc : valuation_comparison_of_linear_forms Δ P c = none) : ∃ n, c = .integer n := by
  cases c <;> simp only [valuation_comparison_of_linear_forms, reduceCtorEq] at hc
  exact ⟨_, rfl⟩

private theorem mem_of_pow_mem_1 {O : ValuationSubring K} {a : K} {e : ℕ} (he : 0 < e) (h : a ^ e ∈ O) : a ∈ O := by
  rw [← O.valuation_le_one_iff] at h ⊢
  rw [map_pow] at h
  exact (pow_le_one_iff he.ne').mp h

private theorem mem_of_pow_div_pow_mem {O : ValuationSubring K} {a y : K} {e m : ℕ} (he : 0 < e) (hy : y ∈ O)
    (hy0 : y ≠ 0) (h : a ^ e / y ^ m ∈ O) : a ∈ O := by
  refine mem_of_pow_mem_1 he ?_
  rw [← div_mul_cancel₀ (a ^ e) (pow_ne_zero m hy0)]
  exact mul_mem h (pow_mem hy m)

theorem valuation_bound_of_coordinates {O : ValuationSubring K} {c : The_100 Δ P} {u : Fin P.n → P.K} (hc : theta_value_entry_nonvanishing Δ P c)
    (hu : valuation_comparison_of_linear_forms Δ P c = some u) (hA : ∀ a ∈ theta_value_support Δ P ι m f c, a ∈ O)
    (hB : ∀ b ∈ bounded_coordinate_set Δ P c, O.valuation b < 1) (i : Fin (p + 1)) : f i / ι (P.der_117 u) ^ m ∈ O := by
  have hA' : ∀ a ∈ theta_table_entries Δ P ι m f c, a ∈ O := by simpa only [theta_value_support, hc, ↓reduceIte] using hA
  have hB' : ∀ b ∈ theta_constraint_entries Δ P c, O.valuation b < 1 := by simpa only [bounded_coordinate_set, hc, ↓reduceIte] using hB
  cases c with
  | unit u' =>
    simp only [valuation_comparison_of_linear_forms, Option.some.injEq] at hu
    subst hu
    have hq := hA' (exists_factor_cyclic_quotient Δ P ι m f u' 1 i) (by simp [theta_table_entries])
    exact mem_of_pow_div_pow_mem Δ.trace_constant_pos (one_mem O) one_ne_zero hq
  | small u' x =>
    simp only [valuation_comparison_of_linear_forms, Option.some.injEq] at hu
    subst hu
    have hx0 : x ≠ 0 := hc.2
    have hx : x ∈ O := (O.valuation_le_one_iff x).mp (hB' x (by simp [theta_constraint_entries])).le
    have hq := hA' (exists_factor_cyclic_quotient Δ P ι m f u' (x ^ Δ.level) i) (by simp [theta_table_entries])
    exact mem_of_pow_div_pow_mem Δ.trace_constant_pos (pow_mem hx _) (pow_ne_zero _ hx0) hq
  | eqn u' x j b l =>
    simp only [valuation_comparison_of_linear_forms, Option.some.injEq] at hu
    subst hu
    have hx0 : x ≠ 0 := hc.2.1
    have hx : x ∈ O := (O.valuation_le_one_iff x).mp (hB' x (by simp [theta_constraint_entries])).le
    have hq := hA' (exists_factor_cyclic_quotient Δ P ι m f u' (x ^ Δ.weight j) i) (by simp [theta_table_entries])
    exact mem_of_pow_div_pow_mem Δ.trace_constant_pos (pow_mem hx _) (pow_ne_zero _ hx0) hq
  | integer n => simp [valuation_comparison_of_linear_forms] at hu

theorem exists_nonzero_homogeneous_auxiliary [NumberField k] (h_loc_22355 : bombieri_lang_conjecture_11) {τ : Fin p → K} (hlo_133 : Δ.projective_tuple_condition_1 m τ f)
    {h : P.n = p} {τ₀ : Fin P.n → P.K} {f₀ : Fin (p + 1) → P.K} (hbase : TrivialPolynomialReduction (k := k) τ f P ι h τ₀ f₀)
    (O : ValuationSubring K) : ∃ c : The_100 Δ P, theta_value_entry_nonvanishing Δ P c ∧ (∀ a ∈ theta_value_support Δ P ι m f c, a ∈ O) ∧
      ∀ b ∈ bounded_coordinate_set Δ P c, O.valuation b < 1 := by
  classical
  rcases exists_nat_valuation_lt_one_or_contains_base (k := k) O with ⟨n, hn⟩ | hk
  · refine ⟨.integer n, trivial, ?_, ?_⟩
    · simp [theta_value_support, theta_value_entry_nonvanishing, theta_table_entries]
    · simpa [bounded_coordinate_set, theta_value_entry_nonvanishing, theta_constraint_entries] using hn
  obtain ⟨u, y, blo_104, hy0, hq, h_mem_2233⟩ := h_loc_22355 k K Y Δ p m τ f P ι h τ₀ f₀ hlo_133 hbase O hk
  rcases h_mem_2233 with ⟨hu, rfl⟩ | ⟨x, hx, rfl | ⟨j, ⟨b, l, hb, wed_100, hmax⟩, rfl⟩⟩
  · have hV : theta_value_entry_nonvanishing Δ P (.unit u) := blo_104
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
    have hV : theta_value_entry_nonvanishing Δ P (.small u x) := ⟨blo_104, hx0⟩
    refine ⟨.small u x, hV, ?_, ?_⟩
    · simp only [theta_value_support, hV, ↓reduceIte, theta_table_entries, Finset.mem_image, Finset.mem_univ, true_and]
      rintro a ⟨i, rfl⟩
      exact hq i
    · simpa [bounded_coordinate_set, hV, theta_constraint_entries] using hx
  · have hxb : Y.x b ^ Δ.deg j ≠ 0 := pow_ne_zero _ (Y.x_ne b)
    have hv' : O.valuation x = O.valuation (row_position_coefficient Δ j l / Y.x b ^ Δ.deg j) := wed_100
    have hE : row_position_coefficient Δ j l ≠ 0 := by
      intro hE
      obtain ⟨l', hl'⟩ := Δ.proper j
      have h0 := hmax l'
      rw [show aeval Y.x (Δ.eqn j l) = 0 from hE, map_zero, le_zero_iff, Valuation.zero_iff] at h0
      exact hl' h0
    have h_le_3177 : O.valuation (row_position_coefficient Δ j l / Y.x b ^ Δ.deg j) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr (div_ne_zero hE hxb)
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [map_zero] at hv'
      exact h_le_3177 hv'.symm
    have hV : theta_value_entry_nonvanishing Δ P (.eqn u x j b l) := ⟨blo_104, hx0, hE⟩
    have hunit : O.valuation (x * Y.x b ^ Δ.deg j / row_position_coefficient Δ j l) = 1 := by
      rw [show x * Y.x b ^ Δ.deg j / row_position_coefficient Δ j l = x / (row_position_coefficient Δ j l / Y.x b ^ Δ.deg j) by
        field_simp, map_div₀, hv', div_self h_le_3177]
    refine ⟨.eqn u x j b l, hV, ?_, ?_⟩
    · simp only [theta_value_support, hV, ↓reduceIte, theta_table_entries, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      rintro a (((⟨i, rfl⟩ | ⟨i, rfl⟩) | rfl | rfl) | ⟨l', rfl⟩)
      · exact hq i
      · exact hb i
      · exact (O.valuation_le_one_iff _).mp hunit.le
      · refine (O.valuation_le_one_iff _).mp ?_
        rw [← inv_div, map_inv₀, hunit, inv_one]
      · refine (O.valuation_le_one_iff _).mp ?_
        rw [map_div₀]
        exact div_le_one_of_le₀ (hmax l') zero_le
    · simpa [bounded_coordinate_set, hV, theta_constraint_entries] using hx

end w_arith.dyadic_derivation_condition.FinitePlaces_1
