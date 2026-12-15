import P.ExistsConjugateCompanionOfTraceZero_M57360

section

noncomputable section
namespace w_arith.One
open Polynomial

namespace polynomial_abs_value_bound_1

variable {L : Type} [Field L] [CharZero L]

def power_series_degree_condition (n : ℕ) (g : (PowerSeries L)[X]) : Prop :=
  ∃ a : Fin n → PowerSeries L, g = ∏ i, (X - C (a i)) ∧
      (∀ i, PowerSeries.coeff 0 (a i) = 0 → a i = 0) ∧
    ∀ i j, PowerSeries.coeff 0 (a i) = PowerSeries.coeff 0 (a j) → a i = a j

omit [CharZero L] in
theorem power_series_root_eq_zero {n : ℕ} {g : (PowerSeries L)[X]} (hg : power_series_degree_condition n g)
    {r : PowerSeries L}
    (hr : g.eval r = 0) (h0 : PowerSeries.constantCoeff r = 0) : r = 0 := by
  obtain ⟨a, rfl, ha, -⟩ := hg
  rw [eval_prod, Finset.prod_eq_zero_iff] at hr
  obtain ⟨i, -, hi⟩ := hr
  rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hi
  rw [hi] at h0 ⊢
  exact ha i (by rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply])

theorem succ_mul_normalized_derivative {R : Type} [CommRing R] [Algebra ℚ R] (n : ℕ) (g : R[X]) :
    C ((n : R) + 1) * indexed_polynomial_transform_1 n g = derivative g := by
  have h : C ((n : R) + 1) = algebraMap ℚ R[X] ((n : ℚ) + 1) := by
    rw [Polynomial.algebraMap_apply]; simp
  rw [h, ← Algebra.smul_def, indexed_polynomial_transform_1, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

theorem normalized_derivative_coeff {R : Type} [CommRing R] [Algebra ℚ R] (n m : ℕ) (g : R[X]) :
    (indexed_polynomial_transform_1 n g).coeff m = ((n + 1 : ℚ)⁻¹ * (m + 1)) • g.coeff (m + 1) := by
  rw [indexed_polynomial_transform_1, coeff_smul, coeff_derivative, mul_smul]
  congr 1
  rw [Algebra.smul_def, mul_comm]
  simp

theorem normalized_derivative_monic_nat_degree {R : Type} [CommRing R] [Algebra ℚ R] [Nontrivial R] {n : ℕ}
    {g : R[X]}
    (hg : g.Monic) (hd : g.natDegree = n + 1) :
    (indexed_polynomial_transform_1 n g).Monic ∧ (indexed_polynomial_transform_1 n g).natDegree = n := by
  have hle : (indexed_polynomial_transform_1 n g).natDegree ≤ n := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [normalized_derivative_coeff, coeff_eq_zero_of_natDegree_lt
        (by rw [hd]; exact_mod_cast Nat.succ_lt_succ hm),
      smul_zero]
  have hn : (indexed_polynomial_transform_1 n g).coeff n = 1 := by
    rw [normalized_derivative_coeff, ← hd, hg.coeff_natDegree, inv_mul_cancel₀ (by positivity), one_smul]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one n hle hn,
      natDegree_eq_of_le_of_coeff_ne_zero hle (by simp [hn])⟩

theorem hasse_resolvent_monic_nat_degree {R : Type} [CommRing R] [Algebra ℚ R] [Nontrivial R] (n k : ℕ)
    (g : R[X]) :
    (polynomial_transform n k g).Monic ∧ (polynomial_transform n k g).natDegree = n := by
  refine ⟨Matrix.charpoly_monic _, ?_⟩
  rw [polynomial_transform, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem hasse_deriv_eval_eq_zero_of_lt_multiplicity {p : L[X]} {α : L} {m : ℕ} (hm : m < rootMultiplicity α p) :
    (hasseDeriv m p).eval α = 0 := by
  have h := isRoot_iterate_derivative_of_lt_rootMultiplicity hm
  rw [IsRoot.def, ← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul, nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast m.factorial_ne_zero)

theorem exists_root_constant_coeff_eq {n : ℕ} {g : (PowerSeries L)[X]} {b : Fin n → PowerSeries L}
    (hb : indexed_polynomial_transform_1 n g = ∏ j, (X - C (b j))) {α : L}
    (hα : (derivative (g.map PowerSeries.constantCoeff)).IsRoot α) :
    ∃ j, PowerSeries.constantCoeff (b j) = α := by
  rw [derivative_map, ← succ_mul_normalized_derivative, hb, IsRoot.def, eval_map, eval₂_mul,
      eval₂_finsetProd,
    mul_eq_zero, Finset.prod_eq_zero_iff] at hα
  rcases hα with h | ⟨j, -, hj⟩
  · have h' : (n : L) + 1 = 0 := by simpa using h
    exact absurd h' (Nat.cast_add_one_ne_zero n)
  · rw [eval₂_sub, eval₂_X, eval₂_C, sub_eq_zero] at hj
    exact ⟨j, hj.symm⟩

theorem hasse_resolvent_eval_eq_zero (hC : absolute_value_polynomial_condition_1) {n : ℕ} (k : ℕ) {g : (PowerSeries L)[X]}
    {b : Fin n → PowerSeries L} (hb : indexed_polynomial_transform_1 n g = ∏ j, (X - C (b j))) (j : Fin n) :
    (polynomial_transform n k g).eval ((hasseDeriv k g).eval (b j)) = 0 := by
  rw [polynomial_transform, hb, hC (PowerSeries L) n b (hasseDeriv k g), eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

theorem recursive_coefficients_vanish (n : ℕ) (g : (PowerSeries L)[X])
    (hs : ∀ s ∈ recursive_coefficients (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0) :
    (∀ i ≤ n, PowerSeries.coeff 0 (g.coeff i) = 0 → g.coeff i = 0) ∧
      (∀ s ∈ recursive_coefficients n (indexed_polynomial_transform_1 n g), PowerSeries.coeff 0 s = 0 → s = 0) ∧
      ∀ k ≤ n, ∀ s ∈ recursive_coefficients n (polynomial_transform n k g), PowerSeries.coeff 0 s = 0 → s = 0 := by
  rw [recursive_coefficients] at hs
  refine ⟨fun i hi => hs _ ?_, fun s h => hs s ?_, fun k hk s h => hs s ?_⟩
  · exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩))
  · exact List.mem_append_left _ (List.mem_append_right _ h)
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨k, List.mem_range.mpr (by omega), h⟩)

theorem exists_common_number_field (hS : arithmetic_elimination_condition) (hC : absolute_value_polynomial_condition_1) {n : ℕ}
    (ih : ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n →
      (∀ s ∈ recursive_coefficients n g, PowerSeries.coeff 0 s = 0 → s = 0) → power_series_degree_condition n g)
    {g : (PowerSeries L)[X]} (hg : g.Monic) (hd : g.natDegree = n + 1)
    (hs : ∀ s ∈ recursive_coefficients (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0) {α : L}
    (hα : (g.map PowerSeries.constantCoeff).IsRoot α) :
    ∃ β, PowerSeries.constantCoeff β = α ∧
      (X - C β) ^ rootMultiplicity α (g.map PowerSeries.constantCoeff) ∣ g := by
  obtain ⟨-, module_condition_of_valuation_and_aut, aev_102⟩ := recursive_coefficients_vanish n g hs
  have eva_108 : g.map PowerSeries.constantCoeff ≠ 0 := (hg.map _).ne_zero
  by_cases has_deriv_at_radial_eval : (derivative (g.map PowerSeries.constantCoeff)).IsRoot α
  · obtain ⟨hm, h_le_3771⟩ := normalized_derivative_monic_nat_degree hg hd
    obtain ⟨b, hb, -, -⟩ := ih _ hm h_le_3771 module_condition_of_valuation_and_aut
    obtain ⟨j, hj⟩ := exists_root_constant_coeff_eq hb has_deriv_at_radial_eval
    refine ⟨b j, hj, (le_rootMultiplicity_iff hg.ne_zero).mp ?_⟩
    have hμ : rootMultiplicity α (g.map PowerSeries.constantCoeff) ≤ n + 1 := by
      classical
      rw [← count_roots, ← hd, ← hg.natDegree_map PowerSeries.constantCoeff]
      exact (Multiset.count_le_card _ _).trans (card_roots' _)
    obtain ⟨m, hm'⟩ : ∃ m, rootMultiplicity α (g.map PowerSeries.constantCoeff) = m + 1 :=
      ⟨_ - 1, (Nat.succ_pred_eq_of_pos ((rootMultiplicity_pos eva_108).mpr hα)).symm⟩
    rw [hm', Nat.succ_le_iff]
    refine lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors hg.ne_zero
        (fun i hi => ?_)
      (mem_nonZeroDivisors_of_ne_zero ?_)
    · have hc : (hasseDeriv i g).eval (b j) = 0 := by
        obtain ⟨commute_adjoin_of_commute_pow, hcd⟩ := hasse_resolvent_monic_nat_degree n i g
        refine power_series_root_eq_zero (ih _ commute_adjoin_of_commute_pow hcd (aev_102 i (by omega)))
            (hasse_resolvent_eval_eq_zero hC i hb j) ?_
        rw [← eval₂_hom, ← eval_map, ← hasseDeriv_map, hj]
        exact hasse_deriv_eval_eq_zero_of_lt_multiplicity (by omega)
      rw [IsRoot.def, ← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul, hc, smul_zero]
    · intro h
      have h' := congrArg PowerSeries.constantCoeff h
      rw [map_natCast, map_zero] at h'
      exact m.factorial_ne_zero (by exact_mod_cast h')
  · obtain ⟨η, hη, h_le_4827⟩ := hS L g α hα has_deriv_at_radial_eval
    refine ⟨η, h_le_4827, (pow_dvd_pow _ ?_).trans (by rw [pow_one]; exact dvd_iff_isRoot.mpr hη)⟩
    exact not_lt.mp fun h => has_deriv_at_radial_eval ((one_lt_rootMultiplicity_iff_isRoot eva_108).mp h).2

omit [CharZero L] in
theorem exists_power_series_root_lifts [IsAlgClosed L] [DecidableEq L] {g : (PowerSeries L)[X]} (hg : g.Monic)
    (β : L → PowerSeries L)
    (hβ : ∀ α ∈ (g.map PowerSeries.constantCoeff).roots, PowerSeries.constantCoeff (β α) = α ∧
      (X - C (β α)) ^ (g.map PowerSeries.constantCoeff).roots.count α ∣ g) :
    g = (((g.map PowerSeries.constantCoeff).roots.map β).map fun r => X - C r).prod := by
  refine eq_of_monic_of_dvd_of_natDegree_le
      (monic_multiset_prod_of_monic _ _ fun r _ => monic_X_sub_C r) hg ?_ ?_
  · rw [Multiset.map_map, Finset.prod_multiset_map_count]
    refine Finset.prod_dvd_of_coprime (fun α hα α' hα' eva_108 => ?_)
      fun α hα => (hβ α (Multiset.mem_toFinset.mp hα)).2
    simp only [Function.onFun, Function.comp_apply]
    refine IsCoprime.pow (isCoprime_X_sub_C_of_isUnit_sub ?_)
    rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, (hβ α (Multiset.mem_toFinset.mp hα)).1,
      (hβ α' (Multiset.mem_toFinset.mp hα')).1]
    exact (sub_ne_zero.mpr eva_108).isUnit
  · rw [natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map,
        IsAlgClosed.card_roots_eq_natDegree,
      hg.natDegree_map]

omit [CharZero L] in
theorem exists_finite_matrix_presentation (M : Multiset (PowerSeries L)) {m : ℕ} (hm : M.card = m) :
    ∃ a : Fin m → PowerSeries L, (M.map fun r => X - C r).prod = ∏ i, (X - C (a i)) ∧ ∀ i,
        a i ∈ M := by
  obtain ⟨l, rfl⟩ : ∃ l : List (PowerSeries L), (l : Multiset (PowerSeries L)) = M :=
    ⟨M.toList, Multiset.coe_toList M⟩
  have hl : l.length = m := by simpa using hm
  subst hl
  refine ⟨fun i => l[i], ?_, fun i => Multiset.mem_coe.mpr (List.getElem_mem _)⟩
  rw [Multiset.map_coe, Multiset.prod_coe]
  exact (Fin.prod_univ_fun_getElem l fun r => X - C r).symm

theorem recursive_coefficients_induction_step [IsAlgClosed L] (hS : arithmetic_elimination_condition) (hC : absolute_value_polynomial_condition_1) {n : ℕ}
    (ih : ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n →
      (∀ s ∈ recursive_coefficients n g, PowerSeries.coeff 0 s = 0 → s = 0) → power_series_degree_condition n g)
    {g : (PowerSeries L)[X]} (hg : g.Monic) (hd : g.natDegree = n + 1)
    (hs : ∀ s ∈ recursive_coefficients (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0) : power_series_degree_condition (n + 1) g := by
  classical
  have eva_108 : g.map PowerSeries.constantCoeff ≠ 0 := (hg.map _).ne_zero
  have hlift : ∀ α ∈ (g.map PowerSeries.constantCoeff).roots, ∃ β, PowerSeries.constantCoeff β = α ∧
      (X - C β) ^ (g.map PowerSeries.constantCoeff).roots.count α ∣ g := fun α hα => by
    rw [count_roots]
    exact exists_common_number_field hS hC ih hg hd hs ((mem_roots eva_108).mp hα)
  choose! β hβ using hlift
  have height_bound_prod := exists_power_series_root_lifts hg β hβ
  have hcard : ((g.map PowerSeries.constantCoeff).roots.map β).card = n + 1 := by
    rw [Multiset.card_map, IsAlgClosed.card_roots_eq_natDegree, hg.natDegree_map, hd]
  obtain ⟨a, ha, hmem⟩ := exists_finite_matrix_presentation _ hcard
  have scaled_root_bound : ∀ i, ∃ α ∈ (g.map PowerSeries.constantCoeff).roots,
      β α = a i ∧ PowerSeries.constantCoeff (a i) = α := fun i => by
    obtain ⟨α, hα, h⟩ := Multiset.mem_map.mp (hmem i)
    exact ⟨α, hα, h, h ▸ (hβ α hα).1⟩
  refine ⟨a, height_bound_prod.trans ha, fun i h0 => ?_, fun i j hij => ?_⟩
  · obtain ⟨α, hα, hβα, hα0⟩ := scaled_root_bound i
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hα0] at h0
    subst h0
    have hc0 : g.coeff 0 = 0 := by
      refine (recursive_coefficients_vanish n g hs).1 0 (Nat.zero_le n) ?_
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, ← coeff_map, coeff_zero_eq_eval_zero]
      exact (mem_roots eva_108).mp hα
    have hg0 : g.eval 0 = 0 := by rw [← coeff_zero_eq_eval_zero, hc0]
    rw [height_bound_prod, eval_multiset_prod, Multiset.prod_eq_zero_iff] at hg0
    simp only [Multiset.map_map, Function.comp_apply, eval_sub, eval_X, eval_C, zero_sub,
        neg_eq_zero,
      Multiset.mem_map] at hg0
    obtain ⟨α', hα', h'⟩ := hg0
    have h_loc_23187 : α' = 0 := by rw [← (hβ α' hα').1, h', map_zero]
    rw [← hβα, ← h_loc_23187, h']
  · obtain ⟨α, -, hβα, hα⟩ := scaled_root_bound i
    obtain ⟨α', -, h_arg_10848, hα'⟩ := scaled_root_bound j
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hα,
      hα'] at hij
    rw [← hβα, ← h_arg_10848, hij]

theorem recursive_coefficients_criterion [IsAlgClosed L] (hS : arithmetic_elimination_condition) (hC : absolute_value_polynomial_condition_1) (n : ℕ) :
    ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n →
      (∀ s ∈ recursive_coefficients n g, PowerSeries.coeff 0 s = 0 → s = 0) → power_series_degree_condition n g := by
  induction n with
  | zero =>
    intro g hg hd _
    refine ⟨Fin.elim0, ?_, fun i => i.elim0, fun i => i.elim0⟩
    rw [eq_one_of_monic_natDegree_zero hg hd, Finset.univ_eq_empty, Finset.prod_empty]
  | succ n ih => exact fun g hg hd hs => recursive_coefficients_induction_step hS hC ih hg hd hs

end polynomial_abs_value_bound_1

theorem polynomial_abs_value_bound_holds : polynomial_abs_value_bound_1 := fun hS hC _ _ _ _ n g hg hd hs =>
  polynomial_abs_value_bound_1.recursive_coefficients_criterion hS hC n g hg hd hs

end w_arith.One

end

end

section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.bounded_directional_polynomial_tests
open Polynomial w_arith.One

section Defs
variable {L : Type} [Field L] [CharZero L]

def local_power_series_bound (w : AbsoluteValue L ℝ) (n : ℕ) (g : (PowerSeries L)[X]) : Prop :=
  ∀ s ∈ recursive_coefficients n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (witt_coordinate s) ≤ 1

def power_series_polynomial_bound (w : AbsoluteValue L ℝ) (q : ℕ) (ρ : L) (n : ℕ)
    (g : (PowerSeries L)[X]) : Prop :=
  ∀ s ∈ recursive_coefficients n g, s ≠ 0 → ∃ e : ℤ, w (PowerSeries.coeff 0 s) = (q : ℝ) ^ (-e) ∧
      w (witt_coordinate s - ρ * e) < 1

def absolute_value_bound_2 (w : AbsoluteValue L ℝ) (n : ℕ) (B : ℝ) : Prop :=
  ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n → local_power_series_bound w n g →
    ∀ x, g.eval x = 0 → x ≠ 0 → w (witt_coordinate x) ≤ B

def absolute_value_power_condition (w : AbsoluteValue L ℝ) (q : ℕ) (ρ : L) (n : ℕ) : Prop :=
  ∀ g : (PowerSeries L)[X], g.Monic → g.natDegree = n → local_power_series_bound w n g →
      power_series_polynomial_bound w q ρ n g →
    ∀ x, g.eval x = 0 → x ≠ 0 → ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 x) =
        (q : ℝ) ^ (-(e : ℝ)) ∧
      w (witt_coordinate x - ρ * e) < 1

end Defs

def polynomial_norm_condition_2 : Prop := ∀ (L : Type) [Field L] (g : (PowerSeries L)[X]) (a y : PowerSeries L),
  g.eval (a + y) = 0 → PowerSeries.coeff 0 y ≠ 0 →
  (∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) = 0 → (hasseDeriv k g).eval a = 0) →
  (∑ k ∈ Finset.range (g.natDegree + 1),
      PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k = 0) ∧
    (∑ k ∈ Finset.range (g.natDegree + 1),
        (k : L) * (PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k)) *
            witt_coordinate y +
      ∑ k ∈ Finset.range (g.natDegree + 1),
        PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k * witt_coordinate
            ((hasseDeriv k g).eval a) = 0

def absolute_polynomial_estimate : Prop := ∀ (L : Type) [Field L] (P : (PowerSeries L)[X]) (y : PowerSeries L),
    P.Monic →
  (∀ k, PowerSeries.coeff 0 (P.coeff k) = 0 → P.coeff k = 0) → P.eval y = 0 → y ≠ 0 →
      PowerSeries.coeff 0 y ≠ 0

def polynomial_absolute_value_condition_4 : Prop := ∀ (L : Type) [Field L] (w : AbsoluteValue L ℝ) (g : L[X]) (x a : L),
  g.eval x = 0 → a ≠ x → (∀ b, (derivative g).eval b = 0 → w (x - a) ≤ w (x - b)) →
  (g.comp (C a + C (x - a) * X)).eval 1 = 0 ∧
    (derivative (g.comp (C a + C (x - a) * X))).eval 1 = (x - a) * (derivative g).eval x ∧
    (derivative g).eval x ≠ 0 ∧ (∀ b, (derivative (g.comp (C a + C (x - a) * X))).eval b = 0 → 1 ≤
        w (b - 1)) ∧
    ∀ k, (g.comp (C a + C (x - a) * X)).coeff k = (hasseDeriv k g).eval a * (x - a) ^ k

def absolute_value_polynomial_condition_3 : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (w : AbsoluteValue L ℝ) (n : ℕ)
  (g : (PowerSeries L)[X]) (x : PowerSeries L), g.Monic → g.natDegree = n + 1 →
  (∀ s ∈ recursive_coefficients (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0) → g.eval x = 0 →
  ∃ a : PowerSeries L, (a = 0 ∨ (indexed_polynomial_transform_1 n g).eval a = 0) ∧
    (x - a = 0 ∨ PowerSeries.coeff 0 (x - a) ≠ 0) ∧
    w (PowerSeries.coeff 0 (x - a)) ≤ w (PowerSeries.coeff 0 x) ∧
    (∀ b, (derivative (g.map PowerSeries.constantCoeff)).eval b = 0 →
      w (PowerSeries.coeff 0 (x - a)) ≤ w (PowerSeries.coeff 0 x - b)) ∧
    (∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) = 0 → (hasseDeriv k g).eval a = 0) ∧
    (a ≠ 0 → ∀ k ≤ n, (polynomial_transform n k g).eval ((hasseDeriv k g).eval a) = 0)

def inv_factorial_bound_mono : Prop := ∀ (L : Type) [Field L] [CharZero L] (w : AbsoluteValue L ℝ)
    (m d : ℕ), m ≤ d →
  max 1 (w (m.factorial : L))⁻¹ ≤ max 1 (w (d.factorial : L))⁻¹

def absolute_polynomial_condition : Prop := ∀ (L : Type) [Field L] (w : AbsoluteValue L ℝ) (q N : ℕ) (c : ℕ → L)
    (e : ℕ → ℚ) (y : L),
  q.Prime → N < q → IsNonarchimedean w → y ≠ 0 → c N ≠ 0 → ∑ k ∈ Finset.range (N + 1),
      c k * y ^ k = 0 →
  (∀ k ≤ N, c k ≠ 0 → ¬ q ∣ (e k).den ∧ w (c k) = (q : ℝ) ^ (-(e k : ℝ))) →
  ∃ f : ℚ, ¬ q ∣ f.den ∧ w y = (q : ℝ) ^ (-(f : ℝ))

def zero_case_polynomial_absolute_value_condition : Prop := ∀ (L : Type) [Field L] [CharZero L] (w : AbsoluteValue L ℝ) (q N : ℕ)
    (ρ j : L) (z automorphy_factor_norm_bounds : ℕ → L)
  (e : ℕ → ℚ) (f : ℚ), q.Prime → IsNonarchimedean w → w (q : L) = (q : ℝ)⁻¹ → w ρ ≤ 1 →
      ¬ q ∣ f.den →
  ∑ i ∈ Finset.range (N + 1), z i = 0 → ∑ i ∈ Finset.range (N + 1), (i : L) * z i ≠ 0 →
  (∀ k ≤ N, w (z k) ≤ w (∑ i ∈ Finset.range (N + 1), (i : L) * z i)) →
  (∀ k ≤ N, z k ≠ 0 → ¬ q ∣ (e k).den ∧ w (z k) = (q : ℝ) ^ (-((e k + k * f : ℚ) : ℝ)) ∧
    w (automorphy_factor_norm_bounds k - ρ * (e k : L)) < 1) →
  (∑ i ∈ Finset.range (N + 1), (i : L) * z i) * j + ∑ i ∈ Finset.range (N + 1), z i * automorphy_factor_norm_bounds i = 0 →
  w (j - ρ * (f : L)) < 1

def absolute_polynomial_growth_condition : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ)
    (d n : ℕ),
  n + 1 ≤ d → absolute_value_bound_2 w n ((4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ n) →
    absolute_value_bound_2 w (n + 1) ((4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ (n + 1))

def absolute_polynomial_lift_condition : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ)
    (d n : ℕ),
  n + 1 ≤ d → IsNonarchimedean w → w (d.factorial : L) = 1 → absolute_value_bound_2 w n 1 →
      absolute_value_bound_2 w (n + 1) 1

def absolute_polynomial_root_condition : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (w : AbsoluteValue L ℝ)
    (q n : ℕ) (ρ : L),
  q.Prime → n + 1 < q → IsNonarchimedean w → w (q : L) = (q : ℝ)⁻¹ → w ρ ≤ 1 →
    absolute_value_power_condition w q ρ n → absolute_value_power_condition w q ρ (n + 1)

def polynomial_abs_value_bound : Prop := absolute_value_polynomial_bound_3 → absolute_value_polynomial_condition_1 → absolute_polynomial_estimate → absolute_value_polynomial_condition_3
def univariate_abs_bound : Prop := coefficient_absolute_value_bound → absolute_polynomial_estimate → polynomial_norm_condition_2 → polynomial_absolute_value_condition_4 → absolute_value_polynomial_condition_3 →
    inv_factorial_bound_mono → absolute_polynomial_growth_condition
def polynomial_absolute_value_bound_3 : Prop := coefficient_absolute_value_bound → absolute_polynomial_estimate → polynomial_norm_condition_2 → polynomial_absolute_value_condition_4 → absolute_value_polynomial_condition_3 →
    absolute_polynomial_lift_condition
def absolute_polynomial_root_criterion : Prop :=
  coefficient_absolute_value_bound → absolute_polynomial_estimate → polynomial_norm_condition_2 → polynomial_absolute_value_condition_4 → absolute_value_polynomial_condition_3 → absolute_polynomial_condition → zero_case_polynomial_absolute_value_condition →
      absolute_polynomial_root_condition

section PoleBoundData
variable {L : Type} [Field L] [CharZero L]

private theorem absolute_value_condition_zero (w : AbsoluteValue L ℝ) (B : ℝ) : absolute_value_bound_2 w 0 B := by
  intro g hg hd _ x hx _
  rw [Polynomial.eq_one_of_monic_natDegree_zero hg hd, eval_one] at hx
  exact absurd hx one_ne_zero

private theorem power_series_bound_zero (w : AbsoluteValue L ℝ) (q : ℕ) (ρ : L) :
    absolute_value_power_condition w q ρ 0 := by
  intro g hg hd _ _ x hx _
  rw [Polynomial.eq_one_of_monic_natDegree_zero hg hd, eval_one] at hx
  exact absurd hx one_ne_zero

end PoleBoundData

theorem absolute_value_of_polynomial_bounds (h₁ : polynomial_norm_condition_2) (h₂ : absolute_polynomial_estimate) (h₃ : polynomial_absolute_value_condition_4)
    (h₄ : polynomial_abs_value_bound)
    (h₅ : inv_factorial_bound_mono) (h₆ : absolute_polynomial_condition) (h₇ : zero_case_polynomial_absolute_value_condition) (h₈ : univariate_abs_bound) (h₉ : polynomial_absolute_value_bound_3)
    (h₁₀ : absolute_polynomial_root_criterion) :
    absolute_value_condition_74 := by
  intro hC hS hB
  have cp := h₄ hS hC h₂
  have bs := h₈ hB h₂ h₁ h₃ cp h₅
  have residue_approximation_of_discrete_norm := h₉ hB h₂ h₁ h₃ cp
  have cs := h₁₀ hB h₂ h₁ h₃ cp h₆ h₇
  refine ⟨?_, ?_⟩
  · intro L _ _ _ w d n g x hn hg exists_weighted_homogeneous_monic_relation hx hx0 hsym
    have bound : ∀ m ≤ d, absolute_value_bound_2 w m
        ((4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ m) := by
      intro m
      induction m with
      | zero => intro _; exact absolute_value_condition_zero w _
      | succ m ih => intro hm; exact bs L w d m hm (ih (by omega))
    have symplectic_phase_eq : ∀ (q : ℕ) (ρ : L), q.Prime → d < q → IsNonarchimedean w → w (q : L) = (q : ℝ)⁻¹ →
        w ρ ≤ 1 →
        ∀ m ≤ d, absolute_value_power_condition w q ρ m := by
      intro q ρ hq hdi_100 hna hwq hρ m
      induction m with
      | zero => intro _; exact power_series_bound_zero w q ρ
      | succ m ih => intro hm; exact cs L w q m ρ hq (by omega) hna hwq hρ (ih (by omega))
    refine ⟨bound n hn g hg exists_weighted_homogeneous_monic_relation hsym x hx hx0, ?_⟩
    intro q ρ hq hdi_100 hna hwq hρ hcong
    exact symplectic_phase_eq q ρ hq hdi_100 hna hwq hρ n hn g hg exists_weighted_homogeneous_monic_relation hsym hcong x hx hx0
  · intro L _ _ _ w d n g x hn hg exists_weighted_homogeneous_monic_relation hx hna hd hsym
    have inertia_action_of_finite_order : ∀ m ≤ d, absolute_value_bound_2 w m 1 := by
      intro m
      induction m with
      | zero => intro _; exact absolute_value_condition_zero w _
      | succ m ih => intro hm; exact residue_approximation_of_discrete_norm L w d m hm hna hd (ih (by omega))
    by_cases hx0 : x = 0
    · subst hx0; simp [witt_coordinate]
    · exact inertia_action_of_finite_order n hn g hg exists_weighted_homogeneous_monic_relation hsym x hx hx0

end w_arith.Variants_1.PrimeFamilyCompatibility.bounded_directional_polynomial_tests

end

end

section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.bounded_directional_polynomial_tests
open Polynomial NumberField IsDedekindDomain w_arith.One w_arith.exists_symplectic_action_with_shift.Core w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1

def det_bound_of_column_bounds : Prop := ∀ (s : ℕ) (N : Matrix (Fin s) (Fin s) ℂ) (K : ℝ) (m : Fin s → ℝ), 0 ≤ K →
  (∀ a a', ‖N a a'‖ ≤ K * m a') → ‖N.det‖ ≤ s.factorial * K ^ s * ∏ a', m a'

end w_arith.Variants_1.PrimeFamilyCompatibility.bounded_directional_polynomial_tests

end

end
