module
public import P.LevelLeOfParameterSubset_M89751
import P.JacobianEqLogDerivFirst_M90624

@[expose] public section

noncomputable section
namespace w_arith.LogarithmicHeights_1
open AbcStatement_1 NumberField MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.SchemeSetting_1 w_arith.MonotoneChainCompleteness w_arith.polynomial_submodule_integrality_condition
open w_arith.NumberFieldProjectiveHeights w_arith.NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition

namespace valuation_equivalence_condition_1

theorem place_norm_pow (hPL : AbsoluteValueExtensionLaws) {F : Type} [Field F] [NumberField F] (w : Place_1 F) (x : F) (e : ℕ) :
    w.norm (x ^ e) = w.norm x ^ e := by
  have hl := (hPL F).1 w
  induction e with
  | zero =>
    have h1 : w.norm 1 * w.norm 1 = w.norm 1 * 1 := by rw [← (hl 1 1).1, mul_one, mul_one]
    have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero (((hl 1 1).2.2.2.1).1 h)
    rw [pow_zero, pow_zero]
    exact mul_left_cancel₀ h0 h1
  | succ e ih => rw [pow_succ, pow_succ, (hl _ _).1, ih]

theorem val_mul_pow {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A)
    (e : ℕ) : z.val (b * a ^ e) = z.val b * z.val a ^ e := by
  rw [residue_congr_mul z hb (z.A.pow_mem ha e), val_eq_hom_of_mem z (z.A.pow_mem ha e), val_eq_hom_of_mem z ha]
  congr 1
  exact map_pow z.φ ⟨a, ha⟩ e

end valuation_equivalence_condition_1

open valuation_equivalence_condition_1 w_arith.polynomial_submodule_integrality_condition.valuation_bound_lift in
theorem valuation_equivalence_condition : LogarithmicHeights_1.valuation_equivalence_condition_1 := by
  intro hPL a G G' hG h_le_8086 g s N E P T e r n t b h_mem_2065 h_loc_20689 hs F _ _ z w hz ht
  obtain ⟨-, h_loc_6143, he, h_arg_7538, h_arg_10928, -, -⟩ := id h_loc_20689
  have hT := hG.1
  have law := hT.field P.K P.n (P.x ∘ T) h_mem_2065.1 h_mem_2065.2.1
  have hgs : ∀ i ≤ 99, G^[i] g ≤ s := fun i hi => (hG.le hi le_rfl).trans hs
  have hL : ∀ u, IntegralDifferentialBasis (G g) P T u → Alg_102 (G^[5] g) (P.x ∘ T) (P.der_117 u) :=
    fun u hu => hT.derivation_basis_consequence h_mem_2065 h_loc_6143 hu.1
  have height_bound_prod : ∀ u i, IntegralDifferentialBasis (G g) P T u → Alg_102 (G^[6] g) (P.x ∘ T) (b i * P.der_117 u ^ e) := by
    intro u i hu
    have hw : ∀ l, Alg_102 (G^[5] g) (P.x ∘ T) (![b i, P.der_117 u] l) := by
      intro l
      fin_cases l
      · exact alg_111 (hT.le_iterate_of_growth 5 g) (h_arg_10928 i)
      · exact hL u hu
    have h_monic_17 : (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) = monomial (Finsupp.single 0 1 + Finsupp.single 1 e) 1 := by
      rw [X_pow_eq_monomial, X, monomial_mul, one_mul]
    have hq : aeval ![b i, P.der_117 u] (1 : MvPolynomial (Fin 2) ℤ) * (b i * P.der_117 u ^ e) =
        aeval ![b i, P.der_117 u] (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) := by
      simp
    have hcard : Fintype.card (Fin 2) ≤ (a + 2) ^ 2 := by
      rw [Fintype.card_fin]
      exact le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ a + 2) 2)
    rw [Function.iterate_succ_apply']
    refine law.quot (G^[5] g) (Fin 2) _ _ hcard hw ⟨X 0 * X 1 ^ e, 1, bounded_monomial_one_1 _ h_monic_17 ?_,
      bounded_monomial_one_1 0 (by rw [← C_1, C_apply]) (by simp), by simp, hq⟩
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, totalDegree_X_pow]
    have := hT.add_le_iterate_succ_of_le_iterate_2 5 g
    omega
  let A : Set P.K := Set.range t
  let B : Set P.K := {c | ∃ u i, IntegralDifferentialBasis (G g) P T u ∧ c = b i * P.der_117 u ^ e}
  have hAB : ∀ x ∈ A ∪ B, Alg_102 s (P.x ∘ T) x := by
    rintro x (⟨j, rfl⟩ | ⟨u, i, hu, rfl⟩)
    · exact alg_111 (hgs 0 (by norm_num)) (h_arg_7538 j)
    · exact alg_111 (hgs 6 (by norm_num)) (height_bound_prod u i hu)
  have com_102 : ∀ O : ValuationSubring P.K, rationals_and_tuple_mem_valuation_subring O (fun x : A => (x : P.K)) → ∃ c ∈ B, 1 ≤ O.valuation c := by
    intro O hO
    obtain ⟨u, i, hu, hle⟩ := h_le_8086 g P T e r n t b h_mem_2065 h_loc_20689 O ⟨hO.1, fun j => hO.2 ⟨t j, j, rfl⟩⟩
    exact ⟨_, ⟨u, i, hu, rfl⟩, hle⟩
  obtain ⟨c, ⟨u, i, hu, rfl⟩, hc⟩ := hz.transfer A B hAB com_102 w (by rintro x ⟨j, rfl⟩; exact ht j)
  have h_loc_5200 : b i ∈ z.A := hz.tangent_finrank_eq_trdeg_of_adjoin_eq_top _ (alg_111 (hgs 0 (by norm_num)) (h_arg_10928 i))
  have h_loc_14464 : P.der_117 u ∈ z.A := hz.tangent_finrank_eq_trdeg_of_adjoin_eq_top _ (alg_111 (hgs 5 (by norm_num)) (hL u hu))
  have hnorm := (hPL F).1 w
  rw [val_mul_pow z h_loc_14464 h_loc_5200, (hnorm _ _).1, place_norm_pow hPL w] at hc
  have h_loc_11483 : z.val (P.der_117 u) ≠ 0 := by
    intro h0
    have h_lt_1280 : G (G^[5] g) ≤ s := by
      rw [← Function.iterate_succ_apply' G 5 g]
      exact hgs 6 (by norm_num)
    have h1 := hT.specialization_bound_of_alg_size h_mem_2065.1.1 h_lt_1280 hz.tangent_finrank_eq_trdeg_of_adjoin_eq_top (hL u hu) hu.2
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have hne_101 : z.val (b i) ≠ 0 := by
    intro h0
    rw [h0, (hnorm 0 0).2.2.2.1.2 rfl, zero_mul, mul_zero] at hc
    exact absurd hc (by norm_num)
  exact ⟨u, i, ⟨fun l => alg_111 (hgs 1 (by norm_num)) (hu.1 l), hu.2⟩, hne_101, h_loc_11483, hc⟩

end w_arith.LogarithmicHeights_1
