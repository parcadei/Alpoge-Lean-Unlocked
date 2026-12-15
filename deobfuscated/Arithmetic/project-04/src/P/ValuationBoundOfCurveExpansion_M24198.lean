module
public import P.IntegralDifferentialBasis_M66931
import P.AbsoluteValueExtensionLaws_M08817
import P.EffectiveFormBoundMono_M83746
import P.Jump_M35996
import P.AlgOfSizeMono_M11521

@[expose] public section

noncomputable section
namespace w_arith.polynomial_submodule_integrality_condition
open AbcStatement_1 NumberField MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.SchemeSetting_1 w_arith.MonotoneChainCompleteness
open w_arith.NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition (alg_111 val_eq_hom_of_mem residue_congr_mul pair_bound_mono)

namespace valuation_integrality_condition_6

theorem factorial_bound_eq_one_of_le {F : Type} [Field F] [NumberField F] (w : Place_1 F) {a c : ℕ} (h : a ≤ c)
    (hc : w.bound (counting_profile_condition_factorial c) = 1) : w.bound (counting_profile_condition_factorial a) = 1 := by
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0, Nat.factorial_ne_zero] at hm
  have he : counting_profile_condition_factorial c = counting_profile_condition_factorial a * ⟨m, hm0⟩ := PNat.eq hm
  have hl := (absolute_value_extension_laws_1 F).2.1 w
  rw [he, (hl (counting_profile_condition_factorial a) ⟨m, hm0⟩).2.1] at hc
  have h1 := (hl (counting_profile_condition_factorial a) 1).1
  have h2 := (hl ⟨m, hm0⟩ 1).1
  exact le_antisymm (by nlinarith) h1

theorem valuation_bound_of_curve_expansion {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) {a : K} (ha : a ∈ z.A) (k : ℕ) :
    z.val (a ^ k) = z.val a ^ k := by
  rw [val_eq_hom_of_mem z ha, val_eq_hom_of_mem z (z.A.pow_mem ha k), ← map_pow]
  exact congrArg z.φ (Subtype.ext (by simp))

theorem abs_norm_mul_place_le_one {F : Type} [Field F] [NumberField F] (v : FinitePlace F) {x : F} (h : v x < 1) :
    (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) * v x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  have hN : (1 : NNReal) < (Ideal.absNorm v.maximalIdeal.asIdeal : NNReal) :=
    NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v.maximalIdeal
  have com_102 : v.maximalIdeal.valuation F x ≠ 0 := by simpa using hx
  have key : v x = (((Ideal.absNorm v.maximalIdeal.asIdeal : NNReal) ^ (WithZero.unzero com_102).toAdd : NNReal) : ℝ) := by
    rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ com_102]
  set k := (WithZero.unzero com_102).toAdd
  set N : NNReal := (Ideal.absNorm v.maximalIdeal.asIdeal : NNReal) with h_loc_22791
  have hN' : ((Ideal.absNorm v.maximalIdeal.asIdeal : ℕ) : ℝ) = (N : ℝ) := by simp [h_loc_22791]
  rw [key, hN']
  rw [key] at h
  have h' : N ^ k < 1 := by exact_mod_cast h
  have hk : k < 0 := by
    by_contra hk
    push_neg at hk
    exact absurd h' (not_lt.mpr (one_le_zpow₀ hN.le hk))
  have hle : N * N ^ k ≤ 1 := by
    rw [← zpow_one_add₀ (ne_of_gt (zero_lt_one.trans hN))]
    exact zpow_le_one_of_nonpos₀ hN.le (by omega)
  exact_mod_cast hle

theorem lifted_field_basis_mono_1 {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {u : Fin P.n → P.K} (h : g ≤ g')
    (hu : IntegralDifferentialBasis g P T u) : IntegralDifferentialBasis g' P T u :=
  ⟨fun l => alg_111 h (hu.1 l), hu.2⟩

theorem bounded_monomial_one_1 {σ : Type} {g : ℕ} {p : MvPolynomial σ ℤ} (m : σ →₀ ℕ) (hp : p = monomial m 1)
    (hd : p.totalDegree ≤ g) : Bounded_1 g p := by
  classical
  refine ⟨hd, ?_⟩
  rw [hp, support_monomial, if_neg one_ne_zero, Finset.sum_singleton, coeff_monomial, if_pos rfl]
  simpa using Nat.one_le_two_pow

end valuation_integrality_condition_6

open valuation_integrality_condition_6 in
theorem valuation_integrality : valuation_integrality_condition_6 := by
  intro G G' h_le_8207 hL h_loc_24376 h_loc_10601 g L P T e s t b u hQ _ hreg hu F _ _ z w hz hw hlo_166 hu1
  subst hQ
  have hG := h_le_8207.1
  have hP : height_index_condition g P T := hreg.1
  have hT : GeometricAuxiliaryHypotheses.admissible_multi_index P T := hreg.2.1
  have he : e ≤ g := hreg.2.2.2.1
  have ht : ∀ j, Alg_102 g (P.x ∘ T) (t j) := hreg.2.2.2.2.1
  have hb : Alg_102 g (P.x ∘ T) b := hreg.2.2.2.2.2.1
  have hn : P.n ≤ g := log_height_of_extension_laws.arity_le_of_height_index hP
  let E : FinitelyIndexedField := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := hP.2.1 }
  set g₂ := G^[6] g
  have height_linear_forms_le : ∀ i, i ≤ 6 → G^[i] g ≤ g₂ := fun i hi => hG.iterate_le_size_add_mul hi le_rfl
  have log_height_le_of_size_bound : ∀ i, i ≤ 6 → ∀ x, Alg_102 (G^[i] g) (P.x ∘ T) x → Alg_102 g₂ E.y x :=
    fun i hi x hx => alg_111 (height_linear_forms_le i hi) hx
  have h_le_6096 : G g₂ ≤ G' g := h_le_8207.le (i := 7) (Function.iterate_succ_apply' G 6 g).ge (by norm_num)
  have hA : ∀ i, i ≤ 6 → ∀ x, Alg_102 (G^[i] g) (P.x ∘ T) x → x ∈ z.A :=
    fun i hi x hx => hz x (alg_111 (h_le_8207.le (i := i) le_rfl (by omega)) hx)
  have blo_104 : Alg_102 (G^[3] g) (P.x ∘ T) (P.der_117 u) :=
    (log_height_of_extension_laws.prime_power_window_algebraic_bound hG hL hP hT hb hu.1).1
  have hc : Alg_102 (G^[4] g) (P.x ∘ T) (b * P.der_117 u ^ e) := by
    have hw' : ∀ l, Alg_102 (G^[3] g) E.y (![b, P.der_117 u] l) := by
      intro l
      fin_cases l
      · exact alg_111 (hG.le_iterate_of_growth 3 g) hb
      · exact blo_104
    have h_monic_17 : (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) =
        monomial (Finsupp.single 0 1 + Finsupp.single 1 e) 1 := by
      rw [X_pow_eq_monomial, X, monomial_mul, one_mul]
    have hq : aeval ![b, P.der_117 u] (1 : MvPolynomial (Fin 2) ℤ) * (b * P.der_117 u ^ e) =
        aeval ![b, P.der_117 u] (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) := by
      simp
    rw [Function.iterate_succ_apply']
    refine (hL.2.1 E (G^[3] g) (Fin 2)).1 _ _ hw' ⟨X 0 * X 1 ^ e, 1, bounded_monomial_one_1 _ h_monic_17 ?_,
      bounded_monomial_one_1 0 (by rw [← C_1, C_apply]) (by simp), by simp, hq⟩
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, totalDegree_X_pow]
    have := hG.add_le_iterate_succ_of_le_iterate_2 3 g
    omega
  obtain ⟨O, h_arg_7963, hO⟩ := h_loc_24376 E g₂ F z w (show Fintype.card (Fin P.n) ≤ g₂ by simpa using hn.trans (height_linear_forms_le 0 (by norm_num)))
    (fun f hf => hz f (alg_111 h_le_6096 hf)) (factorial_bound_eq_one_of_le _ h_le_6096 hw)
  have hunit : ∀ x, Alg_102 g₂ E.y x → w (z.val x) = 1 → O.valuation x = 1 := by
    intro x hx h1
    obtain ⟨hm, hl⟩ := hO x hx
    exact le_antisymm ((O.valuation_le_one_iff x).mpr (hm.mpr h1.le)) (not_lt.mp fun h => (hl.mp h).ne h1)
  have h_loc_11524 : ∀ x, Alg_102 g₂ E.y x → O.valuation x = 1 → w (z.val x) = 1 := by
    intro x hx h1
    obtain ⟨hm, hl⟩ := hO x hx
    exact le_antisymm (hm.mp ((O.valuation_le_one_iff x).mp h1.le)) (not_lt.mp fun h => (hl.mpr h).ne h1)
  have h_loc_20009 : rationals_and_tuple_mem_valuation_subring O t := ⟨h_arg_7963, fun j => (hO (t j) (log_height_le_of_size_bound 0 (by norm_num) _ (ht j))).1.mpr (hlo_166 j)⟩
  rcases h_loc_10601 g P T e s t b O u hreg h_loc_20009 hu fun l => hunit _ (log_height_le_of_size_bound 0 (by norm_num) _ (hu.1 l)) (hu1 l) with
    h_loc_15676 | ⟨u', hu', h_loc_6528, hlt⟩
  ·
    refine ⟨u, lifted_field_basis_mono_1 (h_le_8207.le (i := 0) le_rfl (by norm_num)) hu, hu1, Or.inl ?_⟩
    have h1 : 1 ≤ w (z.val (b * P.der_117 u ^ e)) :=
      not_lt.mp fun h => not_lt.mpr h_loc_15676 ((hO _ (log_height_le_of_size_bound 4 (by norm_num) _ hc)).2.mpr h)
    have h_loc_5200 := hA 0 (by norm_num) b hb
    have hme_112 := hA 3 (by norm_num) _ blo_104
    rwa [residue_congr_mul z h_loc_5200 (z.A.pow_mem hme_112 e), valuation_bound_of_curve_expansion z hme_112, map_mul, map_pow] at h1
  ·
    have hJ' : Alg_102 (G^[4] g) (P.x ∘ T) (P.der_117 u') :=
      (log_height_of_extension_laws.prime_power_window_algebraic_bound hG hL (pair_bound_mono (hG.le_iterate_of_growth 1 g) hP) hT
        (alg_111 (hG.le_iterate_of_growth 1 g) hb) hu'.1).1
    have h_ne_zero_1191 : P.der_117 u' ≠ 0 := hu'.2
    set q := P.der_117 u / P.der_117 u' with hq
    have h_loc_22325 : Alg_102 (G^[6] g) (P.x ∘ T) q := by
      have hinv : Alg_102 (G^[5] g) E.y (P.der_117 u')⁻¹ := by
        rw [Function.iterate_succ_apply']
        exact (hL.1 E (G^[4] g) _ _ hJ' hJ').2.2.2.1
      have h_le_6234 : Alg_102 (G^[5] g) E.y (P.der_117 u) := alg_111 (hG.iterate_le_size_add_mul (by norm_num) le_rfl) blo_104
      rw [hq, div_eq_mul_inv, Function.iterate_succ_apply']
      exact (hL.1 E (G^[5] g) _ _ h_le_6234 hinv).2.1
    have h_le_85 : O.valuation q < 1 := by
      by_contra h
      push_neg at h
      have h2 : O.valuation (P.der_117 u') ≤ O.valuation q * O.valuation (P.der_117 u') :=
        le_mul_of_one_le_left' h
      rw [← map_mul, hq, div_mul_cancel₀ _ h_ne_zero_1191] at h2
      exact not_lt.mpr h2 hlt
    have hwq : w (z.val q) < 1 := ((hO q (log_height_le_of_size_bound 6 le_rfl _ h_loc_22325)).2).mp h_le_85
    have com_102 : z.val (P.der_117 u) = z.val q * z.val (P.der_117 u') := by
      rw [← residue_congr_mul z (hA 6 le_rfl _ h_loc_22325) (hA 4 (by norm_num) _ hJ'), hq, div_mul_cancel₀ _ h_ne_zero_1191]
    refine ⟨u', lifted_field_basis_mono_1 (h_le_8207.le (i := 1) le_rfl (by norm_num)) hu',
      fun l => h_loc_11524 _ (log_height_le_of_size_bound 1 (by norm_num) _ (hu'.1 l)) (h_loc_6528 l), Or.inr ?_⟩
    have hN := abs_norm_mul_place_le_one w hwq
    have hpos : (0 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
      have := NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
      exact_mod_cast Nat.zero_lt_one.trans this
    rw [show Place_1.log_residue_norm (Sum.inr w : Place_1 F) = Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) from rfl,
      Nat.cast_one, one_mul, Real.exp_log hpos, com_102, map_mul, ← mul_assoc]
    exact mul_le_of_le_one_left (apply_nonneg w _) hN

end w_arith.polynomial_submodule_integrality_condition
