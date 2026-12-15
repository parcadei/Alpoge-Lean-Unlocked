module
public import P.LevelLeOfParameterSubset_M89751
public import P.IsIntegralOfMemSubalgebra_M36751
public import P.BombieriLangHeightConjectureHolds_M88644

@[expose] public section

noncomputable section
namespace w_arith.LogarithmicHeights_1
open AbcStatement_1 MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.NumberFieldProjectiveHeights.lifted_basis_number_field_valuation_condition w_arith.log_derivative_unit_det_criterion.Algebraic_1
open Fintype (card)

namespace valuation_extension_reduction_1

variable {M γ : Type} [Field M] [CharZero M]

theorem aeval_option_eq_eval_left_1 (x : M) (y : γ → M) (H : MvPolynomial (Option γ) ℤ) :
    aeval (fun o : Option γ => o.elim x y) H = ((optionEquivLeft ℤ γ H).map (aeval y).toRingHom).eval x := by
  induction H using MvPolynomial.induction_on with
  | C r => simp [optionEquivLeft_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem int_aeval_injective_of_algebraic_independent {y : γ → M} (hy : AlgebraicIndependent ℚ y) :
    Function.Injective (aeval y : MvPolynomial γ ℤ →ₐ[ℤ] M) :=
  hy.restrictScalars (K := ℚ) (algebraMap ℤ ℚ).injective_int

theorem bounded_nat_smul {σ : Type} {g h c : ℕ} {F : MvPolynomial σ ℤ} (hF : Bounded_1 g F) (hc : c ≤ 2 ^ h) :
    Bounded_1 (h + g) (c • F) := by
  have hC : Bounded_1 h (C (c : ℤ) : MvPolynomial σ ℤ) :=
    (bombieri_lang_height_conjecture_holds_1 σ σ h h 0 0).2.2.2.1 c (by simpa using hc)
  have e : c • F = C (c : ℤ) * F := by rw [map_natCast, nsmul_eq_mul]
  rw [e]
  exact (bombieri_lang_height_conjecture_holds_1 σ σ h g (C (c : ℤ)) F).2.2.2.2.2.2.1 hC hF

theorem bounded_iterated_derivative_coeff {g : ℕ} {Q : Polynomial (MvPolynomial γ ℤ)} (hQ : height_polynomial_bound g Q)
    (j n : ℕ) : Bounded_1 (g * g + g) ((Polynomial.derivative^[j] Q).coeff n) := by
  rw [Polynomial.coeff_iterate_derivative]
  by_cases h0 : Q.coeff (n + j) = 0
  · rw [h0, smul_zero]
    exact (bombieri_lang_height_conjecture_holds_1 γ γ _ 0 0 0).2.1
  have hle : n + j ≤ g := (Polynomial.le_natDegree_of_ne_zero h0).trans hQ.1
  refine bounded_nat_smul (hQ.2 _) ?_
  calc (n + j).descFactorial j ≤ (n + j) ^ j := Nat.descFactorial_le_pow _ _
    _ ≤ (2 ^ g) ^ j := Nat.pow_le_pow_left (hle.trans Nat.lt_two_pow_self.le) j
    _ ≤ (2 ^ g) ^ g := Nat.pow_le_pow_right (Nat.two_pow_pos g) (by omega)
    _ = 2 ^ (g * g) := by rw [← pow_mul]

theorem exists_polynomial_bounded_derivatives {y : γ → M} (hy : AlgebraicIndependent ℚ y) {g : ℕ} {x : M} (hx : Alg_102 g y x) :
    ∃ P : Polynomial (MvPolynomial γ ℤ), P.natDegree ≤ g ∧
      (∀ j n, Bounded_1 (g * g + g) ((Polynomial.derivative^[j] P).coeff n)) ∧ aeval y P.leadingCoeff ≠ 0 ∧
        (P.map (aeval y).toRingHom).eval x = 0 ∧ (P.map (aeval y).toRingHom).derivative.eval x ≠ 0 := by
  classical
  obtain ⟨H, h_ne_zero_173, h_loc_24104, h_loc_17913⟩ := hx
  set Q := optionEquivLeft ℤ γ H with h_arg_4172
  have hQ : height_polynomial_bound g Q := (bombieri_lang_height_conjecture_holds_1 γ γ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 H h_loc_24104
  set f : MvPolynomial γ ℤ →+* M := (aeval y).toRingHom with h_arg_849
  have hf : Function.Injective f := int_aeval_injective_of_algebraic_independent hy
  have h_ne_zero_368 : Q ≠ 0 := fun h => h_ne_zero_173 ((optionEquivLeft ℤ γ).injective (h.trans (map_zero _).symm))
  set h_loc_11109 := Q.map f with h_arg_4252
  have h_ne_zero_1004 : h_loc_11109 ≠ 0 := by rw [Ne, h_arg_4252, Polynomial.map_eq_zero_iff hf]; exact h_ne_zero_368
  have h_loc_8377 : h_loc_11109.eval x = 0 := by rw [h_arg_4252, h_arg_849, ← aeval_option_eq_eval_left_1]; exact h_loc_17913
  have ex : ∃ j, (Polynomial.derivative^[j] h_loc_11109).eval x ≠ 0 := by
    refine ⟨h_loc_11109.natDegree, ?_⟩
    have exists_weighted_homogeneous_monic_relation : (Polynomial.derivative^[h_loc_11109.natDegree] h_loc_11109).natDegree ≤ 0 :=
      (Polynomial.natDegree_iterate_derivative h_loc_11109 h_loc_11109.natDegree).trans (by omega)
    rw [Polynomial.eq_C_of_natDegree_le_zero exists_weighted_homogeneous_monic_relation, Polynomial.eval_C, Polynomial.coeff_iterate_derivative,
      zero_add, Nat.descFactorial_self]
    exact smul_ne_zero (Nat.factorial_ne_zero _) (Polynomial.leadingCoeff_ne_zero.2 h_ne_zero_1004)
  have hm0 : Nat.find ex ≠ 0 := fun h => (h ▸ Nat.find_spec ex) h_loc_8377
  set k := Nat.find ex - 1
  have hk : (Polynomial.derivative^[k] h_loc_11109).eval x = 0 := not_not.1 (Nat.find_min ex (by omega))
  have val_151 : (Polynomial.derivative (Polynomial.derivative^[k] h_loc_11109)).eval x ≠ 0 := by
    rw [← Function.iterate_succ_apply' Polynomial.derivative k h_loc_11109]
    have hk' : k.succ = Nat.find ex := by omega
    rw [hk']
    exact Nat.find_spec ex
  have h_loc_542 : (Polynomial.derivative^[k] Q).map f = Polynomial.derivative^[k] h_loc_11109 :=
    (Polynomial.iterate_derivative_map Q f k).symm
  have hP0 : Polynomial.derivative^[k] Q ≠ 0 := by
    rintro h
    rw [h, Polynomial.map_zero] at h_loc_542
    rw [← h_loc_542, Polynomial.derivative_zero, Polynomial.eval_zero] at val_151
    exact val_151 rfl
  refine ⟨Polynomial.derivative^[k] Q, (Polynomial.natDegree_iterate_derivative Q k).trans (by have := hQ.1; omega),
    fun j n => ?_, ?_, by rw [h_loc_542]; exact hk, by rw [h_loc_542]; exact val_151⟩
  · rw [← Function.iterate_add_apply]
    exact bounded_iterated_derivative_coeff hQ _ n
  · have := hf.ne (Polynomial.leadingCoeff_ne_zero.2 hP0)
    rwa [map_zero] at this

theorem monic_map_mul_inv_leading_coeff {y : γ → M} {P : Polynomial (MvPolynomial γ ℤ)} (hl : aeval y P.leadingCoeff ≠ 0) :
    (P.map (aeval y).toRingHom * Polynomial.C (aeval y P.leadingCoeff)⁻¹).Monic := by
  have e : (P.map (aeval y).toRingHom).leadingCoeff = aeval y P.leadingCoeff :=
    Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hl
  rw [← e]
  exact Polynomial.monic_mul_leadingCoeff_inv fun h => hl (by rw [← e, h, Polynomial.leadingCoeff_zero])

theorem normalized_coeff_size_bound {y : γ → M} {s : ℕ} {P : Polynomial (MvPolynomial γ ℤ)} (hb : ∀ n, Bounded_1 s (P.coeff n))
    (hl : aeval y P.leadingCoeff ≠ 0) (n : ℕ) :
    Quo_100 s y ((P.map (aeval y).toRingHom * Polynomial.C (aeval y P.leadingCoeff)⁻¹).coeff n) := by
  refine ⟨P.coeff n, P.leadingCoeff, hb n, hb _, hl, ?_⟩
  rw [Polynomial.coeff_mul_C, Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  field_simp

theorem is_algebraic_adjoin_of_alg_of_size {y : γ → M} (hy : AlgebraicIndependent ℚ y) {g : ℕ} {x : M} (hx : Alg_102 g y x) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x := by
  obtain ⟨H, h_ne_zero_173, -, h_loc_17913⟩ := hx
  by_contra h
  have hind := (hy.option_iff_transcendental x).2 h
  have is_unit_of_matrix_base_change : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 :=
    hind (by rw [MvPolynomial.aeval_map_algebraMap, map_zero]; exact h_loc_17913)
  exact h_ne_zero_173 (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (is_unit_of_matrix_base_change.trans (map_zero _).symm))

theorem algebraic_aeval_over_adjoin {y : γ → M} {x : M} (hx : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x)
    (F : MvPolynomial (Option γ) ℤ) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) (aeval (fun o : Option γ => o.elim x y) F) := by
  induction F using MvPolynomial.induction_on with
  | C r =>
    simpa using isAlgebraic_algebraMap (A := M) (r : Algebra.adjoin ℚ (Set.range y))
  | add p q hp hq =>
    rw [map_add]
    exact hp.add hq
  | mul_X p o hp =>
    rw [map_mul]
    refine hp.mul ?_
    cases o with
    | none => simpa using hx
    | some i =>
      simpa using isAlgebraic_algebraMap (A := M)
        (⟨y i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin ℚ (Set.range y))

theorem auxiliary_index_card_le {a : ℕ} {G : ℕ → ℕ} (hT : SublatticeShiftAndTailConditions a G) (g : ℕ) : 2 * (g * g + g) + 2 ≤ G g := by
  refine le_trans ?_ ((Nat.pow_le_pow_left (by omega : g + 2 ≤ a + g + 2) 4).trans (hT.scaled_span_pow_mul_mem g))
  have h : (g + 2) ^ 4 = (g + 2) ^ 2 * (g + 2) ^ 2 := by ring
  have h2 : 2 ≤ (g + 2) ^ 2 := le_trans (by omega : 2 ≤ g + 2) (Nat.le_self_pow (by norm_num) _)
  have h3 : 2 * (g * g + g) + 2 ≤ (g + 2) ^ 2 * 2 := by
    rw [show (g + 2) ^ 2 = (g + 2) * (g + 2) by ring]
    nlinarith
  rw [h]
  exact h3.trans (Nat.mul_le_mul_left _ h2)

end valuation_extension_reduction_1

open valuation_extension_reduction_1 in
theorem valuation_extension_reduction : valuation_extension_reduction_1 := by
  intro h_loc_23654 global_valuation_condition_holds_1 a G G' exists_square_parameter_configuration M γ ι _ _ _ O n g t e ξ R hO ht hn he hR
  have hT := exists_square_parameter_configuration.1
  set y : γ → M := t ∘ e with h_arg_14383
  have hy : AlgebraicIndependent ℚ y := ht.1.comp e he
  have exists_bihomogeneous_coordinates := hT.field M n t ht hn
  have hγ : card γ ≤ a := (Fintype.card_le_of_injective e he).trans (by rw [Fintype.card_fin]; exact hn)
  have coef : ∀ D : Derivation ℚ M M, (∀ j, ∃ q : ℚ, D (ξ j) = q • ξ j) → ∀ {s : ℕ} {c : M}, s ≤ G' g → c ≠ 0 →
      Quo_100 s y c → (c ∈ R ∨ c⁻¹ ∈ R) ∧ IsIntegral R (D c / c) := by
    rintro D hD s c hs hc ⟨u, v, hu, wed_100, height_cons_one_le_sum, huv⟩
    have hu0 : aeval y u ≠ 0 := fun h => hc ((mul_eq_zero.1 (huv.trans h)).resolve_left height_cons_one_le_sum)
    have hq : Quo_100 (G' g) y c := ⟨u, v, effective_form_bound_mono hs hu, effective_form_bound_mono hs wed_100, height_cons_one_le_sum, huv⟩
    have h_mem_1918 : Quo_100 (G' g) y c⁻¹ :=
      ⟨v, u, effective_form_bound_mono hs wed_100, effective_form_bound_mono hs hu, hu0, by rw [← huv, mul_assoc, mul_inv_cancel₀ hc, mul_one]⟩
    refine ⟨?_, (hR.2.2.2 D hD).2 c hq⟩
    rcases O.mem_or_inv_mem c with h | h
    · exact Or.inl (hR.2.2.1 c hq h)
    · exact Or.inr (hR.2.2.1 c⁻¹ h_mem_1918 h)
  have exh_100 : ∀ D : Derivation ℚ M M, (∀ j, ∃ q : ℚ, D (ξ j) = q • ξ j) → ∀ x : M, Alg_102 g y x →
      IsIntegral R (D x / x) := by
    intro D hD x hx
    by_cases hx0 : x = 0
    · rw [hx0, div_zero]
      exact isIntegral_zero
    obtain ⟨P, hPdeg, hPb, hPl, hPx, h_loc_13041⟩ := exists_polynomial_bounded_derivatives hy hx
    set p := P.map (aeval y).toRingHom * Polynomial.C (aeval y P.leadingCoeff)⁻¹ with h_arg_135
    have projection_intertwines_matrix : p.Monic := monic_map_mul_inv_leading_coeff hPl
    have hpx : p.eval x = 0 := by rw [h_arg_135, Polynomial.eval_mul, hPx, zero_mul]
    have hpd : p.derivative.eval x = (P.map (aeval y).toRingHom).derivative.eval x * (aeval y P.leadingCoeff)⁻¹ := by
      rw [h_arg_135, Polynomial.derivative_mul, Polynomial.derivative_C, mul_zero, add_zero, Polynomial.eval_mul,
        Polynomial.eval_C]
    have hd : p.derivative.eval x ≠ 0 := by
      rw [hpd]
      exact mul_ne_zero h_loc_13041 (inv_ne_zero hPl)
    set A : MvPolynomial (Option γ) ℤ := rename some P.leadingCoeff with h_arg_13123
    set B : MvPolynomial (Option γ) ℤ := X none * (optionEquivLeft ℤ γ).symm (Polynomial.derivative P) with h_arg_8588
    have h_loc_2200 : aeval (fun o : Option γ => o.elim x y) A = aeval y P.leadingCoeff := by
      rw [h_arg_13123, aeval_rename]
      rfl
    have h_mem_1474 : aeval (fun o : Option γ => o.elim x y) B = x * (P.map (aeval y).toRingHom).derivative.eval x := by
      rw [h_arg_8588, map_mul, aeval_X, aeval_option_eq_eval_left_1, AlgEquiv.apply_symm_apply, ← Polynomial.derivative_map]
      rfl
    have hB0 : aeval (fun o : Option γ => o.elim x y) B ≠ 0 := by
      rw [h_mem_1474]
      exact mul_ne_zero hx0 h_loc_13041
    have hBA : aeval (fun o : Option γ => o.elim x y) B * (x * p.derivative.eval x)⁻¹ =
        aeval (fun o : Option γ => o.elim x y) A := by
      rw [h_mem_1474, h_loc_2200, hpd]
      field_simp
    have hsA : Bounded_1 (g * g + g) A :=
      (bombieri_lang_height_conjecture_holds_1 γ (Option γ) (g * g + g) 0 P.leadingCoeff 0).2.2.2.2.2.2.2.2.2.1 (hPb 0 P.natDegree) some
    have hsB : Bounded_1 (2 * (g * g + g) + 2) B := by
      have hB' : Bounded_1 (2 * (g * g + g) + 1) ((optionEquivLeft ℤ γ).symm (Polynomial.derivative P)) := by
        refine (bombieri_lang_height_conjecture_holds_1 γ γ (g * g + g) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ ?_
        rw [AlgEquiv.apply_symm_apply]
        exact ⟨(Polynomial.natDegree_derivative_le P).trans ((Nat.sub_le _ _).trans (hPdeg.trans (Nat.le_add_left _ _))),
          fun k => hPb 1 k⟩
      have hX1 : Bounded_1 1 (X none : MvPolynomial (Option γ) ℤ) := (bombieri_lang_height_conjecture_holds_1 (Option γ) (Option γ) 1 1 0 0).2.2.1 none
      have := (bombieri_lang_height_conjecture_holds_1 (Option γ) (Option γ) 1 (2 * (g * g + g) + 1) (X none) _).2.2.2.2.2.2.1 hX1 hB'
      rwa [show 1 + (2 * (g * g + g) + 1) = 2 * (g * g + g) + 2 by ring] at this
    have log_height_le_of_size_bound := auxiliary_index_card_le hT g
    have hquot : Quo_100 (G g) (fun o : Option γ => o.elim x y) (x * p.derivative.eval x)⁻¹ :=
      ⟨A, B, effective_form_bound_mono (by linarith) hsA, effective_form_bound_mono log_height_le_of_size_bound hsB, hB0, hBA⟩
    have hxt : Alg_102 g t x := by
      obtain ⟨H, h_ne_zero_173, h_loc_24104, h_loc_17913⟩ := hx
      refine ⟨rename (Option.map e) H, fun h => h_ne_zero_173 (rename_injective _ (Option.map_injective he)
        (h.trans (map_zero _).symm)), (bombieri_lang_height_conjecture_holds_1 (Option γ) (Option (Fin n)) g 0 H 0).2.2.2.2.2.2.2.2.2.1 h_loc_24104 _, ?_⟩
      have hcomp : (fun o : Option (Fin n) => o.elim x t) ∘ Option.map e = fun o : Option γ => o.elim x y := by
        funext o
        cases o <;> rfl
      rw [aeval_rename, hcomp]
      exact h_loc_17913
    have am := hT.alg_size_arithmetic ⟨M, Fin n, t, ht.1⟩ g x x hxt hxt
    have hwt : ∀ l, Alg_102 (G g) t ((fun o : Option γ => o.elim x y) l) := by
      rintro (_ | i)
      · exact alg_111 (hT.le_iterate_of_growth 1 g) hxt
      · exact am.2.2.2.2.1 (e i)
    have hcard : card (Option γ) ≤ (a + 2) ^ 2 := by
      rw [Fintype.card_option]
      nlinarith
    have h_loc_847 := exists_bihomogeneous_coordinates.quot (G g) (Option γ) _ _ hcard hwt hquot
    have halg : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) (x * p.derivative.eval x)⁻¹ := by
      have hxa := is_algebraic_adjoin_of_alg_of_size hy hx
      have h_loc_4261 : (x * p.derivative.eval x)⁻¹ =
          aeval (fun o : Option γ => o.elim x y) A / aeval (fun o : Option γ => o.elim x y) B :=
        eq_div_of_mul_eq hB0 (by rw [mul_comm]; exact hBA)
      rw [h_loc_4261, div_eq_mul_inv]
      exact (algebraic_aeval_over_adjoin hxa A).mul (IsAlgebraic.inv_iff.2 (algebraic_aeval_over_adjoin hxa B))
    have h_loc_4736 := exists_bihomogeneous_coordinates.base (G (G g)) γ y _ hy (fun l => alg_111 (hT.le_iterate_of_growth 1 _) (hwt (some l))) h_loc_847 halg
    obtain ⟨Q, -, hQb, hQl, hQx, -⟩ := exists_polynomial_bounded_derivatives hy h_loc_4736
    set q := Q.map (aeval y).toRingHom * Polynomial.C (aeval y Q.leadingCoeff)⁻¹ with h_arg_8980
    have hqm : q.Monic := monic_map_mul_inv_leading_coeff hQl
    have h_loc_6467 : q.eval (x * p.derivative.eval x)⁻¹ = 0 := by rw [h_arg_8980, Polynomial.eval_mul, hQx, zero_mul]
    have hs1 : g * g + g ≤ G' g := by
      have h1 : G g ≤ G' g := exists_square_parameter_configuration.le (i := 1) (b := g) (b' := g) (by norm_num) le_rfl
      linarith
    have det_eq_weight_two_minor : G (G (G g)) * G (G (G g)) + G (G (G g)) ≤ G' g := by
      have h4 : G (G (G (G g))) ≤ G' g := exists_square_parameter_configuration.le (i := 4) (b := g) (b' := g) (by norm_num) le_rfl
      have := auxiliary_index_card_le hT (G (G (G g)))
      linarith
    refine monic_coeff_integrality D h_loc_23654 hR.1 (hR.2.2.2 D hD).1 projection_intertwines_matrix hqm ?_ hx0 hpx hd h_loc_6467
    rintro c (hc | hc) <;> obtain ⟨k, hk, rfl⟩ := Polynomial.mem_coeffs_iff.1 hc
    · exact coef D hD hs1 (Polynomial.mem_support_iff.1 hk) (normalized_coeff_size_bound (fun n => hPb 0 n) hPl k)
    · exact coef D hD det_eq_weight_two_minor (Polynomial.mem_support_iff.1 hk) (normalized_coeff_size_bound (fun n => hQb 0 n) hQl k)
  have hfin : {x | Alg_102 g y x ∧ x ∈ O}.Finite := (global_valuation_condition_holds_1 M γ g y hy).1.subset fun x hx => hx.1
  set T := hfin.toFinset
  have h_loc_11827 : ∀ x, x ∈ (T : Set M) ↔ Alg_102 g y x ∧ x ∈ O := fun x => by simp [T]
  let O' : Subalgebra ℚ M := { O.toSubring with algebraMap_mem' := hO }
  have hsup : R ⊔ Algebra.adjoin ℚ (T : Set M) = Algebra.adjoin ℚ ((R : Set M) ∪ T) := by
    rw [Algebra.adjoin_union, Algebra.adjoin_eq]
  refine ⟨R ⊔ Algebra.adjoin ℚ (T : Set M), hR.1.sup (Subalgebra.fg_adjoin_finset T), fun r hr => ?_,
    fun s hs h_loc_7349 => le_sup_right (a := R) (Algebra.subset_adjoin ((h_loc_11827 s).2 ⟨hs, h_loc_7349⟩)),
    fun D hD => ⟨fun r hr => ?_, fun s hs => is_integral_trans le_sup_left (exh_100 D hD s hs)⟩⟩
  · exact (sup_le (fun r hr => hR.2.1 r hr) (Algebra.adjoin_le fun z hz => ((h_loc_11827 z).1 hz).2) :
      R ⊔ Algebra.adjoin ℚ (T : Set M) ≤ O') hr
  · rw [hsup] at hr
    induction hr using Algebra.adjoin_induction with
    | mem r hr =>
      rcases hr with hr | hr
      · exact is_integral_trans le_sup_left ((hR.2.2.2 D hD).1 r hr)
      · obtain ⟨hrs, -⟩ := (h_loc_11827 r).1 hr
        by_cases h0 : r = 0
        · rw [h0, map_zero]
          exact isIntegral_zero
        rw [show D r = r * (D r / r) by field_simp]
        exact (is_integral_of_mem_subalgebra_3 (le_sup_right (a := R) (Algebra.subset_adjoin hr))).mul
          (is_integral_trans le_sup_left (exh_100 D hD r hrs))
    | algebraMap q =>
      rw [Derivation.map_algebraMap]
      exact isIntegral_zero
    | add u v _ _ hu wed_100 =>
      rw [map_add]
      exact hu.add wed_100
    | mul u v hu' hv' hu wed_100 =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      rw [← hsup] at hu' hv'
      exact ((is_integral_of_mem_subalgebra_3 hu').mul wed_100).add ((is_integral_of_mem_subalgebra_3 hv').mul hu)

end w_arith.LogarithmicHeights_1
