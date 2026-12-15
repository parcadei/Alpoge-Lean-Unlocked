module
public import P.UltrafilterBoxFamily_M11172
public import P.AlgOfSizeMono_M50869
public import P.AevalMapIntCast_M48487
public import P.MapAevalInt_M53672
public import P.ExistsBoundedAvoidingVector_M89989
public import P.Jump_M35996
public import P.BombieriLangHeightConjectureHolds_M88644

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial w_arith.V.EffectiveForm_1

namespace has_absolute_value

theorem bounded_linear_form {ι : Type} [Fintype ι] {h : ℕ} (s : ι → ℤ) (hs : ∀ i, (s i).natAbs ≤ 2 ^ h) :
    Bounded_1 (h + 1 + Fintype.card ι) (∑ i, C (s i) * X i : MvPolynomial ι ℤ) := by
  classical
  have key : ∀ u : Finset ι, Bounded_1 (h + 1 + u.card) (∑ i ∈ u, C (s i) * X i : MvPolynomial ι ℤ) := by
    intro u
    induction u using Finset.cons_induction with
    | empty => simpa using (bombieri_lang_height_conjecture_holds_1 ι ι (h + 1) 0 0 0).2.1
    | cons a u ha ih =>
      rw [Finset.sum_cons, Finset.card_cons, ← add_assoc]
      have hC := (bombieri_lang_height_conjecture_holds_1 ι ι h 0 0 0).2.2.2.1 (s a) (hs a)
      have hX := (bombieri_lang_height_conjecture_holds_1 ι ι 0 0 0 0).2.2.1 a
      have h_loc_5629 := (bombieri_lang_height_conjecture_holds_1 ι ι h 1 (C (s a)) (X a)).2.2.2.2.2.2.1 hC hX
      have h_loc_2536 := (bombieri_lang_height_conjecture_holds_1 ι ι (h + 1) (h + 1 + u.card) (C (s a) * X a) 0).1 (by omega) h_loc_5629
      exact (bombieri_lang_height_conjecture_holds_1 ι ι (h + 1 + u.card) 0 (C (s a) * X a) (∑ i ∈ u, C (s i) * X i)).2.2.2.2.2.1 h_loc_2536 ih
  simpa using key Finset.univ

theorem algebraic_size_integer_linear_combination {G : ℕ → ℕ} (hR : Pol_100.is_adapted_family G) (E : FinitelyIndexedField) {ι : Type} [Fintype ι] {h : ℕ}
    (w : ι → E.K) (hw : ∀ i, Alg_102 h E.y (w i)) (s : ι → ℤ) (hs : ∀ i, (s i).natAbs ≤ 2 ^ h) :
    Alg_102 (G (h + 1 + Fintype.card ι)) E.y (∑ i, (s i : E.K) * w i) := by
  have h1 : Bounded_1 (h + 1 + Fintype.card ι) (1 : MvPolynomial ι ℤ) := by
    simpa using (bombieri_lang_height_conjecture_holds_1 ι ι (h + 1 + Fintype.card ι) 0 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
  refine (hR E (h + 1 + Fintype.card ι) ι).1 w _ (fun i => alg_111 (by omega) (hw i))
    ⟨∑ i, C (s i) * X i, 1, bounded_linear_form s hs, h1, by simp, by simp⟩

end has_absolute_value

open has_absolute_value in
theorem exists_absolute_value : has_absolute_value := by
  intro G G' blo_104 hT hN E g ι _ w hw L _ _ x hx
  classical
  have hG := blo_104.1
  have hL := hT.1
  have h_loc_22492 := hL.2.1
  have hlo_138 := hL.2.2.1
  let L' := AlgebraicClosure L
  letI : CharZero L' := charZero_of_injective_algebraMap (algebraMap L L').injective
  let x' : ι → L' := fun i => algebraMap L L' (x i)
  suffices hs : Specialises_1 w x' by
    intro f hf
    apply (algebraMap L L').injective
    rw [map_zero, map_aeval_int (algebraMap L L')]
    exact hs f hf
  have hx' : ∀ h : MvPolynomial ι ℤ, Bounded_1 (G' g) h → aeval w h = 0 → aeval x' h = 0 := fun h hb hw0 => by
    have := map_aeval_int (algebraMap L L') x h
    rw [hx h hb hw0, map_zero] at this
    exact this.symm
  obtain ⟨r, ℓ, hr, hℓ, hind, hint⟩ := exists_bounded_siegel_relations hG hL hN E g w hw
  set n := Fintype.card ι with hn
  set y : Fin r → E.K := fun k => ∑ i, (ℓ k i : E.K) * w i with hy
  set y' : Fin r → L' := fun k => ∑ i, (ℓ k i : L') * x' i with hy'
  have h_le_7478 : g ≤ G g := self_le_of_prime_power_window_1 hG g
  set h_loc_8179 := G (n * G^[4] g + g + 1 + n) with h_le_6899
  have hY : ∀ k, Alg_102 h_loc_8179 E.y (y k) := fun k =>
    algebraic_size_integer_linear_combination h_loc_22492 E w (fun i => alg_111 (Nat.le_add_left _ _) (hw.2.2 i)) (ℓ k)
      (fun i => (hℓ k i).trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)))
  have h_loc_6270 : ∀ (h : ℕ) (u : E.K), Alg_102 h E.y u → IsIntegral (Algebra.adjoin ℚ (Set.range y)) u →
      ∃ P : MvPolynomial (Option (Fin r)) ℤ, Bounded_1 ((G (h + h_loc_8179 + G g + 1) + 2) ^ (r + 3)) P ∧
        aeval (fun o : Option (Fin r) => o.elim u y) P = 0 ∧
        (∀ Q : MvPolynomial (Option (Fin r)) ℚ, aeval (fun o : Option (Fin r) => o.elim u y) Q = 0 →
          P.map (Int.castRingHom ℚ) ∣ Q) ∧
        ∃ s : Finset L', s.card ≤ G (h + h_loc_8179 + G g + 1) ∧
          ∀ α, aeval (fun o : Option (Fin r) => o.elim α y') P = 0 → α ∈ s := by
    intro h u hu hui
    have extended_function_family : E.Inv_100 (h + h_loc_8179 + G g + 1) (fun o : Option (Fin r) => o.elim u y) := by
      refine ⟨by have := hw.1; omega, by rw [Fintype.card_option, Fintype.card_fin]; omega, ?_⟩
      rintro (_ | k)
      · exact alg_111 (by omega) hu
      · exact alg_111 (by omega) (hY k)
    have h_linIndep_45 : ¬ AlgebraicIndependent ℚ (fun o : Option (Fin r) => o.elim u y) := fun hi =>
      (AlgebraicIndependent.option_iff.mp hi).2 hui.isAlgebraic
    obtain ⟨R, hlo_118, hRb, h_loc_7275⟩ := hlo_138 E _ _ _ extended_function_family h_linIndep_45
    obtain ⟨P, hPb, h_loc_14659, h_arg_4443, h_arg_12493⟩ := bounded_polynomial_specialization_4 y hind u hui hRb hlo_118 h_loc_7275
    obtain ⟨s, hs, hsr⟩ := h_arg_12493 L' y'
    exact ⟨P, hPb, h_loc_14659, h_arg_4443, s, hs, hsr⟩
  have h_loc_18213 : ∀ i, ∃ P : MvPolynomial (Option (Fin r)) ℤ, aeval (fun o : Option (Fin r) => o.elim (w i) y) P = 0 ∧
      ∃ s : Finset L', s.card ≤ G (g + h_loc_8179 + G g + 1) ∧
        ∀ α, aeval (fun o : Option (Fin r) => o.elim α y') P = 0 → α ∈ s := fun i => by
    obtain ⟨P, -, h_loc_14659, -, s, hs, hsr⟩ := h_loc_6270 g (w i) (hw.2.2 i) (hint i)
    exact ⟨P, h_loc_14659, s, hs, hsr⟩
  choose projections_preserve_neg_eigenspace hPc sc aev_102 h_arg_6207 using h_loc_18213
  set exists_symplectic_action_with_shift := G (g + h_loc_8179 + G g + 1) with hN1
  let Spec : (ι → L') → Prop := fun v => Specialises_1 (Sum.elim y w) (Sum.elim y' v)
  let S : Finset (ι → L') := (Fintype.piFinset sc).filter Spec
  have h_mem_1565 : ∀ v, Spec v → v ∈ S := fun v wed_100 => by
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => h_arg_6207 i (v i) ?_, wed_100⟩
    have h_loc_24996 : (Sum.elim y w ∘ fun o : Option (Fin r) => o.elim (Sum.inr i) Sum.inl) = fun o => o.elim (w i) y := by
      funext o
      cases o <;> rfl
    have h_loc_9861 : (Sum.elim y' v ∘ fun o : Option (Fin r) => o.elim (Sum.inr i) Sum.inl) = fun o => o.elim (v i) y' := by
      funext o
      cases o <;> rfl
    have h_loc_25116 := wed_100 (rename (fun o : Option (Fin r) => o.elim (Sum.inr i) Sum.inl) (projections_preserve_neg_eigenspace i))
      (by rw [aeval_rename, h_loc_24996]; exact hPc i)
    rw [aeval_rename, h_loc_9861] at h_loc_25116
    exact h_loc_25116
  have h_le_2444 : S.card ≤ exists_symplectic_action_with_shift ^ n :=
    (Finset.card_filter_le _ _).trans (by
      rw [Fintype.card_piFinset]
      exact (Finset.prod_le_pow_card _ _ _ fun i _ => aev_102 i).trans_eq (by rw [Finset.card_univ]))
  by_cases hxS : Spec x'
  · intro f hf
    have := hxS (rename Sum.inr f) (by rw [aeval_rename]; exact hf)
    rwa [aeval_rename] at this
  exfalso
  have eva_108 : ∀ d ∈ S.image (fun v => v - x'), d ≠ 0 := by
    intro d hd h0
    obtain ⟨v, wed_100, rfl⟩ := Finset.mem_image.mp hd
    apply hxS
    rw [← sub_eq_zero.mp h0]
    exact (Finset.mem_filter.mp wed_100).2
  obtain ⟨t, ht, htS⟩ := exists_bounded_avoiding_vector _ eva_108
  have denominator_mul_height_le_prod : ∀ i, ((t i : ℤ)).natAbs ≤ 2 ^ (n * exists_symplectic_action_with_shift) := fun i => by
    rw [Int.natAbs_natCast]
    calc t i ≤ (S.image fun v => v - x').card := ht i
      _ ≤ S.card := Finset.card_image_le
      _ ≤ exists_symplectic_action_with_shift ^ n := h_le_2444
      _ ≤ (2 ^ exists_symplectic_action_with_shift) ^ n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
      _ = 2 ^ (n * exists_symplectic_action_with_shift) := by rw [← pow_mul, mul_comm]
  set tendsto_padic_of_pow_dvd_sub : ι → ℤ := fun i => (t i : ℤ) with h_loc_7232
  set u : E.K := ∑ i, (tendsto_padic_of_pow_dvd_sub i : E.K) * w i with h_arg_6372
  have hu : Alg_102 (G (n * exists_symplectic_action_with_shift + g + 1 + n)) E.y u :=
    algebraic_size_integer_linear_combination h_loc_22492 E w (fun i => alg_111 (Nat.le_add_left _ _) (hw.2.2 i)) tendsto_padic_of_pow_dvd_sub
      (fun i => (denominator_mul_height_le_prod i).trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)))
  have hcast : ∀ z : ℤ, IsIntegral (Algebra.adjoin ℚ (Set.range y)) (z : E.K) := fun z => by
    simpa using (isIntegral_algebraMap (R := Algebra.adjoin ℚ (Set.range y)) (A := E.K) (x := (z : _)))
  have hui : IsIntegral (Algebra.adjoin ℚ (Set.range y)) u :=
    IsIntegral.sum _ fun i _ => (hcast (tendsto_padic_of_pow_dvd_sub i)).mul (hint i)
  obtain ⟨P, hPb, h_loc_14659, h_arg_4443, -⟩ := h_loc_6270 _ u hu hui
  let F : Option (Fin r) → MvPolynomial ι ℤ := fun o => o.elim (∑ i, C (tendsto_padic_of_pow_dvd_sub i) * X i) fun k => ∑ i, C (ℓ k i) * X i
  have hcomp : ∀ {A : Type} [CommRing A] (z : ι → A), aeval z (aeval F P) = aeval (fun o => aeval z (F o)) P :=
    fun z => by rw [← AlgHom.comp_apply, comp_aeval]
  have h_loc_4252 : (fun o => aeval w (F o)) = fun o : Option (Fin r) => o.elim u y := by
    funext o
    cases o <;> simp [F, u, y]
  have h_ne_zero_818 : (fun o => aeval x' (F o)) = fun o : Option (Fin r) => o.elim (∑ i, (tendsto_padic_of_pow_dvd_sub i : L') * x' i) y' := by
    funext o
    cases o <;> simp [F, y']
  have h_loc_9557 : aeval w (aeval F P) = 0 := by rw [hcomp, h_loc_4252]; exact h_loc_14659
  have h_loc_13043 : Bounded_1 (G' g) (aeval F P) := by
    have hF : ∀ o, Bounded_1 (n * exists_symplectic_action_with_shift + n * G^[4] g + g + 1 + n) (F o) := by
      rintro (_ | k)
      · refine (bombieri_lang_height_conjecture_holds_1 ι ι _ _ (F none) 0).1 ?_ (bounded_linear_form tendsto_padic_of_pow_dvd_sub denominator_mul_height_le_prod)
        rw [← hn]
        have := Nat.le_add_right (n * exists_symplectic_action_with_shift) (n * G^[4] g)
        omega
      · refine (bombieri_lang_height_conjecture_holds_1 ι ι _ _ (F (some k)) 0).1 ?_ (bounded_linear_form (ℓ k) (hℓ k))
        rw [← hn]
        have := Nat.le_add_left (n * G^[4] g) (n * exists_symplectic_action_with_shift)
        omega
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_loc_9456, -⟩ :=
      bombieri_lang_height_conjecture_holds_1 (Option (Fin r)) ι ((G (G (n * exists_symplectic_action_with_shift + g + 1 + n) + h_loc_8179 + G g + 1) + 2) ^ (r + 3))
        (n * exists_symplectic_action_with_shift + n * G^[4] g + g + 1 + n) P P
    refine (bombieri_lang_height_conjecture_holds_1 ι ι _ _ (aeval F P) 0).1 ?_ (h_loc_9456 hPb F hF)
    obtain ⟨hlt, -, -, hmono, nonvanishing_on_closed_ball_of_frequently, -, -, -, h_loc_21002, -, -⟩ := polynomial_presentation_property G hG
    have up : ∀ {a i j : ℕ}, a ≤ G^[i] g → i ≤ j → a ≤ G^[j] g := fun ha hij => ha.trans (hmono _ _ g g hij le_rfl)
    have A : ∀ i {a b : ℕ}, a ≤ G^[i] g → b ≤ G^[i] g → a + b ≤ G^[i + 1] g :=
      fun i a b ha hb => (nonvanishing_on_closed_ball_of_frequently i g a b ha hb).1
    have M : ∀ i {a b : ℕ}, a ≤ G^[i] g → b ≤ G^[i] g → a * b ≤ G^[i + 1] g :=
      fun i a b ha hb => (nonvanishing_on_closed_ball_of_frequently i g a b ha hb).2.1
    have TupleClosureAxioms : ∀ i {a b : ℕ}, a ≤ G^[i] g → b ≤ G^[i] g → a ^ b ≤ G^[i + 1] g :=
      fun i a b ha hb => (nonvanishing_on_closed_ball_of_frequently i g a b ha hb).2.2.1
    have linear_independent_and_pow_smul_mem_span : ∀ i {a : ℕ}, a ≤ G^[i] g → G a ≤ G^[i + 1] g := fun i a ha => (nonvanishing_on_closed_ball_of_frequently i g a a ha ha).2.2.2.2.2
    have integer_ring_criterion_of_saturation : 4 ≤ G^[1] g := by
      refine le_trans ?_ (hG.2 g)
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ (g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have algebraic_relation_of_cofinite_specializations : ∀ c ≤ 4, ∀ i, 1 ≤ i → c ≤ G^[i] g := fun c hc i hi => up (hc.trans integer_ring_criterion_of_saturation) hi
    have h_le_3731 : g ≤ G^[0] g := le_rfl
    have h_le_216 : n ≤ G^[0] g := hw.2.1
    have h_le_5296 : G g ≤ G^[1] g := le_rfl
    have h_le_7767 : r ≤ G^[1] g := hr
    have count_le_succ_height_mul_pi : n * G^[4] g ≤ G^[5] g := M 4 (up h_le_216 (by norm_num)) le_rfl
    have height_succ_le_pow_two : n * G^[4] g + g ≤ G^[6] g := A 5 count_le_succ_height_mul_pi (up h_le_3731 (by norm_num))
    have base_le_threshold : n * G^[4] g + g + 1 ≤ G^[7] g := A 6 height_succ_le_pow_two (algebraic_relation_of_cofinite_specializations 1 (by norm_num) 6 (by norm_num))
    have h_loc_10482 : n * G^[4] g + g + 1 + n ≤ G^[8] g := A 7 base_le_threshold (up h_le_216 (by norm_num))
    have prime_exponent : h_loc_8179 ≤ G^[9] g := linear_independent_and_pow_smul_mem_span 8 h_loc_10482
    have lie_normalizer_reduction_1 : g + h_loc_8179 ≤ G^[10] g := A 9 (up h_le_3731 (by norm_num)) prime_exponent
    have polynomial_matrix_data_5 : g + h_loc_8179 + G g ≤ G^[11] g := A 10 lie_normalizer_reduction_1 (up h_le_5296 (by norm_num))
    have lie_compatible_arithmetic_action : g + h_loc_8179 + G g + 1 ≤ G^[12] g := A 11 polynomial_matrix_data_5 (algebraic_relation_of_cofinite_specializations 1 (by norm_num) 11 (by norm_num))
    have h_le_6971 : exists_symplectic_action_with_shift ≤ G^[13] g := linear_independent_and_pow_smul_mem_span 12 lie_compatible_arithmetic_action
    have h_le_3310 : n * exists_symplectic_action_with_shift ≤ G^[14] g := M 13 (up h_le_216 (by norm_num)) h_le_6971
    have polynomial_continuity_condition_holds_1 : n * exists_symplectic_action_with_shift + g ≤ G^[15] g := A 14 h_le_3310 (up h_le_3731 (by norm_num))
    have h_le_2047 : n * exists_symplectic_action_with_shift + g + 1 ≤ G^[16] g := A 15 polynomial_continuity_condition_holds_1 (algebraic_relation_of_cofinite_specializations 1 (by norm_num) 15 (by norm_num))
    have h_le_6776 : n * exists_symplectic_action_with_shift + g + 1 + n ≤ G^[17] g := A 16 h_le_2047 (up h_le_216 (by norm_num))
    have h_loc_318 : G (n * exists_symplectic_action_with_shift + g + 1 + n) ≤ G^[18] g := linear_independent_and_pow_smul_mem_span 17 h_le_6776
    have h_le_3568 : G (n * exists_symplectic_action_with_shift + g + 1 + n) + h_loc_8179 ≤ G^[19] g := A 18 h_loc_318 (up prime_exponent (by norm_num))
    have h_le_3850 : G (n * exists_symplectic_action_with_shift + g + 1 + n) + h_loc_8179 + G g ≤ G^[20] g := A 19 h_le_3568 (up h_le_5296 (by norm_num))
    have h_le_2567 : G (n * exists_symplectic_action_with_shift + g + 1 + n) + h_loc_8179 + G g + 1 ≤ G^[21] g := A 20 h_le_3850 (algebraic_relation_of_cofinite_specializations 1 (by norm_num) 20 (by norm_num))
    have h_le_2466 : G (G (n * exists_symplectic_action_with_shift + g + 1 + n) + h_loc_8179 + G g + 1) ≤ G^[22] g := linear_independent_and_pow_smul_mem_span 21 h_le_2567
    have l23 : G (G (n * exists_symplectic_action_with_shift + g + 1 + n) + h_loc_8179 + G g + 1) + 2 ≤ G^[23] g :=
      A 22 h_le_2466 (algebraic_relation_of_cofinite_specializations 2 (by norm_num) 22 (by norm_num))
    have h_le_7508 : r + 3 ≤ G^[23] g := up (A 1 h_le_7767 (algebraic_relation_of_cofinite_specializations 3 (by norm_num) 1 le_rfl)) (by norm_num)
    have h_le_1915 : (G (G (n * exists_symplectic_action_with_shift + g + 1 + n) + h_loc_8179 + G g + 1) + 2) ^ (r + 3) ≤ G^[24] g := TupleClosureAxioms 23 l23 h_le_7508
    have h_le_3033 : n * exists_symplectic_action_with_shift + n * G^[4] g ≤ G^[15] g := A 14 h_le_3310 (up count_le_succ_height_mul_pi (by norm_num))
    have h_loc_3011 : n * exists_symplectic_action_with_shift + n * G^[4] g + g ≤ G^[16] g := A 15 h_le_3033 (up h_le_3731 (by norm_num))
    have h_le_3133 : n * exists_symplectic_action_with_shift + n * G^[4] g + g + 1 ≤ G^[17] g := A 16 h_loc_3011 (algebraic_relation_of_cofinite_specializations 1 (by norm_num) 16 (by norm_num))
    have h_le_8151 : n * exists_symplectic_action_with_shift + n * G^[4] g + g + 1 + n ≤ G^[18] g := A 17 h_le_3133 (up h_le_216 (by norm_num))
    have h_loc_12401 := M 24 h_le_1915 (up h_le_8151 (by norm_num))
    have h_loc_18666 := A 25 (up h_le_1915 (by norm_num)) h_loc_12401
    calc _ ≤ G^[26] g := h_loc_18666
      _ ≤ G^[99] g := hmono 26 99 g g (by norm_num) le_rfl
      _ ≤ jump_1 G g := by simpa using h_loc_21002 1 (by norm_num) g
      _ ≤ G' g := by simpa using blo_104.2 g
  have hhx := hx' _ h_loc_13043 h_loc_9557
  rw [← AlgHom.comp_apply, comp_aeval, h_ne_zero_818] at hhx
  obtain ⟨v, wed_100, hvt⟩ := integral_family_over_independent_generators y hind w hint tendsto_padic_of_pow_dvd_sub (P.map (Int.castRingHom ℚ))
    (by rw [aeval_map_int_cast_1]; exact h_loc_14659) h_arg_4443 y' _ (by
      rw [aeval_map_int_cast_1]
      have e : algebraMap ℤ L' = Int.castRingHom L' := RingHom.ext_int _ _
      rw [aeval_def, e] at hhx
      simpa only [aeval_def, algebraMap_int_eq] using hhx)
  refine htS (v - x') (Finset.mem_image_of_mem _ (h_mem_1565 v wed_100)) ?_
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
  simpa [tendsto_padic_of_pow_dvd_sub] using hvt

end Corollaries_1.LogCotangent_1
