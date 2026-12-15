import P.EtaleSolution_M04379
import P.BombieriLangHeightConjectureHolds_M10481
import P.HeightRingHom_M03507
import P.AbsIntCastLe_M28929

noncomputable section
namespace w_arith.RelativeForm_1
open MvPolynomial w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.EffectiveForm_1
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)
open AbcStatement_1 (ht)

namespace factorial_growth_transfer
variable {k γ ι : Type} [Field k]

theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ g') (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P P).1 hg hP

theorem degree_coeff_bound_variable {σ : Type} (i : σ) : Bounded_1 1 (X i : MvPolynomial σ ℤ) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ 0 0 0 0).2.2.1 i

theorem bounded_rename_of_le {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (f : σ → τ) :
    Bounded_1 g (rename f P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := bombieri_lang_height_conjecture_holds_1 σ τ g 0 P 0
  exact h hP f

theorem height_bound_option_equiv_left_1 {σ : Type} {g : ℕ} {R : MvPolynomial (Option σ) ℤ}
    (hR : Bounded_1 g R) :
    height_polynomial_bound g (optionEquivLeft ℤ σ R) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := bombieri_lang_height_conjecture_holds_1 σ σ g 0 0 0
  exact h R hR

theorem aeval_substitution (c : γ → k) (y : ι → k) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval y (subst c f) = aeval (Sum.elim c y) f := by
  induction f using MvPolynomial.induction_on with
  | C n => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [subst, map_mul] at hp ⊢
    rw [hp]
    rcases i with j | j <;> simp

theorem eval_two_option_equiv_left_eq_aeval_1 (c : γ → k) (y : k) (Q : MvPolynomial (Option γ) ℤ) :
    (optionEquivLeft ℤ γ Q).eval₂ (aeval c).toRingHom y = aeval (fun o => o.elim y c) Q := by
  induction Q using MvPolynomial.induction_on with
  | C n => rw [optionEquivLeft_C, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
             aeval_C, aeval_C]
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    rcases o with _ | j <;> simp

theorem ht_nonneg_of_number_field {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem one_le_height_1 [NumberField k] [Fintype γ] (c : γ → k) : 1 ≤ height_1 c := by
  unfold height_1
  have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => ht_nonneg_of_number_field (c j)
  linarith

theorem majorant_lower_bounds {b : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant b G) (n : ℕ) : n ≤ G n ∧ b * (n + 1) < G n := by
  have ten_101 : (b + n + 2) ^ 2 ≤ power_growth_bound b n :=
    Nat.pow_le_pow_right (by omega) ((by norm_num : 2 ≤ 10 ^ 2).trans
        (Nat.pow_le_pow_left (by omega) 2))
  have hsq : n ≤ (b + n + 2) ^ 2 := (by omega : n ≤ b + n + 2).trans (Nat.le_self_pow two_ne_zero _)
  have hlt : b * (n + 1) < (b + n + 2) ^ 2 := by nlinarith
  exact ⟨hsq.trans (ten_101.trans (hG.2 n)), hlt.trans_le (ten_101.trans (hG.2 n))⟩

theorem le_iterate_of_growth {b : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant b G) (n m : ℕ) : m ≤ G^[n] m := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (majorant_lower_bounds hG _).1

theorem pointed_extension_bound [NumberField k] {b : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant b G) (scaled_root_bound : Lang_1.specialized_root_height_bound G)
    (to_homogeneous_elimination_data : valuation_extension_polynomial_estimate b G) {d g : ℕ} {𝓛 : PointedFieldExtension (Fin d) 0} {c : 𝓛.γ → k} {a : Fin d → k}
    (hd : d ≤ b)
    (hsize : 𝓛.Pol_100 g) (hst : coordinate_polynomial_relations 𝓛 c a) (hs : 𝓛.s = 0) (l : Fin d) :
    ht (a l) ≤ G (G (G g)) * height_1 c := by
  have hg : 1 ≤ G g := by
    have hpos : 0 < power_growth_bound b g := by unfold power_growth_bound; positivity
    exact hpos.trans_le (hG.2 g)
  set T := Finset.univ.map 𝓛.e
  have hT : ∀ t : T, False := fun t => by
    obtain ⟨j, -, -⟩ := Finset.mem_map.1 t.2
    exact absurd j.2 (by omega)
  obtain ⟨P, hPb, hP0, hPx⟩ := to_homogeneous_elimination_data (G g) k k 𝓛.γ (Fin d) c T 𝓛.R (X (.inr l)) a
    (by simp; omega)
    (fun i => effective_form_bound_mono (majorant_lower_bounds hG g).1 (hsize.2.1 i))
    (effective_form_bound_mono hg (degree_coeff_bound_variable _)) hst
  set e : 𝓛.γ ⊕ Option T → Option 𝓛.γ := Sum.elim some fun _ => none
  have hunique : ∀ f : Option T → k, f = fun _ => f none := by
    intro f; funext o; rcases o with _ | t
    · rfl
    · exact (hT t).elim
  have heval : ∀ y, (optionEquivLeft ℤ 𝓛.γ (rename e P)).eval₂ (aeval c).toRingHom y =
      aeval (Sum.elim c fun _ => y) P := by
    intro y
    have hcomp : (fun o => o.elim y c) ∘ e = Sum.elim c fun _ => y := by
      funext o; rcases o with j | o <;> rfl
    rw [eval_two_option_equiv_left_eq_aeval_1, aeval_rename, hcomp]
  have hsub : ∀ f : Option T → k, aeval f (subst c P) = aeval (Sum.elim c fun _ => f none) P := by
    intro f; rw [aeval_substitution]; conv_lhs => rw [hunique f]
  have hbound := scaled_root_bound (G (G g)) k 𝓛.γ c (a l) _
      (height_bound_option_equiv_left_1 (bounded_rename_of_le hPb e))
    (by
      by_contra szp_100
      push Not at szp_100
      apply hP0
      refine MvPolynomial.funext fun f => ?_
      show aeval f (subst c P) = aeval f 0
      rw [map_zero, hsub, ← heval, Polynomial.eval₂_eq_sum_range]
      simp [szp_100])
    (by rw [heval]; rw [hsub] at hPx; simpa [subst] using hPx)
  simpa [height_1] using hbound

end factorial_growth_transfer

open factorial_growth_transfer in
theorem factorial_growth_transfer_holds : factorial_growth_transfer := by
  intro b G G' exists_square_parameter_configuration scaled_root_bound to_homogeneous_elimination_data k _ _ d g 𝓛 c a hd hsize hst hs
  have hG := exists_square_parameter_configuration.1
  set N := G (G (G g))
  have hH := one_le_height_1 c
  have h_loc_18213 : ∑ l, ht (a l) ≤ d * (N * height_1 c) := by
    calc ∑ l, ht (a l) ≤ ∑ _l : Fin d, N * height_1 c :=
          Finset.sum_le_sum fun l _ => pointed_extension_bound hG scaled_root_bound to_homogeneous_elimination_data hd hsize hst hs l
      _ = d * (N * height_1 c) := by simp [Finset.sum_const]
  have hconst : d * (N + 1) < G' g := by
    have h1 : d * (N + 1) < G N := ((Nat.mul_le_mul_right _ hd).trans_lt (majorant_lower_bounds hG N).2)
    have h4 : G N = G^[4] g := by simp only [N, Function.iterate_succ_apply',
                                    Function.iterate_zero_apply]
    have h_loc_102 : G^[4] g ≤ G^[9] g := by
      rw [show 9 = 5 + 4 from rfl, Function.iterate_add_apply]
      exact le_iterate_of_growth hG 5 _
    exact h1.trans_le ((h4 ▸ h_loc_102).trans (exists_square_parameter_configuration.2 g))
  have h_loc_11814 : ((d * (N + 1) : ℕ) : ℝ) < G' g := by exact_mod_cast hconst
  have hpos : (0 : ℝ) < height_1 c := by linarith
  calc ∑ l, ht (a l) + d ≤ d * (N * height_1 c) + d * height_1 c := by
        gcongr
        nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    _ = ((d * (N + 1) : ℕ) : ℝ) * height_1 c := by push_cast; ring
    _ < G' g * height_1 c := mul_lt_mul_of_pos_right h_loc_11814 hpos

end w_arith.RelativeForm_1

end

namespace w_arith.RelativeForm_1
open Polynomial NumberField Module Height Height.AdmissibleAbsValues
open AbcStatement_1 (ht)

namespace number_field_polynomial_condition_16

theorem height_le_log_add_weighted_sum {K : Type} [Field K] [NumberField K] {ι : Type} (s : Finset ι)
    (y : ι → K) (x : K)
    {C : ℝ} (hC : 0 < C) (e : ℕ) (h : mulHeight₁ x ≤ C ^ totalWeight K * ∏ i ∈ s,
        mulHeight₁ (y i) ^ e) :
    ht x ≤ Real.log C + e * ∑ i ∈ s, ht (y i) := by
  have hw : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.mpr finrank_pos
  have exh_100 : Real.log (mulHeight₁ x) ≤ totalWeight K * Real.log C + e * ∑ i ∈ s,
      Real.log (mulHeight₁ (y i)) := by
    have hpos : ∀ i ∈ s, 0 < mulHeight₁ (y i) ^ e := fun i _ => pow_pos (mulHeight₁_pos _) e
    refine (Real.log_le_log (mulHeight₁_pos x) h).trans (le_of_eq ?_)
    rw [Real.log_mul (pow_pos hC _).ne' (Finset.prod_pos hpos).ne', Real.log_pow,
      Real.log_prod (fun i hi => (hpos i hi).ne'), Finset.mul_sum]
    simp only [Real.log_pow]
  have h_loc_19600 : ∀ z : K, ht z = Real.log (mulHeight₁ z) / finrank ℚ K := fun z => rfl
  have key : Real.log C + e * ∑ i ∈ s, ht (y i) =
      (totalWeight K * Real.log C + e * ∑ i ∈ s, Real.log (mulHeight₁ (y i))) / finrank ℚ K := by
    simp only [h_loc_19600, totalWeight_eq_finrank, ← Finset.sum_div]
    field_simp
  rw [key, h_loc_19600]
  exact div_le_div_of_nonneg_right exh_100 hw.le

end number_field_polynomial_condition_16

open number_field_polynomial_condition_16 in
theorem number_field_elimination_condition_holds : generator_and_evaluation_height_bounds := by
  intro k F _ _ _ _ _ d x₀ hd
  classical
  set p : k[X] := (Algebra.lmul k F x₀).charpoly with hp
  have hmonic : p.Monic := LinearMap.charpoly_monic _
  have exists_weighted_homogeneous_monic_relation : p.natDegree = d := by rw [hp, LinearMap.charpoly_natDegree, hd]
  have has_matrix_derivative_at_ratio : 0 < d := hd ▸ finrank_pos
  have h_loc_16179 : ∀ l : Fin d, projective_coefficient_polynomial k d x₀ l = p.coeff l := fun l => rfl
  have h_loc_5194 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
  constructor
  ·
    set a : Fin d → F := fun l => algebraMap k F (projective_coefficient_polynomial k d x₀ l) with ha
    have scaled_root_bound : x₀ ^ d + ∑ l, a l * x₀ ^ (l : ℕ) = 0 := by
      have h0 := Algebra.aeval_self_charpoly_lmul (R := k) x₀
      rw [← hp, aeval_eq_sum_range, exists_weighted_homogeneous_monic_relation, Finset.sum_range_succ, ← exists_weighted_homogeneous_monic_relation, hmonic.coeff_natDegree,
          exists_weighted_homogeneous_monic_relation, one_smul,
        ← Fin.sum_univ_eq_sum_range (fun i => p.coeff i • x₀ ^ i)] at h0
      rw [← h0, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Algebra.smul_def]
      rfl
    have hH : mulHeight₁ x₀ ≤ (d : ℝ) ^ totalWeight F * ∏ l ∈ Finset.univ,
        mulHeight₁ (a l) ^ 1 := by
      refine mul_height_le_of_local_bounds Finset.univ a x₀ d 1 (Nat.cast_nonneg d) (fun v _ => ?_)
          (fun v wed_100 => ?_)
      · simpa only [pow_one] using root_bound_of_vanishing_sum v has_matrix_derivative_at_ratio a x₀ scaled_root_bound
      · simpa only [pow_one] using coeff_product_le
            (isNonarchimedean v wed_100) a x₀ scaled_root_bound
    have h := height_le_log_add_weighted_sum Finset.univ a x₀ (Nat.cast_pos.mpr has_matrix_derivative_at_ratio) 1 hH
    have hinv : ∀ l, ht (a l) = ht (projective_coefficient_polynomial k d x₀ l) := fun l => height_ring_hom (algebraMap k F) _
    simp only [hinv, Nat.cast_one, one_mul] at h
    have h_diff_61 : Real.log d ≤ d := (Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr has_matrix_derivative_at_ratio)).trans
        (by linarith)
    linarith
  ·
    intro e P hP
    set L := p.SplittingField
    have : FiniteDimensional ℚ L := Module.Finite.trans k L
    have : NumberField L := ⟨⟩
    have hsplit : (p.map (algebraMap k L)).Splits := SplittingField.splits p
    set S := (p.map (algebraMap k L)).roots with hS
    have height_bound_prod : p.map (algebraMap k L) = (S.map fun t => X - C t).prod :=
      hsplit.eq_prod_roots_of_monic (hmonic.map _)
    have hcard : Multiset.card S = d := by
      rw [← exists_weighted_homogeneous_monic_relation, ← natDegree_map (f := algebraMap k L)]
      exact splits_iff_card_roots.mp hsplit
    set r : Fin S.toList.length → L := S.toList.get with hr
    have h_loc_15499 : Finset.univ.val.map r = S := by
      rw [Fin.univ_val_map, hr, List.ofFn_get, Multiset.coe_toList]
    have hι : Fintype.card (Fin S.toList.length) = d := by
      rw [Fintype.card_fin, Multiset.length_toList, hcard]
    have h_loc_9106 : ∀ i, ht (r i) = ht x₀ := fun i => by
      refine height_minpoly_root (k := k) x₀ (r i)
          (minpoly_root_of_charpoly_root (k := k) x₀ (r i) ?_)
      have hm : r i ∈ S := Multiset.mem_toList.mp (List.get_mem _ _)
      exact (mem_roots (hmonic.map (algebraMap k L)).ne_zero).mp hm
    set y : Fin d → L := fun l => algebraMap k L (projective_coefficient_polynomial k d x₀ l) with hy
    have hyS : ∀ l : Fin d, y l = (-1) ^ (d - l) * (Finset.univ.val.map r).esymm (d - l) :=
        fun l => by
      have h := congrArg (fun q => Polynomial.coeff q l) height_bound_prod
      simp only [coeff_map] at h
      show algebraMap k L (p.coeff l) = _
      rw [h, Multiset.prod_X_sub_C_coeff S (by rw [hcard]; exact l.2.le), hcard, h_loc_15499]
    have habs : ∀ (v : AbsoluteValue L ℝ) (l : Fin d), v (y l) =
        v ((Finset.univ.val.map r).esymm (d - l)) :=
      fun v l => by rw [hyS, v.map_mul, v.map_pow, v.map_neg, v.map_one, one_pow, one_mul]
    set N : ℝ := ∑ m ∈ P.support, ((P.coeff m).natAbs : ℝ) with hN
    have hN2 : max N 1 ≤ 2 ^ e := max_le (by rw [hN]; exact_mod_cast hP.2)
        (one_le_pow₀ (by norm_num))
    have com_102 : MvPolynomial.aeval y P =
        algebraMap k L (MvPolynomial.aeval (projective_coefficient_polynomial k d x₀) P) := by
      exact (MvPolynomial.comp_aeval_apply (projective_coefficient_polynomial k d x₀) (algebraMap k L).toIntAlgHom P).symm
    have hH : mulHeight₁ (MvPolynomial.aeval y P) ≤ (max N 1 * 2 ^ (d * e)) ^ totalWeight L *
        ∏ i ∈ Finset.univ, mulHeight₁ (r i) ^ e := by
      refine mul_height_le_of_local_bounds Finset.univ r _ _ e (by positivity) (fun v _ => ?_)
          (fun v wed_100 => ?_)
      · have hB : ∀ l, max (v (y l)) 1 ≤ 2 ^ d * ∏ i, max (v (r i)) 1 := fun l => by
          have h := archimedean_esymm_bound v r (d - l)
          rw [hι] at h
          rw [habs]
          exact h
        have hB1 : (1 : ℝ) ≤ 2 ^ d * ∏ i, max (v (r i)) 1 := by
          have h1 : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
          have h2 : (1 : ℝ) ≤ ∏ i, max (v (r i)) 1 :=
              Finset.one_le_prod₀ fun i _ => le_max_right _ _
          nlinarith
        refine (abs_aeval_le_coeff_sum v P hP.1 y _ hB1 hB).trans (le_of_eq ?_)
        rw [mul_pow, ← pow_mul, Finset.prod_pow, mul_assoc]
      · have hna := isNonarchimedean v wed_100
        have hB : ∀ l, max (v (y l)) 1 ≤ ∏ i, max (v (r i)) 1 := fun l => by
          rw [habs]
          exact nonarchimedean_esymm_bound hna r _
        have hB1 : (1 : ℝ) ≤ ∏ i, max (v (r i)) 1 := Finset.one_le_prod₀ fun i _ => le_max_right _ _
        refine (abs_aeval_le_of_degree_le hna P hP.1 y _ hB1 hB).trans (le_of_eq ?_)
        rw [Finset.prod_pow]
    have h := height_le_log_add_weighted_sum Finset.univ r _ (by positivity) e hH
    rw [com_102, height_ring_hom] at h
    simp only [h_loc_9106, Finset.sum_const, Finset.card_univ, hι, nsmul_eq_mul] at h
    have h_le_8701 : Real.log (max N 1 * 2 ^ (d * e)) ≤ e + d * e := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      have h1 : Real.log (max N 1) ≤ e * Real.log 2 := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) hN2
      push_cast
      nlinarith [Real.log_pos (one_lt_two : (1 : ℝ) < 2), (Nat.cast_nonneg e : (0 : ℝ) ≤ e),
        mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (Nat.cast_nonneg e : (0 : ℝ) ≤ e)]
    have exists_normalized_moment_derivative : (1 : ℝ) ≤ d := by exact_mod_cast has_matrix_derivative_at_ratio
    have h_loc_19600 : 0 ≤ ht x₀ := div_nonneg (zero_le_logHeight₁ x₀) (Nat.cast_nonneg _)
    have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
    nlinarith [mul_nonneg he h_loc_19600, mul_nonneg (mul_nonneg he h_loc_19600) (by linarith : (0 : ℝ) ≤ d - 1),
      mul_nonneg he (by nlinarith : (0 : ℝ) ≤ (d : ℝ) ^ 2 - d),
          mul_nonneg (mul_nonneg he h_loc_19600) (by linarith : (0 : ℝ) ≤ d)]

end w_arith.RelativeForm_1

namespace w_arith.RelativeForm_1

theorem arithmetic_polynomial_condition_holds_5 : s_integer_polynomial_condition := by
  intro k σ ι ι' _ _ _ _ f x V g g' hg ⟨S, o, o', hS, hsum, hC⟩
  refine ⟨S, o, o', hS, le_trans (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _)) hsum,
      fun C dif_105 => ⟨?_, ?_⟩⟩
  · intro w hw
    refine (hC C dif_105).1 w fun a => ?_
    obtain ⟨c, hc, hl⟩ := hw a
    exact ⟨c, hc, fun l => hl (f l)⟩
  · intro w hw
    exact (hC C dif_105).2 w fun a l => hw a (f l)

end w_arith.RelativeForm_1
