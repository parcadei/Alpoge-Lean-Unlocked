import P.BasicHypothesis_M94436
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import P.EffectiveFormBoundMono_M66836

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.DifferentialMatrixModel
open w_arith Polynomial w_arith.V w_arith.V.EffectiveForm_1 NumberFieldPolynomials_7.FiltrationBreakpoints

namespace integral_mv_polynomial_bound

variable {σ : Type}

theorem bounded_of_variable_or_constant (g : ℕ) : Bounded_1 g (1 : MvPolynomial σ ℤ) := by
  simpa using MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_int_const (σ := σ) (g := g) (m := 1)
      (by simpa using Nat.one_le_two_pow)

theorem bounded_mul_zero_or_one {g : ℕ} {P z : MvPolynomial σ ℤ} (hP : Bounded_1 g P)
    (hz : z = 0 ∨ z = 1) :
    Bounded_1 g (P * z) := by
  rcases hz with rfl | rfl
  · simpa using MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_zero_1 (σ := σ) g
  · simpa using hP

theorem bounded_sylvester_entry {g m n : ℕ} {f h : Polynomial (MvPolynomial σ ℤ)}
    (hf : ∀ k, Bounded_1 g (f.coeff k))
    (hh : ∀ k, Bounded_1 g (h.coeff k)) (i j : Fin (m + n)) : Bounded_1 g (sylvester f h m n i j) := by
  unfold sylvester
  rw [Matrix.of_apply]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · rw [Fin.addCases_left]
    split_ifs
    · exact hh _
    · exact MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_zero_1 g
  · rw [Fin.addCases_right]
    split_ifs
    · exact hf _
    · exact MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_zero_1 g

theorem bounded_adjugate_entry {g : ℕ} {τ : Type} [Fintype τ] [DecidableEq τ]
    (M : Matrix τ τ (MvPolynomial σ ℤ))
    (hM : ∀ i j, Bounded_1 g (M i j)) (i j : τ) :
    Bounded_1 (Fintype.card τ * (g + Fintype.card τ)) (M.adjugate i j) := by
  rw [Matrix.adjugate_apply]
  refine MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_det_2 _ fun k l => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · exact bounded_of_variable_or_constant g
    · exact MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_zero_1 g
  · exact hM k l

variable {γ ι K : Type} [Field K]

theorem nat_degree_ne_zero_of_monic_root {c : γ → K} {t : ι → K} {ϑ : K} {W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)}
    (hW : W.Monic) (h_ne_zero_73 : eval_parameter_polynomial c t ϑ W = 0) : W.natDegree ≠ 0 := by
  intro h
  rw [eq_one_of_monic_natDegree_zero hW h] at h_ne_zero_73
  simp [eval_parameter_polynomial] at h_ne_zero_73

theorem specialized_resultant_ne_zero {c : γ → K} {t : ι → K} {ϑ : K}
    {W b : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)}
    (hW : W.Monic) (h_ne_zero_73 : eval_parameter_polynomial c t ϑ W = 0) (stable_subspace_of_commuting_span : ExplicitBounds_1.ParametricPolynomialPresentation.nested_polynomial_relation c t ϑ W)
    (hb : eval_parameter_polynomial c t ϑ b ≠ 0) :
    eval_sum_vars c t (resultant W b W.natDegree b.natDegree) ≠ 0 := by
  set N := W.natDegree
  set n := b.natDegree
  set φ := eval_sum_vars c t
  set φ' := φ.rangeRestrict
  set s := φ.range.subtype
  have h_le_8543 : s.comp φ' = φ := RingHom.ext fun _ => rfl
  intro h0
  have hres : resultant (W.map φ') (b.map φ') N n = 0 := by
    rw [resultant_map_map]
    exact Subtype.ext h0
  obtain ⟨v, height_cons_one_le_sum, wed_100⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hres
  have hf : (W.map φ').natDegree ≤ N := natDegree_map_le
  have hg : (b.map φ').natDegree ≤ n := natDegree_map_le
  set B₁ := ((degreeLT.basis φ.range N).prod (degreeLT.basis φ.range n)).reindex finSumFinEquiv
  set B₂ := degreeLT.basis φ.range (N + n)
  set L := sylvesterMap (W.map φ') (b.map φ') hf hg
  set Y := B₁.equivFun.symm v
  have hY : L Y = 0 := by
    apply B₂.repr.injective
    rw [map_zero]
    ext i
    have := congrFun (LinearMap.toMatrix_mulVec_repr B₁ B₂ L Y) i
    rw [toMatrix_sylvesterMap'] at this
    rw [← this]
    have hv' : (B₁.repr Y : Fin (N + n) → φ.range) = v := by
      rw [← Module.Basis.equivFun_apply]
      exact B₁.equivFun.apply_symm_apply v
    rw [hv', wed_100]
    rfl
  have exists_mvpolynomial_of_bivariate : W.map φ' * (Y.2 : Polynomial φ.range) + b.map φ' *
      (Y.1 : Polynomial φ.range) = 0 := by
    simpa [L] using congrArg Subtype.val hY
  have exi_115 := congrArg (fun p => (p.map s).eval ϑ) exists_mvpolynomial_of_bivariate
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_map, h_le_8543, eval_add, eval_mul,
    eval_map, Polynomial.map_zero, eval_zero] at exi_115
  have h_loc_17277 : W.eval₂ φ ϑ = 0 := h_ne_zero_73
  have hb' : b.eval₂ φ ϑ ≠ 0 := hb
  rw [h_loc_17277, zero_mul, zero_add] at exi_115
  have hr : ((Y.1 : Polynomial φ.range).map s).eval ϑ = 0 := by
    rw [eval_map]
    exact (mul_eq_zero.1 exi_115).resolve_left hb'
  obtain ⟨a, ha, is_unit_of_invertible_change⟩ := exists_support_eq_of_mem_lifts
    (lifts_iff_coeff_lifts _ |>.2 fun k => φ.rangeRestrict_surjective _ :
        (Y.1 : Polynomial φ.range) ∈ lifts φ')
  have exists_weighted_homogeneous_monic_relation : a.degree < W.degree := by
    have h1 : (Y.1 : Polynomial φ.range).degree < N := mem_degreeLT.1 Y.1.2
    rw [degree_eq_natDegree hW.ne_zero]
    unfold degree
    rw [is_unit_of_invertible_change]
    exact h1
  have h_loc_7203 : eval_parameter_polynomial c t ϑ a = 0 := by
    change a.eval₂ φ ϑ = 0
    rw [← eval_map, ← h_le_8543, ← Polynomial.map_map, ha]
    exact hr
  have h_le_6454 : (Y.1 : Polynomial φ.range) = 0 := by
    ext k
    rw [← ha, coeff_map, coeff_zero]
    exact (stable_subspace_of_commuting_span a exists_weighted_homogeneous_monic_relation h_loc_7203 k).trans (ZeroMemClass.coe_zero _).symm
  have h_le_5311 : (Y.2 : Polynomial φ.range) = 0 := by
    rw [h_le_6454, mul_zero, add_zero] at exists_mvpolynomial_of_bivariate
    exact ((hW.map φ').mul_right_eq_zero_iff).1 exists_mvpolynomial_of_bivariate
  apply height_cons_one_le_sum
  have h_mem_1528 : Y = 0 := Prod.ext (Subtype.ext h_le_6454) (Subtype.ext h_le_5311)
  have : B₁.equivFun Y = v := B₁.equivFun.apply_symm_apply v
  rw [← this, h_mem_1528, map_zero]

theorem exists_bounded_quotient_remainder_1 {g : ℕ} {W b : Polynomial (MvPolynomial σ ℤ)} (hN : W.natDegree ≠ 0)
    (hW : ∀ k, Bounded_1 g (W.coeff k)) (hb : ∀ k, Bounded_1 g (b.coeff k)) :
    ∃ p r : Polynomial (MvPolynomial σ ℤ), r.natDegree ≤ W.natDegree ∧
      (∀ k, Bounded_1 ((W.natDegree + b.natDegree) * (g + (W.natDegree + b.natDegree)) +
        (W.natDegree + b.natDegree) + (W.natDegree + b.natDegree)) (r.coeff k)) ∧
      W * p + b * r = C (resultant W b W.natDegree b.natDegree) := by
  set N := W.natDegree
  set n := b.natDegree
  have H : N ≠ 0 ∨ n ≠ 0 := Or.inl hN
  set v : (MvPolynomial σ ℤ)[X]_(N + n) := ⟨1, by simpa [Polynomial.mem_degreeLT,
    ← Nat.cast_add, Nat.pos_iff_ne_zero, not_and_or, -not_and] using H⟩
  set Y := adjSylvester (m := N) (n := n) W b v
  have key : (sylvesterMap W b le_rfl le_rfl Y).1 = _ :=
    congr(($(sylveserMap_comp_adjSylvester W b (m := N) (n := n) le_rfl le_rfl) v).1)
  refine ⟨Y.2, Y.1, natDegree_le_of_degree_le (mem_degreeLT.1 Y.1.2).le, fun k => ?_,
    by simpa [Algebra.smul_def, v] using key⟩
  set A := (sylvester W b N n).adjugate
  set B₁ := ((degreeLT.basis (MvPolynomial σ ℤ) N).prod
      (degreeLT.basis (MvPolynomial σ ℤ) n)).reindex
    finSumFinEquiv
  set B₂ := degreeLT.basis (MvPolynomial σ ℤ) (N + n)
  have hA : ∀ i j, Bounded_1 ((N + n) * (g + (N + n))) (A i j) := fun i j => by
    simpa using bounded_adjugate_entry _ (bounded_sylvester_entry (m := N) (n := n) hW hb) i j
  have hei_103 : ∀ i, B₂.repr v i = 0 ∨ B₂.repr v i = 1 := fun i => by
    rw [degreeLT.basis_repr, coeff_one]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hx : ∀ j, Bounded_1 ((N + n) * (g + (N + n)) + (N + n)) (Matrix.mulVec A (B₂.repr v) j) :=
      fun j => by
    simpa [Matrix.mulVec, dotProduct] using
      MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_sum_of_card_le_pow_two Finset.univ _
          fun i _ => bounded_mul_zero_or_one (hA j i) (hei_103 i)
  have hz : ∀ j, ((B₁ j).1 : Polynomial (MvPolynomial σ ℤ)).coeff k = 0 ∨
      ((B₁ j).1 : Polynomial (MvPolynomial σ ℤ)).coeff k = 1 := fun j => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [show B₁ (Fin.castAdd n i) = _ from degreeLT.basisProd_castAdd
        (R := MvPolynomial σ ℤ) N n i, degreeLT.basis_val, coeff_X_pow]
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    · rw [show B₁ (Fin.natAdd N i) = _ from degreeLT.basisProd_natAdd (R := MvPolynomial σ ℤ) N n i]
      exact Or.inl (by simp)
  have hY : (Y.1 : Polynomial (MvPolynomial σ ℤ)).coeff k =
      ∑ j, Matrix.mulVec A (B₂.repr v) j * ((B₁ j).1 : Polynomial (MvPolynomial σ ℤ)).coeff k := by
    simp only [Y, adjSylvester, Matrix.toLin_apply, Prod.fst_sum, Prod.smul_fst, Submodule.coe_sum,
      Submodule.coe_smul, finsetSum_coeff, coeff_smul, smul_eq_mul]
    rfl
  rw [hY]
  simpa using MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_sum_of_card_le_pow_two Finset.univ _
      fun j _ => bounded_mul_zero_or_one (hx j) (hz j)

theorem mul_sq_mul_le_fourth_pow {a : ℕ} {G G' : ℕ → ℕ} (h : SiegelGeneratorStep a G G') (g : ℕ) : (g + 2) ^ 3 ≤ G' g := by
  have h_le_3110 : (g + 2) ^ 3 ≤ power_growth_bound a g := by
    unfold power_growth_bound
    calc (g + 2) ^ 3 ≤ (a + g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ ≤ (a + g + 2) ^ (a + 10) ^ 2 :=
        Nat.pow_le_pow_right (by omega) (le_trans (by norm_num)
            (Nat.pow_le_pow_left (Nat.le_add_left 10 a) 2))
  have hG : ∀ x, x ≤ G x := fun x => by
    refine le_trans ?_ (h.1.2 x)
    unfold power_growth_bound
    calc x ≤ a + x + 2 := by omega
      _ ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
  have exists_strip_exp_power : ∀ k, g ≤ G^[k] g := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (hG _)
  have h_loc_102 : G g ≤ G^[9] g := by
    rw [show 9 = 8 + 1 from rfl, Function.iterate_succ_apply']
    exact h.1.1 (exists_strip_exp_power 8)
  exact h_le_3110.trans ((h.1.2 g).trans (h_loc_102.trans (h.2 g)))

end integral_mv_polynomial_bound

open integral_mv_polynomial_bound in
theorem polynomial_comparison_principle_2 : core_estimate_1 := by
  intro a G G' exists_square_parameter_configuration g K γ ι _ c t ϑ W b hW h_le_8422 hbg h_ne_zero_73 stable_subspace_of_commuting_span hb
  have hN := nat_degree_ne_zero_of_monic_root hW h_ne_zero_73
  obtain ⟨p, r, hr, hrc, local_valuation_transfer_of_variable_family⟩ := exists_bounded_quotient_remainder_1 hN h_le_8422.2 hbg.2
  have hs : W.natDegree + b.natDegree ≤ 2 * g := by
    have := h_le_8422.1
    have := hbg.1
    omega
  have h_loc_14487 := mul_sq_mul_le_fourth_pow exists_square_parameter_configuration g
  set s := W.natDegree + b.natDegree
  have hsize : s * (g + s) + s + s ≤ G' g := by
    refine le_trans ?_ h_loc_14487
    have h1 := Nat.mul_le_mul hs (Nat.add_le_add_left hs g)
    have h2 : 2 * g * (g + 2 * g) + 2 * g + 2 * g ≤ (g + 2) ^ 3 := by ring_nf; nlinarith
    omega
  refine ⟨resultant W b W.natDegree b.natDegree, r, ?_, ⟨?_,
      fun k => MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono hsize (hrc k)⟩,
    integral_mv_polynomial_bound.specialized_resultant_ne_zero hW h_ne_zero_73 stable_subspace_of_commuting_span hb, ?_⟩
  · refine MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.effective_form_bound_mono (le_trans
      (by omega : s * (g + s) ≤ s * (g + s) + s + s) hsize) ?_
    unfold resultant
    simpa [s] using MultivariateArithmetic.GrowthDualityHypotheses.bombieri_lang_height_conjecture_1.bounded_det_2 _ (bounded_sylvester_entry (m :=
        W.natDegree)
        (n := b.natDegree) h_le_8422.2 hbg.2)
  · have := h_le_8422.1
    have : g ≤ (g + 2) ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
    omega
  · have h := congrArg (eval₂ (eval_sum_vars c t) ϑ) local_valuation_transfer_of_variable_family
    simp only [eval₂_add, eval₂_mul, eval₂_C] at h
    unfold eval_parameter_polynomial at h_ne_zero_73 ⊢
    rw [h_ne_zero_73, zero_mul, zero_add] at h
    rw [← h, mul_comm]

end ExplicitBounds_1.NumberFieldPolynomials_7.DifferentialMatrixModel
