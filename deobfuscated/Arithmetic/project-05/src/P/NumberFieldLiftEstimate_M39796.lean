module
public import P.BoundedProjectiveMap_M62262
public import P.NumberFieldLocalAssertion_M50825

@[expose] public section

noncomputable section

namespace Corollaries_1.NumberFieldPolynomials_4

open NumberField IsDedekindDomain Real Module Height Polynomial AbcStatement_1 w_arith.V.EffectiveForm_1 ProjectiveLineMap

variable {F : Type} [Field F] [NumberField F]

private lemma valuation_le_exp_neg_one (v : HeightOneSpectrum (𝓞 F)) {y : F}
    (hy : v.valuation F y < 1) : v.valuation F y ≤ WithZero.exp (-1) := by
  rw [← WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero, ← WithZero.exp_add]
  simpa using hy

private lemma valuation_le_exp_neg_two (v : HeightOneSpectrum (𝓞 F)) {y z : F}
    (hz : v.valuation F z < 1) (hyz : v.valuation F y < v.valuation F z) :
    v.valuation F y ≤ WithZero.exp (-2) := by
  rw [← WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero, ← WithZero.exp_add]
  exact hyz.trans_le ((valuation_le_exp_neg_one v hz).trans (by norm_num))

private lemma log_norm_le_log_plus_inv (v : HeightOneSpectrum (𝓞 F)) {y : F} (hy : y ≠ 0)
    (k : ℕ) (hk : v.valuation F y ≤ WithZero.exp (-(k : ℤ))) :
    k * log (Ideal.absNorm v.asIdeal) ≤ log⁺ (FinitePlace.mk v y⁻¹) := by
  have hN : (1 : ℝ) < Ideal.absNorm v.asIdeal :=
    mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hle : FinitePlace.mk v y ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-(k : ℤ)) := by
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding']
    have := (WithZeroMulInt.toNNReal_strictMono
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).monotone hk
    rw [WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero] at this
    exact_mod_cast this
  have hpos : 0 < FinitePlace.mk v y := FinitePlace.pos_iff.2 hy
  rw [map_inv₀, ← log_pow, posLog_apply]
  refine (log_le_log (by positivity) ?_).trans (le_max_right _ _)
  rw [zpow_neg, zpow_natCast] at hle
  exact le_inv_of_le_inv₀ hpos (by simpa using hle)

private lemma finite_support_log_plus_inverse {y : F} (hy : y ≠ 0) :
    (Function.support fun v : HeightOneSpectrum (𝓞 F) => log⁺ (FinitePlace.mk v y⁻¹)).Finite := by
  have h := FinitePlace.hasFiniteMulSupport (K := F) (inv_ne_zero hy)
  refine (h.preimage FinitePlace.equivHeightOneSpectrum.symm.injective.injOn).subset fun v wed_100 => ?_
  contrapose! wed_100
  simp only [Set.mem_preimage, Function.mem_mulSupport, not_not] at wed_100
  simp only [Function.mem_support, not_not]
  exact wed_100 ▸ posLog_one

private lemma finsum_log_pos_inv_le_height {y : F} :
    ∑ᶠ v : HeightOneSpectrum (𝓞 F), log⁺ (FinitePlace.mk v y⁻¹) ≤ logHeight₁ y := by
  have h : ∑ᶠ v : HeightOneSpectrum (𝓞 F), log⁺ (FinitePlace.mk v y⁻¹) =
      ∑ᶠ w : FinitePlace F, log⁺ (w y⁻¹) :=
    finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm (f := fun w => log⁺ (w y⁻¹))
  rw [← logHeight₁_inv, NumberField.logHeight₁_eq, h, le_add_iff_nonneg_left]
  exact Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) posLog_nonneg

private lemma complexity_lower_bound_eval_height (P : F[X]) {x : F} (hx : P.eval x ≠ 0) :
    2 * polynomial_complexity P x - polynomial_value_height P x ≤ ht (P.eval x) := by
  classical
  rw [polynomial_complexity, polynomial_value_height, ht]
  set y := P.eval x
  have ha := finite_support_log_plus_inverse hx
  have hsub (Q : HeightOneSpectrum (𝓞 F) → Prop) [DecidablePred Q]
      (hQ : ∀ v, Q v → v.valuation F y < 1) :
      (fun v => if Q v then log (Ideal.absNorm v.asIdeal) else 0).support ⊆ ha.toFinset := by
    intro v wed_100
    have h_loc_18077 : Q v := by_contra fun h => wed_100 (ite_eq_right_iff.2 fun h' => (h h').elim)
    have := log_norm_le_log_plus_inv v hx 1 (by simpa using valuation_le_exp_neg_one v (hQ v h_loc_18077))
    have hN : (0 : ℝ) < log (Ideal.absNorm v.asIdeal) :=
      log_pos (mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)
    simp only [Set.Finite.coe_toFinset, Function.mem_support]
    push_cast at this
    linarith
  simp only [finsum_eq_if]
  rw [finsum_eq_finsetSum_of_support_subset _ (hsub _ fun v h => h.2),
    finsum_eq_finsetSum_of_support_subset _ (hsub _ fun v h => h.2.1), mul_div_assoc',
    ← sub_div]
  refine div_le_div_of_nonneg_right (le_trans ?_ finsum_log_pos_inv_le_height) (Nat.cast_nonneg _)
  rw [finsum_eq_finsetSum_of_support_subset (fun v => log⁺ (FinitePlace.mk v y⁻¹))
    ha.coe_toFinset.ge, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  have h1 := log_norm_le_log_plus_inv v hx 1
  have h2 := log_norm_le_log_plus_inv v hx 2
  push_cast at h1 h2
  split_ifs with hA hB hB
  · linarith [h1 (by simpa using valuation_le_exp_neg_one v hA.2)]
  · push Not at hB
    obtain ⟨z, hz, hyz⟩ := hB hA.1 hA.2
    linarith [h2 (by simpa using valuation_le_exp_neg_two v hz hyz)]
  · exact (hA ⟨hB.1, hB.2.1⟩).elim
  · simpa using posLog_nonneg

private lemma evaluation_ideal_bound (P : F[X]) {x : F} (hx : P.eval x ≠ 0) :
    polynomial_value_height_1 P x ≤ field_element_size_1 x + polynomial_complexity P x := by
  classical
  let A : HeightOneSpectrum (𝓞 F) → ℝ := fun v => log (Ideal.absNorm v.asIdeal)
  have hA (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ A v := log_natCast_nonneg _
  let s := prime_support x ∪ prime_support (P.eval x)
  have h_loc_23654 (v : HeightOneSpectrum (𝓞 F)) (h : 1 < v.valuation F x) : v ∈ s := by
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at h
    exact Finset.mem_union_left _ ((mem_valuation_support_iff hx0).2 h.ne')
  have house_zero_2 (v : HeightOneSpectrum (𝓞 F)) (h : v.valuation F (P.eval x) < 1) : v ∈ s :=
    Finset.mem_union_right _ ((mem_valuation_support_iff hx).2 h.ne)
  have hfin (Q : HeightOneSpectrum (𝓞 F) → Prop) (hQ : ∀ v, Q v → v ∈ s) :
      (Function.support fun v => ∑ᶠ (_ : Q v), A v).Finite := by
    refine s.finite_toSet.subset fun v wed_100 => ?_
    by_contra h
    exact wed_100 (show ∑ᶠ (_ : Q v), A v = 0 by rw [finsum_eq_if, ite_eq_right fun hv' => h (hQ v hv')])
  have hT := hfin (fun v => 1 < v.valuation F x ∨ v.valuation F (P.eval x) < 1)
    fun v h => h.elim (h_loc_23654 v) (house_zero_2 v)
  have hP := hfin (fun v => 1 < v.valuation F x) h_loc_23654
  have hR := hfin (fun v => v.valuation F x ≤ 1 ∧ v.valuation F (P.eval x) < 1)
    fun v h => house_zero_2 v h.2
  have exists_ad_nilpotent_eigenvector_of_row_pairings (v : HeightOneSpectrum (𝓞 F)) :
      ∑ᶠ (_ : 1 < v.valuation F x ∨ v.valuation F (P.eval x) < 1), A v ≤
        ∑ᶠ (_ : 1 < v.valuation F x), A v +
          ∑ᶠ (_ : v.valuation F x ≤ 1 ∧ v.valuation F (P.eval x) < 1), A v := by
    simp only [finsum_eq_if]
    split_ifs with h₁ h₂ h₃ h₃ h₂ h₃ <;> first
      | linarith [hA v]
      | exact absurd ⟨not_lt.1 h₂, h₁.resolve_left h₂⟩ h₃
  rw [polynomial_value_height_1, field_element_size_1, polynomial_complexity, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← finsum_add_distrib hP hR]
  exact finsum_le_finsum hT ((hP.union hR).subset (Function.support_add _ _)) exists_ad_nilpotent_eigenvector_of_row_pairings

private lemma lift_lower_bound_1 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    2 * G g + (g + 1) ^ 2 ≤ G' g := by
  have h₀ := hG.1.add_two_le_majorant_1 g
  have h₁ : G g ≤ G^[1] g := le_rfl
  have h₂ : g + 1 ≤ G^[1] g := by rw [Function.iterate_one]; omega
  have h₃ : 2 ≤ G^[1] g := by rw [Function.iterate_one]; omega
  have h₄ : G g + G g ≤ G^[2] g := hG.1.lev_100 h₁ h₁
  have h₅ : (g + 1) ^ 2 ≤ G^[2] g := hG.1.pow_le_span_bounded_monomials h₂ h₃
  have : G g + G g + (g + 1) ^ 2 ≤ G^[3] g := hG.1.lev_100 h₄ h₅
  rw [two_mul]
  exact Lift.le hG this (by norm_num)

theorem number_field_lift_estimate : dedekind_factorization_condition_4 := by
  intro G G' hG com_102 F _ _ g₀ h_loc_17868 g P hg hP hsep x hx
  have h_loc_6835 := h_loc_17868 g P hg hP hsep x hx
  have height_ratio_le := evaluation_ideal_bound P hx
  have h_loc_23654 := number_field_local_assertion F x
  have h_loc_19600 := ht_nonneg_of_number_field x
  have hε : 1 / ((g : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [g.cast_nonneg (α := ℝ)]
  have h_le_4204 := mul_le_mul_of_nonneg_right hε h_loc_19600
  have hC : (2 * G g + (g + 1) ^ 2 : ℝ) ≤ G' g := by exact_mod_cast lift_lower_bound_1 hG g
  have h_le_422 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have scaled_root_bound : ((P.natDegree : ℝ) - 3) * ht x ≤ polynomial_complexity P x + G g := by nlinarith
  refine ⟨by nlinarith [sq_nonneg ((g : ℝ) + 1)], ?_⟩
  have hlo_102 := complexity_lower_bound_eval_height P hx
  have h_loc_6459 := com_102 F P P.natDegree g x le_rfl fun k => hP.2 k
  have hn : (P.natDegree : ℝ) ≤ g := by exact_mod_cast hP.1
  have hsq : ((P.natDegree : ℝ) + 1) * ((g : ℝ) + 1) ≤ ((g : ℝ) + 1) ^ 2 := by
    rw [sq]
    gcongr
  linarith

end Corollaries_1.NumberFieldPolynomials_4
