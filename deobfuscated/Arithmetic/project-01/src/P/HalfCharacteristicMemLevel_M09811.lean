import Mathlib
import P.SmallRangeSequence_M45041

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.PolynomialDifferentiation

open residue_matrix_condition_6.WeierstrassPolynomials_1 residue_matrix_condition_6.WeierstrassPolynomials_1.Z

noncomputable section

theorem period_coordinate_cast_add {l : ℂ} (Λ : PeriodPairCorrespondence l) (z : Fin 4 → ℂ) (i : Fin 4) :
    Λ.exists_bounded_degree_map z (Fin.castAdd 4 i) = Λ.period_coordinate_eq_ratio i (z i) := by
  rw [PeriodPairCorrespondence.exists_bounded_degree_map, Fin.addCases_left]

theorem period_component_apply {l : ℂ} (Λ : PeriodPairCorrespondence l) (z : Fin 4 → ℂ) (i : Fin 4) :
    Λ.exists_bounded_degree_map z (Fin.natAdd 4 i) = Λ.weierstrass_function_component i (z i) := by
  rw [PeriodPairCorrespondence.exists_bounded_degree_map, Fin.addCases_right]

theorem eval_shifted_weierstrass_cubic (L : PeriodPair) (c w : ℂ) (hw : w ∉ L.lattice) :
    (eventually_cubic_difference_relation L c).eval (PeriodPair.weierstrassP L w - c / 3) =
      (PeriodPair.derivWeierstrassP L w / 2) ^ 2 := by
  simp only [eventually_cubic_difference_relation, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_mul]
  rw [div_pow, PeriodPair.derivWeierstrassP_sq L w hw]
  ring

theorem weierstrass_cubic_monic_1 (L : PeriodPair) (c : ℂ) : (eventually_cubic_difference_relation L c).Monic := by
  unfold eventually_cubic_difference_relation
  monicity!

theorem nat_degree_cubic_le (L : PeriodPair) (c : ℂ) : (eventually_cubic_difference_relation L c).natDegree ≤ 3 := by
  unfold eventually_cubic_difference_relation
  compute_degree

theorem separable_of_three_distinct_roots (P : Polynomial ℂ) (hm : P.Monic) (hd : P.natDegree ≤ 3) (r1 r2 add_le_mul_add_div : ℂ)
    (h1 : P.eval r1 = 0) (h2 : P.eval r2 = 0) (h3 : P.eval add_le_mul_add_div = 0) (h12 : r1 ≠ r2)
    (h13 : r1 ≠ add_le_mul_add_div) (h23 : r2 ≠ add_le_mul_add_div) : P.Separable := by
  have eva_108 : P ≠ 0 := hm.ne_zero
  have hnd : (r1 ::ₘ r2 ::ₘ {add_le_mul_add_div} : Multiset ℂ).Nodup := by simp [h12, h13, h23]
  have hle : (r1 ::ₘ r2 ::ₘ {add_le_mul_add_div} : Multiset ℂ) ≤ P.roots := by
    rw [Multiset.le_iff_subset hnd]
    intro x hx
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx
    rw [Polynomial.mem_roots eva_108]
    rcases hx with rfl | rfl | rfl <;> assumption
  have heq : (r1 ::ₘ r2 ::ₘ {add_le_mul_add_div} : Multiset ℂ) = P.roots :=
    Multiset.eq_of_le_of_card_le hle (by simpa using (P.card_roots').trans hd)
  rw [← Polynomial.nodup_roots_iff_of_splits eva_108 (IsAlgClosed.splits P), ← heq]
  exact hnd

def mat_110 (L : PeriodPair) (a b : ℚ) : ℂ := (a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂

theorem half_characteristic_mem_level (L : PeriodPair) (a b : ℚ) :
    mat_110 L a b ∈ L.lattice ↔ a.den = 1 ∧ b.den = 1 :=
  PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice

theorem graded_operator_expansion_subset (L : PeriodPair) (a b a' b' : ℚ) :
    mat_110 L a b - mat_110 L a' b' = mat_110 L (a - a') (b - b') := by
  simp only [mat_110]
  push_cast
  ring

theorem deriv_weierstrass_p_half_period_eq_zero (L : PeriodPair) (a b : ℚ) (ha : (2 * a).den = 1) (hb : (2 * b).den = 1) :
    PeriodPair.derivWeierstrassP L (mat_110 L a b) = 0 := by
  have h2 : mat_110 L (2 * a) (2 * b) ∈ L.lattice := (half_characteristic_mem_level L _ _).2 ⟨ha, hb⟩
  have hneg := PeriodPair.derivWeierstrassP_neg L (mat_110 L a b)
  have hsub := PeriodPair.derivWeierstrassP_sub_coe L (mat_110 L a b) ⟨_, h2⟩
  have e : mat_110 L a b - mat_110 L (2 * a) (2 * b) = -mat_110 L a b := by
    simp only [mat_110]
    push_cast
    ring
  simp only at hsub
  rw [e, hneg] at hsub
  have : (2 : ℂ) * PeriodPair.derivWeierstrassP L (mat_110 L a b) = 0 := by
    linear_combination -hsub
  simpa using this

theorem weierstrass_cubic_separable (hinj : small_range_polynomial_system_hypothesis) (L : PeriodPair) (c : ℂ) : (eventually_cubic_difference_relation L c).Separable := by
  have hr : ∀ a b : ℚ, (2 * a).den = 1 → (2 * b).den = 1 → ¬ (a.den = 1 ∧ b.den = 1) →
      (eventually_cubic_difference_relation L c).eval (PeriodPair.weierstrassP L (mat_110 L a b) - c / 3) = 0 := by
    intro a b ha hb hn
    rw [eval_shifted_weierstrass_cubic L c _ (fun h => hn ((half_characteristic_mem_level L a b).1 h)), deriv_weierstrass_p_half_period_eq_zero L a b ha hb]
    simp
  have hd : ∀ a b a' b' : ℚ, (2 * a).den = 1 → (2 * b).den = 1 → ¬ (a.den = 1 ∧ b.den = 1) →
      (2 * a').den = 1 → (2 * b').den = 1 → ¬ (a'.den = 1 ∧ b'.den = 1) →
      ¬ ((a - a').den = 1 ∧ (b - b').den = 1) →
      PeriodPair.weierstrassP L (mat_110 L a b) - c / 3 ≠
        PeriodPair.weierstrassP L (mat_110 L a' b') - c / 3 := by
    intro a b a' b' ha hb hn ha' hb' hn' hd heq
    have h := hinj L (mat_110 L a b) (mat_110 L a' b') (fun h => hn ((half_characteristic_mem_level L a b).1 h))
      (fun h => hn' ((half_characteristic_mem_level L a' b').1 h)) (by linear_combination heq)
      (by rw [deriv_weierstrass_p_half_period_eq_zero L a b ha hb, deriv_weierstrass_p_half_period_eq_zero L a' b' ha' hb'])
    rw [graded_operator_expansion_subset, half_characteristic_mem_level] at h
    exact hd h
  exact separable_of_three_distinct_roots _ (weierstrass_cubic_monic_1 L c) (nat_degree_cubic_le L c) _ _ _
    (hr (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num))
    (hr 0 (1 / 2) (by norm_num) (by norm_num) (by norm_num))
    (hr (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num))
    (hd _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (hd _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (hd _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))

theorem coordinate_weight_eq {l : ℂ} (Λ : PeriodPairCorrespondence l) (v : Fin 4 → ℂ) (i : Fin 4) :
    Λ.exists_monic_division_degree_bound v (definable_exists_coordinates i) = v i • (2 * integer_constraint_entry i) := by
  simp only [PeriodPairCorrespondence.exists_monic_division_degree_bound, PeriodPairCorrespondence.generated_algebra_coordinate_derivation, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, definable_exists_coordinates,
    MvPolynomial.pderiv_X]
  fin_cases i <;> simp [Fin.ext_iff]

theorem aeval_derivative_formula {l : ℂ} (Λ : PeriodPairCorrespondence l) (v : Fin 4 → ℂ) (i : Fin 4) :
    Λ.exists_monic_division_degree_bound v (integer_constraint_entry i) = v i • Polynomial.aeval (definable_exists_coordinates i) (Polynomial.derivative (Λ.trace_mul_nilpotent_eq_zero i)) := by
  simp only [PeriodPairCorrespondence.exists_monic_division_degree_bound, PeriodPairCorrespondence.generated_algebra_coordinate_derivation, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, integer_constraint_entry,
    MvPolynomial.pderiv_X]
  fin_cases i <;> simp [Fin.ext_iff]

end

end residue_matrix_condition_6.WeierstrassPolynomials_1.PolynomialDifferentiation

namespace residue_matrix_condition_6.WeierstrassPolynomials_1

open residue_matrix_condition_6.WeierstrassPolynomials_1.PolynomialDifferentiation residue_matrix_condition_6.WeierstrassPolynomials_1.Z

theorem weierstrass_polynomial_derivative : residue_matrix_condition_6.WeierstrassPolynomials_1.Z.polynomial_differentiation_property_1 := by
  intro l Λ z hz b hb
  have hle : derivation_commutator_identity Λ ≤ RingHom.ker (MvPolynomial.aeval (Λ.exists_bounded_degree_map z)).toRingHom := by
    rw [derivation_commutator_identity, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have hzi : z i ∉ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice := hz i
    simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      map_sub, map_pow, ← Polynomial.aeval_algHom_apply]
    simp only [definable_exists_coordinates, integer_constraint_entry, MvPolynomial.aeval_X, period_coordinate_cast_add, period_component_apply, Polynomial.coe_aeval_eq_eval,
      PeriodPairCorrespondence.trace_mul_nilpotent_eq_zero, PeriodPairCorrespondence.period_coordinate_eq_ratio, PeriodPairCorrespondence.weierstrass_function_component]
    rw [eval_shifted_weierstrass_cubic _ _ _ hzi]
    ring
  exact hle hb

theorem weierstrass_finite_index_condition : residue_matrix_condition_6.WeierstrassPolynomials_1.Z.polynomial_coordinate_condition_8 := by
  intro hinj l Λ i
  exact weierstrass_cubic_separable hinj _ _

theorem weierstrass_polynomial_relation : residue_matrix_condition_6.WeierstrassPolynomials_1.Z.polynomial_relation_hypothesis_2 := by
  intro hinj l Λ p hp h_le_2740 i c hxc v wed_100
  by_contra h_loc_18471
  have := hp
  let π := Ideal.Quotient.mkₐ ℂ p
  have hπ : ∀ b, b ∈ p ↔ π b = 0 := fun b => (Ideal.Quotient.eq_zero_iff_mem).symm
  have h_inj_180 : Function.Injective (algebraMap ℂ (GeneratedDegreeBound ⧸ p)) := (algebraMap ℂ (GeneratedDegreeBound ⧸ p)).injective
  have hx : π (definable_exists_coordinates i) = algebraMap ℂ _ c := by
    have := (hπ _).1 hxc
    rw [map_sub, sub_eq_zero] at this
    rw [this]
    simp [π]
  have hdx : Λ.exists_monic_division_degree_bound v (definable_exists_coordinates i) ∈ p := by
    have := wed_100 _ hxc
    simpa using this
  have hy : integer_constraint_entry i ∈ p := by
    rw [coordinate_weight_eq] at hdx
    rw [hπ] at hdx ⊢
    rw [map_smul, map_mul, Algebra.smul_def, map_ofNat] at hdx
    have h2 : (2 : GeneratedDegreeBound ⧸ p) = algebraMap ℂ _ 2 := (map_ofNat _ 2).symm
    rw [h2, ← mul_assoc, ← map_mul] at hdx
    rcases mul_eq_zero.1 hdx with h | h
    · exact absurd (h_inj_180 (h.trans (map_zero _).symm)) (mul_ne_zero h_loc_18471 two_ne_zero)
    · exact h
  have exi_115 : ∀ P : Polynomial ℂ, π (Polynomial.aeval (definable_exists_coordinates i) P) = algebraMap ℂ _ (P.eval c) := by
    intro P
    rw [← Polynomial.aeval_algHom_apply, hx, Polynomial.aeval_algebraMap_apply,
      Polynomial.coe_aeval_eq_eval]
  have hf : (Λ.trace_mul_nilpotent_eq_zero i).eval c = 0 := by
    have hc : integer_constraint_entry i ^ 2 - Polynomial.aeval (definable_exists_coordinates i) (Λ.trace_mul_nilpotent_eq_zero i) ∈ p := h_le_2740 (Ideal.subset_span ⟨i, rfl⟩)
    rw [hπ, map_sub, map_pow, (hπ _).1 hy, exi_115] at hc
    apply h_inj_180
    simpa using hc
  have hf' : (Polynomial.derivative (Λ.trace_mul_nilpotent_eq_zero i)).eval c = 0 := by
    have hd := wed_100 _ hy
    rw [aeval_derivative_formula, hπ, map_smul, exi_115, Algebra.smul_def, ← map_mul] at hd
    have := h_inj_180 (hd.trans (map_zero _).symm)
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h h_loc_18471
    · exact h
  have hs := (weierstrass_finite_index_condition hinj l Λ i).aeval_derivative_ne_zero (x := c)
    (by rw [Polynomial.coe_aeval_eq_eval]; exact hf)
  rw [Polynomial.coe_aeval_eq_eval] at hs
  exact hs hf'

end residue_matrix_condition_6.WeierstrassPolynomials_1
