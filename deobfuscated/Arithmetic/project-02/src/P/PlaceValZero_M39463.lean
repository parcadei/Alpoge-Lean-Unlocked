import P.GradedCoefficientSystem_M40050

namespace w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate

open IntermediateField Polynomial
open scoped NNReal Classical

namespace ValuationTower_4

section FixedPairDecomposition
variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

theorem place_val_zero (intermediate_field_matrix_condition_8 : Bou_101) (P : Place_1 k F) : P.val 0 = 0 := by
  unfold Place_1.val
  split_ifs with h
  · have hs := Classical.choose_spec h
    by_contra eva_108
    rcases hs with hs | hs
    · rw [zero_sub, neg_eq_zero] at hs
      exact eva_108 ((algebraMap k F).injective (hs.trans (map_zero _).symm))
    · rw [zero_sub, ← map_neg] at hs
      have h2 := intermediate_field_matrix_condition_8.field_algebra_condition k F P _ (neg_ne_zero.mpr eva_108)
      omega
  · rfl

theorem place_matrix_identity (intermediate_field_matrix_condition_8 : Bou_101) (P : Place_1 k F) (z : F) : ∀ n, P.exists_extension_of_bounded_punctured z 0 n = 0
  | 0 => by simp [Place_1.exists_extension_of_bounded_punctured]
  | n + 1 => by simp [Place_1.exists_extension_of_bounded_punctured, place_matrix_identity intermediate_field_matrix_condition_8 P z n, place_val_zero intermediate_field_matrix_condition_8 P]

theorem local_coeff_zero (intermediate_field_matrix_condition_8 : Bou_101) (P : Place_1 k F) (z : F) (i : ℤ) : P.exists_nonzero_coeff_expansion z i 0 = 0 := by
  unfold Place_1.exists_nonzero_coeff_expansion
  split_ifs
  · rfl
  · rw [place_matrix_identity intermediate_field_matrix_condition_8 P z, place_val_zero intermediate_field_matrix_condition_8 P]

theorem coeff_eq_zero_of_lt_order_1 (intermediate_field_matrix_condition_8 : Bou_101) (P : Place_1 k F) {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) {f : F} {n : ℤ}
    (hf : P.finrank_le_sum_local_contributions n f) {i : ℤ} (hi : i < n) : P.exists_nonzero_coeff_expansion z i f = 0 := by
  by_cases h0 : f = 0
  · subst h0; exact local_coeff_zero intermediate_field_matrix_condition_8 P z i
  · rcases hf with h | h
    · exact absurd h h0
    · exact (intermediate_field_matrix_condition_8.field_algebra_condition_21 k F P z f hz h0).1 i (by omega)

theorem order_ge_of_coeffs_vanish (intermediate_field_matrix_condition_8 : Bou_101) (P : Place_1 k F) {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) {f : F} {n : ℤ}
    (h : ∀ i < n, P.exists_nonzero_coeff_expansion z i f = 0) : P.finrank_le_sum_local_contributions n f := by
  by_cases h0 : f = 0
  · exact Or.inl h0
  · right
    by_contra hlt
    push_neg at hlt
    exact (intermediate_field_matrix_condition_8.field_algebra_condition_21 k F P z f hz h0).2 (h _ hlt)

theorem expansion_coeff_eq (intermediate_field_matrix_condition_8 : Bou_101) (P : Place_1 k F) {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) (f : F) (i : ℤ) :
    (P.exists_dual_tangent_expansion z f).coeff i = P.exists_nonzero_coeff_expansion z i f := by
  have h_loc_15932 : (Function.support fun i => P.exists_nonzero_coeff_expansion z i f).IsPWO := by
    by_cases h0 : f = 0
    · subst h0; simp [local_coeff_zero intermediate_field_matrix_condition_8 P z]
    · refine Set.isPWO_iff_isWF.mpr (BddBelow.isWF ⟨P.valuation_pow_degree_le_of_total_degree_le f, fun i hi => ?_⟩)
      by_contra h
      exact hi ((intermediate_field_matrix_condition_8.field_algebra_condition_21 k F P z f hz h0).1 i (not_le.mp h))
  unfold Place_1.exists_dual_tangent_expansion
  rw [dif_pos h_loc_15932]

theorem expansion_coeff_sub_smul (intermediate_field_matrix_condition_8 : Bou_101) (P : Place_1 k F) {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) (f g : F) (c : k)
    (i : ℤ) : P.exists_nonzero_coeff_expansion z i (f - algebraMap k F c * g) = P.exists_nonzero_coeff_expansion z i f - c * P.exists_nonzero_coeff_expansion z i g := by
  obtain ⟨φ, hφ, -⟩ := intermediate_field_matrix_condition_8.extension_algebra_condition_1 k F P z hz
  have hs : ∀ x : LaurentSeries k, (algebraMap k (LaurentSeries k) c * x).coeff i = c * x.coeff i := fun x => by
    simp [HahnSeries.algebraMap_apply']
  rw [← expansion_coeff_eq intermediate_field_matrix_condition_8 P hz, ← hφ, map_sub, map_mul, AlgHom.commutes, HahnSeries.coeff_sub, hs, hφ, hφ,
    expansion_coeff_eq intermediate_field_matrix_condition_8 P hz, expansion_coeff_eq intermediate_field_matrix_condition_8 P hz]

end FixedPairDecomposition

theorem derivation_inv {Ω : Type} [Field Ω] (d : Derivation ℤ Ω Ω) (x : Ω) : d x⁻¹ = -(x⁻¹ ^ 2 * d x) := by
  rw [Derivation.leibniz_inv, smul_eq_mul, neg_mul]

def exists_bounded_stabilizer_lift {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (N : IntermediateField K Ω) (d : Derivation ℤ Ω Ω)
    (h : ∀ x ∈ N, d x ∈ N) : Derivation ℤ N N :=
  Derivation.mk'
    { toFun := fun x => ⟨d x, h x x.2⟩
      map_add' := fun x y => Subtype.ext (by simp)
      map_smul' := fun n x => Subtype.ext (by simp) }
    fun x y => Subtype.ext (by simp [Derivation.leibniz, smul_eq_mul])

theorem coe_restricted_derivation {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (N : IntermediateField K Ω)
    (d : Derivation ℤ Ω Ω) (h : ∀ x ∈ N, d x ∈ N) (x : N) : (exists_bounded_stabilizer_lift N d h x : Ω) = d x := rfl

noncomputable def restrict_derivation_to_invariant_subfield {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (d : Derivation ℤ Ω Ω)
    (h : ∀ c : L, ∃ c', d (algebraMap L Ω c) = algebraMap L Ω c') : Derivation ℤ L L :=
  Derivation.mk'
    { toFun := fun c => Classical.choose (h c)
      map_add' := fun x y => (algebraMap L Ω).injective (by
        have e1 := (Classical.choose_spec (h x)).symm
        have e2 := (Classical.choose_spec (h y)).symm
        have spe_100 := (Classical.choose_spec (h (x + y))).symm
        rw [spe_100]; simp only [e1, e2, map_add])
      map_smul' := fun n x => (algebraMap L Ω).injective (by
        have e1 := (Classical.choose_spec (h x)).symm
        have spe_100 := (Classical.choose_spec (h (n • x))).symm
        rw [spe_100]; simp only [RingHom.id_apply, e1, map_zsmul]) }
    fun x y => (algebraMap L Ω).injective (by
      have e1 := (Classical.choose_spec (h x)).symm
      have e2 := (Classical.choose_spec (h y)).symm
      have spe_100 := (Classical.choose_spec (h (x * y))).symm
      show algebraMap L Ω (Classical.choose (h (x * y))) =
        algebraMap L Ω (x • Classical.choose (h y) + y • Classical.choose (h x))
      rw [spe_100]; simp only [e1, e2, map_add, map_mul, smul_eq_mul, Derivation.leibniz])

theorem algebra_map_restrict_derivation {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (d : Derivation ℤ Ω Ω)
    (h : ∀ c : L, ∃ c', d (algebraMap L Ω c) = algebraMap L Ω c') (c : L) :
    algebraMap L Ω (restrict_derivation_to_invariant_subfield d h c) = d (algebraMap L Ω c) := (Classical.choose_spec (h c)).symm

theorem der_100 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (hB : TrivialPolynomialReduction L t)
    (d : Derivation ℤ Ω Ω) (h_le_6417 : ∀ c : L, ∃ c', d (algebraMap L Ω c) = algebraMap L Ω c')
    (N : IntermediateField L⟮t⟯ Ω) (ht : d t ∈ N) : ∀ x ∈ N, d x ∈ N := by
  haveI := hB.char
  have hsub : ∀ y : Ω, y ∈ L⟮t⟯ → y ∈ N := fun y hy => N.algebraMap_mem ⟨y, hy⟩
  let T : Subfield Ω :=
    { carrier := {x | x ∈ N ∧ d x ∈ N}
      mul_mem' := fun {x y} hx hy => ⟨mul_mem hx.1 hy.1, by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        exact add_mem (mul_mem hx.1 hy.2) (mul_mem hy.1 hx.2)⟩
      one_mem' := ⟨one_mem N, by rw [Derivation.map_one_eq_zero]; exact zero_mem N⟩
      add_mem' := fun {x y} hx hy => ⟨add_mem hx.1 hy.1, by rw [map_add]; exact add_mem hx.2 hy.2⟩
      zero_mem' := ⟨zero_mem N, by rw [map_zero]; exact zero_mem N⟩
      neg_mem' := fun {x} hx => ⟨neg_mem hx.1, by rw [map_neg]; exact neg_mem hx.2⟩
      inv_mem' := fun x hx => ⟨inv_mem hx.1, by
        rw [derivation_inv d x]
        exact neg_mem (mul_mem (pow_mem (inv_mem hx.1) 2) hx.2)⟩ }
  have h_ne_zero_522 : ∀ c : L, algebraMap L Ω c ∈ T := fun c => by
    obtain ⟨c', hc'⟩ := h_le_6417 c
    exact ⟨hsub _ (IntermediateField.algebraMap_mem _ c), by
      rw [hc']; exact hsub _ (IntermediateField.algebraMap_mem _ c')⟩
  have hle : L⟮t⟯ ≤ T.toIntermediateField h_ne_zero_522 :=
    IntermediateField.adjoin_simple_le_iff.mpr ⟨hsub _ (IntermediateField.mem_adjoin_simple_self L t), ht⟩
  have h1 : ∀ y ∈ L⟮t⟯, d y ∈ N := fun y hy => (hle hy).2
  intro x hx
  have key : ∀ p : (L⟮t⟯)[X], d (aeval x p) - aeval x (derivative p) * d x ∈ N := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      have e : d (aeval x (p + q)) - aeval x (derivative (p + q)) * d x =
          (d (aeval x p) - aeval x (derivative p) * d x) + (d (aeval x q) - aeval x (derivative q) * d x) := by
        simp only [map_add, Polynomial.derivative_add]; ring
      rw [e]; exact add_mem hp hq
    | monomial n a =>
      have e : d (aeval x (monomial n a)) - aeval x (derivative (monomial n a)) * d x =
          x ^ n * d (algebraMap L⟮t⟯ Ω a) := by
        rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial,
          Derivation.leibniz, Derivation.leibniz_pow]
        simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
        ring
      rw [e]; exact mul_mem (pow_mem hx n) (h1 _ a.2)
  have halg : IsIntegral L⟮t⟯ x := (hB.alg.isAlgebraic x).isIntegral
  haveI : CharZero L⟮t⟯ := charZero_of_injective_algebraMap (algebraMap L L⟮t⟯).injective
  have hsep : (minpoly L⟮t⟯ x).Separable := (minpoly.irreducible halg).separable
  have h0 := key (minpoly L⟮t⟯ x)
  rw [minpoly.aeval, map_zero, zero_sub] at h0
  have eva_108 := hsep.aeval_derivative_ne_zero (minpoly.aeval L⟮t⟯ x)
  have hmem : aeval x (derivative (minpoly L⟮t⟯ x)) ∈ N := by
    have := Polynomial.aeval_algebraMap_apply Ω (⟨x, hx⟩ : N) (derivative (minpoly L⟮t⟯ x))
    rw [show algebraMap N Ω ⟨x, hx⟩ = x from rfl] at this
    rw [this]; exact SetLike.coe_mem _
  have := mul_mem (inv_mem hmem) (neg_mem h0)
  rwa [neg_neg, ← mul_assoc, inv_mul_cancel₀ eva_108, one_mul] at this

end ValuationTower_4

set_option maxHeartbeats 2000000 in
open ValuationTower_4 in
theorem integral_matrix_extension_principle : integral_matrix_condition_21 := by
  intro intermediate_field_matrix_condition_8 scale_dominates_family L Ω _ _ _ t hB b d u h_le_6417 hu0 hu1 hdu
  have signed_level_action_growth_bounds := scale_dominates_family.mean L Ω t hB
  haveI := hB.char
  have core : ∀ c : Ω, b.1 (d c) ≤ b.1 c ∧ ((∀ c, d (algebraMap L Ω c) = 0) → d u = u → c ≠ 0 →
      ∃ ρ : ℚ, eta_100 (b.1 c) = ρ * eta_100 (b.1 u) ∧ b.1 (d c / c - ρ) < 1) := by
    intro c
    obtain ⟨N, -, hs, -⟩ := signed_level_action_growth_bounds.level ⟨⊥, inferInstance⟩ {d t, u, c}
    have hdt : d t ∈ N.1 := hs _ (by simp)
    have hu : u ∈ N.1 := hs _ (by simp)
    have hc : c ∈ N.1 := hs _ (by simp)
    have hst := der_100 hB d h_le_6417 N.1 hdt
    obtain ⟨h_loc_11649, π, -, -, hlg, -⟩ := signed_level_action_growth_bounds.exists_finsupp_finite_place_exponents N
    obtain ⟨hunit, -, -⟩ := signed_level_action_growth_bounds.eventually_norm_sub_fderiv_le_second_variable N b
    letI := h_loc_11649
    set P := π b with hP
    obtain ⟨z, hz⟩ := intermediate_field_matrix_condition_8.algebraic_extension_condition_3 L N.1 P
    set a := exists_bounded_stabilizer_lift N.1 d hst with ha
    set bL := restrict_derivation_to_invariant_subfield d h_le_6417 with hbL
    have hcomp : ∀ c : L, a (algebraMap L N.1 c) = algebraMap L N.1 (bL c) := fun c =>
      Subtype.ext ((algebra_map_restrict_derivation d h_le_6417 c).symm)
    obtain ⟨-, complex_function_pairing⟩ := intermediate_field_matrix_condition_8.field_finset_condition L N.1 P z a bL hz hcomp
    have h_loc_12367 : ∀ y : N.1, y ≠ 0 → (b.1 (y : Ω) : ℝ) = Real.exp (-(P.valuation_pow_degree_le_of_total_degree_le y * b.exists_adjoin_coeffs_of_valuation_cover N)) := by
      intro y hy
      have hpos : (0 : ℝ) < b.1 (y : Ω) := by
        have : b.1 (y : Ω) ≠ 0 := (Valuation.ne_zero_iff _).mpr (fun h => hy (Subtype.ext h))
        exact_mod_cast pos_iff_ne_zero.mpr this
      have h := hlg b y
      unfold eta_100 at h
      rw [← Real.exp_log hpos]
      congr 1
      linarith
    have disc_le_pair_of_derivation_basis_eq_height_bound : ∀ y y' : N.1, y' ≠ 0 → P.finrank_le_sum_local_contributions (P.valuation_pow_degree_le_of_total_degree_le y') y → b.1 (y : Ω) ≤ b.1 (y' : Ω) := by
      intro y y' hy' h
      by_cases hy : y = 0
      · rw [hy]; simp
      · rcases h with h | h
        · exact absurd h hy
        · rw [← NNReal.coe_le_coe, h_loc_12367 y hy, h_loc_12367 y' hy', Real.exp_le_exp]
          have : (P.valuation_pow_degree_le_of_total_degree_le y' : ℝ) ≤ P.valuation_pow_degree_le_of_total_degree_le y := by exact_mod_cast h
          nlinarith
    have h_loc_9601 : ∀ y y' : N.1, y' ≠ 0 → P.finrank_le_sum_local_contributions (P.valuation_pow_degree_le_of_total_degree_le y' + 1) y → b.1 (y : Ω) < b.1 (y' : Ω) := by
      intro y y' hy' h
      by_cases hy : y = 0
      · rw [hy]
        have : b.1 (y' : Ω) ≠ 0 := (Valuation.ne_zero_iff _).mpr (fun h => hy' (Subtype.ext h))
        simpa using pos_iff_ne_zero.mpr this
      · rcases h with h | h
        · exact absurd h hy
        · rw [← NNReal.coe_lt_coe, h_loc_12367 y hy, h_loc_12367 y' hy', Real.exp_lt_exp]
          have : (P.valuation_pow_degree_le_of_total_degree_le y' : ℝ) + 1 ≤ P.valuation_pow_degree_le_of_total_degree_le y := by exact_mod_cast h
          nlinarith
    have h_loc_13035 : ∀ y y' : N.1, y' ≠ 0 → b.1 (y : Ω) ≤ b.1 (y' : Ω) → P.finrank_le_sum_local_contributions (P.valuation_pow_degree_le_of_total_degree_le y') y := by
      intro y y' hy' h
      by_cases hy : y = 0
      · exact Or.inl hy
      · right
        rw [← NNReal.coe_le_coe, h_loc_12367 y hy, h_loc_12367 y' hy', Real.exp_le_exp] at h
        have : (P.valuation_pow_degree_le_of_total_degree_le y' : ℝ) ≤ P.valuation_pow_degree_le_of_total_degree_le y := by nlinarith
        exact_mod_cast this
    set hlo_163 : N.1 := ⟨u, hu⟩ with h_loc_12846
    have h_ne_zero_211 : hlo_163 ≠ 0 := fun h => hu0 (congrArg Subtype.val h)
    set e := P.valuation_pow_degree_le_of_total_degree_le hlo_163 with he
    have he1 : 1 ≤ e := by
      have h := NNReal.coe_lt_coe.mpr hu1
      rw [show (u : Ω) = (hlo_163 : Ω) from rfl, h_loc_12367 hlo_163 h_ne_zero_211, NNReal.coe_one, ← Real.exp_zero, Real.exp_lt_exp] at h
      by_contra hh
      have : (e : ℝ) ≤ 0 := by exact_mod_cast (by omega : e ≤ 0)
      nlinarith
    have hau : P.finrank_le_sum_local_contributions e (a hlo_163) := h_loc_13035 (a hlo_163) hlo_163 h_ne_zero_211 hdu
    have h_loc_7318 : P.finrank_le_sum_local_contributions e hlo_163 := Or.inr le_rfl
    have hce : P.exists_nonzero_coeff_expansion z e hlo_163 ≠ 0 := (intermediate_field_matrix_condition_8.field_algebra_condition_21 L N.1 P z hlo_163 hz h_ne_zero_211).2
    have hme_113 : (e : L) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    have coordinate_height_bound_one : P.finrank_le_sum_local_contributions 1 (a z) := by
      by_contra hcon
      have h_ne_zero_1110 : a z ≠ 0 := fun h => hcon (Or.inl h)
      have hm : P.valuation_pow_degree_le_of_total_degree_le (a z) ≤ 0 := by
        by_contra h'; exact hcon (Or.inr (by omega))
      set m := P.valuation_pow_degree_le_of_total_degree_le (a z) with hm'
      have h := complex_function_pairing hlo_163 (e + m - 1)
      rw [show e + m - 1 + 1 - P.valuation_pow_degree_le_of_total_degree_le hlo_163 = m by omega, Finset.Icc_self, Finset.sum_singleton,
        show e + m - 1 - m + 1 = e by ring, coeff_eq_zero_of_lt_order_1 intermediate_field_matrix_condition_8 P hz hau (by omega : e + m - 1 < e),
        coeff_eq_zero_of_lt_order_1 intermediate_field_matrix_condition_8 P hz h_loc_7318 (by omega : e + m - 1 < e), map_zero, zero_add] at h
      have commute_adjoin_of_commute_pow : P.exists_nonzero_coeff_expansion z m (a z) ≠ 0 := (intermediate_field_matrix_condition_8.field_algebra_condition_21 L N.1 P z (a z) hz h_ne_zero_1110).2
      exact mul_ne_zero (mul_ne_zero commute_adjoin_of_commute_pow hme_113) hce h.symm
    have h_loc_15018 : ∀ y : N.1, y ≠ 0 → P.finrank_le_sum_local_contributions (P.valuation_pow_degree_le_of_total_degree_le y) (a y) := by
      intro y hy
      by_contra hcon
      have h_ne_zero_228 : a y ≠ 0 := fun h => hcon (Or.inl h)
      have hlt : P.valuation_pow_degree_le_of_total_degree_le (a y) < P.valuation_pow_degree_le_of_total_degree_le y := by
        by_contra h'; exact hcon (Or.inr (by omega))
      have h := (intermediate_field_matrix_condition_8.field_algebra_condition_21 L N.1 P z (a y) hz h_ne_zero_228).2
      apply h
      rw [complex_function_pairing y, coeff_eq_zero_of_lt_order_1 intermediate_field_matrix_condition_8 P hz (Or.inr le_rfl : P.finrank_le_sum_local_contributions (P.valuation_pow_degree_le_of_total_degree_le y) y) hlt, map_zero, zero_add]
      refine Finset.sum_eq_zero fun j hj => ?_
      by_cases h_loc_21498 : a z = 0
      · rw [h_loc_21498, local_coeff_zero intermediate_field_matrix_condition_8 P z, zero_mul, zero_mul]
      · rcases coordinate_height_bound_one with h1 | h1
        · exact absurd h1 h_loc_21498
        · rw [Finset.mem_Icc] at hj; omega
    refine ⟨?_, fun h0 h1 hc0 => ?_⟩
    · by_cases hc0 : c = 0
      · simp [hc0]
      · have hy : (⟨c, hc⟩ : N.1) ≠ 0 := fun h => hc0 (congrArg Subtype.val h)
        exact disc_le_pair_of_derivation_basis_eq_height_bound (a ⟨c, hc⟩) ⟨c, hc⟩ hy (h_loc_15018 _ hy)
    · have h_loc_15884 : ∀ x, bL x = 0 := fun x => (algebraMap L Ω).injective (by
        rw [map_zero, hbL, algebra_map_restrict_derivation, h0])
      have haU : a hlo_163 = hlo_163 := Subtype.ext h1
      have h_ne_zero_1110 : a z ≠ 0 := by
        intro h_loc_8439
        have h := complex_function_pairing hlo_163 e
        rw [haU, h_loc_15884, zero_add, Finset.sum_eq_zero (fun j _ => by rw [h_loc_8439, local_coeff_zero intermediate_field_matrix_condition_8 P z, zero_mul, zero_mul])]
          at h
        exact hce h
      have hm1 : P.valuation_pow_degree_le_of_total_degree_le (a z) = 1 := by
        rcases coordinate_height_bound_one with h | h
        · exact absurd h h_ne_zero_1110
        · by_contra eva_108
          have h2 := complex_function_pairing hlo_163 e
          rw [haU, h_loc_15884, zero_add, Finset.Icc_eq_empty (by omega), Finset.sum_empty] at h2
          exact hce h2
      have hγ : P.exists_nonzero_coeff_expansion z 1 (a z) * (e : L) = 1 := by
        have h2 := complex_function_pairing hlo_163 e
        rw [haU, h_loc_15884, zero_add, hm1, show e + 1 - P.valuation_pow_degree_le_of_total_degree_le hlo_163 = 1 by omega, Finset.Icc_self, Finset.sum_singleton,
          show e - 1 + 1 = e by ring] at h2
        have : P.exists_nonzero_coeff_expansion z e hlo_163 * (P.exists_nonzero_coeff_expansion z 1 (a z) * (e : L)) = P.exists_nonzero_coeff_expansion z e hlo_163 * 1 := by
          rw [mul_one]; nth_rewrite 2 [h2]; ring
        exact mul_left_cancel₀ hce this
      set y : N.1 := ⟨c, hc⟩ with hy'
      have hy : y ≠ 0 := fun h => hc0 (congrArg Subtype.val h)
      set r := P.valuation_pow_degree_le_of_total_degree_le y with hr
      refine ⟨(r : ℚ) / e, ?_, ?_⟩
      · rw [show (c : Ω) = (y : Ω) from rfl, show (u : Ω) = (hlo_163 : Ω) from rfl, hlg b y, hlg b hlo_163]
        have : (e : ℝ) ≠ 0 := by exact_mod_cast (by omega : e ≠ 0)
        rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
        field_simp
        try ring
      · set ρ : ℚ := (r : ℚ) / e with hρ
        set g : N.1 := a y - algebraMap L N.1 (ρ : L) * y with hg
        have h_loc_14869 : (ρ : L) = (r : L) / (e : L) := by rw [hρ]; push_cast; ring
        have hcg : ∀ i < r + 1, P.exists_nonzero_coeff_expansion z i g = 0 := by
          intro i hi
          rw [hg, expansion_coeff_sub_smul intermediate_field_matrix_condition_8 P hz]
          rcases lt_or_eq_of_le (Int.lt_add_one_iff.mp hi) with hi | hi
          · rw [coeff_eq_zero_of_lt_order_1 intermediate_field_matrix_condition_8 P hz (h_loc_15018 y hy) hi, coeff_eq_zero_of_lt_order_1 intermediate_field_matrix_condition_8 P hz (Or.inr le_rfl : P.finrank_le_sum_local_contributions r y) hi, mul_zero,
              sub_zero]
          · subst hi
            rw [complex_function_pairing y, h_loc_15884, zero_add, hm1, show P.valuation_pow_degree_le_of_total_degree_le y + 1 - P.valuation_pow_degree_le_of_total_degree_le y = 1 by ring, Finset.Icc_self,
              Finset.sum_singleton, show P.valuation_pow_degree_le_of_total_degree_le y - 1 + 1 = P.valuation_pow_degree_le_of_total_degree_le y by ring, h_loc_14869,
              eq_inv_of_mul_eq_one_left hγ]
            field_simp
            ring
        have hgb : b.1 (g : Ω) < b.1 (y : Ω) := h_loc_9601 g y hy (order_ge_of_coeffs_vanish intermediate_field_matrix_condition_8 P hz hcg)
        have mem_bot_of_is_algebraic : (g : Ω) = d c - (ρ : Ω) * c := by
          rw [hg, ← map_ratCast (algebraMap L Ω)]
          rfl
        have : d c / c - (ρ : Ω) = (d c - (ρ : Ω) * c) / c := by field_simp
        rw [this, map_div₀, ← mem_bot_of_is_algebraic]
        have hpos : 0 < b.1 (y : Ω) := by
          have : b.1 (y : Ω) ≠ 0 := (Valuation.ne_zero_iff _).mpr (fun h => hy (Subtype.ext h))
          exact pos_iff_ne_zero.mpr this
        exact (div_lt_one hpos).mpr hgb
  exact ⟨fun c => (core c).1, fun h0 h1 c hc => (core c).2 h0 h1 hc⟩

end w_arith.IntermediateFieldIndependence_2.uniform_ideal_estimate
