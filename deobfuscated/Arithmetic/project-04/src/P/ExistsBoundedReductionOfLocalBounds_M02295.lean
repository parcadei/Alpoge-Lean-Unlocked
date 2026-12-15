import Mathlib
import P.LogProductRatioLeMatrixBound_M49818
import P.PolynomialNormMulLe_M72770
import P.SumPullbackEqOfBilinearFormEq_M10597

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.X.RationalCoefficientMap

open MvPolynomial residue_matrix_condition_6.G residue_matrix_condition_6.E

noncomputable section

abbrev MapComplexityBound : Type := MvPolynomial (Fin 10) ℚ

abbrev map_mod_principal : LocalScaleSystem →+* MapComplexityBound := map (Int.castRingHom ℚ)

theorem int_cast_rat_injective : Function.Injective (Int.castRingHom ℚ) := RingHom.injective_int _

theorem rational_matrix_cast_injective : Function.Injective map_mod_principal := map_injective _ int_cast_rat_injective

theorem total_degree_map_mod_principal (p : LocalScaleSystem) : (map_mod_principal p).totalDegree = p.totalDegree := by
  unfold totalDegree; rw [support_map_of_injective _ int_cast_rat_injective]

theorem vars_map_mod_principal (p : LocalScaleSystem) : (map_mod_principal p).vars = p.vars := vars_map_of_injective _ int_cast_rat_injective

theorem variable_condition_map_mod_principal {w : Fin 10} {N : LocalScaleSystem} (h : polynomial_variable_condition_1 w N) : polynomial_variable_condition_1 w (map_mod_principal N) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [vars_map_mod_principal]; exact h.1.1
  · rw [total_degree_map_mod_principal, coeff_map]; exact fun h' => h.1.2 (int_cast_rat_injective (by simpa using h'))
  · rw [total_degree_map_mod_principal]; exact h.2

theorem total_degree_le_mul_left (p q : MapComplexityBound) (hp : p ≠ 0) : q.totalDegree ≤ (p * q).totalDegree := by
  by_cases hq : q = 0
  · simp [hq]
  · rw [totalDegree_mul_of_isDomain hp hq]; omega

theorem is_unit_of_common_dvd (w : Fin 10) (N R d : MapComplexityBound) (hN : polynomial_variable_condition_1 w N) (hR : R ≠ 0)
    (h_loc_16840 : ∀ m ∈ R.support, m w = 0) (h1 : d ∣ N) (h2 : d ∣ R) : IsUnit d := by
  obtain ⟨e, he⟩ := h1
  obtain ⟨f, hf⟩ := h2
  have lie_103 : N ≠ 0 := by
    intro h; have := hN.2; rw [h, totalDegree_zero] at this; omega
  have hd : d ≠ 0 := by rintro rfl; rw [zero_mul] at he; exact lie_103 he
  have he0 : e ≠ 0 := by rintro rfl; rw [mul_zero] at he; exact lie_103 he
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by rintro rfl; rw [mul_zero] at hf; exact hR hf
  have h_loc_23105 : degreeOf w R = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_le_iff).mpr fun m hm => (h_loc_16840 m hm).le)
  have h_loc_24226 : degreeOf w d = 0 := by rw [hf, degreeOf_mul_eq hd eq_zero_of_rat_mul_integral] at h_loc_23105; omega
  have h_le_1960 : N.totalDegree ≤ degreeOf w N := by
    have hm : Finsupp.single w N.totalDegree ∈ N.support := mem_support_iff.mpr hN.1.2
    simpa using monomial_le_degreeOf w hm
  have exists_weighted_homogeneous_monic_relation := totalDegree_mul_of_isDomain hd he0
  rw [← he] at exists_weighted_homogeneous_monic_relation
  have h3 : degreeOf w N = degreeOf w e := by rw [he, degreeOf_mul_eq hd he0, h_loc_24226, zero_add]
  have h4 := degreeOf_le_totalDegree e w
  have has_matrix_derivative_at_ratio : d.totalDegree = 0 := by omega
  rw [totalDegree_eq_zero_iff_eq_C] at has_matrix_derivative_at_ratio
  have hc : d.coeff 0 ≠ 0 := by intro h; rw [h, map_zero] at has_matrix_derivative_at_ratio; exact hd has_matrix_derivative_at_ratio
  rw [has_matrix_derivative_at_ratio]
  exact (isUnit_iff_ne_zero.mpr hc).map C

theorem local_scale_reduction (w : Fin 10) (z : ℕ) (hz : w.val + 1 = z) (is_compatible_lie_extension exi_122 : LocalScaleSystem) (hN : polynomial_variable_condition_1 w is_compatible_lie_extension)
    (hc : local_scale_comparison_1 z is_compatible_lie_extension exi_122) : IsRelPrime (map_mod_principal is_compatible_lie_extension) (map_mod_principal exi_122) := by
  obtain ⟨A, B, -, -, eva_108, wed_100⟩ := hc
  intro d h1 h2
  refine is_unit_of_common_dvd w (map_mod_principal is_compatible_lie_extension) (map_mod_principal (A * is_compatible_lie_extension + B * exi_122)) d (variable_condition_map_mod_principal hN) ?_ ?_ h1 ?_
  · exact fun h => eva_108 (rational_matrix_cast_injective (by simpa using h))
  · intro m hm
    rw [support_map_of_injective _ int_cast_rat_injective] at hm
    by_contra hmw
    have hw : w ∈ (A * is_compatible_lie_extension + B * exi_122).vars := (mem_vars_iff_mem_support w).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hmw⟩
    have := wed_100 hw
    simp [digit_indices] at this; omega
  · rw [map_add, map_mul, map_mul]
    exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)

def exists_bounded_degree_map (w : Fin 10) : MapComplexityBound →ₐ[ℚ] MapComplexityBound := bind₁ (fun i => if i ≤ w then (X i : MapComplexityBound) else 0)

theorem bounded_degree_map_fixes_supported (w : Fin 10) (p : MapComplexityBound) (hp : p ∈ supported ℚ {i : Fin 10 | i ≤ w}) : exists_bounded_degree_map w p = p := by
  rw [mem_supported] at hp
  have h := MvPolynomial.hom_congr_vars (f₁ := (exists_bounded_degree_map w).toRingHom) (f₂ := RingHom.id MapComplexityBound)
    (p₁ := p) (p₂ := p) ?_ ?_ rfl
  · simpa using h
  · ext c; simp [exists_bounded_degree_map]
  · intro i hi _
    have : i ≤ w := hp hi
    simp [exists_bounded_degree_map, this]

theorem bounded_degree_map_supported (w : Fin 10) (p : MapComplexityBound) : exists_bounded_degree_map w p ∈ supported ℚ {i : Fin 10 | i ≤ w} := by
  classical
  rw [mem_supported]
  intro i hi
  have := vars_bind₁ (fun i => if i ≤ w then (X i : MapComplexityBound) else 0) p (Finset.mem_coe.mp hi)
  rw [Finset.mem_biUnion] at this
  obtain ⟨j, -, hj⟩ := this
  split_ifs at hj with h_loc_11716
  · rw [vars_X, Finset.mem_singleton] at hj; subst hj; exact h_loc_11716
  · simp at hj

theorem strict_initial_segment_subset (w : Fin 10) : {i : Fin 10 | i < w} ⊆ {i : Fin 10 | i ≤ w} := Set.ofPred_subset_ofPred.mpr fun _ h => le_of_lt h


theorem supported_reduction (h_arg_8963 : bounded_relation_mod_power) (w : Fin 10) (δ : ℕ) (hδ : 1024 ≤ δ) (is_compatible_lie_extension exi_122 : LocalScaleSystem) (hN : polynomial_variable_condition_1 w is_compatible_lie_extension)
    (h_loc_1758 : is_compatible_lie_extension.totalDegree ≤ δ ^ 14) (hbs : map_mod_principal exi_122 ∈ supported ℚ {i : Fin 10 | i ≤ w})
    (noe_100 : exi_122.totalDegree ≤ δ ^ 43) (hcop : IsRelPrime (map_mod_principal is_compatible_lie_extension) (map_mod_principal exi_122)) :
    ∃ α β P : MapComplexityBound, P ≠ 0 ∧ P ∈ supported ℚ {i : Fin 10 | i < w} ∧
      α ∈ supported ℚ {i : Fin 10 | i ≤ w} ∧ β ∈ supported ℚ {i : Fin 10 | i ≤ w} ∧
      α.totalDegree ≤ δ ^ 61 ∧ β.totalDegree ≤ δ ^ 61 ∧ P.totalDegree ≤ δ ^ 61 ∧
      P = α * map_mod_principal is_compatible_lie_extension + β * map_mod_principal exi_122 := by
  classical
  obtain ⟨h_loc_4797, h_le_1119⟩ := hN
  obtain ⟨D, hD⟩ : ∃ D, is_compatible_lie_extension.totalDegree = D := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = D * 12 ^ 9 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = k * δ ^ 43 := ⟨_, rfl⟩
  have hD1 : 1 ≤ D := hD ▸ h_le_1119
  have hδ1 : 1 ≤ δ := le_trans (by norm_num) hδ
  have harnack_imaginary_part : 1 ≤ a := by
    rw [ha, hk]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h_le_343 : w.val ≤ 9 := by have := w.isLt; omega
  have h_mem_1729 : map_mod_principal is_compatible_lie_extension ∈ supported ℚ {i : Fin 10 | i ≤ w} := by
    rw [mem_supported, vars_map_mod_principal]; intro i hi
    have := h_loc_4797.1 (Finset.mem_coe.mp hi); simpa [rank_preserving_evaluation_bound] using this
  let e : (Fin w.val → Fin a) → (Fin 10 →₀ ℕ) := fun f =>
    Finsupp.equivFunOnFinite.symm (fun i => if h : i.val < w.val then ((f ⟨i.val, h⟩ : Fin a) : ℕ) else 0)
  have he : ∀ f i, e f i = if h : i.val < w.val then ((f ⟨i.val, h⟩ : Fin a) : ℕ) else 0 :=
    fun f i => by simp [e]
  have h_inj_139 : Function.Injective e := by
    intro f g hfg; funext j
    have h1 := congrArg (fun m : Fin 10 →₀ ℕ => m ⟨j.val, by omega⟩) hfg
    simp only [he, dif_pos j.isLt] at h1
    exact Fin.ext h1
  let M : (Fin w.val → Fin a) → MapComplexityBound := fun f => monomial (e f) 1
  have hMs : ∀ f, M f ∈ supported ℚ {i : Fin 10 | i < w} := by
    intro f; rw [mem_supported, vars_monomial one_ne_zero]
    intro i hi
    rw [Finset.mem_coe, Finsupp.mem_support_iff, he] at hi
    split_ifs at hi with h
    · exact Fin.lt_def.mpr h
    · exact absurd rfl hi
  have h_loc_14898 : ∀ f, (M f).totalDegree ≤ 10 * a := by
    intro f
    rw [totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ (fun _ => rfl)]
    calc ∑ i, e f i ≤ ∑ _i : Fin 10, a := Finset.sum_le_sum fun i _ => by
            rw [he]; split_ifs
            · exact (f _).isLt.le
            · exact Nat.zero_le _
      _ = 10 * a := by simp
  let I := Fin (k + 1) × (Fin w.val → Fin a)
  let Ψ : I → MapComplexityBound := fun ι => M ι.2 * map_mod_principal exi_122 ^ (ι.1 : ℕ)
  have h_le_556 : ∀ ι, (Ψ ι).totalDegree ≤ 11 * a := by
    intro ι
    refine (totalDegree_mul _ _).trans ?_
    have h1 := h_loc_14898 ι.2
    have h2 : (map_mod_principal exi_122 ^ (ι.1 : ℕ)).totalDegree ≤ a := by
      refine (totalDegree_pow _ _).trans ?_
      rw [total_degree_map_mod_principal]
      exact (Nat.mul_le_mul (Nat.lt_succ_iff.mp ι.1.isLt) noe_100).trans ha.symm.le
    omega
  let Rel : Fin 10 → Polynomial MapComplexityBound := fun j => Polynomial.C (if j = w then map_mod_principal is_compatible_lie_extension else X j)
  have h_loc_17401 : ∀ j : Fin 10, w.val ≤ j.val → polynomial_variable_condition_1 j ((Rel j).coeff 0) := by
    intro j _
    simp only [Rel, Polynomial.coeff_C_zero]
    split_ifs with h_loc_11716
    · subst h_loc_11716; exact variable_condition_map_mod_principal ⟨h_loc_4797, h_le_1119⟩
    · refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [vars_X]; intro i hi; rw [Finset.mem_singleton] at hi; subst hi; simp [rank_preserving_evaluation_bound]
      · rw [totalDegree_X]; simp
      · rw [totalDegree_X]; exact Nat.one_pos
  have h_loc_21260 : ∀ j : Fin 10, w.val ≤ j.val → ∀ i, 1 ≤ i → ((Rel j).coeff i).totalDegree ≤ 0 * i := by
    intro j _ i hi; simp [Rel, Polynomial.coeff_C, show i ≠ 0 by omega]
  have hwu : w ∈ selected_indices_1 (n := 10) w.val := by simp [selected_indices_1]
  have height_bound_prod : ∏ j ∈ selected_indices_1 (n := 10) w.val, ((Rel j).coeff 0).totalDegree = D := by
    rw [Finset.prod_eq_single w]
    · simp [Rel, total_degree_map_mod_principal, hD]
    · intro j _ h_loc_11716; simp [Rel, h_loc_11716, totalDegree_X]
    · intro h; exact absurd hwu h
  have hcard : Fintype.card I = (k + 1) * a ^ w.val := by
    simp [I, Fintype.card_prod]
  have h_loc_18314 : 1 * (∏ j ∈ selected_indices_1 (n := 10) w.val, ((Rel j).coeff 0).totalDegree) *
      (11 * a + 0 * 1 + 1) ^ w.val < Fintype.card I := by
    rw [height_bound_prod, hcard]
    have h1 : (11 * a + 0 * 1 + 1) ^ w.val ≤ 12 ^ 9 * a ^ w.val := by
      calc (11 * a + 0 * 1 + 1) ^ w.val ≤ (12 * a) ^ w.val := Nat.pow_le_pow_left (by omega) _
        _ = 12 ^ w.val * a ^ w.val := mul_pow _ _ _
        _ ≤ 12 ^ 9 * a ^ w.val := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) h_le_343)
    have h2 : 0 < a ^ w.val := pow_pos (by omega) _
    calc 1 * D * (11 * a + 0 * 1 + 1) ^ w.val ≤ D * (12 ^ 9 * a ^ w.val) := by
          rw [one_mul]; exact Nat.mul_le_mul_left _ h1
      _ = k * a ^ w.val := by rw [hk]; ring
      _ < (k + 1) * a ^ w.val := by rw [add_mul, one_mul]; omega
  obtain ⟨v, height_cons_one_le_sum, A, -, hA⟩ := h_arg_8963 10 w.val 1 0 (11 * a) Rel I Ψ h_loc_17401 h_loc_21260 h_le_556 h_loc_18314
  have h_ne_zero_861 := hA 0 Nat.one_pos
  simp only [Polynomial.coeff_sub, Polynomial.coeff_C_zero, Polynomial.finsetSum_coeff, Rel,
    Polynomial.coeff_mul_C] at h_ne_zero_861
  have h_mem_2445 : (∑ ι, v ι • Ψ ι) ∈ supported ℚ {i : Fin 10 | i ≤ w} :=
    Subalgebra.sum_mem _ fun ι _ => Subalgebra.smul_mem _ (Subalgebra.mul_mem _
      (supported_mono (strict_initial_segment_subset w) (hMs _)) (Subalgebra.pow_mem _ hbs _)) _
  have hS : (∑ ι, v ι • Ψ ι) = exists_bounded_degree_map w ((A w).coeff 0) * map_mod_principal is_compatible_lie_extension := by
    have h1 := congrArg (exists_bounded_degree_map w) (sub_eq_zero.mp h_ne_zero_861)
    rw [bounded_degree_map_fixes_supported w _ h_mem_2445, map_sum] at h1
    rw [h1, Finset.sum_eq_single w]
    · simp [bounded_degree_map_fixes_supported w _ h_mem_1729]
    · intro j hj h_loc_11716
      have hj' : ¬ j ≤ w := by
        intro hle; apply h_loc_11716; simp [selected_indices_1] at hj; exact Fin.ext (by have := Fin.le_def.mp hle; omega)
      simp [h_loc_11716, exists_bounded_degree_map, hj']
    · intro h; exact absurd hwu h
  let GeneratedDegreeBound : Polynomial MapComplexityBound := ∑ ι : I, Polynomial.monomial (ι.1 : ℕ) (v ι • M ι.2)
  have h_loc_3262 : GeneratedDegreeBound.eval (map_mod_principal exi_122) = ∑ ι, v ι • Ψ ι := by
    simp only [GeneratedDegreeBound, Polynomial.eval_finsetSum, Polynomial.eval_monomial, Ψ, smul_mul_assoc]
  have h_loc_15070 : ∀ j, GeneratedDegreeBound.coeff j = ∑ ι : I, if (ι.1 : ℕ) = j then v ι • M ι.2 else 0 := by
    intro j; simp only [GeneratedDegreeBound, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  have h_mem_2314 : ∀ j, GeneratedDegreeBound.coeff j ∈ supported ℚ {i : Fin 10 | i < w} := by
    intro j; rw [h_loc_15070]
    exact Subalgebra.sum_mem _ fun ι _ => by
      split_ifs
      · exact Subalgebra.smul_mem _ (hMs _) _
      · exact Subalgebra.zero_mem _
  have h_le_537 : ∀ j, (GeneratedDegreeBound.coeff j).totalDegree ≤ 10 * a := by
    intro j; rw [h_loc_15070]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun ι _ => ?_)
    split_ifs
    · exact (totalDegree_smul_le _ _).trans (h_loc_14898 _)
    · simp
  have h_ne_zero_547 : GeneratedDegreeBound ≠ 0 := by
    obtain ⟨h_loc_25129, h_loc_22390⟩ := Function.ne_iff.mp height_cons_one_le_sum
    intro hP
    have h1 : (GeneratedDegreeBound.coeff (h_loc_25129.1 : ℕ)).coeff (e h_loc_25129.2) = v h_loc_25129 := by
      rw [h_loc_15070, coeff_sum, Finset.sum_eq_single h_loc_25129]
      · simp [M, coeff_monomial]
      · intro ι _ eva_108
        split_ifs with h
        · rw [coeff_smul, coeff_monomial, if_neg, smul_zero]
          intro intertwine_transformed_operator; exact eva_108 (Prod.ext (Fin.ext h) (h_inj_139 intertwine_transformed_operator))
        · simp
      · simp
    rw [hP] at h1; simp at h1; exact h_loc_22390 h1.symm
  obtain ⟨Q, hQ, h_le_1874⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd GeneratedDegreeBound h_ne_zero_547 0
  simp only [map_zero, sub_zero] at hQ h_le_1874
  obtain ⟨r, hr⟩ : ∃ r, Polynomial.rootMultiplicity 0 GeneratedDegreeBound = r := ⟨_, rfl⟩
  rw [hr] at hQ
  have one_sub_commutes_ad : ∀ j, Q.coeff j = GeneratedDegreeBound.coeff (j + r) := fun j => by rw [hQ, Polynomial.coeff_X_pow_mul]
  have hP0 : Q.coeff 0 ≠ 0 := fun h => h_le_1874 (Polynomial.X_dvd_iff.mpr h)
  have hPs : Q.coeff 0 ∈ supported ℚ {i : Fin 10 | i < w} := by rw [one_sub_commutes_ad]; exact h_mem_2314 _
  have h_loc_13041 : (Q.coeff 0).totalDegree ≤ 10 * a := by rw [one_sub_commutes_ad]; exact h_le_537 _
  have hYE : Q.eval (map_mod_principal exi_122) = Q.divX.eval (map_mod_principal exi_122) * map_mod_principal exi_122 + Q.coeff 0 := by
    have := congrArg (Polynomial.eval (map_mod_principal exi_122)) (Polynomial.divX_mul_X_add Q)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] at this
    exact this.symm
  have h_loc_6240 : (∑ ι, v ι • Ψ ι) = map_mod_principal exi_122 ^ r * Q.eval (map_mod_principal exi_122) := by
    rw [← h_loc_3262, hQ, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  have h_ne_zero_511 : map_mod_principal is_compatible_lie_extension ≠ 0 := fun h => by
    have := congrArg totalDegree h; rw [total_degree_map_mod_principal, totalDegree_zero] at this; omega
  have h_ne_zero_1134 : map_mod_principal exi_122 ≠ 0 := by
    intro h
    rw [h] at hcop
    obtain ⟨u, hu'⟩ := (isRelPrime_zero_right.mp hcop).exists_right_inv
    have hu0 : u ≠ 0 := by rintro rfl; rw [mul_zero] at hu'; exact zero_ne_one hu'
    have := totalDegree_mul_of_isDomain h_ne_zero_511 hu0
    rw [hu', totalDegree_one, total_degree_map_mod_principal] at this
    omega
  have hdvd : map_mod_principal is_compatible_lie_extension ∣ map_mod_principal exi_122 ^ r * Q.eval (map_mod_principal exi_122) := ⟨exists_bounded_degree_map w ((A w).coeff 0), by rw [← h_loc_6240, hS, mul_comm]⟩
  obtain ⟨α0, hα0⟩ := (hcop.pow_right (n := r)).dvd_of_dvd_mul_left hdvd
  have hQs : ∀ j, Q.coeff j ∈ supported ℚ {i : Fin 10 | i ≤ w} := fun j => by
    rw [one_sub_commutes_ad]; exact supported_mono (strict_initial_segment_subset w) (h_mem_2314 _)
  have h_mem_1290 : Q.eval (map_mod_principal exi_122) ∈ supported ℚ {i : Fin 10 | i ≤ w} := by
    rw [Polynomial.eval_eq_sum_range]
    exact Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ (hQs j) (Subalgebra.pow_mem _ hbs _)
  have h_mem_2178 : Q.divX.eval (map_mod_principal exi_122) ∈ supported ℚ {i : Fin 10 | i ≤ w} := by
    rw [Polynomial.eval_eq_sum_range]
    exact Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _
      (by rw [Polynomial.coeff_divX]; exact hQs _) (Subalgebra.pow_mem _ hbs _)
  have h_mem_882 : α0 ∈ supported ℚ {i : Fin 10 | i ≤ w} := by
    have h1 : map_mod_principal is_compatible_lie_extension * exists_bounded_degree_map w α0 = map_mod_principal is_compatible_lie_extension * α0 := by
      have := congrArg (exists_bounded_degree_map w) hα0
      rw [map_mul, bounded_degree_map_fixes_supported w _ h_mem_1729, bounded_degree_map_fixes_supported w _ h_mem_1290] at this
      rw [← this, hα0]
    rw [← mul_left_cancel₀ h_ne_zero_511 h1]; exact bounded_degree_map_supported w α0
  have hSd : (∑ ι, v ι • Ψ ι).totalDegree ≤ 11 * a :=
    (totalDegree_finsetSum _ _).trans (Finset.sup_le fun ι _ => (totalDegree_smul_le _ _).trans (h_le_556 ι))
  have h_le_8416 : (Q.eval (map_mod_principal exi_122)).totalDegree ≤ 11 * a := by
    have := total_degree_le_mul_left (map_mod_principal exi_122 ^ r) (Q.eval (map_mod_principal exi_122)) (pow_ne_zero _ h_ne_zero_1134); rw [← h_loc_6240] at this; omega
  have h_le_7879 : α0.totalDegree ≤ 11 * a := by
    have := total_degree_le_mul_left (map_mod_principal is_compatible_lie_extension) α0 h_ne_zero_511; rw [← hα0] at this; omega
  have h_le_3797 : (Q.divX.eval (map_mod_principal exi_122)).totalDegree ≤ 11 * a := by
    have h1 := total_degree_le_mul_left (map_mod_principal exi_122) (Q.divX.eval (map_mod_principal exi_122)) h_ne_zero_1134
    have h2 : map_mod_principal exi_122 * Q.divX.eval (map_mod_principal exi_122) = Q.eval (map_mod_principal exi_122) - Q.coeff 0 := by rw [hYE]; ring
    rw [h2] at h1
    exact h1.trans ((totalDegree_sub _ _).trans (max_le h_le_8416 (by omega)))
  have h_le_3122 : 11 * a ≤ δ ^ 61 := by
    have h4 : 11 * 12 ^ 9 ≤ δ ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hδ 4)
    have h_le_2598 : D ≤ δ ^ 14 := hD ▸ h_loc_1758
    calc 11 * a = 11 * 12 ^ 9 * (D * δ ^ 43) := by rw [ha, hk]; ring
      _ ≤ δ ^ 4 * (δ ^ 14 * δ ^ 43) := Nat.mul_le_mul h4 (Nat.mul_le_mul_right _ h_le_2598)
      _ = δ ^ 61 := by ring
  refine ⟨α0, -Q.divX.eval (map_mod_principal exi_122), Q.coeff 0, hP0, hPs, h_mem_882, neg_mem h_mem_2178, by omega,
    by rw [totalDegree_neg]; omega, by omega, ?_⟩
  linear_combination hα0 - hYE


def exi_110 (f : LocalScaleSystem) : (Fin 10 →₀ ℕ) →₀ ℤ :=
  Finsupp.onFinset f.support (fun m => f.coeff m) (fun _ h => mem_support_iff.mpr h)

theorem reduction_indicator_apply (f : LocalScaleSystem) (m : Fin 10 →₀ ℕ) : exi_110 f m = f.coeff m := rfl

theorem complexity_reduction_eq (f : LocalScaleSystem) : coefficient_weight (exi_110 f) = coefficient_complexity f := by
  classical
  unfold coefficient_weight coefficient_complexity
  have : (exi_110 f).support = f.support := by
    ext m; rw [Finsupp.mem_support_iff, reduction_indicator_apply, mem_support_iff]
  rw [this]; rfl

theorem exists_bounded_integer_relation {T : Type} [Fintype T] (Φ : T → LocalScaleSystem) (c : T → ℚ) (t₀ : T) (h : ℕ)
    (hΦ : ∀ t, coefficient_complexity (Φ t) ≤ 2 ^ h) (hc : c t₀ ≠ 0) (hrel : ∑ t, c t • map_mod_principal (Φ t) = 0) :
    ∃ d : T → ℤ, d t₀ ≠ 0 ∧ (∀ t, |d t| ≤ 2 ^ (Fintype.card T * (2 * h + Fintype.card T))) ∧
      ∑ t, d t • Φ t = 0 := by
  let e : Fin (Fintype.card T) ≃ T := (Fintype.equivFin T).symm
  obtain ⟨v, height_cons_one_le_sum, hvb, h_arg_527⟩ := residue_matrix_condition_6.G.exists_bounded_int_relation_of_rat_relation (Fin 10 →₀ ℕ) (Fintype.card T) h
    (fun i => exi_110 (Φ (e i))) (e.symm t₀) (fun i => by rw [complexity_reduction_eq]; exact hΦ _)
    ⟨fun i => c (e i), by simpa using hc, fun x => by
      have := congrArg (fun q : MapComplexityBound => q.coeff x) hrel
      simp only [coeff_sum, coeff_smul, coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, smul_eq_mul] at this
      rw [← e.sum_comp] at this
      simpa [reduction_indicator_apply] using this⟩
  refine ⟨fun t => v (e.symm t), height_cons_one_le_sum, fun t => hvb _, ?_⟩
  ext x
  have := h_arg_527 x
  rw [coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, ← e.sum_comp]
  simp only [coeff_smul, Equiv.symm_apply_apply, smul_eq_mul]
  simpa only [reduction_indicator_apply] using this

theorem support_sum_monomial_subset (s : Finset (Fin 10 →₀ ℕ)) (g : s → ℤ) :
    (∑ m : s, monomial m.1 (g m) : LocalScaleSystem).support ⊆ s := by
  classical
  intro x hx
  have := support_sum hx
  rw [Finset.mem_biUnion] at this
  obtain ⟨m, -, hm⟩ := this
  have := support_monomial_subset hm
  rw [Finset.mem_singleton] at this; subst this; exact m.2

theorem size_sum_monomial_le (s : Finset (Fin 10 →₀ ℕ)) (g : s → ℤ) (B : ℕ) (hg : ∀ m, |g m| ≤ B) :
    coefficient_complexity (∑ m : s, monomial m.1 (g m) : LocalScaleSystem) ≤ s.card * B := by
  refine (WeierstrassCoordinates_2.coefficient_complexity_sum_le _ _).trans ?_
  simp only [WeierstrassCoordinates_2.coefficient_complexity_monomial]
  calc ∑ m : s, (g m).natAbs ≤ ∑ _m : s, B := Finset.sum_le_sum fun m _ => by
          have h := hg m; rw [← Int.natCast_natAbs] at h; exact_mod_cast h
    _ = s.card * B := by simp

theorem coeff_sum_monomials_1 (s : Finset (Fin 10 →₀ ℕ)) (g : s → ℤ) (x : Fin 10 →₀ ℕ) (hx : x ∈ s) :
    (∑ m : s, monomial m.1 (g m) : LocalScaleSystem).coeff x = g ⟨x, hx⟩ := by
  classical
  rw [coeff_sum, Finset.sum_eq_single ⟨x, hx⟩]
  · simp [coeff_monomial]
  · intro m _ hm; rw [coeff_monomial, if_neg]; intro h; exact hm (Subtype.ext h)
  · simp

theorem degree_eq_sum_of_support_subset_1 (p : LocalScaleSystem) (q : MapComplexityBound) (h : p.support ⊆ q.support) : p.totalDegree ≤ q.totalDegree := by
  unfold totalDegree; exact Finset.sup_mono h

theorem vars_subset_of_support_subset (p : LocalScaleSystem) (q : MapComplexityBound) (h : p.support ⊆ q.support) : p.vars ⊆ q.vars := by
  intro i hi
  rw [mem_vars_iff_mem_support] at hi ⊢
  obtain ⟨d, hd, local_valuation_transfer_of_variable_family⟩ := hi
  exact ⟨d, h hd, local_valuation_transfer_of_variable_family⟩

theorem card_support_le_of_homogeneous (p : MapComplexityBound) (Dg : ℕ) (hp : p.totalDegree ≤ Dg) : p.support.card ≤ (Dg + 1) ^ 10 := by
  classical
  have := Finset.card_le_card_of_injOn (s := p.support) (t := Fintype.piFinset fun _ : Fin 10 => Finset.range (Dg + 1))
    (fun m : Fin 10 →₀ ℕ => (⇑m : Fin 10 → ℕ)) ?_ ?_
  · simpa [Fintype.card_piFinset] using this
  · intro m hm
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range]
    have := (monomial_le_degreeOf i (Finset.mem_coe.mp hm)).trans (degreeOf_le_totalDegree p i)
    show m i < Dg + 1
    omega
  · intro m _ m' _ h; exact DFunLike.coe_injective h

theorem sum_support_reindex (p : MapComplexityBound) : ∑ m : p.support, p.coeff m.1 • monomial m.1 (1 : ℚ) = p := by
  calc ∑ m : p.support, p.coeff m.1 • monomial m.1 (1 : ℚ)
      = ∑ m ∈ p.support, p.coeff m • monomial m (1 : ℚ) :=
        Finset.sum_coe_sort _ (fun m => p.coeff m • monomial m (1 : ℚ))
    _ = p := by simp only [smul_monomial, smul_eq_mul, mul_one]; exact (as_sum p).symm

theorem exists_local_scale_certificate (α β P : MapComplexityBound) (is_compatible_lie_extension exi_122 : LocalScaleSystem) (h : ℕ) (hP0 : P ≠ 0)
    (hrel : P = α * map_mod_principal is_compatible_lie_extension + β * map_mod_principal exi_122) (hN : coefficient_complexity is_compatible_lie_extension ≤ 2 ^ h) (hb : coefficient_complexity exi_122 ≤ 2 ^ h) :
    ∃ αi βi Pi : LocalScaleSystem, Pi ≠ 0 ∧ αi.support ⊆ α.support ∧ βi.support ⊆ β.support ∧
      Pi.support ⊆ P.support ∧ Pi = αi * is_compatible_lie_extension + βi * exi_122 ∧
      ∀ n, α.support.card + β.support.card + P.support.card ≤ n →
        coefficient_complexity αi ≤ n * 2 ^ (n * (2 * h + n)) ∧ coefficient_complexity βi ≤ n * 2 ^ (n * (2 * h + n)) ∧
        coefficient_complexity Pi ≤ n * 2 ^ (n * (2 * h + n)) := by
  classical
  obtain ⟨mu_ne_zero, hμ0⟩ := ne_zero_iff.mp hP0
  have h_mem_535 : mu_ne_zero ∈ P.support := mem_support_iff.mpr hμ0
  let T := α.support ⊕ (β.support ⊕ P.support)
  let Φ : T → LocalScaleSystem := Sum.elim (fun m => monomial m.1 1 * is_compatible_lie_extension)
    (Sum.elim (fun m => monomial m.1 1 * exi_122) (fun m => monomial m.1 (-1)))
  let c : T → ℚ := Sum.elim (fun m => α.coeff m.1) (Sum.elim (fun m => β.coeff m.1) (fun m => P.coeff m.1))
  have hΦ : ∀ t, coefficient_complexity (Φ t) ≤ 2 ^ h := by
    rintro (m | m | m)
    · exact (WeierstrassCoordinates_2.polynomial_norm_mul_le _ _).trans (by rw [WeierstrassCoordinates_2.coefficient_complexity_monomial]; simpa using hN)
    · exact (WeierstrassCoordinates_2.polynomial_norm_mul_le _ _).trans (by rw [WeierstrassCoordinates_2.coefficient_complexity_monomial]; simpa using hb)
    · simp only [Φ, Sum.elim_inr, WeierstrassCoordinates_2.coefficient_complexity_monomial]; exact Nat.one_le_two_pow
  have e1 : ∀ (p : MapComplexityBound) (f : LocalScaleSystem), ∑ m : p.support, p.coeff m.1 • map_mod_principal (monomial m.1 1 * f) = p * map_mod_principal f := by
    intro p f
    simp only [map_mul, map_monomial, map_one]
    simp only [← smul_mul_assoc]
    rw [← Finset.sum_mul, sum_support_reindex]
  have spe_100 : ∑ m : P.support, P.coeff m.1 • map_mod_principal (monomial m.1 (-1)) = -P := by
    simp only [map_monomial, map_neg, map_one, smul_neg, Finset.sum_neg_distrib]
    rw [sum_support_reindex]
  have h_loc_22248 : ∑ t, c t • map_mod_principal (Φ t) = 0 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Φ, c, Sum.elim_inl, Sum.elim_inr]
    rw [e1, e1, spe_100, hrel]; ring
  let t₀ : T := Sum.inr (Sum.inr ⟨mu_ne_zero, h_mem_535⟩)
  obtain ⟨d, has_matrix_derivative_at_ratio, hdb, h_arg_8284⟩ := exists_bounded_integer_relation Φ c t₀ h hΦ hμ0 h_loc_22248
  let αi : LocalScaleSystem := ∑ m : α.support, monomial m.1 (d (Sum.inl m))
  let βi : LocalScaleSystem := ∑ m : β.support, monomial m.1 (d (Sum.inr (Sum.inl m)))
  let Pi : LocalScaleSystem := ∑ m : P.support, monomial m.1 (d (Sum.inr (Sum.inr m)))
  have f1 : ∀ (s : Finset (Fin 10 →₀ ℕ)) (g : s → ℤ) (f : LocalScaleSystem),
      ∑ m : s, g m • (monomial m.1 1 * f) = (∑ m : s, monomial m.1 (g m)) * f := by
    intro s g f
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]
  have map_ring_bifiltration_exp_mul_exp : ∑ m : P.support, d (Sum.inr (Sum.inr m)) • (monomial m.1 (-1) : LocalScaleSystem) = -Pi := by
    simp only [Pi, map_neg, smul_neg, Finset.sum_neg_distrib, smul_monomial, smul_eq_mul, mul_one]
  have h_loc_19415 : Pi = αi * is_compatible_lie_extension + βi * exi_122 := by
    have := h_arg_8284
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at this
    simp only [Φ, Sum.elim_inl, Sum.elim_inr] at this
    rw [f1, f1, map_ring_bifiltration_exp_mul_exp] at this
    linear_combination -this
  have h_ne_zero_792 : Pi ≠ 0 := by
    intro h0
    have := coeff_sum_monomials_1 P.support (fun m => d (Sum.inr (Sum.inr m))) mu_ne_zero h_mem_535
    rw [show (∑ m : P.support, monomial m.1 (d (Sum.inr (Sum.inr m))) : LocalScaleSystem) = Pi from rfl, h0,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    exact has_matrix_derivative_at_ratio this.symm
  refine ⟨αi, βi, Pi, h_ne_zero_792, support_sum_monomial_subset _ _, support_sum_monomial_subset _ _, support_sum_monomial_subset _ _, h_loc_19415, ?_⟩
  intro n hn
  have h_loc_6340 : Fintype.card T = α.support.card + β.support.card + P.support.card := by
    simp [T, Fintype.card_sum, add_assoc]
  have h_le_1394 : ∀ t, |d t| ≤ ((2 ^ (n * (2 * h + n)) : ℕ) : ℤ) := by
    intro t
    refine (hdb t).trans ?_
    have : Fintype.card T * (2 * h + Fintype.card T) ≤ n * (2 * h + n) := by
      rw [h_loc_6340]; exact Nat.mul_le_mul hn (by omega)
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) this
  refine ⟨?_, ?_, ?_⟩
  · exact (size_sum_monomial_le _ _ _ fun m => h_le_1394 _).trans (Nat.mul_le_mul_right _ (by omega))
  · exact (size_sum_monomial_le _ _ _ fun m => h_le_1394 _).trans (Nat.mul_le_mul_right _ (by omega))
  · exact (size_sum_monomial_le _ _ _ fun m => h_le_1394 _).trans (Nat.mul_le_mul_right _ (by omega))

theorem log_nonneg_and_size_bound (δ n : ℕ) (hδ : 1024 ≤ δ) (hn : n ≤ 3 * (δ ^ 61 + 1) ^ 10) :
    n * 2 ^ (n * (2 * δ ^ 892 + n)) ≤ 2 ^ (δ ^ 1530) := by
  have hδ1 : 1 ≤ δ := le_trans (by norm_num) hδ
  have hN : n ≤ δ ^ 612 := by
    have h1 : δ ^ 61 + 1 ≤ 2 * δ ^ 61 := by have := Nat.one_le_pow 61 δ hδ1; omega
    have h2 : 3 * 2 ^ 10 ≤ δ ^ 2 := le_trans (by norm_num) (Nat.pow_le_pow_left hδ 2)
    calc n ≤ 3 * (2 * δ ^ 61) ^ 10 := hn.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _))
      _ = 3 * 2 ^ 10 * δ ^ 610 := by ring
      _ ≤ δ ^ 2 * δ ^ 610 := Nat.mul_le_mul_right _ h2
      _ = δ ^ 612 := by ring
  have h3 : 2 * δ ^ 892 + n + 1 ≤ δ ^ 893 := by
    have a1 : δ ^ 612 ≤ δ ^ 892 := Nat.pow_le_pow_right hδ1 (by norm_num)
    have a2 := Nat.one_le_pow 892 δ hδ1
    have a3 : δ ^ 892 * 4 ≤ δ ^ 893 := by rw [pow_succ]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  have h4 : n * (2 * δ ^ 892 + n + 1) ≤ δ ^ 1530 :=
    calc n * (2 * δ ^ 892 + n + 1) ≤ δ ^ 612 * δ ^ 893 := Nat.mul_le_mul hN h3
      _ = δ ^ 1505 := by ring
      _ ≤ δ ^ 1530 := Nat.pow_le_pow_right hδ1 (by norm_num)
  calc n * 2 ^ (n * (2 * δ ^ 892 + n)) ≤ 2 ^ n * 2 ^ (n * (2 * δ ^ 892 + n)) :=
        Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := n)).le
    _ = 2 ^ (n * (2 * δ ^ 892 + n + 1)) := by rw [← pow_add]; congr 1; ring
    _ ≤ 2 ^ (δ ^ 1530) := Nat.pow_le_pow_right (by norm_num) h4

theorem pow_mul_le_pow_1 (δ : ℕ) (hδ : 1024 ≤ δ) (x : ℕ) (hx : x ≤ 2 ^ (δ ^ 312) * (δ ^ 14 + 2) ^ (δ ^ 14)) :
    x ≤ 2 ^ (δ ^ 892) := by
  have hδ1 : 1 ≤ δ := le_trans (by norm_num) hδ
  have h1 : δ ^ 14 + 2 ≤ 2 ^ (δ ^ 15) := by
    have a : δ ^ 14 + 2 ≤ δ ^ 15 := by
      have := Nat.one_le_pow 14 δ hδ1
      have b : δ ^ 14 * 1024 ≤ δ ^ 15 := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hδ
      omega
    exact a.trans (Nat.lt_two_pow_self (n := δ ^ 15)).le
  have h2 : (δ ^ 14 + 2) ^ (δ ^ 14) ≤ 2 ^ (δ ^ 29) := by
    calc (δ ^ 14 + 2) ^ (δ ^ 14) ≤ (2 ^ (δ ^ 15)) ^ (δ ^ 14) := Nat.pow_le_pow_left h1 _
      _ = 2 ^ (δ ^ 29) := by rw [← pow_mul, ← pow_add]
  have h3 : δ ^ 312 + δ ^ 29 ≤ δ ^ 892 := by
    have a1 : δ ^ 29 ≤ δ ^ 312 := Nat.pow_le_pow_right hδ1 (by norm_num)
    have a2 : δ ^ 313 ≤ δ ^ 892 := Nat.pow_le_pow_right hδ1 (by norm_num)
    have a3 : δ ^ 312 * 2 ≤ δ ^ 313 := by rw [pow_succ]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  calc x ≤ 2 ^ (δ ^ 312) * 2 ^ (δ ^ 29) := hx.trans (Nat.mul_le_mul_left _ h2)
    _ = 2 ^ (δ ^ 312 + δ ^ 29) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (δ ^ 892) := Nat.pow_le_pow_right (by norm_num) h3

end

end residue_matrix_condition_6.X.RationalCoefficientMap

namespace residue_matrix_condition_6.X

open MvPolynomial residue_matrix_condition_6.G residue_matrix_condition_6.E residue_matrix_condition_6.X.RationalCoefficientMap

theorem sum_finite_place_le_height_of_bounds (h_arg_8963 : bounded_relation_mod_power) : sum_finite_place_le_height := by
  intro z δ w hz hδ is_compatible_lie_extension exi_122 hN h_loc_1758 h_le_7275 hbv noe_100 admissible_forms_criterion hc
  have hδ1 : 1 ≤ δ := le_trans (by norm_num) hδ
  have hbs : map_mod_principal exi_122 ∈ supported ℚ {i : Fin 10 | i ≤ w} := by
    rw [mem_supported, vars_map_mod_principal]; intro i hi
    have := hbv (Finset.mem_coe.mp hi); simp [digit_indices] at this
    show i ≤ w; rw [Fin.le_def]; omega
  obtain ⟨α, β, P, hP0, hPs, h_loc_19048, h_loc_19268, h_loc_24502, h_loc_17078, h_loc_13041, hrel⟩ :=
    supported_reduction h_arg_8963 w δ hδ is_compatible_lie_extension exi_122 hN h_loc_1758 hbs noe_100 (local_scale_reduction w z hz is_compatible_lie_extension exi_122 hN hc)
  obtain ⟨αi, βi, Pi, h_ne_zero_792, h_arg_3356, h_arg_14792, h_loc_25066, h_loc_19415, hnorm⟩ :=
    exists_local_scale_certificate α β P is_compatible_lie_extension exi_122 (δ ^ 892) hP0 hrel (pow_mul_le_pow_1 δ hδ _ h_le_7275) admissible_forms_criterion
  have c1 := card_support_le_of_homogeneous α _ h_loc_24502
  have c2 := card_support_le_of_homogeneous β _ h_loc_17078
  have curve_point_vanishing_of_fiber_hypotheses := card_support_le_of_homogeneous P _ h_loc_13041
  obtain ⟨h1, h2, h3⟩ := hnorm _ le_rfl
  have hB := log_nonneg_and_size_bound δ (α.support.card + β.support.card + P.support.card) hδ (by omega)
  have h_le_5537 : δ ^ 61 ≤ δ ^ 62 := Nat.pow_le_pow_right hδ1 (by norm_num)
  have polynomial_span_condition_holds : ∀ (p : LocalScaleSystem) (q : MapComplexityBound), p.support ⊆ q.support → q ∈ supported ℚ {i : Fin 10 | i ≤ w} →
      p.vars ⊆ digit_indices z := by
    intro p q hpq hq i hi
    have := mem_supported.mp hq (Finset.mem_coe.mpr (vars_subset_of_support_subset p q hpq hi))
    have := Fin.le_def.mp this
    simp [digit_indices]; omega
  refine ⟨αi, βi, ?_⟩
  rw [← h_loc_19415]
  refine ⟨polynomial_span_condition_holds αi α h_arg_3356 h_loc_19048, polynomial_span_condition_holds βi β h_arg_14792 h_loc_19268, h_ne_zero_792, ?_, ?_, ?_, ?_, h1.trans hB, h2.trans hB,
    h3.trans hB⟩
  · intro i hi
    have := mem_supported.mp hPs (Finset.mem_coe.mpr (vars_subset_of_support_subset Pi P h_loc_25066 hi))
    have := Fin.lt_def.mp this
    simp [digit_indices]; omega
  · exact (degree_eq_sum_of_support_subset_1 αi α h_arg_3356).trans (h_loc_24502.trans h_le_5537)
  · exact (degree_eq_sum_of_support_subset_1 βi β h_arg_14792).trans (h_loc_17078.trans h_le_5537)
  · exact (degree_eq_sum_of_support_subset_1 Pi P h_loc_25066).trans (h_loc_13041.trans h_le_5537)

end residue_matrix_condition_6.X
