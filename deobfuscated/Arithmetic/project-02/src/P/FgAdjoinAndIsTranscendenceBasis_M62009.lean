import P.Curves_M28213

noncomputable section

open Set Polynomial

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.endpoint_order_condition

variable {k d n : ℕ}

private lemma monic_of_coeffs_eq_self {D : ℕ} {P : ℂ[X]} (hP : P.Monic) (hD : P.natDegree = D) :
    monic_of_monic_specializations (fun i : Fin D => P.coeff i) = P := by
  conv_rhs => rw [hP.as_sum, hD]
  rw [monic_of_monic_specializations, ← Fin.sum_univ_eq_sum_range (fun i => C (P.coeff i) * X ^ i) D]

private lemma specialization_monic_and_degree (b : Fin d → ℂ) : (monic_of_monic_specializations b).Monic ∧ (monic_of_monic_specializations b).natDegree = d := by
  have h := degree_sum_fin_lt b
  refine ⟨monic_X_pow_add h, ?_⟩
  rw [monic_of_monic_specializations, natDegree_add_eq_left_of_degree_lt]
  · simp
  · simpa using h

private lemma specialization_eq_mul_prod_linear (u : analytic_family_type k d n) :
    monic_of_monic_specializations (mem_and_valuation_lt_one_of_specialization (d + n) u) = monic_of_monic_specializations u.1.2 * ∏ i, (X - C (u.2 i).1) := by
  obtain ⟨hm, hd⟩ := specialization_monic_and_degree u.1.2
  have hp : (∏ i, (X - C (u.2 i).1)).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  refine monic_of_coeffs_eq_self (hm.mul hp) ?_
  rw [hm.natDegree_mul hp, hd, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
  simp

private def analytic_polynomial_family_1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℂ[X]) : Prop :=
  ∀ j, AnalyticOnNhd ℂ (fun u => (f u).coeff j) univ

private lemma analytic_polynomial_family_1.const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (p : ℂ[X]) :
    analytic_polynomial_family_1 (fun _ : E => p) := fun _ => analyticOnNhd_const

private lemma analytic_polynomial_family_1.C {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : E → ℂ}
    (hg : AnalyticOnNhd ℂ g univ) : analytic_polynomial_family_1 (fun u => C (g u)) := by
  intro j
  simp only [coeff_C]
  split_ifs
  · exact hg
  · exact analyticOnNhd_const

private lemma analytic_polynomial_family_1.add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℂ[X]}
    (hf : analytic_polynomial_family_1 f) (hg : analytic_polynomial_family_1 g) : analytic_polynomial_family_1 (fun u => f u + g u) := by
  intro j
  simp only [coeff_add]
  exact (hf j).add (hg j)

private lemma analytic_polynomial_family_1.fg_adjoin_and_is_transcendence_basis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℂ[X]}
    (hf : analytic_polynomial_family_1 f) (hg : analytic_polynomial_family_1 g) : analytic_polynomial_family_1 (fun u => f u - g u) := by
  intro j
  simp only [coeff_sub]
  exact (hf j).sub (hg j)

private lemma analytic_polynomial_family_1.mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℂ[X]}
    (hf : analytic_polynomial_family_1 f) (hg : analytic_polynomial_family_1 g) : analytic_polynomial_family_1 (fun u => f u * g u) := by
  intro j
  simp only [coeff_mul]
  exact Finset.analyticOnNhd_fun_sum _ fun x _ => (hf x.1).mul (hg x.2)

private lemma analytic_polynomial_family_1.pol_100 {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (s : Finset ι)
    {f : ι → E → ℂ[X]} (hf : ∀ i ∈ s, analytic_polynomial_family_1 (f i)) : analytic_polynomial_family_1 (fun u => ∑ i ∈ s, f i u) := by
  intro j
  simp only [finsetSum_coeff]
  exact Finset.analyticOnNhd_fun_sum s fun i hi => hf i hi j

private lemma analytic_polynomial_family_1.witt_filtration_finset_prod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (s : Finset ι)
    {f : ι → E → ℂ[X]} (hf : ∀ i ∈ s, analytic_polynomial_family_1 (f i)) : analytic_polynomial_family_1 (fun u => ∏ i ∈ s, f i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using analytic_polynomial_family_1.const (E := E) 1
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma analytic_polynomial_specialization (D : ℕ) : AnalyticOnNhd ℂ (mem_and_valuation_lt_one_of_specialization D : analytic_family_type k d n → Fin D → ℂ) univ := by
  have hm : analytic_polynomial_family_1 (fun u : analytic_family_type k d n => monic_of_monic_specializations u.1.2) := by
    unfold monic_of_monic_specializations
    refine (analytic_polynomial_family_1.const _).add (analytic_polynomial_family_1.pol_100 _ fun i _ => ?_)
    refine (analytic_polynomial_family_1.C ?_).mul (analytic_polynomial_family_1.const _)
    intro u _
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i).analyticAt _).comp
      (analyticAt_snd.comp analyticAt_fst)
  have hp : analytic_polynomial_family_1 (fun u : analytic_family_type k d n => ∏ i, (X - C (u.2 i).1)) := by
    refine analytic_polynomial_family_1.witt_filtration_finset_prod _ fun i _ => (analytic_polynomial_family_1.const _).fg_adjoin_and_is_transcendence_basis (analytic_polynomial_family_1.C ?_)
    intro u _
    exact analyticAt_fst.comp
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ × ℂ) i).analyticAt _ |>.comp analyticAt_snd)
  exact AnalyticOnNhd.pi fun i => (hm.mul hp) i

private lemma separable_product_of_chart (complex_real_eq : BoxMeasureSpace.IndexedResidueComparison) (hk : 0 < k) (u : analytic_family_type k d n)
    (hu : u.Num_100) : (monic_of_monic_specializations u.1.2 * ∏ i, (X - C (u.2 i).1)).Separable := by
  obtain ⟨⟨hnorm, hsep⟩, hon, hinj⟩ := hu
  refine hsep.mul ((separable_prod_X_sub_C_iff).2 hinj) (IsCoprime.prod_right fun i _ => ?_)
  have hF : (u.1.F (u.2 i).1).Separable := (hon i).2.1
  have h_loc_19016 := (complex_real_eq k d hk).2.2 u.1 |>.2.2.2.1 _ hF
  obtain ⟨m, hm, uniform_intermediate_valuation_condition_1⟩ := hnorm (u.2 i).1
  obtain ⟨r, h1, h2⟩ := (hm.and h_loc_19016).exists
  have h_loc_2456 : (monic_of_monic_specializations u.1.2).rootMultiplicity (u.2 i).1 = 0 := by omega
  have scaled_root_bound : ¬(monic_of_monic_specializations u.1.2).IsRoot (u.2 i).1 := fun h =>
    (specialization_monic_and_degree u.1.2).1.ne_zero (rootMultiplicity_eq_zero_iff.1 h_loc_2456 h)
  exact ((irreducible_X_sub_C _).coprime_iff_not_dvd.2 (by rwa [dvd_iff_isRoot])).symm

private lemma scaled_polynomial_factorization {D : ℕ} (hD : D = d + n) (l : ℂ) (b : Fin d → ℂ) (a : Fin n → ℂ)
    (y : Fin D → ℂ) (h : monic_of_monic_specializations b * ∏ i, (X - C (a i)) = ∏ i, (X - C (y i))) :
    monic_of_monic_specializations (fun i : Fin d => l ^ (d - i : ℕ) * b i) * ∏ i, (X - C (l * a i)) = ∏ i, (X - C (l * y i)) := by
  subst hD
  rcases eq_or_ne l 0 with rfl | hl
  · have hb : (fun i : Fin d => (0 : ℂ) ^ (d - i : ℕ) * b i) = 0 := by
      ext i
      simp [Nat.sub_ne_zero_of_lt i.2]
    rw [hb]
    simp [monic_of_monic_specializations, pow_add]
  · set q : ℂ[X] := C l⁻¹ * X
    have coefficient_linear_map_3 : ∀ c : ℂ, X - C (l * c) = C l * (X - C c).comp q := fun c => by
      simp only [q, sub_comp, X_comp, C_comp, mul_sub, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hl, C_1,
        one_mul]
    have h_monic_17 : monic_of_monic_specializations (fun i : Fin d => l ^ (d - i : ℕ) * b i) = C l ^ d * (monic_of_monic_specializations b).comp q := by
      rw [monic_of_monic_specializations, monic_of_monic_specializations, add_comp, X_pow_comp, sum_comp, mul_add, Finset.mul_sum]
      congr 1
      · simp only [q, ← mul_assoc, ← mul_pow, ← C_mul, mul_inv_cancel₀ hl, C_1, one_mul]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_comp, C_comp, X_pow_comp, pow_sub₀ l hl i.2.le]
        have e : C l ^ d * (C (b i) * q ^ (i : ℕ)) = C (l ^ d * b i * l⁻¹ ^ (i : ℕ)) * X ^ (i : ℕ) := by
          simp only [q, map_mul, map_pow, mul_pow]
          ring
        rw [e, inv_pow]
        congr 2
        ring
    have hcomp : (monic_of_monic_specializations b).comp q * ∏ i, (X - C (a i)).comp q = ∏ i, (X - C (y i)).comp q := by
      rw [← prod_comp, ← prod_comp, ← mul_comp, h]
    simp_rw [h_monic_17, coefficient_linear_map_3, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← hcomp]
    ring

theorem analytic_continuity_condition_57 : curve_core_hypothesis := by
  intro exists_bounded_integral_vectors k d n D hk hD
  subst hD
  refine ⟨analytic_polynomial_specialization _, fun u => ⟨specialization_eq_mul_prod_linear u, fun hu => ?_, fun κ y hy => ?_⟩⟩
  · rw [specialization_eq_mul_prod_linear]
    exact separable_product_of_chart exists_bounded_integral_vectors.complex_real_eq hk u hu
  · rw [specialization_eq_mul_prod_linear] at hy ⊢
    have := scaled_polynomial_factorization rfl (κ ^ k) u.1.2 (fun i => (u.2 i).1) y hy
    simpa [analytic_family_type.eval_weighted_homogeneous_scale, GaloisEquivariantPlaneData.eval_weighted_homogeneous_scale, pow_mul] using this

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.endpoint_order_condition
