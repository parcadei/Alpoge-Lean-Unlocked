import P.ValuationGrowthHypotheses_M42263

noncomputable section

namespace w_arith.SmoothCurve_1



namespace submodule_closure_of_tuple

open scoped LaurentSeries

theorem negative_coeff_vanish_iff_order_nonneg {F : Type} [Field F] (f : F⸨X⸩) :
    (∀ n : ℤ, n < 0 → f.coeff n = 0) ↔ 0 ≤ f.order := by
  constructor
  · intro h
    by_contra hlt
    replace hlt := lt_of_not_ge hlt
    have h0 := h _ hlt
    rw [HahnSeries.coeff_order_eq_zero] at h0
    subst h0
    simp at hlt
  · intro h n hn
    exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hn h)

theorem laurent_derivative_coeff {F : Type} [Field F] (f : F⸨X⸩) (n : ℤ) :
    (LaurentSeries.derivative F f).coeff n = (n + 1) • f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  simp

theorem derivative_order_nonneg {F : Type} [Field F] (f : F⸨X⸩) (hf : 0 ≤ f.order) :
    0 ≤ (LaurentSeries.derivative F f).order := by
  rw [← negative_coeff_vanish_iff_order_nonneg] at hf ⊢
  intro n hn
  rw [laurent_derivative_coeff]
  rcases lt_or_eq_of_le (show n + 1 ≤ 0 by omega) with h | h
  · rw [hf _ h, smul_zero]
  · rw [h, zero_smul]

theorem derivative_ne_zero_order_zero_of_order_one {F : Type} [Field F] [CharZero F] (f : F⸨X⸩)
    (hf : f.order = 1) : LaurentSeries.derivative F f ≠ 0 ∧
      (LaurentSeries.derivative F f).order = 0 := by
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by
    rintro rfl
    simp at hf
  have hc : (LaurentSeries.derivative F f).coeff 0 ≠ 0 := by
    rw [laurent_derivative_coeff]
    have h1 : f.coeff 1 ≠ 0 := by
      rw [← hf]
      exact mt HahnSeries.coeff_order_eq_zero.mp eq_zero_of_rat_mul_integral
    simpa using h1
  refine ⟨HahnSeries.ne_zero_of_coeff_ne_zero hc, le_antisymm
    (HahnSeries.order_le_of_coeff_ne_zero hc) (derivative_order_nonneg f (by rw [hf]; norm_num))⟩

theorem order_mul_nonneg_iff_of_order_zero {F : Type} [Field F] (a b : F⸨X⸩) (hb : b ≠ 0)
    (analytic_polynomial_condition_of_special_linear : b.order = 0) : 0 ≤ (a * b).order ↔ 0 ≤ a.order := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rw [HahnSeries.order_mul ha hb, analytic_polynomial_condition_of_special_linear, add_zero]

end submodule_closure_of_tuple

theorem submodule_closure_of_tuple : global_bound_condition := by
  intro G TupleClosureAxioms ScaledLaurentMonomialData analytic_polynomial_condition_17 F K _ _ _ _ h_mem_1663 j t m hz ht hm s
  have h_loc_12620 : sharp_mordell_conjecture F K := h_mem_1663.1
  obtain ⟨P, h_arg_42, hP⟩ := (G.valuation_condition_6 F K).2 j
  have h_loc_24236 : Over F P := h_arg_42.1
  obtain ⟨A, hA, h_loc_6647⟩ : ∃ A : Subalgebra F K, AffineDedekindModel A ∧ (A : Set K) ⊆ P := by
    have local_orbit_comparison := (G.valuation_submodule_condition_4 F K h_loc_12620 t ht).1
    rcases local_orbit_comparison.2.2 P h_loc_24236 with h | h
    · exact ⟨_, local_orbit_comparison.1, h⟩
    · exact ⟨_, local_orbit_comparison.2.1, h⟩
  obtain ⟨z, h_analytic_18, h_arg_8890, h_mem_2367⟩ := analytic_polynomial_condition_17 F K h_loc_12620 A P hA h_loc_6647
  have hbij := (G.finite_index_condition_42 F K h_loc_12620).2.2 z h_arg_8890
  obtain ⟨π, hπ⟩ := hz
  obtain ⟨e, he⟩ := hbij.2 (KaehlerDifferential.D F K π)
  obtain ⟨d, hd⟩ := hbij.2 (KaehlerDifferential.D F K t)
  have ten_101 : ∀ c : K, exists_joint_modular_model F m (c • KaehlerDifferential.D F K z) =
      c ^ m • exists_joint_modular_model F m (KaehlerDifferential.D F K z) := by
    intro c
    have := (TupleClosureAxioms F K h_loc_12620 z m h_arg_8890).2 (fun _ => c)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
    exact this
  have hch := ScaledLaurentMonomialData F K h_mem_1663 j z m ⟨π, hπ⟩ h_arg_8890.1 hm
  have h_loc_8492 : π ∈ P := (hP π).1 (by rw [hπ]; norm_num)
  have h_le_6316 : e ∈ P := by
    have hmem : exists_joint_modular_model F m (KaehlerDifferential.D F K π) ∈ differential_tensor_span F m (P : Set K) := by
      refine Submodule.subset_span ⟨1, P.one_mem, fun _ => π, fun _ => h_loc_8492, ?_⟩
      rw [one_smul]
      rfl
    rw [← he, ten_101, h_mem_2367] at hmem
    have h1 := (hP _).2 hmem
    rw [map_pow, HahnSeries.order_pow, nsmul_eq_mul] at h1
    rw [← hP]
    by_contra hneg
    replace hneg := lt_of_not_ge hneg
    have hm' : (0 : ℤ) < m := by exact_mod_cast hm
    nlinarith
  obtain ⟨uniformizer_ne_zero_1, h_mem_1340⟩ := submodule_closure_of_tuple.derivative_ne_zero_order_zero_of_order_one (j π) hπ
  have h_loc_11465 := (hch.2 π e).1 he.symm
  have h_loc_8439 : (LaurentSeries.derivative F (j z)).order = 0 := by
    have hme_111 : 0 ≤ (LaurentSeries.derivative F (j z)).order :=
      submodule_closure_of_tuple.derivative_order_nonneg _ ((hP z).2 (h_loc_6647 h_analytic_18))
    have smo_100 : 0 ≤ (j e).order := (hP e).2 h_le_6316
    have h_le_7686 : j e ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at h_loc_11465
      exact uniformizer_ne_zero_1 h_loc_11465
    rw [h_loc_11465, HahnSeries.order_mul h_le_7686 hch.1] at h_mem_1340
    omega
  have h_loc_7232 := (hch.2 t d).1 hd.symm
  have h_loc_4613 : {f : K | 0 ≤ (j f).order} = (P : Set K) := Set.ext hP
  have complex_function_pairing : s • exists_joint_modular_model F m (KaehlerDifferential.D F K t) =
      (s * d ^ m) • exists_joint_modular_model F m (KaehlerDifferential.D F K z) := by
    rw [← hd, ten_101, smul_smul]
  have h_loc_20671 : j s * LaurentSeries.derivative F (j t) ^ m =
      j (s * d ^ m) * LaurentSeries.derivative F (j z) ^ m := by
    rw [h_loc_7232, map_mul, map_pow, mul_pow]
    ring
  rw [h_loc_4613, complex_function_pairing, h_mem_2367, submodule_closure_of_tuple.negative_coeff_vanish_iff_order_nonneg, h_loc_20671,
    submodule_closure_of_tuple.order_mul_nonneg_iff_of_order_zero _ _ (pow_ne_zero _ hch.1)
      (by rw [HahnSeries.order_pow, h_loc_8439, smul_zero]), hP]

end w_arith.SmoothCurve_1
