module
public import P.MvPolynomialConditionOfConstantBound_M03587

@[expose] public section

namespace Corollaries_1.NumberFieldPolynomials_4

open w_arith.V.EffectiveForm_1 IntegralPolynomialModules MvPolynomial

private theorem binary_exponent_eq_sum_single (m : Fin 2 →₀ ℕ) :
    m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) := by
  ext i
  fin_cases i <;> simp

private theorem support_exponent_le_degree {e : ℕ} {H : MvPolynomial (Fin 2) ℤ}
    (hH : Bounded_1 e H) {m : Fin 2 →₀ ℕ} (hm : m ∈ H.support) (i : Fin 2) : m i ≤ e := by
  have h := (le_totalDegree hm).trans hH.1
  have hsum : m.sum (fun _ k => k) = m 0 + m 1 := by
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
  fin_cases i <;> simp <;> omega

private theorem nat_abs_coeff_le_of_unit_torus_bound {e : ℕ} {H : MvPolynomial (Fin 2) ℤ} (hH : Bounded_1 e H)
    (m : Fin 2 →₀ ℕ) : (H.coeff m).natAbs ≤ 2 ^ e := by
  by_cases hm : m ∈ H.support
  · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _)
      hm).trans hH.2
  · simp [notMem_support_iff.mp hm]

private theorem finite_bounded_integer_mv_polynomials (e : ℕ) :
    {H : MvPolynomial (Fin 2) ℤ | Bounded_1 e H}.Finite := by
  let f : MvPolynomial (Fin 2) ℤ → Fin (e + 1) → Fin (e + 1) → ℤ :=
    fun H i j => H.coeff (Finsupp.single 0 (i : ℕ) + Finsupp.single 1 (j : ℕ))
  refine Set.Finite.of_finite_image (f := f) ?_ ?_
  · refine (Set.Finite.pi fun _ => Set.Finite.pi fun _ =>
      Set.finite_Icc (-2 ^ e : ℤ) (2 ^ e)).subset ?_
    rintro _ ⟨H, hH, rfl⟩ i - j -
    have h : |H.coeff (Finsupp.single 0 (i : ℕ) + Finsupp.single 1 (j : ℕ))| ≤ 2 ^ e := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast nat_abs_coeff_le_of_unit_torus_bound hH _
    exact abs_le.mp h
  · intro H₁ h₁ H₂ h₂ h
    ext m
    by_cases hm : m 0 ≤ e ∧ m 1 ≤ e
    · rw [binary_exponent_eq_sum_single m]
      exact congrFun (congrFun h ⟨m 0, by omega⟩) ⟨m 1, by omega⟩
    · have house_zero_2 (H : MvPolynomial (Fin 2) ℤ) (hH : Bounded_1 e H) : H.coeff m = 0 := by
        by_contra hc
        have hm' := mem_support_iff.mpr hc
        exact hm ⟨support_exponent_le_degree hH hm' 0, support_exponent_le_degree hH hm' 1⟩
      rw [house_zero_2 _ h₁, house_zero_2 _ h₂]

private theorem exists_polynomial_vanishing_on_exceptional (e : ℕ) (K : Type) [Field K] [CharZero K] :
    ∃ Q : MvPolynomial (Fin 2) K, Q ≠ 0 ∧ ∀ t : Fin 2 → K, Exceptional_1 e t → eval t Q = 0 := by
  let s := (finite_bounded_integer_mv_polynomials e).toFinset.filter (· ≠ 0)
  refine ⟨map (Int.castRingHom K) (∏ H ∈ s, H), fun hQ => ?_, ?_⟩
  · have height_bound_prod : ∏ H ∈ s, H = 0 :=
      map_injective _ (RingHom.injective_int _) (hQ.trans (map_zero _).symm)
    exact Finset.prod_ne_zero_iff.mpr (fun H hH => (Finset.mem_filter.mp hH).2) height_bound_prod
  · rintro t ⟨H, h_ne_zero_173, h_loc_24104, h_loc_19150⟩
    rw [eval_map, ← algebraMap_int_eq, ← aeval_def, map_prod]
    exact Finset.prod_eq_zero
      (Finset.mem_filter.mpr ⟨(finite_bounded_integer_mv_polynomials e).mem_toFinset.mpr h_loc_24104, h_ne_zero_173⟩) h_loc_19150

private def rational_configuration_complexity (P : Fin 4 → ℚ × ℚ) : ℕ :=
  ∑ i, ((P i).1.num.natAbs + (P i).1.den + (P i).2.num.natAbs + (P i).2.den)

private theorem rational_coordinate_parameter_bounds (P : Fin 4 → ℚ × ℚ) (i : Fin 4) :
    rational_parameter_condition (rational_configuration_complexity P) (P i).1 ∧ rational_parameter_condition (rational_configuration_complexity P) (P i).2 := by
  have h := Finset.single_le_sum
    (f := fun i => (P i).1.num.natAbs + (P i).1.den + (P i).2.num.natAbs + (P i).2.den)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  simp only [rational_parameter_condition, rational_configuration_complexity] at h ⊢
  omega

theorem number_field_extension_property_11 : number_field_descent_condition_9 := by
  refine ⟨fun B => ⟨fun h P hP => ?_, fun h P hP hl => ?_⟩, fun b h => ?_⟩
  · obtain ⟨Q, hQ, hz⟩ := exists_polynomial_vanishing_on_exceptional (B (rational_configuration_complexity P)) ℚ
    exact ⟨Q, hQ, fun x y hxy => hz _ (h _ P hP (rational_coordinate_parameter_bounds P) x y hxy)⟩
  · obtain ⟨Q, hQ, hz⟩ := exists_polynomial_vanishing_on_exceptional (B (rational_configuration_complexity P)) ℝ
    exact ⟨Q, hQ, fun x y hxy => hz _ (h _ P hP hl (rational_coordinate_parameter_bounds P) x y hxy)⟩
  · obtain ⟨Q, hQ, hz⟩ := exists_polynomial_vanishing_on_exceptional b ℝ
    exact ⟨Q, hQ, fun x y h₁ h₂ h₃ h₄ => hz _ (h x y h₁ h₂ h₃ h₄)⟩

end Corollaries_1.NumberFieldPolynomials_4
