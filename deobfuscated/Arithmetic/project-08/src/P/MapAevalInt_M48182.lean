module
public import P.SpecializedRootHeightBound_M59607

@[expose] public section

namespace Corollaries_1

open IsDedekindDomain PowerSeries

private theorem map_aeval_int {σ A A' : Type} [CommRing A] [CommRing A'] [Algebra ℤ A]
    [Algebra ℤ A'] (f : A →+* A') (g : σ → A) (F : MvPolynomial σ ℤ) :
    f (MvPolynomial.aeval g F) = MvPolynomial.aeval (f ∘ g) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem aeval_sub_top_component {σ A : Type} [CommRing A] [Algebra ℤ A] (I : Ideal A) (g g' : σ → A)
    (h : ∀ i, g i - g' i ∈ I) (F : MvPolynomial σ ℤ) :
    MvPolynomial.aeval g F - MvPolynomial.aeval g' F ∈ I := by
  rw [← Ideal.Quotient.eq, map_aeval_int, map_aeval_int]
  have hg : (Ideal.Quotient.mk I) ∘ g = (Ideal.Quotient.mk I) ∘ g' :=
    funext fun i => Ideal.Quotient.eq.mpr (h i)
  rw [hg]

private theorem exists_integer_polynomial_lift {σ : Type} {B : MvPolynomial σ ℚ}
    (hB : ∀ m, ∃ z : ℤ, B.coeff m = z) :
    ∃ F : MvPolynomial σ ℤ, MvPolynomial.map (Int.castRingHom ℚ) F = B := by
  classical
  choose z hz using hB
  refine ⟨∑ m ∈ B.support, MvPolynomial.monomial m (z m), ?_⟩
  ext m
  simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_sum]
  by_cases hm : m ∈ B.support
  · rw [Finset.sum_eq_single m (fun b _ hb => by simp [MvPolynomial.coeff_monomial, hb])
      (fun h => absurd hm h)]
    simp [hz]
  · rw [Finset.sum_eq_zero (fun b hb => by
      simp only [MvPolynomial.coeff_monomial]
      exact ite_eq_right_iff.mpr fun h => absurd (h ▸ hb) hm)]
    simp [MvPolynomial.notMem_support_iff.mp hm]

private theorem power_divisibility_descends_to_subring {A : Type} [CommRing A] (O : Subring A) (M : ℕ) (G : O⟦X⟧)
    (h : (PowerSeries.X : A⟦X⟧) ^ M ∣ PowerSeries.map O.subtype G) :
    (PowerSeries.X : O⟦X⟧) ^ M ∣ G := by
  rw [PowerSeries.X_pow_dvd_iff] at h ⊢
  intro m hm
  have := h m hm
  rw [PowerSeries.coeff_map] at this
  exact Subtype.val_injective (by simpa using this)

theorem height_one_prime_estimate_4 : number_field_discriminant_condition_5 := by
  intro L _ _ w B H M j₀ φ x y hB hdvd hφ hx hy
  obtain ⟨F, rfl⟩ := exists_integer_polynomial_lift (fun m => (hB m).imp fun z hz => hz.1)
  have hcast : ∀ (A : Type) [CommRing A] [Algebra ℚ A] (g : Fin 2 → A),
      MvPolynomial.aeval g (MvPolynomial.map (Int.castRingHom ℚ) F) =
        MvPolynomial.aeval g F := by
    intro A _ _ g
    rw [← algebraMap_int_eq, MvPolynomial.aeval_map_algebraMap]
  rw [hcast] at hdvd ⊢
  set v := w.valuation L
  set O := v.integer
  set t := x - j₀
  have h_mem_1748 : t ∈ O := le_of_lt hx
  let h_mem_716 : O := ⟨t, h_mem_1748⟩
  let h_loc_14569 : O⟦X⟧ := PowerSeries.mk fun n => ⟨PowerSeries.coeff n φ, hφ n⟩
  have h_mem_1838 : PowerSeries.map O.subtype h_loc_14569 = φ := by
    ext n
    simp [h_loc_14569]
  set P := PowerSeries.trunc M h_loc_14569 with hP
  have h_loc_11712 : (PowerSeries.trunc M φ).eval t = O.subtype (P.eval h_mem_716) := by
    rw [← h_mem_1838, PowerSeries.trunc_map, Polynomial.eval_map, ← hP]
    exact Polynomial.eval₂_at_apply O.subtype h_mem_716
  obtain ⟨c, hc1, hc⟩ : ∃ c : L, v c ≤ 1 ∧ y - j₀ - (PowerSeries.trunc M φ).eval t = t ^ M * c := by
    by_cases exc_101 : t ^ M = 0
    · have h0 := hy M
      rw [← map_pow, exc_101, map_zero, le_zero_iff, _root_.map_eq_zero] at h0
      exact ⟨0, by simp, by simp [h0]⟩
    · refine ⟨(y - j₀ - (PowerSeries.trunc M φ).eval t) / t ^ M, ?_, by field_simp⟩
      have hpos : 0 < v t ^ M := by
        rw [← map_pow]
        exact (Valuation.pos_iff v).mpr exc_101
      rw [map_div₀, map_pow, div_le_one₀ hpos]
      exact hy M
  let h_mem_1919 : O := ⟨c, hc1⟩
  let h_loc_9903 : O := (j₀ : O)
  let mem_valuation_subring : O := h_loc_9903 + h_mem_716
  let self_adjoint_lie_projection_option : O := h_loc_9903 + P.eval h_mem_716 + h_mem_716 ^ M * h_mem_1919
  have h_loc_13692 : (mem_valuation_subring : L) = x := by simp [mem_valuation_subring, h_loc_9903, h_mem_716, t]
  have h_mem_1530 : (self_adjoint_lie_projection_option : L) = y := by
    have e1 : (self_adjoint_lie_projection_option : L) = (j₀ : L) + O.subtype (P.eval h_mem_716) + t ^ M * c := by
      simp [self_adjoint_lie_projection_option, h_loc_9903, h_mem_1919, h_mem_716]
    rw [e1, ← h_loc_11712]
    linear_combination -hc
  have com_102 : MvPolynomial.aeval ![x, y] F = O.subtype (MvPolynomial.aeval ![mem_valuation_subring, self_adjoint_lie_projection_option] F) := by
    rw [map_aeval_int]
    congr 1
    ext i
    fin_cases i
    · simp [h_loc_13692]
    · simp [h_mem_1530]
  set I : Ideal O := Ideal.span {h_mem_716 ^ M}
  have h1 : MvPolynomial.aeval ![mem_valuation_subring, self_adjoint_lie_projection_option] F - MvPolynomial.aeval ![mem_valuation_subring, h_loc_9903 + P.eval h_mem_716] F ∈ I := by
    apply aeval_sub_top_component
    intro i
    fin_cases i
    · change mem_valuation_subring - mem_valuation_subring ∈ I
      rw [sub_self]
      exact I.zero_mem
    · change self_adjoint_lie_projection_option - (h_loc_9903 + P.eval h_mem_716) ∈ I
      rw [add_sub_cancel_left]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  have h2 : MvPolynomial.aeval ![mem_valuation_subring, h_loc_9903 + P.eval h_mem_716] F ∈ I := by
    let g : Fin 2 → Polynomial O := ![Polynomial.C h_loc_9903 + Polynomial.X, Polynomial.C h_loc_9903 + P]
    let h_loc_11191 : Fin 2 → O⟦X⟧ := ![PowerSeries.C h_loc_9903 + PowerSeries.X, PowerSeries.C h_loc_9903 + h_loc_14569]
    have hG : (PowerSeries.X : O⟦X⟧) ^ M ∣ MvPolynomial.aeval h_loc_11191 F := by
      apply power_divisibility_descends_to_subring
      have is_unit_of_matrix_base_change : (PowerSeries.map O.subtype) ∘ h_loc_11191 =
          ![PowerSeries.C (j₀ : L) + PowerSeries.X, PowerSeries.C (j₀ : L) + φ] := by
        ext i : 1
        fin_cases i
        · simp [h_loc_11191, h_loc_9903]
        · simp [h_loc_11191, h_loc_9903, h_mem_1838]
      rw [map_aeval_int (PowerSeries.map O.subtype), is_unit_of_matrix_base_change]
      convert hdvd using 3 <;>
      exact Algebra.algebra_ext _ _ fun r => (eq_intCast _ r).trans (eq_intCast _ r).symm
    have h_loc_15447 : (PowerSeries.X : O⟦X⟧) ^ M ∣ (P : O⟦X⟧) - h_loc_14569 := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro m hm
      rw [map_sub, PowerSeries.coeff_coe_trunc_of_lt hm, sub_self]
    have hsub := aeval_sub_top_component (Ideal.span {(PowerSeries.X : O⟦X⟧) ^ M})
      (Polynomial.coeToPowerSeries.ringHom ∘ g) h_loc_11191 (by
        intro i
        rw [Ideal.mem_span_singleton]
        fin_cases i
        · simp [g, h_loc_11191]
        · simpa [g, h_loc_11191] using h_loc_15447) F
    rw [← map_aeval_int, Ideal.mem_span_singleton] at hsub
    have hR : (PowerSeries.X : O⟦X⟧) ^ M ∣ ((MvPolynomial.aeval g F : Polynomial O) : O⟦X⟧) := by
      have := dvd_add hsub hG
      rwa [sub_add_cancel, Polynomial.coeToPowerSeries.ringHom_apply] at this
    obtain ⟨R', hR'⟩ : (Polynomial.X : Polynomial O) ^ M ∣ MvPolynomial.aeval g F := by
      rw [Polynomial.X_pow_dvd_iff]
      intro d hd
      rw [PowerSeries.X_pow_dvd_iff] at hR
      simpa [Polynomial.coeff_coe] using hR d hd
    have exi_115 : Polynomial.eval h_mem_716 (MvPolynomial.aeval g F) =
        MvPolynomial.aeval ![mem_valuation_subring, h_loc_9903 + P.eval h_mem_716] F := by
      rw [← Polynomial.coe_evalRingHom, map_aeval_int (Polynomial.evalRingHom h_mem_716)]
      congr 1
      ext i : 1
      fin_cases i
      · simp [g, mem_valuation_subring, add_comm]
      · simp [g]
    rw [← exi_115, hR', Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
  have h3 : MvPolynomial.aeval ![mem_valuation_subring, self_adjoint_lie_projection_option] F ∈ I := by
    simpa using I.add_mem h1 h2
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp h3
  rw [com_102, ← hd, map_mul, map_mul, map_pow, map_pow]
  exact mul_le_of_le_one_left' (show v (d : L) ≤ 1 from d.2)

end Corollaries_1
