import P.FinsumOverFiberEqBaseAddIte_M39044

noncomputable section
namespace w_arith.RelativeForm_1
open MvPolynomial w_arith.One w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1

namespace place_absolute_value_condition

theorem aeval_int_eq_aeval_rat {A : Type} [CommRing A] [Algebra ℚ A] {d : ℕ} (y : Fin d → A) (q : MvPolynomial (Fin d) ℤ) :
    aeval y q = aeval y (q.map (Int.castRingHom ℚ)) := by
  rw [← algebraMap_int_eq, aeval_map_algebraMap]

theorem aeval_eq_smul_of_map_eq {A : Type} [CommRing A] [Algebra ℚ A] {d : ℕ} {c : ℚ} {f : MvPolynomial (Fin d) ℚ}
    {q : MvPolynomial (Fin d) ℤ} (h : q.map (Int.castRingHom ℚ) = c • f) (y : Fin d → A) :
    aeval y q = c • aeval y f := by
  rw [aeval_int_eq_aeval_rat, h, map_smul]

theorem aeval_clear_denominators_1 {k : Type} [Field k] [CharZero k] {d n m : ℕ} {f : MvPolynomial (Fin d) ℚ}
    {q : MvPolynomial (Fin d) ℤ} (h : q.map (Int.castRingHom ℚ) = ((n : ℚ) ^ m) • f) (y : Fin d → k) :
    aeval y q = (n : k) ^ m * aeval y f := by
  rw [aeval_eq_smul_of_map_eq h, Algebra.smul_def, map_pow, map_natCast]

theorem map_pderiv_eq_smul {d : ℕ} {c : ℚ} {f : MvPolynomial (Fin d) ℚ} {q : MvPolynomial (Fin d) ℤ}
    (h : q.map (Int.castRingHom ℚ) = c • f) (l : Fin d) :
    (pderiv l q).map (Int.castRingHom ℚ) = c • pderiv l f := by
  rw [← pderiv_map, h, Derivation.map_smul]

theorem coeff_zero_aeval {k : Type} [Field k] [CharZero k] {d : ℕ} (γ : Fin d → PowerSeries k)
    (f : MvPolynomial (Fin d) ℚ) :
    PowerSeries.coeff 0 (aeval γ f) = aeval (fun l => PowerSeries.coeff 0 (γ l)) f := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  funext l
  simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem factorial_le_window_iterate (d : ℕ) : 2 * (d + 1).factorial ≤ degree_cutoff d := by
  unfold degree_cutoff
  calc 2 * (d + 1).factorial ≤ (d + 2) * (d + 1).factorial := by gcongr; omega
    _ = (d + 2).factorial := (Nat.factorial_succ (d + 1)).symm
    _ ≤ (d + 3).factorial := Nat.factorial_le (by omega)
    _ ≤ (d + 3).factorial ^ 6 := Nat.le_self_pow (by norm_num) _

end place_absolute_value_condition

open place_absolute_value_condition in
theorem place_absolute_value_condition_holds : place_absolute_value_condition := by
  intro hS hG d
  set 𝒮 := tuple_to_list (X : Fin d → MvPolynomial (Fin d) ℚ) with h_arg_627
  have log_height_le_of_size_bound : 𝒮.length ≤ 2 * (d + 1).factorial ∧ ∀ f ∈ 𝒮, f.totalDegree ≤ d.factorial ^ 2 ∧
      ∃ F : MvPolynomial (Fin d) ℤ, projective_point_field_condition 2 (degree_cutoff d) F ∧
        F.map (Int.castRingHom ℚ) = (d.factorial ^ (d + 1).factorial ^ 2 : ℚ) • f := hS.2 d
  have hF : ∀ i : Fin 𝒮.length, ∃ F : MvPolynomial (Fin d) ℤ, projective_point_field_condition 2 (degree_cutoff d) F ∧
      F.map (Int.castRingHom ℚ) = ((d.factorial : ℚ) ^ (d + 1).factorial ^ 2) • 𝒮.get i :=
    fun i => by simpa using (log_height_le_of_size_bound.2 _ (List.get_mem _ _)).2
  choose ξ h_loc_24765 hξ using hF
  refine ⟨𝒮.length, ξ, log_height_le_of_size_bound.1.trans (factorial_le_window_iterate d), fun i => h_loc_24765 i, ?_⟩
  intro k F _ _ _ _ _ x₀ s v hd h0 h1 wed_100 h_mem_2144
  set a := projective_coefficient_polynomial k d x₀
  set c : k := (d.factorial : k) ^ (d + 1).factorial ^ 2
  have hc : c ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero d))
  refine hG k F {i // aeval a (ξ i) ≠ 0} d s ((d + 1).factorial ^ 2) x₀ v (fun i => aeval a (ξ i.1))
    (Matrix.of fun b i => ∑ l, aeval a (pderiv l (ξ i.1)) * v b l) hd h0 h1 wed_100 ?_ ?_
  · intro cc
    obtain ⟨γ, h_ne_zero_669, hγ⟩ := h_mem_2144 cc
    refine ⟨γ, h_ne_zero_669, ?_⟩
    intro g hg hg0
    have h_loc_21995 : γ = (aeval γ : MvPolynomial (Fin d) ℚ →ₐ[ℚ] PowerSeries k) ∘ X := by
      funext l; simp
    have hmem : g ∈ 𝒮.map (aeval γ) := by rw [h_arg_627, ← hS.1, ← h_loc_21995]; exact hg
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hmem
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hf
    have exists_ad_nilpotent_eigenvector_of_row_pairings : a = fun l => PowerSeries.coeff 0 (γ l) := funext fun l => (h_ne_zero_669 l).1.symm
    have house_zero_2 : aeval a (ξ i) = 0 := by
      rw [aeval_clear_denominators_1 (hξ i), exists_ad_nilpotent_eigenvector_of_row_pairings, ← coeff_zero_aeval, hg0, mul_zero]
    have h := hγ i house_zero_2
    rw [show aeval γ (ξ i) = ((d.factorial : ℚ) ^ (d + 1).factorial ^ 2) • aeval γ (𝒮.get i) by
      convert aeval_eq_smul_of_map_eq (hξ i) γ <;> exact Subsingleton.elim _ _] at h
    exact (smul_eq_zero.1 h).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero d)))
  · intro f hf eq_zero_of_rat_mul_integral
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hf
    have hx : aeval a (ξ i) = c * aeval a (𝒮.get i) := aeval_clear_denominators_1 (hξ i) a
    refine ⟨⟨i, by rw [hx]; exact mul_ne_zero hc eq_zero_of_rat_mul_integral⟩, hx, fun b => ?_⟩
    have hd' : ∀ l, aeval a (pderiv l (ξ i)) = c * aeval a (pderiv l (𝒮.get i)) := fun l =>
      aeval_clear_denominators_1 (map_pderiv_eq_smul (hξ i) l) a
    simp only [Matrix.of_apply, hx, hd', extended_substitution, mul_assoc, ← Finset.mul_sum]
    exact mul_div_mul_left _ _ hc

end w_arith.RelativeForm_1
