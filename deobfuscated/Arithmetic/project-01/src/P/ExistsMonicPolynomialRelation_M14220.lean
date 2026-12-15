module
public import P.DerivationMvPolynomialAeval_M37191
public import P.PolynomialGrowthOnLine_M10811
public import P.LocalizedIndicatorWeightSubEq_M51492

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

open w_arith.AnalyticHypotheses

private def eval_nested_mv_polynomial (x : complex_coordinate_domain g) : polynomial_index_space_1 g →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ : complex_coordinate_domain g => ℂ) x).comp (polynomial_index_space_1 g).val

private theorem coordinate_hom_eq_eval {M : ℕ} (N : IndependentRationalCombinations g M) (x : complex_coordinate_domain g) :
    (eval_nested_mv_polynomial x).toRingHom.comp (MvPolynomial.aeval N.gram_form_eq_quadratic_of_sum).toRingHom =
      MvPolynomial.eval fun i => (N.gram_form_eq_quadratic_of_sum i).1 x := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_) <;> simp [eval_nested_mv_polynomial]

private theorem map_eval_coordinate_apply {M : ℕ} (N : IndependentRationalCombinations g M) (x : complex_coordinate_domain g) (y : polynomial_index_space_1 g)
    (ν : Polynomial (MvPolynomial (polynomial_grid g) ℂ)) :
    (Polynomial.eval₂ (MvPolynomial.aeval N.gram_form_eq_quadratic_of_sum).toRingHom y ν).1 x =
      (ν.map (MvPolynomial.eval fun i => (N.gram_form_eq_quadratic_of_sum i).1 x)).eval (y.1 x) := by
  have := Polynomial.hom_eval₂ ν (MvPolynomial.aeval N.gram_form_eq_quadratic_of_sum).toRingHom (eval_nested_mv_polynomial x).toRingHom y
  rw [coordinate_hom_eq_eval] at this
  rw [Polynomial.eval_map]
  exact this

theorem IndependentRationalCombinations.exists_monic_polynomial_relation {M : ℕ} {c : ℝ} (hL : finite_size_condition g c M) :
    ∀ (N : IndependentRationalCombinations g M) (y : polynomial_index_space_1 g), y ∈ bounded_period_subalgebra g M →
      ∃ (ν : Polynomial (MvPolynomial (polynomial_grid g) ℂ)) (δ : MvPolynomial (polynomial_grid g) ℂ), ν.Monic ∧ δ ≠ 0 ∧
        Polynomial.eval₂ (MvPolynomial.aeval N.gram_form_eq_quadratic_of_sum).toRingHom y ν = 0 ∧
        ∀ w₀, MvPolynomial.eval w₀ δ ≠ 0 → ∀ y₀ : ℂ, (ν.map (MvPolynomial.eval w₀)).eval y₀ = 0 →
          ∃ x : complex_coordinate_domain g, (∀ i, (N.gram_form_eq_quadratic_of_sum i).1 x = w₀ i) ∧ y.1 x = y₀ := by
  classical
  intro N y hy
  obtain ⟨δ, K, hδ, hcard, hdiff, hbound⟩ := IndependentRationalCombinations.generic_fiber_finite hL N y hy
  have hex : ∀ j, ∃ q : MvPolynomial (polynomial_grid g) ℂ, ∀ w, MvPolynomial.eval w δ ≠ 0 →
      N.polynomial_grid_derivative y j w = MvPolynomial.eval w q := fun j => by
    obtain ⟨C, D, hb⟩ := hbound j
    exact polynomial_extension_of_growth hδ (hdiff j) hb
  choose p hp using hex
  let q : ℕ → MvPolynomial (polynomial_grid g) ℂ := fun j => if j = 0 then 1 else p j
  have hq : ∀ w, MvPolynomial.eval w δ ≠ 0 → ∀ (hf : (N.polynomial_grid_values y w).Finite) (j : ℕ),
      MvPolynomial.eval w (q j) = hf.toFinset.val.esymm j := by
    intro w hw hf j
    by_cases hj : j = 0
    · subst hj; simp [q, Multiset.esymm]
    · simp [q, hj, ← hp j w hw, IndependentRationalCombinations.polynomial_grid_derivative, hf]
  let ν : Polynomial (MvPolynomial (polynomial_grid g) ℂ) :=
    ∑ j ∈ Finset.range (K + 1), Polynomial.C ((-1) ^ j * q j) * Polynomial.X ^ (K - j)
  have hν : ∀ w, MvPolynomial.eval w δ ≠ 0 → ∀ hf : (N.polynomial_grid_values y w).Finite, hf.toFinset.card = K →
      ν.map (MvPolynomial.eval w) = (hf.toFinset.val.map fun t => Polynomial.X - Polynomial.C t).prod := by
    intro w hw hf hK
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Finset.card_val, hK]
    simp only [ν, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [hq w hw hf j, mul_assoc]
  refine ⟨ν, δ, ?_, hδ, ?_, ?_⟩
  · have h0 : Polynomial.C ((-1 : MvPolynomial (polynomial_grid g) ℂ) ^ 0 * q 0) * Polynomial.X ^ (K - 0) =
        Polynomial.X ^ K := by simp [q]
    simp only [ν]
    rw [Finset.sum_range_succ', h0, add_comm]
    refine (Polynomial.monic_X_pow K).add_of_left ?_
    rw [Polynomial.degree_X_pow]
    refine (Polynomial.degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe K)).2 fun j hj => ?_)
    rw [Finset.mem_range] at hj
    exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (Nat.cast_lt.2 (by omega))
  ·
    have hD : MvPolynomial.aeval N.gram_form_eq_quadratic_of_sum δ ≠ 0 := fun h0 =>
      hδ (algebraicIndependent_iff_injective_aeval.1 N.algebraic_independent_of_independent_triple (h0.trans (map_zero _).symm))
    have hmul : Polynomial.eval₂ (MvPolynomial.aeval N.gram_form_eq_quadratic_of_sum).toRingHom y ν * MvPolynomial.aeval N.gram_form_eq_quadratic_of_sum δ = 0 := by
      refine Subtype.ext (funext fun x => ?_)
      show (Polynomial.eval₂ (MvPolynomial.aeval N.gram_form_eq_quadratic_of_sum).toRingHom y ν).1 x * (MvPolynomial.aeval N.gram_form_eq_quadratic_of_sum δ).1 x = 0
      have hne_103 := RingHom.congr_fun (coordinate_hom_eq_eval N x) δ
      change (MvPolynomial.aeval N.gram_form_eq_quadratic_of_sum δ).1 x = _ at hne_103
      rw [hne_103, map_eval_coordinate_apply]
      by_cases hw : MvPolynomial.eval (fun i => (N.gram_form_eq_quadratic_of_sum i).1 x) δ = 0
      · rw [hw, mul_zero]
      obtain ⟨hf, hK⟩ := hcard _ hw
      rw [hν _ hw hf hK, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero, zero_mul]
      rw [Multiset.map_map, Multiset.mem_map]
      exact ⟨y.1 x, hf.mem_toFinset.2 ⟨x, fun i => rfl, rfl⟩, by simp⟩
    exact (mul_eq_zero.1 hmul).resolve_right hD
  · intro w₀ hw₀ y₀ hy₀
    obtain ⟨hf, hK⟩ := hcard w₀ hw₀
    rw [hν w₀ hw₀ hf hK, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map,
      Multiset.mem_map] at hy₀
    obtain ⟨v, wed_100, height_cons_one_le_sum⟩ := hy₀
    have hyv : y₀ = v := by simpa [sub_eq_zero] using height_cons_one_le_sum
    obtain ⟨x, hx, hxv⟩ := hf.mem_toFinset.1 (Finset.mem_def.2 wed_100)
    exact ⟨x, hx, hxv.trans hyv.symm⟩

theorem IndependentRationalCombinations.exists_monic_and_ne_zero (h : complex_matrix_condition) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
    0 < M → 4 ∣ M → ∀ (N : IndependentRationalCombinations g M) (y : polynomial_index_space_1 g), y ∈ bounded_period_subalgebra g M →
      ∃ (ν : Polynomial (MvPolynomial (polynomial_grid g) ℂ)) (δ : MvPolynomial (polynomial_grid g) ℂ), ν.Monic ∧ δ ≠ 0 ∧
        Polynomial.eval₂ (MvPolynomial.aeval N.gram_form_eq_quadratic_of_sum).toRingHom y ν = 0 ∧
        ∀ w₀, MvPolynomial.eval w₀ δ ≠ 0 → ∀ y₀ : ℂ, (ν.map (MvPolynomial.eval w₀)).eval y₀ = 0 →
          ∃ x : complex_coordinate_domain g, (∀ i, (N.gram_form_eq_quadratic_of_sum i).1 x = w₀ i) ∧ y.1 x = y₀ := by
  obtain ⟨c, M₀, h_loc_3537⟩ := eventually_finite_size_of_matrix_condition h g
  exact ⟨M₀, fun M hM first_period_eq h_le_5598 => IndependentRationalCombinations.exists_monic_polynomial_relation (h_loc_3537 M hM first_period_eq h_le_5598)⟩

end w_arith.AbelianHeights_1
