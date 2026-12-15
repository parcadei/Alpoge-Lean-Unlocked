import P.AbsoluteValueOfGaloisModel_M25305

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.bounded_directional_polynomial_tests
open NumberField IsDedekindDomain

variable {L : Type} [Field L] [NumberField L]

private theorem submodule_exponent_pos {w : HeightOneSpectrum (𝓞 L)} {q : ℕ} (hw : IntegralPolynomialModel.height_one_prime_extension_condition w q)
    :
    0 < IntegralPolynomialModel.submodule_exponent w (q : L) := by
  have h1 : w.valuation L (q : L) < 1 := by
    have := (w.valuation_lt_one_iff_mem (K := L) (q : 𝓞 L)).2 hw.2
    simpa using this
  have h0 : w.valuation L (q : L) ≠ 0 := by simp [hw.1.ne_zero]
  have h2 : WithZero.log (w.valuation L (q : L)) < 0 := by
    rw [WithZero.log_lt_iff_lt_exp h0]; simpa using h1
  simp only [IntegralPolynomialModel.submodule_exponent]
  omega

private theorem submodule_exponent_le {w : HeightOneSpectrum (𝓞 L)} {y z : L} (hy : y ≠ 0)
    (hz : z ≠ 0) (h : w.valuation L y ≤ w.valuation L z) : IntegralPolynomialModel.submodule_exponent w z ≤
        IntegralPolynomialModel.submodule_exponent w y := by
  have hy' : w.valuation L y ≠ 0 := by simpa using hy
  have hz' : w.valuation L z ≠ 0 := by simpa using hz
  simp only [IntegralPolynomialModel.submodule_exponent, neg_le_neg_iff]
  exact (WithZero.log_le_log hy' hz').2 h

private theorem valuation_exponent_mul {w : HeightOneSpectrum (𝓞 L)} {y z : L} (hy : y ≠ 0) (hz : z ≠ 0) :
    IntegralPolynomialModel.submodule_exponent w (y * z) = IntegralPolynomialModel.submodule_exponent w y + IntegralPolynomialModel.submodule_exponent w z := by
  have hy' : w.valuation L y ≠ 0 := by simpa using hy
  have hz' : w.valuation L z ≠ 0 := by simpa using hz
  simp only [IntegralPolynomialModel.submodule_exponent, map_mul, WithZero.log_mul hy' hz']
  ring

private theorem submodule_exponent_prod {w : HeightOneSpectrum (𝓞 L)} {ι : Type} (t : Finset ι) (f : ι → L)
    (hf : ∀ i ∈ t, f i ≠ 0) : IntegralPolynomialModel.submodule_exponent w (∏ i ∈ t, f i) = ∑ i ∈ t, IntegralPolynomialModel.submodule_exponent
        w (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [IntegralPolynomialModel.submodule_exponent]
  | insert a t ha ih =>
    have h_mem_588 : ∀ i ∈ t, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      valuation_exponent_mul (hf a (Finset.mem_insert_self a t)) (Finset.prod_ne_zero_iff.2 h_mem_588), ih h_mem_588]

private theorem submodule_exponent_unit_smul {w : HeightOneSpectrum (𝓞 L)} (u : ℤˣ) (y : L) :
    IntegralPolynomialModel.submodule_exponent w (u • y) = IntegralPolynomialModel.submodule_exponent w y := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h, IntegralPolynomialModel.submodule_exponent, Units.smul_def]

theorem determinant_valuation_lower_bound : determinant_lower_bound_of_entry_data := by
  intro L _ _ w q s N β ℓ hw hℓ hN dif_105
  classical
  have hc : (0 : ℝ) < (IntegralPolynomialModel.submodule_exponent w (q : L) : ℝ) := by exact_mod_cast submodule_exponent_pos hw
  set t : Equiv.Perm (Fin s) → L := fun σ => Equiv.Perm.sign σ • ∏ i, N (σ i) i with h_arg_6956
  obtain ⟨σ, -, hσ⟩ := Finset.exists_max_image Finset.univ (fun σ => w.valuation L (t σ))
    Finset.univ_nonempty
  have hle : w.valuation L N.det ≤ w.valuation L (t σ) := by
    rw [Matrix.det_apply]
    exact Valuation.map_sum_le _ fun τ _ => hσ τ (Finset.mem_univ τ)
  have ht : t σ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hle
    exact dif_105 ((Valuation.zero_iff _).1 (le_antisymm hle zero_le))
  have hentry : ∀ i, N (σ i) i ≠ 0 := by
    have height_bound_prod : ∏ i, N (σ i) i ≠ 0 := fun h => ht (by simp [h_arg_6956, h])
    exact fun i => Finset.prod_ne_zero_iff.1 height_bound_prod i (Finset.mem_univ i)
  have h_loc_11950 : IntegralPolynomialModel.submodule_exponent w (t σ) = ∑ i, IntegralPolynomialModel.submodule_exponent w (N (σ i) i) := by
    rw [h_arg_6956, submodule_exponent_unit_smul, submodule_exponent_prod _ _ fun i _ => hentry i]
  have h1 : IntegralPolynomialModel.local_valuation_weight w q (t σ) ≤ IntegralPolynomialModel.local_valuation_weight w q N.det := by
    have := submodule_exponent_le dif_105 ht hle
    unfold IntegralPolynomialModel.local_valuation_weight
    gcongr
  have h2 : IntegralPolynomialModel.local_valuation_weight w q (t σ) = ∑ i, IntegralPolynomialModel.local_valuation_weight w q (N (σ i) i) :=
      by
    simp only [IntegralPolynomialModel.local_valuation_weight, h_loc_11950, Int.cast_sum, Finset.sum_div]
  have h3 : ∑ i, (β i - ℓ (σ i) i) ≤ ∑ i, IntegralPolynomialModel.local_valuation_weight w q (N (σ i) i) :=
    Finset.sum_le_sum fun i _ => hN _ _ (hentry i)
  have h4 : ∑ i, ℓ (σ i) i ≤ ∑ a, ∑ a', ℓ a a' := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun i _ =>
      Finset.single_le_sum (f := fun a => ℓ a i) (fun a _ => hℓ a i) (Finset.mem_univ _)
  rw [Finset.sum_sub_distrib] at h3
  linarith

end ExplicitBounds_1.NumberFieldPolynomials_7.bounded_directional_polynomial_tests
