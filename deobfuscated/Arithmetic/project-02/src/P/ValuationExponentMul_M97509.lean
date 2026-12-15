module
public import P.AbsoluteValueOfGaloisModel_M55297

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.PrimeFamilyCompatibility.bounded_directional_polynomial_tests
open NumberField IsDedekindDomain w_arith.exists_symplectic_action_with_shift.Core

variable {L : Type} [Field L] [NumberField L]

private theorem submodule_exponent_pos {w : HeightOneSpectrum (𝓞 L)} {q : ℕ} (hw : Over w q) :
    0 < valuation_pow_degree_le_of_total_degree_le w (q : L) := by
  have h1 : w.valuation L (q : L) < 1 := by
    have := (w.valuation_lt_one_iff_mem (K := L) (q : 𝓞 L)).2 hw.2
    simpa using this
  have h0 : w.valuation L (q : L) ≠ 0 := by simp [hw.1.ne_zero]
  have h2 : WithZero.log (w.valuation L (q : L)) < 0 := by
    rw [WithZero.log_lt_iff_lt_exp h0]; simpa using h1
  simp only [valuation_pow_degree_le_of_total_degree_le]
  omega

private theorem submodule_exponent_le {w : HeightOneSpectrum (𝓞 L)} {y z : L} (hy : y ≠ 0)
    (hz : z ≠ 0) (h : w.valuation L y ≤ w.valuation L z) : valuation_pow_degree_le_of_total_degree_le w z ≤ valuation_pow_degree_le_of_total_degree_le w y := by
  have hy' : w.valuation L y ≠ 0 := by simpa using hy
  have hz' : w.valuation L z ≠ 0 := by simpa using hz
  simp only [valuation_pow_degree_le_of_total_degree_le, neg_le_neg_iff]
  exact (WithZero.log_le_log hy' hz').2 h

private theorem valuation_exponent_mul {w : HeightOneSpectrum (𝓞 L)} {y z : L} (hy : y ≠ 0) (hz : z ≠ 0) :
    valuation_pow_degree_le_of_total_degree_le w (y * z) = valuation_pow_degree_le_of_total_degree_le w y + valuation_pow_degree_le_of_total_degree_le w z := by
  have hy' : w.valuation L y ≠ 0 := by simpa using hy
  have hz' : w.valuation L z ≠ 0 := by simpa using hz
  simp only [valuation_pow_degree_le_of_total_degree_le, map_mul, WithZero.log_mul hy' hz']
  ring

private theorem submodule_exponent_prod {w : HeightOneSpectrum (𝓞 L)} {ι : Type} (t : Finset ι) (f : ι → L)
    (hf : ∀ i ∈ t, f i ≠ 0) : valuation_pow_degree_le_of_total_degree_le w (∏ i ∈ t, f i) = ∑ i ∈ t, valuation_pow_degree_le_of_total_degree_le w (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [valuation_pow_degree_le_of_total_degree_le]
  | insert a t ha ih =>
    have h_mem_588 : ∀ i ∈ t, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      valuation_exponent_mul (hf a (Finset.mem_insert_self a t)) (Finset.prod_ne_zero_iff.2 h_mem_588), ih h_mem_588]

private theorem submodule_exponent_unit_smul {w : HeightOneSpectrum (𝓞 L)} (u : ℤˣ) (y : L) :
    valuation_pow_degree_le_of_total_degree_le w (u • y) = valuation_pow_degree_le_of_total_degree_le w y := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h, valuation_pow_degree_le_of_total_degree_le, Units.smul_def]

theorem determinant_valuation_lower_bound : determinant_lower_bound_of_entry_data := by
  intro L _ _ w q s N β ℓ hw hℓ hN dif_105
  classical
  have hc : (0 : ℝ) < (valuation_pow_degree_le_of_total_degree_le w (q : L) : ℝ) := by exact_mod_cast submodule_exponent_pos hw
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
  have h_loc_11950 : valuation_pow_degree_le_of_total_degree_le w (t σ) = ∑ i, valuation_pow_degree_le_of_total_degree_le w (N (σ i) i) := by
    rw [h_arg_6956, submodule_exponent_unit_smul, submodule_exponent_prod _ _ fun i _ => hentry i]
  have h1 : exists_invariant_of_bounded_degree w q (t σ) ≤ exists_invariant_of_bounded_degree w q N.det := by
    have := submodule_exponent_le dif_105 ht hle
    unfold exists_invariant_of_bounded_degree
    gcongr
  have h2 : exists_invariant_of_bounded_degree w q (t σ) = ∑ i, exists_invariant_of_bounded_degree w q (N (σ i) i) := by
    simp only [exists_invariant_of_bounded_degree, h_loc_11950, Int.cast_sum, Finset.sum_div]
  have h3 : ∑ i, (β i - ℓ (σ i) i) ≤ ∑ i, exists_invariant_of_bounded_degree w q (N (σ i) i) :=
    Finset.sum_le_sum fun i _ => hN _ _ (hentry i)
  have h4 : ∑ i, ℓ (σ i) i ≤ ∑ a, ∑ a', ℓ a a' := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun i _ =>
      Finset.single_le_sum (f := fun a => ℓ a i) (fun a _ => hℓ a i) (Finset.mem_univ _)
  rw [Finset.sum_sub_distrib] at h3
  linarith

end w_arith.Variants_1.PrimeFamilyCompatibility.bounded_directional_polynomial_tests
