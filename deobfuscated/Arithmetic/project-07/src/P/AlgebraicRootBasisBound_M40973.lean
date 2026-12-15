module
public import P.NumberFieldPolynomialHypothesis_M09399

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith
open NumberField

namespace NumberFieldCoefficients

theorem pow_mod_monic_of_lt {f : Polynomial ℤ} {d n : ℕ} (hf : f.Monic) (hd : f.natDegree = d) (hn : n < d) :
    (Polynomial.X ^ n : Polynomial ℤ) %ₘ f = Polynomial.X ^ n := by
  apply (Polynomial.modByMonic_eq_self_iff hf).2
  rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hf.ne_zero, hd]
  exact_mod_cast hn

theorem nat_degree_mod_by_monic_lt_1 {f : Polynomial ℤ} {d : ℕ} (hf : f.Monic) (hd : f.natDegree = d) (exists_normalized_moment_derivative : 1 ≤ d)
    (p : Polynomial ℤ) : (p %ₘ f).natDegree < d := by
  have h1 : f ≠ 1 := by
    rintro rfl
    simp at hd
    omega
  exact hd ▸ Polynomial.natDegree_modByMonic_lt p hf h1

theorem mul_variable_mod_monic {f r : Polynomial ℤ} {d : ℕ} (hf : f.Monic) (hd : f.natDegree = d) (exists_normalized_moment_derivative : 1 ≤ d)
    (hr : r.natDegree < d) :
    (Polynomial.X * r) %ₘ f = Polynomial.X * r - Polynomial.C (r.coeff (d - 1)) * f := by
  have h := Polynomial.modByMonic_eq_of_dvd_sub hf
    (show f ∣ Polynomial.X * r - (Polynomial.X * r - Polynomial.C (r.coeff (d - 1)) * f) from
      ⟨Polynomial.C (r.coeff (d - 1)), by ring⟩)
  rw [h]
  apply (Polynomial.modByMonic_eq_self_iff hf).2
  rw [Polynomial.degree_eq_natDegree hf.ne_zero, hd, Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
  rcases Nat.lt_or_ge (k + 1) (d + 1) with h' | h'
  · have hk : k = d - 1 := by omega
    have val_151 : k + 1 = f.natDegree := by omega
    rw [val_151, hf.coeff_natDegree, hk]
    ring
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : r.natDegree < k),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < k + 1)]
    ring

theorem abs_sub_le_add_abs (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa using abs_sub_le a 0 b

theorem abs_coeff_pow_mod_monic_le {f : Polynomial ℤ} {d : ℕ} {E : ℝ} (hf : f.Monic) (hd : f.natDegree = d) (exists_normalized_moment_derivative : 1 ≤ d)
    (h_loc_1940 : 0 ≤ E) (hE : ∀ i, |(f.coeff i : ℝ)| ≤ E) :
    ∀ n b, |((((Polynomial.X ^ n : Polynomial ℤ) %ₘ f).coeff b : ℤ) : ℝ)| ≤ (1 + E) ^ (n + 1 - d) := by
  have h_loc_1896 : (1 : ℝ) ≤ 1 + E := by linarith
  have small : ∀ n, n < d → ∀ b,
      |((((Polynomial.X ^ n : Polynomial ℤ) %ₘ f).coeff b : ℤ) : ℝ)| ≤ (1 + E) ^ (n + 1 - d) := by
    intro n hn b
    rw [pow_mod_monic_of_lt hf hd hn, Polynomial.coeff_X_pow]
    refine le_trans ?_ (one_le_pow₀ h_loc_1896)
    split_ifs <;> simp
  intro n
  induction n with
  | zero => exact small 0 (by omega)
  | succ n ih =>
    by_cases hn : n + 1 < d
    · exact small _ hn
    · intro b
      have height_ratio_le : (Polynomial.X ^ (n + 1) : Polynomial ℤ) %ₘ f
          = (Polynomial.X * ((Polynomial.X ^ n : Polynomial ℤ) %ₘ f)) %ₘ f := by
        apply Polynomial.modByMonic_eq_of_dvd_sub hf
        refine ⟨Polynomial.X * ((Polynomial.X ^ n : Polynomial ℤ) /ₘ f), ?_⟩
        have := Polynomial.modByMonic_add_div (Polynomial.X ^ n : Polynomial ℤ) f
        linear_combination (-Polynomial.X) * this
      rw [height_ratio_le, mul_variable_mod_monic hf hd exists_normalized_moment_derivative (nat_degree_mod_by_monic_lt_1 hf hd exists_normalized_moment_derivative _), Polynomial.coeff_sub,
        Polynomial.coeff_C_mul]
      have hX : |((((Polynomial.X * ((Polynomial.X ^ n : Polynomial ℤ) %ₘ f)).coeff b) : ℤ) : ℝ)|
          ≤ (1 + E) ^ (n + 1 - d) := by
        rcases b with _ | b
        · rw [Polynomial.coeff_X_mul_zero, Int.cast_zero, abs_zero]
          positivity
        · rw [Polynomial.coeff_X_mul]
          exact ih b
      have parabolic_lie_automorphism_exp_of_nilpotent_ad : n + 1 + 1 - d = (n + 1 - d) + 1 := by omega
      rw [parabolic_lie_automorphism_exp_of_nilpotent_ad, pow_succ]
      push_cast
      calc _ ≤ |((((Polynomial.X * ((Polynomial.X ^ n : Polynomial ℤ) %ₘ f)).coeff b) : ℤ) : ℝ)|
              + |((((Polynomial.X ^ n : Polynomial ℤ) %ₘ f).coeff (d - 1) : ℤ) : ℝ)|
                * |((f.coeff b : ℤ) : ℝ)| := by
            rw [← abs_mul]; exact abs_sub_le_add_abs _ _
        _ ≤ (1 + E) ^ (n + 1 - d) + (1 + E) ^ (n + 1 - d) * E :=
            add_le_add hX (mul_le_mul (ih _) (hE _) (abs_nonneg _) (by positivity))
        _ = (1 + E) ^ (n + 1 - d) * (1 + E) := by ring

def multiplication_matrix_coeff (f : Polynomial ℤ) (d : ℕ) (i j a : Fin d) : ℤ :=
  ((Polynomial.X ^ ((a : ℕ) + j) : Polynomial ℤ) %ₘ f).coeff i

def parameter_matrix_1 (f : Polynomial ℤ) (d : ℕ) (m : Fin d → ℤ) : Matrix (Fin d) (Fin d) ℤ :=
  Matrix.of fun i j => ∑ a, m a * multiplication_matrix_coeff f d i j a

def norm_form_polynomial (f : Polynomial ℤ) (d : ℕ) : MvPolynomial (Fin d) ℤ :=
  ∑ σ : Equiv.Perm (Fin d), ∑ φ ∈ Fintype.piFinset (fun _ : Fin d => (Finset.univ : Finset (Fin d))),
    MvPolynomial.C (((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ∏ i, multiplication_matrix_coeff f d (σ i) i (φ i)) *
      ∏ i, MvPolynomial.X (φ i)

theorem eval_norm_form_eq_det (f : Polynomial ℤ) (d : ℕ) (m : Fin d → ℤ) :
    MvPolynomial.eval m (norm_form_polynomial f d) = (parameter_matrix_1 f d m).det := by
  rw [Matrix.det_apply]
  simp only [norm_form_polynomial, parameter_matrix_1, map_sum, map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X,
    Matrix.of_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_univ_sum, Units.smul_def, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

theorem total_degree_norm_form_le_1 (f : Polynomial ℤ) (d : ℕ) : (norm_form_polynomial f d).totalDegree ≤ d := by
  unfold norm_form_polynomial
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ => ?_)
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun φ _ => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  simp [MvPolynomial.totalDegree_X]

theorem abs_coeff_prod_variables_le_one {d : ℕ} (φ : Fin d → Fin d) (e : Fin d →₀ ℕ) :
    |(((∏ i, MvPolynomial.X (φ i) : MvPolynomial (Fin d) ℤ).coeff e : ℤ) : ℝ)| ≤ 1 := by
  obtain ⟨s, hs⟩ : ∃ s, (∏ i, MvPolynomial.X (φ i) : MvPolynomial (Fin d) ℤ)
      = MvPolynomial.monomial s 1 := by
    refine Finset.prod_induction _ (fun q => ∃ s, q = MvPolynomial.monomial s (1 : ℤ)) ?_ ?_ ?_
    · rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
      exact ⟨s + t, by rw [MvPolynomial.monomial_mul_monomial, one_mul]⟩
    · exact ⟨0, by rw [← MvPolynomial.C_apply, MvPolynomial.C_1]⟩
    · intro i _
      exact ⟨Finsupp.single _ 1, rfl⟩
  rw [hs, MvPolynomial.coeff_monomial]
  split_ifs <;> simp

theorem abs_coeff_norm_form_le (f : Polynomial ℤ) (d : ℕ) (T : ℝ) (adj_101 : 0 ≤ T)
    (hT : ∀ i j a, |(multiplication_matrix_coeff f d i j a : ℝ)| ≤ T) (e : Fin d →₀ ℕ) :
    |((norm_form_polynomial f d).coeff e : ℝ)| ≤ ((d.factorial * d ^ d : ℕ) : ℝ) * T ^ d := by
  have ha : ∀ σ : Equiv.Perm (Fin d), ∀ φ : Fin d → Fin d,
      |(((MvPolynomial.C (((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ∏ i, multiplication_matrix_coeff f d (σ i) i (φ i)) *
        ∏ i, MvPolynomial.X (φ i) : MvPolynomial (Fin d) ℤ).coeff e : ℤ) : ℝ)| ≤ T ^ d := by
    intro σ φ
    rw [MvPolynomial.coeff_C_mul, Int.cast_mul, abs_mul]
    have h2 : |((((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ∏ i, multiplication_matrix_coeff f d (σ i) i (φ i) : ℤ) : ℝ)| ≤ T ^ d := by
      rw [Int.cast_mul, Int.cast_prod, abs_mul, Finset.abs_prod]
      have hs : |((((Equiv.Perm.sign σ : ℤˣ) : ℤ)) : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hs, one_mul]
      calc ∏ i, |(multiplication_matrix_coeff f d (σ i) i (φ i) : ℝ)| ≤ ∏ _i : Fin d, T := by
            gcongr with i hi
            exact hT _ _ _
        _ = T ^ d := by simp
    calc _ ≤ T ^ d * 1 := mul_le_mul h2 (abs_coeff_prod_variables_le_one φ e) (abs_nonneg _) (by positivity)
      _ = T ^ d := mul_one _
  unfold norm_form_polynomial
  simp only [MvPolynomial.coeff_sum, Int.cast_sum]
  calc _ ≤ ∑ σ : Equiv.Perm (Fin d),
        ∑ φ ∈ Fintype.piFinset (fun _ : Fin d => (Finset.univ : Finset (Fin d))), T ^ d := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun φ _ => ha σ φ)
    _ = _ := by
        rw [Finset.sum_const, Finset.sum_const, Fintype.card_piFinset, Finset.card_univ,
          Fintype.card_perm]
        simp
        ring

theorem root_pow_eq_sum_remainder {A : Type} [CommRing A] (θ : A) {f : Polynomial ℤ} {d : ℕ} (hf : f.Monic)
    (hd : f.natDegree = d) (exists_normalized_moment_derivative : 1 ≤ d) (scaled_root_bound : Polynomial.aeval θ f = 0) (n : ℕ) :
    θ ^ n = ∑ i : Fin d, ((Polynomial.X ^ n : Polynomial ℤ) %ₘ f).coeff i • θ ^ (i : ℕ) := by
  have h := congrArg (Polynomial.aeval θ) (Polynomial.modByMonic_add_div (Polynomial.X ^ n : Polynomial ℤ) f)
  rw [map_add, map_mul, scaled_root_bound, zero_mul, add_zero, map_pow, Polynomial.aeval_X] at h
  rw [← h, Polynomial.aeval_eq_sum_range' (nat_degree_mod_by_monic_lt_1 hf hd exists_normalized_moment_derivative _), Finset.sum_range]

theorem power_basis_mul_pow {A : Type} [CommRing A] (θ : A) {f : Polynomial ℤ} {d : ℕ} (hf : f.Monic)
    (hd : f.natDegree = d) (exists_normalized_moment_derivative : 1 ≤ d) (scaled_root_bound : Polynomial.aeval θ f = 0) (m : Fin d → ℤ) (j : Fin d) :
    (∑ a : Fin d, m a • θ ^ (a : ℕ)) * θ ^ (j : ℕ) = ∑ i : Fin d, parameter_matrix_1 f d m i j • θ ^ (i : ℕ) := by
  calc (∑ a : Fin d, m a • θ ^ (a : ℕ)) * θ ^ (j : ℕ)
      = ∑ a : Fin d, m a • θ ^ ((a : ℕ) + j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [smul_mul_assoc, pow_add]
    _ = ∑ a : Fin d, ∑ i : Fin d, (m a * multiplication_matrix_coeff f d i j a) • θ ^ (i : ℕ) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [root_pow_eq_sum_remainder θ hf hd exists_normalized_moment_derivative scaled_root_bound ((a : ℕ) + j), Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul]
        rfl
    _ = ∑ i : Fin d, parameter_matrix_1 f d m i j • θ ^ (i : ℕ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [parameter_matrix_1, Matrix.of_apply, Finset.sum_smul]

theorem algebraic_root_basis_bound (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) {f : Polynomial ℤ}
    (hf : f.Monic) (hd : f.natDegree = d) (exists_normalized_moment_derivative : 1 ≤ d) (scaled_root_bound : Polynomial.aeval θ f = 0)
    (hrank : Module.finrank ℚ F = d) (hind : LinearIndependent ℤ (fun a : Fin d => θ ^ (a : ℕ)))
    (m : Fin d → ℤ) :
    Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ)) = (parameter_matrix_1 f d m).det := by
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := FaithfulSMul.algebraMap_injective (𝓞 F) F
  have h_loc_15290 : LinearIndependent ℤ (fun a : Fin d => (algebraMap (𝓞 F) F θ) ^ (a : ℕ)) := by
    have h := hind.map' (algebraMap (𝓞 F) F).toAddMonoidHom.toIntLinearMap
      (LinearMap.ker_eq_bot.2 hinj)
    convert h using 1
    funext a
    simp
  have h_loc_16367 : LinearIndependent ℚ (fun a : Fin d => (algebraMap (𝓞 F) F θ) ^ (a : ℕ)) :=
    (LinearIndependent.iff_fractionRing ℤ ℚ).1 h_loc_15290
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let B : Module.Basis (Fin d) ℚ F := basisOfLinearIndependentOfCardEqFinrank h_loc_16367 (by simp [hrank])
  have hB : ∀ a, B a = (algebraMap (𝓞 F) F θ) ^ (a : ℕ) := fun a => by simp [B]
  have hx : ∀ j, algebraMap (𝓞 F) F (∑ a : Fin d, m a • θ ^ (a : ℕ)) * B j
      = ∑ i : Fin d, ((parameter_matrix_1 f d m i j : ℤ) : ℚ) • B i := by
    intro j
    rw [hB j, ← map_pow, ← map_mul, power_basis_mul_pow θ hf hd exists_normalized_moment_derivative scaled_root_bound m j, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, map_pow, hB i]
    exact (Int.cast_smul_eq_zsmul ℚ _ _).symm
  have hM : Algebra.leftMulMatrix B (algebraMap (𝓞 F) F (∑ a : Fin d, m a • θ ^ (a : ℕ)))
      = (parameter_matrix_1 f d m).map (Int.cast : ℤ → ℚ) := by
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul, hx, B.repr_sum_self]
    simp
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int, Algebra.norm_eq_matrix_det B, hM]
  have := RingHom.map_det (Int.castRingHom ℚ) (parameter_matrix_1 f d m)
  simpa using this.symm

theorem norm_form_coeff_height_le (F : Type) [Field F] [NumberField F] (d : ℕ) {f : Polynomial ℤ} (hf : f.Monic)
    (hd : f.natDegree = d) (exists_normalized_moment_derivative : 1 ≤ d) (h_arg_8995 : ∀ i, derivation_finset_prod (f.coeff i) ≤ primitiveElementConstant_1 d * fueter_polya_constant_1 F)
    (e : Fin d →₀ ℕ) : derivation_finset_prod ((norm_form_polynomial f d).coeff e) ≤ normFormConstant_1 d * fueter_polya_constant_1 F := by
  have hX1 : 1 ≤ fueter_polya_constant_1 F := by
    unfold fueter_polya_constant_1
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
    linarith [Real.log_nonneg h1]
  have hc0 : 0 ≤ (primitiveElementConstant_1 d : ℝ) * fueter_polya_constant_1 F := by positivity
  have number_field_polynomial_4 : 1 ≤ Real.exp ((primitiveElementConstant_1 d : ℝ) * fueter_polya_constant_1 F) := by linarith [Real.add_one_le_exp ((primitiveElementConstant_1 d : ℝ) * fueter_polya_constant_1 F)]
  have hE : ∀ i, |(f.coeff i : ℝ)| ≤ Real.exp ((primitiveElementConstant_1 d : ℝ) * fueter_polya_constant_1 F) := fun i =>
    (le_max_right _ _).trans ((Real.log_le_iff_le_exp (by positivity)).1 (h_arg_8995 i))
  have pol_110 : (1 : ℝ) ≤ (1 + Real.exp ((primitiveElementConstant_1 d : ℝ) * fueter_polya_constant_1 F)) ^ (d - 1) := one_le_pow₀ (by linarith)
  have hell : ∀ i j a, |(multiplication_matrix_coeff f d i j a : ℝ)| ≤ (1 + Real.exp ((primitiveElementConstant_1 d : ℝ) * fueter_polya_constant_1 F)) ^ (d - 1) := by
    intro i j a
    have hi := i.isLt
    have hj := j.isLt
    have ha := a.isLt
    unfold multiplication_matrix_coeff
    exact (abs_coeff_pow_mod_monic_le hf hd exists_normalized_moment_derivative (by linarith) hE _ _).trans (pow_le_pow_right₀ (by linarith) (by omega))
  have hc := abs_coeff_norm_form_le f d _ (by linarith) hell e
  have hK1 : (1 : ℝ) ≤ ((d.factorial * d ^ d : ℕ) : ℝ) := by
    have : 0 < d.factorial * d ^ d := Nat.mul_pos (Nat.factorial_pos d) (pow_pos (by omega) d)
    exact_mod_cast this
  have h_le_1590 : ((d.factorial * d ^ d : ℕ) : ℝ) ≤ (d : ℝ) ^ (2 * d) := by
    have : d.factorial * d ^ d ≤ d ^ (2 * d) := by
      rw [two_mul, pow_add]
      exact Nat.mul_le_mul_right _ (Nat.factorial_le_pow d)
    exact_mod_cast this
  have h_le_363 : 1 ≤ ((d.factorial * d ^ d : ℕ) : ℝ) * ((1 + Real.exp ((primitiveElementConstant_1 d : ℝ) * fueter_polya_constant_1 F)) ^ (d - 1)) ^ d :=
    one_le_mul_of_one_le_of_one_le hK1 (one_le_pow₀ pol_110)
  have hD1 : (1 : ℝ) ≤ d := by exact_mod_cast exists_normalized_moment_derivative
  have h_loc_23058 : Real.log ((d.factorial * d ^ d : ℕ) : ℝ) ≤ 2 * (d : ℝ) ^ 2 := by
    calc Real.log ((d.factorial * d ^ d : ℕ) : ℝ) ≤ Real.log ((d : ℝ) ^ (2 * d)) :=
          Real.log_le_log (by linarith) h_le_1590
      _ = ((2 * d : ℕ) : ℝ) * Real.log d := Real.log_pow _ _
      _ ≤ ((2 * d : ℕ) : ℝ) * ((d : ℝ) - 1) := by
          gcongr
          exact Real.log_le_sub_one_of_pos (by linarith)
      _ ≤ 2 * (d : ℝ) ^ 2 := by push_cast; nlinarith
  have h_le_1207 : Real.log (1 + Real.exp ((primitiveElementConstant_1 d : ℝ) * fueter_polya_constant_1 F)) ≤ 1 + (primitiveElementConstant_1 d : ℝ) * fueter_polya_constant_1 F := by
    calc Real.log (1 + Real.exp ((primitiveElementConstant_1 d : ℝ) * fueter_polya_constant_1 F))
        ≤ Real.log (2 * Real.exp ((primitiveElementConstant_1 d : ℝ) * fueter_polya_constant_1 F)) := Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 2 + (primitiveElementConstant_1 d : ℝ) * fueter_polya_constant_1 F := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_exp]
      _ ≤ 1 + (primitiveElementConstant_1 d : ℝ) * fueter_polya_constant_1 F := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
          linarith
  have hle_124 : 0 ≤ Real.log (1 + Real.exp ((primitiveElementConstant_1 d : ℝ) * fueter_polya_constant_1 F)) := Real.log_nonneg (by linarith)
  unfold derivation_finset_prod
  calc Real.log (max 1 |((norm_form_polynomial f d).coeff e : ℝ)|)
      ≤ Real.log (((d.factorial * d ^ d : ℕ) : ℝ) * ((1 + Real.exp ((primitiveElementConstant_1 d : ℝ) * fueter_polya_constant_1 F)) ^ (d - 1)) ^ d) :=
        Real.log_le_log (by positivity) (max_le h_le_363 hc)
    _ = Real.log ((d.factorial * d ^ d : ℕ) : ℝ)
        + (d : ℝ) * (((d - 1 : ℕ) : ℝ) * Real.log (1 + Real.exp ((primitiveElementConstant_1 d : ℝ) * fueter_polya_constant_1 F))) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    _ ≤ 2 * (d : ℝ) ^ 2 + (d : ℝ) * (((d : ℝ) - 1) * (1 + 16 * ((d : ℝ) + 1) ^ 3 * fueter_polya_constant_1 F)) := by
        have h_loc_20160 : (primitiveElementConstant_1 d : ℝ) = 16 * ((d : ℝ) + 1) ^ 3 := by unfold primitiveElementConstant_1; push_cast; ring
        rw [Nat.cast_sub exists_normalized_moment_derivative, Nat.cast_one]
        have h_loc_11876 : Real.log (1 + Real.exp ((primitiveElementConstant_1 d : ℝ) * fueter_polya_constant_1 F)) ≤ 1 + 16 * ((d : ℝ) + 1) ^ 3 * fueter_polya_constant_1 F := by
          calc _ ≤ 1 + (primitiveElementConstant_1 d : ℝ) * fueter_polya_constant_1 F := h_le_1207
            _ = _ := by rw [h_loc_20160]
        have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
        gcongr
    _ ≤ (3 * (d : ℝ) ^ 2 + 16 * (d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 3) * fueter_polya_constant_1 F := by
        have h3 : 0 ≤ (d : ℝ) * ((d : ℝ) + 1) ^ 3 * fueter_polya_constant_1 F := by positivity
        have h4 : 0 ≤ (d : ℝ) ^ 2 * (fueter_polya_constant_1 F - 1) := mul_nonneg (sq_nonneg _) (by linarith)
        nlinarith
    _ ≤ (normFormConstant_1 d : ℝ) * fueter_polya_constant_1 F := by
        have h_loc_15899 : (normFormConstant_1 d : ℝ) = 16 * ((d : ℝ) + 2) ^ 5 := by unfold normFormConstant_1; push_cast; ring
        rw [h_loc_15899]
        have exists_mvpolynomial_of_bivariate : 16 * ((d : ℝ) + 2) ^ 5 - (3 * (d : ℝ) ^ 2 + 16 * (d : ℝ) ^ 2 * ((d : ℝ) + 1) ^ 3)
            = 112 * (d : ℝ) ^ 4 + 592 * (d : ℝ) ^ 3 + 1261 * (d : ℝ) ^ 2 + 1280 * (d : ℝ) + 512 := by ring
        have hp0 : 0 ≤ 112 * (d : ℝ) ^ 4 + 592 * (d : ℝ) ^ 3 + 1261 * (d : ℝ) ^ 2 + 1280 * (d : ℝ) + 512 := by
          positivity
        exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)

end NumberFieldCoefficients

open NumberFieldCoefficients in
theorem number_field_norm_form_bound : polynomial_height_condition_8 := by
  intro F _ _ d θ f Δ co hT
  have exists_normalized_moment_derivative : 1 ≤ d := by
    have h0 : 0 < Module.finrank ℚ F := Module.finrank_pos
    rw [hT.rank] at h0
    omega
  refine ⟨norm_form_polynomial f d, total_degree_norm_form_le_1 f d, fun e => norm_form_coeff_height_le F d hT.monic hT.nat_degree_eq_1 exists_normalized_moment_derivative hT.coeff_le_log_bound e, fun m => ?_⟩
  rw [eval_norm_form_eq_det, algebraic_root_basis_bound F d θ hT.monic hT.nat_degree_eq_1 exists_normalized_moment_derivative hT.root hT.rank hT.indep m]

end w_arith
