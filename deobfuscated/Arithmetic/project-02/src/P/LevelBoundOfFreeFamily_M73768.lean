module
public import P.UniformTestBounds_M41613
public import P.EffectiveFormBoundMono_M06258
public import P.AlgOfSizeMono_M98041

@[expose] public section

noncomputable section
namespace w_arith.polynomial_submodule_integrality_condition
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1

namespace plane_point_data

section Size
variable {σ : Type}

theorem bounded_of_X_mul {h : ℕ} (i : σ) {c : MvPolynomial σ ℤ} (hc : Bounded_1 h (X i * c)) :
    Bounded_1 h c :=
  bombieri_lang_height_conjecture_1.bounded_of_coeff_reindex (fun b => b + Finsupp.single i 1) (add_left_injective _)
    (fun b => by rw [mul_comm, coeff_mul_X]) (fun b => by rw [map_add]; exact Nat.le_add_right _ _) hc

theorem polynomial_condition_pow {h : ℕ} (i : σ) :
    ∀ (a : ℕ) {c : MvPolynomial σ ℤ}, Bounded_1 h (X i ^ a * c) → Bounded_1 h c
  | 0, c, hc => by simpa using hc
  | a + 1, c, hc => polynomial_condition_pow i a (bounded_of_X_mul i (by rwa [pow_succ', mul_assoc] at hc))

theorem exponent_ge_of_var_pow_dvd {h a : ℕ} {i : σ} {c : MvPolynomial σ ℤ} (hc0 : c ≠ 0) (hc : Bounded_1 h c)
    (hd : X i ^ a ∣ c) : a ≤ h := by
  obtain ⟨d, rfl⟩ := hd
  have has_matrix_derivative_at_ratio : d ≠ 0 := by rintro rfl; exact hc0 (mul_zero _)
  have := hc.1
  rw [totalDegree_mul_of_isDomain (pow_ne_zero _ (X_ne_zero i)) has_matrix_derivative_at_ratio, totalDegree_X_pow] at this
  omega

theorem exists_factor_lowest_power {h : ℕ} (i : σ) {c : MvPolynomial σ ℤ} (hc0 : c ≠ 0) (hc : Bounded_1 h c) :
    ∃ a c', a ≤ h ∧ c = X i ^ a * c' ∧ Bounded_1 h c' ∧ ¬ X i ∣ c' := by
  classical
  have hex : ∃ a, ¬ X i ^ (a + 1) ∣ c := ⟨h, fun hd => by have := exponent_ge_of_var_pow_dvd hc0 hc hd; omega⟩
  set a := Nat.find hex with ha
  have hdvd : X i ^ a ∣ c := by
    rcases Nat.eq_zero_or_eq_succ_pred a with h0 | h1
    · rw [h0, pow_zero]; exact one_dvd _
    · rw [h1]; exact not_not.mp (Nat.find_min hex (by omega))
  obtain ⟨c', hc'⟩ := hdvd
  refine ⟨a, c', exponent_ge_of_var_pow_dvd hc0 hc ⟨c', hc'⟩, hc', polynomial_condition_pow i a (hc' ▸ hc), ?_⟩
  rintro ⟨e, rfl⟩
  exact Nat.find_spec hex ⟨e, by rw [pow_succ, mul_assoc]; exact hc'⟩

end Size

section Field
variable {K : Type} [Field K] {n : ℕ}

theorem aeval_mem_of_integral_coeffs {S : Subring K} {z : Fin n → K} (hz : ∀ j, z j ∈ S) (c : MvPolynomial (Fin n) ℤ) :
    aeval z c ∈ S := by
  induction c using MvPolynomial.induction_on with
  | C m => simpa using S.intCast_mem m
  | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
  | mul_X p j hp => rw [map_mul, aeval_X]; exact S.mul_mem hp (hz j)

theorem level_bound_of_free_family [CharZero K] {h : ℕ} {z : Fin n → K} (i : Fin n) {a : K}
    (hz : AlgebraicIndependent ℚ z) (ha : Alg_102 h z a) :
    ∃ p : Polynomial (MvPolynomial (Fin n) ℤ), (p.map (aeval z).toRingHom).eval a = 0 ∧
      (∀ l, Bounded_1 h (p.coeff l)) ∧ ∃ l, ¬ X i ∣ p.coeff l := by
  classical
  obtain ⟨H, h_ne_zero_173, h_loc_24104, h_analytic_40⟩ := ha
  set q := optionEquivLeft ℤ (Fin n) H with hq
  have hqb := (bombieri_lang_height_conjecture_1.height_bound_option_equiv_left_1 h_loc_24104).2
  have tan_101 : q ≠ 0 := by
    rw [hq]; exact fun h0 => h_ne_zero_173 ((optionEquivLeft ℤ (Fin n)).injective (h0.trans (map_zero _).symm))
  obtain ⟨l₀, hl₀⟩ : ∃ l, q.coeff l ≠ 0 := by
    by_contra szp_100; push_neg at szp_100; exact tan_101 (Polynomial.ext fun l => by simp [szp_100 l])
  have hex : ∃ a, ¬ ∀ l, X i ^ (a + 1) ∣ q.coeff l :=
    ⟨h, fun hd => by have := exponent_ge_of_var_pow_dvd hl₀ (hqb l₀) (hd l₀); omega⟩
  set e := Nat.find hex with he
  have hdvd : ∀ l, X i ^ e ∣ q.coeff l := by
    rcases Nat.eq_zero_or_eq_succ_pred e with h0 | h1
    · intro l; rw [h0, pow_zero]; exact one_dvd _
    · rw [h1]; exact not_not.mp (Nat.find_min hex (by omega))
  obtain ⟨p, hp⟩ := (Polynomial.C_dvd_iff_dvd_coeff _ _).2 hdvd
  have hcoeff : ∀ l, q.coeff l = X i ^ e * p.coeff l := fun l => by
    rw [hp, Polynomial.coeff_C_mul]
  refine ⟨p, ?_, fun l => polynomial_condition_pow i e ((hcoeff l) ▸ hqb l), ?_⟩
  · have h1 := w_arith.V.EffectiveHeightBounds.Moc_101.number_field_polynomial_log_estimate.eval_map_option_equiv_left_eq_aeval z a H
    rw [h_analytic_40, ← hq, hp, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C] at h1
    refine (mul_eq_zero.mp h1).resolve_left ?_
    simpa using pow_ne_zero e (hz.ne_zero i)
  · obtain ⟨l, hl⟩ := not_forall.mp (Nat.find_spec hex)
    refine ⟨l, fun ⟨d, hd⟩ => hl ⟨d, ?_⟩⟩
    rw [pow_succ, mul_assoc, ← hd]; exact hcoeff l

end Field

end plane_point_data

end w_arith.polynomial_submodule_integrality_condition
