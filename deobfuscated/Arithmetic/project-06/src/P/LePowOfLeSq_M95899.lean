module
public import P.UniformTestBounds_M41613

@[expose] public section

noncomputable section
namespace w_arith.polynomial_submodule_integrality_condition
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.V.SchemeSetting_1 w_arith.MonotoneChainCompleteness

namespace integrality_of_nonzero_coordinate_1

theorem exists_integer_of_rational_size {σ : Type*} (P : MvPolynomial σ ℚ) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ P' : MvPolynomial σ ℤ, map (algebraMap ℤ ℚ) P' = C (d : ℚ) * P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.den, by exact_mod_cast a.den_nz, C a.num, ?_⟩
    rw [map_C, ← C_mul]
    congr 1
    rw [mul_comm]
    push_cast
    exact (Rat.mul_den_eq_num a).symm
  | add P Q hP hQ =>
    obtain ⟨d₁, h₁, P₁, e₁⟩ := hP
    obtain ⟨d₂, h₂, Q₁, e₂⟩ := hQ
    refine ⟨d₁ * d₂, mul_ne_zero h₁ h₂, C d₂ * P₁ + C d₁ * Q₁, ?_⟩
    simp only [map_add, map_mul, map_C, e₁, e₂, Int.cast_mul, C_mul]
    simp only [algebraMap_int_eq, eq_intCast]
    ring
  | mul_X P j hP =>
    obtain ⟨d, hd, P₁, e₁⟩ := hP
    exact ⟨d, hd, P₁ * X j, by rw [map_mul, map_X, e₁, mul_assoc]⟩

theorem le_pow_of_le_sq (s : ℕ) : s ≤ 2 ^ s := by
  induction s with
  | zero => simp
  | succ k ih =>
    have : 0 < 2 ^ k := by positivity
    rw [pow_succ]
    omega

theorem exists_bounded_coordinate_polynomial {σ : Type} (c : MvPolynomial σ ℤ) : ∃ h, Bounded_1 h c :=
  ⟨c.totalDegree + ∑ a ∈ c.support, (c.coeff a).natAbs, Nat.le_add_right _ _,
    (le_pow_of_le_sq _).trans (Nat.pow_le_pow_right two_pos (Nat.le_add_left _ _))⟩

variable {K : Type} [Field K] [CharZero K]

theorem valuation_rat_cast {O : ValuationSubring K} (hQ : ∀ q : ℚ, (q : K) ∈ O) {q : ℚ} (hq : q ≠ 0) :
    O.valuation (q : K) = 1 := by
  have hq' : (q : K) ≠ 0 := Rat.cast_ne_zero.mpr hq
  refine (O.valuation_eq_one_iff ⟨q, hQ q⟩).mp (isUnit_iff_exists_inv.mpr ⟨⟨((q⁻¹ : ℚ) : K), hQ _⟩, ?_⟩)
  ext
  simp [hq']

theorem not_dvd_rename {σ τ : Type*} [DecidableEq τ] {f : σ → τ} {i : τ} (hf : ∀ j, f j ≠ i)
    {P : MvPolynomial σ ℤ} (hP : rename f P ≠ 0) : ¬ X i ∣ rename f P := by
  rintro ⟨r, hr⟩
  let φ : MvPolynomial τ ℤ →ₐ[ℤ] MvPolynomial τ ℤ := aeval fun j ↦ if j = i then 0 else X j
  have h1 : φ (rename f P) = rename f P := by
    rw [aeval_rename]
    have : ((fun j ↦ if j = i then 0 else X j) ∘ f : σ → MvPolynomial τ ℤ) = X ∘ f :=
      funext fun j ↦ if_neg (hf j)
    rw [this]
    conv_rhs => rw [← aeval_X_left_apply (rename f P), aeval_rename]
  have h2 : φ (rename f P) = 0 := by
    rw [hr, map_mul]
    simp [φ]
  exact hP (h1.symm.trans h2)

end integrality_of_nonzero_coordinate_1

open integrality_of_nonzero_coordinate_1 in
theorem integrality_of_nonzero_coordinate : integrality_of_nonzero_coordinate_1 := by
  intro K _ _ O n z i h_loc_8439 hO
  obtain ⟨⟨hQ, h_mem_1253⟩, hlt, -⟩ := hO 0
  refine ⟨fun a ↦ ?_, fun htop ↦ ?_, ?_⟩
  · rw [eq_ratCast]
    exact hQ a
  · have hu : IsUnit (⟨z i, h_mem_1253 i⟩ : O) := by
      refine isUnit_iff_exists_inv.mpr ⟨⟨(z i)⁻¹, htop ▸ ValuationSubring.mem_top _⟩, ?_⟩
      ext
      exact mul_inv_cancel₀ h_loc_8439
    exact (ne_of_lt hlt) ((O.valuation_eq_one_iff _).mp hu)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne'
  let f : Fin (m + 1 - 1) → Fin (m + 1) := fun j ↦ i.succAbove (Fin.cast (Nat.add_sub_cancel m 1) j)
  have hf : Function.Injective f := (Fin.succAbove_right_injective).comp (Fin.cast_injective _)
  refine ⟨z ∘ f, fun j ↦ h_mem_1253 (f j), fun P hP ↦ ?_⟩
  obtain ⟨d, hd, P', hP'⟩ := exists_integer_of_rational_size P
  have h_ne_zero_1206 : P' ≠ 0 := by
    rintro rfl
    rw [map_zero] at hP'
    exact mul_ne_zero (by rw [Ne, C_eq_zero]; exact_mod_cast hd) hP hP'.symm
  have hc0 : rename f P' ≠ 0 := (map_ne_zero_iff _ (rename_injective f hf)).mpr h_ne_zero_1206
  obtain ⟨h, hb⟩ := exists_bounded_coordinate_polynomial (rename f P')
  have wed_100 := (hO h).2.2 (rename f P') hb (not_dvd_rename (fun j ↦ Fin.succAbove_ne i _) hc0)
  have key : aeval z (rename f P') = ((d : ℚ) : K) * aeval (z ∘ f) P := by
    rw [aeval_rename, ← aeval_map_algebraMap ℚ (z ∘ f) P', hP', map_mul, aeval_C, eq_ratCast]
  rw [key, map_mul, valuation_rat_cast hQ (Int.cast_ne_zero.mpr hd), one_mul] at wed_100
  exact wed_100

end w_arith.polynomial_submodule_integrality_condition
