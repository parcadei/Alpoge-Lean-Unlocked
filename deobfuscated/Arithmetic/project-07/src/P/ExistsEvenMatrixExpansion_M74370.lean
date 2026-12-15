module
public import P.ComputableIte_M12132

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private lemma sum_add_char_pair (a b : ZMod p) :
    ∑ u : Fin 2 → ZMod p, ZMod.stdAddChar (u 1 * a + u 0 * b) =
      if a = 0 ∧ b = 0 then ((p : ℂ) ^ 2) else 0 := by
  rw [← Equiv.sum_comp (finTwoArrowEquiv (ZMod p)).symm, Fintype.sum_prod_type]
  simp only [finTwoArrowEquiv_symm_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
    AddChar.map_add_eq_mul]
  have hψ := ZMod.isPrimitive_stdAddChar p
  have key : ∀ x : ZMod p, ∑ y : ZMod p, ZMod.stdAddChar (y * a) * ZMod.stdAddChar (x * b) =
      (∑ y : ZMod p, ZMod.stdAddChar (y * a)) * ZMod.stdAddChar (x * b) := fun x => by
    rw [Finset.sum_mul]
  simp only [key, ← Finset.mul_sum, AddChar.sum_mulShift _ hψ, ZMod.card]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb, sq]

private lemma matrix_fourier_involutive (φ : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : matrix_fourier_transform (matrix_fourier_transform φ) X = φ X := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  unfold matrix_fourier_transform
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.empty_val']
  simp only [Finset.mul_sum, Finset.sum_mul]
  have exists_square_parameter_configuration : ∀ w u : Fin 2 → ZMod p, (p : ℂ)⁻¹ * ((p : ℂ)⁻¹ *
      (φ !![X 0 0, w 0; X 1 0, w 1] * ZMod.stdAddChar (w 0 * u 1 - w 1 * u 0)) *
        ZMod.stdAddChar (u 0 * X 1 1 - u 1 * X 0 1)) =
      ((p : ℂ) ^ 2)⁻¹ * φ !![X 0 0, w 0; X 1 0, w 1] *
        ZMod.stdAddChar (u 1 * (w 0 - X 0 1) + u 0 * (X 1 1 - w 1)) := by
    intro w u
    rw [show u 1 * (w 0 - X 0 1) + u 0 * (X 1 1 - w 1) =
      (w 0 * u 1 - w 1 * u 0) + (u 0 * X 1 1 - u 1 * X 0 1) by ring, AddChar.map_add_eq_mul]
    ring
  simp only [exists_square_parameter_configuration]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_add_char_pair]
  rw [Fintype.sum_eq_single ![X 0 1, X 1 1]]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, and_self, ite_true]
    rw [← Matrix.eta_fin_two X]
    field_simp
  · intro w hw
    have hc : ¬(w 0 - X 0 1 = 0 ∧ X 1 1 - w 1 = 0) := by
      rintro ⟨h1, h2⟩
      refine hw (funext fun i => ?_)
      fin_cases i
      · simpa using sub_eq_zero.1 h1
      · simpa using (sub_eq_zero.1 h2).symm
    simp [hc]

private lemma matrix_fourier_neg {φ : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hφ : ∀ X, φ (-X) = φ X)
    (Y : Matrix (Fin 2) (Fin 2) (ZMod p)) : matrix_fourier_transform φ (-Y) = matrix_fourier_transform φ Y := by
  unfold matrix_fourier_transform
  congr 1
  rw [← Equiv.sum_comp (Equiv.neg (Fin 2 → ZMod p))]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hm : !![(-Y) 0 0, (-u) 0; (-Y) 1 0, (-u) 1] = -!![Y 0 0, u 0; Y 1 0, u 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  simp only [Equiv.neg_apply]
  rw [hm, hφ]
  congr 2
  simp only [Pi.neg_apply, Matrix.neg_apply]
  ring

private lemma matrix_fourier_transform_sum_smul {ι : Type*} [Fintype ι] (c : ι → ℂ)
    (φ : ι → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrix_fourier_transform (fun Y => ∑ i, c i * φ i Y) X = ∑ i, c i * matrix_fourier_transform (φ i) X := by
  simp only [matrix_fourier_transform, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ => ?_
  ring

omit [Fact p.Prime] in
private lemma torsion_value_eq_of_coord_eq (blo_104 : modular_value_eq_discriminant) {τ₁ : ℍ} (h0 : modular_discriminant τ₁ ≠ 0)
    (h1 : modular_discriminant τ₁ ≠ 1728) {a b : Fin 2 → ZMod p} (hab : modular_torsion_coordinate 0 p a τ₁ = modular_torsion_coordinate 0 p b τ₁) :
    modular_torsion_value p a τ₁ = modular_torsion_value p b τ₁ := by
  have hj := blo_104 τ₁
  have hΔ : upper_half_plane_value τ₁ ≠ 0 := by
    intro hd
    rw [modular_value_1, hd, div_zero] at hj
    exact h0 hj.symm
  have h4 : upper_half_plane_function τ₁ ≠ 0 := by
    intro hc
    rw [modular_value_1, hc, zero_pow three_ne_zero, zero_div] at hj
    exact h0 hj.symm
  have abv_100 : upper_half_plane_function_1 τ₁ ≠ 0 := by
    intro hc
    have h_loc_24111 : upper_half_plane_function τ₁ ^ 3 ≠ 0 := pow_ne_zero _ h4
    have : modular_value_1 τ₁ = 1728 := by
      rw [modular_value_1, upper_half_plane_value, hc, zero_pow two_ne_zero, sub_zero]
      field_simp
    exact h1 (hj ▸ this)
  simp only [modular_torsion_coordinate] at hab
  rw [div_left_inj' hΔ] at hab
  exact mul_left_cancel₀ (mul_ne_zero h4 abv_100) hab

private lemma torsion_coordinate_adjugate_transform (hS : torsion_separation_and_pair_fourier_expansions) (blo_104 : modular_value_eq_discriminant) {τ₁ : ℍ}
    (h0 : modular_discriminant τ₁ ≠ 0) (h1 : modular_discriminant τ₁ ≠ 1728) (h : GL (Fin 2) (ZMod p))
    (hh : ∀ u : Fin 2 → ZMod p, u ≠ 0 →
      modular_torsion_coordinate 0 p ((h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate *ᵥ u) τ₁ = modular_torsion_coordinate 0 p u τ₁) :
    (h : Matrix (Fin 2) (Fin 2) (ZMod p)) = 1 ∨ (h : Matrix (Fin 2) (Fin 2) (ZMod p)) = -1 := by
  have pm : ∀ u : Fin 2 → ZMod p, u ≠ 0 →
      (h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate *ᵥ u = u ∨
        (h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate *ᵥ u = -u := by
    intro u hu
    by_contra eva_108
    rw [not_or] at eva_108
    exact (hS p _ u (adjugate_mul_vec_ne_zero_1 h hu) hu eva_108.1 eva_108.2).1 τ₁
      (torsion_value_eq_of_coord_eq blo_104 h0 h1 (hh u hu))
  set M := (h : Matrix (Fin 2) (Fin 2) (ZMod p)) with hM
  have e1 := pm ![1, 0] (by intro h; simpa using congrFun h 0)
  have e2 := pm ![0, 1] (by intro h; simpa using congrFun h 1)
  have spe_100 := pm ![1, 1] (by intro h; simpa using congrFun h 0)
  have hlo_156 : M 1 0 = 0 := by
    rcases e1 with e | e <;> simpa [Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] using congrFun e 1
  have hei_103 : M 0 1 = 0 := by
    rcases e2 with e | e <;> simpa [Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] using congrFun e 0
  rcases spe_100 with e | e
  · have a := congrFun e 0
    have b := congrFun e 1
    simp [Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hlo_156, hei_103] at a b
    left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, b, hlo_156, hei_103]
  · have a := congrFun e 0
    have b := congrFun e 1
    simp [Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hlo_156, hei_103] at a b
    right
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, b, hlo_156, hei_103]

private lemma exists_indicator_polynomial {σ ι : Type*} [Fintype ι] [DecidableEq (σ → ℂ)]
    (P : ι → σ → ℂ) (i₀ : ι) :
    ∃ g : MvPolynomial σ ℂ, ∀ i, MvPolynomial.eval (P i) g = if P i = P i₀ then 1 else 0 := by
  let s : ∀ i, P i ≠ P i₀ → σ := fun i hi => Classical.choose (Function.ne_iff.1 hi)
  have hs : ∀ i (hi : P i ≠ P i₀), P i (s i hi) ≠ P i₀ (s i hi) := fun i hi =>
    Classical.choose_spec (Function.ne_iff.1 hi)
  refine ⟨∏ i, if hi : P i = P i₀ then 1 else
    MvPolynomial.C (P i₀ (s i hi) - P i (s i hi))⁻¹ *
      (MvPolynomial.X (s i hi) - MvPolynomial.C (P i (s i hi))), fun j => ?_⟩
  rw [map_prod]
  split_ifs with hj
  · refine Finset.prod_eq_one fun i _ => ?_
    split_ifs with hi
    · simp
    · have : P i₀ (s i hi) - P i (s i hi) ≠ 0 := sub_ne_zero.2 (hs i hi).symm
      simp [hj, this]
  · refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp [hj]

private lemma torsion_polynomial_matrix_action (g : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℂ)
    (Y₀ Y : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ : ℍ)
    (P : GL (Fin 2) (ZMod p) → Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0} → ℂ)
    (hP : P = fun (h : GL (Fin 2) (ZMod p)) (exists_uniform_adjoint_residual_bound : Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) =>
      modular_torsion_coordinate exists_uniform_adjoint_residual_bound.1 p ((h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate *ᵥ exists_uniform_adjoint_residual_bound.2.1) τ) :
    ∑ m ∈ g.support, g.coeff m * modular_polynomial_eval (MvPolynomial.monomial m 1) Y₀ 0 Y τ =
      ∑ h : GL (Fin 2) (ZMod p), if Y = Y₀ * (h : Matrix (Fin 2) (Fin 2) (ZMod p)) then
        MvPolynomial.eval (P h) g else 0 := by
  subst hP
  unfold modular_polynomial_eval
  simp only [zero_mul, AddChar.map_zero_eq_one, one_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  split_ifs
  · conv_rhs => rw [MvPolynomial.as_sum g]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [MvPolynomial.aeval_monomial, MvPolynomial.eval_monomial]
  · simp

theorem exists_even_matrix_expansion (hW : modular_torsion_coordinate_invariance) (hE : torsion_coordinate_fourier_expansion) (hG : torsion_fourier_coeff_galois_action) (hS : torsion_separation_and_pair_fourier_expansions) (blo_104 : modular_value_eq_discriminant)
    {τ₁ : ℍ} (h0 : modular_discriminant τ₁ ≠ 0) (h1 : modular_discriminant τ₁ ≠ 1728) (v : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (wed_100 : ∀ X, v (-X) = v X) :
    ∃ (n : ℕ) (F : Fin n → Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ) (a : Fin n → ℂ), (∀ i, modular_family_condition_3 (F i)) ∧
      ∀ X, ∑ i, a i * F i X τ₁ = v X := by
  classical
  obtain ⟨P, hP⟩ : ∃ P : GL (Fin 2) (ZMod p) → Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0} → ℂ,
      P = fun (h : GL (Fin 2) (ZMod p)) (exists_uniform_adjoint_residual_bound : Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) =>
        modular_torsion_coordinate exists_uniform_adjoint_residual_bound.1 p ((h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate *ᵥ exists_uniform_adjoint_residual_bound.2.1) τ₁ :=
    ⟨_, rfl⟩
  obtain ⟨g, hg⟩ := exists_indicator_polynomial P 1
  have hsep : ∀ h, P h = P 1 →
      (h : Matrix (Fin 2) (Fin 2) (ZMod p)) = 1 ∨ (h : Matrix (Fin 2) (Fin 2) (ZMod p)) = -1 := by
    intro h hh
    refine torsion_coordinate_adjugate_transform hS blo_104 h0 h1 h fun u hu => ?_
    have := congrFun hh (0, ⟨u, hu⟩)
    simp only [hP, Units.val_one, Matrix.adjugate_one, Matrix.one_mulVec] at this
    exact this
  obtain ⟨w, hw⟩ : ∃ w, w = matrix_fourier_transform v := ⟨_, rfl⟩
  have hwe : ∀ Y, w (-Y) = w Y := hw ▸ matrix_fourier_neg wed_100
  set N : ℂ := ((Finset.univ.filter fun h => P h = P 1).card : ℂ) with hN
  have lie_103 : N ≠ 0 := by
    rw [hN, Nat.cast_ne_zero]
    exact Finset.card_ne_zero.2 ⟨1, by simp⟩
  have key : ∀ Y, ∑ Y₀, w Y₀ / N * ∑ m ∈ g.support,
      g.coeff m * modular_polynomial_eval (MvPolynomial.monomial m 1) Y₀ 0 Y τ₁ = w Y := by
    intro Y
    simp only [torsion_polynomial_matrix_action g _ Y τ₁ P hP, hg, Finset.mul_sum]
    rw [Finset.sum_comm]
    have inner : ∀ h : GL (Fin 2) (ZMod p), ∑ Y₀, w Y₀ / N *
        (if Y = Y₀ * (h : Matrix (Fin 2) (Fin 2) (ZMod p)) then (if P h = P 1 then (1 : ℂ) else 0)
          else 0) = if P h = P 1 then w Y / N else 0 := by
      intro h
      by_cases hh : P h = P 1
      · simp only [hh, ite_true]
        rcases hsep h hh with e | e
        · simp [e]
        · have : ∀ Y₀ : Matrix (Fin 2) (Fin 2) (ZMod p), (Y = Y₀ * -1) ↔ (Y₀ = -Y) := fun Y₀ => by
            rw [mul_neg_one]; exact ⟨fun h => by rw [h, neg_neg], fun h => by rw [h, neg_neg]⟩
          simp only [e, this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
            ite_true, hwe]
      · simp [hh]
    simp only [inner]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← hN]
    field_simp
  let ι := Matrix (Fin 2) (Fin 2) (ZMod p) × g.support
  let F' : ι → Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ := fun i =>
    modular_polynomial_value (MvPolynomial.monomial i.2.1 1) i.1 0
  let a' : ι → ℂ := fun i => w i.1 / N * g.coeff i.2.1
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, F' ∘ e.symm, a' ∘ e.symm, fun i =>
    modular_family_polynomial_value hW hE hG _ _ _, fun X => ?_⟩
  rw [show ∑ i, (a' ∘ e.symm) i * (F' ∘ e.symm) i X τ₁ = ∑ i, a' i * F' i X τ₁ from
    Equiv.sum_comp e.symm (fun i => a' i * F' i X τ₁)]
  have hF : ∀ i, F' i X τ₁ = matrix_fourier_transform (fun Y =>
      modular_polynomial_eval (MvPolynomial.monomial i.2.1 1) i.1 0 Y τ₁) X := fun i => rfl
  simp only [hF]
  rw [← matrix_fourier_transform_sum_smul, ← matrix_fourier_involutive v X, ← hw]
  congr 1
  funext Y
  rw [← key Y, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun Y₀ _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_coe_sort g.support]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [a']
  ring

end Corollaries_1
