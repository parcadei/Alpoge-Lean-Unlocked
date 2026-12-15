module
public import Mathlib

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.evaluation_condition_of_lift

open Matrix MvPolynomial

variable {R ι κ : Type} [CommRing R] [Fintype ι] [DecidableEq ι]

theorem det_sum_columns [Fintype κ] (m : ι → κ → R) (f : ι → ι → κ → R) :
    (Matrix.of fun s t => ∑ p, m t p * f s t p).det =
      ∑ q : ι → κ, (∏ t, m t (q t)) * (Matrix.of fun s t => f s t (q t)).det := by
  rw [← Matrix.det_transpose]
  have h₁ : (Matrix.of fun s t => ∑ p, m t p * f s t p)ᵀ = fun t => ∑ p, m t p • fun s => f s t p := by
    ext t s; simp [Matrix.transpose_apply, Finset.sum_apply, smul_eq_mul]
  rw [h₁]
  have h₂ := (Matrix.detRowAlternating (n := ι) (R := R)).toMultilinearMap.map_sum
    (fun t p => m t p • fun s => f s t p)
  simp only [AlternatingMap.coe_multilinearMap] at h₂
  change Matrix.detRowAlternating _ = _
  rw [h₂]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h₃ := (Matrix.detRowAlternating (n := ι) (R := R)).toMultilinearMap.map_smul_univ
    (fun t => m t (q t)) (fun t s => f s t (q t))
  simp only [AlternatingMap.coe_multilinearMap] at h₃
  rw [h₃, smul_eq_mul, ← Matrix.det_transpose (Matrix.of fun s t => f s t (q t))]
  rfl

theorem det_linear_combination_column [Fintype κ] (t' : ι) (a : κ → R) (M : κ → Matrix ι ι R) (M₀ : Matrix ι ι R)
    (hoff : ∀ i s t, t ≠ t' → M i s t = M₀ s t) (hon : ∀ s, M₀ s t' = ∑ i, a i * M i s t') :
    M₀.det = ∑ i, a i * (M i).det := by
  have hT : ∀ i, (M i)ᵀ = Function.update M₀ᵀ t' ((M i)ᵀ t') := by
    intro i
    refine (Function.update_eq_iff.mpr ⟨rfl, fun t ht => ?_⟩).symm
    ext s; simp [Matrix.transpose_apply, hoff i s t ht]
  have h₀ : M₀ᵀ = Function.update M₀ᵀ t' (∑ i, a i • (M i)ᵀ t') := by
    refine (Function.update_eq_iff.mpr ⟨?_, fun t _ => rfl⟩).symm
    ext s; simp [Matrix.transpose_apply, hon, Finset.sum_apply, smul_eq_mul]
  rw [← Matrix.det_transpose, h₀]
  simp_rw [← Matrix.det_transpose (M _)]
  conv_rhs => arg 2; ext i; rw [hT i]
  change Matrix.detRowAlternating _ = ∑ i, a i * Matrix.detRowAlternating _
  have hf : ∀ x, Matrix.detRowAlternating (Function.update M₀ᵀ t' x) =
      (Matrix.detRowAlternating (n := ι) (R := R)).toMultilinearMap.toLinearMap M₀ᵀ t' x := fun x => rfl
  simp only [hf, map_sum, map_smul, smul_eq_mul]

theorem det_homogeneous_of_rows {σ : Type} (M : Matrix ι ι (MvPolynomial σ R)) (d : ι → ℕ)
    (h : ∀ s t, (M s t).IsHomogeneous (d t)) : M.det.IsHomogeneous (∑ t, d t) := by
  classical
  rw [Matrix.det_apply]
  refine IsHomogeneous.sum _ _ _ fun π _ => ?_
  have hp : (∏ t, M (π t) t).IsHomogeneous (∑ t, d t) := IsHomogeneous.prod _ _ _ fun t _ => h _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs <;> rw [hs]
  · simpa using hp
  · simpa [Units.neg_smul] using hp.neg

def ternary_polynomial_condition {σ τ : Type} (d : ℕ) (P : MvPolynomial σ (MvPolynomial τ ℤ)) : Prop :=
  ∀ m, (P.coeff m).IsHomogeneous d

namespace ternary_polynomial_condition

variable {σ τ : Type}

theorem exists_bounded_local_ideal_expansion (d : ℕ) : ternary_polynomial_condition d (0 : MvPolynomial σ (MvPolynomial τ ℤ)) :=
  fun m => by simpa using isHomogeneous_zero τ ℤ d

theorem tendsto_of_flat_valuation_transfer : ternary_polynomial_condition 0 (1 : MvPolynomial σ (MvPolynomial τ ℤ)) := fun m => by
  classical
  rw [coeff_one]; split_ifs
  · exact isHomogeneous_one τ ℤ
  · exact isHomogeneous_zero τ ℤ 0

theorem X (v : σ) : ternary_polynomial_condition 0 (MvPolynomial.X v : MvPolynomial σ (MvPolynomial τ ℤ)) := fun m => by
  classical
  rw [coeff_X']; split_ifs
  · exact isHomogeneous_one τ ℤ
  · exact isHomogeneous_zero τ ℤ 0

theorem C {d : ℕ} {r : MvPolynomial τ ℤ} (hr : r.IsHomogeneous d) :
    ternary_polynomial_condition d (MvPolynomial.C r : MvPolynomial σ (MvPolynomial τ ℤ)) := fun m => by
  classical
  rw [coeff_C]; split_ifs
  · exact hr
  · exact isHomogeneous_zero τ ℤ d

theorem exi_106 {d : ℕ} {P : MvPolynomial σ (MvPolynomial τ ℤ)} (hP : ternary_polynomial_condition d P) :
    ternary_polynomial_condition d (-P) := fun m => by
  rw [MvPolynomial.coeff_neg]; exact (hP m).neg

theorem pol_100 {κ : Type} (s : Finset κ) {d : ℕ} (P : κ → MvPolynomial σ (MvPolynomial τ ℤ))
    (h : ∀ i ∈ s, ternary_polynomial_condition d (P i)) : ternary_polynomial_condition d (∑ i ∈ s, P i) := fun m => by
  rw [MvPolynomial.coeff_sum]; exact IsHomogeneous.sum _ _ _ fun i hi => h i hi m

theorem mul {a b : ℕ} {P Q : MvPolynomial σ (MvPolynomial τ ℤ)} (hP : ternary_polynomial_condition a P)
    (hQ : ternary_polynomial_condition b Q) : ternary_polynomial_condition (a + b) (P * Q) := fun m => by
  classical
  rw [MvPolynomial.coeff_mul]; exact IsHomogeneous.sum _ _ _ fun x _ => (hP _).mul (hQ _)

theorem witt_filtration_finset_prod {κ : Type} [DecidableEq κ] (s : Finset κ) (d : κ → ℕ) (P : κ → MvPolynomial σ (MvPolynomial τ ℤ))
    (h : ∀ i ∈ s, ternary_polynomial_condition (d i) (P i)) : ternary_polynomial_condition (∑ i ∈ s, d i) (∏ i ∈ s, P i) := by
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_of_flat_valuation_transfer
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem det (M : Matrix ι ι (MvPolynomial σ (MvPolynomial τ ℤ))) (h : ∀ s t, ternary_polynomial_condition 1 (M s t)) :
    ternary_polynomial_condition (Fintype.card ι) M.det := by
  classical
  rw [Matrix.det_apply]
  refine pol_100 _ _ fun π _ => ?_
  have hp : ternary_polynomial_condition (∑ _t : ι, 1) (∏ t, M (π t) t) := witt_filtration_finset_prod _ _ _ fun t _ => h _ _
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hp
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs <;> rw [hs]
  · simpa using hp
  · simpa [Units.neg_smul] using hp.exi_106

end ternary_polynomial_condition

theorem eq_zero_of_dot_product_span {F E : Type} [Field F] {g : ℕ} (H : E → Fin g → F)
    (hH : Submodule.span F (Set.range H) = ⊤) (v : Fin g → F) (h : ∀ e, v ⬝ᵥ H e = 0) : v = 0 := by
  have hle : Submodule.span F (Set.range H) ≤ LinearMap.ker (dotProductBilin F F v) := by
    rw [Submodule.span_le]; rintro _ ⟨e, rfl⟩; simpa using h e
  rw [hH] at hle
  funext i
  have := hle (Submodule.mem_top : Pi.single i 1 ∈ ⊤)
  simpa using this

end w_arith.AbelianHeights_1.GradedOperatorExpansion.evaluation_condition_of_lift
