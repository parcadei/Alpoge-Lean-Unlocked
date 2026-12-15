import P.AbelianUniformizationData_M61882
import P.FactorialSmulAlternatingExpansion_M34288
import P.HomogeneousRelationOfDenseMultiples_M04686
import P.ApproximateTranslationWeightBound_M48846

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix MvPolynomial

variable {L κ β : Type} [Field L] [NumberField L] (K : Type) [Field K] [NumberField K] [Algebra K L] {g : ℕ}

noncomputable def galois_product_coefficient_1 (δ : κ → L) (p : β → L) (v : κ × ((L ≃ₐ[K] L) → β)) : K :=
  Algebra.trace K L (δ v.1 * ∏ s : L ≃ₐ[K] L, s (p (v.2 s)))

structure ConjugateFrameSections (L : Type) [Field L] [Algebra K L] (Ω : Matrix (Fin g) (Fin g) ℂ) (M N : ℕ) where
  form : (L ≃ₐ[K] L) → FiniteRelationWitnesses (Fin g) N → V (Fin g) → ℂ
  isSection : ∀ s b, Wei_100 M Ω (N ^ 2) (form s b)
  gram_form_ones_eq_zero : ∀ b a, form 1 b a = exi_109 N Ω ((N : ℝ) • a) b

variable {K} in
noncomputable def ConjugateFrameSections.trace {Ω : Matrix (Fin g) (Fin g) ℂ} {M N : ℕ} (D : ConjugateFrameSections K L Ω M N)
    (i : L →+* ℂ) (δ : κ → L) (v : κ × ((L ≃ₐ[K] L) → FiniteRelationWitnesses (Fin g) N)) (a : V (Fin g)) : ℂ :=
  ∑ u : L ≃ₐ[K] L, i (u (δ v.1)) * ∏ s, D.form (u * s) (v.2 s) a

structure PeriodFormData (L : Type) [Field L] [Algebra K L] (g k N m : ℕ) where
  Ω : Matrix (Fin g) (Fin g) ℂ
  a : V (Fin g)
  i : L →+* ℂ
  form : Fin m → V (Fin g) → ℂ
  z : ℕ → Fin m → K
  matrix : Matrix (FiniteRelationWitnesses (Fin g) N) (Fin m) L
  factor : ℂ
  exi_130 : Adj_101 Ω
  ne_zero : k ≠ 0
  isSection : ∀ l, Wei_100 (2 * k) Ω (N ^ 2) (form l)
  torsion_subgroup_reduction : ∀ j, is_etale_polynomial_presentation (i.comp (algebraMap K L)) (z j) (form · (j • a))
  affine_combination_derivation : ∀ x b, exi_109 N Ω ((N : ℝ) • x) b = factor * ∑ l, i (matrix b l) * form l x
  dense : ∀ (Q : MvPolynomial (Fin m) ℂ) n, Q.IsHomogeneous n → (∀ j : ℕ, eval (form · (j • a)) Q = 0) →
    ∀ x, eval (form · x) Q = 0

def polynomial_complexity_bound_10 (g k N d : ℕ) : ℕ := (((4 * N ^ 2 * k) ^ (2 * g)).factorial * d * 16).factorial

def elimination_height_bound (g N d H : ℕ) : ℕ :=
  let B := 3 ^ (H + d)
  polynomial_order_bound g N (1 + ((integer_tuple_list ((B * B) ^ B * 2 ^ B * B ^ B) (B + 1)).map List.length).sum)

end NumberFieldEmbeddings_1
