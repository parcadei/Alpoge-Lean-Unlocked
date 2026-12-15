import P.ComputableSub_M27943

noncomputable section

namespace ExplicitBounds_1.Curves_1.NumberFieldPolynomials

open NumberField Polynomial

section
variable {F : Type} [Field F]

structure MonicWeightedHomogeneous (a N : ℕ) (G : (MvPolynomial (Fin 2) F)[X]) : Prop where
  monic : G.Monic
  deg : G.natDegree = N
  hom : ∀ i ≤ N, (G.coeff i).IsHomogeneous (a * (N - i))

noncomputable def bivariate_resultant (G H : (MvPolynomial (Fin 2) F)[X]) : MvPolynomial (Fin 2) F :=
  Algebra.norm (MvPolynomial (Fin 2) F) (AdjoinRoot.mk G H)

noncomputable def coeffwise_partial_derivative (i : Fin 2) (G : (MvPolynomial (Fin 2) F)[X]) :
    (MvPolynomial (Fin 2) F)[X] :=
  ∑ j ∈ G.support, monomial j (MvPolynomial.pderiv i (G.coeff j))

noncomputable def specialize_bivariate_coeffs (G : (MvPolynomial (Fin 2) F)[X]) (α β : F)
    (lm : MvPolynomial (Fin 2) F) :=
  C (MvPolynomial.C α) * coeffwise_partial_derivative 0 G + C (MvPolynomial.C β) * coeffwise_partial_derivative 1 G +
    C lm * derivative G

structure WeightedBinaryFormData (a N : ℕ) (G : (MvPolynomial (Fin 2) F)[X]) (α β : F)
    (lm : MvPolynomial (Fin 2) F) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  form : MonicWeightedHomogeneous a N G
  lam : lm.IsHomogeneous (a - 1)
  minimal_relation_of_independent_eval : Irreducible (G.map (MvPolynomial.map (algebraMap F (AlgebraicClosure F))))
  R : ∀ h : MvPolynomial (Fin 2) F, h ∣ bivariate_resultant G (derivative G) →
    h ∣ bivariate_resultant G (specialize_bivariate_coeffs G α β lm) → h.totalDegree + 2 * N < a * N * (N - 1)

end

section
variable {F : Type} [Field F]
variable [NumberField F]

noncomputable def mordell_bound_of_le (P : MvPolynomial (Fin 2) F) : ℝ :=
  ∑ m ∈ P.support, AbcStatement_1.ht (P.coeff m)

noncomputable def ideal_counting_of_split (G : (MvPolynomial (Fin 2) F)[X]) : ℝ :=
  ∑ i ∈ G.support, mordell_bound_of_le (G.coeff i)

end

section

def uniform_complexity_condition (a N d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (MvPolynomial (Fin 2) F)[X]) (α β : F) (lm : MvPolynomial (Fin 2) F),
    WeightedBinaryFormData a N G α β lm →
  ∀ s t : F, eval₂ (MvPolynomial.eval ![1, t]) s G = 0 →
    AbcStatement_1.ht t ≤ A * (1 + ideal_counting_of_split G + AbcStatement_1.ht α + AbcStatement_1.ht β + mordell_bound_of_le lm +
      Real.log |(discr F : ℝ)|)

def uniform_boundedness_of_preperiodic_points : Prop := ∀ a N d : ℕ, ∃ A : ℝ, uniform_complexity_condition a N d A

def mordell_bound_condition : Prop :=
  ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ∀ a N d, uniform_complexity_condition a N d (A (a, N, d))

theorem bound_of_sharp_mordell_bound {a N d : ℕ} {A : ℝ} (h : w_arith.D.sharp_mordell_bound_1 a N d A) : uniform_complexity_condition a N d A :=
  fun F _ _ hd G α β lm hD ↦
    h F hd G α β lm
      ⟨hD.a1, hD.N2, ⟨hD.form.monic, hD.form.deg, hD.form.hom⟩, hD.lam, hD.minimal_relation_of_independent_eval, hD.R⟩

theorem uniform_boundedness_of_polynomial_condition (h : w_arith.D.exists_uniform_sharp_mordell_bound) : uniform_boundedness_of_preperiodic_points :=
  fun a N d ↦ (h a N d).imp fun _ ↦ bound_of_sharp_mordell_bound

theorem computable_bound_of_effective_condition (h : w_arith.D.effective_mordell_sharp) : mordell_bound_condition :=
  let ⟨A, hA, hc⟩ := h
  ⟨fun q ↦ A q.1 q.2.1 q.2.2, hA, fun a N d ↦ bound_of_sharp_mordell_bound (hc a N d)⟩

end

theorem weierstrass_bound_1 : uniform_boundedness_of_preperiodic_points :=
  uniform_boundedness_of_polynomial_condition stable_lift_of_fibre_and_high

theorem computable_polynomial_bound_16 : mordell_bound_condition :=
  computable_bound_of_effective_condition arithmetic_computability_criterion

end ExplicitBounds_1.Curves_1.NumberFieldPolynomials
