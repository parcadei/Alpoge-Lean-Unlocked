import P.AnalyticDomainData_M95459

namespace w_arith.NumberFieldPolynomialData
open NumberField Polynomial
section
variable {F : Type} [Field F]
structure CommonFormallyEtaleHypersurfaceChart (a N : ℕ) (G : (MvPolynomial (Fin 2) F)[X]) : Prop where
  monic : G.Monic
  deg : G.natDegree = N
  hom : ∀ i ≤ N, (G.coeff i).IsHomogeneous (a * (N - i))
noncomputable def exists_residue_specialization (G H : (MvPolynomial (Fin 2) F)[X]) : MvPolynomial (Fin 2) F :=
  Algebra.norm (MvPolynomial (Fin 2) F) (AdjoinRoot.mk G H)
noncomputable def exists_monic_division_degree_bound (i : Fin 2) (G : (MvPolynomial (Fin 2) F)[X]) : (MvPolynomial (Fin 2) F)[X] :=
  ∑ j ∈ G.support, monomial j (MvPolynomial.pderiv i (G.coeff j))
noncomputable def specialize_bivariate_coeffs_2 (G : (MvPolynomial (Fin 2) F)[X]) (α β : F) (lm : MvPolynomial (Fin 2) F) :=
  C (MvPolynomial.C α) * exists_monic_division_degree_bound 0 G + C (MvPolynomial.C β) * exists_monic_division_degree_bound 1 G + C lm * derivative G
structure Data_1 (a N : ℕ) (G : (MvPolynomial (Fin 2) F)[X]) (α β : F) (lm : MvPolynomial (Fin 2) F) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  form : CommonFormallyEtaleHypersurfaceChart a N G
  lam : lm.IsHomogeneous (a - 1)
  minimal_relation_of_independent_eval : Irreducible (G.map (MvPolynomial.map (algebraMap F (AlgebraicClosure F))))
  R : ∀ h : MvPolynomial (Fin 2) F, h ∣ exists_residue_specialization G (derivative G) → h ∣ exists_residue_specialization G (specialize_bivariate_coeffs_2 G α β lm) →
    h.totalDegree + 2 * N < a * N * (N - 1)
variable [NumberField F]
noncomputable def hP_1 (P : MvPolynomial (Fin 2) F) : ℝ := ∑ m ∈ P.support, AbcStatement_1.ht (P.coeff m)
noncomputable def bivariate_coefficient_height (G : (MvPolynomial (Fin 2) F)[X]) : ℝ := ∑ i ∈ G.support, hP_1 (G.coeff i)
end
def sharp_mordell_bound_1 (a N d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (MvPolynomial (Fin 2) F)[X]) (α β : F) (lm : MvPolynomial (Fin 2) F), Data_1 a N G α β lm →
  ∀ s t : F, eval₂ (MvPolynomial.eval ![1, t]) s G = 0 →
    AbcStatement_1.ht t ≤ A * (1 + bivariate_coefficient_height G + AbcStatement_1.ht α + AbcStatement_1.ht β + hP_1 lm + Real.log |(discr F : ℝ)|)
def exists_sharp_mordell_bound : Prop := ∀ a N d : ℕ, ∃ A : ℝ, sharp_mordell_bound_1 a N d A
def exists_computable_sharp_mordell_bound : Prop := ∃ A : ℕ × ℕ × ℕ → ℕ, Computable A ∧ ∀ a N d, sharp_mordell_bound_1 a N d (A (a, N, d))

theorem curve_parameter_bound_transfer {a N d : ℕ} {A : ℝ} (h : w_arith.D.sharp_mordell_bound_1 a N d A) : sharp_mordell_bound_1 a N d A := by
  intro F _ _ hd G α β lm hD s t hst
  exact h F hd G α β lm ⟨hD.a1, hD.N2, ⟨hD.form.monic, hD.form.deg, hD.form.hom⟩, hD.lam, hD.minimal_relation_of_independent_eval, hD.R⟩ s t hst

theorem number_field_polynomial_reduction_3 (h : w_arith.D.exists_uniform_sharp_mordell_bound) : exists_sharp_mordell_bound := fun a N d => (h a N d).imp fun _ => curve_parameter_bound_transfer

theorem computability_reduction_1 (h : w_arith.D.effective_mordell_sharp) : exists_computable_sharp_mordell_bound := by
  obtain ⟨A, hA, hc⟩ := h
  exact ⟨fun q => A q.1 q.2.1 q.2.2, hA, fun a N d => curve_parameter_bound_transfer (hc a N d)⟩

end w_arith.NumberFieldPolynomialData
