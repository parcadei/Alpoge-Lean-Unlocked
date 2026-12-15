import P.Value_M39369

noncomputable section

namespace w_arith.ProjectiveHeights_1

open MvPolynomial w_arith.Brody_1

section
variable {σ τ R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]

theorem aeval_is_homogeneous_of_weight {w : σ → ℕ} {a : ℕ} {P : MvPolynomial σ R}
    (hP : P.IsWeightedHomogeneous w a) {g : σ → MvPolynomial τ S}
    (hg : ∀ o, (g o).IsHomogeneous (w o)) : (aeval g P).IsHomogeneous a := by
  induction hP using IsWeightedHomogeneous.induction_on with
  | zero => simpa using isHomogeneous_zero τ S a
  | add p q _ _ hp hq => simpa using hp.add hq
  | monomial d r hr =>
    rw [aeval_monomial, ← hr, Finsupp.weight_apply, Finsupp.sum, Finsupp.prod, ← zero_add (Finset.sum _ _),
      MvPolynomial.algebraMap_apply]
    exact (isHomogeneous_C _ _).mul (IsHomogeneous.prod _ _ _ fun o _ => by
      rw [smul_eq_mul, mul_comm]; exact (hg o).pow (d o))

theorem aeval_weighted_homogeneous_smul {w : σ → ℕ} {a : ℕ} {P : MvPolynomial σ R}
    (hP : P.IsWeightedHomogeneous w a) (c : S) (z : σ → S) :
    aeval (fun o => c ^ w o * z o) P = c ^ a * aeval z P := by
  induction hP using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ hp hq => simp [hp, hq, mul_add]
  | monomial d r hr =>
    rw [aeval_monomial, aeval_monomial, ← hr, Finsupp.weight_apply, Finsupp.sum, Finsupp.prod,
      Finsupp.prod]
    simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum, smul_eq_mul]
    rw [Finset.sum_congr rfl fun o _ => mul_comm (w o) (d o)]
    ring

end

abbrev augmented_relation_term_weight {M : ℕ} : Option (Fin (M + 1)) → ℕ := fun o => o.elim 0 fun _ => 1

theorem value_smul_of_weighted_homogeneous {M a : ℕ} {R : Type} [CommRing R] {P : MvPolynomial (Option (Fin (M + 1))) ℤ}
    (hP : P.IsWeightedHomogeneous augmented_relation_term_weight a) (θ c : R) (y : Fin (M + 1) → R) :
    value_1 θ (c • y) P = c ^ a * value_1 θ y P := by
  rw [value_1, value_1, ← aeval_weighted_homogeneous_smul hP]
  refine congrArg (fun f => aeval f P) (funext fun o => ?_)
  cases o <;> simp [smul_eq_mul]

def specialize_extra_variable {M : ℕ} {k : Type} [CommRing k] (c : k) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) :
    MvPolynomial (Fin (M + 1)) k :=
  aeval (fun o : Option (Fin (M + 1)) => o.elim (C c) X) P

theorem homogeneous_specialize_extra_variable {M a : ℕ} {k : Type} [CommRing k] (c : k)
    {P : MvPolynomial (Option (Fin (M + 1))) ℤ} (hP : P.IsWeightedHomogeneous augmented_relation_term_weight a) :
    (specialize_extra_variable c P).IsHomogeneous a :=
  aeval_is_homogeneous_of_weight hP fun o => by
    cases o
    · exact isHomogeneous_C _ _
    · exact isHomogeneous_X _ _

theorem aeval_specialize_extra_variable {M : ℕ} {k A : Type} [CommRing k] [CommRing A] [Algebra k A] (c : k)
    (P : MvPolynomial (Option (Fin (M + 1))) ℤ) (x : Fin (M + 1) → A) :
    aeval x (specialize_extra_variable c P) = value_1 (algebraMap k A c) x P := by
  rw [specialize_extra_variable, value_1, ← AlgHom.coe_restrictScalars' (R := ℤ) (aeval x), ← AlgHom.comp_apply, comp_aeval]
  refine congrArg (fun f => aeval f P) (funext fun o => ?_)
  cases o <;> simp

end w_arith.ProjectiveHeights_1
