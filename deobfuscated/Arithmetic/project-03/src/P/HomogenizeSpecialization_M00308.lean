module
public import P.PolynomialConditionOfLocalEstimates_M58536

@[expose] public section

noncomputable section
namespace w_arith.Roth_1
open MvPolynomial

def bivariate_specialization_2 (R : Type) [CommRing R] : MvPolynomial (Fin 2) R →ₐ[R] Polynomial R :=
  aeval ![Polynomial.X, 1]

variable {R : Type} [CommRing R]

theorem homogenize_specialization {F : MvPolynomial (Fin 2) R} {d : ℕ} (hF : F.IsHomogeneous d) :
    (bivariate_specialization_2 R F).homogenize d = F :=
  Polynomial.homogenize_eq_of_isHomogeneous hF rfl

theorem homogeneous_support_degree {F : MvPolynomial (Fin 2) R} {d : ℕ}
    (hF : F.IsHomogeneous d) {m : Fin 2 →₀ ℕ} (hm : m ∈ F.support) : m 0 + m 1 = d := by
  have h := hF (mem_support_iff.mp hm)
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using h

theorem coeff_specialization_sum (F : MvPolynomial (Fin 2) R) (k : ℕ) :
    (bivariate_specialization_2 R F).coeff k = ∑ m ∈ F.support, if m 0 = k then F.coeff m else 0 := by
  rw [bivariate_specialization_2, aeval_def, eval₂_eq', Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rcases eq_or_ne (m 0) k with h | h
  · subst h
    simp [Fin.prod_univ_two, Polynomial.algebraMap_eq]
  · simp [Fin.prod_univ_two, Polynomial.algebraMap_eq, h, h.symm]

theorem coeff_specialization_homogeneous {F : MvPolynomial (Fin 2) R} {d : ℕ} (hF : F.IsHomogeneous d)
    {k : ℕ} (hk : k ≤ d) :
    (bivariate_specialization_2 R F).coeff k = F.coeff (Finsupp.single 0 k + Finsupp.single 1 (d - k)) := by
  have h := Polynomial.coeff_homogenize (bivariate_specialization_2 R F) d
    (Finsupp.single 0 k + Finsupp.single 1 (d - k))
  rw [homogenize_specialization hF] at h
  rw [h]
  simp [Nat.add_sub_cancel' hk]

theorem nat_degree_specialization_le {F : MvPolynomial (Fin 2) R} {d : ℕ} (hF : F.IsHomogeneous d) :
    (bivariate_specialization_2 R F).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_specialization_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  have h := homogeneous_support_degree hF hm
  rw [ite_eq_right_iff]
  intro
  omega

theorem homogeneous_specialization_injective_1 {F G : MvPolynomial (Fin 2) R} {d : ℕ} (hF : F.IsHomogeneous d)
    (hG : G.IsHomogeneous d) (h : bivariate_specialization_2 R F = bivariate_specialization_2 R G) : F = G := by
  rw [← homogenize_specialization hF, ← homogenize_specialization hG, h]

theorem exists_homogeneous_bivariate_lift (g : Polynomial R) {n : ℕ} (hn : g.natDegree ≤ n) :
    ∃ G : MvPolynomial (Fin 2) R, G.IsHomogeneous n ∧ bivariate_specialization_2 R G = g :=
  ⟨g.homogenize n, Polynomial.isHomogeneous_homogenize g, Polynomial.aeval_homogenize_X_one g hn⟩

theorem eval_one_zero_homogeneous {F : MvPolynomial (Fin 2) R} {d : ℕ} (hF : F.IsHomogeneous d) :
    eval ![1, 0] F = F.coeff (Finsupp.single 0 d) := by
  rw [eval_eq', Finset.sum_eq_single (Finsupp.single 0 d)]
  · simp [Fin.prod_univ_two]
  · intro m hm eva_108
    have h := homogeneous_support_degree hF hm
    have h1 : m 1 ≠ 0 := by
      intro h1
      apply eva_108
      ext i
      fin_cases i <;> simp <;> omega
    simp [Fin.prod_univ_two, zero_pow h1]
  · intro hm
    simp [notMem_support_iff.mp hm]

theorem specialization_map {S : Type} [CommRing S] (φ : R →+* S) (F : MvPolynomial (Fin 2) R) :
    bivariate_specialization_2 S (MvPolynomial.map φ F) = (bivariate_specialization_2 R F).map φ := by
  have h : (bivariate_specialization_2 S).toRingHom.comp (MvPolynomial.map φ) =
      (Polynomial.mapRingHom φ).comp (bivariate_specialization_2 R).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [bivariate_specialization_2]
    · intro i
      fin_cases i <;> simp [bivariate_specialization_2]
  exact RingHom.congr_fun h F

theorem squarefree_specialization {K : Type} [Field K] {F : MvPolynomial (Fin 2) K} {d : ℕ}
    (hF : F.IsHomogeneous d) (hsq : Squarefree F) : Squarefree (bivariate_specialization_2 K F) := by
  have hF' := homogenize_specialization hF
  have eq_zero_of_rat_mul_integral : bivariate_specialization_2 K F ≠ 0 := by
    intro h0
    apply hsq.ne_zero
    rw [← hF', h0, Polynomial.homogenize_zero]
  intro g ⟨h, hgh⟩
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact eq_zero_of_rat_mul_integral (by simpa using hgh)
  have log_height_linear_family : h ≠ 0 := by
    rintro rfl
    exact eq_zero_of_rat_mul_integral (by simpa using hgh)
  have exists_weighted_homogeneous_monic_relation : g.natDegree + g.natDegree + h.natDegree ≤ d := by
    have := nat_degree_specialization_le hF
    rwa [hgh, Polynomial.natDegree_mul (mul_ne_zero hg0 hg0) log_height_linear_family,
      Polynomial.natDegree_mul hg0 hg0] at this
  obtain ⟨k, hdk, hk⟩ : ∃ k, d = g.natDegree + g.natDegree + k ∧ h.natDegree ≤ k :=
    ⟨d - (g.natDegree + g.natDegree), by omega, by omega⟩
  have height_bound_prod : F = g.homogenize g.natDegree * g.homogenize g.natDegree * h.homogenize k := by
    rw [← hF', hgh, hdk, Polynomial.homogenize_mul _ _ Polynomial.natDegree_mul_le hk,
      Polynomial.homogenize_mul _ _ le_rfl le_rfl]
  have hu := (hsq _ ⟨_, height_bound_prod⟩).map (bivariate_specialization_2 K)
  rwa [show bivariate_specialization_2 K (g.homogenize g.natDegree) = g from
    Polynomial.aeval_homogenize_X_one g le_rfl] at hu

end w_arith.Roth_1
