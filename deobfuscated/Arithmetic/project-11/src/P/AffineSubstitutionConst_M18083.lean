import P.HeightZero_M20233

noncomputable section

namespace ExplicitBounds_1.Curves_1

open Polynomial Ari_102 w_arith w_arith.D

section
variable {K : Type} [Field K]

def affine_substitution_1 (m j : K) : OrthogonalTripotentDecomposition K →ₐ[K] OrthogonalTripotentDecomposition K :=
  MvPolynomial.aeval ![MvPolynomial.C m * (MvPolynomial.X 0 - MvPolynomial.C j * MvPolynomial.X 1),
    MvPolynomial.C m * MvPolynomial.X 1]

def affine_substitution (m j : K) : OrthogonalTripotentDecomposition K →ₐ[K] OrthogonalTripotentDecomposition K :=
  MvPolynomial.aeval
    ![MvPolynomial.C m⁻¹ * (MvPolynomial.X 0 + MvPolynomial.C j * MvPolynomial.X 1),
      MvPolynomial.C m⁻¹ * MvPolynomial.X 1]

@[simp] theorem transformed_variable_eq_scaled_difference (m j : K) :
    affine_substitution_1 m j (MvPolynomial.X 0) =
      MvPolynomial.C m * (MvPolynomial.X 0 - MvPolynomial.C j * MvPolynomial.X 1) := by
  simp [affine_substitution_1]

@[simp] theorem affine_substitution_second_variable (m j : K) :
    affine_substitution_1 m j (MvPolynomial.X 1) = MvPolynomial.C m * MvPolynomial.X 1 := by
  simp [affine_substitution_1]

@[simp] theorem affine_substitution_const (m j c : K) :
    affine_substitution_1 m j (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [affine_substitution_1]

def affine_substitution_equiv {m : K} (hm : m ≠ 0) (j : K) : OrthogonalTripotentDecomposition K ≃ₐ[K] OrthogonalTripotentDecomposition K :=
  AlgEquiv.ofAlgHom (affine_substitution_1 m j) (affine_substitution m j)
    (by
      have h : MvPolynomial.C m * MvPolynomial.C m⁻¹ = (1 : OrthogonalTripotentDecomposition K) := by
        rw [← map_mul, mul_inv_cancel₀ hm, map_one]
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp only [affine_substitution, AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X,
          AlgHom.coe_id, id_eq]
        simp only [Fin.zero_eta, Matrix.cons_val_zero, map_mul, map_add, affine_substitution_const,
          transformed_variable_eq_scaled_difference, affine_substitution_second_variable]
        linear_combination (MvPolynomial.X 0 : OrthogonalTripotentDecomposition K) * h
      · simp only [affine_substitution, AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X,
          AlgHom.coe_id, id_eq]
        simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul, affine_substitution_const,
          affine_substitution_second_variable]
        linear_combination (MvPolynomial.X 1 : OrthogonalTripotentDecomposition K) * h)
    (by
      have h : MvPolynomial.C m⁻¹ * MvPolynomial.C m = (1 : OrthogonalTripotentDecomposition K) := by
        rw [← map_mul, inv_mul_cancel₀ hm, map_one]
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp only [AlgHom.coe_comp, Function.comp_apply, Fin.zero_eta, transformed_variable_eq_scaled_difference,
          AlgHom.coe_id, id_eq]
        simp only [affine_substitution, map_mul, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          MvPolynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination (MvPolynomial.X 0 : OrthogonalTripotentDecomposition K) * h
      · simp only [AlgHom.coe_comp, Function.comp_apply, Fin.mk_one, affine_substitution_second_variable,
          AlgHom.coe_id, id_eq]
        simp only [affine_substitution, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          MvPolynomial.algebraMap_eq, Matrix.cons_val_one, Matrix.cons_val_zero]
        linear_combination (MvPolynomial.X 1 : OrthogonalTripotentDecomposition K) * h)

private theorem auxiliary_subst_eq_affine {m : K} (hm : m ≠ 0) (j : K) (p : OrthogonalTripotentDecomposition K) :
    affine_substitution_equiv hm j p = affine_substitution_1 m j p := rfl

private theorem affine_substitution_variable_homogeneous (m j : K) (i : Fin 2) :
    (affine_substitution_1 m j (MvPolynomial.X i)).IsHomogeneous 1 := by
  have hX : ∀ i : Fin 2, (MvPolynomial.X i : OrthogonalTripotentDecomposition K).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X K
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, transformed_variable_eq_scaled_difference, affine_substitution_second_variable]
  · exact ((hX 0).sub ((hX 1).C_mul j)).C_mul m
  · exact (hX 1).C_mul m

private theorem homogeneous_affine_substitution (m j : K) {p : OrthogonalTripotentDecomposition K} {n : ℕ} (hp : p.IsHomogeneous n) :
    (affine_substitution_1 m j p).IsHomogeneous n := by
  have h := hp.aeval _ fun i => by simpa [affine_substitution_1] using affine_substitution_variable_homogeneous m j i
  rwa [one_mul] at h

private theorem total_degree_affine_substitution_le (m j : K) (p : OrthogonalTripotentDecomposition K) :
    (affine_substitution_1 m j p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [← p.sum_homogeneousComponent, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  exact (homogeneous_affine_substitution m j
    (MvPolynomial.homogeneousComponent_isHomogeneous i p)).totalDegree_le.trans
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

private theorem map_comp_affine_substitution {L : Type} [Field L] (φ : K →+* L) (m j : K) :
    (MvPolynomial.map φ).comp (affine_substitution_1 m j : OrthogonalTripotentDecomposition K →+* OrthogonalTripotentDecomposition K) =
      (affine_substitution_1 (φ m) (φ j) : OrthogonalTripotentDecomposition L →+* OrthogonalTripotentDecomposition L).comp (MvPolynomial.map φ) := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
  · simp
  · fin_cases i <;> simp

private theorem pderiv_affine_substitution (m j : K) (p : OrthogonalTripotentDecomposition K) :
    MvPolynomial.pderiv 0 (affine_substitution_1 m j p) =
        MvPolynomial.C m * affine_substitution_1 m j (MvPolynomial.pderiv 0 p) ∧
      MvPolynomial.pderiv 1 (affine_substitution_1 m j p) =
        MvPolynomial.C m * affine_substitution_1 m j (MvPolynomial.pderiv 1 p) -
          MvPolynomial.C (m * j) * affine_substitution_1 m j (MvPolynomial.pderiv 0 p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp.1, hp.2, hq.1, hq.2]
    constructor <;> ring
  | mul_X p i ih =>
    fin_cases i <;>
    · simp [Derivation.leibniz, ih.1, ih.2]
      constructor <;> ring

private theorem specialize_affine_substitution (G : (OrthogonalTripotentDecomposition K)[X]) (α β m j : K) (lam : OrthogonalTripotentDecomposition K) :
    specialize_bivariate_coeffs_2 (G.map (affine_substitution_1 m j : OrthogonalTripotentDecomposition K →+* OrthogonalTripotentDecomposition K)) (m * (α + j * β)) (m * β)
             (MvPolynomial.C (m ^ 2) * affine_substitution_1 m j lam) =
      C (MvPolynomial.C (m ^ 2)) * (specialize_bivariate_coeffs_2 G α β lam).map (affine_substitution_1 m j : OrthogonalTripotentDecomposition K →+* OrthogonalTripotentDecomposition K) := by
  ext1 n
  simp only [specialize_bivariate_coeffs_2, coeff_add, coeff_C_mul, coeff_pderiv_1, coeff_map, coeff_derivative, RingHom.coe_coe,
    (pderiv_affine_substitution m j _).1, (pderiv_affine_substitution m j _).2]
  simp only [map_mul, map_add, map_pow, affine_substitution_const, map_natCast, map_one]
  ring

private theorem dvd_norm_unit_mul_iff {R : Type} [CommRing R] {G H : R[X]} {u : R} (hu : IsUnit u)
    (h : R) :
    h ∣ Algebra.norm R (AdjoinRoot.mk G (C u * H)) ↔ h ∣ Algebra.norm R (AdjoinRoot.mk G H) := by
  rw [map_mul, AdjoinRoot.mk_C, map_mul]
  exact ((hu.map (AdjoinRoot.of G)).map (Algebra.norm R)).dvd_mul_left

theorem eval_affine_substitution (m j : K) (x z : K) (p : OrthogonalTripotentDecomposition K) :
    MvPolynomial.eval ![x, z] (affine_substitution_1 m j p) =
      MvPolynomial.eval ![m * (x - j * z), m * z] p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i ih => fin_cases i <;> simp [ih]

theorem specialization_affine_substitution {G : (OrthogonalTripotentDecomposition K)[X]} (hG : G.Monic) (m j : K) :
    exists_residue_specialization (G.map (affine_substitution_1 m j : OrthogonalTripotentDecomposition K →+* OrthogonalTripotentDecomposition K))
            (derivative (G.map (affine_substitution_1 m j : OrthogonalTripotentDecomposition K →+* OrthogonalTripotentDecomposition K))) =
      affine_substitution_1 m j (exists_residue_specialization G (derivative G)) := by
  rw [derivative_map, exists_residue_specialization, exists_residue_specialization]
  exact (ExplicitBounds_1.map_norm_adjoin_root_1 (affine_substitution_1 m j : OrthogonalTripotentDecomposition K →+* OrthogonalTripotentDecomposition K) hG (derivative G)).symm

theorem tripotent_polynomial_substitution {a N : ℕ} {G : (OrthogonalTripotentDecomposition K)[X]} {α β : K} {lam : OrthogonalTripotentDecomposition K}
    (hD : Data_1 a N G α β lam) {m : K} (hm : m ≠ 0) (j : K) :
    Data_1 a N (G.map (affine_substitution_1 m j : OrthogonalTripotentDecomposition K →+* OrthogonalTripotentDecomposition K)) (m * (α + j * β)) (m * β)
      (MvPolynomial.C (m ^ 2) * affine_substitution_1 m j lam) where
  a1 := hD.a1
  N2 := hD.N2
  form := ⟨hD.form.monic.map _, by rw [hD.form.monic.natDegree_map, hD.form.deg], fun i hi => by
    rw [coeff_map]
    exact homogeneous_affine_substitution m j (hD.form.hom i hi)⟩
  homogeneous_pred := (homogeneous_affine_substitution m j hD.homogeneous_pred).C_mul _
  minimal_relation_of_independent_eval := by
    let ι := algebraMap K (AlgebraicClosure K)
    rw [Polynomial.map_map, map_comp_affine_substitution, ← Polynomial.map_map]
    exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv
      (affine_substitution_equiv ((map_ne_zero ι).2 hm) (ι j)).toRingEquiv).toMulEquiv).2 hD.minimal_relation_of_independent_eval
  R := by
    intro h h1 h2
    let e := affine_substitution_equiv hm j
    have hu : IsUnit (MvPolynomial.C (m ^ 2) : OrthogonalTripotentDecomposition K) := (pow_ne_zero 2 hm).isUnit.map _
    rw [specialization_affine_substitution hD.form.monic] at h1
    rw [specialize_affine_substitution, exists_residue_specialization, dvd_norm_unit_mul_iff hu,
      ← ExplicitBounds_1.map_norm_adjoin_root_1 (affine_substitution_1 m j : OrthogonalTripotentDecomposition K →+* OrthogonalTripotentDecomposition K) hD.form.monic] at h2
    have shifted_commutator_sandwich_eq_zero : e.symm h ∣ exists_residue_specialization G (derivative G) := by
      have := map_dvd e.symm h1
      rwa [← auxiliary_subst_eq_affine hm j, AlgEquiv.symm_apply_apply] at this
    have mul_106 : e.symm h ∣ exists_residue_specialization G (specialize_bivariate_coeffs_2 G α β lam) := by
      have := map_dvd e.symm h2
      rwa [RingHom.coe_coe, ← auxiliary_subst_eq_affine hm j, AlgEquiv.symm_apply_apply] at this
    have exists_weighted_homogeneous_monic_relation : h.totalDegree ≤ (e.symm h).totalDegree := by
      simpa [e, ← auxiliary_subst_eq_affine hm j] using total_degree_affine_substitution_le m j (e.symm h)
    have := hD.R _ shifted_commutator_sandwich_eq_zero mul_106
    omega

theorem eval_affine_fractional_substitution {a N : ℕ} {G : (OrthogonalTripotentDecomposition K)[X]} (hG : CommonFormallyEtaleHypersurfaceChart a N G) (m j s t : K)
    (h_loc_6798 : 1 + j * t ≠ 0) :
    (G.map (affine_substitution_1 m j : OrthogonalTripotentDecomposition K →+* OrthogonalTripotentDecomposition K)).eval₂ (MvPolynomial.eval ![1, t / (1 + j * t)])
        ((m / (1 + j * t)) ^ a * s) =
      (m / (1 + j * t)) ^ (a * N) * G.eval₂ (MvPolynomial.eval ![1, t]) s := by
  have hf : (MvPolynomial.eval ![1, t / (1 + j * t)]).comp (affine_substitution_1 m j : OrthogonalTripotentDecomposition K →+* OrthogonalTripotentDecomposition K) =
      MvPolynomial.eval ![m / (1 + j * t) * 1, m / (1 + j * t) * t] := by
    refine RingHom.ext fun p => ?_
    rw [RingHom.comp_apply, RingHom.coe_coe, eval_affine_substitution]
    congr 2
    ext i
    fin_cases i
    · simp
      field_simp
      ring
    · simp
      field_simp
  rw [eval₂_map, hf, eval_weighted_scale hG]

end

end ExplicitBounds_1.Curves_1
