import P.ArithmeticAction_M05916
set_option autoImplicit false

noncomputable section

open MvPolynomial

namespace SmoothHypersurfaces_1

def matrix_of_pairs {n : ℕ} {A : Type} (x : Fin n × Fin n → A) : Matrix (Fin n) (Fin n) A := Matrix.of fun i j => x (i, j)

def generic_matrix_substitution {n : ℕ} {R : Type} [CommRing R] (F : MvPolynomial (Fin n) R) :
    MvPolynomial (Fin n) (MvPolynomial (Fin n × Fin n) R) :=
  subst (matrix_of_pairs (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R))
    (map (C : R →+* MvPolynomial (Fin n × Fin n) R) F)

theorem matrix_of_pairs_map_eval {n : ℕ} {R : Type} [CommRing R] (x : Fin n × Fin n → R) :
    (matrix_of_pairs (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R)).map (eval x) = matrix_of_pairs x := by
  ext i j
  simp [matrix_of_pairs]

theorem map_eval_map_const {n : ℕ} {R : Type} [CommRing R] (x : Fin n × Fin n → R) (F : MvPolynomial (Fin n) R) :
    map (eval x) (map (C : R →+* MvPolynomial (Fin n × Fin n) R) F) = F := by
  rw [map_map]
  have h : (eval x).comp (C : R →+* MvPolynomial (Fin n × Fin n) R) = RingHom.id R := by
    ext a
    simp
  rw [h, map_id]

theorem map_eval_eq_matrix_subst (exists_subst_hom_preserving_constant : substitution_and_coefficient_derivation_laws) {n : ℕ} {R : Type} [CommRing R] (x : Fin n × Fin n → R)
    (F : MvPolynomial (Fin n) R) : map (eval x) (generic_matrix_substitution F) = subst (matrix_of_pairs x) F := by
  have h := ((exists_subst_hom_preserving_constant n (MvPolynomial (Fin n × Fin n) R)
    (map (C : R →+* MvPolynomial (Fin n × Fin n) R) F)).2.2.2.2.2.1 R (eval x)).1
    (matrix_of_pairs (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R))
  rw [matrix_of_pairs_map_eval, map_eval_map_const] at h
  exact h

theorem pderiv_linear_substitution_coeff (exists_subst_hom_preserving_constant : substitution_and_coefficient_derivation_laws) {n : ℕ} {R : Type} [CommRing R] (F : MvPolynomial (Fin n) R)
    (r : Fin n × Fin n) (α : finite_family_count_condition n) :
    pderiv r ((generic_matrix_substitution F).coeff α) = (X r.2 * generic_matrix_substitution (pderiv r.1 F)).coeff α := by
  classical
  have h1 := ((exists_subst_hom_preserving_constant n (MvPolynomial (Fin n × Fin n) R) (generic_matrix_substitution F)).2.2.2.2.2.2.2.2.2 R (pderiv r)).1 α
  have h2 := (exists_subst_hom_preserving_constant n (MvPolynomial (Fin n × Fin n) R)
    (map (C : R →+* MvPolynomial (Fin n × Fin n) R) F)).2.2.2.2.2.2.2.2.2 R (pderiv r)
  have h3 : derive_coefficients (pderiv r : Derivation R (MvPolynomial (Fin n × Fin n) R) (MvPolynomial (Fin n × Fin n) R))
      (map (C : R →+* MvPolynomial (Fin n × Fin n) R) F) = 0 := by
    refine MvPolynomial.ext _ _ fun β => ?_
    rw [h2.1 β, coeff_map, pderiv_C]
    simp
  have h4 := h2.2.2.1 (matrix_of_pairs (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R))
  have h5 : subst (matrix_of_pairs (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R))
      (0 : MvPolynomial (Fin n) (MvPolynomial (Fin n × Fin n) R)) = 0 := by
    unfold subst
    exact map_zero _
  rw [h3, h5, zero_add] at h4
  rw [← h1]
  unfold generic_matrix_substitution
  rw [h4]
  congr 1
  rw [Finset.sum_eq_single r.1, Finset.sum_eq_single r.2]
  · have : pderiv r (matrix_of_pairs (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R) r.1 r.2) = 1 :=
      pderiv_X_self r
    rw [this, C_1, one_mul, pderiv_map]
  · intro j _ hj
    have : pderiv r (matrix_of_pairs (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R) r.1 j) = 0 :=
      pderiv_X_of_ne (fun h => hj (congrArg Prod.snd h))
    rw [this, C_0, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    have : pderiv r (matrix_of_pairs (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R) i j) = 0 :=
      pderiv_X_of_ne (fun h => hi (congrArg Prod.fst h))
    rw [this, C_0, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem eval_generic_determinant_product (exists_subst_hom_preserving_constant : substitution_and_coefficient_derivation_laws) {n : ℕ} {R : Type} [CommRing R] (F : MvPolynomial (Fin n) R)
    (I : Fin n × Fin n → finite_family_count_condition n) (x : Fin n × Fin n → R) :
    eval x ((matrix_of_pairs (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R)).det * (trans I (generic_matrix_substitution F)).det) =
      (matrix_of_pairs x).det * (trans I (subst (matrix_of_pairs x) F)).det := by
  have h := ((exists_subst_hom_preserving_constant n (MvPolynomial (Fin n × Fin n) R) (generic_matrix_substitution F)).2.2.2.2.2.1 R (eval x)).2.2.1 I
  rw [map_eval_eq_matrix_subst exists_subst_hom_preserving_constant] at h
  rw [map_mul, RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, matrix_of_pairs_map_eval, h]

theorem eval_substitution_jacobian_identity (exists_subst_hom_preserving_constant : substitution_and_coefficient_derivation_laws) {n : ℕ} {R : Type} [CommRing R] (F : MvPolynomial (Fin n) R)
    (I : Fin n × Fin n → finite_family_count_condition n) (x : Fin n × Fin n → R) (hx : matrix_of_pairs x = 1) :
    eval x (Matrix.of fun q r => pderiv r ((generic_matrix_substitution F).coeff (I q))).det = (trans I F).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  congr 1
  refine Matrix.ext fun q r => ?_
  show eval x (pderiv r ((generic_matrix_substitution F).coeff (I q))) = (X r.2 * pderiv r.1 F).coeff (I q)
  rw [pderiv_linear_substitution_coeff exists_subst_hom_preserving_constant, ← coeff_map, map_mul, map_X, map_eval_eq_matrix_subst exists_subst_hom_preserving_constant, hx, (exists_subst_hom_preserving_constant n R (pderiv r.1 F)).1]

theorem valuation_polynomial_condition_of_lift : substitution_and_coefficient_derivation_laws → exists_trans_det_ne_zero_of_smooth_form → Lift → intermediate_valuation_condition_1 := by
  intro exists_subst_hom_preserving_constant tr li n d k L _ _ _ _ _ O F hd hO hF hG
  classical
  obtain ⟨F₀, rfl, hs⟩ := hG
  let f : k →+* O := (algebraMap k L).codRestrict O hO
  letI : Algebra k O := f.toAlgebra
  haveI : IsAlgClosed (FractionRing O) :=
    IsAlgClosed.of_ringEquiv L (FractionRing O) (FractionRing.algEquiv O L).symm.toRingEquiv
  have hF₀ : F₀.IsHomogeneous d := IsHomogeneous.of_map O.subtype_injective hF
  haveI : CharZero (IsLocalRing.ResidueField O) :=
    charZero_of_injective_ringHom ((IsLocalRing.residue O).comp f).injective
  have hb := (exists_subst_hom_preserving_constant n O F₀).2.2.2.2.2.1 (IsLocalRing.ResidueField O) (IsLocalRing.residue O)
  obtain ⟨I, hI⟩ := tr n d (IsLocalRing.ResidueField O) (map (IsLocalRing.residue O) F₀) hd
    (hF₀.map _) (hb.2.2.2.2 hs)
  have hu : IsUnit (trans I F₀).det := by
    rw [hb.2.2.1 I, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hI
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).1 hI
  let x₀ : Fin n × Fin n → O := fun r => (1 : Matrix (Fin n) (Fin n) O) r.1 r.2
  have hx₀ : matrix_of_pairs x₀ = 1 := rfl
  obtain ⟨x, hx1, hx2⟩ := li k O (Fin n × Fin n) (fun q => (generic_matrix_substitution F₀).coeff (I q))
    ((matrix_of_pairs (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) O)).det * (trans I (generic_matrix_substitution F₀)).det) x₀ (by
      rw [map_mul, eval_generic_determinant_product exists_subst_hom_preserving_constant, eval_substitution_jacobian_identity exists_subst_hom_preserving_constant F₀ I x₀ hx₀, hx₀, (exists_subst_hom_preserving_constant n O F₀).1, Matrix.det_one, one_mul]
      exact hu.mul hu)
  rw [eval_generic_determinant_product exists_subst_hom_preserving_constant] at hx2
  have h1 : IsUnit (matrix_of_pairs x).det := isUnit_of_mul_isUnit_left hx2
  have h2 : IsUnit (trans I (subst (matrix_of_pairs x) F₀)).det := isUnit_of_mul_isUnit_right hx2
  let g₀ : GL (Fin n) O := Matrix.GeneralLinearGroup.mk'' (matrix_of_pairs x) h1
  let g : GL (Fin n) L := Matrix.GeneralLinearGroup.map O.subtype g₀
  have hg : g.val = (matrix_of_pairs x).map O.subtype := rfl
  have hgi : (g⁻¹).val = (g₀⁻¹).val.map O.subtype := rfl
  have hsub : subst g.val (map O.subtype F₀) = map O.subtype (subst (matrix_of_pairs x) F₀) := by
    rw [hg]
    exact (((exists_subst_hom_preserving_constant n O F₀).2.2.2.2.2.1 L O.subtype).1 (matrix_of_pairs x)).symm
  refine ⟨g, I, fun i j => ⟨?_, ?_⟩, fun q => ?_, ?_⟩
  · rw [hg]
    exact (matrix_of_pairs x i j).2
  · rw [hgi]
    exact ((g₀⁻¹).val i j).2
  · obtain ⟨c, hc⟩ := hx1 q
    refine ⟨c, ?_⟩
    rw [hsub, coeff_map, ← map_eval_eq_matrix_subst exists_subst_hom_preserving_constant, coeff_map, ← hc]
    rfl
  · rw [hsub, ((exists_subst_hom_preserving_constant n O (subst (matrix_of_pairs x) F₀)).2.2.2.2.2.1 L O.subtype).2.2.1 I, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det]
    exact (O.valuation_eq_one_iff _).1 h2

end SmoothHypersurfaces_1
