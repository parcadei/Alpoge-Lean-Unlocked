import P.RadicalModuleHypotheses_M20782
import P.MatrixOfPairsMapEval_M73711

set_option autoImplicit false

noncomputable section

open MvPolynomial
open SmoothHypersurfaces_1 (matrix_of_pairs matrix_of_pairs_map_eval)

namespace ProjectiveVarieties_1
namespace LocalCoordinates
variable {s N : ℕ} {R : Type} [CommRing R]

def adjoin_image_eq_top_of_base_change (F : matrix_coordinate_polynomial s N R) : matrix_coordinate_polynomial s N (MvPolynomial (Fin N × Fin N) R) := matrix_action_on_polynomial (matrix_of_pairs (X : Fin N × Fin N → MvPolynomial (Fin N × Fin N) R)) (map (C : R →+* MvPolynomial (Fin N × Fin N) R) F)

theorem map_of_real_mul (x : Fin N × Fin N → R) (F : matrix_coordinate_polynomial s N R) : map (eval x) (map (C : R →+* MvPolynomial (Fin N × Fin N) R) F) = F := by
  rw [map_map, show (eval x).comp (C : R →+* MvPolynomial (Fin N × Fin N) R) = RingHom.id R from RingHom.ext fun a => eval_C a, map_id]

theorem ev (exists_subst_hom_preserving_constant : adjoint_quadratic_local_valuation_hypothesis) (x : Fin N × Fin N → R) (F : matrix_coordinate_polynomial s N R) : map (eval x) (adjoin_image_eq_top_of_base_change F) = matrix_action_on_polynomial (matrix_of_pairs x) F := by
  have h := ((exists_subst_hom_preserving_constant s N (MvPolynomial (Fin N × Fin N) R) (map (C : R →+* MvPolynomial (Fin N × Fin N) R) F)).2.2.2.2.2.1 R (eval x)).1 (matrix_of_pairs (X : Fin N × Fin N → MvPolynomial (Fin N × Fin N) R))
  rw [matrix_of_pairs_map_eval, map_of_real_mul] at h
  exact h

theorem deriv_eval_eq_sum_linear_coeff_mul_deriv (exists_subst_hom_preserving_constant : adjoint_quadratic_local_valuation_hypothesis) (F : matrix_coordinate_polynomial s N R) (r : Fin N × Fin N) (α : RelationTerm s N →₀ ℕ) :
    pderiv r ((adjoin_image_eq_top_of_base_change F).coeff α) = (∑ l, X (l, r.2) * adjoin_image_eq_top_of_base_change (pderiv (l, r.1) F)).coeff α := by
  classical
  have h1 := ((exists_subst_hom_preserving_constant s N (MvPolynomial (Fin N × Fin N) R) (adjoin_image_eq_top_of_base_change F)).2.2.2.2.2.2.2.2.2 R (pderiv r)).1 α
  have h2 := (exists_subst_hom_preserving_constant s N (MvPolynomial (Fin N × Fin N) R) (map (C : R →+* MvPolynomial (Fin N × Fin N) R) F)).2.2.2.2.2.2.2.2.2 R (pderiv r)
  have h3 : derive_matrix_polynomial (pderiv r : Derivation R (MvPolynomial (Fin N × Fin N) R) (MvPolynomial (Fin N × Fin N) R)) (map (C : R →+* MvPolynomial (Fin N × Fin N) R) F) = 0 := by
    refine MvPolynomial.ext _ _ fun β => ?_
    rw [h2.1 β, coeff_map, pderiv_C]
    simp
  have h4 := h2.2.2.1 (matrix_of_pairs (X : Fin N × Fin N → MvPolynomial (Fin N × Fin N) R))
  have h5 : matrix_action_on_polynomial (matrix_of_pairs (X : Fin N × Fin N → MvPolynomial (Fin N × Fin N) R)) (0 : matrix_coordinate_polynomial s N (MvPolynomial (Fin N × Fin N) R)) = 0 := by
    unfold matrix_action_on_polynomial
    exact map_zero _
  rw [h3, h5, zero_add] at h4
  rw [← h1]
  unfold adjoin_image_eq_top_of_base_change
  rw [h4]
  refine congrArg (fun G : matrix_coordinate_polynomial s N (MvPolynomial (Fin N × Fin N) R) => G.coeff α) (Finset.sum_congr rfl fun l _ => ?_)
  rw [Finset.sum_eq_single r.1, Finset.sum_eq_single r.2]
  · have : pderiv r (matrix_of_pairs (X : Fin N × Fin N → MvPolynomial (Fin N × Fin N) R) r.1 r.2) = 1 := pderiv_X_self r
    rw [this, C_1, one_mul, pderiv_map]
  · intro j _ hj
    have : pderiv r (matrix_of_pairs (X : Fin N × Fin N → MvPolynomial (Fin N × Fin N) R) r.1 j) = 0 := pderiv_X_of_ne (fun h => hj (congrArg Prod.snd h))
    rw [this, C_0, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    have : pderiv r (matrix_of_pairs (X : Fin N × Fin N → MvPolynomial (Fin N × Fin N) R) i j) = 0 := pderiv_X_of_ne (fun h => hi (congrArg Prod.fst h))
    rw [this, C_0, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem eva_110 (exists_subst_hom_preserving_constant : adjoint_quadratic_local_valuation_hypothesis) (F : matrix_coordinate_polynomial s N R) (I : Fin N × Fin N → RelationTerm s N →₀ ℕ) (x : Fin N × Fin N → R) :
    eval x ((matrix_of_pairs (X : Fin N × Fin N → MvPolynomial (Fin N × Fin N) R)).det * (weighted_partial_coeff_matrix I (adjoin_image_eq_top_of_base_change F)).det) = (matrix_of_pairs x).det * (weighted_partial_coeff_matrix I (matrix_action_on_polynomial (matrix_of_pairs x) F)).det := by
  have h := ((exists_subst_hom_preserving_constant s N (MvPolynomial (Fin N × Fin N) R) (adjoin_image_eq_top_of_base_change F)).2.2.2.2.2.1 R (eval x)).2.2.1 I
  rw [ev exists_subst_hom_preserving_constant] at h
  rw [map_mul, RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, matrix_of_pairs_map_eval, h]

theorem exists_section_derivative_matrix (exists_subst_hom_preserving_constant : adjoint_quadratic_local_valuation_hypothesis) (F : matrix_coordinate_polynomial s N R) (I : Fin N × Fin N → RelationTerm s N →₀ ℕ) (x : Fin N × Fin N → R) (hx : matrix_of_pairs x = 1) :
    eval x (Matrix.of fun q r => pderiv r ((adjoin_image_eq_top_of_base_change F).coeff (I q))).det = (weighted_partial_coeff_matrix I F).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  congr 1
  refine Matrix.ext fun q r => ?_
  show eval x (pderiv r ((adjoin_image_eq_top_of_base_change F).coeff (I q))) = (∑ l, X (l, r.2) * pderiv (l, r.1) F).coeff (I q)
  rw [deriv_eval_eq_sum_linear_coeff_mul_deriv exists_subst_hom_preserving_constant, ← coeff_map, map_sum]
  refine congrArg (fun G : matrix_coordinate_polynomial s N R => G.coeff (I q)) (Finset.sum_congr rfl fun l _ => ?_)
  rw [map_mul, map_X, ev exists_subst_hom_preserving_constant, hx, (exists_subst_hom_preserving_constant s N R (pderiv (l, r.1) F)).1]

end LocalCoordinates
open LocalCoordinates

theorem valuation_polynomial_condition_of_lift : adjoint_quadratic_local_valuation_hypothesis → SmoothHypersurfaces_1.Lift → intermediate_valuation_condition_1 := by
  intro exists_subst_hom_preserving_constant li s N c d k L _ _ _ _ _ O F hO hG
  classical
  obtain ⟨F₀, rfl, -, I, hu⟩ := hG
  let f : k →+* O := (algebraMap k L).codRestrict O hO
  letI : Algebra k O := f.toAlgebra
  haveI : IsAlgClosed (FractionRing O) :=
    IsAlgClosed.of_ringEquiv L (FractionRing O) (FractionRing.algEquiv O L).symm.toRingEquiv
  let x₀ : Fin N × Fin N → O := fun r => (1 : Matrix (Fin N) (Fin N) O) r.1 r.2
  have hx₀ : matrix_of_pairs x₀ = 1 := rfl
  obtain ⟨x, hx1, hx2⟩ := li k O (Fin N × Fin N) (fun q => (adjoin_image_eq_top_of_base_change F₀).coeff (I q))
    ((matrix_of_pairs (X : Fin N × Fin N → MvPolynomial (Fin N × Fin N) O)).det * (weighted_partial_coeff_matrix I (adjoin_image_eq_top_of_base_change F₀)).det) x₀ (by
      rw [map_mul, eva_110 exists_subst_hom_preserving_constant, exists_section_derivative_matrix exists_subst_hom_preserving_constant F₀ I x₀ hx₀, hx₀, (exists_subst_hom_preserving_constant s N O F₀).1, Matrix.det_one, one_mul]
      exact hu.mul hu)
  rw [eva_110 exists_subst_hom_preserving_constant] at hx2
  have h1 : IsUnit (matrix_of_pairs x).det := isUnit_of_mul_isUnit_left hx2
  have h2 : IsUnit (weighted_partial_coeff_matrix I (matrix_action_on_polynomial (matrix_of_pairs x) F₀)).det := isUnit_of_mul_isUnit_right hx2
  let g₀ : GL (Fin N) O := Matrix.GeneralLinearGroup.mk'' (matrix_of_pairs x) h1
  let g : GL (Fin N) L := Matrix.GeneralLinearGroup.map O.subtype g₀
  have hg : g.val = (matrix_of_pairs x).map O.subtype := rfl
  have hgi : (g⁻¹).val = (g₀⁻¹).val.map O.subtype := rfl
  have hsub : matrix_action_on_polynomial g.val (map O.subtype F₀) = map O.subtype (matrix_action_on_polynomial (matrix_of_pairs x) F₀) := by
    rw [hg]
    exact (((exists_subst_hom_preserving_constant s N O F₀).2.2.2.2.2.1 L O.subtype).1 (matrix_of_pairs x)).symm
  refine ⟨g, I, fun i j => ⟨?_, ?_⟩, fun q => ?_, ?_⟩
  · rw [hg]
    exact (matrix_of_pairs x i j).2
  · rw [hgi]
    exact ((g₀⁻¹).val i j).2
  · obtain ⟨c, hc⟩ := hx1 q
    refine ⟨c, ?_⟩
    rw [hsub, coeff_map, ← ev exists_subst_hom_preserving_constant, coeff_map, ← hc]
    rfl
  · rw [hsub, ((exists_subst_hom_preserving_constant s N O (matrix_action_on_polynomial (matrix_of_pairs x) F₀)).2.2.2.2.2.1 L O.subtype).2.2.1 I, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (O.valuation_eq_one_iff _).1 h2

end ProjectiveVarieties_1
