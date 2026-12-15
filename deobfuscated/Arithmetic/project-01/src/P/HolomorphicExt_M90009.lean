module
public import P.AevalCompAlgHom_M46970
public import P.ThetaCoordinateApply_M16806

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.equivariant_radial_contraction_condition
open MvPolynomial Matrix w_arith.AnalyticHypotheses

section Algebra
variable {n A : Type} [Fintype n] [DecidableEq n] [CommRing A]

theorem det_mul_eq_sum_update_row (N : Matrix n n A) (w : n → A) (k : n) :
    N.det * w k = ∑ j, (N.updateRow j w).det * N j k := by
  have h := congrFun (mulVec_cramer Nᵀ w) k
  simp only [mulVec, dotProduct, transpose_apply, cramer_apply, updateCol_transpose, det_transpose,
    Pi.smul_apply, smul_eq_mul] at h
  rw [← h]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem det_row_replacements (N B : Matrix n n A) :
    (Matrix.of fun i j => (N.updateRow j (B i)).det).det = B.det * N.det ^ (Fintype.card n - 1) := by
  have h : (Matrix.of fun i j => (N.updateRow j (B i)).det) = B * (adjugate Nᵀ)ᵀ := by
    ext i j
    rw [of_apply, mul_apply, ← det_transpose, ← updateCol_transpose, ← cramer_apply, cramer_eq_adjugate_mulVec]
    simp only [mulVec, dotProduct, transpose_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [h, det_mul, det_transpose, det_adjugate, det_transpose]

theorem aeval_weighted_homogeneous_scale_1 {σ : Type} {w : σ → ℕ} {P : MvPolynomial σ ℤ} {d : ℕ}
    (hP : P.IsWeightedHomogeneous w d) (κ : A) (y : σ → A) :
    aeval (fun i => κ ^ w i * y i) P = κ ^ d * aeval y P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw : Finsupp.weight w m = d := hP (mem_support_iff.mp hm)
  rw [aeval_monomial, aeval_monomial, ← hw, Finsupp.weight_apply]
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, smul_eq_mul]
  rw [show ∑ i ∈ m.support, w i * m i = ∑ i ∈ m.support, m i * w i from
    Finset.sum_congr rfl fun i _ => mul_comm _ _]
  ring

end Algebra

theorem aeval_int_comp_ring_hom_2 {σ S S' : Type} [CommRing S] [CommRing S'] [Algebra ℤ S] [Algebra ℤ S'] (h : S →+* S')
    (x : σ → S) (P : MvPolynomial σ ℤ) : aeval (h ∘ x) P = h (aeval x P) := by
  simp only [aeval_def]
  rw [eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

variable {g M : ℕ}

theorem holomorphic_ext_1 {F G : polynomial_index_space_1 g} (h : ∀ p : complex_coordinate_domain g, holomorphic_subalgebra.value_1 p F = holomorphic_subalgebra.value_1 p G) :
    F = G :=
  Subtype.ext (funext h)

theorem theta_constant_value (c : Der_100 g M) (p : complex_coordinate_domain g) :
    holomorphic_subalgebra.value_1 p (theta_constant M c) = p.1 none * theta_value_at_level M (matrix_of_coordinates p.1) c :=
  theta_coordinate_apply M c p

theorem eval_rank_index_polynomial (E : Fin g → Der_100 g M) (p : complex_coordinate_domain g) :
    holomorphic_subalgebra.value_1 p (rank_index_polynomial M E) = p.1 none ^ (g + 2) * theta_matrix_value M (matrix_of_coordinates p.1) E :=
  theta_matrix_polynomial_eval M E p

variable (T : FramedConeData g M)

theorem rho_eq_aeval_variables (P : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) : T.ρ P = aeval (fun l => T.ρ (X l)) P := by
  have h : T.ρ = (aeval fun l => T.ρ (X l)).toRingHom :=
    MvPolynomial.ringHom_ext (fun r => RingHom.congr_fun (RingHom.ext_int (T.ρ.comp C)
      ((aeval fun l => T.ρ (X l)).toRingHom.comp C)) r) fun l => by simp
  exact RingHom.congr_fun h P

variable {R : Der_100 g M → rank_condition_space g M → rank_condition_space g M → Der_100 g M →
  MvPolynomial (Option (Der_100 g M)) ℤ}

def rank_condition_polynomial_index (R : Der_100 g M → rank_condition_space g M → rank_condition_space g M → Der_100 g M →
    MvPolynomial (Option (Der_100 g M)) ℤ) (a : Der_100 g M) (e e' : rank_condition_space g M)
    (c : Der_100 g M) : polynomial_index_space_1 g :=
  aeval (fun o : Option (Der_100 g M) => o.elim (algebraMap ℂ (polynomial_index_space_1 g) (residue_character_component M)) (theta_constant M))
    (R a e e' c)

theorem rho_framed_relation (U : T.cone.A → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) (a : T.cone.θ) (e e' : (framed_cone_polynomial_condition T R U).E)
    (c : T.cone.θ) : T.ρ ((framed_cone_polynomial_condition T R U).R a e e' c) =
      algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (rank_condition_polynomial_index R (T.index_equiv_3 a) e e' (T.index_equiv_3 c)) := by
  change T.ρ (aeval _ (R (T.index_equiv_3 a) e e' (T.index_equiv_3 c))) = _
  unfold rank_condition_polynomial_index
  rw [← aeval_int_comp_ring_hom_2, ← aeval_int_comp_ring_hom_2]
  congr 2
  funext o
  cases o with
  | none => simp [T.map_root_1, IsScalarTower.algebraMap_apply ℂ (polynomial_index_space_1 g) (relative_polynomial g)]
  | some b => simp [T.map_X_inl]

theorem theta_eval_framed_relation {s : ℕ} (hR : iterated_rank_relation s R) (p : complex_coordinate_domain g) (a e e' c) :
    holomorphic_subalgebra.value_1 p (rank_condition_polynomial_index R a e e' c) = p.1 none ^ 3 *
      aeval (fun o : Option (Der_100 g M) => o.elim (residue_character_component M) (theta_value_at_level M (matrix_of_coordinates p.1)))
        (R a e e' c) := by
  show (holomorphic_subalgebra.value_1 p : polynomial_index_space_1 g →+* ℂ) (aeval _ _) = _
  rw [← aeval_int_comp_ring_hom_2, ← aeval_weighted_homogeneous_scale_1 ((hR a e e').1 c).2]
  congr 2
  funext o
  cases o with
  | none =>
    show holomorphic_subalgebra.value_1 p (algebraMap ℂ (polynomial_index_space_1 g) (residue_character_component M)) = p.1 none ^ 0 * residue_character_component M
    simp
  | some b =>
    show holomorphic_subalgebra.value_1 p (theta_constant M b) = p.1 none ^ 1 * theta_value_at_level M (matrix_of_coordinates p.1) b
    rw [theta_constant_value, pow_one]

end w_arith.AbelianHeights_1.GradedOperatorExpansion.equivariant_radial_contraction_condition
