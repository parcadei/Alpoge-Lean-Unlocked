module
public import P.NonzeroCoeffVanishingCriterion_M13269

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open MvPolynomial Matrix Height
open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 (projective_point_field_condition coefficient_height)
open Fintype (card)

namespace coordinate_projection_bound

theorem coefficient_height_rename_1 {σ τ : Type} (E : σ ≃ τ) (P : MvPolynomial σ ℤ) :
    coefficient_height (rename E P) = coefficient_height P := by
  classical
  unfold coefficient_height
  rw [support_rename_of_injective E.injective, Finset.sum_image]
  · exact Finset.sum_congr rfl fun d _ => by rw [coeff_rename_mapDomain _ E.injective]
  · intro a _ b _ h
    exact Finsupp.mapDomain_injective E.injective h

theorem total_degree_rename_equiv {σ τ : Type} (E : σ ≃ τ) (P : MvPolynomial σ ℤ) :
    (rename E P).totalDegree = P.totalDegree := by
  rw [← renameEquiv_apply ℤ E, totalDegree_renameEquiv]

theorem projective_point_condition_rename {σ τ : Type} (E : σ ≃ τ) {X b : ℕ} {P : MvPolynomial σ ℤ}
    (h : projective_point_field_condition X b P) : projective_point_field_condition X b (rename E P) :=
  ⟨(total_degree_rename_equiv E P).le.trans h.1, (coefficient_height_rename_1 E P).le.trans h.2⟩

theorem coeff_rename_equiv {σ τ : Type} (E : σ ≃ τ) (P : MvPolynomial σ ℤ) (d : τ →₀ ℕ) :
    (rename E P).coeff d = P.coeff (Finsupp.mapDomain E.symm d) := by
  conv_lhs => rw [show d = Finsupp.mapDomain E (Finsupp.mapDomain E.symm d) by
    rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]]
  exact coeff_rename_mapDomain _ E.injective _ _

theorem bounded_correspondence_reindex {σ τ : Type} (E : σ ≃ τ) {κ m : ℕ} {J : ℝ} {t : τ → ℚ}
    (h : w_arith.exists_symplectic_action_with_shift.Core.Bou_100 κ m J t) : w_arith.exists_symplectic_action_with_shift.Core.Bou_100 κ m J (t ∘ E) := by
  obtain ⟨H, hH, ⟨hd, hc⟩, ht⟩ := h
  refine ⟨rename E.symm H, fun h0 => hH (rename_injective _ E.symm.injective (by simpa using h0)),
    ⟨(total_degree_rename_equiv E.symm H).le.trans hd, fun a => ?_⟩, ?_⟩
  · rw [coeff_rename_equiv]
    exact hc _
  · have hc : (t ∘ E) ∘ E.symm = t := by
      funext i
      simp
    rw [aeval_rename, hc, ht]

theorem aeval_pderiv_rename_subtype {ι ι' : Type} (E : ι ≃ ι') (x : ι → ℚ) (P : MvPolynomial ι ℤ) (l : ι) :
    aeval (x ∘ E.symm) (pderiv (E l) (rename E P)) = aeval x (pderiv l P) := by
  have hc : (x ∘ E.symm) ∘ E = x := by
    funext i
    simp
  rw [pderiv_rename E.injective, aeval_rename, hc]

theorem finite_place_vector_of_reindex {ι ι' : Type} (E : ι ≃ ι') {q : ℕ} {x v : ι → ℚ}
    (h : One.finite_place_vector_condition q (x ∘ E.symm) (v ∘ E.symm)) : One.finite_place_vector_condition q x v := by
  obtain ⟨c, hc, hl⟩ := h
  exact ⟨c, hc, fun l => by simpa using hl (E l)⟩

theorem matrix_coordinate_bound_reindex {σ σ' ι ι' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ']
    [DecidableEq σ'] (e : σ ≃ σ') (E : ι ≃ ι') {x : ι → ℚ} {V : Matrix σ ι ℚ} {G : ℝ}
    (h : One.matrix_coordinate_bound x V G) : One.matrix_coordinate_bound (x ∘ E.symm) (V.submatrix e.symm E.symm) G := by
  obtain ⟨S, o, o', hS, hG, hC⟩ := h
  refine ⟨S, o, o', hS, hG, fun C analytic_geometry => ?_⟩
  have dif_105 : (C.submatrix e e).det = C.det := det_submatrix_equiv_self e C
  have hmul : C * V.submatrix e.symm E.symm = (C.submatrix e e * V).submatrix e.symm E.symm := by
    rw [← submatrix_mul_equiv _ _ _ e.symm]
    congr 1
    ext a b
    simp
  obtain ⟨h1, h2⟩ := hC (C.submatrix e e) (by rwa [dif_105])
  refine ⟨fun q hq => dif_105 ▸ h1 q fun a => finite_place_vector_of_reindex E ?_, fun hb => dif_105 ▸ h2 fun a l => ?_⟩
  · have := hq (e a)
    rw [hmul] at this
    convert this using 1
    funext l
    simp
  · have := hb (e a) (E l)
    rw [hmul] at this
    simpa using this

end coordinate_projection_bound

open coordinate_projection_bound in
theorem coordinate_projection_bound_holds : coordinate_projection_bound := by
  intro K k g κ m T hT σ ν _ _ _ _ X ρ x V J hs hr hK hX hρ h_loc_2086 hx hV h_ne_131 blo_104 hh hL
  obtain ⟨e⟩ : Nonempty (σ ≃ Fin (card σ)) := ⟨Fintype.equivFin σ⟩
  obtain ⟨e'⟩ : Nonempty (ν ≃ Fin (card ν)) := ⟨Fintype.equivFin ν⟩
  let E : σ ⊕ ν ≃ Fin (card σ) ⊕ Fin (card ν) := Equiv.sumCongr e e'
  have hxE : (x ∘ E.symm) ∘ E = x := by
    funext l
    simp
  have key := hT (card σ) (card ν) X (fun i => rename E (ρ (e'.symm i))) (x ∘ E.symm)
    (V.submatrix e.symm E.symm) J hs hr hK hX
    (fun i => ⟨projective_point_condition_rename E (hρ _).1, by rw [aeval_rename, hxE]; exact (hρ _).2⟩) ?_
    (fun l => hx _) ⟨fun a b => ?_, fun a i => ?_⟩ blo_104 ?_ (matrix_coordinate_bound_reindex e E hL)
  · convert bounded_correspondence_reindex e key using 2
    funext a
    simp [E]
  · unfold w_arith.V.CoprimeSumHypotheses.complement_jacobian at h_loc_2086 ⊢
    rw [AlgHom.map_det] at h_loc_2086 ⊢
    rw [← det_reindex_self e'] at h_loc_2086
    convert h_loc_2086 using 2
    ext i j
    have hj : (Sum.inr j : Fin (card σ) ⊕ Fin (card ν)) = E (.inr (e'.symm j)) := by simp [E]
    simp only [AlgHom.mapMatrix_apply, map_apply, of_apply, reindex_apply, submatrix_apply]
    rw [hj, aeval_pderiv_rename_subtype]
  · simp [E, hV, e.symm.injective.eq_iff]
  · rw [← h_ne_131 (e.symm a) (e'.symm i)]
    refine Fintype.sum_equiv E.symm _ _ fun l => ?_
    rw [submatrix_apply, ← aeval_pderiv_rename_subtype E x _ (E.symm l), Equiv.apply_symm_apply]
  · exact (Fintype.sum_equiv E.symm _ _ fun l => rfl).trans_le hh

end w_arith.V.number_field_polynomial_2
