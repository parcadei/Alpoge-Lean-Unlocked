module
public import P.AlgebraicIndependentIffRat_M57073
public import P.ExistsBoundedNatEvalNeZero_M78663
public import P.ExistsGramFormOfSmoothCoordinates_M47485
public import P.PointDerivationCoordinateSub_M62517
public import P.ExistsAnalyticInverseAdd_M16151

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial w_arith.V.EffectiveForm_1

namespace local_valuation_of_growth_duality

theorem alg_108 {C Ω α β : Type} [Field C] [Field Ω] [Algebra C Ω] {u : α → C} (w : β → Ω) {m : ℕ} {x : C}
    (h : Alg_102 m u x) : Alg_102 m (Sum.elim (fun i => algebraMap C Ω (u i)) w) (algebraMap C Ω x) := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨rename (Option.map Sum.inl) H, fun h0 => hH (rename_injective _ (Option.map_injective Sum.inl_injective)
    (by rw [h0, map_zero])), hb.rename _, ?_⟩
  rw [aeval_rename]
  have e : ((fun o : Option (α ⊕ β) => o.elim (algebraMap C Ω x) (Sum.elim (fun i => algebraMap C Ω (u i)) w)) ∘
      Option.map Sum.inl) = algebraMap C Ω ∘ fun o : Option α => o.elim x u := by
    funext o
    cases o <;> rfl
  rw [e, aeval_algebraMap_apply, hz, map_zero]

theorem theta_iterate_bound {G G' : ℕ → ℕ} (h : theta_locus_at 1 G G') (g : ℕ) : G^[4] (2 * g) ≤ G' g := by
  have hG := h.1
  have h2 : 2 * g ≤ G g := by
    have h1 := hG.2 g
    have h3 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  calc G^[4] (2 * g) ≤ G^[4] (G g) := hG.iterate_le_size_add_mul le_rfl h2
    _ = G^[5] g := (Function.iterate_succ_apply G 4 g).symm
    _ ≤ G^[G^[99] g] g := hG.iterate_le_size_add_mul (by have := hG.add_le_iterate_succ_of_le_iterate_2 99 g; omega) le_rfl
    _ ≤ G' g := by simpa only [Function.iterate_one, jump_1] using h.2 g

end local_valuation_of_growth_duality

open local_valuation_of_growth_duality in
theorem place_bound_holds_1 : local_valuation_of_growth_duality := by
  intro hsub dependent_of_height_axioms G G' blo_104 hT h_lt_654 S g θ hS Ω C _ _ _ _ _ _ _ _ _ _ _ _ _ P o ξ Γ
  have hG : Num_100 G := blo_104.1
  have hL : Pol_100.EquivariantRadialContraction G := hT.1
  have hle : G^[4] (2 * g) ≤ G' g := theta_iterate_bound blo_104 g
  have hmono : ∀ i j, i ≤ j → G^[i] (2 * g) ≤ G^[j] (2 * g) := fun i j hij => hG.iterate_le_size_add_mul hij le_rfl
  obtain ⟨Q, η, hη, hQ, h_loc_22427, hspec⟩ := SmoothHomogeneousPresentation.FieldPointCoordinateData.prime_ideal_base_change_bound S hG h_lt_654 Γ
  obtain ⟨t, ht⟩ := SmoothHomogeneousPresentation.FieldPointCoordinateData.exists_gram_form_of_smooth_coordinates S Γ
  obtain ⟨H, hH, h_mem_412⟩ := SmoothHomogeneousPresentation.FieldPointCoordinateData.fiber_difference_base_change S hsub dependent_of_height_axioms Γ t ht hη hQ hspec
  have wed_100 : AlgebraicIndependent ℚ (Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => ξ t) :=
    Γ.basis.1
  have hgm : g ≤ G^[2] (2 * g) := (by omega : g ≤ 2 * g).trans (hG.le_iterate_of_growth 2 _)
  have h_loc_24765 : ∀ l, Alg_102 (G^[2] (2 * g)) (Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => ξ t)
      (ξ l) := fun l => (Γ.size l).mono hgm
  have hQs := S.G.base_change_compatibility_map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) hQ
  have h_loc_21520 : ∀ l, Alg_102 (G^[2] (2 * g)) (Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => ξ t)
      (IsScalarTower.toAlgHom S.k C Ω (η l)) := fun l => alg_108 _ (h_loc_22427 l)
  obtain ⟨o', z, hz, h_loc_873, hzs⟩ :=
    S.compatible_point_coordinates hL.exists_bounded_rational_representation hgm hS wed_100 Γ.is_unit_of_invertible_change hQs h_loc_24765 h_loc_21520
  have hcard : Fintype.card (Fin Γ.a ⊕ Γ.T) ≤ G (G^[2] (2 * g)) ∧ S.r + 1 ≤ G (G^[2] (2 * g)) := by
    have h0 := Γ.card
    have h1 : Γ.T.card ≤ S.r + 1 := by simpa using Finset.card_le_univ Γ.T
    have h3 : 2 * g ≤ G (G^[2] (2 * g)) := hG.le_iterate_of_growth 3 (2 * g)
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    omega
  obtain ⟨T', h_arg_6522, h_arg_7260⟩ := S.exists_finite_algebraic_coordinates hL.dependent hG wed_100 hcard.1 z hcard.2 hzs
  refine ⟨Q, η, H, _, o', z, T', hη, hQ, fun l => (h_loc_22427 l).mono ((hmono 2 4 (by norm_num)).trans hle), hspec, rfl,
    hH, h_mem_412, hz, h_loc_873, (S.algebraic_independent_iff_rat _).2 h_arg_6522, fun l => (h_arg_7260 l).mono (le_of_eq_of_le ?_ hle)⟩
  rfl

end Corollaries_1.LogCotangent_1
