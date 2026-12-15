module
public import P.AlgebraicIndependentIffRat_M57073

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial w_arith.V.EffectiveForm_1

namespace valued_point_condition

private theorem aeval_option_algebra_map {E L τ : Type} [CommRing E] [CommRing L] [Algebra E L] {m : ℕ} {e : E}
    (h : Exceptional_1 m fun _ : Unit => e) (y : τ → L) : Alg_102 m y (algebraMap E L e) := by
  obtain ⟨μ, hμ, hb, hz⟩ := h
  refine ⟨rename (fun _ : Unit => (none : Option τ)) μ, fun h => hμ ?_, hb.rename _, ?_⟩
  · exact rename_injective _ (fun a b _ => Subsingleton.elim a b) (by rw [h, map_zero])
  · rw [aeval_rename]
    have : ((fun o : Option τ => o.elim (algebraMap E L e) y) ∘ fun _ : Unit => (none : Option τ)) =
        algebraMap E L ∘ fun _ => e := rfl
    rw [this, aeval_algebraMap_apply, hz, map_zero]

theorem polynomial_root_size_bound {G : ℕ → ℕ} (hG : Num_100 G) (hT : GrowthDualityHypotheses G) (hRS : alg_size_bound_of_polynomial_root G) {S : SmoothHomogeneousPresentation} {g : ℕ} {θ : S.k}
    (hS : S.homogeneous_chart_data g θ) {Ω C : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] [Field C] [Algebra C Ω] {P : S.G.FieldValuedPoint Ω} {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω} (Γ : S.FieldPointCoordinateData g θ P o ξ C) {s : S.G.FieldValuedPoint S.E} {distinguished_filtration : Fin (S.r + 1) → S.E}
    (hs : s.BaseChangeCompatibility distinguished_filtration) (uniform_points_of_torsion_orbit_sum : ∀ l, Exceptional_1 (G^[4] g) fun _ : Unit => distinguished_filtration l) {h_loc_18639 : Fin (S.r + 1)}
    {x : Fin (S.r + 1) → Ω} (hx : (P - S.const Ω s).BaseChangeCompatibility x) (hxo : x h_loc_18639 = 1)
    (R : Polynomial (MvPolynomial (Fin (S.r + 1)) ℤ)) (hR : height_polynomial_bound (G^[2] g) R)
    (hlo_118 : aeval x R.leadingCoeff ≠ 0) {z : Ω} (hz : R.eval₂ (aeval x).toRingHom z = 0)
    (hzC : IsAlgebraic (gen fun i => algebraMap C Ω (Γ.u i)) z) :
    Alg_102 (G^[19] g) (fun i => algebraMap C Ω (Γ.u i)) z := by
  classical
  have log_height_rat_cast_le_1 : Pol_100.is_adapted_family G := hT.1.2.1
  set u' : Fin Γ.a → Ω := fun i => algebraMap C Ω (Γ.u i)
  set v : Fin Γ.a ⊕ Γ.T → Ω := Sum.elim u' fun t : Γ.T => ξ t with hv'
  have wed_100 : AlgebraicIndependent ℚ v := Γ.basis.1
  have hcard := Γ.card
  have hTcard : Γ.T.card ≤ S.r + 1 := by simpa using Finset.card_le_univ Γ.T
  have hmono : ∀ i j, i ≤ j → G^[i] g ≤ G^[j] g := fun i j hij => hG.iterate_le_size_add_mul hij le_rfl
  have hg : ∀ i, g ≤ G^[i] g := fun i => hG.le_iterate_of_growth i g
  have h_le_329 := S.G.base_change_compatibility_map S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) hs
  obtain ⟨-, w, -, hw, hws⟩ := S.compatible_point_coordinates log_height_rat_cast_le_1 (hg 4) hS wed_100 Γ.is_unit_of_invertible_change h_le_329
    (fun l => (Γ.size l).mono (hg 4)) fun l => by
      simpa using aeval_option_algebra_map (L := Ω) (uniform_points_of_torsion_orbit_sum l) v
  obtain ⟨c, hc, hxw⟩ := hw.exists_nonzero_smul_of_common_image hx
  have hw0 : w h_loc_18639 ≠ 0 := by
    intro h0
    have := congrFun hxw h_loc_18639
    simp [h0, hxo] at this
  have hxl : ∀ l, x l = w l / w h_loc_18639 := by
    intro l
    have h1 := congrFun hxw l
    have h2 := congrFun hxw h_loc_18639
    simp only [Pi.smul_apply, smul_eq_mul, hxo] at h1 h2
    rw [h1, eq_div_iff hw0]
    linear_combination (-(w l)) * h2
  have h_loc_19801 : 1 ≤ G^[5] g := (by omega : 1 ≤ g).trans (hg 5)
  have hxs : ∀ l, Alg_102 (G^[6] g) v (x l) := by
    intro l
    have := SmoothHomogeneousPresentation.bounded_quotient_algebraic_size log_height_rat_cast_le_1 wed_100 w hws (a := X l) (b := X h_loc_18639) ((degree_coeff_bound_variable l).mono h_loc_19801)
      ((degree_coeff_bound_variable h_loc_18639).mono h_loc_19801) (by simpa using hw0)
    rw [hxl l, show G^[6] g = G (G^[5] g) from Function.iterate_succ_apply' G 5 g]
    simpa using this
  have hcoeff : ∀ k, Alg_102 (G^[7] g) v (aeval x (R.coeff k)) := by
    intro k
    have := SmoothHomogeneousPresentation.bounded_quotient_algebraic_size log_height_rat_cast_le_1 wed_100 x hxs ((hR.2 k).mono (hmono 2 6 (by norm_num))) (bounded_of_variable_or_constant _)
      (by simp)
    rw [show G^[7] g = G (G^[6] g) from Function.iterate_succ_apply' G 6 g]
    simpa using this
  let E : FinitelyIndexedField := { K := Ω, τ := Fin Γ.a ⊕ Γ.T, y := v, indep := wed_100 }
  have h_loc_22474 : Fintype.card (Fin Γ.a ⊕ Γ.T) ≤ G^[7] g := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    have := hg 7
    omega
  have h_ne_zero_650 : R.map (aeval x).toRingHom ≠ 0 := by
    intro h0
    apply hlo_118
    have := congrArg (fun p => Polynomial.coeff p R.natDegree) h0
    simpa [Polynomial.coeff_map] using this
  have hzs : Alg_102 (G^[8] g) v z := by
    have := hRS E (G^[7] g) (R.map (aeval x).toRingHom) z h_loc_22474 h_ne_zero_650
      ((Polynomial.natDegree_map_le).trans (hR.1.trans (hmono 2 7 (by norm_num))))
      (fun i => by simpa [Polynomial.coeff_map] using hcoeff i) (by rw [Polynomial.eval_map]; exact hz)
    rwa [show G^[8] g = G (G^[7] g) from Function.iterate_succ_apply' G 7 g]
  have hui : ∀ i, Alg_102 (G^[8] g) v (u' i) := by
    intro i
    refine ⟨X none - X (some (Sum.inl i)), sub_ne_zero.2 fun h => by simpa using X_injective h, ?_, by simp [hv']⟩
    have h2 : 2 ≤ G^[8] g := by
      rw [Function.iterate_succ_apply']
      exact ((by omega : 2 ≤ G^[7] g + 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 _)
    exact ((degree_coeff_bound_variable _).fg_adjoin_and_is_transcendence_basis (degree_coeff_bound_variable _)).mono h2
  have h_linIndep_45 := hT.1.2.2.1 E (G^[8] g) (Option (Fin Γ.a)) (fun o => o.elim z u')
    ⟨(h_loc_22474.trans (hmono 7 8 (by norm_num))), by
      rw [Fintype.card_option, Fintype.card_fin]
      have := hg 8
      omega, fun o => by
      rcases o with _ | i
      · exact hzs
      · exact hui i⟩
    (fun hind => (AlgebraicIndependent.option_iff.1 hind).2
      (IntermediateField.isAlgebraic_adjoin_iff.1 hzC))
  exact Exceptional_1.mono ((show G (G^[8] g) = G^[9] g from (Function.iterate_succ_apply' G 8 g).symm) ▸
    hmono 9 19 (by norm_num)) h_linIndep_45

end valued_point_condition

end Corollaries_1.LogCotangent_1
