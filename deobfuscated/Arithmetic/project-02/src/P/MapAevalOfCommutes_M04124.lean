module
public import P.Bounded_M51105
public import P.MemIffCoeffEqZeroOfDegreeLt_M70592

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1
open MvPolynomial

private theorem map_aeval_of_commutes_1 {R A B σ : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (φ : A →+* B) (hφ : ∀ r, φ (algebraMap R A r) = algebraMap R B r)
    (g : σ → A) (P : MvPolynomial σ R) : φ (aeval g P) = aeval (fun s => φ (g s)) P := by
  rw [map_aeval, show φ.comp (algebraMap R A) = algebraMap R B from RingHom.ext hφ]
  rfl

private theorem aeval_vars_eq_map {F σ : Type*} [Field F] [CharZero F] (P : MvPolynomial σ ℚ) :
    aeval (X : σ → MvPolynomial σ F) P = map (algebraMap ℚ F) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [MvPolynomial.algebraMap_apply]
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P s hP => simp [hP]

theorem exists_power_series_solution_1 {ι F : Type} [Fintype ι] [Field F] (T : Finset ι)
    (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : w_arith.V.EffectiveForm_1.polynomial_coordinate_family_condition T ρ x) :
    ∃ w : ι → MvPowerSeries T F, (∀ l, MvPowerSeries.constantCoeff (w l) = x l) ∧
      (∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t) ∧
      ∀ i ∉ T, aeval w (ρ i) = 0 := by
  classical
  obtain ⟨house_zero_2, hinj⟩ := hx
  let eT : Fin T.card ≃ T := T.equivFin.symm
  let lie_adjoint_matrix : Fin (Fintype.card {i // i ∉ T}) ≃ {i // i ∉ T} := (Fintype.equivFin _).symm
  let e : Fin T.card ⊕ Fin (Fintype.card {i // i ∉ T}) ≃ ι :=
    (Equiv.sumCongr eT lie_adjoint_matrix).trans (Equiv.sumCompl (· ∈ T))
  have h_loc_6344 : ∀ s, e (Sum.inl s) = eT s := fun _ => rfl
  have heN : ∀ k, e (Sum.inr k) = lie_adjoint_matrix k := fun _ => rfl
  have h_loc_14281 : ∀ t : T, e.symm t = Sum.inl (eT.symm t) := fun t =>
    e.symm_apply_eq.mpr (by rw [h_loc_6344, Equiv.apply_symm_apply])
  let z : Fin T.card ⊕ Fin (Fintype.card {i // i ∉ T}) → F := x ∘ e
  have h_le_5623 : z ∘ e.symm = x := funext fun l => by simp [z]
  let f : Fin (Fintype.card {i // i ∉ T}) →
      MvPolynomial (Fin T.card ⊕ Fin (Fintype.card {i // i ∉ T})) F :=
    fun j => rename e.symm (map (algebraMap ℤ F) (ρ (lie_adjoint_matrix j)))
  have heval : ∀ g : MvPolynomial ι ℤ,
      eval z (rename e.symm (map (algebraMap ℤ F) g)) = aeval x g := by
    intro g
    rw [eval_rename, h_le_5623, ← aeval_map_algebraMap F x g]
    rfl
  have hz : ∀ j, eval z (f j) = 0 := fun j => by rw [heval]; exact house_zero_2 _ (lie_adjoint_matrix j).2
  have hentry : ∀ j k,
      eval z (pderiv (Sum.inr k) (f j)) = aeval x (pderiv (lie_adjoint_matrix k : ι) (ρ (lie_adjoint_matrix j))) := by
    intro j k
    have hk : (Sum.inr k : Fin T.card ⊕ Fin (Fintype.card {i // i ∉ T})) = e.symm (lie_adjoint_matrix k) := by
      rw [← heN, Equiv.symm_apply_apply]
    simp only [f]
    rw [hk, pderiv_rename e.symm.injective, pderiv_map, heval]
  have dif_105 : (Matrix.of fun i j => eval z (pderiv (Sum.inr j) (f i))).det ≠ 0 := by
    intro dif_105
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr dif_105
    let v : ι → F := fun l => if h : l ∈ T then 0 else u (lie_adjoint_matrix.symm ⟨l, h⟩)
    have h_loc_17048 : ∀ l ∈ T, v l = 0 := fun l hl => by simp [v, hl]
    have h_loc_22571 : ∀ s, v (eT s) = 0 := fun s => h_loc_17048 _ (eT s).2
    have h_loc_15454 : ∀ k, v (lie_adjoint_matrix k) = u k := fun k => by simp [v, (lie_adjoint_matrix k).2]
    have hsum : ∀ i ∉ T, ∑ l, v l * aeval x (pderiv l (ρ i)) = 0 := by
      intro i hi
      have h := congrFun hu (lie_adjoint_matrix.symm ⟨i, hi⟩)
      rw [← e.sum_comp, Fintype.sum_sum_type]
      simp only [h_loc_6344, heN, h_loc_22571, h_loc_15454, zero_mul, Finset.sum_const_zero, zero_add]
      simpa [Matrix.mulVec, dotProduct, hentry, mul_comm] using h
    exact hu0 (funext fun k => by rw [← h_loc_15454, hinj v h_loc_17048 hsum]; rfl)
  obtain ⟨φ, h_le_170, hφ⟩ := exists_implicit_functions_of_jacobian_ne_zero f z hz dif_105
  set a := Sum.elim
    (fun s => algebraMap F (MvPowerSeries (Fin T.card) F) (z (.inl s)) + MvPowerSeries.X s) φ
  have hconst : ∀ s, MvPowerSeries.constantCoeff (a s) = z s := by
    rintro (s | k)
    · simp [a, MvPowerSeries.algebraMap_apply]
    · simp [a, h_le_170]
  let scale_marked_residue_equiv := MvPowerSeries.renameEquiv F eT
  refine ⟨fun l => scale_marked_residue_equiv (a (e.symm l)), fun l => ?_, fun t => ?_, fun i hi => ?_⟩
  · simp [scale_marked_residue_equiv, MvPowerSeries.constantCoeff_rename, hconst, z]
  · change scale_marked_residue_equiv (a (e.symm t)) = _
    rw [h_loc_14281]
    simp [scale_marked_residue_equiv, a, z, h_loc_6344, MvPowerSeries.rename_X]
  · have h := hφ (lie_adjoint_matrix.symm ⟨i, hi⟩)
    simp only [f, Equiv.apply_symm_apply, aeval_rename, aeval_map_algebraMap F] at h
    have h_loc_9162 : aeval (fun l => scale_marked_residue_equiv (a (e.symm l))) (ρ i) =
        scale_marked_residue_equiv.toRingHom (aeval (a ∘ e.symm) (ρ i)) :=
      (map_aeval_of_commutes_1 (R := ℤ) scale_marked_residue_equiv.toRingHom (fun r => by simp) _ _).symm
    rw [h_loc_9162]
    exact (congrArg scale_marked_residue_equiv.toRingHom h).trans (map_zero _)

theorem formal_series_coordinate_lift {ι F : Type} [Field F] [CharZero F]
    (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (h_mem_1890 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (ρ i) = 0) :
    w_arith.V.EffectiveForm_1.Specialises_1 (fun l => algebraMap _ (FractionRing (MvPowerSeries T F)) (w l)) x ∧
      (∀ i ∉ T,
        aeval (fun l => algebraMap _ (FractionRing (MvPowerSeries T F)) (w l)) (ρ i) = 0) ∧
      AlgebraicIndependent ℚ
        (fun t : T => algebraMap _ (FractionRing (MvPowerSeries T F)) (w t)) := by
  set K := FractionRing (MvPowerSeries T F)
  have hinj : Function.Injective (algebraMap (MvPowerSeries T F) K) :=
    IsFractionRing.injective _ _
  have is_unit_of_matrix_base_change : ∀ P : MvPolynomial ι ℤ,
      aeval (fun l => algebraMap _ K (w l)) P = algebraMap _ K (aeval w P) := fun P =>
    (map_aeval_of_commutes_1 (algebraMap _ K) (fun r => by simp) w P).symm
  refine ⟨fun P hP => ?_, fun i hi => by rw [is_unit_of_matrix_base_change, hw i hi, map_zero], ?_⟩
  ·
    have hP' : aeval (fun l => algebraMap _ K (w l)) P = 0 := by
      convert hP using 3 <;> exact Subsingleton.elim _ _
    rw [is_unit_of_matrix_base_change, map_eq_zero_iff _ hinj] at hP'
    have h := map_aeval_of_commutes_1 (R := ℤ)
      (MvPowerSeries.constantCoeff : MvPowerSeries T F →+* F) (fun r => by simp) w P
    rw [hP', map_zero] at h
    rw [show (fun s => MvPowerSeries.constantCoeff (w s)) = x from funext hw0] at h
    convert h.symm using 3
  ·
    rw [algebraicIndependent_iff]
    intro P hP
    have h_loc_11869 : aeval (fun t : T => algebraMap _ K (w t)) P =
        algebraMap _ K (aeval (fun t : T => w t) P) :=
      (map_aeval_of_commutes_1 (algebraMap _ K) (fun r => RingHom.map_rat_algebraMap _ r) _ P).symm
    rw [h_loc_11869, map_eq_zero_iff _ hinj] at hP
    simp only [h_mem_1890] at hP
    set Q : MvPolynomial T F := aeval (fun t : T => C (x t) + X t) P with h_loc_22225
    have hQ : MvPolynomial.coeToMvPowerSeries.ringHom Q =
        aeval (fun t : T => algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t) P := by
      rw [h_loc_22225, map_aeval_of_commutes_1 _ (fun r => RingHom.map_rat_algebraMap _ r)]
      refine congrArg (fun g => aeval g P) (funext fun t => ?_)
      simp [MvPowerSeries.algebraMap_apply]
    rw [hP, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_eq_zero_iff] at hQ
    have hshift := map_aeval_of_commutes_1 (R := ℚ)
      (aeval (fun t : T => (X t - C (x t) : MvPolynomial T F))).toRingHom
      (fun r => RingHom.map_rat_algebraMap _ r) (fun t : T => (C (x t) + X t : MvPolynomial T F)) P
    rw [← h_loc_22225, hQ, map_zero] at hshift
    have h_loc_12602 : map (algebraMap ℚ F) P = 0 := by
      rw [← aeval_vars_eq_map]
      simpa [MvPolynomial.algebraMap_apply] using hshift.symm
    exact MvPolynomial.map_injective _ (algebraMap ℚ F).injective (h_loc_12602.trans (map_zero _).symm)

end Corollaries_1.GeneratedCotangent_1
