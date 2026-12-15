import P.Value_M61093
import P.ExistsHomogeneousExtension_M06486

noncomputable section
namespace ExplicitBounds_1.ArithmeticCoordinates.absolute_value_condition_12
open w_arith
open D Polynomial

variable {F : Type} [Field F]

private theorem atlas_endomorphism_evaluation {K : Type} [Field K] (P : OrthogonalTripotentDecomposition K) (s : K) :
    (atlas_endomorphism P).eval s = MvPolynomial.eval ![1, s] P := by
  have key : (Polynomial.evalRingHom s).comp atlas_endomorphism = MvPolynomial.eval ![1, s] := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [atlas_endomorphism]
    · intro i
      fin_cases i <;> simp [atlas_endomorphism]
  exact RingHom.congr_fun key P

private theorem aeval_ternary_specialization {K : Type} [Field K] (g : Fin 2 → OrthogonalTripotentDecomposition K) (v : Fin 2 → K) (P : OrthogonalTripotentDecomposition K) :
    MvPolynomial.eval v (MvPolynomial.aeval g P) =
        MvPolynomial.eval (fun i => MvPolynomial.eval v (g i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, hp]

theorem homogeneous_vanishing_on_projective_roots {D : ℕ} {Δ Φ : OrthogonalTripotentDecomposition F} (hΔ : Δ.IsHomogeneous D) (h_ne_zero_829 : Δ ≠ 0)
    (hz : ∀ x z : AlgebraicClosure F, x ≠ 0 ∨ z ≠ 0 →
      MvPolynomial.eval ![x, z] (MvPolynomial.map (algebraMap F _) Δ) = 0 →
        MvPolynomial.eval ![x, z] (MvPolynomial.map (algebraMap F _) Φ) ≠ 0)
    {h : OrthogonalTripotentDecomposition F} (h1 : h ∣ Δ) (h2 : h ∣ Φ) : h.totalDegree = 0 := by
  by_contra exists_weighted_homogeneous_monic_relation
  have hinj : Function.Injective (MvPolynomial.map (σ := Fin 2)
      (algebraMap F (AlgebraicClosure F))) :=
    MvPolynomial.map_injective _ (algebraMap F (AlgebraicClosure F)).injective
  set Δ' := MvPolynomial.map (algebraMap F (AlgebraicClosure F)) Δ with h_loc_21985
  set Φ' := MvPolynomial.map (algebraMap F (AlgebraicClosure F)) Φ with h_analytic_55
  set h' := MvPolynomial.map (algebraMap F (AlgebraicClosure F)) h with hh'
  have h_ne_zero_1057 : Δ' ≠ 0 := fun h0 => h_ne_zero_829 (hinj (by rw [← h_loc_21985, h0, map_zero]))
  have h_loc_7323 : Δ'.IsHomogeneous D := hΔ.map _
  have h_ne_zero_111 : atlas_endomorphism Δ' ≠ 0 := fun h0 =>
    h_ne_zero_1057 (homogeneous_ext_of_atlas_eq h_loc_7323 (MvPolynomial.isHomogeneous_zero _ _ D) (by rw [h0, map_zero]))
  obtain ⟨c, hc⟩ : ∃ c, (atlas_endomorphism Δ').eval c ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h_ne_zero_111 (Polynomial.funext fun r => by simp [hc r])
  rw [atlas_endomorphism_evaluation] at hc
  set g : Fin 2 → OrthogonalTripotentDecomposition (AlgebraicClosure F) :=
    ![MvPolynomial.X 1, MvPolynomial.X 0 + MvPolynomial.C c * MvPolynomial.X 1] with hg
  have hlo_120 : ∀ P : OrthogonalTripotentDecomposition (AlgebraicClosure F),
      MvPolynomial.aeval ![MvPolynomial.X 1 - MvPolynomial.C c * MvPolynomial.X 0, MvPolynomial.X 0]
        (MvPolynomial.aeval g P) = P := by
    intro P
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    conv_rhs => rw [← MvPolynomial.aeval_X_left_apply P]
    congr 2
    funext i
    fin_cases i <;> simp [hg]
  have hgh : ∀ i, (g i).IsHomogeneous 1 := by
    intro i
    fin_cases i
    · exact MvPolynomial.isHomogeneous_X _ _
    · exact (MvPolynomial.isHomogeneous_X _ _).add (MvPolynomial.isHomogeneous_C_mul_X _ _)
  have h_loc_23582 : (MvPolynomial.aeval g Δ').IsHomogeneous (1 * D) := h_loc_7323.aeval g hgh
  have hei_103 : MvPolynomial.eval ![0, 1] (MvPolynomial.aeval g Δ') ≠ 0 := by
    have com_102 : (fun i => MvPolynomial.eval ![0, 1] (g i)) = ![1, c] := by
      funext i
      fin_cases i <;> simp [hg]
    rw [aeval_ternary_specialization, com_102]
    exact hc
  have hdvd : MvPolynomial.aeval g h' ∣ MvPolynomial.aeval g Δ' :=
    map_dvd _ (map_dvd (MvPolynomial.map (algebraMap F (AlgebraicClosure F))) h1)
  have hpos : (MvPolynomial.aeval g h').totalDegree ≠ 0 := by
    intro h0
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h0
    have is_unit_of_matrix_base_change : h' = MvPolynomial.C ((MvPolynomial.aeval g h').coeff 0) := by
      rw [← hlo_120 h', h0]
      simp
    have hC : h = MvPolynomial.C (h.coeff 0) := hinj (by
      rw [← hh', is_unit_of_matrix_base_change, MvPolynomial.map_C]
      congr 1
      simpa [hh', MvPolynomial.coeff_map] using
          (congrArg (fun p : OrthogonalTripotentDecomposition (AlgebraicClosure F) => p.coeff 0) is_unit_of_matrix_base_change).symm)
    exact exists_weighted_homogeneous_monic_relation (by rw [hC, MvPolynomial.totalDegree_C])
  have hle := total_degree_le_specialized_degree h_loc_23582 hei_103 hdvd
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (atlas_endomorphism (MvPolynomial.aeval g h')) (fun hd => by
    have h0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.2 hd.le
    omega)
  have exists_ad_nilpotent_eigenvector_of_row_pairings : (fun i => MvPolynomial.eval ![1, t] (g i)) = ![t, 1 + c * t] := by
    funext i
    fin_cases i <;> simp [hg]
  have house_zero_2 : MvPolynomial.eval ![t, 1 + c * t] h' = 0 := by
    rw [← exists_ad_nilpotent_eigenvector_of_row_pairings, ← aeval_ternary_specialization, ← atlas_endomorphism_evaluation]
    exact ht
  have hnz : t ≠ 0 ∨ 1 + c * t ≠ 0 := by
    by_cases exc_101 : t = 0
    · right
      simp [exc_101]
    · exact Or.inl exc_101
  obtain ⟨q, hq⟩ := h1
  obtain ⟨r, hr⟩ := h2
  refine hz t (1 + c * t) hnz ?_ ?_
  · rw [h_loc_21985, hq, map_mul, map_mul, ← hh', house_zero_2, zero_mul]
  · rw [h_analytic_55, hr, map_mul, map_mul, ← hh', house_zero_2, zero_mul]

end ExplicitBounds_1.ArithmeticCoordinates.absolute_value_condition_12
