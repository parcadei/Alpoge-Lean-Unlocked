import P.CutOutInWeight_M09808
import P.ResidueCongrMul_M50120

namespace w_arith.IntermediateFieldIndependence_2.Pair.ValuationExtension_11

open IntermediateField w_arith.IntermediateFieldIndependence_2

def conjugate_derivation_4 {A : Type} [CommRing A] (g : A ≃+* A) (d : Derivation ℤ A A) :
    Derivation ℤ A A where
  toFun x := g.symm (d (g x))
  map_add' x y := by simp
  map_smul' n x := by simp
  map_one_eq_zero' := by simp
  leibniz' x y := by simp [Derivation.leibniz, smul_eq_mul]

theorem conjugate_derivation_apply {A : Type} [CommRing A] (g : A ≃+* A) (d : Derivation ℤ A A) (x : A) :
    conjugate_derivation_4 g d x = g.symm (d (g x)) := rfl

theorem derivation_mem_simple_adjoin {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (t : Ω)
    (d : Derivation ℤ Ω Ω) (ht : d t ∈ L⟮t⟯) (hL : ∀ c : L, d (algebraMap L Ω c) ∈ L⟮t⟯) {y : Ω}
    (hy : y ∈ L⟮t⟯) :
    d y ∈ L⟮t⟯ := by
  refine IntermediateField.adjoin_induction L (p := fun y _ => d y ∈ L⟮t⟯) ?_ ?_ ?_ ?_ ?_ hy
  · intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact ht
  · exact hL
  · intro x y _ _ hx hy
    rw [map_add]
    exact add_mem hx hy
  · intro x hx' hx
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx') 2)) hx
  · intro x y hx' hy' hx hy
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

theorem derivation_commutes_with_aut_1 {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} (hB : TrivialPolynomialReduction L t)
    (hX : intermediate_polynomial_condition_1) (d : Derivation ℤ Ω Ω) (hd : ∀ y ∈ L⟮t⟯, d y ∈ L⟮t⟯) (g : Ω ≃+* Ω)
    (hg : ∀ y ∈ L⟮t⟯, g y = y) (c : Ω) : d (g c) = g (d c) := by
  have : CharZero L := hB.char
  have := hB.alg
  let bounded_complexity_of_uniform_implication : Derivation ℤ L⟮t⟯ L⟮t⟯ :=
    { toFun := fun y => ⟨d y, hd y y.2⟩
      map_add' := fun x y => by ext; simp
      map_smul' := fun n x => by ext; simp
      map_one_eq_zero' := by ext; simp
      leibniz' := fun x y => by ext; simp [Derivation.leibniz] }
  obtain ⟨A, -, huniq⟩ := hX L⟮t⟯ Ω bounded_complexity_of_uniform_implication
  have h1 : d = A := huniq d fun y => rfl
  have h2 : conjugate_derivation_4 g d = A := huniq (conjugate_derivation_4 g d) fun y => by
    change g.symm (d (g y)) = d y
    rw [hg y y.2, RingEquiv.symm_apply_eq, hg _ (hd y y.2)]
  have h3 := congrArg (fun D : Derivation ℤ Ω Ω => D c) (h2.trans h1.symm)
  simp only [conjugate_derivation_apply, RingEquiv.symm_apply_eq] at h3
  exact h3

section Frame

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F]

def conjugate_derivation_2 (X : Frame Ω F) (j : F ≃+* F) (τ : Ω ≃+* Ω)
    (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (τ c)) : Derivation Ω F F where
  toFun f := j (X.D (j.symm f))
  map_add' x y := by simp
  map_smul' c f := by
    have hc : j.symm (algebraMap Ω F c) = algebraMap Ω F (τ.symm c) := by
      rw [RingEquiv.symm_apply_eq, hj, RingEquiv.apply_symm_apply]
    simp only [Algebra.smul_def, map_mul, hc, RingHom.id_apply]
    rw [← Algebra.smul_def, X.D.map_smul, Algebra.smul_def, map_mul, hj, RingEquiv.apply_symm_apply]
  map_one_eq_zero' := by simp
  leibniz' x y := by simp [Derivation.leibniz, smul_eq_mul]

theorem derivation_commutes_embedding (hO : interpolation_polynomial_extension_condition) (X : Frame Ω F) (j : F ≃+* F) (τ : Ω ≃+* Ω)
    (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (τ c)) (hx : j X.x = X.x) (f : F) :
    X.D (j f) = j (X.D f) := by
  have hx' : j.symm X.x = X.x := by rw [RingEquiv.symm_apply_eq, hx]
  have h := hO Ω F X.D (conjugate_derivation_2 X j τ hj) X.x X.hD
  have h1 : conjugate_derivation_2 X j τ hj X.x = 1 := by
    change j (X.D (j.symm X.x)) = 1
    rw [hx', X.hD, map_one]
  rw [h1, one_smul] at h
  have h2 := congrArg (fun D : Derivation Ω F F => D (j f)) h
  rw [← h2]
  change j (X.D (j.symm (j f))) = j (X.D f)
  rw [RingEquiv.symm_apply_apply]

theorem map_mem_graded_piece (hw : Bou_101) (X : Frame Ω F) (j : F ≃+* F) (τ : Ω ≃+* Ω)
    (hj : ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (τ c)) (hx : j X.x = X.x) (n : ℤ) {q : F}
    (hq : q ∈ X.R n 0) : j q ∈ X.R n 0 := by
  have hj' : ∀ c, j.symm (algebraMap Ω F c) = algebraMap Ω F (τ.symm c) := fun c => by
    rw [RingEquiv.symm_apply_eq, hj, RingEquiv.apply_symm_apply]
  let φ : SemilinearFieldEquiv Ω F F := ⟨j, τ, hj⟩
  let ψ : SemilinearFieldEquiv Ω F F := ⟨j.symm, τ.symm, hj'⟩
  unfold Frame.R at hq ⊢
  rw [hw.algebraic_extension_condition_1] at hq ⊢
  intro P'
  set P := P'.eventually_siegel_family_estimate ψ
  have hP : P.eventually_siegel_family_estimate φ = P' := by
    apply Place_1.function_ext
    ext a
    simp [P, φ, ψ, Place_1.eventually_siegel_family_estimate, ValuationSubring.mem_comap]
  have h_loc_11950 : ∀ f, P'.valuation_pow_degree_le_of_total_degree_le (j f) = P.valuation_pow_degree_le_of_total_degree_le f := fun f => by
    rw [← hP]
    exact (hw.intermediate_algebra_condition Ω F F φ P f).1
  have hz : P'.valuation_pow_degree_le_of_total_degree_le (j P.exists_bounded_homogeneous_reduction) = 1 := by rw [h_loc_11950, P.rec_101 hw.algebraic_extension_condition_3]
  have hK : X.K P' = X.K P := by
    rw [hw.field_extension_condition_11 Ω F X P' _ hz, hw.field_extension_condition_11 Ω F X P _ (P.rec_101 hw.algebraic_extension_condition_3),
      derivation_commutes_embedding hw.field_algebra_condition_10 X j τ hj hx, h_loc_11950]
  have h := hq P
  simp only [Finsupp.smul_apply, add_zero, smul_eq_mul] at h ⊢
  rw [hK]
  rcases h with h | h
  · left
    rw [h, map_zero]
  · right
    rwa [h_loc_11950]

end Frame

end w_arith.IntermediateFieldIndependence_2.Pair.ValuationExtension_11
