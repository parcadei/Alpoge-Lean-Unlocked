module
public import P.RationalEvalOfProjectiveValuation_M45519
public import P.AevalSmulOfIsHomogeneous_M55965

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.polynomial_bound_of_field_lift
open MvPolynomial

variable {S : SmoothHomogeneousPresentation} {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

theorem aeval_smul_of_is_homogeneous {R T σ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Finite σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : σ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  have := Fintype.ofFinite σ
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
  ring

theorem homogeneous_eval_bind_smul {w : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E} {x y : Fin (S.r + 1) → S.E}
    {u : S.E} (h : (fun l => eval x (w l)) = u • y) {F : MvPolynomial (Fin (S.r + 1)) S.E} {d : ℕ}
    (hF : F.IsHomogeneous d) : eval x (bind₁ w F) = u ^ d * eval y F := by
  change aeval x (bind₁ w F) = u ^ d * aeval y F
  have h' : (fun i => aeval x (w i)) = u • y := h
  rw [aeval_bind₁, h', aeval_smul_of_is_homogeneous hF]

omit [Algebra S.k K] [IsScalarTower S.k S.E K] in
theorem aeval_sum_specialization {κ : Type} (c : κ → S.E) (P : MvPolynomial (Fin (S.r + 1) ⊕ κ) ℤ)
    (u : Fin (S.r + 1) → K) :
    aeval u (aeval (Sum.elim X fun i => C (c i)) P : MvPolynomial (Fin (S.r + 1)) S.E) =
      aeval (Sum.elim u fun i => algebraMap S.E K (c i)) P := by
  rw [← AlgHom.restrictScalars_apply ℤ, ← AlgHom.comp_apply, comp_aeval]
  refine congrArg (fun f => aeval f P) (funext fun s => ?_)
  rcases s with i | i <;> simp

variable (S) in
theorem field_point_map_preserves_membership (H : Set (S.G.FieldValuedPoint S.E)) (f : K →ₐ[S.E] L) {X : S.G.FieldValuedPoint K} (h : S.point_specialization_condition H X) :
    S.point_specialization_condition H (S.G.map S.homogeneous (f.restrictScalars S.k) X) := by
  intro q e hq h_mem_816
  have h1 := h q e hq h_mem_816
  obtain ⟨u, hu, hrep⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.exists_nonzero_smul_of_common_image
    (S.G.base_change_compatibility_map S.homogeneous (f.restrictScalars S.k) (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep X))
    (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep (S.G.map S.homogeneous (f.restrictScalars S.k) X))
  rw [hrep, aeval_smul_of_is_homogeneous hq]
  have h2 : aeval (fun l => (f.restrictScalars S.k) (X.1.rep l)) q = f (aeval X.1.rep q) := by
    rw [← AlgHom.comp_apply, comp_aeval]
    rfl
  rw [h2, h1, map_zero, mul_zero]

variable (S) in
theorem constant_point_specialization (H : Set (S.G.FieldValuedPoint S.E)) {s : S.G.FieldValuedPoint S.E} (hs : s ∈ H) : S.point_specialization_condition H (S.const K s) := by
  have h0 : S.point_specialization_condition H s := fun q e hq h_mem_816 => h_mem_816 s hs
  have h1 := field_point_map_preserves_membership S H (Algebra.ofId S.E K) h0
  have h2 : (Algebra.ofId S.E K).restrictScalars S.k = IsScalarTower.toAlgHom S.k S.E K := AlgHom.ext fun _ => rfl
  rwa [h2] at h1

omit [IsScalarTower S.k S.E K] in
theorem specialization_of_field_point {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
    {δ : S.G.FieldValuedPoint M} {H : AddSubgroup (S.G.FieldValuedPoint S.E)} (hH : S.binary_witt_polynomials δ = H) {X : S.G.FieldValuedPoint K}
    (hX : S.point_specialization_condition (H : Set (S.G.FieldValuedPoint S.E)) X) {p : S.G.FieldValuedPoint S.E} (hp : X.Specialises_1 S.E p) : p ∈ H := by
  have h : S.point_specialization_condition (S.binary_witt_polynomials δ) p := fun q e hq h_mem_816 => hp q e hq (hX q e hq (by rwa [← hH]))
  have h' : p ∈ S.binary_witt_polynomials δ := (S.point_condition_iff_specialises δ p).1 h
  rwa [hH] at h'

variable {x : Fin (S.r + 1) → S.E} {ζ : Fin (S.r + 1) → K} {J : AddSubgroup (S.G.FieldValuedPoint K × S.G.FieldValuedPoint S.E)}

theorem exists_compatible_field_point_3
    (blo_104 : ∀ (Q : S.G.FieldValuedPoint K) (a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E),
      Q.BaseChangeCompatibility (fun l => aeval ζ (a l)) → ∀ b, S.ω.Λ b = ∅ → eval x (a b) ≠ 0 →
        ∃ q : S.G.FieldValuedPoint S.E, q.BaseChangeCompatibility (fun l => eval x (a l)) ∧ (Q, q) ∈ J) (c : S.G.FieldValuedPoint S.E) :
    (S.const K c, c) ∈ J := by
  obtain ⟨b, hb, hcb⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.interior_of_base_change (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep c)
  have hc : (S.const K c).BaseChangeCompatibility fun l => aeval ζ (C (c.1.rep l)) := by
    simp only [aeval_C]
    exact S.G.base_change_compatibility_map S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep c)
  obtain ⟨q, hq, h_le_8361⟩ := blo_104 _ _ hc b hb (by simpa using hcb)
  have hq' : q.BaseChangeCompatibility c.1.rep := by simpa using hq
  rwa [HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.ext hq' (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep c)] at h_le_8361

omit [IsScalarTower S.k S.E K] in
theorem exists_compatible_field_point_1
    (blo_104 : ∀ (Q : S.G.FieldValuedPoint K) (a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E),
      Q.BaseChangeCompatibility (fun l => aeval ζ (a l)) → ∀ b, S.ω.Λ b = ∅ → eval x (a b) ≠ 0 →
        ∃ q : S.G.FieldValuedPoint S.E, q.BaseChangeCompatibility (fun l => eval x (a l)) ∧ (Q, q) ∈ J)
    {Z : S.G.FieldValuedPoint K} {p : S.G.FieldValuedPoint S.E} (int_109 : Z.BaseChangeCompatibility ζ) (hp : p.BaseChangeCompatibility x) {o : Fin (S.r + 1)} (hΛ : S.ω.Λ o = ∅)
    (hxo : x o = 1) : (Z, p) ∈ J := by
  obtain ⟨q, hq, h_le_8361⟩ := blo_104 Z (fun l => X l) (by simpa using int_109) o hΛ (by simp [hxo])
  have hq' : q.BaseChangeCompatibility x := by simpa using hq
  rwa [HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.ext hq' hp] at h_le_8361

end Corollaries_1.LogCotangent_1.polynomial_bound_of_field_lift
