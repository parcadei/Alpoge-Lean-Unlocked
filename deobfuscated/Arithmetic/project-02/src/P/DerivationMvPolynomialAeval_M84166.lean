module
public import P.ExistsBoundedCounterexampleCondition_M30440
public import P.Bounded_M51105
@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1
open MvPolynomial

private theorem derivation_mv_polynomial_aeval {ι R F A : Type} [Fintype ι] [CommRing R] [Field F]
    [CommRing A] [Algebra R F] [Algebra F A] [Algebra R A] [IsScalarTower R F A]
    (D : Derivation F A A) (w : ι → A) (P : MvPolynomial ι R) :
    D (aeval w P) = ∑ i, aeval w (pderiv i P) * D (w i) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [IsScalarTower.algebraMap_apply R F A]
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, pderiv_X, Pi.single_apply,
      map_add, add_mul, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, apply_ite (aeval w),
      map_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm

private theorem det_mem_of_entries_mem {m F A : Type} [Fintype m] [DecidableEq m] [Field F]
    [CommRing A] [Algebra F A] (S : Subalgebra F A) (M : Matrix m m A) (h : ∀ i j, M i j ∈ S) :
    M.det ∈ S := by
  have hM : M = (Matrix.of fun i j => (⟨M i j, h i j⟩ : S)).map S.val := by
    ext i j
    rfl
  rw [hM, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det]
  exact Subtype.prop _

private theorem jacobian_minor_det_ne_zero {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]
    {T : Finset ι} {ρ : ι → MvPolynomial ι ℤ} {w : ι → K} (h : w_arith.V.EffectiveForm_1.polynomial_coordinate_family_condition T ρ w) :
    (Matrix.of fun i j : {l // l ∉ T} => aeval w (pderiv (j : ι) (ρ i))).det ≠ 0 := by
  intro dif_105
  obtain ⟨v, wed_100, h_loc_24619⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr dif_105
  let V : ι → K := fun l => if hl : l ∈ T then 0 else v ⟨l, hl⟩
  have hV : V = 0 := by
    refine h.2 V (fun l hl => by simp [V, hl]) fun i hi => ?_
    have hi' := congrFun h_loc_24619 ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi'
    rw [← hi', ← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    rw [Finset.sum_eq_zero (fun l _ => by simp [V, l.2]), zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [V, l.2, mul_comm]
  apply wed_100
  funext j
  simpa [V, j.2] using congrFun hV j.1

private theorem constant_coeff_aeval {ι T F : Type} [Field F] {x : ι → F}
    {w : ι → MvPowerSeries T F} (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (P : MvPolynomial ι ℤ) : MvPowerSeries.constantCoeff (aeval w P) = aeval x P := by
  rw [map_aeval, aeval_def]
  simp only [hw0]
  congr 1

theorem formal_series_relation.bounded_of_pderiv_relations {ι F : Type} [Fintype ι] [Field F] {T : Finset ι}
    {coordinate_polynomials_1 : ι → MvPolynomial ι ℤ} {x : ι → F} (hx : w_arith.V.EffectiveForm_1.polynomial_coordinate_family_condition T coordinate_polynomials_1 x)
    {w : ι → MvPowerSeries T F} (hw0 : ∀ i, MvPowerSeries.constantCoeff (w i) = x i)
    (h_mem_1890 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (coordinate_polynomials_1 i) = 0) {f : MvPowerSeries T F} (hf : formal_series_relation x w f)
    (t : T) : formal_series_relation x w (MvPowerSeries.pderiv t f) := by
  classical
  set D := MvPowerSeries.pderiv (R := F) t with hD
  have exists_mvpolynomial_of_bivariate : ∀ P : MvPolynomial ι F, aeval w P ∈ series_subalgebra x w := fun P =>
    mem_series_subalgebra_iff.2 ⟨P, 1, by simp, by simp⟩
  have h_loc_20887 : ∀ P : MvPolynomial ι ℤ, aeval w P ∈ series_subalgebra x w := fun P => by
    rw [← aeval_map_algebraMap F]
    exact exists_mvpolynomial_of_bivariate _
  have hme_109 : ∀ l ∈ T, D (w l) ∈ series_subalgebra x w := by
    intro l hl
    have h := h_mem_1890 ⟨l, hl⟩
    simp only at h
    rw [h, map_add, Derivation.map_algebraMap, zero_add, hD, MvPowerSeries.pderiv_X,
      Pi.single_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  let J : Matrix {l // l ∉ T} {l // l ∉ T} (MvPowerSeries T F) :=
    Matrix.of fun j i => aeval w (MvPolynomial.pderiv (i : ι) (coordinate_polynomials_1 j))
  let u : {l // l ∉ T} → MvPowerSeries T F := fun i => D (w i)
  let b : {l // l ∉ T} → MvPowerSeries T F :=
    fun j => -∑ l : {l // l ∈ T}, aeval w (MvPolynomial.pderiv (l : ι) (coordinate_polynomials_1 j)) * D (w l)
  have h_loc_3793 : J.mulVec u = b := by
    funext j
    have h0 := derivation_mv_polynomial_aeval D w (coordinate_polynomials_1 j)
    rw [hw j j.2, map_zero, ← Fintype.sum_subtype_add_sum_subtype (· ∈ T)] at h0
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, J, u, b]
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; convert h0.symm)
  have h_loc_2247 : MvPowerSeries.constantCoeff J.det ≠ 0 := by
    rw [RingHom.map_det]
    convert jacobian_minor_det_ne_zero hx using 2
    ext j i
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, J]
    exact constant_coeff_aeval hw0 _
  have h_iff_56 : ∀ j i, J j i ∈ series_subalgebra x w := fun j i => h_loc_20887 _
  have dif_105 : J.det ∈ series_subalgebra x w := det_mem_of_entries_mem _ J h_iff_56
  have hadj : ∀ i j, J.adjugate i j ∈ series_subalgebra x w := by
    intro i j
    rw [Matrix.adjugate_apply]
    refine det_mem_of_entries_mem _ _ fun k l => ?_
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    · exact h_iff_56 k l
  have hb : ∀ j, b j ∈ series_subalgebra x w := fun j =>
    neg_mem (Subalgebra.sum_mem _ fun l _ => mul_mem (h_loc_20887 _) (hme_109 l l.2))
  have h_linIndep_45 : ∀ i : {l // l ∉ T}, D (w i) ∈ series_subalgebra x w := by
    intro i
    have key : J.det • u = J.adjugate.mulVec b := by
      rw [← h_loc_3793, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
        Matrix.one_mulVec]
    have hi := congrFun key i
    simp only [Pi.smul_apply, smul_eq_mul, u] at hi
    have : D (w i) = (J.det)⁻¹ * (J.adjugate.mulVec b) i := by
      rw [← hi, ← mul_assoc, MvPowerSeries.inv_mul_cancel _ h_loc_2247, one_mul]
    rw [this]
    refine mul_mem (mem_series_subalgebra_iff.2 ((mem_series_subalgebra_iff.1 dif_105).exi_104 hw0 h_loc_2247)) ?_
    exact Subalgebra.sum_mem _ fun j _ => mul_mem (hadj i j) (hb j)
  have szp_100 : ∀ l, D (w l) ∈ series_subalgebra x w := by
    intro l
    by_cases hl : l ∈ T
    · exact hme_109 l hl
    · exact h_linIndep_45 ⟨l, hl⟩
  have h_loc_22789 : ∀ P : MvPolynomial ι F, D (aeval w P) ∈ series_subalgebra x w := fun P => by
    rw [derivation_mv_polynomial_aeval D w P]
    exact Subalgebra.sum_mem _ fun l _ => mul_mem (exists_mvpolynomial_of_bivariate _) (szp_100 l)
  obtain ⟨G, H, hH, h_arg_9341⟩ := hf
  have h_loc_1738 : MvPowerSeries.constantCoeff (aeval w H) ≠ 0 := by
    have h :=
      constant_coeff_mul_eval hw0 (f := aeval w H) (G := H) (H := 1) (by simp)
    rw [map_one, mul_one] at h
    rw [h]
    exact hH
  have hDf : D f = (D (aeval w G) - f * D (aeval w H)) * (aeval w H)⁻¹ := by
    have h := congrArg D h_arg_9341
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h
    rw [← h, add_sub_cancel_left, mul_comm (aeval w H), mul_assoc,
      MvPowerSeries.mul_inv_cancel _ h_loc_1738, mul_one]
  rw [← mem_series_subalgebra_iff, hDf]
  refine mul_mem (sub_mem (h_loc_22789 G) (mul_mem ⟨G, H, hH, h_arg_9341⟩ (h_loc_22789 H))) ?_
  exact mem_series_subalgebra_iff.2 ((mem_series_subalgebra_iff.1 (exists_mvpolynomial_of_bivariate H)).exi_104 hw0 h_loc_1738)

end Corollaries_1.GeneratedCotangent_1
