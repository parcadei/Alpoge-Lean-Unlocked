module
public import P.FgAdjoinAndIsTranscendenceBasis_M56140
public import P.PderivAevalOfDelta_M40411

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1.ArithmeticExtensions_2
open NumberField Height Module MvPolynomial w_arith.V.EffectiveForm_1

private def complement_jacobian_matrix {ι : Type} (T : Finset ι) (coordinate_polynomials_1 : ι → MvPolynomial ι ℤ) :
    Matrix {i : ι // i ∉ T} {i : ι // i ∉ T} (MvPolynomial ι ℤ) :=
  fun i j => pderiv (j : ι) (coordinate_polynomials_1 i)

private def coordinate_matrix_entry {ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)
    (coordinate_polynomials_1 : ι → MvPolynomial ι ℤ) (t : T) (j : ι) : MvPolynomial ι ℤ :=
  if hj : j ∈ T then (if j = (t : ι) then (complement_jacobian_matrix T coordinate_polynomials_1).det else 0)
  else ∑ i, (complement_jacobian_matrix T coordinate_polynomials_1).adjugate ⟨j, hj⟩ i * -pderiv (t : ι) (coordinate_polynomials_1 i)

private theorem bounded_adjugate_entry_1 {σ n : Type} [Fintype n] [DecidableEq n] {g : ℕ}
    (M : Matrix n n (MvPolynomial σ ℤ)) (h : ∀ i j, Bounded_1 g (M i j)) (i j : n) :
    Bounded_1 (Fintype.card n * (g + Fintype.card n)) (M.adjugate i j) := by
  rw [Matrix.adjugate_apply]
  apply Bounded_1.det
  intro a b
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · simpa using bounded_int_const (σ := σ) (g := g) 1 (by simp [Nat.one_le_two_pow])
    · exact bounded_zero_1 g
  · exact h a b

theorem bounded_coordinate_substitution {ι F : Type} [Fintype ι] [Field F]
    (T : Finset ι) (coordinate_polynomials_1 : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : polynomial_coordinate_family_condition T coordinate_polynomials_1 x) (m : ℕ)
    (hm : ∀ i ∉ T, Bounded_1 m (coordinate_polynomials_1 i)) (hcard : Fintype.card ι ≤ m)
    (w : ι → MvPowerSeries T F)
    (h_mem_1890 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (coordinate_polynomials_1 i) = 0) :
    ∃ (BoundedTranscendenceData : MvPolynomial ι ℤ) (N : T → ι → MvPolynomial ι ℤ), Bounded_1 (4 * (m + 1) ^ 2) BoundedTranscendenceData ∧
      (∀ t j, Bounded_1 (4 * (m + 1) ^ 2) (N t j)) ∧ aeval x BoundedTranscendenceData ≠ 0 ∧
      ∀ t j, aeval w BoundedTranscendenceData * MvPowerSeries.pderiv t (w j) = aeval w (N t j) := by
  classical
  set k := Fintype.card {i : ι // i ∉ T}
  have hk : k ≤ m := (Fintype.card_subtype_le _).trans hcard
  have hnum : k * (2 * m + k) + 2 * m + k ≤ 4 * (m + 1) ^ 2 := by
    have := Nat.mul_le_mul hk (Nat.add_le_add_left hk (2 * m))
    nlinarith
  have blo_104 : ∀ i j, Bounded_1 (2 * m) (complement_jacobian_matrix T coordinate_polynomials_1 i j) :=
    fun i j => Bounded_1.bounded_of_pderiv_relations _ (hm i i.2)
  have dif_105 : Bounded_1 (k * (2 * m + k)) (complement_jacobian_matrix T coordinate_polynomials_1).det := Bounded_1.det _ blo_104
  refine ⟨(complement_jacobian_matrix T coordinate_polynomials_1).det, coordinate_matrix_entry T coordinate_polynomials_1, Bounded_1.mono (by omega) dif_105, ?_, ?_, ?_⟩
  · intro t j
    unfold coordinate_matrix_entry
    split_ifs with hj h_loc_6798
    · exact Bounded_1.mono (by omega) dif_105
    · exact bounded_zero_1 _
    · have := Bounded_1.pol_100 (Finset.univ : Finset {i : ι // i ∉ T})
        (fun i => (complement_jacobian_matrix T coordinate_polynomials_1).adjugate ⟨j, hj⟩ i * -pderiv (t : ι) (coordinate_polynomials_1 i))
        (fun i _ => Bounded_1.mul (bounded_adjugate_entry_1 _ blo_104 _ _)
          (Bounded_1.exi_106 (Bounded_1.bounded_of_pderiv_relations _ (hm i i.2))))
      rw [Finset.card_univ] at this
      exact Bounded_1.mono (by omega) this
  · intro h0
    rw [AlgHom.map_det] at h0
    obtain ⟨v, height_cons_one_le_sum, wed_100⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    apply height_cons_one_le_sum
    let u : ι → F := fun l => if hl : l ∈ T then 0 else v ⟨l, hl⟩
    have hu : u = 0 := by
      refine hx.2 u (fun l hl => by simp [u, hl]) (fun i hi => ?_)
      have h_loc_18471 := congrFun wed_100 ⟨i, hi⟩
      rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
      simp only [Matrix.mulVec, dotProduct, AlgHom.mapMatrix_apply, Matrix.map_apply,
        complement_jacobian_matrix, Pi.zero_apply] at h_loc_18471
      simp only [u, Finset.coe_mem, dite_true, zero_mul, Finset.sum_const_zero, zero_add]
      rw [← h_loc_18471]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp [j.2, mul_comm]
    funext j
    simpa [u, j.2] using congrFun hu j
  · intro t j
    set J' := (aeval w).mapMatrix (complement_jacobian_matrix T coordinate_polynomials_1) with hJ'
    have h_loc_24193 : ∀ l : T, MvPowerSeries.pderiv t (w l) = if l = t then 1 else 0 := by
      intro l
      rw [h_mem_1890 l, map_add, Derivation.map_algebraMap, zero_add, MvPowerSeries.pderiv_X,
        Pi.single_apply]
    unfold coordinate_matrix_entry
    split_ifs with hj h_loc_6798
    · rw [show w j = w (⟨j, hj⟩ : T) from rfl, h_loc_24193]
      simp [h_loc_6798]
    · rw [show w j = w (⟨j, hj⟩ : T) from rfl, h_loc_24193]
      simp [Subtype.ext_iff, h_loc_6798]
    have h_loc_8005 : Matrix.mulVec J' (fun j : {i : ι // i ∉ T} => MvPowerSeries.pderiv t (w j)) =
        fun i : {i : ι // i ∉ T} => -aeval w (pderiv (t : ι) (coordinate_polynomials_1 i)) := by
      funext i
      have hc := pderiv_aeval_of_delta (coordinate_polynomials_1 i) w t
      rw [hw i i.2, map_zero, ← Fintype.sum_subtype_add_sum_subtype (· ∈ T)] at hc
      simp only [h_loc_24193, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true] at hc
      rw [eq_neg_iff_add_eq_zero, add_comm, hc]
      rfl
    have h_loc_16502 := congrFun (congrArg (fun v => Matrix.mulVec J'.adjugate v) h_loc_8005) ⟨j, hj⟩
    simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.smul_apply, smul_eq_mul] at h_loc_16502
    rw [AlgHom.map_det, ← hJ', h_loc_16502, map_sum, hJ', ← AlgHom.map_adjugate]
    simp only [Matrix.mulVec, dotProduct, AlgHom.mapMatrix_apply, Matrix.map_apply, map_mul,
      map_neg]

end Corollaries_1.GeneratedCotangent_1.ArithmeticExtensions_2
