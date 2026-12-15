module
public import P.UniformizationRowSum_M79874
public import P.ExistsBaseCoordinatesOfGaloisStableLin_M82133
public import P.SumCharacterMap_M52599
public import P.PrimePowerLiftConditionReindex_M74183
public import P.DisjointAverageNormDistBounds_M28661
public import P.EventuallyNormSubFderivLeSecondVariabl_M36795
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.ZMod.Basic

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimePowerMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Matrix ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.PrimeMeasureTheory.witt_coefficient_submodule_membership

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n r : ℕ}

def residue_matrix_transform (M : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n)) :=
  Matrix.of fun i l => (p : ZMod (p ^ n)) ^ ((l : ℕ) - i) * M i l

omit [Fact p.Prime] in
theorem residue_matrix_triangular (i : Fin r) (y : ZMod (p ^ n)) :
    (transvection i.castSucc i.succ y : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))).BlockTriangular
      id := by
  intro j l hlj
  have hjl : j ≠ l := (ne_of_lt hlj).symm
  simp only [transvection, Matrix.add_apply, Matrix.one_apply_ne hjl, Matrix.single_apply, zero_add]
  rw [if_neg]
  rintro ⟨rfl, rfl⟩
  exact absurd hlj (lt_asymm ((show i.castSucc < i.succ from Fin.castSucc_lt_succ)))

omit [Fact p.Prime] in
theorem transform_transvection_mul {M : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))} (hM : M.BlockTriangular id)
    (i : Fin r) (y : ZMod (p ^ n)) :
    residue_matrix_transform (transvection i.castSucc i.succ y * M) =
      transvection i.castSucc i.succ ((p : ZMod (p ^ n)) * y) * residue_matrix_transform M := by
  ext j l
  by_cases hj : j = i.castSucc
  · subst hj
    simp only [residue_matrix_transform, Matrix.of_apply, transvection_mul_apply_same]
    by_cases hl : (i.succ : ℕ) ≤ l
    · have e : (l : ℕ) - (i.castSucc : ℕ) = ((l : ℕ) - (i.succ : ℕ)) + 1 := by
        simp only [Fin.coe_castSucc, Fin.val_succ] at hl ⊢
        omega
      rw [e, pow_succ]
      ring
    · rw [hM (show id l < id i.succ from (Fin.lt_def.2 (by omega) : l < i.succ))]
      ring
  · simp only [residue_matrix_transform, Matrix.of_apply, transvection_mul_apply_of_ne, hj, ne_eq, not_false_eq_true]

omit [Fact p.Prime] in
theorem matrix_dilation_one : residue_matrix_transform (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))) = 1 := by
  ext i l
  by_cases h : i = l
  · subst h
    simp [residue_matrix_transform]
  · simp [residue_matrix_transform, Matrix.one_apply_ne h]

omit [Fact p.Prime] in
theorem matrix_dilation_scalar_step (s : ZMod (p ^ n)) : residue_matrix_transform (scalar_step_matrix r s) = scalar_step_matrix r ((p : ZMod (p ^ n)) * s) := by
  ext i l
  simp only [residue_matrix_transform, scalar_step_matrix, Matrix.of_apply]
  ring

theorem transvection_preserves_cone_bound {a : SignOrderData r} (ha : sign_order_condition_1 n a) (hia : prime_sign_condition p a) (i : Fin r) (y : ZMod (p ^ n))
    {G : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)} (hG : siegel_uniformization_1 G) :
    com_125.Cone.homogeneous_mem_span_of_degree_gt S n a (fun ω => transvection i.castSucc i.succ ((p : ZMod (p ^ n)) * y) *ᵥ G ω) =
      com_125.Cone.homogeneous_mem_span_of_degree_gt S n a G := by
  have eva_108 : i.castSucc ≠ i.succ := ((show i.castSucc < i.succ from Fin.castSucc_lt_succ)).ne
  have h := com_125.Cone.witness_update_of_weight_le S ha eva_108 1 (fun m μ hμ => by simpa using hia.2 i m μ hμ) 1 y hG
  simp only [Units.val_one, one_mul, Fin.val_one, pow_one] at h
  simpa only [transvection_mul_vec_eq_update eva_108] using h

theorem unitriangular_reduction_step {a : SignOrderData r} (ha : sign_order_condition_1 n a) (hia : prime_sign_condition p a)
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))) (i : Fin r) (y : ZMod (p ^ n))
    (hM : M.BlockTriangular id ∧ (∀ j, M j j = 1) ∧ ∀ G : characteristic_locus → Fin (r + 1) → ZMod (p ^ n), siegel_uniformization_1 G →
      com_125.Cone.homogeneous_mem_span_of_degree_gt S n a (fun ω => residue_matrix_transform M *ᵥ G ω) = com_125.Cone.homogeneous_mem_span_of_degree_gt S n a G) :
    (transvection i.castSucc i.succ y * M).BlockTriangular id ∧
      (∀ j, (transvection i.castSucc i.succ y * M) j j = 1) ∧
      ∀ G : characteristic_locus → Fin (r + 1) → ZMod (p ^ n), siegel_uniformization_1 G →
        com_125.Cone.homogeneous_mem_span_of_degree_gt S n a (fun ω => residue_matrix_transform (transvection i.castSucc i.succ y * M) *ᵥ G ω) =
          com_125.Cone.homogeneous_mem_span_of_degree_gt S n a G := by
  obtain ⟨hu, hd, hm⟩ := hM
  refine ⟨(residue_matrix_triangular i y).mul hu, fun j => ?_, fun G hG => ?_⟩
  · by_cases hj : j = i.castSucc
    · subst hj
      have h0 : M i.succ i.castSucc = 0 := hu (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
      rw [transvection_mul_apply_same, h0, mul_zero, add_zero, hd]
    · rw [transvection_mul_apply_of_ne (ha := hj), hd]
  · have hY : siegel_uniformization_1 fun ω => residue_matrix_transform M *ᵥ G ω := by
      refine uniformization_mul_vec hG (is_unit_det_of_triangular (fun j l h => ?_) fun j => ?_)
      · simp only [residue_matrix_transform, Matrix.of_apply, hu h, mul_zero]
      · simp [residue_matrix_transform, hd j]
    rw [transform_transvection_mul hu]
    simp only [← Matrix.mulVec_mulVec]
    rw [transvection_preserves_cone_bound S ha hia i y hY, hm G hG]

omit [Fact p.Prime] in
theorem is_unit_det_rev_rows (M : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))) (hM : IsUnit M.det) :
    IsUnit (M.submatrix Fin.rev id).det := by
  rw [show M.submatrix Fin.rev id = M.submatrix (Fin.revPerm : Equiv.Perm (Fin (r + 1))) id from rfl,
    Matrix.det_permute]
  refine IsUnit.mul ?_ hM
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (r + 1)))) with hs | hs
  · rw [hs]
    simp
  · rw [hs]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    exact isUnit_one.neg

theorem is_unit_sub_of_ne_mod_prime {u v : ℤ} (h : ((u : ℤ) : ZMod p) ≠ (v : ZMod p)) :
    IsUnit ((u : ZMod (p ^ n)) - (v : ZMod (p ^ n))) := by
  have hp : p.Prime := Fact.out
  have hd : ¬ (p : ℤ) ∣ u - v := fun hd => h ((ZMod.intCast_eq_intCast_iff_dvd_sub v u p).2 hd).symm
  have hc : Nat.Coprime (u - v).natAbs (p ^ n) :=
    Nat.Coprime.pow_right n ((hp.coprime_iff_not_dvd.2 fun h' => hd (Int.natCast_dvd.2 h')).symm)
  have hu : IsUnit (((u - v).natAbs : ℕ) : ZMod (p ^ n)) := (ZMod.isUnit_iff_coprime _ _).2 hc
  have he : (u : ZMod (p ^ n)) - v = ((u - v : ℤ) : ZMod (p ^ n)) := by push_cast; ring
  rw [he]
  rcases Int.natAbs_eq (u - v) with h1 | h1
  · rw [h1, Int.cast_natCast]
    exact hu
  · rw [h1, Int.cast_neg, Int.cast_natCast]
    exact hu.neg

theorem cone_bilinear_form_identity {A : SignOrderData r} (hA : sign_order_condition_1 n A) {F : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)} (hF : siegel_uniformization_1 F)
    {u : W.M.F} (hu : admissible_parameter u) : 0 ≤ matrix_family_bilinear_form (com_125.Cone.homogeneous_mem_span_of_degree_gt S n A F) u := by
  rw [matrix_family_pairing_comm]
  unfold com_125.Cone.homogeneous_mem_span_of_degree_gt
  refine le_trans (Finset.sum_nonneg fun α _ => ?_) (sum_bilinear_form_le u _ _)
  rw [matrix_family_pairing_comm]
  exact com_125.Cone.pairing_increments_nonneg S (hA α) (uniformization_row_sum hF α) hu

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimePowerMeasure
