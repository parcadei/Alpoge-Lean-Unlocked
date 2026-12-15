module
public import P.MatrixFactorZero_M50049
public import P.HomogeneousFormBound_M62594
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
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.witt_coefficient_submodule_membership
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Matrix ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n r : ℕ}

theorem is_unit_det_of_block_triangular {R : Type*} [CommRing R] {M : Matrix (Fin (r + 1)) (Fin (r + 1)) R}
    (h : M.BlockTriangular OrderDual.toDual) (hu : ∀ i, IsUnit (M i i)) : IsUnit M.det := by
  rw [Matrix.det_of_isLowerTriangular M h]
  exact Finset.prod_induction _ IsUnit (fun _ _ h₁ h₂ => h₁.mul h₂) isUnit_one fun i _ => hu i

theorem is_unit_det_of_triangular {R : Type*} [CommRing R] {M : Matrix (Fin (r + 1)) (Fin (r + 1)) R}
    (h : M.BlockTriangular id) (hu : ∀ i, IsUnit (M i i)) : IsUnit M.det := by
  rw [Matrix.det_of_isUpperTriangular h]
  exact Finset.prod_induction _ IsUnit (fun _ _ h₁ h₂ => h₁.mul h₂) isUnit_one fun i _ => hu i

theorem uniformization_mul_vec {F : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)} (hF : siegel_uniformization_1 F)
    {C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))} (hC : IsUnit C.det) :
    siegel_uniformization_1 fun ω => C *ᵥ F ω := by
  let e : (Fin (r + 1) → ZMod (p ^ n)) ≃ (Fin (r + 1) → ZMod (p ^ n)) :=
    { toFun := fun x => C *ᵥ x
      invFun := fun x => C⁻¹ *ᵥ x
      left_inv := fun x => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hC]
      right_inv := fun x => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hC] }
  exact hF.comp (uniform_fibers_of_equiv e)

theorem siegel_uniformization_rev {F : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)} (hF : siegel_uniformization_1 F) :
    siegel_uniformization_1 fun ω => F ω ∘ Fin.rev := by
  let e : (Fin (r + 1) → ZMod (p ^ n)) ≃ (Fin (r + 1) → ZMod (p ^ n)) :=
    { toFun := fun x => x ∘ Fin.rev
      invFun := fun x => x ∘ Fin.rev
      left_inv := fun x => by funext i; simp
      right_inv := fun x => by funext i; simp }
  exact hF.comp (uniform_fibers_of_equiv e)

theorem uniformization_row_sum {F : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)} (hF : siegel_uniformization_1 F) (α : Fin (r + 1)) :
    siegel_uniformization_1 fun ω => F ω α :=
  ((joint_iff_marginals_and_independence (E := fun α ω => F ω α)).1 hF).1 α

theorem uniformization_int_smul {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)} (int_109 : siegel_uniformization_1 Z) (s : ZMod (p ^ n)) :
    siegel_uniformization_1 fun ω => exists_unique_power_series_lift s (Z ω) :=
  uniformization_mul_vec int_109 (by rw [det_elementary_matrix_1]; exact isUnit_one)

theorem cone_invariant_under_reversal {a : SignOrderData r} (ha : sign_order_condition_1 n a) {Y : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)}
    (hY : siegel_uniformization_1 Y) :
    com_125.Cone.homogeneous_mem_span_of_degree_gt S n a Y = com_125.Cone.homogeneous_mem_span_of_degree_gt S n (a ∘ Fin.rev) fun ω => Y ω ∘ Fin.rev := by
  obtain ⟨ℒ, h_arg_13434, hmem, -, -⟩ := S.exists_additive_pairing_cone_2 (E := fun α ω => Y ω α) hY
  unfold com_125.Cone.homogeneous_mem_span_of_degree_gt
  conv_lhs => rw [← Finset.map_univ_equiv Fin.revPerm]
  rw [h_arg_13434.sum_character_map _ fun i _ => hmem _ _ (com_125.Cone.cone_of_nonnegative_family S (ha _))]
  rfl

theorem transvection_mul_vec_eq_update {R : Type*} [CommRing R] {α γ : Fin (r + 1)} (h : α ≠ γ) (x : R)
    (v : Fin (r + 1) → R) : transvection α γ x *ᵥ v = Function.update v α (v α + x * v γ) := by
  rw [transvection, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.single_mulVec]
  ext k
  by_cases hk : k = α
  · subst hk
    simp
  · simp [Function.update_of_ne hk]

omit [Fact p.Prime] in
theorem profile_antitone_on_interval {a : SignOrderData r} (period_pairing_add_left_1 : denominator_growth_condition p a) {j m : Fin (r + 1)} (hjm : j ≤ m) (k : ℕ) :
    ∀ μ ∈ ima_100 p, a m k μ ≤ a j k μ := by
  obtain ⟨d, hd⟩ : ∃ d, (m : ℕ) = j + d := ⟨m - j, by have := Fin.le_def.1 hjm; omega⟩
  induction d generalizing m with
  | zero =>
    intro μ _
    have : m = j := Fin.ext (by omega)
    subst this
    exact le_rfl
  | succ d ih =>
    intro μ hμ
    have hm := m.isLt
    let i : Fin r := ⟨(m : ℕ) - 1, by omega⟩
    have h1 : i.succ = m := Fin.ext (by simp [i]; omega)
    have h2 : j ≤ i.castSucc := Fin.le_def.2 (by simp [i]; omega)
    calc a m k μ = a i.succ k μ := by rw [h1]
      _ ≤ a i.castSucc k μ := period_pairing_add_left_1 i k μ hμ
      _ ≤ a j k μ := ih h2 (by simp [i]; omega) μ hμ

omit [Fact p.Prime] in
theorem denominator_growth_rev {a : SignOrderData r} (period_pairing_add_left_1 : denominator_growth_condition p a) : sign_order_condition_2 p (a ∘ Fin.rev) := by
  intro i j μ hμ
  simp only [Function.comp_apply, Fin.rev_castSucc, Fin.rev_succ]
  exact period_pairing_add_left_1 (Fin.rev i) j μ hμ

omit [Fact p.Prime] in
theorem denominator_growth_rev_1 {a : SignOrderData r} (hra : sign_order_condition_2 p a) : denominator_growth_condition p (a ∘ Fin.rev) := by
  intro i j μ hμ
  simp only [Function.comp_apply, Fin.rev_castSucc, Fin.rev_succ]
  exact hra (Fin.rev i) j μ hμ

theorem sign_order_row_operation {a : SignOrderData r} (ha : sign_order_condition_1 n a) (α : Fin (r + 1)) (β : (ZMod (p ^ n))ˣ)
    (c : Fin (r + 1) → ZMod (p ^ n)) (h_loc_20484 : c α = 0)
    (hc : ∀ γ, c γ ≠ 0 → ∀ m, ∀ μ ∈ ima_100 p, a α m μ ≤ a γ m μ) :
    ∀ (s : Finset (Fin (r + 1))) (G : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)), siegel_uniformization_1 G →
      com_125.Cone.homogeneous_mem_span_of_degree_gt S n a (fun ω => Function.update (G ω) α (β * G ω α + ∑ γ ∈ s, c γ * G ω γ)) =
        com_125.Cone.homogeneous_mem_span_of_degree_gt S n a G := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro G hG
    simp only [Finset.sum_empty, add_zero]
    unfold com_125.Cone.homogeneous_mem_span_of_degree_gt
    refine finset_sum_character_congr_1 fun j _ => ?_
    by_cases hj : j = α
    · subst hj
      simp only [Function.update_self]
      exact com_125.Cone.filtration_increments_scale_invariant S (ha j) β (uniformization_row_sum hG j)
    · simp only [Function.update_of_ne hj]
  | insert γ s hγs ih =>
    intro G hG
    simp only [Finset.sum_insert hγs]
    by_cases h_lt_820 : c γ = 0
    · simp only [h_lt_820, zero_mul, zero_add]
      exact ih G hG
    have hαγ : α ≠ γ := fun h => h_lt_820 (h ▸ h_loc_20484)
    set χ : ZMod (p ^ n) := (↑β⁻¹ : ZMod (p ^ n)) * c γ with hχ
    have hG' : siegel_uniformization_1 fun ω => Function.update (G ω) α (G ω α + χ * G ω γ) := by
      have := uniformization_mul_vec hG (C := transvection α γ χ) (by rw [show (transvection α γ χ).det = 1 from Matrix.det_transvection_of_ne α γ hαγ χ]; exact isUnit_one)
      simpa only [transvection_mul_vec_eq_update hαγ] using this
    have h_loc_20222 := com_125.Cone.witness_update_of_weight_le S ha hαγ 0 (fun m μ hμ => by simpa using hc γ h_lt_820 m μ hμ) 1 χ hG
    simp only [Units.val_one, one_mul, Fin.val_zero, pow_zero] at h_loc_20222
    rw [← h_loc_20222, ← ih _ hG']
    congr 1
    funext ω
    simp only [Function.update_idem, Function.update_self]
    congr 1
    have hs : ∑ j ∈ s, c j * Function.update (G ω) α (G ω α + χ * G ω γ) j = ∑ j ∈ s, c j * G ω j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = α
      · subst hj
        simp [h_loc_20484]
      · rw [Function.update_of_ne hj]
    rw [hs, hχ, mul_add, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul, add_assoc]

def matrix_step (T : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))) (k : ℕ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n)) :=
  Matrix.of fun i => if k ≤ (i : ℕ) then T i else (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))) i

omit [Fact p.Prime] in
theorem partial_matrix_mul_vec_apply (T : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))) (k : ℕ)
    (v : Fin (r + 1) → ZMod (p ^ n)) (i : Fin (r + 1)) :
    (matrix_step T k *ᵥ v) i = if k ≤ (i : ℕ) then (T *ᵥ v) i else v i := by
  by_cases hk : k ≤ (i : ℕ)
  · simp only [Matrix.mulVec, matrix_step, Matrix.of_apply, if_pos hk]
  · simp only [Matrix.mulVec, matrix_step, Matrix.of_apply, if_neg hk]
    exact congrFun (Matrix.one_mulVec v) i

omit [Fact p.Prime] in
theorem is_unit_det_triangular_minor {T : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))}
    (hT : T.BlockTriangular OrderDual.toDual) (h_loc_23 : ∀ i, IsUnit (T i i)) (k : ℕ) :
    IsUnit (matrix_step T k).det := by
  refine is_unit_det_of_block_triangular (fun i j hij => ?_) fun i => ?_
  · by_cases hk : k ≤ (i : ℕ)
    · simp only [matrix_step, Matrix.of_apply, if_pos hk]
      exact hT hij
    · simp only [matrix_step, Matrix.of_apply, if_neg hk]
      exact Matrix.one_apply_ne fun h => by subst h; exact lt_irrefl _ hij
  · by_cases hk : k ≤ (i : ℕ)
    · simp only [matrix_step, Matrix.of_apply, if_pos hk]
      exact h_loc_23 i
    · simp only [matrix_step, Matrix.of_apply, if_neg hk, Matrix.one_apply_eq]
      exact isUnit_one

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.witt_coefficient_submodule_membership
