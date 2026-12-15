module

public import P.ExistsMultipleOfEigenvalueMem_M18644
public import P.ConeOfNonnegativeFamily_M90789
public import P.FinsetSumMemCone_M24116
public import P.ExistsBaseCoordinatesOfGaloisStableLin_M82133
public import P.PrimePowerLiftConditionReindex_M74183
public import P.DisjointAverageNormDistBounds_M28661

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.PrimeResidueWeight

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W}

theorem det_elementary_matrix_1 {R : Type*} [CommRing R] (r : ℕ) (s : R) : (scalar_step_matrix r s).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [scalar_step_matrix]
  · intro i j hij
    simp only [scalar_step_matrix]
    rw [Nat.choose_eq_zero_of_lt (show (j : ℕ) < i from hij), Nat.cast_zero, zero_mul]

def residue_shift_equiv_1 {R : Type*} [CommRing R] (r : ℕ) (s : R) : (Fin (r + 1) → R) ≃ (Fin (r + 1) → R) :=
  (Matrix.toLinearEquiv' (scalar_step_matrix r s)
    (Matrix.invertibleOfIsUnitDet _ (by rw [det_elementary_matrix_1]; exact isUnit_one))).toEquiv

theorem residue_matrix_eq_power_series_lift {R : Type*} [CommRing R] (r : ℕ) (s : R) (Z : Fin (r + 1) → R) :
    residue_shift_equiv_1 r s Z = exists_unique_power_series_lift s Z := rfl

theorem uniformization_int_smul {n r : ℕ} {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)} (int_109 : siegel_uniformization_1 Z) (s : ZMod (p ^ n)) :
    siegel_uniformization_1 fun ω => exists_unique_power_series_lift s (Z ω) :=
  FiniteMeasureModels.siegel_uniformization_comp_equiv int_109 (residue_shift_equiv_1 r s)

theorem siegel_uniformization_coord {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {F : characteristic_locus → σ → ZMod (p ^ n)}
    (hF : siegel_uniformization_1 F) (α : σ) : siegel_uniformization_1 fun ω => F ω α :=
  ((joint_iff_marginals_and_independence (E := fun α ω => F ω α)).1 hF).1 α

def shifted_residue_family {n r : ℕ} {𝔅 : Type} (Z : characteristic_locus → 𝔅 → Fin (r + 1) → ZMod (p ^ n)) (t : ℤ) :
    characteristic_locus → 𝔅 × Fin (r + 1) → ZMod (p ^ n) :=
  fun ω q => exists_unique_power_series_lift (t : ZMod (p ^ n)) (Z ω q.1) q.2

theorem uniform_residue_shift {n r : ℕ} {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅]
    {Z : characteristic_locus → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (int_109 : siegel_uniformization_1 Z) (t : ℤ) : siegel_uniformization_1 (shifted_residue_family Z t) :=
  FiniteMeasureModels.siegel_uniformization_comp_equiv int_109 ((Equiv.piCongrRight fun _ => residue_shift_equiv_1 r (t : ZMod (p ^ n))).trans (Equiv.curry _ _ _).symm)

theorem exists_additive_pairing_cone (S : DerivationEmbeddingInvariance D) {n r : ℕ} {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅]
    {Z : characteristic_locus → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (int_109 : siegel_uniformization_1 Z) (T : 𝔅 → SignOrderData r) (hT : ∀ β, sign_order_condition_1 n (T β))
    (t : ℤ) : ∃ ℒ : Set W.M.F, AdditivePairingCone ℒ ∧ (∀ β, theta_signed_value S n (T β) (fun ω => Z ω β) t ∈ ℒ) ∧
      ∀ x ∈ ℒ, admissible_parameter x := by
  have hF := uniform_residue_shift int_109 t
  obtain ⟨ℒ, h_arg_13434, hmem, hN, -⟩ := S.exists_additive_pairing_cone_2 (n := n) (E := fun q ω => shifted_residue_family Z t ω q) hF
  refine ⟨ℒ, h_arg_13434, fun β => ?_, fun x hx => (hN x hx).2.parameter_condition_of_local hF.1⟩
  unfold theta_signed_value com_125.Cone.homogeneous_mem_span_of_degree_gt
  exact com_125.Cone.LocalResidueMeasures.finset_sum_mem_cone h_arg_13434 fun i _ => hmem (β, i) _ (com_125.Cone.cone_of_nonnegative_family S (hT β i))

theorem optional_residue_weight_zero_1 (S : DerivationEmbeddingInvariance D) {n r : ℕ} (Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)) (int_109 : siegel_uniformization_1 Z)
    (w : marked_geometric_fiber) : optional_residue_weight S n (0 : SignOrderData r) Z w = 0 := by
  cases w with
  | none =>
    simp only [optional_residue_weight, signed_theta_value, com_125.Cone.homogeneous_mem_span_of_degree_gt]
    exact finset_sum_character_eq_zero fun i _ => com_125.Cone.sum_filtration_increments_zero_1 S (siegel_uniformization_coord int_109 i)
  | some v =>
    simp only [optional_residue_weight, theta_signed_value, com_125.Cone.homogeneous_mem_span_of_degree_gt]
    exact finset_sum_character_eq_zero fun i _ => com_125.Cone.sum_filtration_increments_zero_1 S (siegel_uniformization_coord (uniformization_int_smul int_109 _) i)

theorem shifted_parameter_admissible (S : DerivationEmbeddingInvariance D) {n r : ℕ} {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅]
    {Z : characteristic_locus → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (int_109 : siegel_uniformization_1 Z) (T : 𝔅 → SignOrderData r) (hT : ∀ β, sign_order_condition_1 n (T β))
    (s : Finset 𝔅) (t : ℤ) : admissible_parameter (prime_power_fiber_scaling_finset_sum s fun β => theta_signed_value S n (T β) (fun ω => Z ω β) t) := by
  obtain ⟨ℒ, h_arg_13434, hmem, h_loc_6181⟩ := exists_additive_pairing_cone S int_109 T hT t
  exact h_loc_6181 _ (com_125.Cone.LocalResidueMeasures.finset_sum_mem_cone h_arg_13434 fun β _ => hmem β)

theorem sum_sign_order_weights (S : DerivationEmbeddingInvariance D) {n r : ℕ} {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅]
    {Z : characteristic_locus → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (int_109 : siegel_uniformization_1 Z) (T : 𝔅 → SignOrderData r) (hT : ∀ β, sign_order_condition_1 n (T β))
    (β : 𝔅) (t : ℤ) :
    prime_power_fiber_scaling_finset_sum Finset.univ (fun β' => theta_signed_value S n (T β') (fun ω => Z ω β') t) =
      theta_signed_value S n (T β) (fun ω => Z ω β) t ⊞₂ prime_power_fiber_scaling_finset_sum (Finset.univ.erase β) fun β' => theta_signed_value S n (T β') (fun ω => Z ω β') t := by
  obtain ⟨ℒ, h_arg_13434, hmem, -⟩ := exists_additive_pairing_cone S int_109 T hT t
  conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ β)]
  exact com_125.Cone.LocalResidueMeasures.finset_sum_character_insert h_arg_13434 (Finset.notMem_erase β _) fun i _ => hmem i

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.PrimeResidueWeight
